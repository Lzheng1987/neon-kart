package main

import (
	"bytes"
	"crypto/rand"
	"embed"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io/fs"
	"log"
	"net"
	"net/http"
	"sort"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"github.com/gorilla/websocket"
)

//go:embed all:web
var webFS embed.FS

const (
	StateLobby  = "lobby"
	StateRacing = "racing"
	StateResult = "result"

	MaxPlayers     = 4
	CountdownMs    = 4200
	RaceTimeout    = 240 * time.Second
	RoomIdleExpiry = 25 * time.Minute
)

var upgrader = websocket.Upgrader{
	ReadBufferSize:  2048,
	WriteBufferSize: 8192,
	CheckOrigin:     func(r *http.Request) bool { return true },
}

type Member struct {
	ID       string
	Name     string
	Color    int
	JoinedAt int64
	conn     *Client
}

type Client struct {
	id     string
	member *Member
	room   *Room
	conn   *websocket.Conn
	send   chan []byte
	closed bool
}

type Room struct {
	Code        string
	HostID      string
	State       string
	Members     map[string]*Member
	Order       []string
	Track       *TrackData
	RaceID      string
	StartAt     int64
	Round       int
	FinishOrder []string
	Finish      map[string]int64
	RaceStartAt int64
	raceTimer   *time.Timer
	UpdatedAt   time.Time
}

type Hub struct {
	mu    sync.Mutex
	rooms map[string]*Room
	db    *DB
}

func NewHub(db *DB) *Hub {
	return &Hub{rooms: map[string]*Room{}, db: db}
}

// ---------- 工具 ----------

func randHex(n int) string {
	b := make([]byte, n)
	_, _ = rand.Read(b)
	return hex.EncodeToString(b)
}

const codeChars = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"

func randCode() string {
	b := make([]byte, 4)
	_, _ = rand.Read(b)
	out := make([]byte, 4)
	for i := range out {
		out[i] = codeChars[int(b[i])%len(codeChars)]
	}
	return string(out)
}

func cleanName(s string) string {
	s = strings.TrimSpace(strings.ReplaceAll(strings.ReplaceAll(s, "\n", " "), "\r", " "))
	for utf8.RuneCountInString(s) > 12 {
		rs := []rune(s)
		s = string(rs[:len(rs)-1])
	}
	if s == "" {
		s = "车手" + randHex(1)
	}
	return s
}

func writeJSON(w http.ResponseWriter, code int, v any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.Header().Set("Cache-Control", "no-store")
	w.WriteHeader(code)
	_ = json.NewEncoder(w).Encode(v)
}

// ---------- 房间广播（全部在 h.mu 下调用） ----------

func (c *Client) trySend(msg []byte) {
	if c.closed {
		return
	}
	select {
	case c.send <- msg:
	default:
		// 慢客户端，丢弃本帧
	}
}

func (h *Hub) broadcastRawLocked(room *Room, data []byte, except *Client) {
	for _, id := range room.Order {
		m := room.Members[id]
		if m == nil || m.conn == nil || m.conn == except {
			continue
		}
		m.conn.trySend(data)
	}
}

func (h *Hub) broadcastLocked(room *Room, v any) {
	data, err := json.Marshal(v)
	if err != nil {
		return
	}
	h.broadcastRawLocked(room, data, nil)
	room.UpdatedAt = time.Now()
}

func (h *Hub) playersListLocked(room *Room) []map[string]any {
	pl := make([]map[string]any, 0, len(room.Order))
	for _, id := range room.Order {
		if m := room.Members[id]; m != nil {
			pl = append(pl, map[string]any{"id": m.ID, "name": m.Name, "color": m.Color})
		}
	}
	return pl
}

func (h *Hub) roomPayloadLocked(room *Room) map[string]any {
	return map[string]any{
		"t":       "room",
		"code":    room.Code,
		"state":   room.State,
		"hostId":  room.HostID,
		"players": h.playersListLocked(room),
		"round":   room.Round,
	}
}

func (h *Hub) broadcastRoomLocked(room *Room) {
	h.broadcastLocked(room, h.roomPayloadLocked(room))
}

// ---------- 房间管理 ----------

func validPID(id string) bool {
	if len(id) < 4 || len(id) > 40 {
		return false
	}
	for _, c := range id {
		if !(c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '-') {
			return false
		}
	}
	return true
}

func (h *Hub) createRoom(name, wantID string) (*Room, *Member) {
	h.mu.Lock()
	defer h.mu.Unlock()
	code := randCode()
	for attempt := 0; h.rooms[code] != nil && attempt < 50; attempt++ {
		code = randCode()
	}
	id := wantID
	if !validPID(id) {
		id = randHex(8)
	}
	name = cleanName(name)
	_, _ = h.db.UpsertPlayer(id, name)
	room := &Room{
		Code:      code,
		HostID:    id,
		State:     StateLobby,
		Members:   map[string]*Member{},
		Finish:    map[string]int64{},
		UpdatedAt: time.Now(),
	}
	m := &Member{ID: id, Name: name, Color: 0, JoinedAt: time.Now().UnixMilli()}
	room.Members[id] = m
	room.Order = append(room.Order, id)
	h.rooms[code] = room
	return room, m
}

var errRoomNotFound = fmt.Errorf("room not found")
var errRoomFull = fmt.Errorf("room full")
var errRoomBusy = fmt.Errorf("room busy")

func (h *Hub) joinRoom(code, name, wantID string) (*Room, *Member, error) {
	h.mu.Lock()
	defer h.mu.Unlock()
	room := h.rooms[strings.ToUpper(strings.TrimSpace(code))]
	if room == nil {
		return nil, nil, errRoomNotFound
	}
	if room.State != StateLobby {
		return nil, nil, errRoomBusy
	}
	if len(room.Order) >= MaxPlayers {
		return nil, nil, errRoomFull
	}
	used := map[int]bool{}
	for _, m := range room.Members {
		used[m.Color] = true
	}
	color := 0
	for used[color] {
		color++
	}
	id := wantID
	if !validPID(id) || room.Members[id] != nil {
		id = randHex(8)
	}
	name = cleanName(name)
	_, _ = h.db.UpsertPlayer(id, name)
	m := &Member{ID: id, Name: name, Color: color, JoinedAt: time.Now().UnixMilli()}
	room.Members[id] = m
	room.Order = append(room.Order, id)
	room.UpdatedAt = time.Now()
	h.broadcastRoomLocked(room)
	return room, m, nil
}

func (h *Hub) disconnect(c *Client) {
	h.mu.Lock()
	defer h.mu.Unlock()
	if c.closed {
		return
	}
	c.closed = true
	close(c.send)

	room := c.room
	if room == nil || h.rooms[room.Code] != room {
		return
	}
	m := room.Members[c.id]
	if m == nil || m.conn != c {
		return
	}
	delete(room.Members, c.id)
	newOrder := room.Order[:0]
	for _, id := range room.Order {
		if id != c.id {
			newOrder = append(newOrder, id)
		}
	}
	room.Order = newOrder
	room.UpdatedAt = time.Now()

	if len(room.Order) == 0 {
		if room.raceTimer != nil {
			room.raceTimer.Stop()
		}
		delete(h.rooms, room.Code)
		return
	}
	if room.HostID == c.id {
		room.HostID = room.Order[0]
	}
	if room.State == StateRacing {
		if h.allFinishedLocked(room) {
			h.endRaceLocked(room)
			return
		}
		h.broadcastRoomLocked(room)
		return
	}
	if room.State == StateResult {
		room.State = StateLobby
	}
	h.broadcastRoomLocked(room)
}

// pruneUnconnectedLocked 剔除「已加入但从未建立 WS 连接」的成员，避免其占位或阻塞结算。
func (h *Hub) pruneUnconnectedLocked(room *Room) {
	order := room.Order[:0]
	for _, id := range room.Order {
		m := room.Members[id]
		if m == nil {
			continue
		}
		if m.conn == nil {
			delete(room.Members, id)
			continue
		}
		order = append(order, id)
	}
	room.Order = order
	if len(room.Order) > 0 && room.Members[room.HostID] == nil {
		room.HostID = room.Order[0]
	}
}

// ---------- 比赛流程 ----------

func (h *Hub) startRaceLocked(room *Room) {
	h.pruneUnconnectedLocked(room)
	if len(room.Order) == 0 || room.State == StateRacing {
		return
	}
	track := GenerateTrack()
	h.db.SaveTrackSeed(track.Seed, track.Name)

	room.Round++
	room.RaceID = randHex(5)
	room.Track = track
	room.State = StateRacing
	room.FinishOrder = nil
	room.Finish = map[string]int64{}

	now := time.Now()
	room.RaceStartAt = now.UnixMilli()
	room.StartAt = now.Add(time.Duration(CountdownMs) * time.Millisecond).UnixMilli()
	if room.raceTimer != nil {
		room.raceTimer.Stop()
	}
	rid := room.RaceID
	room.raceTimer = time.AfterFunc(RaceTimeout, func() {
		h.mu.Lock()
		defer h.mu.Unlock()
		if h.rooms[room.Code] == room && room.RaceID == rid && room.State == StateRacing {
			h.endRaceLocked(room)
		}
	})

	h.broadcastLocked(room, map[string]any{
		"t":       "track",
		"track":   track,
		"rid":     room.RaceID,
		"round":   room.Round,
		"startAt": room.StartAt,
		"now":     now.UnixMilli(),
		"players": h.playersListLocked(room),
	})
}

func (h *Hub) endRaceLocked(room *Room) {
	if room.State != StateRacing {
		return
	}
	if room.raceTimer != nil {
		room.raceTimer.Stop()
		room.raceTimer = nil
	}
	room.State = StateResult

	// 先按上报的完赛用时排序（网络乱序到达也能得到正确名次），未完赛者按加入顺序排在最后
	finished := make([]RaceResult, 0, len(room.Order))
	dnf := make([]RaceResult, 0)
	seen := map[string]bool{}
	for _, id := range room.Order {
		m := room.Members[id]
		if m == nil {
			continue
		}
		seen[id] = true
		r := RaceResult{PlayerID: m.ID, Name: m.Name, Color: m.Color}
		if ms, ok := room.Finish[id]; ok {
			r.TimeMs = ms
			finished = append(finished, r)
		} else {
			dnf = append(dnf, r)
		}
	}
	sort.Slice(finished, func(i, j int) bool { return finished[i].TimeMs < finished[j].TimeMs })
	results := make([]RaceResult, 0, len(room.Order))
	results = append(results, finished...)
	results = append(results, dnf...)
	for i := range results {
		results[i].Rank = i + 1
	}

	rec := &RaceRecord{
		ID:          room.RaceID,
		Code:        room.Code,
		Mode:        "room",
		TrackName:   room.Track.Name,
		TrackNameEn: room.Track.NameEn,
		Seed:        room.Track.Seed,
		EstLen:      room.Track.EstLen,
		StartedAt:   room.RaceStartAt,
		Results:     results,
	}
	_ = h.db.SaveRace(rec, "room")

	h.broadcastLocked(room, map[string]any{
		"t":         "end",
		"rid":       room.RaceID,
		"results":   results,
		"trackName": room.Track.Name,
		"seed":      room.Track.Seed,
	})
}

func (h *Hub) onFinishLocked(room *Room, c *Client, ms int64, rid string) {
	if room.State != StateRacing || rid != room.RaceID {
		return
	}
	if _, done := room.Finish[c.id]; done {
		return
	}
	if ms < 1000 || ms > 400000 {
		return
	}
	m := room.Members[c.id]
	if m == nil {
		return
	}
	room.Finish[c.id] = ms
	room.FinishOrder = append(room.FinishOrder, c.id)
	rank := len(room.FinishOrder)
	h.broadcastLocked(room, map[string]any{
		"t": "finish", "id": m.ID, "name": m.Name, "color": m.Color, "ms": ms, "rank": rank,
	})
	if h.allFinishedLocked(room) {
		h.endRaceLocked(room)
	}
}

// allFinishedLocked 所有在线玩家是否都已冲线。
func (h *Hub) allFinishedLocked(room *Room) bool {
	n := 0
	for _, id := range room.Order {
		m := room.Members[id]
		if m == nil || m.conn == nil {
			continue
		}
		n++
		if _, ok := room.Finish[id]; !ok {
			return false
		}
	}
	return n > 0
}

// ---------- WebSocket ----------

func (h *Hub) handleWS(w http.ResponseWriter, r *http.Request) {
	q := r.URL.Query()
	code := strings.ToUpper(strings.TrimSpace(q.Get("code")))
	id := strings.TrimSpace(q.Get("id"))
	if code == "" || id == "" {
		http.Error(w, "missing params", http.StatusBadRequest)
		return
	}

	h.mu.Lock()
	room := h.rooms[code]
	var mem *Member
	if room != nil {
		mem = room.Members[id]
	}
	if mem == nil || mem.conn != nil {
		h.mu.Unlock()
		http.Error(w, "not in room", http.StatusBadRequest)
		return
	}
	conn, err := upgrader.Upgrade(w, r, nil)
	if err != nil {
		h.mu.Unlock()
		return
	}
	c := &Client{id: id, member: mem, room: room, conn: conn, send: make(chan []byte, 512)}
	mem.conn = c
	room.UpdatedAt = time.Now()
	// 先给新连接发一份完整的房间状态，再广播给其他人
	initial, _ := json.Marshal(h.roomPayloadLocked(room))
	c.send <- initial
	h.broadcastRoomLocked(room)
	h.mu.Unlock()

	go c.writePump()
	c.readPump(h)
}

func (c *Client) writePump() {
	ticker := time.NewTicker(12 * time.Second)
	defer func() {
		ticker.Stop()
		_ = c.conn.Close()
	}()
	for {
		select {
		case msg, ok := <-c.send:
			if !ok {
				_ = c.conn.WriteControl(websocket.CloseMessage, websocket.FormatCloseMessage(websocket.CloseNormalClosure, ""), time.Now().Add(time.Second))
				return
			}
			_ = c.conn.SetWriteDeadline(time.Now().Add(5 * time.Second))
			if err := c.conn.WriteMessage(websocket.TextMessage, msg); err != nil {
				return
			}
		case <-ticker.C:
			_ = c.conn.SetWriteDeadline(time.Now().Add(5 * time.Second))
			if err := c.conn.WriteMessage(websocket.PingMessage, nil); err != nil {
				return
			}
		}
	}
}

func (c *Client) readPump(h *Hub) {
	defer func() {
		_ = c.conn.Close()
		h.disconnect(c)
	}()
	c.conn.SetReadLimit(4096)
	_ = c.conn.SetReadDeadline(time.Now().Add(40 * time.Second))
	c.conn.SetPongHandler(func(string) error {
		_ = c.conn.SetReadDeadline(time.Now().Add(40 * time.Second))
		return nil
	})
	for {
		_, msg, err := c.conn.ReadMessage()
		if err != nil {
			return
		}
		_ = c.conn.SetReadDeadline(time.Now().Add(40 * time.Second))
		h.onMessage(c, msg)
	}
}

func (h *Hub) onMessage(c *Client, msg []byte) {
	// 位置/状态同步：高频、原样转发并附加发送者 id
	if bytes.HasPrefix(msg, []byte(`{"t":"s"`)) {
		if len(msg) > 700 {
			return
		}
		out := make([]byte, 0, len(msg)+48)
		out = append(out, `{"id":"`...)
		out = append(out, c.id...)
		out = append(out, `",`...)
		out = append(out, msg[1:]...)
		h.mu.Lock()
		if room := h.rooms[c.room.Code]; room != nil && room.State == StateRacing {
			h.broadcastRawLocked(room, out, c)
		}
		h.mu.Unlock()
		return
	}

	var m struct {
		T    string `json:"t"`
		MS   int64  `json:"ms"`
		RID  string `json:"rid"`
		TS   int64  `json:"ts"`
		Text string `json:"text"`
	}
	if json.Unmarshal(msg, &m) != nil {
		return
	}

	h.mu.Lock()
	defer h.mu.Unlock()
	room := h.rooms[c.room.Code]
	if room == nil || room.Members[c.id] == nil {
		return
	}
	switch m.T {
	case "start":
		if room.HostID == c.id && room.State != StateRacing {
			h.startRaceLocked(room)
		}
	case "f":
		h.onFinishLocked(room, c, m.MS, m.RID)
	case "lobby":
		if room.State != StateRacing && room.State != StateLobby {
			room.State = StateLobby
			h.broadcastRoomLocked(room)
		}
	case "chat":
		txt := strings.TrimSpace(m.Text)
		for utf8.RuneCountInString(txt) > 24 {
			rs := []rune(txt)
			txt = string(rs[:len(rs)-1])
		}
		if txt != "" {
			mem := room.Members[c.id]
			h.broadcastLocked(room, map[string]any{"t": "chat", "id": c.id, "name": mem.Name, "color": mem.Color, "text": txt})
		}
	case "ping":
		txt := fmt.Sprintf(`{"t":"pong","ts":%d,"now":%d}`, m.TS, time.Now().UnixMilli())
		c.trySend([]byte(txt))
	}
}

// ---------- HTTP API ----------

type apiServer struct {
	hub *Hub
	db  *DB
}

func readBody(r *http.Request, v any) error {
	defer r.Body.Close()
	dec := json.NewDecoder(http.MaxBytesReader(nil, r.Body, 1<<16))
	return dec.Decode(v)
}

func (s *apiServer) handleCreateRoom(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, 405, map[string]string{"error": "method"})
		return
	}
	var req struct {
		Name string `json:"name"`
		ID   string `json:"id"`
	}
	_ = readBody(r, &req)
	room, m := s.hub.createRoom(req.Name, req.ID)
	writeJSON(w, 200, map[string]any{
		"code": room.Code, "id": m.ID, "name": m.Name, "color": m.Color, "host": true,
	})
}

func (s *apiServer) handleJoinRoom(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, 405, map[string]string{"error": "method"})
		return
	}
	parts := strings.Split(strings.Trim(r.URL.Path, "/"), "/")
	// api/rooms/{code}/join
	code := ""
	if len(parts) >= 4 {
		code = parts[2]
	}
	var req struct {
		Name string `json:"name"`
		ID   string `json:"id"`
	}
	_ = readBody(r, &req)
	room, m, err := s.hub.joinRoom(code, req.Name, req.ID)
	if err != nil {
		status := 404
		msg := "房间不存在"
		if err == errRoomFull {
			status, msg = 409, "房间已满（最多 4 人）"
		} else if err == errRoomBusy {
			status, msg = 423, "房间正在比赛中，请稍后再试"
		}
		writeJSON(w, status, map[string]string{"error": msg})
		return
	}
	writeJSON(w, 200, map[string]any{
		"code": room.Code, "id": m.ID, "name": m.Name, "color": m.Color, "host": room.HostID == m.ID,
		"hostId": room.HostID,
	})
}

func (s *apiServer) handleRoomInfo(w http.ResponseWriter, r *http.Request) {
	parts := strings.Split(strings.Trim(r.URL.Path, "/"), "/")
	code := ""
	if len(parts) >= 3 {
		code = strings.ToUpper(parts[2])
	}
	s.hub.mu.Lock()
	room := s.hub.rooms[code]
	var resp map[string]any
	if room == nil {
		resp = map[string]any{"exists": false}
	} else {
		resp = map[string]any{"exists": true, "state": room.State, "players": len(room.Order), "max": MaxPlayers}
	}
	s.hub.mu.Unlock()
	writeJSON(w, 200, resp)
}

func (s *apiServer) handlePreviewTrack(w http.ResponseWriter, r *http.Request) {
	writeJSON(w, 200, GenerateTrack())
}

func (s *apiServer) handleLeaderboard(w http.ResponseWriter, r *http.Request) {
	writeJSON(w, 200, map[string]any{
		"top":    s.db.Leaderboard(10),
		"recent": s.db.RecentRaces(8),
		"stats":  s.db.Stats(),
	})
}

func (s *apiServer) handlePlayer(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, 405, map[string]string{"error": "method"})
		return
	}
	var req struct {
		ID   string `json:"id"`
		Name string `json:"name"`
	}
	if readBody(r, &req) != nil || req.ID == "" || len(req.ID) > 48 {
		writeJSON(w, 400, map[string]string{"error": "bad request"})
		return
	}
	p, err := s.db.UpsertPlayer(req.ID, cleanName(req.Name))
	if err != nil {
		writeJSON(w, 500, map[string]string{"error": "db"})
		return
	}
	writeJSON(w, 200, p)
}

// handleSoloResult 单机计时赛成绩入库（带基本合理性校验）。
func (s *apiServer) handleSoloResult(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, 405, map[string]string{"error": "method"})
		return
	}
	var req struct {
		ID          string  `json:"id"`
		Name        string  `json:"name"`
		MS          int64   `json:"ms"`
		TrackName   string  `json:"trackName"`
		TrackNameEn string  `json:"trackNameEn"`
		Seed        int64   `json:"seed"`
		EstLen      float64 `json:"estLen"`
	}
	if readBody(r, &req) != nil || req.ID == "" || len(req.ID) > 48 || req.MS < 3000 || req.MS > 400000 {
		writeJSON(w, 400, map[string]string{"error": "bad result"})
		return
	}
	name := cleanName(req.Name)
	if utf8.RuneCountInString(req.TrackName) > 40 {
		req.TrackName = string([]rune(req.TrackName)[:40])
	}
	rec := &RaceRecord{
		ID:          "solo-" + randHex(5),
		Code:        "SOLO",
		Mode:        "solo",
		TrackName:   req.TrackName,
		TrackNameEn: req.TrackNameEn,
		Seed:        req.Seed,
		EstLen:      req.EstLen,
		StartedAt:   time.Now().UnixMilli(),
		Results: []RaceResult{{
			PlayerID: req.ID, Name: name, TimeMs: req.MS, Rank: 1,
		}},
	}
	_ = s.db.SaveRace(rec, "solo")
	p, _ := s.db.UpsertPlayer(req.ID, name)
	rank := 0
	for i, tp := range s.db.Leaderboard(1000) {
		if tp.ID == req.ID {
			rank = i + 1
			break
		}
	}
	writeJSON(w, 200, map[string]any{"ok": true, "rank": rank, "bestMs": p.BestMs, "isNewBest": p.BestMs == req.MS})
}

// ---------- 房间清理 ----------

func (h *Hub) janitor() {
	t := time.NewTicker(2 * time.Minute)
	defer t.Stop()
	for range t.C {
		h.mu.Lock()
		for code, room := range h.rooms {
			if time.Since(room.UpdatedAt) > RoomIdleExpiry {
				online := false
				for _, m := range room.Members {
					if m.conn != nil {
						online = true
						break
					}
				}
				if !online {
					if room.raceTimer != nil {
						room.raceTimer.Stop()
					}
					delete(h.rooms, code)
				}
			}
		}
		h.mu.Unlock()
	}
}

// ---------- main ----------

func localIPs() []string {
	ips := []string{}
	addrs, err := net.InterfaceAddrs()
	if err != nil {
		return ips
	}
	for _, a := range addrs {
		if ipn, ok := a.(*net.IPNet); ok && !ipn.IP.IsLoopback() && ipn.IP.To4() != nil {
			ips = append(ips, ipn.IP.String())
		}
	}
	return ips
}

func main() {
	addr := flag.String("addr", ":10021", "监听地址，例如 :10021")
	dbPath := flag.String("db", "kartracer.db", "内嵌数据库文件路径")
	flag.Parse()

	db, err := OpenDB(*dbPath)
	if err != nil {
		log.Fatalf("打开数据库失败: %v", err)
	}
	defer db.Close()

	hub := NewHub(db)
	go hub.janitor()
	api := &apiServer{hub: hub, db: db}

	sub, err := fs.Sub(webFS, "web")
	if err != nil {
		log.Fatal(err)
	}
	fileServer := http.FileServer(http.FS(sub))

	mux := http.NewServeMux()
	mux.HandleFunc("/api/rooms", api.handleCreateRoom)
	mux.HandleFunc("/api/rooms/", func(w http.ResponseWriter, r *http.Request) {
		if strings.HasSuffix(r.URL.Path, "/join") {
			api.handleJoinRoom(w, r)
			return
		}
		api.handleRoomInfo(w, r)
	})
	mux.HandleFunc("/api/track/preview", api.handlePreviewTrack)
	mux.HandleFunc("/api/leaderboard", api.handleLeaderboard)
	mux.HandleFunc("/api/player", api.handlePlayer)
	mux.HandleFunc("/api/solo/result", api.handleSoloResult)
	mux.HandleFunc("/ws", hub.handleWS)
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/" || r.URL.Path == "/index.html" {
			w.Header().Set("Cache-Control", "no-cache")
		}
		fileServer.ServeHTTP(w, r)
	})

	srv := &http.Server{
		Addr:              *addr,
		Handler:           mux,
		ReadHeaderTimeout: 10 * time.Second,
	}

	fmt.Println("==============================================")
	fmt.Println("  霓虹卡丁 NEON KART · 赛博朋克 3D 卡丁车对战")
	fmt.Println("==============================================")
	fmt.Printf("  本机访问   : http://localhost%s\n", *addr)
	for _, ip := range localIPs() {
		fmt.Printf("  局域网访问 : http://%s%s\n", ip, *addr)
	}
	fmt.Printf("  数据库     : %s (bbolt 内嵌)\n", *dbPath)
	fmt.Println("  房间上限   : 4 人 · 每局赛道随机分断组合")
	fmt.Println("  按 Ctrl+C 退出")
	if err := srv.ListenAndServe(); err != nil && err != http.ErrServerClosed {
		log.Fatal(err)
	}
}
