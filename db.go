package main

import (
	"encoding/json"
	"fmt"
	"sort"
	"time"

	bolt "go.etcd.io/bbolt"
)

// Player 是持久化的车手档案（昵称、场次、最佳成绩）。
type Player struct {
	ID        string `json:"id"`
	Name      string `json:"name"`
	Races     int    `json:"races"`
	Wins      int    `json:"wins"`
	BestMs    int64  `json:"bestMs"`
	BestTrack string `json:"bestTrack"`
	UpdatedAt int64  `json:"updatedAt"`
}

type RaceResult struct {
	PlayerID string `json:"id"`
	Name     string `json:"name"`
	Color    int    `json:"color,omitempty"`
	TimeMs   int64  `json:"timeMs"` // 0 = 未完赛
	Rank     int    `json:"rank"`
}

type RaceRecord struct {
	ID          string       `json:"id"`
	Code        string       `json:"code"`
	Mode        string       `json:"mode"` // room / solo
	TrackName   string       `json:"trackName"`
	TrackNameEn string       `json:"trackNameEn"`
	Seed        int64        `json:"seed"`
	EstLen      float64      `json:"estLen"`
	StartedAt   int64        `json:"startedAt"`
	Results     []RaceResult `json:"results"`
}

type DB struct {
	bolt *bolt.DB
}

var (
	bPlayers = []byte("players")
	bRaces   = []byte("races")
	bTracks  = []byte("tracks")
)

func OpenDB(path string) (*DB, error) {
	b, err := bolt.Open(path, 0o600, &bolt.Options{Timeout: 3 * time.Second})
	if err != nil {
		return nil, err
	}
	err = b.Update(func(tx *bolt.Tx) error {
		for _, name := range [][]byte{bPlayers, bRaces, bTracks} {
			if _, err := tx.CreateBucketIfNotExists(name); err != nil {
				return err
			}
		}
		return nil
	})
	if err != nil {
		b.Close()
		return nil, err
	}
	return &DB{bolt: b}, nil
}

func (d *DB) Close() error { return d.bolt.Close() }

func (d *DB) UpsertPlayer(id, name string) (Player, error) {
	var p Player
	if id == "" {
		return p, fmt.Errorf("empty id")
	}
	err := d.bolt.Update(func(tx *bolt.Tx) error {
		b := tx.Bucket(bPlayers)
		if raw := b.Get([]byte(id)); raw != nil {
			if err := json.Unmarshal(raw, &p); err != nil {
				return err
			}
		} else {
			p.ID = id
		}
		if name != "" {
			p.Name = name
		}
		p.UpdatedAt = time.Now().UnixMilli()
		raw, _ := json.Marshal(p)
		return b.Put([]byte(id), raw)
	})
	return p, err
}

// SaveRace 写入比赛记录，并回写每个车手的场次/胜场/最佳成绩。
func (d *DB) SaveRace(rec *RaceRecord, mode string) error {
	return d.bolt.Update(func(tx *bolt.Tx) error {
		rb := tx.Bucket(bRaces)
		raw, err := json.Marshal(rec)
		if err != nil {
			return err
		}
		if err := rb.Put([]byte(rec.ID), raw); err != nil {
			return err
		}
		pb := tx.Bucket(bPlayers)
		for _, res := range rec.Results {
			if res.PlayerID == "" {
				continue
			}
			var p Player
			if cur := pb.Get([]byte(res.PlayerID)); cur != nil {
				_ = json.Unmarshal(cur, &p)
			}
			p.ID = res.PlayerID
			if p.Name == "" {
				p.Name = res.Name
			}
			p.Races++
			if res.Rank == 1 && res.TimeMs > 0 {
				p.Wins++
			}
			if res.TimeMs > 0 && (p.BestMs == 0 || res.TimeMs < p.BestMs) {
				p.BestMs = res.TimeMs
				p.BestTrack = rec.TrackName
			}
			p.UpdatedAt = time.Now().UnixMilli()
			out, _ := json.Marshal(p)
			if err := pb.Put([]byte(res.PlayerID), out); err != nil {
				return err
			}
		}
		return nil
	})
}

// SaveTrackSeed 记录已生成过的赛道种子（历史轨迹）。
func (d *DB) SaveTrackSeed(seed int64, name string) {
	_ = d.bolt.Update(func(tx *bolt.Tx) error {
		v, _ := json.Marshal(map[string]any{"seed": seed, "name": name, "at": time.Now().UnixMilli()})
		return tx.Bucket(bTracks).Put([]byte(fmt.Sprintf("%d", seed)), v)
	})
}

func (d *DB) Leaderboard(limit int) []Player {
	out := []Player{}
	_ = d.bolt.View(func(tx *bolt.Tx) error {
		return tx.Bucket(bPlayers).ForEach(func(_, v []byte) error {
			var p Player
			if json.Unmarshal(v, &p) == nil && p.BestMs > 0 {
				out = append(out, p)
			}
			return nil
		})
	})
	sort.Slice(out, func(i, j int) bool {
		if out[i].BestMs != out[j].BestMs {
			return out[i].BestMs < out[j].BestMs
		}
		return out[i].Name < out[j].Name
	})
	if len(out) > limit {
		out = out[:limit]
	}
	return out
}

func (d *DB) RecentRaces(limit int) []RaceRecord {
	out := []RaceRecord{}
	_ = d.bolt.View(func(tx *bolt.Tx) error {
		return tx.Bucket(bRaces).ForEach(func(_, v []byte) error {
			var r RaceRecord
			if json.Unmarshal(v, &r) == nil {
				out = append(out, r)
			}
			return nil
		})
	})
	sort.Slice(out, func(i, j int) bool { return out[i].StartedAt > out[j].StartedAt })
	if len(out) > limit {
		out = out[:limit]
	}
	return out
}

type Stats struct {
	Players  int   `json:"players"`
	Races    int   `json:"races"`
	Tracks   int   `json:"tracks"`
	BestMs   int64 `json:"bestMs"`
	ActiveAt int64 `json:"activeAt"`
}

func (d *DB) Stats() Stats {
	var s Stats
	_ = d.bolt.View(func(tx *bolt.Tx) error {
		s.Players = tx.Bucket(bPlayers).Stats().KeyN
		s.Races = tx.Bucket(bRaces).Stats().KeyN
		s.Tracks = tx.Bucket(bTracks).Stats().KeyN
		return tx.Bucket(bPlayers).ForEach(func(_, v []byte) error {
			var p Player
			if json.Unmarshal(v, &p) == nil && p.BestMs > 0 && (s.BestMs == 0 || p.BestMs < s.BestMs) {
				s.BestMs = p.BestMs
			}
			return nil
		})
	})
	s.ActiveAt = time.Now().UnixMilli()
	return s
}
