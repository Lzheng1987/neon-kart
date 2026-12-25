package main

import (
	"crypto/rand"
	"encoding/binary"
	"math"
	mrand "math/rand"
	"time"
)

// Segment 是赛道的最小组成单元。整条赛道由若干「模块」拼装而成，
// 每个模块落成 1~3 个原子段，客户端按段类型生成几何体。
type Segment struct {
	Type string  `json:"t"`          // start / straight / boost / narrow / hill / jump / descend / left / right / s / chicane / finish
	Len  float64 `json:"l,omitempty"` // 直道长度
	R    float64 `json:"r,omitempty"` // 弯道半径
	Half float64 `json:"w,omitempty"` // 路面半宽
	Dir  int     `json:"d,omitempty"` // 弯道方向 +1 右 / -1 左
	Rise float64 `json:"h,omitempty"` // 垂直抬升
	Mod  int     `json:"m"`          // 所属模块序号（用于分断着色）
}

type TrackData struct {
	Seed     int64     `json:"seed"`
	Name     string    `json:"name"`
	NameEn   string    `json:"nameEn"`
	Segments []Segment `json:"segments"`
	EstLen   float64   `json:"estLen"`
	ModCount int       `json:"mods"`
	Created  int64     `json:"created"`
}

func genSeed() int64 {
	var b [8]byte
	_, _ = rand.Read(b[:])
	v := int64(binary.LittleEndian.Uint64(b[:])) ^ time.Now().UnixNano()
	if v < 0 {
		v = -v
	}
	if v == 0 {
		v = 1
	}
	return v
}

func segLength(s Segment) float64 {
	switch s.Type {
	case "left", "right", "chicane":
		r := s.R
		if r == 0 {
			r = 24
		}
		return r * math.Pi / 2
	case "s":
		r := s.R
		if r == 0 {
			r = 26
		}
		return r * math.Pi
	default:
		return s.Len
	}
}

const (
	mStraight = iota
	mBoost
	mSweeper
	mHairpin
	mS
	mChicane
	mNarrow
	mHill
	mJump
	mDouble
	mCount
)

var moduleWeights = [mCount]int{15, 9, 13, 9, 11, 9, 7, 8, 8, 9}

func weightedPick(rng *mrand.Rand) int {
	total := 0
	for _, w := range moduleWeights {
		total += w
	}
	n := rng.Intn(total)
	for i, w := range moduleWeights {
		n -= w
		if n < 0 {
			return i
		}
	}
	return mStraight
}

func dirType(dir int) string {
	if dir > 0 {
		return "right"
	}
	return "left"
}

func pickDir(rng *mrand.Rand) int {
	if rng.Intn(2) == 0 {
		return 1
	}
	return -1
}

func round1(v float64) float64 { return math.Round(v*10) / 10 }

// GenerateTrack 生成一条全新的随机赛道：模块随机抽取 + 随机拼接，
// 每局都是独一无二的组合。
func GenerateTrack() *TrackData {
	seed := genSeed()
	rng := mrand.New(mrand.NewSource(seed))

	segs := make([]Segment, 0, 28)
	segs = append(segs, Segment{Type: "start", Len: 66, Half: 9.5, Mod: 0})
	modCount := 1

	n := 11 + rng.Intn(5) // 11~15 个随机模块
	lastType := -1
	lastDir := 0
	streak := 0
	estY := 0.0

	nextDir := func() int {
		d := pickDir(rng)
		if d == lastDir {
			streak++
			if streak > 2 { // 避免连续三个同向 90° 弯把赛道绕成死结
				d = -d
				streak = 1
			}
		} else {
			streak = 1
		}
		lastDir = d
		return d
	}

	for i := 0; i < n; i++ {
		t := mStraight
		for attempt := 0; attempt < 10; attempt++ {
			cand := weightedPick(rng)
			if cand == lastType && cand != mStraight {
				continue
			}
			if cand == mStraight && lastType == mStraight && attempt < 6 {
				continue
			}
			t = cand
			break
		}
		half := 8.6 + rng.Float64()*1.5 // 8.6 ~ 10.1

		switch t {
		case mStraight:
			segs = append(segs, Segment{Type: "straight", Len: round1(42 + rng.Float64()*46), Half: round1(half), Mod: modCount})
		case mBoost:
			segs = append(segs,
				Segment{Type: "straight", Len: 22, Half: 9.5, Mod: modCount},
				Segment{Type: "boost", Len: 36, Half: 9.5, Mod: modCount},
				Segment{Type: "straight", Len: 16, Half: 9.5, Mod: modCount})
		case mSweeper:
			segs = append(segs, Segment{Type: dirType(nextDir()), R: round1(34 + rng.Float64()*9), Half: round1(half), Mod: modCount})
		case mHairpin:
			segs = append(segs, Segment{Type: dirType(nextDir()), R: round1(17 + rng.Float64()*4), Half: round1(8.2 + rng.Float64()*0.8), Mod: modCount})
		case mS:
			segs = append(segs, Segment{Type: "s", R: round1(24 + rng.Float64()*6), Half: round1(half), Dir: pickDir(rng), Mod: modCount})
			streak = 0
		case mChicane:
			segs = append(segs, Segment{Type: "chicane", R: round1(19 + rng.Float64()*4), Half: round1(8.4 + rng.Float64()), Dir: pickDir(rng), Mod: modCount})
			streak = 0
		case mNarrow:
			segs = append(segs, Segment{Type: "narrow", Len: round1(52 + rng.Float64()*16), Half: 6.5, Mod: modCount})
		case mHill:
			rise := round1(4 + rng.Float64()*4)
			if estY+rise > 11 || (estY > 1 && rng.Intn(2) == 0) {
				rise = -rise
			}
			if estY+rise < -9 {
				rise = -rise
			}
			segs = append(segs, Segment{Type: "hill", Len: round1(68 + rng.Float64()*26), Half: round1(half), Rise: rise, Mod: modCount})
			estY += rise
		case mJump:
			segs = append(segs,
				Segment{Type: "jump", Len: 56, Half: 9.5, Mod: modCount},
				Segment{Type: "descend", Len: 34, Half: 9.5, Rise: -2.5, Mod: modCount})
		case mDouble:
			d := nextDir()
			segs = append(segs, Segment{Type: dirType(d), R: round1(23 + rng.Float64()*5), Half: round1(half), Mod: modCount})
			segs = append(segs, Segment{Type: "straight", Len: round1(24 + rng.Float64()*14), Half: round1(half), Mod: modCount})
			segs = append(segs, Segment{Type: dirType(d), R: round1(23 + rng.Float64()*5), Half: round1(half), Mod: modCount})
			streak++
		}
		lastType = t
		modCount++
	}

	segs = append(segs, Segment{Type: "finish", Len: 76, Half: 9.5, Mod: modCount})

	est := 0.0
	for _, s := range segs {
		est += segLength(s)
	}

	track := &TrackData{
		Seed:     seed,
		Segments: segs,
		EstLen:   math.Round(est),
		ModCount: modCount + 1,
		Created:  time.Now().UnixMilli(),
	}
	track.Name, track.NameEn = genTrackName(rng)
	return track
}

var (
	nameA = []string{"霓虹", "赛博", "数据", "量子", "极光", "暗影", "矩阵", "脉冲", "超频", "幻影", "钛金", "零号", "夜航", "电子", "云端", "赤焰"}
	nameB = []string{"峡谷", "码头", "高架", "隧道", "矩阵", "广场", "天际线", "回廊", "十字口", "工业区", "环线", "立交桥", "交易所", "垃圾场", "天桥", "深渊"}
	enA   = []string{"NEON", "CYBER", "DATA", "QUANTUM", "AURORA", "SHADOW", "MATRIX", "PULSE", "OVERCLOCK", "PHANTOM", "TITAN", "ZERO", "NIGHT", "ELECTRO", "CLOUD", "BLAZE"}
	enB   = []string{"NEXUS", "DOCKS", "VIADUCT", "TUNNEL", "GRID", "PLAZA", "SKYLINE", "CORRIDOR", "CROSSING", "FOUNDRY", "LOOP", "RIDGE", "EXCHANGE", "SCRAPYARD", "OVERPass", "ABYSS"}
)

func genTrackName(rng *mrand.Rand) (string, string) {
	i := rng.Intn(len(nameA))
	j := rng.Intn(len(nameB))
	k := rng.Intn(len(enA))
	l := rng.Intn(len(enB))
	return nameA[i] + nameB[j], enA[k] + " " + enB[l]
}
