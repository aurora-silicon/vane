package main

import (
	"errors"
	"fmt"
	"math"
	"math/rand"
	"sort"
)

// SampleParams configures greedy or stochastic (temperature / top-k / top-p) token sampling.
type SampleParams struct {
	Temp float64
	TopK int
	TopP float64
}

type logitCand struct {
	id    int32
	logit float64
	prob  float64
}

// SampleToken selects the next token ID from logits using greedy argmax when p.Temp <= 0,
// or temperature + top-k + nucleus (top-p) sampling using rng when p.Temp > 0.
func SampleToken(logits []float32, p SampleParams, rng *rand.Rand) (int32, error) {
	if len(logits) == 0 {
		return 0, errors.New("cannot sample from empty logits")
	}
	if math.IsNaN(p.Temp) || math.IsInf(p.Temp, 0) {
		return 0, fmt.Errorf("invalid sampling temperature %v", p.Temp)
	}
	if math.IsNaN(p.TopP) || math.IsInf(p.TopP, 0) || p.TopP < 0 || p.TopP > 1 {
		return 0, fmt.Errorf("invalid sampling top_p %v (expected [0, 1])", p.TopP)
	}
	if p.TopK < 0 {
		return 0, fmt.Errorf("invalid sampling top_k %d (expected >= 0)", p.TopK)
	}

	// Greedy argmax when temp <= 0.
	if p.Temp <= 0 {
		bestID := int32(-1)
		bestVal := float32(math.Inf(-1))
		for i, v := range logits {
			if math.IsNaN(float64(v)) {
				continue
			}
			if bestID < 0 || v > bestVal {
				bestID = int32(i)
				bestVal = v
			}
		}
		if bestID < 0 {
			return 0, errors.New("all logits are NaN")
		}
		return bestID, nil
	}

	if rng == nil {
		rng = rand.New(rand.NewSource(0))
	}

	cands := make([]logitCand, 0, len(logits))
	for i, v := range logits {
		f := float64(v)
		if math.IsNaN(f) {
			continue
		}
		cands = append(cands, logitCand{id: int32(i), logit: f})
	}
	if len(cands) == 0 {
		return 0, errors.New("all logits are NaN")
	}

	needSort := (p.TopK > 0 && p.TopK < len(cands)) || (p.TopP > 0 && p.TopP < 1.0)
	if needSort {
		sort.Slice(cands, func(i, j int) bool {
			if cands[i].logit != cands[j].logit {
				return cands[i].logit > cands[j].logit
			}
			return cands[i].id < cands[j].id
		})
	}

	if p.TopK > 0 && p.TopK < len(cands) {
		cands = cands[:p.TopK]
	}

	maxLogit := cands[0].logit
	maxID := cands[0].id
	if !needSort {
		for _, c := range cands[1:] {
			if c.logit > maxLogit {
				maxLogit = c.logit
				maxID = c.id
			}
		}
	}

	invTemp := 1.0 / p.Temp
	sumExp := 0.0
	for i := range cands {
		w := math.Exp((cands[i].logit - maxLogit) * invTemp)
		cands[i].prob = w
		sumExp += w
	}
	if sumExp <= 0 || math.IsNaN(sumExp) || math.IsInf(sumExp, 0) {
		return maxID, nil
	}
	for i := range cands {
		cands[i].prob /= sumExp
	}

	if p.TopP > 0 && p.TopP < 1.0 {
		cum := 0.0
		keep := len(cands)
		for i := range cands {
			cum += cands[i].prob
			if cum >= p.TopP {
				keep = i + 1
				break
			}
		}
		if keep < 1 {
			keep = 1
		}
		cands = cands[:keep]
		renorm := 0.0
		for i := range cands {
			renorm += cands[i].prob
		}
		if renorm > 0 {
			for i := range cands {
				cands[i].prob /= renorm
			}
		}
	}

	u := rng.Float64()
	cum := 0.0
	lastPosID := maxID
	for _, c := range cands {
		if c.prob > 0 {
			lastPosID = c.id
			cum += c.prob
			if u < cum {
				return c.id, nil
			}
		}
	}
	return lastPosID, nil
}
