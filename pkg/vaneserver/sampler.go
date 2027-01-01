package vaneserver

import (
	"errors"
	"fmt"
	"math"
	"math/rand/v2"
	"sort"
)

func newSampleRNG(seed uint64) *rand.Rand {
	return rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))
}

// SampleConfig configures the deterministic Top-K sampler. Temperature
// <= 0 selects greedy decoding. TopP == 0 disables nucleus filtering;
// MinP == 0 disables minimum-probability filtering. Seed is used when
// Sample is called with a nil *rand.Rand.
type SampleConfig struct {
	Temperature float64
	TopP        float64
	MinP        float64
	Seed        uint64
}

// Greedy returns the highest-logit non-NaN token, breaking ties by the
// lowest TokenID, matching the (fp16OrderKey DESC, tokenId ASC) ordering
// of exactTopKFromLogits in Vane/Spec/LlmServer.lean. Entries with a NaN
// logit or the TOKEN_INVALID sentinel are skipped. It returns
// ErrNoValidEntries when no usable entry remains.
func Greedy(entries []TopKEntry) (uint32, error) {
	best := -1
	bestVal := math.Inf(-1)
	for i, e := range entries {
		if e.TokenID == TokenInvalid || IsFP16NaN(e.LogitFP16) {
			continue
		}
		v := FP16ToFloat64(e.LogitFP16)
		if best < 0 || v > bestVal || (v == bestVal && e.TokenID < entries[best].TokenID) {
			best, bestVal = i, v
		}
	}
	if best < 0 {
		return 0, ErrNoValidEntries
	}
	return entries[best].TokenID, nil
}

// Sample draws one token from entries under cfg. With Temperature <= 0
// it is exactly Greedy. Otherwise it applies temperature scaling, a
// numerically stable softmax, MinP filtering (keep entries whose
// probability is at least MinP * max probability), TopP nucleus
// filtering, and seeded sampling. A nil rng is replaced by a source
// seeded from cfg.Seed, so identical (entries, cfg) always yield the
// same token.
func Sample(entries []TopKEntry, cfg SampleConfig, rng *rand.Rand) (uint32, error) {
	if math.IsNaN(cfg.Temperature) || math.IsInf(cfg.Temperature, 0) {
		return 0, fmt.Errorf("vaneserver: sample: invalid temperature %v", cfg.Temperature)
	}
	if math.IsNaN(cfg.TopP) || math.IsInf(cfg.TopP, 0) || cfg.TopP < 0 || cfg.TopP > 1 {
		return 0, fmt.Errorf("vaneserver: sample: invalid top_p %v (must be in [0, 1])", cfg.TopP)
	}
	if math.IsNaN(cfg.MinP) || math.IsInf(cfg.MinP, 0) || cfg.MinP < 0 || cfg.MinP > 1 {
		return 0, fmt.Errorf("vaneserver: sample: invalid min_p %v (must be in [0, 1])", cfg.MinP)
	}
	if cfg.Temperature <= 0 {
		return Greedy(entries)
	}
	if rng == nil {
		rng = newSampleRNG(cfg.Seed)
	}
	type cand struct {
		token uint32
		prob  float64
	}
	cands := make([]cand, 0, len(entries))
	for _, e := range entries {
		if e.TokenID == TokenInvalid || IsFP16NaN(e.LogitFP16) {
			continue
		}
		cands = append(cands, cand{token: e.TokenID, prob: FP16ToFloat64(e.LogitFP16)})
	}
	if len(cands) == 0 {
		return 0, ErrNoValidEntries
	}
	// Canonicalize candidate order before softmax so summation and sampling
	// are completely independent of input ordering.
	sort.SliceStable(cands, func(i, j int) bool {
		if cands[i].prob != cands[j].prob {
			return cands[i].prob > cands[j].prob
		}
		return cands[i].token < cands[j].token
	})
	maxLogit := cands[0].prob
	switch {
	case math.IsInf(maxLogit, 1):
		// One or more +Inf raw logits: they tie at maximum weight
		// (uniform among themselves); finite and -Inf entries get
		// zero weight. This avoids Exp(+Inf - +Inf).
		n := 0
		for i := range cands {
			if math.IsInf(cands[i].prob, 1) {
				n++
			}
		}
		for i := range cands {
			if math.IsInf(cands[i].prob, 1) {
				cands[i].prob = 1 / float64(n)
			} else {
				cands[i].prob = 0
			}
		}
	case math.IsInf(maxLogit, -1):
		// Every raw logit is -Inf: all entries tie, so use a
		// uniform distribution instead of Exp(-Inf - -Inf).
		for i := range cands {
			cands[i].prob = 1 / float64(len(cands))
		}
	default:
		// Numerically stable softmax: shift by the maximum raw logit
		// BEFORE dividing by Temperature so (v - maxLogit) <= 0 can
		// never overflow to +Inf even for tiny positive Temperature
		// (the max term is Exp(0) = 1, so sum >= 1; underflow to 0 is
		// harmless).
		sum := 0.0
		for i := range cands {
			cands[i].prob = math.Exp((cands[i].prob - maxLogit) / cfg.Temperature)
			sum += cands[i].prob
		}
		if sum <= 0 || math.IsInf(sum, 0) || math.IsNaN(sum) {
			return 0, errors.New("vaneserver: sample: softmax overflow")
		}
		for i := range cands {
			cands[i].prob /= sum
		}
	}
	// MinP filtering relative to the maximum probability.
	if cfg.MinP > 0 {
		maxProb := 0.0
		for _, c := range cands {
			if c.prob > maxProb {
				maxProb = c.prob
			}
		}
		kept := cands[:0]
		for _, c := range cands {
			if c.prob >= cfg.MinP*maxProb {
				kept = append(kept, c)
			}
		}
		if len(kept) == 0 {
			return 0, ErrNoValidEntries
		}
		cands = kept
		renorm := 0.0
		for _, c := range cands {
			renorm += c.prob
		}
		if renorm <= 0 {
			return 0, ErrNoValidEntries
		}
		for i := range cands {
			cands[i].prob /= renorm
		}
	}
	// Always sort candidates deterministically by (prob DESC, token ASC)
	// before nucleus filtering and sampling so TopP == 0, TopP == 1.0, and
	// TopP < 1.0 share the exact same canonical candidate ordering.
	sort.SliceStable(cands, func(i, j int) bool {
		if cands[i].prob != cands[j].prob {
			return cands[i].prob > cands[j].prob
		}
		return cands[i].token < cands[j].token
	})
	// TopP nucleus filtering: keep the smallest highest-probability
	// prefix whose cumulative probability reaches TopP (at least one).
	if cfg.TopP > 0 && cfg.TopP < 1 {
		cum := 0.0
		keep := 1
		for i, c := range cands {
			cum += c.prob
			keep = i + 1
			if cum >= cfg.TopP {
				break
			}
		}
		cands = cands[:keep]
		renorm := 0.0
		for _, c := range cands {
			renorm += c.prob
		}
		if renorm <= 0 {
			return 0, ErrNoValidEntries
		}
		for i := range cands {
			cands[i].prob /= renorm
		}
	}
	r := rng.Float64()
	lastPositive := cands[0]
	for _, c := range cands {
		if c.prob > 0 {
			lastPositive = c
		}
		r -= c.prob
		if r < 0 {
			return c.token, nil
		}
	}
	// Floating-point residue: fall back to the last candidate that
	// actually had positive probability (a trailing zero-probability
	// candidate must never be returned).
	return lastPositive.token, nil
}

// SampleWithSeed is Sample with a fresh *rand.Rand seeded from cfg.Seed.
func SampleWithSeed(entries []TopKEntry, cfg SampleConfig) (uint32, error) {
	return Sample(entries, cfg, newSampleRNG(cfg.Seed))
}
