// Package ref provides strided IEEE-754 binary16 surface packing/unpacking
// and numerical surface comparison metrics for vane-runner.
package ref

import (
	"encoding/binary"
	"encoding/json"
	"fmt"
	"math"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func mulInt(a, b int) (int, bool) {
	if a == 0 || b == 0 {
		return 0, true
	}
	if a < 0 || b < 0 {
		return 0, false
	}
	if a > math.MaxInt/b {
		return 0, false
	}
	return a * b, true
}

// Tensor is a contiguous 4D NCHW tensor of IEEE-754 binary16 values.
type Tensor struct {
	N, C, H, W int
	Data       []uint16
}

func checkedShapeElems(n, c, h, w int) (int, bool) {
	elems, ok := mulInt(n, c)
	if ok {
		elems, ok = mulInt(elems, h)
	}
	if ok {
		elems, ok = mulInt(elems, w)
	}
	return elems, ok
}

// NewTensor allocates a zero-initialized NCHW binary16 tensor.
func NewTensor(n, c, h, w int) (Tensor, error) {
	if n <= 0 || c <= 0 || h <= 0 || w <= 0 {
		return Tensor{}, fmt.Errorf("invalid tensor dimensions (%d, %d, %d, %d): all must be > 0", n, c, h, w)
	}
	elems, ok := checkedShapeElems(n, c, h, w)
	if !ok {
		return Tensor{}, fmt.Errorf("tensor shape (%d, %d, %d, %d) overflows int", n, c, h, w)
	}
	return Tensor{N: n, C: c, H: h, W: w, Data: make([]uint16, elems)}, nil
}

// Validate checks that Tensor dimensions are positive, do not overflow int, and Data length matches N*C*H*W.
func (t Tensor) Validate() error {
	if t.N <= 0 || t.C <= 0 || t.H <= 0 || t.W <= 0 {
		return fmt.Errorf("invalid tensor shape (%d, %d, %d, %d)", t.N, t.C, t.H, t.W)
	}
	want, ok := checkedShapeElems(t.N, t.C, t.H, t.W)
	if !ok {
		return fmt.Errorf("tensor shape (%d, %d, %d, %d) overflows int", t.N, t.C, t.H, t.W)
	}
	if len(t.Data) != want {
		return fmt.Errorf("tensor data length %d != N*C*H*W (%d)", len(t.Data), want)
	}
	return nil
}

// Index returns the flat index of (n, c, h, w) in NCHW order.
func (t Tensor) Index(n, c, h, w int) int {
	return ((n*t.C+c)*t.H+h)*t.W + w
}

// AlignUp rounds n up to a multiple of align (when align > 0).
func AlignUp(n, align int) int {
	if align <= 0 {
		return n
	}
	rem := n % align
	if rem == 0 {
		return n
	}
	return n + (align - rem)
}

func resolveSurfaceStrides(n, c, h, w, batchStride, planeStride, rowStride int) (bs, ps, rs, span int, err error) {
	minRow := w * 2
	rs = minRow
	if rowStride != 0 {
		rs = rowStride
	}
	if rs < minRow {
		return 0, 0, 0, 0, fmt.Errorf("row_stride %d < width*2 (%d)", rs, minRow)
	}
	minPlane := h * rs
	ps = minPlane
	if planeStride != 0 {
		ps = planeStride
	}
	if ps < minPlane {
		return 0, 0, 0, 0, fmt.Errorf("plane_stride %d < height*row_stride (%d)", ps, minPlane)
	}
	minBatch := c * ps
	bs = minBatch
	if batchStride != 0 {
		bs = batchStride
	}
	if bs < minBatch {
		return 0, 0, 0, 0, fmt.Errorf("batch_stride %d < channels*plane_stride (%d)", bs, minBatch)
	}
	return bs, ps, rs, n * bs, nil
}

// PackSurface packs an (N, C, H, W) fp16 tensor into a strided little-endian byte surface.
// Passing 0 for a stride or totalSize selects the minimum tight value.
func PackSurface(t Tensor, batchStride, planeStride, rowStride, totalSize int) ([]byte, error) {
	if err := t.Validate(); err != nil {
		return nil, err
	}
	bs, ps, rs, span, err := resolveSurfaceStrides(t.N, t.C, t.H, t.W, batchStride, planeStride, rowStride)
	if err != nil {
		return nil, err
	}
	size := span
	if totalSize != 0 {
		size = totalSize
	}
	if size < span {
		return nil, fmt.Errorf("total_size %d < span (%d)", size, span)
	}

	buf := make([]byte, size)
	for ni := 0; ni < t.N; ni++ {
		bOff := ni * bs
		for ci := 0; ci < t.C; ci++ {
			pOff := bOff + ci*ps
			for hi := 0; hi < t.H; hi++ {
				rOff := pOff + hi*rs
				baseIdx := t.Index(ni, ci, hi, 0)
				for wi := 0; wi < t.W; wi++ {
					binary.LittleEndian.PutUint16(buf[rOff+2*wi:], t.Data[baseIdx+wi])
				}
			}
		}
	}
	return buf, nil
}

// UnpackSurface unpacks a strided little-endian fp16 byte surface into an (N, C, H, W) Tensor,
// ignoring any row/plane/batch padding bytes beyond the active elements.
func UnpackSurface(data []byte, n, c, h, w, batchStride, planeStride, rowStride int) (Tensor, error) {
	t, err := NewTensor(n, c, h, w)
	if err != nil {
		return Tensor{}, err
	}
	bs, ps, rs, span, err := resolveSurfaceStrides(n, c, h, w, batchStride, planeStride, rowStride)
	if err != nil {
		return Tensor{}, err
	}
	if len(data) < span {
		return Tensor{}, fmt.Errorf("buffer size %d < required span %d", len(data), span)
	}

	for ni := 0; ni < n; ni++ {
		bOff := ni * bs
		for ci := 0; ci < c; ci++ {
			pOff := bOff + ci*ps
			for hi := 0; hi < h; hi++ {
				rOff := pOff + hi*rs
				baseIdx := t.Index(ni, ci, hi, 0)
				for wi := 0; wi < w; wi++ {
					t.Data[baseIdx+wi] = binary.LittleEndian.Uint16(data[rOff+2*wi:])
				}
			}
		}
	}
	return t, nil
}

// ComparisonResult summarizes elementwise comparison metrics between two fp16 tensors.
type ComparisonResult struct {
	MaxAbsErr           float64
	MaxRelErr           float64
	RMSE                float64
	ExactFP16Count      int
	TotalElements       int
	MaxULPErr           int
	NonfiniteMismatches int
	Passed              bool
}

func jsonFloat(v float64) any {
	if math.IsNaN(v) {
		return "NaN"
	}
	if math.IsInf(v, 1) {
		return "Infinity"
	}
	if math.IsInf(v, -1) {
		return "-Infinity"
	}
	return v
}

// MarshalJSON encodes ComparisonResult with safe handling of non-finite error ratios.
func (c ComparisonResult) MarshalJSON() ([]byte, error) {
	return json.Marshal(map[string]any{
		"max_abs_err":          jsonFloat(c.MaxAbsErr),
		"max_rel_err":          jsonFloat(c.MaxRelErr),
		"rmse":                 jsonFloat(c.RMSE),
		"exact_fp16_count":     c.ExactFP16Count,
		"total_elements":       c.TotalElements,
		"max_ulp_err":          c.MaxULPErr,
		"nonfinite_mismatches": c.NonfiniteMismatches,
		"passed":               c.Passed,
	})
}

// CompareFP16 compares two slices of IEEE-754 binary16 values with abs/rel/RMSE/ULP/non-finite checks.
func CompareFP16(actual, expected []uint16, atol, rtol float64, maxULP *int) (ComparisonResult, error) {
	if len(actual) != len(expected) {
		return ComparisonResult{}, fmt.Errorf("element count mismatch: actual %d != expected %d", len(actual), len(expected))
	}
	total := len(actual)
	if total == 0 {
		return ComparisonResult{Passed: true}, nil
	}

	var maxAbs, maxRel, sqErrSum float64
	var finiteCount, exactCount, maxULPErr, nonfiniteMismatches int
	tolOK := true

	for i := 0; i < total; i++ {
		ah := actual[i]
		eh := expected[i]
		aNaN := fp16.IsNaN(ah)
		eNaN := fp16.IsNaN(eh)
		if aNaN || eNaN {
			if aNaN && eNaN {
				exactCount++
			} else {
				nonfiniteMismatches++
			}
			continue
		}
		aInf := fp16.IsInf(ah, 0)
		eInf := fp16.IsInf(eh, 0)
		if aInf || eInf {
			if aInf && eInf && (ah&0x8000) == (eh&0x8000) {
				exactCount++
			} else {
				nonfiniteMismatches++
			}
			continue
		}

		// Both finite
		finiteCount++
		af := fp16.ToFloat64(ah)
		ef := fp16.ToFloat64(eh)
		if af == ef {
			exactCount++
		}
		diff := math.Abs(af - ef)
		if diff > maxAbs {
			maxAbs = diff
		}
		sqErrSum += diff * diff

		denom := math.Abs(ef)
		var rel float64
		if diff == 0 {
			rel = 0
		} else if denom > 0 {
			rel = diff / denom
		} else {
			rel = math.Inf(1)
		}
		if rel > maxRel {
			maxRel = rel
		}

		ulp := int(fp16.ULPDistance(ah, eh))
		if ulp > maxULPErr {
			maxULPErr = ulp
		}

		if diff > atol+rtol*denom {
			tolOK = false
		}
	}

	rmse := 0.0
	if finiteCount > 0 {
		rmse = math.Sqrt(sqErrSum / float64(finiteCount))
	}
	ulpOK := true
	if maxULP != nil && maxULPErr > *maxULP {
		ulpOK = false
	}

	return ComparisonResult{
		MaxAbsErr:           maxAbs,
		MaxRelErr:           maxRel,
		RMSE:                rmse,
		ExactFP16Count:      exactCount,
		TotalElements:       total,
		MaxULPErr:           maxULPErr,
		NonfiniteMismatches: nonfiniteMismatches,
		Passed:              nonfiniteMismatches == 0 && tolOK && ulpOK,
	}, nil
}

// CompareFP16Bytes compares two raw little-endian fp16 byte slices.
func CompareFP16Bytes(actual, expected []byte, atol, rtol float64, maxULP *int) (ComparisonResult, error) {
	if len(actual) != len(expected) {
		return ComparisonResult{}, fmt.Errorf("byte length mismatch: actual %d != expected %d", len(actual), len(expected))
	}
	aVals, err := fp16.DecodeLE(actual)
	if err != nil {
		return ComparisonResult{}, err
	}
	eVals, err := fp16.DecodeLE(expected)
	if err != nil {
		return ComparisonResult{}, err
	}
	return CompareFP16(aVals, eVals, atol, rtol, maxULP)
}
