package ref

import (
	"fmt"
	"math"
	"strings"

	"github.com/aurora-silicon/vane/internal/fp16"
)

const (
	fp16False uint16 = fp16.PosZero // 0.0 (0x0000)
	fp16True  uint16 = 0x3c00       // 1.0 (0x3c00)

	// maxExactFP16ArgIndexDim is the largest axis length allowed for ArgMax/ArgMin
	// when indices are represented in IEEE-754 binary16. Integers 0..2048 are all
	// exact in binary16, whereas 2049 cannot be represented without rounding.
	maxExactFP16ArgIndexDim = 2048
)

// CompareOp selects an elementwise IEEE-754 comparison operator.
type CompareOp string

const (
	CompareEqual          CompareOp = "equal"
	CompareGreater        CompareOp = "greater"
	CompareLess           CompareOp = "less"
	CompareGreaterOrEqual CompareOp = "greater_or_equal"
	CompareLessOrEqual    CompareOp = "less_or_equal"
)

// LogicalOp selects an elementwise binary boolean operator.
type LogicalOp string

const (
	LogicalAnd LogicalOp = "and"
	LogicalOr  LogicalOp = "or"
	LogicalXor LogicalOp = "xor"
)

func validateTensorChecked(op, role string, x Tensor) error {
	if err := x.Validate(); err != nil {
		return fmt.Errorf("%s %s: %w", op, role, err)
	}
	if elems, ok := checkedShapeElems(x.N, x.C, x.H, x.W); !ok || len(x.Data) != elems {
		return fmt.Errorf("%s %s: tensor shape (%d,%d,%d,%d) overflows int", op, role, x.N, x.C, x.H, x.W)
	}
	return nil
}

func broadcastShape2(op string, a, b Tensor) (n, c, h, w int, err error) {
	n, err = broadcastAxis(a.N, b.N, "N")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	c, err = broadcastAxis(a.C, b.C, "C")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	h, err = broadcastAxis(a.H, b.H, "H")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	w, err = broadcastAxis(a.W, b.W, "W")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	if _, ok := checkedShapeElems(n, c, h, w); !ok {
		return 0, 0, 0, 0, fmt.Errorf("%s: broadcast output shape (%d,%d,%d,%d) overflows int", op, n, c, h, w)
	}
	return n, c, h, w, nil
}

func broadcastShape3(op string, a, b, c Tensor) (n, ch, h, w int, err error) {
	abN, abC, abH, abW, err := broadcastShape2(op, a, b)
	if err != nil {
		return 0, 0, 0, 0, err
	}
	n, err = broadcastAxis(abN, c.N, "N")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	ch, err = broadcastAxis(abC, c.C, "C")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	h, err = broadcastAxis(abH, c.H, "H")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	w, err = broadcastAxis(abW, c.W, "W")
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("%s: %w", op, err)
	}
	if _, ok := checkedShapeElems(n, ch, h, w); !ok {
		return 0, 0, 0, 0, fmt.Errorf("%s: broadcast output shape (%d,%d,%d,%d) overflows int", op, n, ch, h, w)
	}
	return n, ch, h, w, nil
}

func normalizeCompareOp(op CompareOp) (CompareOp, error) {
	switch strings.ToLower(strings.TrimSpace(string(op))) {
	case "equal":
		return CompareEqual, nil
	case "greater":
		return CompareGreater, nil
	case "less":
		return CompareLess, nil
	case "greater_or_equal", "greaterorequal":
		return CompareGreaterOrEqual, nil
	case "less_or_equal", "lessorequal":
		return CompareLessOrEqual, nil
	default:
		return "", fmt.Errorf("compare: unsupported op %q", op)
	}
}

func normalizeLogicalOp(op LogicalOp) (LogicalOp, error) {
	switch strings.ToLower(strings.TrimSpace(string(op))) {
	case "and":
		return LogicalAnd, nil
	case "or":
		return LogicalOr, nil
	case "xor":
		return LogicalXor, nil
	default:
		return "", fmt.Errorf("logical: unsupported op %q", op)
	}
}

// fp16Truthy reports whether an FP16-encoded boolean/mask element is true under
// IEEE-754 non-zero semantics (v != 0.0): +0.0 (0x0000) and -0.0 (0x8000) are
// false; every non-zero finite value, ±Inf, and NaN is true.
func fp16Truthy(h uint16) bool {
	return fp16.ToFloat64(h) != 0
}

func boolToFP16(b bool) uint16 {
	if b {
		return fp16True
	}
	return fp16False
}

// Compare evaluates elementwise ONNX comparison operators (equal, greater, less,
// greater_or_equal, less_or_equal) with full 4D NCHW NumPy/ONNX broadcasting.
// Strict IEEE-754 float semantics apply: NaN compares false for all 5 ops,
// -0.0 == +0.0 is true, and ±Inf follow IEEE-754 ordering. Results are encoded
// as FP16 masks: 1.0 (0x3c00) for true and 0.0 (0x0000) for false.
func Compare(a, b Tensor, op CompareOp) (Tensor, error) {
	normOp, err := normalizeCompareOp(op)
	if err != nil {
		return Tensor{}, err
	}
	if err := validateTensorChecked(string(normOp), "input a", a); err != nil {
		return Tensor{}, err
	}
	if err := validateTensorChecked(string(normOp), "input b", b); err != nil {
		return Tensor{}, err
	}
	outN, outC, outH, outW, err := broadcastShape2(string(normOp), a, b)
	if err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(outN, outC, outH, outW)
	if err != nil {
		return Tensor{}, err
	}

	for n := 0; n < outN; n++ {
		an, bn := n, n
		if a.N == 1 {
			an = 0
		}
		if b.N == 1 {
			bn = 0
		}
		for c := 0; c < outC; c++ {
			ac, bc := c, c
			if a.C == 1 {
				ac = 0
			}
			if b.C == 1 {
				bc = 0
			}
			for h := 0; h < outH; h++ {
				ah, bh := h, h
				if a.H == 1 {
					ah = 0
				}
				if b.H == 1 {
					bh = 0
				}
				aRow := a.Index(an, ac, ah, 0)
				bRow := b.Index(bn, bc, bh, 0)
				oRow := out.Index(n, c, h, 0)
				for w := 0; w < outW; w++ {
					aw, bw := w, w
					if a.W == 1 {
						aw = 0
					}
					if b.W == 1 {
						bw = 0
					}
					av := fp16.ToFloat64(a.Data[aRow+aw])
					bv := fp16.ToFloat64(b.Data[bRow+bw])
					var res bool
					switch normOp {
					case CompareEqual:
						res = av == bv
					case CompareGreater:
						res = av > bv
					case CompareLess:
						res = av < bv
					case CompareGreaterOrEqual:
						res = av >= bv
					case CompareLessOrEqual:
						res = av <= bv
					}
					out.Data[oRow+w] = boolToFP16(res)
				}
			}
		}
	}
	return out, nil
}

// LogicalBin evaluates elementwise ONNX binary logical ops (and, or, xor) over
// FP16-encoded boolean tensors with full 4D NCHW NumPy/ONNX broadcasting.
// Inputs use IEEE-754 non-zero truthiness (v != 0.0: +0.0 and -0.0 are false;
// non-zero finite values, ±Inf, and NaN are true). Outputs are encoded as FP16
// masks: 1.0 (0x3c00) for true and 0.0 (0x0000) for false.
func LogicalBin(a, b Tensor, op LogicalOp) (Tensor, error) {
	normOp, err := normalizeLogicalOp(op)
	if err != nil {
		return Tensor{}, err
	}
	if err := validateTensorChecked(string(normOp), "input a", a); err != nil {
		return Tensor{}, err
	}
	if err := validateTensorChecked(string(normOp), "input b", b); err != nil {
		return Tensor{}, err
	}
	outN, outC, outH, outW, err := broadcastShape2(string(normOp), a, b)
	if err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(outN, outC, outH, outW)
	if err != nil {
		return Tensor{}, err
	}

	for n := 0; n < outN; n++ {
		an, bn := n, n
		if a.N == 1 {
			an = 0
		}
		if b.N == 1 {
			bn = 0
		}
		for c := 0; c < outC; c++ {
			ac, bc := c, c
			if a.C == 1 {
				ac = 0
			}
			if b.C == 1 {
				bc = 0
			}
			for h := 0; h < outH; h++ {
				ah, bh := h, h
				if a.H == 1 {
					ah = 0
				}
				if b.H == 1 {
					bh = 0
				}
				aRow := a.Index(an, ac, ah, 0)
				bRow := b.Index(bn, bc, bh, 0)
				oRow := out.Index(n, c, h, 0)
				for w := 0; w < outW; w++ {
					aw, bw := w, w
					if a.W == 1 {
						aw = 0
					}
					if b.W == 1 {
						bw = 0
					}
					at := fp16Truthy(a.Data[aRow+aw])
					bt := fp16Truthy(b.Data[bRow+bw])
					var res bool
					switch normOp {
					case LogicalAnd:
						res = at && bt
					case LogicalOr:
						res = at || bt
					case LogicalXor:
						res = at != bt
					}
					out.Data[oRow+w] = boolToFP16(res)
				}
			}
		}
	}
	return out, nil
}

// LogicalNot evaluates elementwise ONNX Not over an FP16-encoded boolean tensor
// using IEEE-754 non-zero truthiness (v != 0.0). Outputs are 1.0 (0x3c00) for
// true and 0.0 (0x0000) for false.
func LogicalNot(a Tensor) (Tensor, error) {
	if err := validateTensorChecked("not", "input", a); err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(a.N, a.C, a.H, a.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range a.Data {
		out.Data[i] = boolToFP16(!fp16Truthy(h))
	}
	return out, nil
}

// Where evaluates ONNX Where(cond, x, y) with full 3-way 4D NCHW NumPy/ONNX
// broadcasting across (cond, x, y). Exact binary16 uint16 bit patterns are
// selected directly from x (when cond is truthy) or y (when cond is false,
// including -0.0) without arithmetic blending, so ±Inf and NaN in the
// unselected branch never contaminate the selected branch.
func Where(cond, x, y Tensor) (Tensor, error) {
	if err := validateTensorChecked("where", "cond", cond); err != nil {
		return Tensor{}, err
	}
	if err := validateTensorChecked("where", "x", x); err != nil {
		return Tensor{}, err
	}
	if err := validateTensorChecked("where", "y", y); err != nil {
		return Tensor{}, err
	}
	outN, outC, outH, outW, err := broadcastShape3("where", cond, x, y)
	if err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(outN, outC, outH, outW)
	if err != nil {
		return Tensor{}, err
	}

	for n := 0; n < outN; n++ {
		cn, xn, yn := n, n, n
		if cond.N == 1 {
			cn = 0
		}
		if x.N == 1 {
			xn = 0
		}
		if y.N == 1 {
			yn = 0
		}
		for c := 0; c < outC; c++ {
			cc, xc, yc := c, c, c
			if cond.C == 1 {
				cc = 0
			}
			if x.C == 1 {
				xc = 0
			}
			if y.C == 1 {
				yc = 0
			}
			for h := 0; h < outH; h++ {
				ch, xh, yh := h, h, h
				if cond.H == 1 {
					ch = 0
				}
				if x.H == 1 {
					xh = 0
				}
				if y.H == 1 {
					yh = 0
				}
				cRow := cond.Index(cn, cc, ch, 0)
				xRow := x.Index(xn, xc, xh, 0)
				yRow := y.Index(yn, yc, yh, 0)
				oRow := out.Index(n, c, h, 0)
				for w := 0; w < outW; w++ {
					cw, xw, yw := w, w, w
					if cond.W == 1 {
						cw = 0
					}
					if x.W == 1 {
						xw = 0
					}
					if y.W == 1 {
						yw = 0
					}
					if fp16Truthy(cond.Data[cRow+cw]) {
						out.Data[oRow+w] = x.Data[xRow+xw]
					} else {
						out.Data[oRow+w] = y.Data[yRow+yw]
					}
				}
			}
		}
	}
	return out, nil
}

func argExtremum(x Tensor, axis int, keepDims, selectLastIndex, isMax bool) (Tensor, error) {
	opName := "argmin"
	if isMax {
		opName = "argmax"
	}
	if err := validateTensorChecked(opName, "input", x); err != nil {
		return Tensor{}, err
	}
	normAxis := axis
	if normAxis < 0 {
		normAxis += 4
	}
	if normAxis < 0 || normAxis > 3 {
		return Tensor{}, fmt.Errorf("%s: axis %d out of range -4..3", opName, axis)
	}
	if !keepDims {
		return Tensor{}, fmt.Errorf("%s: keepdims=false is not supported for 4D NCHW Tensor (output rank 3 cannot be represented); pass keepDims=true", opName)
	}

	inShape := [4]int{x.N, x.C, x.H, x.W}
	axisDim := inShape[normAxis]
	if axisDim > maxExactFP16ArgIndexDim {
		return Tensor{}, fmt.Errorf("%s: axis %d length %d exceeds exact fp16 integer range (%d)", opName, normAxis, axisDim, maxExactFP16ArgIndexDim)
	}

	outShape := inShape
	outShape[normAxis] = 1
	out, err := NewTensor(outShape[0], outShape[1], outShape[2], outShape[3])
	if err != nil {
		return Tensor{}, err
	}

	for on := 0; on < out.N; on++ {
		for oc := 0; oc < out.C; oc++ {
			for oh := 0; oh < out.H; oh++ {
				for ow := 0; ow < out.W; ow++ {
					idx := [4]int{on, oc, oh, ow}
					idx[normAxis] = 0
					firstFlat := x.Index(idx[0], idx[1], idx[2], idx[3])
					firstBits := x.Data[firstFlat]
					if fp16.IsNaN(firstBits) {
						return Tensor{}, fmt.Errorf("%s: input contains NaN at flat index %d (NaN ordering is undefined)", opName, firstFlat)
					}
					bestVal := fp16.ToFloat64(firstBits)
					bestIdx := 0

					for k := 1; k < axisDim; k++ {
						idx[normAxis] = k
						flat := x.Index(idx[0], idx[1], idx[2], idx[3])
						bits := x.Data[flat]
						if fp16.IsNaN(bits) {
							return Tensor{}, fmt.Errorf("%s: input contains NaN at flat index %d (NaN ordering is undefined)", opName, flat)
						}
						v := fp16.ToFloat64(bits)
						var better bool
						if isMax {
							if selectLastIndex {
								better = v >= bestVal
							} else {
								better = v > bestVal
							}
						} else {
							if selectLastIndex {
								better = v <= bestVal
							} else {
								better = v < bestVal
							}
						}
						if better {
							bestVal = v
							bestIdx = k
						}
					}
					out.Data[out.Index(on, oc, oh, ow)] = fp16.FromFloat64(float64(bestIdx))
				}
			}
		}
	}
	return out, nil
}

// ArgMax computes the index of the maximum element along axis (in {-4..3},
// normalized to 0..3) and stores each index as an exact FP16 value.
//
// Semantics:
//   - keepDims must be true (output axis dim becomes 1; 4D Tensor cannot drop rank to 3D).
//   - Fails closed if the reduced axis dimension exceeds 2048 (indices > 2048 are not
//     all exactly representable in binary16).
//   - Fails closed if any input element is NaN (ONNX leaves NaN index ordering unspecified).
//   - Ties follow selectLastIndex: false keeps the first maximum (v > best), true keeps
//     the last maximum (v >= best). -0.0 and +0.0 compare equal as ties.
//   - ±Inf follow IEEE-754 ordering.
func ArgMax(x Tensor, axis int, keepDims, selectLastIndex bool) (Tensor, error) {
	return argExtremum(x, axis, keepDims, selectLastIndex, true)
}

// ArgMin computes the index of the minimum element along axis (in {-4..3},
// normalized to 0..3) and stores each index as an exact FP16 value.
//
// Semantics match ArgMax with minimum comparisons (v < best for selectLastIndex=false,
// v <= best for selectLastIndex=true), keepDims=true requirement, axis length <= 2048
// exact-FP16 bound, and fail-closed NaN rejection.
func ArgMin(x Tensor, axis int, keepDims, selectLastIndex bool) (Tensor, error) {
	return argExtremum(x, axis, keepDims, selectLastIndex, false)
}

func castToInt(x Tensor, target string, minVal, maxVal float64) (Tensor, error) {
	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range x.Data {
		if !fp16.IsFinite(h) {
			return Tensor{}, fmt.Errorf("cast to %s: non-finite fp16 value 0x%04x at flat index %d", target, h, i)
		}
		tr := math.Trunc(fp16.ToFloat64(h))
		if tr == 0 {
			tr = 0 // canonicalize -0.0 -> +0.0 for integer targets
		}
		if tr < minVal || tr > maxVal {
			return Tensor{}, fmt.Errorf("cast to %s: truncated value %g at flat index %d outside range [%g, %g]", target, tr, i, minVal, maxVal)
		}
		// Every truncated finite binary16 value is exact in binary16:
		// |v| < 1024 truncates to an integer in [-1023, 1023], and |v| >= 1024 is already an integer.
		u := fp16.FromFloat64(tr)
		if u == fp16.NegZero {
			u = fp16.PosZero
		}
		out.Data[i] = u
	}
	return out, nil
}

// Cast converts an FP16 tensor according to ONNX Cast semantics within the FP16
// tensor domain used on ANE:
//   - "fp16", "float16": exact bit-preserving copy.
//   - "fp32", "float", "float32": fp16 -> float32 -> fp16 round-trip (exact for all finite/zero/±Inf values).
//   - "bool": FP16 mask 1.0 (0x3c00) for v != 0.0 and 0.0 (0x0000) for ±0.0.
//   - "int8", "uint8", "int16", "int32", "int64": truncates toward zero (matching ONNX
//     float-to-integer Cast), canonicalizes -0.0 to +0.0, fails closed on non-finite
//     (±Inf / NaN) inputs, and fails closed if the truncated integer lies outside the
//     signed/unsigned target integer range (rather than silently wrapping or saturating).
//     Because every truncated finite binary16 value is exactly representable in binary16,
//     the resulting FP16 representation is exact.
//
// Unsupported target type names fail closed with an error.
func Cast(x Tensor, to string) (Tensor, error) {
	if err := validateTensorChecked("cast", "input", x); err != nil {
		return Tensor{}, err
	}
	switch strings.ToLower(strings.TrimSpace(to)) {
	case "fp16", "float16":
		out, err := NewTensor(x.N, x.C, x.H, x.W)
		if err != nil {
			return Tensor{}, err
		}
		copy(out.Data, x.Data)
		return out, nil
	case "fp32", "float", "float32":
		out, err := NewTensor(x.N, x.C, x.H, x.W)
		if err != nil {
			return Tensor{}, err
		}
		for i, h := range x.Data {
			out.Data[i] = fp16.FromFloat32(fp16.ToFloat32(h))
		}
		return out, nil
	case "bool":
		out, err := NewTensor(x.N, x.C, x.H, x.W)
		if err != nil {
			return Tensor{}, err
		}
		for i, h := range x.Data {
			out.Data[i] = boolToFP16(fp16Truthy(h))
		}
		return out, nil
	case "int8":
		return castToInt(x, "int8", -128, 127)
	case "uint8":
		return castToInt(x, "uint8", 0, 255)
	case "int16":
		return castToInt(x, "int16", -32768, 32767)
	case "int32":
		return castToInt(x, "int32", -2147483648, 2147483647)
	case "int64":
		return castToInt(x, "int64", -9223372036854775808.0, 9223372036854775808.0)
	default:
		return Tensor{}, fmt.Errorf("cast: unsupported target type %q", to)
	}
}
