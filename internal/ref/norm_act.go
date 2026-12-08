package ref

import (
	"fmt"
	"math"

	"github.com/aurora-silicon/vane/internal/fp16"
)

const (
	// DefaultSeluAlpha is the ONNX default alpha parameter for Selu.
	DefaultSeluAlpha = 1.6732632423543772
	// DefaultSeluGamma is the ONNX default gamma parameter for Selu.
	DefaultSeluGamma = 1.0507009873554805
)

func normalizeAxis4D(op string, axis int) (int, error) {
	norm := axis
	if norm < 0 {
		norm += 4
	}
	if norm < 0 || norm > 3 {
		return 0, fmt.Errorf("%s: axis %d out of range -4..3", op, axis)
	}
	return norm, nil
}

// InstanceNormalization evaluates ONNX InstanceNormalization over spatial dimensions
// (H, W) per (n, c) in float64 and rounds each output to IEEE-754 binary16.
// scale and bias must each have length x.C, and eps must be finite and >= 0.
func InstanceNormalization(x Tensor, scale, bias []uint16, eps float64) (Tensor, error) {
	if err := validateTensorChecked("instance_norm", "input", x); err != nil {
		return Tensor{}, err
	}
	if len(scale) != x.C {
		return Tensor{}, fmt.Errorf("instance_norm: scale length %d != C (%d)", len(scale), x.C)
	}
	if len(bias) != x.C {
		return Tensor{}, fmt.Errorf("instance_norm: bias length %d != C (%d)", len(bias), x.C)
	}
	if math.IsNaN(eps) || math.IsInf(eps, 0) || eps < 0 {
		return Tensor{}, fmt.Errorf("instance_norm: eps must be finite and >= 0 (got %g)", eps)
	}

	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}

	hw := x.H * x.W
	hwF := float64(hw)
	for n := 0; n < x.N; n++ {
		for c := 0; c < x.C; c++ {
			base := x.Index(n, c, 0, 0)
			sum := 0.0
			for p := 0; p < hw; p++ {
				sum += fp16.ToFloat64(x.Data[base+p])
			}
			mean := sum / hwF

			varSum := 0.0
			for p := 0; p < hw; p++ {
				d := fp16.ToFloat64(x.Data[base+p]) - mean
				varSum += d * d
			}
			variance := varSum / hwF
			denom := math.Sqrt(variance + eps)

			sc := fp16.ToFloat64(scale[c])
			bi := fp16.ToFloat64(bias[c])
			for p := 0; p < hw; p++ {
				xv := fp16.ToFloat64(x.Data[base+p])
				y := ((xv-mean)/denom)*sc + bi
				out.Data[base+p] = fp16.FromFloat64(y)
			}
		}
	}
	return out, nil
}

// GroupNormalization evaluates ONNX GroupNormalization (opset 18 and opset 21) over
// (x.C/numGroups, H, W) per (n, g) in float64 and rounds outputs to binary16.
// numGroups must be >= 1 and divide x.C; eps must be finite and >= 0.
// Both per-channel scale/bias (len == x.C, opset 21) and per-group scale/bias
// (len == numGroups, opset 18) are accepted, provided len(scale) == len(bias).
func GroupNormalization(x Tensor, scale, bias []uint16, numGroups int, eps float64) (Tensor, error) {
	if err := validateTensorChecked("group_norm", "input", x); err != nil {
		return Tensor{}, err
	}
	if numGroups < 1 {
		return Tensor{}, fmt.Errorf("group_norm: num_groups=%d must be >= 1", numGroups)
	}
	if x.C%numGroups != 0 {
		return Tensor{}, fmt.Errorf("group_norm: channels C=%d not divisible by num_groups=%d", x.C, numGroups)
	}
	if math.IsNaN(eps) || math.IsInf(eps, 0) || eps < 0 {
		return Tensor{}, fmt.Errorf("group_norm: eps must be finite and >= 0 (got %g)", eps)
	}
	if len(scale) != len(bias) {
		return Tensor{}, fmt.Errorf("group_norm: scale length %d != bias length %d", len(scale), len(bias))
	}
	if len(scale) != x.C && len(scale) != numGroups {
		return Tensor{}, fmt.Errorf("group_norm: scale/bias length %d must be C (%d) or num_groups (%d)", len(scale), x.C, numGroups)
	}
	perChannel := len(scale) == x.C

	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}

	chPerGroup := x.C / numGroups
	hw := x.H * x.W
	groupElemsF := float64(chPerGroup * hw)

	for n := 0; n < x.N; n++ {
		for g := 0; g < numGroups; g++ {
			cStart := g * chPerGroup
			cEnd := cStart + chPerGroup

			sum := 0.0
			for c := cStart; c < cEnd; c++ {
				base := x.Index(n, c, 0, 0)
				for p := 0; p < hw; p++ {
					sum += fp16.ToFloat64(x.Data[base+p])
				}
			}
			mean := sum / groupElemsF

			varSum := 0.0
			for c := cStart; c < cEnd; c++ {
				base := x.Index(n, c, 0, 0)
				for p := 0; p < hw; p++ {
					d := fp16.ToFloat64(x.Data[base+p]) - mean
					varSum += d * d
				}
			}
			variance := varSum / groupElemsF
			denom := math.Sqrt(variance + eps)

			for c := cStart; c < cEnd; c++ {
				paramIdx := g
				if perChannel {
					paramIdx = c
				}
				sc := fp16.ToFloat64(scale[paramIdx])
				bi := fp16.ToFloat64(bias[paramIdx])
				base := x.Index(n, c, 0, 0)
				for p := 0; p < hw; p++ {
					xv := fp16.ToFloat64(x.Data[base+p])
					y := ((xv-mean)/denom)*sc + bi
					out.Data[base+p] = fp16.FromFloat64(y)
				}
			}
		}
	}
	return out, nil
}

// GlobalMaxPool reduces x over spatial dimensions (H, W) producing shape (N, C, 1, 1).
// NaN propagation matches EvalPool / EvalReduce (any NaN in a spatial plane yields NaN).
func GlobalMaxPool(x Tensor) (Tensor, error) {
	if err := validateTensorChecked("global_max_pool", "input", x); err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(x.N, x.C, 1, 1)
	if err != nil {
		return Tensor{}, err
	}

	hw := x.H * x.W
	for n := 0; n < x.N; n++ {
		for c := 0; c < x.C; c++ {
			base := x.Index(n, c, 0, 0)
			best := math.Inf(-1)
			first := true
			for p := 0; p < hw; p++ {
				v := fp16.ToFloat64(x.Data[base+p])
				if first || v > best || math.IsNaN(v) {
					best = v
					first = false
				}
			}
			out.Data[out.Index(n, c, 0, 0)] = fp16.FromFloat64(best)
		}
	}
	return out, nil
}

// LogSoftmax evaluates numerically stable ONNX LogSoftmax along axis (in [-4, 3])
// in float64 and rounds outputs to binary16.
func LogSoftmax(x Tensor, axis int) (Tensor, error) {
	if err := validateTensorChecked("log_softmax", "input", x); err != nil {
		return Tensor{}, err
	}
	normAxis, err := normalizeAxis4D("log_softmax", axis)
	if err != nil {
		return Tensor{}, err
	}

	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}

	inShape := [4]int{x.N, x.C, x.H, x.W}
	axisDim := inShape[normAxis]
	outerShape := inShape
	outerShape[normAxis] = 1

	vals := make([]float64, axisDim)
	for on := 0; on < outerShape[0]; on++ {
		for oc := 0; oc < outerShape[1]; oc++ {
			for oh := 0; oh < outerShape[2]; oh++ {
				for ow := 0; ow < outerShape[3]; ow++ {
					idx := [4]int{on, oc, oh, ow}
					maxVal := math.Inf(-1)
					first := true
					for k := 0; k < axisDim; k++ {
						idx[normAxis] = k
						v := fp16.ToFloat64(x.Data[x.Index(idx[0], idx[1], idx[2], idx[3])])
						vals[k] = v
						if first || v > maxVal || math.IsNaN(v) {
							maxVal = v
							first = false
						}
					}

					sumExp := 0.0
					for k := 0; k < axisDim; k++ {
						sumExp += math.Exp(vals[k] - maxVal)
					}
					logSumExp := math.Log(sumExp)

					for k := 0; k < axisDim; k++ {
						idx[normAxis] = k
						y := vals[k] - maxVal - logSumExp
						out.Data[out.Index(idx[0], idx[1], idx[2], idx[3])] = fp16.FromFloat64(y)
					}
				}
			}
		}
	}
	return out, nil
}

// HardSwish evaluates ONNX HardSwish: y = x * clip(x/6 + 0.5, 0, 1) in float64
// and rounds each output to binary16.
func HardSwish(x Tensor) (Tensor, error) {
	if err := validateTensorChecked("hard_swish", "input", x); err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range x.Data {
		v := fp16.ToFloat64(h)
		t := v/6.0 + 0.5
		if t < 0.0 {
			t = 0.0
		} else if t > 1.0 {
			t = 1.0
		}
		out.Data[i] = fp16.FromFloat64(v * t)
	}
	return out, nil
}

// Mish evaluates ONNX Mish: y = x * tanh(ln(1 + exp(x))) using a numerically stable
// softplus (for x > 20, softplus(x) = x) in float64 and rounds each output to binary16.
func Mish(x Tensor) (Tensor, error) {
	if err := validateTensorChecked("mish", "input", x); err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range x.Data {
		v := fp16.ToFloat64(h)
		var sp float64
		if v > 20.0 {
			sp = v
		} else {
			sp = math.Log1p(math.Exp(v))
		}
		out.Data[i] = fp16.FromFloat64(v * math.Tanh(sp))
	}
	return out, nil
}

// PRelu evaluates ONNX PRelu with 4D NCHW NumPy broadcasting via broadcastShape2:
// y = x * slope if x < 0, else x, computed in float64 and rounded to binary16.
func PRelu(x, slope Tensor) (Tensor, error) {
	if err := validateTensorChecked("prelu", "input", x); err != nil {
		return Tensor{}, err
	}
	if err := validateTensorChecked("prelu", "slope", slope); err != nil {
		return Tensor{}, err
	}
	outN, outC, outH, outW, err := broadcastShape2("prelu", x, slope)
	if err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(outN, outC, outH, outW)
	if err != nil {
		return Tensor{}, err
	}

	for n := 0; n < outN; n++ {
		xn, sn := n, n
		if x.N == 1 {
			xn = 0
		}
		if slope.N == 1 {
			sn = 0
		}
		for c := 0; c < outC; c++ {
			xc, sc := c, c
			if x.C == 1 {
				xc = 0
			}
			if slope.C == 1 {
				sc = 0
			}
			for h := 0; h < outH; h++ {
				xh, sh := h, h
				if x.H == 1 {
					xh = 0
				}
				if slope.H == 1 {
					sh = 0
				}
				xRow := x.Index(xn, xc, xh, 0)
				sRow := slope.Index(sn, sc, sh, 0)
				oRow := out.Index(n, c, h, 0)
				for w := 0; w < outW; w++ {
					xw, sw := w, w
					if x.W == 1 {
						xw = 0
					}
					if slope.W == 1 {
						sw = 0
					}
					xv := fp16.ToFloat64(x.Data[xRow+xw])
					y := xv
					if xv < 0.0 {
						sv := fp16.ToFloat64(slope.Data[sRow+sw])
						y = xv * sv
					}
					out.Data[oRow+w] = fp16.FromFloat64(y)
				}
			}
		}
	}
	return out, nil
}

// Selu evaluates ONNX Selu in float64 and rounds outputs to binary16:
// y = gamma * x for x > 0, and gamma * (alpha * exp(x) - alpha) for x <= 0.
// Fails closed if alpha or gamma is NaN or Inf.
func Selu(x Tensor, alpha, gamma float64) (Tensor, error) {
	if err := validateTensorChecked("selu", "input", x); err != nil {
		return Tensor{}, err
	}
	if math.IsNaN(alpha) || math.IsInf(alpha, 0) {
		return Tensor{}, fmt.Errorf("selu: alpha must be finite (got %g)", alpha)
	}
	if math.IsNaN(gamma) || math.IsInf(gamma, 0) {
		return Tensor{}, fmt.Errorf("selu: gamma must be finite (got %g)", gamma)
	}
	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range x.Data {
		v := fp16.ToFloat64(h)
		var y float64
		if math.IsNaN(v) {
			y = v
		} else if v > 0.0 {
			y = gamma * v
		} else {
			y = gamma * (alpha * math.Expm1(v))
		}
		out.Data[i] = fp16.FromFloat64(y)
	}
	return out, nil
}

// Celu evaluates ONNX Celu in float64 and rounds outputs to binary16:
// y = max(0, x) + min(0, alpha * (exp(x/alpha) - 1)).
// Fails closed if alpha is <= 0, NaN, or Inf.
func Celu(x Tensor, alpha float64) (Tensor, error) {
	if err := validateTensorChecked("celu", "input", x); err != nil {
		return Tensor{}, err
	}
	if math.IsNaN(alpha) || math.IsInf(alpha, 0) || alpha <= 0.0 {
		return Tensor{}, fmt.Errorf("celu: alpha must be finite and > 0 (got %g)", alpha)
	}
	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range x.Data {
		v := fp16.ToFloat64(h)
		var y float64
		if math.IsNaN(v) {
			y = v
		} else if v > 0.0 {
			y = v
		} else {
			y = alpha * math.Expm1(v/alpha)
		}
		out.Data[i] = fp16.FromFloat64(y)
	}
	return out, nil
}

// Softsign evaluates ONNX Softsign: y = x / (1 + |x|) in float64 and rounds outputs to binary16.
func Softsign(x Tensor) (Tensor, error) {
	if err := validateTensorChecked("softsign", "input", x); err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range x.Data {
		v := fp16.ToFloat64(h)
		out.Data[i] = fp16.FromFloat64(v / (1.0 + math.Abs(v)))
	}
	return out, nil
}

// Shrink evaluates ONNX Shrink in float64 and rounds outputs to binary16:
// if x < -lambd -> x + bias; if x > lambd -> x - bias; else 0 (NaN propagates).
// Fails closed if bias or lambd is NaN/Inf or lambd < 0.
func Shrink(x Tensor, bias, lambd float64) (Tensor, error) {
	if err := validateTensorChecked("shrink", "input", x); err != nil {
		return Tensor{}, err
	}
	if math.IsNaN(bias) || math.IsInf(bias, 0) {
		return Tensor{}, fmt.Errorf("shrink: bias must be finite (got %g)", bias)
	}
	if math.IsNaN(lambd) || math.IsInf(lambd, 0) || lambd < 0.0 {
		return Tensor{}, fmt.Errorf("shrink: lambd must be finite and >= 0 (got %g)", lambd)
	}
	out, err := NewTensor(x.N, x.C, x.H, x.W)
	if err != nil {
		return Tensor{}, err
	}
	for i, h := range x.Data {
		v := fp16.ToFloat64(h)
		var y float64
		if math.IsNaN(v) {
			y = v
		} else if v < -lambd {
			y = v + bias
		} else if v > lambd {
			y = v - bias
		} else {
			y = 0.0
		}
		out.Data[i] = fp16.FromFloat64(y)
	}
	return out, nil
}

// Gather performs a static 1D index gather along normalized axis in [-4, 3],
// preserving exact IEEE-754 binary16 bit patterns. Negative indices are normalized
// by adding the axis dimension; any out-of-range index, invalid axis, empty indices,
// or output shape overflow fails closed.
func Gather(data Tensor, axis int, indices []int) (Tensor, error) {
	if err := validateTensorChecked("gather", "data", data); err != nil {
		return Tensor{}, err
	}
	normAxis, err := normalizeAxis4D("gather", axis)
	if err != nil {
		return Tensor{}, err
	}
	if len(indices) == 0 {
		return Tensor{}, fmt.Errorf("gather: indices must be non-empty")
	}

	inShape := [4]int{data.N, data.C, data.H, data.W}
	axisDim := inShape[normAxis]
	normIdx := make([]int, len(indices))
	for i, raw := range indices {
		if raw < -axisDim || raw >= axisDim {
			return Tensor{}, fmt.Errorf("gather: indices[%d]=%d out of range [%d, %d) for axis %d dim %d",
				i, raw, -axisDim, axisDim, normAxis, axisDim)
		}
		if raw < 0 {
			raw += axisDim
		}
		normIdx[i] = raw
	}

	outShape := inShape
	outShape[normAxis] = len(indices)
	if _, ok := checkedShapeElems(outShape[0], outShape[1], outShape[2], outShape[3]); !ok {
		return Tensor{}, fmt.Errorf("gather: output tensor shape (%d,%d,%d,%d) overflows int",
			outShape[0], outShape[1], outShape[2], outShape[3])
	}
	out, err := NewTensor(outShape[0], outShape[1], outShape[2], outShape[3])
	if err != nil {
		return Tensor{}, err
	}

	for on := 0; on < out.N; on++ {
		for oc := 0; oc < out.C; oc++ {
			for oh := 0; oh < out.H; oh++ {
				for ow := 0; ow < out.W; ow++ {
					inIdx := [4]int{on, oc, oh, ow}
					inIdx[normAxis] = normIdx[inIdx[normAxis]]
					out.Data[out.Index(on, oc, oh, ow)] = data.Data[data.Index(inIdx[0], inIdx[1], inIdx[2], inIdx[3])]
				}
			}
		}
	}
	return out, nil
}
