package ref

import (
	"fmt"
	"math"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func addInt(a, b int) (int, bool) {
	if (b > 0 && a > math.MaxInt-b) || (b < 0 && a < math.MinInt-b) {
		return 0, false
	}
	return a + b, true
}

func subInt(a, b int) (int, bool) {
	if (b < 0 && a > math.MaxInt+b) || (b > 0 && a < math.MinInt+b) {
		return 0, false
	}
	return a - b, true
}

func mulInt(a, b int) (int, bool) {
	if a == 0 || b == 0 {
		return 0, true
	}
	if a > 0 {
		if b > 0 {
			if a > math.MaxInt/b {
				return 0, false
			}
		} else {
			if b < math.MinInt/a {
				return 0, false
			}
		}
	} else {
		if b > 0 {
			if a < math.MinInt/b {
				return 0, false
			}
		} else {
			if a < math.MaxInt/b {
				return 0, false
			}
		}
	}
	return a * b, true
}

func convTransposeEffKernel(k, d int) (int, bool) {
	span, ok := mulInt(k-1, d)
	if !ok {
		return 0, false
	}
	return addInt(span, 1)
}

func convTransposeOutDim(inDim, stride, op, ek, padBefore, padAfter int) (int, bool) {
	scaled, ok := mulInt(stride, inDim-1)
	if !ok {
		return 0, false
	}
	sum, ok := addInt(scaled, op)
	if !ok {
		return 0, false
	}
	sum, ok = addInt(sum, ek)
	if !ok {
		return 0, false
	}
	out, ok := subInt(sum, padBefore)
	if !ok {
		return 0, false
	}
	return subInt(out, padAfter)
}

// ConvTransposeSpec describes parameters for 2D transposed convolution (ONNX ConvTranspose).
// Weight tensor layout follows ONNX: [Cin, Cout/Group, KH, KW] in row-major order.
type ConvTransposeSpec struct {
	Cout           int // total output channels (must be > 0 and divisible by Group)
	KH, KW         int // kernel height and width (> 0)
	SH, SW         int // strides (default 1 when 0)
	DH, DW         int // dilations (default 1 when 0)
	PT, PL, PB, PR int // explicit pads [top, left, bottom, right] (>= 0)
	OpH, OpW       int // output_padding [h, w] (0 <= op < max(stride, dilation))
	Group          int // group count (default 1 when 0; must divide x.C and Cout)
}

func normalizeConvTransposeSpec(x Tensor, weight, bias []uint16, spec ConvTransposeSpec) (ConvTransposeSpec, int, int, int, int, error) {
	if err := x.Validate(); err != nil {
		return spec, 0, 0, 0, 0, err
	}
	inElems, ok := mulInt(x.N, x.C)
	if ok {
		inElems, ok = mulInt(inElems, x.H)
	}
	if ok {
		inElems, ok = mulInt(inElems, x.W)
	}
	if !ok || len(x.Data) != inElems {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: input tensor shape (%d,%d,%d,%d) overflows int", x.N, x.C, x.H, x.W)
	}
	if spec.SH == 0 {
		spec.SH = 1
	}
	if spec.SW == 0 {
		spec.SW = 1
	}
	if spec.DH == 0 {
		spec.DH = 1
	}
	if spec.DW == 0 {
		spec.DW = 1
	}
	if spec.Group == 0 {
		spec.Group = 1
	}
	if spec.Cout <= 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: cout must be > 0, got %d", spec.Cout)
	}
	if spec.KH <= 0 || spec.KW <= 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: kernel dims must be > 0, got (%d, %d)", spec.KH, spec.KW)
	}
	if spec.SH <= 0 || spec.SW <= 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: strides must be > 0, got (%d, %d)", spec.SH, spec.SW)
	}
	if spec.DH <= 0 || spec.DW <= 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: dilations must be > 0, got (%d, %d)", spec.DH, spec.DW)
	}
	if spec.PT < 0 || spec.PL < 0 || spec.PB < 0 || spec.PR < 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: pads must be >= 0, got [%d,%d,%d,%d]", spec.PT, spec.PL, spec.PB, spec.PR)
	}
	maxH := spec.SH
	if spec.DH > maxH {
		maxH = spec.DH
	}
	maxW := spec.SW
	if spec.DW > maxW {
		maxW = spec.DW
	}
	if spec.OpH < 0 || spec.OpH >= maxH || spec.OpW < 0 || spec.OpW >= maxW {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: output_padding (%d,%d) must satisfy 0 <= op < max(stride, dilation) (%d,%d)",
			spec.OpH, spec.OpW, maxH, maxW)
	}
	if spec.Group <= 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: group must be > 0, got %d", spec.Group)
	}
	if x.C%spec.Group != 0 || spec.Cout%spec.Group != 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: Cin=%d and Cout=%d must be divisible by group=%d", x.C, spec.Cout, spec.Group)
	}
	cinPerG := x.C / spec.Group
	coutPerG := spec.Cout / spec.Group
	wantW, ok := mulInt(x.C, coutPerG)
	if ok {
		wantW, ok = mulInt(wantW, spec.KH)
	}
	if ok {
		wantW, ok = mulInt(wantW, spec.KW)
	}
	if !ok {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: weight element count overflows int for Cin=%d, Cout/group=%d, kH=%d, kW=%d",
			x.C, coutPerG, spec.KH, spec.KW)
	}
	if len(weight) != wantW {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: weight length %d != Cin*(Cout/group)*kH*kW (%d)", len(weight), wantW)
	}
	if bias != nil && len(bias) != spec.Cout {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: bias length %d != Cout (%d)", len(bias), spec.Cout)
	}

	ekH, ok := convTransposeEffKernel(spec.KH, spec.DH)
	if !ok {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: effective kernel height overflows int for kH=%d, dH=%d", spec.KH, spec.DH)
	}
	ekW, ok := convTransposeEffKernel(spec.KW, spec.DW)
	if !ok {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: effective kernel width overflows int for kW=%d, dW=%d", spec.KW, spec.DW)
	}
	hOut, ok := convTransposeOutDim(x.H, spec.SH, spec.OpH, ekH, spec.PT, spec.PB)
	if !ok {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: output height overflows int for H=%d, sH=%d, opH=%d, ekH=%d, pT=%d, pB=%d",
			x.H, spec.SH, spec.OpH, ekH, spec.PT, spec.PB)
	}
	wOut, ok := convTransposeOutDim(x.W, spec.SW, spec.OpW, ekW, spec.PL, spec.PR)
	if !ok {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: output width overflows int for W=%d, sW=%d, opW=%d, ekW=%d, pL=%d, pR=%d",
			x.W, spec.SW, spec.OpW, ekW, spec.PL, spec.PR)
	}
	if hOut <= 0 || wOut <= 0 {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: computed output spatial dims (%d, %d) must be > 0", hOut, wOut)
	}
	if hOut-1 > math.MaxInt-spec.PT {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: output height index %d + top pad %d overflows int", hOut-1, spec.PT)
	}
	if wOut-1 > math.MaxInt-spec.PL {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: output width index %d + left pad %d overflows int", wOut-1, spec.PL)
	}
	outElems, ok := mulInt(x.N, spec.Cout)
	if ok {
		outElems, ok = mulInt(outElems, hOut)
	}
	if ok {
		_, ok = mulInt(outElems, wOut)
	}
	if !ok {
		return spec, 0, 0, 0, 0, fmt.Errorf("conv_transpose: output tensor shape (%d,%d,%d,%d) overflows int", x.N, spec.Cout, hOut, wOut)
	}
	return spec, cinPerG, coutPerG, hOut, wOut, nil
}

// ConvTranspose2d evaluates ONNX 2D ConvTranspose in float64 accumulation rounded to fp16.
// Weight has ONNX shape [Cin, Cout/Group, KH, KW] in row-major order; bias is optional with length Cout.
func ConvTranspose2d(x Tensor, weight []uint16, bias []uint16, spec ConvTransposeSpec) (Tensor, error) {
	spec, cinPerG, coutPerG, hOut, wOut, err := normalizeConvTransposeSpec(x, weight, bias, spec)
	if err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(x.N, spec.Cout, hOut, wOut)
	if err != nil {
		return Tensor{}, err
	}

	for n := 0; n < x.N; n++ {
		for g := 0; g < spec.Group; g++ {
			cinBase := g * cinPerG
			coutBase := g * coutPerG
			for ocg := 0; ocg < coutPerG; ocg++ {
				oc := coutBase + ocg
				bVal := 0.0
				if bias != nil {
					bVal = fp16.ToFloat64(bias[oc])
				}
				for oh := 0; oh < hOut; oh++ {
					for ow := 0; ow < wOut; ow++ {
						acc := bVal
						for icg := 0; icg < cinPerG; icg++ {
							ic := cinBase + icg
							wBase := (ic*coutPerG + ocg) * spec.KH * spec.KW
							for kh := 0; kh < spec.KH; kh++ {
								numH := oh + spec.PT - kh*spec.DH
								if numH < 0 || numH%spec.SH != 0 {
									continue
								}
								ih := numH / spec.SH
								if ih >= x.H {
									continue
								}
								for kw := 0; kw < spec.KW; kw++ {
									numW := ow + spec.PL - kw*spec.DW
									if numW < 0 || numW%spec.SW != 0 {
										continue
									}
									iw := numW / spec.SW
									if iw >= x.W {
										continue
									}
									xv := fp16.ToFloat64(x.Data[x.Index(n, ic, ih, iw)])
									wv := fp16.ToFloat64(weight[wBase+kh*spec.KW+kw])
									acc += xv * wv
								}
							}
						}
						out.Data[out.Index(n, oc, oh, ow)] = fp16.FromFloat64(acc)
					}
				}
			}
		}
	}
	return out, nil
}

// ConvTranspose2dQ1516 evaluates ONNX 2D ConvTranspose using the exact Q15.16 NE accumulator model.
// Weight has ONNX shape [Cin, Cout/Group, KH, KW] in row-major order; bias is optional with length Cout.
func ConvTranspose2dQ1516(x Tensor, weight []uint16, bias []uint16, spec ConvTransposeSpec) (Tensor, error) {
	spec, cinPerG, coutPerG, hOut, wOut, err := normalizeConvTransposeSpec(x, weight, bias, spec)
	if err != nil {
		return Tensor{}, err
	}
	out, err := NewTensor(x.N, spec.Cout, hOut, wOut)
	if err != nil {
		return Tensor{}, err
	}

	for n := 0; n < x.N; n++ {
		for g := 0; g < spec.Group; g++ {
			cinBase := g * cinPerG
			coutBase := g * coutPerG
			for ocg := 0; ocg < coutPerG; ocg++ {
				oc := coutBase + ocg
				for oh := 0; oh < hOut; oh++ {
					for ow := 0; ow < wOut; ow++ {
						var acc q1516Acc
						for icg := 0; icg < cinPerG; icg++ {
							ic := cinBase + icg
							wBase := (ic*coutPerG + ocg) * spec.KH * spec.KW
							// Walk spatial kernel taps in reverse (kh, kw) order to match the strictly
							// increasing (pky, pkx) spatial accumulation order of the lowered CoreOp.conv
							// (dy = (by + pT - kh*dH)/sH and dx = (bx + pL - kw*dW)/sW decrease with kh/kw,
							// and zero-weight / out-of-bounds taps are no-ops in q1516Acc.addProduct).
							for kh := spec.KH - 1; kh >= 0; kh-- {
								numH := oh + spec.PT - kh*spec.DH
								if numH < 0 || numH%spec.SH != 0 {
									continue
								}
								ih := numH / spec.SH
								if ih >= x.H {
									continue
								}
								for kw := spec.KW - 1; kw >= 0; kw-- {
									numW := ow + spec.PL - kw*spec.DW
									if numW < 0 || numW%spec.SW != 0 {
										continue
									}
									iw := numW / spec.SW
									if iw >= x.W {
										continue
									}
									acc.addProduct(x.Data[x.Index(n, ic, ih, iw)], weight[wBase+kh*spec.KW+kw])
								}
							}
						}
						if bias != nil {
							acc.addBias(bias[oc])
						}
						out.Data[out.Index(n, oc, oh, ow)] = acc.finalize(false)
					}
				}
			}
		}
	}
	return out, nil
}
