package ref

import (
	"fmt"
	"math"
	"strings"

	"github.com/aurora-silicon/vane/internal/fp16"
)

// Transpose permutes the 4D NCHW axes of x according to perm (a permutation of {0,1,2,3}),
// preserving exact IEEE-754 binary16 bit patterns.
func Transpose(x Tensor, perm [4]int) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	var seen [4]bool
	for i, p := range perm {
		if p < 0 || p > 3 {
			return Tensor{}, fmt.Errorf("transpose: perm[%d]=%d out of range 0..3", i, p)
		}
		if seen[p] {
			return Tensor{}, fmt.Errorf("transpose: duplicate axis %d in perm %v", p, perm)
		}
		seen[p] = true
	}

	inShape := [4]int{x.N, x.C, x.H, x.W}
	outShape := [4]int{inShape[perm[0]], inShape[perm[1]], inShape[perm[2]], inShape[perm[3]]}
	out, err := NewTensor(outShape[0], outShape[1], outShape[2], outShape[3])
	if err != nil {
		return Tensor{}, err
	}

	var outIdx, inIdx [4]int
	for on := 0; on < out.N; on++ {
		outIdx[0] = on
		for oc := 0; oc < out.C; oc++ {
			outIdx[1] = oc
			for oh := 0; oh < out.H; oh++ {
				outIdx[2] = oh
				for ow := 0; ow < out.W; ow++ {
					outIdx[3] = ow
					inIdx[perm[0]] = outIdx[0]
					inIdx[perm[1]] = outIdx[1]
					inIdx[perm[2]] = outIdx[2]
					inIdx[perm[3]] = outIdx[3]
					out.Data[out.Index(on, oc, oh, ow)] = x.Data[x.Index(inIdx[0], inIdx[1], inIdx[2], inIdx[3])]
				}
			}
		}
	}
	return out, nil
}

// Slice extracts x[begin[0]:end[0]:step[0], ..., begin[3]:end[3]:step[3]],
// preserving exact IEEE-754 binary16 bit patterns.
func Slice(x Tensor, begin, end, step [4]int) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	inShape := [4]int{x.N, x.C, x.H, x.W}
	var outShape [4]int
	for ax := 0; ax < 4; ax++ {
		if step[ax] <= 0 {
			return Tensor{}, fmt.Errorf("slice: step[%d]=%d must be >= 1", ax, step[ax])
		}
		if begin[ax] < 0 || begin[ax] >= end[ax] || end[ax] > inShape[ax] {
			return Tensor{}, fmt.Errorf("slice: axis %d range [%d, %d) invalid for dim %d", ax, begin[ax], end[ax], inShape[ax])
		}
		outShape[ax] = (end[ax] - begin[ax] + step[ax] - 1) / step[ax]
	}

	out, err := NewTensor(outShape[0], outShape[1], outShape[2], outShape[3])
	if err != nil {
		return Tensor{}, err
	}
	for on := 0; on < out.N; on++ {
		inN := begin[0] + on*step[0]
		for oc := 0; oc < out.C; oc++ {
			inC := begin[1] + oc*step[1]
			for oh := 0; oh < out.H; oh++ {
				inH := begin[2] + oh*step[2]
				for ow := 0; ow < out.W; ow++ {
					inW := begin[3] + ow*step[3]
					out.Data[out.Index(on, oc, oh, ow)] = x.Data[x.Index(inN, inC, inH, inW)]
				}
			}
		}
	}
	return out, nil
}

// Concat concatenates two or more 4D NCHW tensors along axis (0..3),
// preserving exact IEEE-754 binary16 bit patterns.
func Concat(xs []Tensor, axis int) (Tensor, error) {
	if len(xs) < 2 {
		return Tensor{}, fmt.Errorf("concat: expected at least 2 inputs, got %d", len(xs))
	}
	if axis < 0 || axis > 3 {
		return Tensor{}, fmt.Errorf("concat: axis %d out of range 0..3", axis)
	}
	if err := xs[0].Validate(); err != nil {
		return Tensor{}, fmt.Errorf("concat input[0]: %w", err)
	}
	base := [4]int{xs[0].N, xs[0].C, xs[0].H, xs[0].W}
	totalAxis := 0
	for i, t := range xs {
		if err := t.Validate(); err != nil {
			return Tensor{}, fmt.Errorf("concat input[%d]: %w", i, err)
		}
		sh := [4]int{t.N, t.C, t.H, t.W}
		for ax := 0; ax < 4; ax++ {
			if ax != axis && sh[ax] != base[ax] {
				return Tensor{}, fmt.Errorf("concat: input[%d] axis %d dim %d != input[0] dim %d", i, ax, sh[ax], base[ax])
			}
		}
		totalAxis += sh[axis]
	}

	outShape := base
	outShape[axis] = totalAxis
	out, err := NewTensor(outShape[0], outShape[1], outShape[2], outShape[3])
	if err != nil {
		return Tensor{}, err
	}

	offset := 0
	for _, t := range xs {
		for n := 0; n < t.N; n++ {
			for c := 0; c < t.C; c++ {
				for h := 0; h < t.H; h++ {
					for w := 0; w < t.W; w++ {
						idx := [4]int{n, c, h, w}
						idx[axis] += offset
						out.Data[out.Index(idx[0], idx[1], idx[2], idx[3])] = t.Data[t.Index(n, c, h, w)]
					}
				}
			}
		}
		sh := [4]int{t.N, t.C, t.H, t.W}
		offset += sh[axis]
	}
	return out, nil
}

// SplitPart extracts partition part of splitting x along axis into slices of lengths sizes,
// preserving exact IEEE-754 binary16 bit patterns.
func SplitPart(x Tensor, axis int, sizes []int, part int) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	if axis < 0 || axis > 3 {
		return Tensor{}, fmt.Errorf("split: axis %d out of range 0..3", axis)
	}
	if len(sizes) == 0 {
		return Tensor{}, fmt.Errorf("split: sizes must be non-empty")
	}
	if part < 0 || part >= len(sizes) {
		return Tensor{}, fmt.Errorf("split: part %d out of range 0..%d", part, len(sizes)-1)
	}
	inShape := [4]int{x.N, x.C, x.H, x.W}
	total := 0
	start := 0
	for i, sz := range sizes {
		if sz <= 0 {
			return Tensor{}, fmt.Errorf("split: sizes[%d]=%d must be >= 1", i, sz)
		}
		if i < part {
			start += sz
		}
		total += sz
	}
	if total != inShape[axis] {
		return Tensor{}, fmt.Errorf("split: sum(sizes)=%d != input axis %d dim %d", total, axis, inShape[axis])
	}

	begin := [4]int{0, 0, 0, 0}
	end := inShape
	begin[axis] = start
	end[axis] = start + sizes[part]
	return Slice(x, begin, end, [4]int{1, 1, 1, 1})
}

// Reshape reinterprets the contiguous NCHW fp16 elements of x with outShape,
// preserving exact IEEE-754 binary16 bit patterns.
func Reshape(x Tensor, outShape [4]int) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	want := 1
	for ax, d := range outShape {
		if d <= 0 {
			return Tensor{}, fmt.Errorf("reshape: outShape[%d]=%d must be >= 1", ax, d)
		}
		if d > math.MaxInt/want {
			return Tensor{}, fmt.Errorf("reshape: outShape %v element count overflows int", outShape)
		}
		want *= d
	}
	if want != len(x.Data) {
		return Tensor{}, fmt.Errorf("reshape: element count mismatch (%d != %d)", want, len(x.Data))
	}
	out, err := NewTensor(outShape[0], outShape[1], outShape[2], outShape[3])
	if err != nil {
		return Tensor{}, err
	}
	copy(out.Data, x.Data)
	return out, nil
}

// DepthToSpace rearranges depth (channel) data into spatial blocks according to
// ONNX DepthToSpace semantics (mode "DCR" default or "CRD"), preserving exact
// IEEE-754 binary16 bit patterns.
func DepthToSpace(x Tensor, blocksize int, mode string) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	if blocksize < 1 {
		return Tensor{}, fmt.Errorf("depth_to_space: blocksize=%d must be >= 1", blocksize)
	}
	if mode == "" {
		mode = "DCR"
	}
	if mode != "DCR" && mode != "CRD" {
		return Tensor{}, fmt.Errorf("depth_to_space: unsupported mode %q (expected \"DCR\" or \"CRD\")", mode)
	}
	if blocksize > x.C || blocksize > x.C/blocksize {
		return Tensor{}, fmt.Errorf("depth_to_space: blocksize=%d too large for input channels C=%d", blocksize, x.C)
	}
	b2 := blocksize * blocksize
	if x.C%b2 != 0 {
		return Tensor{}, fmt.Errorf("depth_to_space: input channels C=%d not divisible by blocksize^2=%d", x.C, b2)
	}
	if x.H > math.MaxInt/blocksize || x.W > math.MaxInt/blocksize {
		return Tensor{}, fmt.Errorf("depth_to_space: output spatial dims overflow int for (%dx%d) with blocksize=%d", x.H, x.W, blocksize)
	}

	outC := x.C / b2
	outH := x.H * blocksize
	outW := x.W * blocksize
	if outC > math.MaxInt/x.N || outH > math.MaxInt/(x.N*outC) || outW > math.MaxInt/(x.N*outC*outH) {
		return Tensor{}, fmt.Errorf("depth_to_space: output tensor shape (%d,%d,%d,%d) overflows int", x.N, outC, outH, outW)
	}
	out, err := NewTensor(x.N, outC, outH, outW)
	if err != nil {
		return Tensor{}, err
	}
	if blocksize == 1 {
		copy(out.Data, x.Data)
		return out, nil
	}

	for n := 0; n < x.N; n++ {
		for oc := 0; oc < outC; oc++ {
			for y := 0; y < x.H; y++ {
				for by := 0; by < blocksize; by++ {
					oy := y*blocksize + by
					for ix := 0; ix < x.W; ix++ {
						for bx := 0; bx < blocksize; bx++ {
							ox := ix*blocksize + bx
							var inC int
							if mode == "DCR" {
								inC = (by*blocksize+bx)*outC + oc
							} else {
								inC = (oc*blocksize+by)*blocksize + bx
							}
							out.Data[out.Index(n, oc, oy, ox)] = x.Data[x.Index(n, inC, y, ix)]
						}
					}
				}
			}
		}
	}
	return out, nil
}

// SpaceToDepth rearranges blocks of spatial data into depth (channels) according
// to ONNX SpaceToDepth semantics (exact inverse of DepthToSpace in "DCR" mode),
// preserving exact IEEE-754 binary16 bit patterns.
func SpaceToDepth(x Tensor, blocksize int) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	if blocksize < 1 {
		return Tensor{}, fmt.Errorf("space_to_depth: blocksize=%d must be >= 1", blocksize)
	}
	if blocksize > x.H || blocksize > x.W || x.H%blocksize != 0 || x.W%blocksize != 0 {
		return Tensor{}, fmt.Errorf("space_to_depth: input spatial dims (%dx%d) not divisible by blocksize=%d", x.H, x.W, blocksize)
	}
	if blocksize > math.MaxInt/blocksize {
		return Tensor{}, fmt.Errorf("space_to_depth: blocksize^2 overflows int for blocksize=%d", blocksize)
	}
	b2 := blocksize * blocksize
	if x.C > math.MaxInt/b2 {
		return Tensor{}, fmt.Errorf("space_to_depth: output channels overflow int for C=%d and blocksize=%d", x.C, blocksize)
	}

	outC := x.C * b2
	outH := x.H / blocksize
	outW := x.W / blocksize
	if outC > math.MaxInt/x.N || outH > math.MaxInt/(x.N*outC) || outW > math.MaxInt/(x.N*outC*outH) {
		return Tensor{}, fmt.Errorf("space_to_depth: output tensor shape (%d,%d,%d,%d) overflows int", x.N, outC, outH, outW)
	}
	out, err := NewTensor(x.N, outC, outH, outW)
	if err != nil {
		return Tensor{}, err
	}
	if blocksize == 1 {
		copy(out.Data, x.Data)
		return out, nil
	}

	for n := 0; n < x.N; n++ {
		for by := 0; by < blocksize; by++ {
			for bx := 0; bx < blocksize; bx++ {
				cBase := (by*blocksize + bx) * x.C
				for ic := 0; ic < x.C; ic++ {
					oc := cBase + ic
					for oy := 0; oy < outH; oy++ {
						iy := oy*blocksize + by
						for ox := 0; ox < outW; ox++ {
							ix := ox*blocksize + bx
							out.Data[out.Index(n, oc, oy, ox)] = x.Data[x.Index(n, ic, iy, ix)]
						}
					}
				}
			}
		}
	}
	return out, nil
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

func padReflectBound(dim int) (int, bool) {
	return mulInt(2, dim-1)
}

// Pad2d pads the spatial (H, W) dimensions of a 4D NCHW fp16 tensor by (pT, pL, pB, pR)
// using ONNX Pad mode "constant" (default when mode == ""), "edge", or "reflect" (case-insensitive).
// Copied input pixels preserve exact IEEE-754 binary16 bit patterns. In "constant" mode,
// constVal must be a finite binary16 value and -0.0 is canonicalized to +0.0.
func Pad2d(x Tensor, pT, pL, pB, pR int, mode string, constVal float64) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	if inElems, ok := checkedShapeElems(x.N, x.C, x.H, x.W); !ok || len(x.Data) != inElems {
		return Tensor{}, fmt.Errorf("pad2d: input tensor shape (%d,%d,%d,%d) overflows int", x.N, x.C, x.H, x.W)
	}
	if pT < 0 || pL < 0 || pB < 0 || pR < 0 {
		return Tensor{}, fmt.Errorf("pad2d: pads must be >= 0, got [%d,%d,%d,%d]", pT, pL, pB, pR)
	}
	m := strings.ToLower(mode)
	if m == "" {
		m = "constant"
	}
	if m != "constant" && m != "edge" && m != "reflect" {
		return Tensor{}, fmt.Errorf("pad2d: unsupported mode %q (expected \"constant\", \"edge\", or \"reflect\")", mode)
	}

	var fillBits uint16
	if m == "constant" {
		if math.IsNaN(constVal) || math.IsInf(constVal, 0) {
			return Tensor{}, fmt.Errorf("pad2d: constant value %v must be finite", constVal)
		}
		fillBits = fp16.FromFloat64(constVal)
		if !fp16.IsFinite(fillBits) {
			return Tensor{}, fmt.Errorf("pad2d: constant value %v overflows finite fp16", constVal)
		}
		if fillBits == fp16.NegZero {
			fillBits = fp16.PosZero
		}
	}

	var twoMaxH, twoMaxW int
	if m == "reflect" {
		if pT >= x.H || pB >= x.H || pL >= x.W || pR >= x.W {
			return Tensor{}, fmt.Errorf("pad2d: reflect pads [%d,%d,%d,%d] must be strictly less than input spatial dims (%d,%d)",
				pT, pL, pB, pR, x.H, x.W)
		}
		var ok bool
		twoMaxH, ok = padReflectBound(x.H)
		if !ok {
			return Tensor{}, fmt.Errorf("pad2d: reflect height bound 2*(H-1) overflows int for H=%d", x.H)
		}
		twoMaxW, ok = padReflectBound(x.W)
		if !ok {
			return Tensor{}, fmt.Errorf("pad2d: reflect width bound 2*(W-1) overflows int for W=%d", x.W)
		}
	}

	outH, ok := addInt(x.H, pT)
	if ok {
		outH, ok = addInt(outH, pB)
	}
	if !ok {
		return Tensor{}, fmt.Errorf("pad2d: output height overflows int for H=%d, pT=%d, pB=%d", x.H, pT, pB)
	}
	outW, ok := addInt(x.W, pL)
	if ok {
		outW, ok = addInt(outW, pR)
	}
	if !ok {
		return Tensor{}, fmt.Errorf("pad2d: output width overflows int for W=%d, pL=%d, pR=%d", x.W, pL, pR)
	}
	if _, ok := checkedShapeElems(x.N, x.C, outH, outW); !ok {
		return Tensor{}, fmt.Errorf("pad2d: output tensor shape (%d,%d,%d,%d) overflows int", x.N, x.C, outH, outW)
	}

	out, err := NewTensor(x.N, x.C, outH, outW)
	if err != nil {
		return Tensor{}, err
	}
	if pT == 0 && pL == 0 && pB == 0 && pR == 0 {
		copy(out.Data, x.Data)
		return out, nil
	}

	switch m {
	case "constant":
		for n := 0; n < x.N; n++ {
			for c := 0; c < x.C; c++ {
				for oy := 0; oy < outH; oy++ {
					iy := oy - pT
					outRow := out.Index(n, c, oy, 0)
					if iy < 0 || iy >= x.H {
						for ox := 0; ox < outW; ox++ {
							out.Data[outRow+ox] = fillBits
						}
						continue
					}
					inRow := x.Index(n, c, iy, 0)
					for ox := 0; ox < outW; ox++ {
						ix := ox - pL
						if ix < 0 || ix >= x.W {
							out.Data[outRow+ox] = fillBits
						} else {
							out.Data[outRow+ox] = x.Data[inRow+ix]
						}
					}
				}
			}
		}
	case "edge":
		for n := 0; n < x.N; n++ {
			for c := 0; c < x.C; c++ {
				for oy := 0; oy < outH; oy++ {
					iy := oy - pT
					if iy < 0 {
						iy = 0
					} else if iy >= x.H {
						iy = x.H - 1
					}
					inRow := x.Index(n, c, iy, 0)
					outRow := out.Index(n, c, oy, 0)
					for ox := 0; ox < outW; ox++ {
						ix := ox - pL
						if ix < 0 {
							ix = 0
						} else if ix >= x.W {
							ix = x.W - 1
						}
						out.Data[outRow+ox] = x.Data[inRow+ix]
					}
				}
			}
		}
	case "reflect":
		for n := 0; n < x.N; n++ {
			for c := 0; c < x.C; c++ {
				for oy := 0; oy < outH; oy++ {
					iy := oy - pT
					if iy < 0 {
						iy = -iy
					} else if iy >= x.H {
						iy = twoMaxH - iy
					}
					inRow := x.Index(n, c, iy, 0)
					outRow := out.Index(n, c, oy, 0)
					for ox := 0; ox < outW; ox++ {
						ix := ox - pL
						if ix < 0 {
							ix = -ix
						} else if ix >= x.W {
							ix = twoMaxW - ix
						}
						out.Data[outRow+ox] = x.Data[inRow+ix]
					}
				}
			}
		}
	}
	return out, nil
}

// ResizeNearest upsamples the spatial (H, W) dimensions of x to (outH, outW) using
// exact integer-factor nearest-neighbor duplication, preserving exact IEEE-754 binary16
// bit patterns.
func ResizeNearest(x Tensor, outH, outW int, coordMode, nearestMode string) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	if inElems, ok := checkedShapeElems(x.N, x.C, x.H, x.W); !ok || len(x.Data) != inElems {
		return Tensor{}, fmt.Errorf("resize_nearest: input tensor shape (%d,%d,%d,%d) overflows int", x.N, x.C, x.H, x.W)
	}
	if outH <= 0 || outW <= 0 {
		return Tensor{}, fmt.Errorf("resize_nearest: output spatial dims (%d,%d) must be > 0", outH, outW)
	}
	if outH%x.H != 0 || outW%x.W != 0 {
		return Tensor{}, fmt.Errorf("resize_nearest: output spatial dims (%d,%d) must be integer multiples of input (%d,%d)",
			outH, outW, x.H, x.W)
	}

	cm := strings.ToLower(coordMode)
	if cm == "" {
		cm = "half_pixel"
	}
	nm := strings.ToLower(nearestMode)
	if nm == "" {
		nm = "round_prefer_floor"
	}
	exactFloorDup := ((cm == "half_pixel" || cm == "pytorch_half_pixel") &&
		(nm == "round_prefer_floor" || nm == "round_prefer_ceil")) ||
		(cm == "asymmetric" && nm == "floor")
	if !exactFloorDup {
		return Tensor{}, fmt.Errorf("resize_nearest: unsupported coord_mode=%q with nearest_mode=%q", coordMode, nearestMode)
	}
	if _, ok := checkedShapeElems(x.N, x.C, outH, outW); !ok {
		return Tensor{}, fmt.Errorf("resize_nearest: output tensor shape (%d,%d,%d,%d) overflows int", x.N, x.C, outH, outW)
	}

	out, err := NewTensor(x.N, x.C, outH, outW)
	if err != nil {
		return Tensor{}, err
	}
	sh := outH / x.H
	sw := outW / x.W
	if sh == 1 && sw == 1 {
		copy(out.Data, x.Data)
		return out, nil
	}

	for n := 0; n < x.N; n++ {
		for c := 0; c < x.C; c++ {
			for oy := 0; oy < outH; oy++ {
				inRow := x.Index(n, c, oy/sh, 0)
				outRow := out.Index(n, c, oy, 0)
				for ox := 0; ox < outW; ox++ {
					out.Data[outRow+ox] = x.Data[inRow+ox/sw]
				}
			}
		}
	}
	return out, nil
}

type linearTap struct {
	i0, i1 int
	w0, w1 float64
}

func makeLinearTaps(inDim, outDim int, coordMode string) []linearTap {
	taps := make([]linearTap, outDim)
	maxCoord := float64(inDim - 1)
	for o := 0; o < outDim; o++ {
		var src float64
		switch coordMode {
		case "half_pixel":
			src = (float64(o)+0.5)*float64(inDim)/float64(outDim) - 0.5
		case "pytorch_half_pixel":
			if outDim > 1 {
				src = (float64(o)+0.5)*float64(inDim)/float64(outDim) - 0.5
			} else {
				src = 0.0
			}
		case "asymmetric":
			src = float64(o) * float64(inDim) / float64(outDim)
		}
		if src < 0 {
			src = 0
		} else if src > maxCoord {
			src = maxCoord
		}
		i0 := int(math.Floor(src))
		if i0 < 0 {
			i0 = 0
		} else if i0 >= inDim {
			i0 = inDim - 1
		}
		i1 := i0 + 1
		if i1 >= inDim {
			i1 = inDim - 1
		}
		w1 := src - float64(i0)
		w0 := 1.0 - w1
		taps[o] = linearTap{i0: i0, i1: i1, w0: w0, w1: w1}
	}
	return taps
}

// ResizeLinear resizes the spatial (H, W) dimensions of x to (outH, outW) using ONNX
// bilinear interpolation in float64 rounded to binary16. Supported coordMode values are
// "half_pixel" (default when coordMode == ""), "pytorch_half_pixel", and "asymmetric".
func ResizeLinear(x Tensor, outH, outW int, coordMode string) (Tensor, error) {
	if err := x.Validate(); err != nil {
		return Tensor{}, err
	}
	if inElems, ok := checkedShapeElems(x.N, x.C, x.H, x.W); !ok || len(x.Data) != inElems {
		return Tensor{}, fmt.Errorf("resize_linear: input tensor shape (%d,%d,%d,%d) overflows int", x.N, x.C, x.H, x.W)
	}
	if outH <= 0 || outW <= 0 {
		return Tensor{}, fmt.Errorf("resize_linear: output spatial dims (%d,%d) must be > 0", outH, outW)
	}

	cm := strings.ToLower(coordMode)
	if cm == "" {
		cm = "half_pixel"
	}
	if cm != "half_pixel" && cm != "pytorch_half_pixel" && cm != "asymmetric" {
		return Tensor{}, fmt.Errorf("resize_linear: unsupported coord_mode %q", coordMode)
	}
	if _, ok := checkedShapeElems(x.N, x.C, outH, outW); !ok {
		return Tensor{}, fmt.Errorf("resize_linear: output tensor shape (%d,%d,%d,%d) overflows int", x.N, x.C, outH, outW)
	}

	out, err := NewTensor(x.N, x.C, outH, outW)
	if err != nil {
		return Tensor{}, err
	}
	if outH == x.H && outW == x.W {
		copy(out.Data, x.Data)
		return out, nil
	}

	yTaps := makeLinearTaps(x.H, outH, cm)
	xTaps := makeLinearTaps(x.W, outW, cm)

	for n := 0; n < x.N; n++ {
		for c := 0; c < x.C; c++ {
			for oy := 0; oy < outH; oy++ {
				yt := yTaps[oy]
				inRow0 := x.Index(n, c, yt.i0, 0)
				outRow := out.Index(n, c, oy, 0)
				if yt.w1 == 0 {
					for ox := 0; ox < outW; ox++ {
						xt := xTaps[ox]
						v00 := fp16.ToFloat64(x.Data[inRow0+xt.i0])
						if xt.w1 == 0 {
							out.Data[outRow+ox] = fp16.FromFloat64(v00)
						} else {
							v01 := fp16.ToFloat64(x.Data[inRow0+xt.i1])
							out.Data[outRow+ox] = fp16.FromFloat64(xt.w0*v00 + xt.w1*v01)
						}
					}
					continue
				}
				inRow1 := x.Index(n, c, yt.i1, 0)
				for ox := 0; ox < outW; ox++ {
					xt := xTaps[ox]
					var top, bot float64
					if xt.w1 == 0 {
						top = fp16.ToFloat64(x.Data[inRow0+xt.i0])
						bot = fp16.ToFloat64(x.Data[inRow1+xt.i0])
					} else {
						v00 := fp16.ToFloat64(x.Data[inRow0+xt.i0])
						v01 := fp16.ToFloat64(x.Data[inRow0+xt.i1])
						v10 := fp16.ToFloat64(x.Data[inRow1+xt.i0])
						v11 := fp16.ToFloat64(x.Data[inRow1+xt.i1])
						top = xt.w0*v00 + xt.w1*v01
						bot = xt.w0*v10 + xt.w1*v11
					}
					out.Data[outRow+ox] = fp16.FromFloat64(yt.w0*top + yt.w1*bot)
				}
			}
		}
	}
	return out, nil
}
