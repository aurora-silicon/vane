package ref

import (
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func TestPackUnpackSurfaceRoundTrip(t *testing.T) {
	src, err := NewTensor(1, 3, 4, 5)
	if err != nil {
		t.Fatalf("NewTensor: %v", err)
	}
	for i := range src.Data {
		src.Data[i] = fp16.FromFloat64(float64(i-30) * 0.25)
	}
	rowStride := AlignUp(src.W*2, 64)
	planeStride := src.H * rowStride
	batchStride := src.C * planeStride
	buf, err := PackSurface(src, batchStride, planeStride, rowStride, batchStride)
	if err != nil {
		t.Fatalf("PackSurface: %v", err)
	}
	// Poison row padding bytes to ensure UnpackSurface ignores padding.
	for c := 0; c < src.C; c++ {
		for h := 0; h < src.H; h++ {
			rowBase := c*planeStride + h*rowStride
			for off := src.W * 2; off < rowStride; off++ {
				buf[rowBase+off] = 0xfe
			}
		}
	}
	dst, err := UnpackSurface(buf, 1, 3, 4, 5, batchStride, planeStride, rowStride)
	if err != nil {
		t.Fatalf("UnpackSurface: %v", err)
	}
	for i := range src.Data {
		if dst.Data[i] != src.Data[i] {
			t.Fatalf("mismatch at %d: got 0x%04x want 0x%04x", i, dst.Data[i], src.Data[i])
		}
	}
}

func TestCompareFP16ExactAndULP(t *testing.T) {
	zero := 0
	vals := []uint16{fp16.PosZero, fp16.NegZero, 0x3c00, 0xbc00, fp16.PosInf, fp16.NegInf, fp16.QuietNaN}
	res, err := CompareFP16(vals, vals, 0, 0, &zero)
	if err != nil {
		t.Fatalf("CompareFP16 exact: %v", err)
	}
	if !res.Passed || res.ExactFP16Count != len(vals) || res.MaxULPErr != 0 || res.NonfiniteMismatches != 0 {
		t.Fatalf("unexpected exact comparison result: %+v", res)
	}

	// Non-finite mismatch fails closed.
	bad := append([]uint16(nil), vals...)
	bad[4] = fp16.NegInf
	res, err = CompareFP16(bad, vals, 1e6, 1e6, nil)
	if err != nil {
		t.Fatalf("CompareFP16 nonfinite: %v", err)
	}
	if res.Passed || res.NonfiniteMismatches != 1 {
		t.Fatalf("expected nonfinite failure, got %+v", res)
	}

	// 1-ULP mismatch fails maxULP=0.
	oneUlp := []uint16{0x3c01}
	exp := []uint16{0x3c00}
	res, err = CompareFP16(oneUlp, exp, 1.0, 1.0, &zero)
	if err != nil {
		t.Fatalf("CompareFP16 1-ulp: %v", err)
	}
	if res.Passed || res.MaxULPErr != 1 {
		t.Fatalf("expected 1-ULP failure, got %+v", res)
	}
}
