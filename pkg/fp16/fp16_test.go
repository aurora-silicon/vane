package fp16_test

import (
	"bytes"
	"encoding/binary"
	"math"
	"testing"

	"github.com/aurora-silicon/vane/pkg/fp16"
)

func TestExhaustiveRoundTripAndCanonicalizeZero(t *testing.T) {
	for raw := 0; raw <= 0xffff; raw++ {
		h := uint16(raw)

		// CanonicalizeZero must map only NegZero (0x8000) to PosZero (0x0000).
		wantCanon := h
		if h == fp16.NegZero {
			wantCanon = fp16.PosZero
		}
		if got := fp16.CanonicalizeZero(h); got != wantCanon {
			t.Fatalf("CanonicalizeZero(0x%04x) = 0x%04x, want 0x%04x", h, got, wantCanon)
		}

		f32 := fp16.ToFloat32(h)
		f64 := fp16.ToFloat64(h)

		switch {
		case fp16.IsNaN(h):
			if fp16.IsFinite(h) || fp16.IsInf(h, 0) {
				t.Fatalf("NaN 0x%04x misclassified as finite/inf", h)
			}
			if !math.IsNaN(float64(f32)) || !math.IsNaN(f64) {
				t.Fatalf("NaN 0x%04x decoded to non-NaN (%v, %v)", h, f32, f64)
			}
			if !fp16.IsNaN(fp16.FromFloat32(f32)) {
				t.Fatalf("FromFloat32(ToFloat32(NaN 0x%04x)) not NaN", h)
			}
			if !fp16.IsNaN(fp16.FromFloat64(f64)) {
				t.Fatalf("FromFloat64(ToFloat64(NaN 0x%04x)) not NaN", h)
			}
		case fp16.IsInf(h, 0):
			if fp16.IsFinite(h) || fp16.IsNaN(h) {
				t.Fatalf("Inf 0x%04x misclassified", h)
			}
			sign := 1
			if h == fp16.NegInf {
				sign = -1
			}
			if !fp16.IsInf(h, sign) || fp16.IsInf(h, -sign) {
				t.Fatalf("IsInf sign check failed for 0x%04x", h)
			}
			if !math.IsInf(float64(f32), sign) || !math.IsInf(f64, sign) {
				t.Fatalf("Inf 0x%04x decoded wrongly (%v, %v)", h, f32, f64)
			}
			if got := fp16.FromFloat32(f32); got != h {
				t.Fatalf("FromFloat32(ToFloat32(0x%04x)) = 0x%04x", h, got)
			}
			if got := fp16.FromFloat64(f64); got != h {
				t.Fatalf("FromFloat64(ToFloat64(0x%04x)) = 0x%04x", h, got)
			}
		default:
			if !fp16.IsFinite(h) {
				t.Fatalf("finite 0x%04x reported non-finite", h)
			}
			if got := fp16.FromFloat32(f32); got != h {
				t.Fatalf("FromFloat32(ToFloat32(0x%04x)) = 0x%04x", h, got)
			}
			if got := fp16.FromFloat64(f64); got != h {
				t.Fatalf("FromFloat64(ToFloat64(0x%04x)) = 0x%04x", h, got)
			}
			if got := fp16.FromFloat32Canonical(f32); got != wantCanon {
				t.Fatalf("FromFloat32Canonical(ToFloat32(0x%04x)) = 0x%04x, want 0x%04x", h, got, wantCanon)
			}
		}
	}
}

func TestSubnormalsOverflowRoundingAndEdgeCases(t *testing.T) {
	negZeroF32 := float32(math.Copysign(0, -1))
	if got := fp16.FromFloat32(negZeroF32); got != fp16.NegZero {
		t.Fatalf("FromFloat32(-0.0) = 0x%04x, want 0x%04x", got, fp16.NegZero)
	}
	if got := fp16.FromFloat32Canonical(negZeroF32); got != fp16.PosZero {
		t.Fatalf("FromFloat32Canonical(-0.0) = 0x%04x, want 0x%04x", got, fp16.PosZero)
	}
	// Tiny negative value underflows to -0.0 in IEEE-754 and +0.0 under canonicalization.
	if got := fp16.FromFloat32(-1e-10); got != fp16.NegZero {
		t.Fatalf("FromFloat32(-1e-10) = 0x%04x, want NegZero", got)
	}
	if got := fp16.FromFloat32Canonical(-1e-10); got != fp16.PosZero {
		t.Fatalf("FromFloat32Canonical(-1e-10) = 0x%04x, want PosZero", got)
	}

	// Subnormal & normal boundary checks.
	if got := fp16.UnbiasedExp(0x0000); got != -14 {
		t.Fatalf("UnbiasedExp(+0.0) = %d, want -14", got)
	}
	if got := fp16.UnbiasedExp(0x0001); got != -14 {
		t.Fatalf("UnbiasedExp(smallest subnormal) = %d, want -14", got)
	}
	if got := fp16.UnbiasedExp(0x0400); got != -14 {
		t.Fatalf("UnbiasedExp(smallest normal) = %d, want -14", got)
	}
	if got := fp16.UnbiasedExp(0x3c00); got != 0 {
		t.Fatalf("UnbiasedExp(1.0) = %d, want 0", got)
	}

	// Halfway tie at 2^-25: round-to-nearest-even -> 0, ties-away -> smallest subnormal 0x0001.
	halfSub := math.Ldexp(1.0, -25)
	if got := fp16.FromFloat64(halfSub); got != fp16.PosZero {
		t.Fatalf("FromFloat64(2^-25) = 0x%04x, want 0x0000", got)
	}
	if got := fp16.FromFloat64TiesAway(halfSub); got != 0x0001 {
		t.Fatalf("FromFloat64TiesAway(2^-25) = 0x%04x, want 0x0001", got)
	}

	// Overflow to +/-Inf.
	if got := fp16.FromFloat32(65536.0); got != fp16.PosInf {
		t.Fatalf("FromFloat32(65536) = 0x%04x, want PosInf", got)
	}
	if got := fp16.FromFloat32(-65536.0); got != fp16.NegInf {
		t.Fatalf("FromFloat32(-65536) = 0x%04x, want NegInf", got)
	}
}

func TestCanonicalizeZeroBytes(t *testing.T) {
	// Include: -0.0 (0x8000), +0.0 (0x0000), subnormal 0x0080 (bytes 0x80, 0x00 — must NOT change!),
	// -2^-24 (0x8001 — must NOT change!), 1.0 (0x3c00), and another -0.0, plus an odd trailing byte.
	vals := []uint16{fp16.NegZero, fp16.PosZero, 0x0080, 0x8001, 0x3c00, fp16.NegZero}
	buf := append(fp16.EncodeLE(vals), 0x80) // trailing odd byte

	fp16.CanonicalizeZeroBytes(buf)

	wantVals := []uint16{fp16.PosZero, fp16.PosZero, 0x0080, 0x8001, 0x3c00, fp16.PosZero}
	wantBuf := append(fp16.EncodeLE(wantVals), 0x80)
	if !bytes.Equal(buf, wantBuf) {
		t.Fatalf("CanonicalizeZeroBytes mismatch:\n got: %x\nwant: %x", buf, wantBuf)
	}

	// Empty / 1-byte buffers must not panic.
	fp16.CanonicalizeZeroBytes(nil)
	fp16.CanonicalizeZeroBytes([]byte{})
	single := []byte{0x80}
	fp16.CanonicalizeZeroBytes(single)
	if single[0] != 0x80 {
		t.Fatalf("single byte modified: 0x%02x", single[0])
	}
}

func TestULPAndLEEncodingHelpers(t *testing.T) {
	if d := fp16.ULPDistance(fp16.NegZero, fp16.PosZero); d != 0 {
		t.Fatalf("ULPDistance(-0.0, +0.0) = %d, want 0", d)
	}
	if o := fp16.OrderedInt(fp16.NegZero); o != 0 {
		t.Fatalf("OrderedInt(-0.0) = %d, want 0", o)
	}
	if n := fp16.NextF16(fp16.PosZero); n != 0x0001 {
		t.Fatalf("NextF16(+0.0) = 0x%04x, want 0x0001", n)
	}
	if p := fp16.PrevF16(fp16.PosZero); p != 0x8001 {
		t.Fatalf("PrevF16(+0.0) = 0x%04x, want 0x8001", p)
	}
	if d := fp16.ULPDistance(0x8001, 0x0001); d != 2 {
		t.Fatalf("ULPDistance(-2^-24, +2^-24) = %d, want 2", d)
	}
	if n := fp16.NextF16(fp16.PosInf); n != fp16.PosInf {
		t.Fatalf("NextF16(+Inf) = 0x%04x, want PosInf", n)
	}
	if p := fp16.PrevF16(fp16.NegInf); p != fp16.NegInf {
		t.Fatalf("PrevF16(-Inf) = 0x%04x, want NegInf", p)
	}

	in := []uint16{0x0000, 0x3c00, 0xbc00, fp16.PosInf, fp16.QuietNaN}
	enc := fp16.EncodeLE(in)
	if len(enc) != 2*len(in) || binary.LittleEndian.Uint16(enc[2:4]) != 0x3c00 {
		t.Fatalf("unexpected EncodeLE output: %x", enc)
	}
	dec, err := fp16.DecodeLE(enc)
	if err != nil {
		t.Fatalf("DecodeLE: %v", err)
	}
	for i := range in {
		if dec[i] != in[i] {
			t.Fatalf("DecodeLE[%d] = 0x%04x, want 0x%04x", i, dec[i], in[i])
		}
	}
	if _, err := fp16.DecodeLE([]byte{0x00, 0x01, 0x02}); err == nil {
		t.Fatal("expected DecodeLE error on odd byte length")
	}
}
