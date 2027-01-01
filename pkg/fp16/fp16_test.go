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
			if got := fp16.FromFloat32(f32); got != fp16.QuietNaN {
				t.Fatalf("FromFloat32(ToFloat32(NaN 0x%04x)) = 0x%04x, want QuietNaN 0x%04x", h, got, fp16.QuietNaN)
			}
			if got := fp16.FromFloat64(f64); got != fp16.QuietNaN {
				t.Fatalf("FromFloat64(ToFloat64(NaN 0x%04x)) = 0x%04x, want QuietNaN 0x%04x", h, got, fp16.QuietNaN)
			}
			if got := fp16.FromFloat64TiesAway(f64); got != fp16.QuietNaN {
				t.Fatalf("FromFloat64TiesAway(ToFloat64(NaN 0x%04x)) = 0x%04x, want QuietNaN 0x%04x", h, got, fp16.QuietNaN)
			}
			if got := fp16.PrevF16(h); got != fp16.QuietNaN {
				t.Fatalf("PrevF16(NaN 0x%04x) = 0x%04x, want QuietNaN 0x%04x", h, got, fp16.QuietNaN)
			}
			if got := fp16.NextF16(h); got != fp16.QuietNaN {
				t.Fatalf("NextF16(NaN 0x%04x) = 0x%04x, want QuietNaN 0x%04x", h, got, fp16.QuietNaN)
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
			if got := fp16.FromFloat64TiesAway(f64); got != h {
				t.Fatalf("FromFloat64TiesAway(ToFloat64(0x%04x)) = 0x%04x", h, got)
			}
		default:
			if !fp16.IsFinite(h) {
				t.Fatalf("finite 0x%04x reported non-finite", h)
			}
			if float64(f32) != f64 {
				t.Fatalf("0x%04x f32=%v != f64=%v", h, f32, f64)
			}
			if got := fp16.FromFloat32(f32); got != h {
				t.Fatalf("FromFloat32(ToFloat32(0x%04x)) = 0x%04x", h, got)
			}
			if got := fp16.FromFloat64(f64); got != h {
				t.Fatalf("FromFloat64(ToFloat64(0x%04x)) = 0x%04x", h, got)
			}
			if got := fp16.FromFloat64TiesAway(f64); got != h {
				t.Fatalf("FromFloat64TiesAway(ToFloat64(0x%04x)) = 0x%04x", h, got)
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

	// Exact halfway between 1.0 (0x3c00, even) and 1.0 + 2^-10 (0x3c01, odd): 1.0 + 2^-11
	halfEven := 1.0 + math.Ldexp(1.0, -11)
	if got := fp16.FromFloat64(halfEven); got != 0x3c00 {
		t.Fatalf("RNE(1+2^-11) = 0x%04x, want 0x3c00", got)
	}
	if got := fp16.FromFloat64TiesAway(halfEven); got != 0x3c01 {
		t.Fatalf("TiesAway(1+2^-11) = 0x%04x, want 0x3c01", got)
	}

	// Exact halfway between 0x3c01 (odd) and 0x3c02 (even): both round to 0x3c02
	halfOdd := 1.0 + math.Ldexp(3.0, -11)
	if got := fp16.FromFloat64(halfOdd); got != 0x3c02 {
		t.Fatalf("RNE(1+3*2^-11) = 0x%04x, want 0x3c02", got)
	}
	if got := fp16.FromFloat64TiesAway(halfOdd); got != 0x3c02 {
		t.Fatalf("TiesAway(1+3*2^-11) = 0x%04x, want 0x3c02", got)
	}

	// Negative halfway between -1.0 and -(1+2^-10)
	if got := fp16.FromFloat64(-halfEven); got != 0xbc00 {
		t.Fatalf("RNE(-(1+2^-11)) = 0x%04x, want 0xbc00", got)
	}
	if got := fp16.FromFloat64TiesAway(-halfEven); got != 0xbc01 {
		t.Fatalf("TiesAway(-(1+2^-11)) = 0x%04x, want 0xbc01", got)
	}

	// Halfway tie at 2^-25: round-to-nearest-even -> 0, ties-away -> smallest subnormal 0x0001.
	halfSub := math.Ldexp(1.0, -25)
	if got := fp16.FromFloat64(halfSub); got != fp16.PosZero {
		t.Fatalf("FromFloat64(2^-25) = 0x%04x, want 0x0000", got)
	}
	if got := fp16.FromFloat64TiesAway(halfSub); got != 0x0001 {
		t.Fatalf("FromFloat64TiesAway(2^-25) = 0x%04x, want 0x0001", got)
	}
	if got := fp16.FromFloat64(math.Nextafter(halfSub, 1.0)); got != 0x0001 {
		t.Fatalf("RNE(2^-25 + eps) = 0x%04x, want 0x0001", got)
	}

	// Subnormal rounding up into smallest normal (2^-14)
	nearNormal := math.Ldexp(1.0, -14) - math.Ldexp(1.0, -26)
	if got := fp16.FromFloat64(nearNormal); got != 0x0400 {
		t.Fatalf("RNE(2^-14 - 2^-26) = 0x%04x, want 0x0400", got)
	}

	// Max finite fp16 = 65504. Halfway to 65536 is 65520.
	if got := fp16.FromFloat64(65504.0); got != 0x7bff {
		t.Fatalf("FromFloat64(65504) = 0x%04x, want 0x7bff", got)
	}
	if got := fp16.FromFloat64(65520.0); got != fp16.PosInf {
		t.Fatalf("FromFloat64(65520) = 0x%04x, want +Inf", got)
	}
	if got := fp16.FromFloat64(-65520.0); got != fp16.NegInf {
		t.Fatalf("FromFloat64(-65520) = 0x%04x, want -Inf", got)
	}
	if got := fp16.FromFloat64(65519.0); got != 0x7bff {
		t.Fatalf("FromFloat64(65519) = 0x%04x, want 0x7bff", got)
	}

	// Overflow to +/-Inf.
	if got := fp16.FromFloat32(65536.0); got != fp16.PosInf {
		t.Fatalf("FromFloat32(65536) = 0x%04x, want PosInf", got)
	}
	if got := fp16.FromFloat32(-65536.0); got != fp16.NegInf {
		t.Fatalf("FromFloat32(-65536) = 0x%04x, want NegInf", got)
	}

	// All float64 NaN bit patterns (positive/negative, quiet/signaling, arbitrary payloads)
	// must canonicalize to 0x7e00 (matching Vane/Float16.lean floatToF16Rounded).
	for _, rawBits := range []uint64{
		0x7ff8000000000000, // +qNaN
		0xfff8000000000000, // -qNaN
		0x7ff0000000000001, // +sNaN (min payload)
		0xfff0000000000001, // -sNaN (min payload)
		0x7ff8123456789abc, // +qNaN with payload
		0xffffffffffffffff, // -qNaN all ones
	} {
		f := math.Float64frombits(rawBits)
		if got := fp16.FromFloat64(f); got != fp16.QuietNaN {
			t.Fatalf("FromFloat64(0x%016x) = 0x%04x, want QuietNaN 0x%04x", rawBits, got, fp16.QuietNaN)
		}
		if got := fp16.FromFloat64TiesAway(f); got != fp16.QuietNaN {
			t.Fatalf("FromFloat64TiesAway(0x%016x) = 0x%04x, want QuietNaN 0x%04x", rawBits, got, fp16.QuietNaN)
		}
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
	if d := fp16.ULPDistance(0x03ff, 0x0400); d != 1 {
		t.Fatalf("ULPDistance(0x03ff, 0x0400) = %d, want 1", d)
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

func TestValInH17AndRNA16(t *testing.T) {
	// Extended exponent-31 binade on H17
	if v := fp16.ValInH17(0x7c00); v != 65536.0 {
		t.Fatalf("ValInH17(0x7c00) = %g, want 65536", v)
	}
	if v := fp16.ValInH17(0x7d00); v != 81920.0 {
		t.Fatalf("ValInH17(0x7d00) = %g, want 81920", v)
	}
	if v := fp16.ValInH17(0x7e00); v != 98304.0 {
		t.Fatalf("ValInH17(0x7e00) = %g, want 98304", v)
	}
	if v := fp16.ValInH17(0x7fff); v != 131008.0 {
		t.Fatalf("ValInH17(0x7fff) = %g, want 131008", v)
	}
	if v := fp16.ValInH17(0xfc00); v != -65536.0 {
		t.Fatalf("ValInH17(0xfc00) = %g, want -65536", v)
	}
	if v := fp16.ValInH17(0xffff); v != -131008.0 {
		t.Fatalf("ValInH17(0xffff) = %g, want -131008", v)
	}
	// Normal values unchanged
	if v := fp16.ValInH17(0x3c00); v != 1.0 {
		t.Fatalf("ValInH17(0x3c00) = %g, want 1.0", v)
	}

	// RNA16 semantics
	if got := fp16.RNA16(math.NaN()); got != fp16.PosZero {
		t.Fatalf("RNA16(NaN) = 0x%04x, want +0", got)
	}
	if got := fp16.RNA16(math.Copysign(0, -1)); got != fp16.PosZero {
		t.Fatalf("RNA16(-0) = 0x%04x, want +0", got)
	}
	if got := fp16.RNA16(1.0 + math.Ldexp(1.0, -11)); got != 0x3c01 {
		t.Fatalf("RNA16(1+2^-11) = 0x%04x, want 0x3c01 (ties away)", got)
	}
	if got := fp16.RNA16(math.Ldexp(1.0, -25)); got != 0x0001 {
		t.Fatalf("RNA16(2^-25) = 0x%04x, want 0x0001 (subnormal ties away)", got)
	}
	if got := fp16.RNA16(65520.0); got != fp16.PosInf {
		t.Fatalf("RNA16(65520) = 0x%04x, want +inf", got)
	}
	if got := fp16.RNA16(-65520.0); got != fp16.NegInf {
		t.Fatalf("RNA16(-65520) = 0x%04x, want -inf", got)
	}
	if got := fp16.RNA16(65519.0); got != 0x7bff {
		t.Fatalf("RNA16(65519) = 0x%04x, want 0x7bff", got)
	}

	// RNA16Step keeps 11 bits at the value's own exponent with no upper exponent bound.
	if got := fp16.RNA16Step(65520.0); got != 65536.0 {
		t.Fatalf("RNA16Step(65520) = %g, want 65536", got)
	}
	if got := fp16.RNA16Step(98304.0); got != 98304.0 {
		t.Fatalf("RNA16Step(98304) = %g, want 98304", got)
	}
	if got := fp16.RNA16Step(98336.0); got != 98368.0 {
		t.Fatalf("RNA16Step(98336) = %g, want 98368", got)
	}
	if got := fp16.RNA16Step(131040.0); got != 131072.0 {
		t.Fatalf("RNA16Step(131040) = %g, want 131072", got)
	}
	if got := fp16.RNA16Step(-180000.0); got != -179968.0 {
		t.Fatalf("RNA16Step(-180000) = %g, want -179968", got)
	}
	for _, c := range []struct{ in, want float64 }{
		{fp16.PEChainTop, fp16.PEChainTop},
		{-fp16.PEChainTop, -fp16.PEChainTop},
		{fp16.PEChainTop * 3, fp16.PEChainTop},
		{-fp16.PEChainTop * 3, -fp16.PEChainTop},
		{math.Inf(1), fp16.PEChainTop},
		{math.Inf(-1), -fp16.PEChainTop},
		{fp16.PEChainTop * 0.75, fp16.PEChainTop * 0.75},
		{fp16.PEChainTop * 0, 0},
		{fp16.PEChainTop + -fp16.PEChainTop, 0},
		{math.NaN(), 0},
	} {
		if got := fp16.RNA16Step(c.in); got != c.want {
			t.Fatalf("RNA16Step(%g) = %g, want %g", c.in, got, c.want)
		}
	}

	// ValConstPE: finite words are binary16; exponent 31 is +-PEChainTop by sign bit.
	for _, c := range []struct {
		h    uint16
		want float64
	}{
		{0x3c00, 1}, {0xc000, -2}, {0x7bff, 65504}, {0x0001, 0x1p-24},
		{0x7c00, fp16.PEChainTop}, {0x7c01, fp16.PEChainTop}, {0x7e00, fp16.PEChainTop}, {0x7fff, fp16.PEChainTop},
		{0xfc00, -fp16.PEChainTop}, {0xfe00, -fp16.PEChainTop}, {0xffff, -fp16.PEChainTop},
	} {
		if got := fp16.ValConstPE(c.h); got != c.want {
			t.Fatalf("ValConstPE(0x%04x) = %g, want %g", c.h, got, c.want)
		}
	}
}

func TestRNA16PESubnormalTwoStep(t *testing.T) {
	v := fp16.ToFloat64(0x1784)
	if got := fp16.RNA16PE(v * v); got != 0x0039 {
		t.Fatalf("RNA16PE(square(0x1784)) = 0x%04x, want 0x0039", got)
	}
	if got := fp16.RNA16(v * v); got != 0x0038 {
		t.Fatalf("RNA16(square(0x1784)) = 0x%04x, want 0x0038 (one-step)", got)
	}
	sub := math.Ldexp(56.4846, -24)
	if got := fp16.RNA16PE(-sub); got != 0x8039 {
		t.Fatalf("RNA16PE(-56.4846*2^-24) = 0x%04x, want 0x8039", got)
	}
	for i := 0; i <= 0xffff; i++ {
		h := uint16(i)
		if fp16.IsNaN(h) {
			continue
		}
		f := fp16.ToFloat64(h)
		if fp16.RNA16PE(f) != fp16.RNA16(f) {
			t.Fatalf("RNA16PE(0x%04x) = 0x%04x, RNA16 = 0x%04x", h, fp16.RNA16PE(f), fp16.RNA16(f))
		}
	}
	for _, f := range []float64{1.0 + math.Ldexp(1, -11), 65520, -65520, 65519, math.NaN(), math.Copysign(0, -1), math.Ldexp(1, -25), math.Ldexp(1, -26), math.Ldexp(1023.5, -24)} {
		if fp16.RNA16PE(f) != fp16.RNA16(f) {
			t.Fatalf("RNA16PE(%g) = 0x%04x, RNA16 = 0x%04x", f, fp16.RNA16PE(f), fp16.RNA16(f))
		}
	}
}

func TestRNA16StepKeepsSubnormalIntermediateAt11Bits(t *testing.T) {
	in := math.Ldexp(349.42578125, -24)
	if got, want := fp16.RNA16Step(in), math.Ldexp(349.5, -24); got != want {
		t.Fatalf("RNA16Step(349.42578125*2^-24) = %g, want %g", got, want)
	}
	if got, want := fp16.RNA16Step(-in), math.Ldexp(-349.5, -24); got != want {
		t.Fatalf("RNA16Step(-349.42578125*2^-24) = %g, want %g", got, want)
	}
	tiny := math.Ldexp(1025.5, -50)
	if got, want := fp16.RNA16Step(tiny), math.Ldexp(1026, -50); got != want {
		t.Fatalf("RNA16Step(1025.5*2^-50) = %g, want %g", got, want)
	}
	for i := 0x0400; i < 0x7c00; i++ {
		f := fp16.ToFloat64(uint16(i)) * 1.0001
		if got, want := fp16.RNA16Step(f), fp16.ToFloat64(fp16.RNA16(f)); f < 65520 && got != want {
			t.Fatalf("RNA16Step(%g) = %g, RNA16 gives %g", f, got, want)
		}
	}
}
