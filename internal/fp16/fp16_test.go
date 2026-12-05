package fp16

import (
	"math"
	"testing"
)

func TestExhaustiveRoundTrip(t *testing.T) {
	for i := 0; i <= 0xffff; i++ {
		h := uint16(i)
		f32 := ToFloat32(h)
		f64 := ToFloat64(h)
		if IsNaN(h) {
			if !math.IsNaN(f64) || !math.IsNaN(float64(f32)) {
				t.Fatalf("0x%04x expected NaN, got f32=%v f64=%v", h, f32, f64)
			}
			rt := FromFloat64(f64)
			if !IsNaN(rt) {
				t.Fatalf("0x%04x NaN roundtrip produced non-NaN 0x%04x", h, rt)
			}
			continue
		}
		if float64(f32) != f64 {
			t.Fatalf("0x%04x f32=%v != f64=%v", h, f32, f64)
		}
		if rt := FromFloat64(f64); rt != h {
			t.Fatalf("FromFloat64(ToFloat64(0x%04x)) = 0x%04x (val=%g)", h, rt, f64)
		}
		if rt := FromFloat32(f32); rt != h {
			t.Fatalf("FromFloat32(ToFloat32(0x%04x)) = 0x%04x", h, rt)
		}
		if rt := FromFloat64TiesAway(f64); rt != h {
			t.Fatalf("FromFloat64TiesAway(ToFloat64(0x%04x)) = 0x%04x", h, rt)
		}
	}
}

func TestRoundingAndBoundaries(t *testing.T) {
	// Exact halfway between 1.0 (0x3c00, even) and 1.0 + 2^-10 (0x3c01, odd): 1.0 + 2^-11
	halfEven := 1.0 + math.Ldexp(1.0, -11)
	if got := FromFloat64(halfEven); got != 0x3c00 {
		t.Fatalf("RNE(1+2^-11) = 0x%04x, want 0x3c00", got)
	}
	if got := FromFloat64TiesAway(halfEven); got != 0x3c01 {
		t.Fatalf("TiesAway(1+2^-11) = 0x%04x, want 0x3c01", got)
	}

	// Exact halfway between 0x3c01 (odd) and 0x3c02 (even): both round to 0x3c02
	halfOdd := 1.0 + math.Ldexp(3.0, -11)
	if got := FromFloat64(halfOdd); got != 0x3c02 {
		t.Fatalf("RNE(1+3*2^-11) = 0x%04x, want 0x3c02", got)
	}
	if got := FromFloat64TiesAway(halfOdd); got != 0x3c02 {
		t.Fatalf("TiesAway(1+3*2^-11) = 0x%04x, want 0x3c02", got)
	}

	// Negative halfway between -1.0 and -(1+2^-10)
	if got := FromFloat64(-halfEven); got != 0xbc00 {
		t.Fatalf("RNE(-(1+2^-11)) = 0x%04x, want 0xbc00", got)
	}
	if got := FromFloat64TiesAway(-halfEven); got != 0xbc01 {
		t.Fatalf("TiesAway(-(1+2^-11)) = 0x%04x, want 0xbc01", got)
	}

	// Subnormal boundary: half of min subnormal = 2^-25
	halfSub := math.Ldexp(1.0, -25)
	if got := FromFloat64(halfSub); got != PosZero {
		t.Fatalf("RNE(2^-25) = 0x%04x, want +0", got)
	}
	if got := FromFloat64TiesAway(halfSub); got != 0x0001 {
		t.Fatalf("TiesAway(2^-25) = 0x%04x, want 0x0001", got)
	}
	if got := FromFloat64(math.Nextafter(halfSub, 1.0)); got != 0x0001 {
		t.Fatalf("RNE(2^-25 + eps) = 0x%04x, want 0x0001", got)
	}

	// Subnormal rounding up into smallest normal (2^-14)
	nearNormal := math.Ldexp(1.0, -14) - math.Ldexp(1.0, -26)
	if got := FromFloat64(nearNormal); got != 0x0400 {
		t.Fatalf("RNE(2^-14 - 2^-26) = 0x%04x, want 0x0400", got)
	}

	// Max finite fp16 = 65504. Halfway to 65536 is 65520.
	if got := FromFloat64(65504.0); got != 0x7bff {
		t.Fatalf("FromFloat64(65504) = 0x%04x, want 0x7bff", got)
	}
	if got := FromFloat64(65520.0); got != PosInf {
		t.Fatalf("FromFloat64(65520) = 0x%04x, want +Inf", got)
	}
	if got := FromFloat64(-65520.0); got != NegInf {
		t.Fatalf("FromFloat64(-65520) = 0x%04x, want -Inf", got)
	}
	if got := FromFloat64(65519.0); got != 0x7bff {
		t.Fatalf("FromFloat64(65519) = 0x%04x, want 0x7bff", got)
	}

	// Signed zeros
	if got := FromFloat64(math.Copysign(0, -1)); got != NegZero {
		t.Fatalf("FromFloat64(-0.0) = 0x%04x, want 0x8000", got)
	}
	if got := FromFloat64(0.0); got != PosZero {
		t.Fatalf("FromFloat64(+0.0) = 0x%04x, want 0x0000", got)
	}
}

func TestULPLattice(t *testing.T) {
	if ULPDistance(PosZero, NegZero) != 0 {
		t.Fatalf("ULPDistance(+0, -0) != 0")
	}
	if ULPDistance(0x0001, 0x8001) != 2 {
		t.Fatalf("ULPDistance(+minsub, -minsub) = %d, want 2", ULPDistance(0x0001, 0x8001))
	}
	if ULPDistance(0x3c00, 0x3c01) != 1 {
		t.Fatalf("ULPDistance(1.0, 1.0+ulp) != 1")
	}
	// Subnormal max (0x03ff) to normal min (0x0400) is 1 ULP
	if ULPDistance(0x03ff, 0x0400) != 1 {
		t.Fatalf("ULPDistance(0x03ff, 0x0400) != 1")
	}
}

func TestValInH17AndRNA16(t *testing.T) {
	// Extended exponent-31 binade on H17
	if v := ValInH17(0x7c00); v != 65536.0 {
		t.Fatalf("ValInH17(0x7c00) = %g, want 65536", v)
	}
	if v := ValInH17(0x7d00); v != 81920.0 {
		t.Fatalf("ValInH17(0x7d00) = %g, want 81920", v)
	}
	if v := ValInH17(0x7e00); v != 98304.0 {
		t.Fatalf("ValInH17(0x7e00) = %g, want 98304", v)
	}
	if v := ValInH17(0x7fff); v != 131008.0 {
		t.Fatalf("ValInH17(0x7fff) = %g, want 131008", v)
	}
	if v := ValInH17(0xfc00); v != -65536.0 {
		t.Fatalf("ValInH17(0xfc00) = %g, want -65536", v)
	}
	if v := ValInH17(0xffff); v != -131008.0 {
		t.Fatalf("ValInH17(0xffff) = %g, want -131008", v)
	}
	// Normal values unchanged
	if v := ValInH17(0x3c00); v != 1.0 {
		t.Fatalf("ValInH17(0x3c00) = %g, want 1.0", v)
	}

	// RNA16 semantics
	if got := RNA16(math.NaN()); got != PosZero {
		t.Fatalf("RNA16(NaN) = 0x%04x, want +0", got)
	}
	if got := RNA16(math.Copysign(0, -1)); got != PosZero {
		t.Fatalf("RNA16(-0) = 0x%04x, want +0", got)
	}
	if got := RNA16(1.0 + math.Ldexp(1.0, -11)); got != 0x3c01 {
		t.Fatalf("RNA16(1+2^-11) = 0x%04x, want 0x3c01 (ties away)", got)
	}
	if got := RNA16(math.Ldexp(1.0, -25)); got != 0x0001 {
		t.Fatalf("RNA16(2^-25) = 0x%04x, want 0x0001 (subnormal ties away)", got)
	}
	if got := RNA16(65520.0); got != PosInf {
		t.Fatalf("RNA16(65520) = 0x%04x, want +inf", got)
	}
	if got := RNA16(-65520.0); got != NegInf {
		t.Fatalf("RNA16(-65520) = 0x%04x, want -inf", got)
	}
	if got := RNA16(65519.0); got != 0x7bff {
		t.Fatalf("RNA16(65519) = 0x%04x, want 0x7bff", got)
	}

	// RNA16Step keeps 11 bits at the value's own exponent with no upper exponent bound.
	if got := RNA16Step(65520.0); got != 65536.0 {
		t.Fatalf("RNA16Step(65520) = %g, want 65536", got)
	}
	if got := RNA16Step(98304.0); got != 98304.0 {
		t.Fatalf("RNA16Step(98304) = %g, want 98304", got)
	}
	if got := RNA16Step(98336.0); got != 98368.0 { // halfway 98304 + 32 -> ties away to 98368
		t.Fatalf("RNA16Step(98336) = %g, want 98368", got)
	}
	if got := RNA16Step(131040.0); got != 131072.0 { // halfway 131008 + 32 -> ties away
		t.Fatalf("RNA16Step(131040) = %g, want 131072", got)
	}
	if got := RNA16Step(-180000.0); got != -179968.0 { // grid of 128 in [2^17, 2^18)
		t.Fatalf("RNA16Step(-180000) = %g, want -179968", got)
	}
	// The only bound is the clamp at +-PEChainTop; there is no infinity or NaN.
	for _, c := range []struct{ in, want float64 }{
		{PEChainTop, PEChainTop},
		{-PEChainTop, -PEChainTop},
		{PEChainTop * 3, PEChainTop},
		{-PEChainTop * 3, -PEChainTop},
		{math.Inf(1), PEChainTop},
		{math.Inf(-1), -PEChainTop},
		{PEChainTop * 0.75, PEChainTop * 0.75},
		{PEChainTop * 0, 0},
		{PEChainTop + -PEChainTop, 0},
		{math.NaN(), 0},
	} {
		if got := RNA16Step(c.in); got != c.want {
			t.Fatalf("RNA16Step(%g) = %g, want %g", c.in, got, c.want)
		}
	}

	// ValConstPE: finite words are binary16; exponent 31 is +-PEChainTop by sign bit.
	for _, c := range []struct {
		h    uint16
		want float64
	}{
		{0x3c00, 1}, {0xc000, -2}, {0x7bff, 65504}, {0x0001, 0x1p-24},
		{0x7c00, PEChainTop}, {0x7c01, PEChainTop}, {0x7e00, PEChainTop}, {0x7fff, PEChainTop},
		{0xfc00, -PEChainTop}, {0xfe00, -PEChainTop}, {0xffff, -PEChainTop},
	} {
		if got := ValConstPE(c.h); got != c.want {
			t.Fatalf("ValConstPE(0x%04x) = %g, want %g", c.h, got, c.want)
		}
	}

	// PrevF16
	if PrevF16(0x0000) != 0x8001 || PrevF16(0x8000) != 0x8001 {
		t.Fatalf("PrevF16(+-0) != 0x8001")
	}
	if PrevF16(0x0001) != 0x0000 || PrevF16(0x3c00) != 0x3bff {
		t.Fatalf("PrevF16 positive mismatch")
	}
	if PrevF16(0x8001) != 0x8002 || PrevF16(0xfbff) != 0xfc00 || PrevF16(0xfc00) != 0xfc00 {
		t.Fatalf("PrevF16 negative mismatch")
	}
}

func TestRNA16PESubnormalTwoStep(t *testing.T) {
	// Device: square(0x1784) = 0x0039 on H16 and H17. Exact square is 56.4846 * 2^-24;
	// 11-bit rounding gives 56.5 * 2^-24, which then rounds away to 57.
	v := ToFloat64(0x1784)
	if got := RNA16PE(v * v); got != 0x0039 {
		t.Fatalf("RNA16PE(square(0x1784)) = 0x%04x, want 0x0039", got)
	}
	if got := RNA16(v * v); got != 0x0038 {
		t.Fatalf("RNA16(square(0x1784)) = 0x%04x, want 0x0038 (one-step)", got)
	}
	sub := math.Ldexp(56.4846, -24)
	if got := RNA16PE(-sub); got != 0x8039 {
		t.Fatalf("RNA16PE(-56.4846*2^-24) = 0x%04x, want 0x8039", got)
	}
	// RNA16PE agrees with RNA16 on every fp16 value and on normal-range ties and specials.
	for i := 0; i <= 0xffff; i++ {
		h := uint16(i)
		if IsNaN(h) {
			continue
		}
		f := ToFloat64(h)
		if RNA16PE(f) != RNA16(f) {
			t.Fatalf("RNA16PE(0x%04x) = 0x%04x, RNA16 = 0x%04x", h, RNA16PE(f), RNA16(f))
		}
	}
	for _, f := range []float64{1.0 + math.Ldexp(1, -11), 65520, -65520, 65519, math.NaN(), math.Copysign(0, -1), math.Ldexp(1, -25), math.Ldexp(1, -26), math.Ldexp(1023.5, -24)} {
		if RNA16PE(f) != RNA16(f) {
			t.Fatalf("RNA16PE(%g) = 0x%04x, RNA16 = 0x%04x", f, RNA16PE(f), RNA16(f))
		}
	}
}

func TestRNA16StepKeepsSubnormalIntermediateAt11Bits(t *testing.T) {
	// 349.42578125 * 2^-24 rounds to 349.5 * 2^-24 (11 bits), not onto the 2^-24 grid.
	in := math.Ldexp(349.42578125, -24)
	if got, want := RNA16Step(in), math.Ldexp(349.5, -24); got != want {
		t.Fatalf("RNA16Step(349.42578125*2^-24) = %g, want %g", got, want)
	}
	if got, want := RNA16Step(-in), math.Ldexp(-349.5, -24); got != want {
		t.Fatalf("RNA16Step(-349.42578125*2^-24) = %g, want %g", got, want)
	}
	// Far below the fp16 range the 11-bit value is kept, not flushed.
	tiny := math.Ldexp(1025.5, -50)
	if got, want := RNA16Step(tiny), math.Ldexp(1026, -50); got != want {
		t.Fatalf("RNA16Step(1025.5*2^-50) = %g, want %g", got, want)
	}
	// In the normal fp16 range it equals RNA16.
	for i := 0x0400; i < 0x7c00; i++ {
		f := ToFloat64(uint16(i)) * 1.0001
		if got, want := RNA16Step(f), ToFloat64(RNA16(f)); f < 65520 && got != want {
			t.Fatalf("RNA16Step(%g) = %g, RNA16 gives %g", f, got, want)
		}
	}
}
