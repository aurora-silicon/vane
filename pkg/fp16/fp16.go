// Package fp16 provides exact IEEE-754 binary16 (FP16) conversions,
// canonicalization, little-endian encoding, ULP utilities, and Apple Neural
// Engine PE/H17 rounding helpers for surface packing and unpacking.
package fp16

import (
	"encoding/binary"
	"fmt"
	"math"
)

// Special IEEE-754 binary16 bit patterns.
const (
	PosZero  uint16 = 0x0000
	NegZero  uint16 = 0x8000
	PosInf   uint16 = 0x7c00
	NegInf   uint16 = 0xfc00
	QuietNaN uint16 = 0x7e00
)

// IsNaN reports whether h is an IEEE-754 binary16 NaN.
func IsNaN(h uint16) bool {
	return (h&0x7c00) == 0x7c00 && (h&0x03ff) != 0
}

// IsInf reports whether h is an infinity according to sign:
// sign > 0 checks +Inf, sign < 0 checks -Inf, sign == 0 checks either.
func IsInf(h uint16, sign int) bool {
	if (h & 0x7fff) != 0x7c00 {
		return false
	}
	if sign > 0 {
		return h == PosInf
	}
	if sign < 0 {
		return h == NegInf
	}
	return true
}

// IsFinite reports whether h is neither NaN nor Inf.
func IsFinite(h uint16) bool {
	return (h & 0x7c00) != 0x7c00
}

// UnbiasedExp returns the unbiased IEEE-754 binary16 exponent.
// Subnormal and zero values return -14 (the effective exponent of binary16 subnormals).
func UnbiasedExp(h uint16) int {
	exp := int((h >> 10) & 0x1f)
	if exp == 0 {
		return -14
	}
	return exp - 15
}

// ToFloat32 converts an IEEE-754 binary16 bit pattern to float32 exactly.
func ToFloat32(h uint16) float32 {
	sign := uint32(h>>15) << 31
	exp := uint32((h >> 10) & 0x1f)
	frac := uint32(h & 0x03ff)

	switch exp {
	case 0:
		if frac == 0 {
			return math.Float32frombits(sign)
		}
		// Normalize subnormal
		e := int32(-14)
		for (frac & 0x0400) == 0 {
			frac <<= 1
			e--
		}
		frac &= 0x03ff
		bits := sign | (uint32(e+127) << 23) | (frac << 13)
		return math.Float32frombits(bits)
	case 0x1f:
		if frac == 0 {
			return math.Float32frombits(sign | 0x7f800000)
		}
		// Quiet NaN preserving payload bits
		return math.Float32frombits(sign | 0x7fc00000 | (frac << 13))
	default:
		bits := sign | ((exp + (127 - 15)) << 23) | (frac << 13)
		return math.Float32frombits(bits)
	}
}

// ToFloat64 converts an IEEE-754 binary16 bit pattern to float64 exactly.
func ToFloat64(h uint16) float64 {
	return float64(ToFloat32(h))
}

// fromFloat64Rounded converts float64 directly to IEEE-754 binary16 without double rounding.
// If tiesAway is false, uses IEEE-754 round-to-nearest-even; if true, rounds ties away from zero.
func fromFloat64Rounded(f float64, tiesAway bool) uint16 {
	bits := math.Float64bits(f)
	sign := uint16((bits >> 48) & 0x8000)
	exp := int((bits >> 52) & 0x7ff)
	frac := bits & ((uint64(1) << 52) - 1)

	if exp == 0x7ff {
		if frac == 0 {
			return sign | PosInf
		}
		// Canonical quiet NaN (matching Vane/Float16.lean floatToF16Rounded).
		return QuietNaN
	}
	if exp == 0 {
		// Float64 zero or subnormal (|f| < 2^-1022 << 2^-25) -> signed zero
		return sign
	}

	e := exp - 1023
	sig := (uint64(1) << 52) | frac // 53-bit significand with implicit 1 at bit 52

	// Overflow check (above max finite normal range; threshold handled after rounding)
	if e > 16 {
		return sign | PosInf
	}

	// Normal fp16 range: e >= -14
	if e >= -14 {
		const shift = 42
		q := sig >> shift
		rem := sig & ((uint64(1) << shift) - 1)
		const half = uint64(1) << (shift - 1)
		roundUp := rem > half || (rem == half && (tiesAway || (q&1) == 1))
		if roundUp {
			q++
			if q == 0x800 {
				q = 0x400
				e++
			}
		}
		if e > 15 {
			return sign | PosInf
		}
		return sign | uint16(e+15)<<10 | uint16(q&0x3ff)
	}

	// Subnormal / underflow range: e < -14. Target LSB is 2^-24, sig LSB is 2^(e-52).
	// shift = (-24) - (e - 52) = 28 - e.
	shift := 28 - e
	if shift > 53 {
		return sign
	}
	if shift == 53 {
		// e == -25: value is in [2^-25, 2^-24). Halfway is 2^-25 (frac == 0).
		if tiesAway || frac > 0 {
			return sign | 0x0001
		}
		return sign
	}

	// 43 <= shift <= 52
	q := sig >> uint(shift)
	rem := sig & ((uint64(1) << uint(shift)) - 1)
	half := uint64(1) << uint(shift-1)
	roundUp := rem > half || (rem == half && (tiesAway || (q&1) == 1))
	if roundUp {
		q++
	}
	if q == 0x400 {
		// Rounded up into smallest normal (2^-14)
		return sign | 0x0400
	}
	return sign | uint16(q)
}

// FromFloat64 converts a float64 to IEEE-754 binary16 using round-to-nearest-even.
func FromFloat64(f float64) uint16 {
	return fromFloat64Rounded(f, false)
}

// FromFloat32 converts a float32 to IEEE-754 binary16 using round-to-nearest-even.
func FromFloat32(f float32) uint16 {
	return fromFloat64Rounded(float64(f), false)
}

// FromFloat64TiesAway converts a float64 to IEEE-754 binary16 using ties-away-from-zero rounding.
func FromFloat64TiesAway(f float64) uint16 {
	return fromFloat64Rounded(f, true)
}

// CanonicalizeZero maps IEEE-754 binary16 -0.0 (0x8000) to +0.0 (0x0000),
// leaving all other bit patterns unchanged. ANE chains with
// requires_ne_norm_inputs=true reject -0.0 inputs.
func CanonicalizeZero(h uint16) uint16 {
	if h == NegZero {
		return PosZero
	}
	return h
}

// CanonicalizeZeroBytes replaces every little-endian FP16 -0.0 (0x00, 0x80)
// element in buf with +0.0 (0x00, 0x00) in place. Any trailing odd byte is
// left untouched.
func CanonicalizeZeroBytes(buf []byte) {
	for i := 0; i+1 < len(buf); i += 2 {
		if buf[i] == 0x00 && buf[i+1] == 0x80 {
			buf[i+1] = 0x00
		}
	}
}

// FromFloat32Canonical converts a float32 to IEEE-754 binary16 using
// round-to-nearest-even and canonicalizes -0.0 to +0.0.
func FromFloat32Canonical(f float32) uint16 {
	return CanonicalizeZero(FromFloat32(f))
}

// ValInH17 decodes an fp16 bit pattern using H17 PE datapath semantics:
// standard binary16 for exp in 0..30, and finite extended binade
// +-(1 + mantissa/1024)*2^16 for exp == 31 (0x7c00..0x7fff and 0xfc00..0xffff).
func ValInH17(h uint16) float64 {
	if (h & 0x7c00) != 0x7c00 {
		return ToFloat64(h)
	}
	frac := float64(h & 0x03ff)
	mag := (1.0 + frac/1024.0) * 65536.0
	if (h & 0x8000) != 0 {
		return -mag
	}
	return mag
}

// RNA16 rounds a float64 to binary16 using PE hardware rna16 semantics:
// 11-bit ties-away-from-zero, subnormals ties-away, overflow >= 65520 -> +-inf,
// -0.0 -> +0.0, and NaN -> +0.0.
func RNA16(x float64) uint16 {
	if math.IsNaN(x) {
		return PosZero
	}
	h := FromFloat64TiesAway(x)
	if h == NegZero {
		return PosZero
	}
	return h
}

// round11 rounds x to an 11-bit significand (10 fraction bits plus the leading bit) at
// x's own exponent, ties away from zero, with no lower exponent bound. The result is
// exact in float64 for every finite x whose 11-bit grid lies above 2^-1074, which covers
// every product, sum or quotient of fp16 operands.
func round11(x float64) float64 {
	if x == 0 || math.IsNaN(x) || math.IsInf(x, 0) {
		return x
	}
	m, e := math.Frexp(x) // x = m * 2^e, 0.5 <= |m| < 1
	return math.Ldexp(math.Round(math.Ldexp(m, 11)), e-11)
}

// RNA16PE rounds a float64 to binary16 the way the Planar Engine (PE) writes results.
// Every PE operation rounds its result to an 11-bit significand at the result's own
// exponent, ties away from zero, however small; only the output writeback converts that
// value to fp16 (RNA16: subnormal grid of 2^-24, ties away; overflow, -0 and NaN as
// RNA16). Device probes of 2026-11-29 on H16 and H17. For normal results this equals
// RNA16; for subnormal ones it rounds twice. For example the exact square of 0x1784 is
// 56.4846 * 2^-24; the first step gives 56.5 * 2^-24 and the second 57 * 2^-24 (0x0039),
// where RNA16 gives 56 * 2^-24 (0x0038).
//
// RNA16PE is for PE results only: other engines have not been probed and use RNA16.
func RNA16PE(x float64) uint16 {
	if math.IsNaN(x) {
		return PosZero
	}
	return RNA16(round11(x))
}

// PEChainTop stands for the largest magnitude a PE 1-source chain holds. The device bound
// itself is not observable: probes only show that it is at least 2^64. 2^128 is a stand-in
// for that unobservable bound, comfortably above anything finite constants can reach.
const PEChainTop = 0x1p128

// ValConstPE decodes the fp16 word of a PE 1-source chain constant (in-scale, bias or
// scale). Finite words have their binary16 value. A word with exponent 31, an infinity or
// any NaN pattern, acts as +PEChainTop or -PEChainTop by its sign bit alone (device probes
// of 2026-11-29, H16 and H17). This is for constants only: an input word with exponent 31
// is read by ValInH17.
func ValConstPE(h uint16) float64 {
	if IsFinite(h) {
		return ToFloat64(h)
	}
	if (h & 0x8000) != 0 {
		return -PEChainTop
	}
	return PEChainTop
}

// RNA16Step models the rounding of every PE 1-source chain step:
//
//	step(x) = clamp(round11(x), -PEChainTop, PEChainTop)
//
// The result is rounded to an 11-bit significand at its own exponent, ties away from
// zero, and carried to the next step at that precision. There is no exponent bound at
// either end: below 2^-14 and above the fp16 range intermediates keep 11 bits, so a later
// step can scale a huge intermediate back into range. There is no infinity or NaN inside
// a chain either; only a non-finite constant (ValConstPE) can bring a step to the clamp.
// Device probes of 2026-11-29, H16 and H17. Only the final writeback of a chain
// (RNA16PE) overflows to infinity, at 65520 and above.
func RNA16Step(x float64) float64 {
	if x == 0 || math.IsNaN(x) {
		return 0.0
	}
	return math.Max(-PEChainTop, math.Min(PEChainTop, round11(x)))
}

// PrevF16 returns the next smaller IEEE-754 binary16 bit pattern strictly below b,
// saturating at -Inf (0xfc00). NaN inputs return canonical QuietNaN (0x7e00).
func PrevF16(b uint16) uint16 {
	if IsNaN(b) {
		return QuietNaN
	}
	if (b & 0x7fff) == 0 {
		return 0x8001 // -2^-24
	}
	if (b & 0x8000) == 0 {
		return b - 1
	}
	if b >= NegInf {
		return NegInf
	}
	return b + 1
}

// NextF16 returns the next larger IEEE-754 binary16 bit pattern strictly above b,
// saturating at +Inf (0x7c00). NaN inputs return canonical QuietNaN (0x7e00).
func NextF16(b uint16) uint16 {
	if IsNaN(b) {
		return QuietNaN
	}
	if (b & 0x7fff) == 0 {
		return 0x0001 // +2^-24
	}
	if (b & 0x8000) != 0 {
		return b - 1
	}
	if b >= PosInf {
		return PosInf
	}
	return b + 1
}

// OrderedInt maps a finite IEEE-754 binary16 value onto a monotonic int32 ULP lattice
// where -0.0 and +0.0 both map to 0.
func OrderedInt(h uint16) int32 {
	mag := int32(h & 0x7fff)
	if (h & 0x8000) != 0 {
		return -mag
	}
	return mag
}

// ULPDistance returns the ULP distance between two finite binary16 values.
func ULPDistance(a, b uint16) int32 {
	d := OrderedInt(a) - OrderedInt(b)
	if d < 0 {
		return -d
	}
	return d
}

// DecodeLE decodes a little-endian byte slice into IEEE-754 binary16 values.
func DecodeLE(b []byte) ([]uint16, error) {
	if len(b)%2 != 0 {
		return nil, fmt.Errorf("fp16 byte buffer length %d must be even", len(b))
	}
	out := make([]uint16, len(b)/2)
	for i := range out {
		out[i] = binary.LittleEndian.Uint16(b[2*i:])
	}
	return out, nil
}

// EncodeLE encodes IEEE-754 binary16 values into a little-endian byte slice.
func EncodeLE(vals []uint16) []byte {
	out := make([]byte, len(vals)*2)
	for i, v := range vals {
		binary.LittleEndian.PutUint16(out[2*i:], v)
	}
	return out
}
