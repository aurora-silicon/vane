// Package fp16 provides IEEE-754 binary16 (FP16) conversion, canonicalization,
// little-endian encoding, and ULP inspection utilities for ANE surface packing
// and unpacking.
package fp16

import (
	internalfp16 "github.com/aurora-silicon/vane/internal/fp16"
)

// Special IEEE-754 binary16 bit patterns.
const (
	PosZero  uint16 = internalfp16.PosZero
	NegZero  uint16 = internalfp16.NegZero
	PosInf   uint16 = internalfp16.PosInf
	NegInf   uint16 = internalfp16.NegInf
	QuietNaN uint16 = internalfp16.QuietNaN
)

// IsNaN reports whether h is an IEEE-754 binary16 NaN.
func IsNaN(h uint16) bool {
	return internalfp16.IsNaN(h)
}

// IsInf reports whether h is an infinity according to sign:
// sign > 0 checks +Inf, sign < 0 checks -Inf, sign == 0 checks either.
func IsInf(h uint16, sign int) bool {
	return internalfp16.IsInf(h, sign)
}

// IsFinite reports whether h is neither NaN nor Inf.
func IsFinite(h uint16) bool {
	return internalfp16.IsFinite(h)
}

// UnbiasedExp returns the unbiased IEEE-754 binary16 exponent.
// Subnormal and zero values return -14 (the effective exponent of binary16 subnormals).
func UnbiasedExp(h uint16) int {
	return internalfp16.UnbiasedExp(h)
}

// ToFloat32 converts an IEEE-754 binary16 bit pattern to float32 exactly.
func ToFloat32(h uint16) float32 {
	return internalfp16.ToFloat32(h)
}

// ToFloat64 converts an IEEE-754 binary16 bit pattern to float64 exactly.
func ToFloat64(h uint16) float64 {
	return internalfp16.ToFloat64(h)
}

// FromFloat32 converts a float32 to IEEE-754 binary16 using round-to-nearest-even.
func FromFloat32(f float32) uint16 {
	return internalfp16.FromFloat32(f)
}

// FromFloat64 converts a float64 to IEEE-754 binary16 using round-to-nearest-even.
func FromFloat64(f float64) uint16 {
	return internalfp16.FromFloat64(f)
}

// FromFloat64TiesAway converts a float64 to IEEE-754 binary16 using ties-away-from-zero rounding.
func FromFloat64TiesAway(f float64) uint16 {
	return internalfp16.FromFloat64TiesAway(f)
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
	return CanonicalizeZero(internalfp16.FromFloat32(f))
}

// PrevF16 returns the next smaller IEEE-754 binary16 bit pattern strictly below b,
// saturating at -Inf (0xfc00).
func PrevF16(b uint16) uint16 {
	return internalfp16.PrevF16(b)
}

// NextF16 returns the next larger IEEE-754 binary16 bit pattern strictly above b,
// saturating at +Inf (0x7c00).
func NextF16(b uint16) uint16 {
	return internalfp16.NextF16(b)
}

// OrderedInt maps a finite IEEE-754 binary16 value onto a monotonic int32 ULP lattice
// where -0.0 and +0.0 both map to 0.
func OrderedInt(h uint16) int32 {
	return internalfp16.OrderedInt(h)
}

// ULPDistance returns the ULP distance between two finite binary16 values.
func ULPDistance(a, b uint16) int32 {
	return internalfp16.ULPDistance(a, b)
}

// DecodeLE decodes a little-endian byte slice into IEEE-754 binary16 values.
func DecodeLE(b []byte) ([]uint16, error) {
	return internalfp16.DecodeLE(b)
}

// EncodeLE encodes IEEE-754 binary16 values into a little-endian byte slice.
func EncodeLE(vals []uint16) []byte {
	return internalfp16.EncodeLE(vals)
}
