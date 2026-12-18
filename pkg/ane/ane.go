// Package ane provides the public Go runtime SDK for driving Apple Neural Engine
// hardware via Linux accel/ane ABI v3 (/dev/accel/accel*), loading and executing
// compiled Vane HWX chains, managing zero-copy in-place and external dma-buf
// surfaces, computing ANE surface strides, and writing deterministic offline unit
// tests with MockTransport.
package ane

import (
	"math"

	internalane "github.com/aurora-silicon/vane/internal/ane"
	internalref "github.com/aurora-silicon/vane/internal/ref"
)

// Linux accel/ane ABI versions, chip families, and runtime surface constants.
const (
	ABIV1 = internalane.ABIV1
	ABIV2 = internalane.ABIV2
	ABIV3 = internalane.ABIV3

	ChipH13 = internalane.ChipH13
	ChipH14 = internalane.ChipH14
	ChipH16 = internalane.ChipH16
	ChipH17 = internalane.ChipH17

	SectionGeneric        uint32 = internalane.SectionGeneric
	SectionOperation      uint32 = internalane.SectionOperation
	SectionProcedure      uint32 = internalane.SectionProcedure
	SectionTextProperties uint32 = internalane.SectionTextProperties
	SectionsCount         uint32 = internalane.SectionsCount

	MaxSurfaces        = internalane.MaxSurfaces
	PageSize16K        = internalane.PageSize16K
	RowAlignBytes      = internalane.TileRowAlign
	PrologueFrameBytes = internalane.PrologueFrameBytes

	// ExitSkip is the conventional exit code when no matching accel/ane device is present.
	ExitSkip = internalane.ExitSkip
)

// ErrNoMatchingDevice indicates no matching accel/ane device is present.
var ErrNoMatchingDevice = internalane.ErrNoMatchingDevice

// Core transport, capability, and ABI v3 program types aliased directly from
// internal/ane for exact type compatibility across Vane packages.
type (
	Transport      = internalane.Transport
	LinuxTransport = internalane.LinuxTransport
	DeviceCaps     = internalane.DeviceCaps
	LoadedProgram  = internalane.LoadedProgram
	GetCapsArgs    = internalane.GetCapsArgs
	H16LoadArgs    = internalane.H16LoadArgs
)

// IsKnownANE reports whether caps identifies a recognized Linux accel/ane ABI and chip family.
func IsKnownANE(caps DeviceCaps) bool {
	return internalane.IsKnownANE(caps)
}

// QueryCaps issues DRM_IOCTL_ANE_GET_CAPS on an open accel fd.
func QueryCaps(tr Transport, fd int, path string) (DeviceCaps, error) {
	return internalane.QueryCaps(tr, fd, path)
}

// ProbeDevices enumerates accel nodes and returns all known ANE devices across ABI v1, v2, and v3.
func ProbeDevices(tr Transport, devicePath string) ([]DeviceCaps, error) {
	return internalane.ProbeDevices(tr, devicePath)
}

// ProbeDevicesFilter enumerates accel nodes and returns all known ANE devices across
// ABI v1, v2, and v3 (or only those matching abiFilter when abiFilter != 0).
func ProbeDevicesFilter(tr Transport, devicePath string, abiFilter uint32) ([]DeviceCaps, error) {
	return internalane.ProbeDevicesFilter(tr, devicePath, abiFilter)
}

// DiscoverDevice opens and returns (fd, DeviceCaps) for the first matching ABI v3 accel/ane node.
// expectedChip == 0 accepts either H16 or H17.
func DiscoverDevice(tr Transport, devicePath string, expectedChip uint32) (int, DeviceCaps, error) {
	return internalane.DiscoverDevice(tr, devicePath, expectedChip)
}

// DiscoverDeviceABI opens and returns (fd, DeviceCaps) for the first matching accel/ane node.
// expectedABI == 0 accepts any known ABI; expectedChip == 0 accepts any known chip family.
func DiscoverDeviceABI(tr Transport, devicePath string, expectedABI uint32, expectedChip uint32) (int, DeviceCaps, error) {
	return internalane.DiscoverDeviceABI(tr, devicePath, expectedABI, expectedChip)
}

// ExpectedChipFromHWX reads the HWX CPU subtype and returns ChipH16 or ChipH17.
func ExpectedChipFromHWX(hwx []byte) (uint32, error) {
	return internalane.ExpectedChipFromHWX(hwx)
}

// BuildSectionsFromHWX derives the 4 host-built LOAD sections deterministically from HWX bytes.
func BuildSectionsFromHWX(hwx []byte) (map[uint32][]byte, error) {
	return internalane.BuildSectionsFromHWX(hwx)
}

// LoadProgram issues DRM_IOCTL_ANE_H16_LOAD with the HWX and 4 host-built LOAD sections.
func LoadProgram(tr Transport, fd int, hwx []byte, sections map[uint32][]byte) (LoadedProgram, error) {
	return internalane.LoadProgram(tr, fd, hwx, sections)
}

// MmapOffset returns the accel fd mmap offset for surface index i (0-based).
func MmapOffset(surfaceIndex int) int64 {
	return internalane.MmapOffset(surfaceIndex)
}

// AlignUp rounds non-negative n up to a multiple of align (returning n when align <= 0).
// Callers must ensure n >= 0 and that the aligned result does not overflow int.
func AlignUp(n, align int) int {
	return internalref.AlignUp(n, align)
}

// SurfaceRowStride returns the 64-byte-aligned row stride in bytes for w FP16 elements.
// Returns 0 when w <= 0 or the result overflows int.
func SurfaceRowStride(w int) int {
	if w <= 0 || w > (math.MaxInt-(RowAlignBytes-1))/2 {
		return 0
	}
	return AlignUp(2*w, RowAlignBytes)
}

// SurfacePlaneStride returns the byte stride of one [h, w] FP16 spatial plane.
// Returns 0 when h <= 0, w <= 0, or the result overflows int.
func SurfacePlaneStride(h, w int) int {
	if h <= 0 {
		return 0
	}
	rs := SurfaceRowStride(w)
	if rs == 0 || h > math.MaxInt/rs {
		return 0
	}
	return h * rs
}

// SurfaceSpan returns the total byte size of a [1, c, h, w] FP16 ANE CHW surface.
// Returns 0 when c <= 0, h <= 0, w <= 0, or the result overflows int.
func SurfaceSpan(c, h, w int) int {
	if c <= 0 {
		return 0
	}
	ps := SurfacePlaneStride(h, w)
	if ps == 0 || c > math.MaxInt/ps {
		return 0
	}
	return c * ps
}
