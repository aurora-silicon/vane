package ane

import (
	internalane "github.com/aurora-silicon/vane/internal/ane"
)

// Extended Linux accel/ane ABI v3 constants for session-scoped external dma-buf
// surfaces and fenced synchronous execution.
const (
	MaxSurfacesAll = internalane.MaxSurfacesAll

	CapH16NoReplaySnapshot uint64 = internalane.CapH16NoReplaySnapshot
	CapH16ExternalSurfaces uint64 = internalane.CapH16ExternalSurfaces

	SurfaceFlagCloexec uint32 = internalane.SurfaceFlagCloexec
	SurfaceFlagRDWR    uint32 = internalane.SurfaceFlagRDWR
)

// External dma-buf surface and fenced execution types aliased directly from internal/ane.
type (
	ExternalSurfaceTransport = internalane.ExternalSurfaceTransport
	ExternalSurfaceBindings  = internalane.ExternalSurfaceBindings
	ExternalSurface          = internalane.ExternalSurface
	GetCapsExtArgs           = internalane.GetCapsExtArgs
	H16LoadExtArgs           = internalane.H16LoadExtArgs
)

// ProbeExternalSurfaces checks whether the matching accel/ane device advertises
// DRM_ANE_CAP_H16_EXTERNAL_SURFACES and runs on a 16 KiB page host.
func ProbeExternalSurfaces(tr Transport, devicePath string, expectedChip uint32) (bool, string, error) {
	return internalane.ProbeExternalSurfaces(tr, devicePath, expectedChip)
}

// AllocateExternalSurface allocates a session-scoped ANE dma-buf surface of at least
// logicalSize bytes on devicePath, optionally mmaps it for CPU access, and returns it.
func AllocateExternalSurface(
	tr Transport,
	devicePath string,
	expectedChip uint32,
	logicalSize int,
	writable bool,
	mapCPU bool,
) (*ExternalSurface, error) {
	return internalane.AllocateExternalSurface(tr, devicePath, expectedChip, logicalSize, writable, mapCPU)
}

// PrepareChainExternal prepares a single-stage in-place DAG chain with optional
// session-scoped external dma-buf surface bindings. Non-external surfaces are mmapped
// normally and bundled static constants are uploaded once.
func PrepareChainExternal(
	tr Transport,
	manifest *ChainManifest,
	opts ChainPrepareOptions,
	ext *ExternalSurfaceBindings,
) (*PreparedChain, error) {
	return internalane.PrepareChainExternal(tr, manifest, opts, ext)
}
