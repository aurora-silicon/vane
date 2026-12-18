package ane

import (
	internalane "github.com/aurora-silicon/vane/internal/ane"
)

// Deterministic in-memory mock transport types aliased directly from internal/ane
// for offline unit testing without ANE hardware.
type (
	MockDeviceSpec        = internalane.MockDeviceSpec
	MockTransport         = internalane.MockTransport
	ExternalMockTransport = internalane.ExternalMockTransport
)

// NewMockTransport creates an in-memory accel/ane transport with 16 KiB default pages.
func NewMockTransport(devices map[string]MockDeviceSpec, compute func(inputs [][]byte, call int) []byte) *MockTransport {
	return internalane.NewMockTransport(devices, compute)
}

// NewExternalMockTransport wraps base with external-surface and fenced-execution
// capabilities for offline testing.
func NewExternalMockTransport(base *MockTransport, capFlags uint64) *ExternalMockTransport {
	return internalane.NewExternalMockTransport(base, capFlags)
}
