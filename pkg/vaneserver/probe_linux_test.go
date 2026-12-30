//go:build linux

package vaneserver

import "testing"

func TestProbeLinuxIoctlNumbers(t *testing.T) {
	// _IOWR('d', 0x40 + 0x00, 32) == 0xc0206440
	if ioctlGetCaps != 0xc0206440 {
		t.Fatalf("ioctlGetCaps = 0x%x, want 0xc0206440", ioctlGetCaps)
	}
	// _IOWR('d', 0x40 + 0x00, 48) == 0xc0306440
	if ioctlGetCapsExt != 0xc0306440 {
		t.Fatalf("ioctlGetCapsExt = 0x%x, want 0xc0306440", ioctlGetCapsExt)
	}
}
