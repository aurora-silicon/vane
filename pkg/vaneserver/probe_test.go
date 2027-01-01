package vaneserver

import (
	"encoding/json"
	"errors"
	"sort"
	"strings"
	"syscall"
	"testing"
	"unsafe"
)

type mockProbeDevice struct {
	openErr    error
	driverName string
	driverErr  error
	extErr     error
	extArgs    getCapsExtArgs
	legacyErr  error
	legacyArgs getCapsArgs
}

type mockProbeBackend struct {
	devices      map[string]mockProbeDevice
	nextFD       int
	openFDs      map[int]string
	closed       map[int]bool
	capsExtCalls map[string]int
	capsCalls    map[string]int
}

func newMockProbeBackend(devs map[string]mockProbeDevice) *mockProbeBackend {
	return &mockProbeBackend{
		devices:      devs,
		nextFD:       10,
		openFDs:      map[int]string{},
		closed:       map[int]bool{},
		capsExtCalls: map[string]int{},
		capsCalls:    map[string]int{},
	}
}

func (m *mockProbeBackend) ListDevices() ([]string, error) {
	paths := make([]string, 0, len(m.devices))
	for p := range m.devices {
		paths = append(paths, p)
	}
	sort.Strings(paths)
	return paths, nil
}

func (m *mockProbeBackend) Open(path string) (int, error) {
	spec, ok := m.devices[path]
	if !ok {
		return -1, syscall.ENOENT
	}
	if spec.openErr != nil {
		return -1, spec.openErr
	}
	fd := m.nextFD
	m.nextFD++
	m.openFDs[fd] = path
	return fd, nil
}

func (m *mockProbeBackend) Close(fd int) error {
	m.closed[fd] = true
	delete(m.openFDs, fd)
	return nil
}

func (m *mockProbeBackend) DriverName(fd int) (string, error) {
	path := m.openFDs[fd]
	spec := m.devices[path]
	if spec.driverErr != nil {
		return "", spec.driverErr
	}
	return spec.driverName, nil
}

func (m *mockProbeBackend) GetCapsExt(fd int) (getCapsExtArgs, error) {
	path := m.openFDs[fd]
	m.capsExtCalls[path]++
	spec := m.devices[path]
	if spec.extErr != nil {
		return getCapsExtArgs{}, spec.extErr
	}
	return spec.extArgs, nil
}

func (m *mockProbeBackend) GetCaps(fd int) (getCapsArgs, error) {
	path := m.openFDs[fd]
	m.capsCalls[path]++
	spec := m.devices[path]
	if spec.legacyErr != nil {
		return getCapsArgs{}, spec.legacyErr
	}
	return spec.legacyArgs, nil
}

func TestProbeStructSizes(t *testing.T) {
	if got := unsafe.Sizeof(getCapsArgs{}); got != 32 {
		t.Fatalf("sizeof(getCapsArgs) = %d, want 32", got)
	}
	if got := unsafe.Sizeof(getCapsExtArgs{}); got != 48 {
		t.Fatalf("sizeof(getCapsExtArgs) = %d, want 48", got)
	}
}

func TestProbeDevicesFilterAndExtendedCaps(t *testing.T) {
	be := newMockProbeBackend(map[string]mockProbeDevice{
		"/dev/accel/accel0": {
			driverName: "amdxdna",
			extErr:     syscall.ENOTTY,
			legacyErr:  syscall.ENOTTY,
		},
		"/dev/accel/accel1": {
			driverName: "ane",
			extArgs: getCapsExtArgs{
				Size:           48,
				ABIVersion:     ABIV3,
				ChipFamily:     ChipH16,
				SectionSize:    16 << 20,
				BindSize:       64 << 20,
				ExecIOSize:     64 << 20,
				H16MaxSurfaces: 16,
				H16MaxOutputs:  15,
				CapFlags:       CapH16NoReplaySnapshot | CapH16ExternalSurfaces,
			},
		},
		"/dev/accel/accel2": {
			driverName: "ane",
			extArgs: getCapsExtArgs{
				Size:           40, // ABI v3 minor 3: H16 limits present, CapFlags bytes not written by kernel
				ABIVersion:     ABIV3,
				ChipFamily:     ChipH17,
				H16MaxSurfaces: 16,
				H16MaxOutputs:  15,
				CapFlags:       CapH16NoReplaySnapshot | CapH16ExternalSurfaces, // stale junk must be ignored
			},
		},
		"/dev/accel/accel3": {
			driverName: "ane",
			extErr:     syscall.ENOTTY,
			legacyArgs: getCapsArgs{
				Size:       32,
				ABIVersion: ABIV2,
				ChipFamily: ChipH14,
			},
		},
		"/dev/accel/accel4": {
			driverName: "ane",
			extArgs: getCapsExtArgs{
				Size:       48,
				ABIVersion: 99, // unknown ABI must be skipped
				ChipFamily: ChipH17,
			},
		},
	})

	all, err := probeDevicesWithBackend(be, ProbeFilter{})
	if err != nil {
		t.Fatalf("probeDevicesWithBackend(all): %v", err)
	}
	if len(all) != 3 {
		t.Fatalf("got %d devices, want 3: %+v", len(all), all)
	}
	if len(be.openFDs) != 0 {
		t.Fatalf("leaked open fds: %v", be.openFDs)
	}
	if be.capsExtCalls["/dev/accel/accel0"] != 0 || be.capsCalls["/dev/accel/accel0"] != 0 {
		t.Fatalf("driver-private GET_CAPS must not be called on non-ane driver accel0 (ext=%d legacy=%d)",
			be.capsExtCalls["/dev/accel/accel0"], be.capsCalls["/dev/accel/accel0"])
	}

	// Verify 48-byte extended caps on accel1.
	d1 := all[0]
	if d1.Path != "/dev/accel/accel1" || d1.Size != 48 || d1.ChipFamily != ChipH16 ||
		d1.H16MaxSurfaces != 16 || d1.H16MaxOutputs != 15 ||
		d1.CapFlags != (CapH16NoReplaySnapshot|CapH16ExternalSurfaces) ||
		!d1.HasNoReplaySnapshot || !d1.HasExternalSurfaces {
		t.Fatalf("unexpected accel1 DeviceInfo: %+v", d1)
	}
	if !strings.Contains(d1.String(), "caps_size=48") || !strings.Contains(d1.String(), "external_surfaces=true") {
		t.Fatalf("unexpected accel1 String(): %q", d1.String())
	}

	// Verify 40-byte caps on accel2 ignores junk in CapFlags.
	d2 := all[1]
	if d2.Path != "/dev/accel/accel2" || d2.Size != 40 || d2.ChipFamily != ChipH17 ||
		d2.H16MaxSurfaces != 16 || d2.H16MaxOutputs != 15 ||
		d2.CapFlags != 0 || d2.HasNoReplaySnapshot || d2.HasExternalSurfaces {
		t.Fatalf("unexpected 40-byte accel2 DeviceInfo: %+v", d2)
	}

	// Verify 32-byte legacy fallback on accel3 omits extended JSON fields.
	d3 := all[2]
	if d3.Path != "/dev/accel/accel3" || d3.Size != 32 || d3.ABIVersion != ABIV2 || d3.ChipFamily != ChipH14 {
		t.Fatalf("unexpected legacy accel3 DeviceInfo: %+v", d3)
	}
	raw, err := json.Marshal(d3)
	if err != nil {
		t.Fatalf("json.Marshal(d3): %v", err)
	}
	for _, omitted := range []string{"cap_flags", "has_external_surfaces", "has_no_replay_snapshot", "h16_max_surfaces", "h16_max_outputs"} {
		if strings.Contains(string(raw), omitted) {
			t.Fatalf("legacy 32-byte DeviceInfo JSON should omit %q, got %s", omitted, string(raw))
		}
	}

	// Filter by ABI v3 only.
	v3, err := probeDevicesWithBackend(be, ProbeFilter{ABIVersion: ABIV3})
	if err != nil || len(v3) != 2 {
		t.Fatalf("filter ABIV3: got (%d, %v), want (2, nil)", len(v3), err)
	}

	// Filter by ABI v3 + ChipH17.
	h17, err := probeDevicesWithBackend(be, ProbeFilter{ABIVersion: ABIV3, ChipFamily: ChipH17})
	if err != nil || len(h17) != 1 || h17[0].Path != "/dev/accel/accel2" {
		t.Fatalf("filter ABIV3+H17: got (%+v, %v)", h17, err)
	}

	// Invalid ABI filter fails closed.
	if _, err := probeDevicesWithBackend(be, ProbeFilter{ABIVersion: 4}); err == nil {
		t.Fatal("expected error for ABIVersion=4")
	}
}

func TestProbeDeviceAndErrorHandling(t *testing.T) {
	be := newMockProbeBackend(map[string]mockProbeDevice{
		"/dev/accel/accel0": {
			driverName: "ane",
			extArgs: getCapsExtArgs{
				Size:       48,
				ABIVersion: ABIV3,
				ChipFamily: ChipH17,
				CapFlags:   CapH16ExternalSurfaces,
			},
		},
		"/dev/accel/accel1": {
			driverErr: syscall.ENOTTY,
		},
		"/dev/accel/accel2": {
			openErr: syscall.EACCES,
		},
	})

	info, err := probeDeviceWithBackend(be, "/dev/accel/accel0")
	if err != nil || info.ChipFamily != ChipH17 || !info.HasExternalSurfaces {
		t.Fatalf("probeDeviceWithBackend(accel0): got (%+v, %v)", info, err)
	}

	if _, err := probeDeviceWithBackend(be, ""); err == nil {
		t.Fatal("expected error for empty path")
	}

	if _, err := probeDeviceWithBackend(be, "/dev/accel/missing"); !errors.Is(err, ErrNoMatchingDevice) {
		t.Fatalf("missing device err = %v, want ErrNoMatchingDevice", err)
	}

	if _, err := probeDeviceWithBackend(be, "/dev/accel/accel1"); !errors.Is(err, ErrNoMatchingDevice) {
		t.Fatalf("non-ANE device err = %v, want ErrNoMatchingDevice", err)
	}
	if be.capsExtCalls["/dev/accel/accel1"] != 0 || be.capsCalls["/dev/accel/accel1"] != 0 {
		t.Fatalf("accel1 with DRM_IOCTL_VERSION ENOTTY must not call GET_CAPS (ext=%d legacy=%d)",
			be.capsExtCalls["/dev/accel/accel1"], be.capsCalls["/dev/accel/accel1"])
	}

	if _, err := probeDeviceWithBackend(be, "/dev/accel/accel2"); !errors.Is(err, syscall.EACCES) {
		t.Fatalf("permission denied err = %v, want EACCES", err)
	}

	if _, err := probeDevicesWithBackend(be, ProbeFilter{DevicePath: "/dev/accel/missing"}); !errors.Is(err, ErrNoMatchingDevice) {
		t.Fatalf("explicit missing filter path err = %v, want ErrNoMatchingDevice", err)
	}

	if _, err := probeDevicesWithBackend(be, ProbeFilter{DevicePath: "/dev/accel/accel2"}); !errors.Is(err, syscall.EACCES) {
		t.Fatalf("explicit EACCES filter path err = %v, want EACCES", err)
	}

	if len(be.openFDs) != 0 {
		t.Fatalf("leaked open fds: %v", be.openFDs)
	}
}

func TestProbeHardeningDriverCheckFallbackAndSkipInaccessible(t *testing.T) {
	be := newMockProbeBackend(map[string]mockProbeDevice{
		// Inaccessible /dev/accel/accel0..accel2 must be skipped during glob enumeration.
		"/dev/accel/accel0": {openErr: syscall.EACCES},
		"/dev/accel/accel1": {openErr: syscall.EPERM},
		"/dev/accel/accel2": {openErr: syscall.EBUSY},
		// Non-ANE driver name must be skipped without calling GET_CAPS.
		"/dev/accel/accel3": {
			driverName: "habanalabs",
			extArgs: getCapsExtArgs{
				Size:       48,
				ABIVersion: ABIV3,
				ChipFamily: ChipH17,
			},
		},
		// DRM_IOCTL_VERSION returning EINVAL must be skipped without calling GET_CAPS.
		"/dev/accel/accel4": {
			driverErr: syscall.EINVAL,
		},
		// Truncated extArgs.Size < 32 must be rejected (and must not fall back to legacy).
		"/dev/accel/accel5": {
			driverName: "ane",
			extArgs: getCapsExtArgs{
				Size:       16,
				ABIVersion: ABIV3,
				ChipFamily: ChipH17,
			},
		},
		// Fatal GetCapsExt error (EIO) must NOT fall back to legacy GetCaps.
		"/dev/accel/accel6": {
			driverName: "ane",
			extErr:     syscall.EIO,
			legacyArgs: getCapsArgs{
				Size:       32,
				ABIVersion: ABIV2,
				ChipFamily: ChipH14,
			},
		},
		// E2BIG / EINVAL on GetCapsExt DO fall back to legacy GetCaps.
		"/dev/accel/accel7": {
			driverName: "ane",
			extErr:     syscall.E2BIG,
			legacyArgs: getCapsArgs{
				Size:       32,
				ABIVersion: ABIV1,
				ChipFamily: ChipH13,
			},
		},
		// Valid ANE device after inaccessible / non-ANE devices must still be discovered!
		"/dev/accel/accel8": {
			driverName: "ane",
			extArgs: getCapsExtArgs{
				Size:       48,
				ABIVersion: ABIV3,
				ChipFamily: ChipH17,
				CapFlags:   CapH16ExternalSurfaces,
			},
		},
	})

	found, err := probeDevicesWithBackend(be, ProbeFilter{})
	if err != nil {
		t.Fatalf("probeDevicesWithBackend: %v", err)
	}
	if len(found) != 2 {
		t.Fatalf("got %d devices, want 2 (accel7 + accel8): %+v", len(found), found)
	}
	if found[0].Path != "/dev/accel/accel7" || found[0].ABIVersion != ABIV1 || found[0].ChipFamily != ChipH13 {
		t.Fatalf("unexpected accel7 fallback info: %+v", found[0])
	}
	if found[1].Path != "/dev/accel/accel8" || found[1].ABIVersion != ABIV3 || found[1].ChipFamily != ChipH17 {
		t.Fatalf("unexpected accel8 info: %+v", found[1])
	}

	// Non-ANE driver and DRM_IOCTL_VERSION EINVAL must NEVER issue driver-private GET_CAPS.
	for _, p := range []string{"/dev/accel/accel3", "/dev/accel/accel4"} {
		if be.capsExtCalls[p] != 0 || be.capsCalls[p] != 0 {
			t.Fatalf("%s issued GET_CAPS despite non-ANE DRM_IOCTL_VERSION (ext=%d legacy=%d)",
				p, be.capsExtCalls[p], be.capsCalls[p])
		}
	}
	// Truncated extArgs.Size < 32 and fatal EIO must NOT fall back to legacy GetCaps.
	if be.capsCalls["/dev/accel/accel5"] != 0 {
		t.Fatalf("accel5 (Size=16) fell back to legacy GetCaps (%d calls)", be.capsCalls["/dev/accel/accel5"])
	}
	if be.capsCalls["/dev/accel/accel6"] != 0 {
		t.Fatalf("accel6 (EIO) fell back to legacy GetCaps (%d calls)", be.capsCalls["/dev/accel/accel6"])
	}
	// Explicit ProbeDevice on truncated Size=16 and non-ANE driver fail cleanly.
	if _, err := probeDeviceWithBackend(be, "/dev/accel/accel3"); !errors.Is(err, ErrNoMatchingDevice) || !errors.Is(err, errNotANEDevice) {
		t.Fatalf("ProbeDevice(non-ane) err = %v, want ErrNoMatchingDevice + errNotANEDevice", err)
	}
	if _, err := probeDeviceWithBackend(be, "/dev/accel/accel5"); !errors.Is(err, ErrNoMatchingDevice) {
		t.Fatalf("ProbeDevice(Size=16) err = %v, want ErrNoMatchingDevice", err)
	}
	if _, err := probeDeviceWithBackend(be, "/dev/accel/accel6"); !errors.Is(err, syscall.EIO) {
		t.Fatalf("ProbeDevice(EIO) err = %v, want EIO", err)
	}
	if len(be.openFDs) != 0 {
		t.Fatalf("leaked open fds: %v", be.openFDs)
	}
}
