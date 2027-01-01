package vaneserver

import (
	"errors"
	"fmt"
	"os"
	"syscall"
	"unsafe"
)

// Linux accel/ane ABI versions, Apple Silicon chip families, and capability flags
// matching uapi/drm/ane_accel.h.
const (
	ABIV1 uint32 = 1
	ABIV2 uint32 = 2
	ABIV3 uint32 = 3

	ChipH13 uint32 = 13
	ChipH14 uint32 = 14
	ChipH16 uint32 = 16
	ChipH17 uint32 = 17

	CapH16NoReplaySnapshot uint64 = 1 << 0
	CapH16ExternalSurfaces uint64 = 1 << 1
)

// ErrNoMatchingDevice is returned when no matching Linux accel/ane device is found.
var ErrNoMatchingDevice = errors.New("vaneserver: no matching accel/ane device found")

// errNotANEDevice indicates a probed /dev/accel node does not identify as the
// Linux accel/ane driver via DRM_IOCTL_VERSION.
var errNotANEDevice = errors.New("not an accel/ane device")

const aneDriverName = "ane"

// DeviceInfo describes capabilities returned by DRM_IOCTL_ANE_GET_CAPS for a
// Linux /dev/accel/accel* ANE device node.
type DeviceInfo struct {
	Path                string `json:"path"`
	Size                uint32 `json:"size"`
	ABIVersion          uint32 `json:"abi_version"`
	ChipFamily          uint32 `json:"chip_family"`
	SectionSize         uint32 `json:"section_size"`
	BindSize            uint32 `json:"bind_size"`
	ExecIOSize          uint32 `json:"exec_io_size"`
	H16MaxSurfaces      uint32 `json:"h16_max_surfaces,omitempty"`
	H16MaxOutputs       uint32 `json:"h16_max_outputs,omitempty"`
	CapFlags            uint64 `json:"cap_flags,omitempty"`
	HasNoReplaySnapshot bool   `json:"has_no_replay_snapshot,omitempty"`
	HasExternalSurfaces bool   `json:"has_external_surfaces,omitempty"`
}

// String formats DeviceInfo as a concise single-line summary.
func (d DeviceInfo) String() string {
	if d.SectionSize != 0 || d.BindSize != 0 || d.ExecIOSize != 0 {
		return fmt.Sprintf("device=%s abi=v%d chip=H%d caps_size=%d section_size=%d bind_size=%d exec_io_size=%d cap_flags=0x%x external_surfaces=%t",
			d.Path, d.ABIVersion, d.ChipFamily, d.Size, d.SectionSize, d.BindSize, d.ExecIOSize, d.CapFlags, d.HasExternalSurfaces)
	}
	return fmt.Sprintf("device=%s abi=v%d chip=H%d caps_size=%d cap_flags=0x%x external_surfaces=%t",
		d.Path, d.ABIVersion, d.ChipFamily, d.Size, d.CapFlags, d.HasExternalSurfaces)
}

// ProbeFilter restricts which accel/ane devices ProbeDevices returns.
// Zero values leave the corresponding filter unconstrained.
type ProbeFilter struct {
	// DevicePath restricts probing to a single /dev/accel/accel* node when non-empty.
	DevicePath string
	// ABIVersion filters by ANE ABI version (0 = all known ABIs 1..3, or 1/2/3).
	ABIVersion uint32
	// ChipFamily filters by Apple Silicon chip family (0 = all known H13/H14/H16/H17).
	ChipFamily uint32
}

// IsKnownANE reports whether info identifies a recognized Linux accel/ane ABI
// version and Apple Silicon chip family.
func IsKnownANE(info DeviceInfo) bool {
	switch info.ABIVersion {
	case ABIV1, ABIV2, ABIV3:
	default:
		return false
	}
	switch info.ChipFamily {
	case ChipH13, ChipH14, ChipH16, ChipH17:
		return true
	default:
		return false
	}
}

// getCapsArgs matches the legacy 32-byte struct drm_ane_get_caps.
type getCapsArgs struct {
	Flags       uint32
	Size        uint32
	ABIVersion  uint32
	ChipFamily  uint32
	SectionSize uint32
	BindSize    uint32
	ExecIOSize  uint32
	Pad         uint32
}

// getCapsExtArgs matches the full 48-byte struct drm_ane_get_caps (ABI v3 minor 3+).
type getCapsExtArgs struct {
	Flags          uint32
	Size           uint32
	ABIVersion     uint32
	ChipFamily     uint32
	SectionSize    uint32
	BindSize       uint32
	ExecIOSize     uint32
	Pad            uint32
	H16MaxSurfaces uint32
	H16MaxOutputs  uint32
	CapFlags       uint64
}

type probeBackend interface {
	ListDevices() ([]string, error)
	Open(path string) (int, error)
	Close(fd int) error
	DriverName(fd int) (string, error)
	GetCapsExt(fd int) (getCapsExtArgs, error)
	GetCaps(fd int) (getCapsArgs, error)
}

func isCapsFallbackErr(err error) bool {
	return errors.Is(err, syscall.ENOTTY) || errors.Is(err, syscall.EINVAL) || errors.Is(err, syscall.E2BIG)
}

func isSkippableEnumOpenErr(err error) bool {
	return errors.Is(err, syscall.ENOENT) ||
		errors.Is(err, os.ErrNotExist) ||
		errors.Is(err, syscall.EACCES) ||
		errors.Is(err, os.ErrPermission) ||
		errors.Is(err, syscall.EPERM) ||
		errors.Is(err, syscall.EBUSY)
}

func queryDeviceCaps(be probeBackend, fd int, path string) (DeviceInfo, error) {
	driverName, err := be.DriverName(fd)
	if err != nil {
		if errors.Is(err, syscall.ENOTTY) || errors.Is(err, syscall.EINVAL) {
			return DeviceInfo{}, fmt.Errorf("%w: DRM_IOCTL_VERSION failed (%w)", errNotANEDevice, err)
		}
		return DeviceInfo{}, err
	}
	if driverName != aneDriverName {
		return DeviceInfo{}, fmt.Errorf("%w: driver %q", errNotANEDevice, driverName)
	}

	minSize := uint32(unsafe.Sizeof(getCapsArgs{}))
	extArgs, err := be.GetCapsExt(fd)
	if err == nil {
		if extArgs.Size < minSize {
			return DeviceInfo{}, fmt.Errorf("vaneserver: DRM_IOCTL_ANE_GET_CAPS returned size %d < minimum %d", extArgs.Size, minSize)
		}
		info := DeviceInfo{
			Path:        path,
			Size:        extArgs.Size,
			ABIVersion:  extArgs.ABIVersion,
			ChipFamily:  extArgs.ChipFamily,
			SectionSize: extArgs.SectionSize,
			BindSize:    extArgs.BindSize,
			ExecIOSize:  extArgs.ExecIOSize,
		}
		if extArgs.Size >= uint32(unsafe.Offsetof(extArgs.CapFlags)) {
			info.H16MaxSurfaces = extArgs.H16MaxSurfaces
			info.H16MaxOutputs = extArgs.H16MaxOutputs
		}
		if extArgs.Size >= uint32(unsafe.Sizeof(getCapsExtArgs{})) {
			info.CapFlags = extArgs.CapFlags
			info.HasNoReplaySnapshot = (extArgs.CapFlags & CapH16NoReplaySnapshot) != 0
			info.HasExternalSurfaces = (extArgs.CapFlags & CapH16ExternalSurfaces) != 0
		}
		return info, nil
	}
	if !isCapsFallbackErr(err) {
		return DeviceInfo{}, err
	}
	args, err := be.GetCaps(fd)
	if err != nil {
		return DeviceInfo{}, err
	}
	if args.Size < minSize {
		return DeviceInfo{}, fmt.Errorf("vaneserver: legacy DRM_IOCTL_ANE_GET_CAPS returned size %d < minimum %d", args.Size, minSize)
	}
	return DeviceInfo{
		Path:        path,
		Size:        args.Size,
		ABIVersion:  args.ABIVersion,
		ChipFamily:  args.ChipFamily,
		SectionSize: args.SectionSize,
		BindSize:    args.BindSize,
		ExecIOSize:  args.ExecIOSize,
	}, nil
}

func probeDeviceWithBackend(be probeBackend, path string) (DeviceInfo, error) {
	if path == "" {
		return DeviceInfo{}, errors.New("vaneserver: device path is required")
	}
	fd, err := be.Open(path)
	if err != nil {
		if errors.Is(err, syscall.ENOENT) || errors.Is(err, os.ErrNotExist) {
			return DeviceInfo{}, fmt.Errorf("%w: %s", ErrNoMatchingDevice, path)
		}
		return DeviceInfo{}, fmt.Errorf("vaneserver: open %s: %w", path, err)
	}
	info, err := queryDeviceCaps(be, fd, path)
	_ = be.Close(fd)
	if err != nil {
		return DeviceInfo{}, fmt.Errorf("%w: %s (%w)", ErrNoMatchingDevice, path, err)
	}
	if !IsKnownANE(info) {
		return DeviceInfo{}, fmt.Errorf("%w: %s (abi=%d chip=%d)", ErrNoMatchingDevice, path, info.ABIVersion, info.ChipFamily)
	}
	return info, nil
}

func probeDevicesWithBackend(be probeBackend, filter ProbeFilter) ([]DeviceInfo, error) {
	if filter.ABIVersion > ABIV3 {
		return nil, fmt.Errorf("vaneserver: invalid ABI filter %d (must be 0 or 1..3)", filter.ABIVersion)
	}
	var candidates []string
	if filter.DevicePath != "" {
		candidates = []string{filter.DevicePath}
	} else {
		var err error
		candidates, err = be.ListDevices()
		if err != nil {
			return nil, fmt.Errorf("vaneserver: list accel devices: %w", err)
		}
	}

	var found []DeviceInfo
	for _, path := range candidates {
		fd, err := be.Open(path)
		if err != nil {
			if filter.DevicePath == "" && isSkippableEnumOpenErr(err) {
				continue
			}
			if errors.Is(err, syscall.ENOENT) || errors.Is(err, os.ErrNotExist) {
				return nil, fmt.Errorf("%w: %s", ErrNoMatchingDevice, path)
			}
			return nil, fmt.Errorf("vaneserver: open %s: %w", path, err)
		}
		info, err := queryDeviceCaps(be, fd, path)
		_ = be.Close(fd)
		if err != nil {
			continue
		}
		if !IsKnownANE(info) {
			continue
		}
		if filter.ABIVersion != 0 && info.ABIVersion != filter.ABIVersion {
			continue
		}
		if filter.ChipFamily != 0 && info.ChipFamily != filter.ChipFamily {
			continue
		}
		found = append(found, info)
	}
	return found, nil
}
