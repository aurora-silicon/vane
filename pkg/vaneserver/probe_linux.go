//go:build linux

package vaneserver

import (
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"syscall"
	"unsafe"
)

const (
	cmdGetCaps     = 0x00
	iocWrite       = 1
	iocRead        = 2
	iocRW          = iocRead | iocWrite
	drmIoctlBase   = 'd'
	drmVersionNr   = 0x00
	drmCommandBase = 0x40
)

func drmIoctl(dir, nr, size uintptr) uintptr {
	return (dir << 30) | (size << 16) | (drmIoctlBase << 8) | nr
}

func drmIOC(dir, nr, size uintptr) uintptr {
	return drmIoctl(dir, drmCommandBase+nr, size)
}

// drmVersion matches Linux uapi/drm/drm.h struct drm_version on both 32-bit
// and 64-bit targets.
type drmVersion struct {
	VersionMajor      int32
	VersionMinor      int32
	VersionPatchlevel int32
	NameLen           uintptr
	Name              *byte
	DateLen           uintptr
	Date              *byte
	DescLen           uintptr
	Desc              *byte
}

var (
	ioctlDRMVersion = drmIoctl(iocRW, drmVersionNr, unsafe.Sizeof(drmVersion{}))
	ioctlGetCaps    = drmIOC(iocRW, cmdGetCaps, unsafe.Sizeof(getCapsArgs{}))
	ioctlGetCapsExt = drmIOC(iocRW, cmdGetCaps, unsafe.Sizeof(getCapsExtArgs{}))
)

type rawIoctlFunc func(fd int, req uintptr, arg unsafe.Pointer) syscall.Errno

func syscallIoctl(fd int, req uintptr, arg unsafe.Pointer) syscall.Errno {
	_, _, errno := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), req, uintptr(arg))
	return errno
}

type linuxProbeBackend struct {
	rawIoctl rawIoctlFunc
}

func (linuxProbeBackend) ListDevices() ([]string, error) {
	matches, err := filepath.Glob("/dev/accel/accel*")
	if err != nil {
		return nil, err
	}
	sort.Strings(matches)
	return matches, nil
}

func (linuxProbeBackend) Open(path string) (int, error) {
	return syscall.Open(path, syscall.O_RDWR|syscall.O_CLOEXEC, 0)
}

func (linuxProbeBackend) Close(fd int) error {
	return syscall.Close(fd)
}

func linuxIoctlWith(fn rawIoctlFunc, fd int, req uintptr, arg unsafe.Pointer) error {
	if fn == nil {
		fn = syscallIoctl
	}
	for {
		errno := fn(fd, req, arg)
		if errno == 0 {
			return nil
		}
		if errno == syscall.EINTR {
			continue
		}
		return errno
	}
}

func linuxIoctl(fd int, req uintptr, arg unsafe.Pointer) error {
	return linuxIoctlWith(syscallIoctl, fd, req, arg)
}

func (b linuxProbeBackend) ioctl(fd int, req uintptr, arg unsafe.Pointer) error {
	return linuxIoctlWith(b.rawIoctl, fd, req, arg)
}

func (b linuxProbeBackend) DriverName(fd int) (string, error) {
	var nameBuf [64]byte
	ver := drmVersion{
		NameLen: uintptr(len(nameBuf)),
		Name:    &nameBuf[0],
	}
	if err := b.ioctl(fd, ioctlDRMVersion, unsafe.Pointer(&ver)); err != nil {
		return "", err
	}
	runtime.KeepAlive(&nameBuf)
	if ver.NameLen == 0 {
		return "", nil
	}
	if ver.NameLen <= uintptr(len(nameBuf)) {
		return strings.TrimRight(string(nameBuf[:ver.NameLen]), "\x00"), nil
	}
	// Driver name is longer than 64 bytes; re-query up to a safe cap so we
	// never confuse a truncated name with "ane".
	const maxDriverNameLen = 4096
	if ver.NameLen > maxDriverNameLen {
		return strings.TrimRight(string(nameBuf[:]), "\x00") + "...", nil
	}
	buf := make([]byte, ver.NameLen)
	ver2 := drmVersion{
		NameLen: uintptr(len(buf)),
		Name:    &buf[0],
	}
	if err := b.ioctl(fd, ioctlDRMVersion, unsafe.Pointer(&ver2)); err != nil {
		return "", err
	}
	runtime.KeepAlive(buf)
	n := ver2.NameLen
	if n > uintptr(len(buf)) {
		n = uintptr(len(buf))
	}
	return strings.TrimRight(string(buf[:n]), "\x00"), nil
}

func (b linuxProbeBackend) GetCapsExt(fd int) (getCapsExtArgs, error) {
	args := getCapsExtArgs{
		Size: uint32(unsafe.Sizeof(getCapsExtArgs{})),
	}
	if err := b.ioctl(fd, ioctlGetCapsExt, unsafe.Pointer(&args)); err != nil {
		return getCapsExtArgs{}, err
	}
	return args, nil
}

func (b linuxProbeBackend) GetCaps(fd int) (getCapsArgs, error) {
	args := getCapsArgs{
		Size: uint32(unsafe.Sizeof(getCapsArgs{})),
	}
	if err := b.ioctl(fd, ioctlGetCaps, unsafe.Pointer(&args)); err != nil {
		return getCapsArgs{}, err
	}
	return args, nil
}

// ProbeDevice queries a single Linux /dev/accel/accel* node via
// DRM_IOCTL_VERSION and DRM_IOCTL_ANE_GET_CAPS (preferring the 48-byte
// extended ABI v3 struct with automatic fallback to the 32-byte legacy struct).
func ProbeDevice(path string) (DeviceInfo, error) {
	return probeDeviceWithBackend(linuxProbeBackend{}, path)
}

// ProbeDevices enumerates /dev/accel/accel* nodes (or filter.DevicePath if set)
// and returns all recognized Linux accel/ane devices matching filter.
func ProbeDevices(filter ProbeFilter) ([]DeviceInfo, error) {
	return probeDevicesWithBackend(linuxProbeBackend{}, filter)
}
