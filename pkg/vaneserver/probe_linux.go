//go:build linux

package vaneserver

import (
	"path/filepath"
	"sort"
	"syscall"
	"unsafe"
)

const (
	cmdGetCaps     = 0x00
	iocWrite       = 1
	iocRead        = 2
	iocRW          = iocRead | iocWrite
	drmIoctlBase   = 'd'
	drmCommandBase = 0x40
)

func drmIOC(dir, nr, size uintptr) uintptr {
	return (dir << 30) | (size << 16) | (drmIoctlBase << 8) | (drmCommandBase + nr)
}

var (
	ioctlGetCaps    = drmIOC(iocRW, cmdGetCaps, unsafe.Sizeof(getCapsArgs{}))
	ioctlGetCapsExt = drmIOC(iocRW, cmdGetCaps, unsafe.Sizeof(getCapsExtArgs{}))
)

type linuxProbeBackend struct{}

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

func linuxIoctl(fd int, req uintptr, arg unsafe.Pointer) error {
	_, _, errno := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), req, uintptr(arg))
	if errno != 0 {
		return errno
	}
	return nil
}

func (linuxProbeBackend) GetCapsExt(fd int) (getCapsExtArgs, error) {
	var args getCapsExtArgs
	if err := linuxIoctl(fd, ioctlGetCapsExt, unsafe.Pointer(&args)); err != nil {
		return getCapsExtArgs{}, err
	}
	return args, nil
}

func (linuxProbeBackend) GetCaps(fd int) (getCapsArgs, error) {
	var args getCapsArgs
	if err := linuxIoctl(fd, ioctlGetCaps, unsafe.Pointer(&args)); err != nil {
		return getCapsArgs{}, err
	}
	return args, nil
}

// ProbeDevice queries a single Linux /dev/accel/accel* node via
// DRM_IOCTL_ANE_GET_CAPS (preferring the 48-byte extended ABI v3 struct with
// automatic fallback to the 32-byte legacy struct).
func ProbeDevice(path string) (DeviceInfo, error) {
	return probeDeviceWithBackend(linuxProbeBackend{}, path)
}

// ProbeDevices enumerates /dev/accel/accel* nodes (or filter.DevicePath if set)
// and returns all recognized Linux accel/ane devices matching filter.
func ProbeDevices(filter ProbeFilter) ([]DeviceInfo, error) {
	return probeDevicesWithBackend(linuxProbeBackend{}, filter)
}
