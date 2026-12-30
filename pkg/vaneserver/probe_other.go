//go:build !linux

package vaneserver

// ProbeDevice returns ErrUnsupportedPlatform on non-Linux operating systems.
func ProbeDevice(path string) (DeviceInfo, error) {
	return DeviceInfo{}, ErrUnsupportedPlatform
}

// ProbeDevices returns ErrUnsupportedPlatform on non-Linux operating systems.
func ProbeDevices(filter ProbeFilter) ([]DeviceInfo, error) {
	return nil, ErrUnsupportedPlatform
}
