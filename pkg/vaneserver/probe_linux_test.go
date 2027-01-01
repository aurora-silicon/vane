//go:build linux

package vaneserver

import (
	"errors"
	"strings"
	"syscall"
	"testing"
	"unsafe"
)

func TestProbeLinuxIoctlNumbers(t *testing.T) {
	// _IOWR('d', 0x40 + 0x00, 32) == 0xc0206440
	if ioctlGetCaps != 0xc0206440 {
		t.Fatalf("ioctlGetCaps = 0x%x, want 0xc0206440", ioctlGetCaps)
	}
	// _IOWR('d', 0x40 + 0x00, 48) == 0xc0306440
	if ioctlGetCapsExt != 0xc0306440 {
		t.Fatalf("ioctlGetCapsExt = 0x%x, want 0xc0306440", ioctlGetCapsExt)
	}
	wantVerSize := unsafe.Sizeof(drmVersion{})
	wantVerIoctl := (uintptr(iocRW) << 30) | (wantVerSize << 16) | ('d' << 8) | 0x00
	if ioctlDRMVersion != wantVerIoctl {
		t.Fatalf("ioctlDRMVersion = 0x%x, want 0x%x", ioctlDRMVersion, wantVerIoctl)
	}
	if unsafe.Sizeof(uintptr(0)) == 8 && (wantVerSize != 64 || ioctlDRMVersion != 0xc0406400) {
		t.Fatalf("64-bit drmVersion size=%d ioctl=0x%x, want 64 / 0xc0406400", wantVerSize, ioctlDRMVersion)
	}
}

func TestProbeLinuxIoctlEINTRRetryAndArgsSizeInit(t *testing.T) {
	// Verify linuxIoctlWith retries on syscall.EINTR before succeeding.
	calls := 0
	var gotExtSize uint32
	var gotLegacySize uint32
	be := linuxProbeBackend{
		rawIoctl: func(fd int, req uintptr, arg unsafe.Pointer) syscall.Errno {
			calls++
			if calls <= 2 {
				return syscall.EINTR
			}
			switch req {
			case ioctlDRMVersion:
				ver := (*drmVersion)(arg)
				name := "ane"
				dst := unsafe.Slice(ver.Name, ver.NameLen)
				copy(dst, name)
				ver.NameLen = uintptr(len(name))
				return 0
			case ioctlGetCapsExt:
				ext := (*getCapsExtArgs)(arg)
				gotExtSize = ext.Size
				ext.ABIVersion = ABIV3
				ext.ChipFamily = ChipH17
				return 0
			case ioctlGetCaps:
				caps := (*getCapsArgs)(arg)
				gotLegacySize = caps.Size
				caps.ABIVersion = ABIV2
				caps.ChipFamily = ChipH14
				return 0
			default:
				return syscall.ENOTTY
			}
		},
	}

	name, err := be.DriverName(7)
	if err != nil || name != "ane" {
		t.Fatalf("DriverName after EINTR retries = (%q, %v), want (\"ane\", nil)", name, err)
	}
	if calls != 3 {
		t.Fatalf("expected 3 ioctl attempts (2 EINTR + 1 ok), got %d", calls)
	}

	ext, err := be.GetCapsExt(7)
	if err != nil {
		t.Fatalf("GetCapsExt: %v", err)
	}
	if gotExtSize != 48 || ext.Size != 48 || ext.ChipFamily != ChipH17 {
		t.Fatalf("GetCapsExt initial size=%d returned=%+v, want size=48 H17", gotExtSize, ext)
	}

	legacy, err := be.GetCaps(7)
	if err != nil {
		t.Fatalf("GetCaps: %v", err)
	}
	if gotLegacySize != 32 || legacy.Size != 32 || legacy.ChipFamily != ChipH14 {
		t.Fatalf("GetCaps initial size=%d returned=%+v, want size=32 H14", gotLegacySize, legacy)
	}

	// Non-EINTR error is returned without infinite looping.
	errCalls := 0
	errBe := linuxProbeBackend{
		rawIoctl: func(fd int, req uintptr, arg unsafe.Pointer) syscall.Errno {
			errCalls++
			return syscall.ENOTTY
		},
	}
	if _, err := errBe.DriverName(7); !errors.Is(err, syscall.ENOTTY) || errCalls != 1 {
		t.Fatalf("DriverName ENOTTY = (%v, calls=%d), want (ENOTTY, 1)", err, errCalls)
	}

	// Driver names longer than 64 bytes trigger re-query and return the full name.
	longName := strings.Repeat("x", 80)
	longCalls := 0
	longBe := linuxProbeBackend{
		rawIoctl: func(fd int, req uintptr, arg unsafe.Pointer) syscall.Errno {
			longCalls++
			ver := (*drmVersion)(arg)
			dst := unsafe.Slice(ver.Name, ver.NameLen)
			copy(dst, longName)
			ver.NameLen = uintptr(len(longName))
			return 0
		},
	}
	gotLong, err := longBe.DriverName(7)
	if err != nil || gotLong != longName || longCalls != 2 {
		t.Fatalf("long DriverName = (%q, %v, calls=%d), want len=%d calls=2", gotLong, err, longCalls, len(longName))
	}
}
