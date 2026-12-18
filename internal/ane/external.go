package ane

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"runtime"
	"syscall"
	"time"
	"unsafe"

	"github.com/aurora-silicon/vane/internal/ref"
)

// Extended Linux accel/ane ABI v3 constants matching uapi/drm/ane_accel.h (minor 2–4 + PR #6703).
const (
	CmdH16ExportDmabuf  = 0x09
	CmdH16ExecSync      = 0x0a
	CmdH16ExecTimeline  = 0x0b
	CmdH16SurfaceCreate = 0x0c

	MaxSurfacesAll = 16
	MaxSurfacesExt = MaxSurfacesAll - MaxSurfaces

	LoadFlagSurfaces         uint32 = 1 << 0
	LoadFlagExternalSurfaces uint32 = 1 << 1

	CapH16NoReplaySnapshot uint64 = 1 << 0
	CapH16ExternalSurfaces uint64 = 1 << 1

	ExecSyncOutFence uint32 = 1 << 1

	// SurfaceCreate flags match DRM_CLOEXEC (O_CLOEXEC) and DRM_RDWR (O_RDWR).
	SurfaceFlagCloexec uint32 = syscall.O_CLOEXEC
	SurfaceFlagRDWR    uint32 = syscall.O_RDWR
)

// GetCapsExtArgs matches the full struct drm_ane_get_caps (48 bytes).
type GetCapsExtArgs struct {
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

// H16LoadExtArgs matches the full struct drm_ane_h16_load (248 bytes).
type H16LoadExtArgs struct {
	HwxPtr               uint64
	HwxSize              uint64
	SectionsPtr          uint64
	SectionCount         uint32
	Flags                uint32
	SurfaceCount         uint32
	BankCount            uint8
	Reserved             [3]uint8
	SurfaceSize          [MaxSurfaces]uint64
	SurfaceDirection     [MaxSurfaces]uint32
	ExtSurfaceSize       [MaxSurfacesExt]uint64
	ExtSurfaceDirection  [MaxSurfacesExt]uint32
	ExternalSurfacesPtr  uint64
	ExternalSurfaceCount uint32
	ExternalPad          uint32
}

// H16ExecSyncArgs matches struct drm_ane_h16_exec_sync (32 bytes).
type H16ExecSyncArgs struct {
	BuffersPtr uint64
	Count      uint32
	Flags      uint32
	InFenceFD  int32
	OutFenceFD int32
	BankIdx    uint8
	Reserved   [7]uint8
}

// H16SurfaceCreateArgs matches struct drm_ane_h16_surface_create (16 bytes).
type H16SurfaceCreateArgs struct {
	Size  uint64
	Flags uint32
	FD    int32
}

// Extended ABI v3 ioctl request numbers.
var (
	IoctlGetCapsExt       = drmIOC(iocRW, CmdGetCaps, unsafe.Sizeof(GetCapsExtArgs{}))
	IoctlH16LoadExt       = drmIOC(iocRW, CmdH16Load, unsafe.Sizeof(H16LoadExtArgs{}))
	IoctlH16ExecSync      = drmIOC(iocRW, CmdH16ExecSync, unsafe.Sizeof(H16ExecSyncArgs{}))
	IoctlH16SurfaceCreate = drmIOC(iocRW, CmdH16SurfaceCreate, unsafe.Sizeof(H16SurfaceCreateArgs{}))
)

// ExternalSurfaceTransport is an optional Transport extension for ABI v3 minor 4+
// drivers that support session-scoped external dma-buf surfaces (DRM_ANE_CAP_H16_EXTERNAL_SURFACES)
// and fenced in-place execution (DRM_IOCTL_ANE_H16_EXEC_SYNC).
type ExternalSurfaceTransport interface {
	GetCapsExt(fd int) (GetCapsExtArgs, error)
	H16SurfaceCreate(fd int, size uint64, flags uint32) (dmabufFD int32, actualSize uint64, err error)
	H16LoadExternal(fd int, hwx []byte, sections [4]struct {
		Kind uint32
		Data []byte
	}, externalSurfaceFDs []int32) (H16LoadExtArgs, error)
	H16ExecSync(fd int, surfaceCount int, inFenceFD int32, outFence bool) (outFenceFD int32, err error)
	// WaitFence blocks until the sync_file fence fenceFD signals. It does not close fenceFD.
	WaitFence(fenceFD int32) error
}

func (LinuxTransport) GetCapsExt(fd int) (GetCapsExtArgs, error) {
	var args GetCapsExtArgs
	if err := linuxIoctl(fd, IoctlGetCapsExt, unsafe.Pointer(&args)); err != nil {
		return GetCapsExtArgs{}, err
	}
	return args, nil
}

func (LinuxTransport) H16SurfaceCreate(fd int, size uint64, flags uint32) (int32, uint64, error) {
	args := H16SurfaceCreateArgs{
		Size:  size,
		Flags: flags,
		FD:    -1,
	}
	if err := linuxIoctl(fd, IoctlH16SurfaceCreate, unsafe.Pointer(&args)); err != nil {
		return -1, 0, err
	}
	return args.FD, args.Size, nil
}

func (LinuxTransport) H16LoadExternal(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}, externalSurfaceFDs []int32) (H16LoadExtArgs, error) {
	var secEntries [4]H16Section
	for i := range sections {
		secEntries[i] = H16Section{
			Kind:    sections[i].Kind,
			Size:    uint32(len(sections[i].Data)),
			DataPtr: uint64(uintptr(unsafe.Pointer(&sections[i].Data[0]))),
		}
	}
	args := H16LoadExtArgs{
		HwxPtr:       uint64(uintptr(unsafe.Pointer(&hwx[0]))),
		HwxSize:      uint64(len(hwx)),
		SectionsPtr:  uint64(uintptr(unsafe.Pointer(&secEntries[0]))),
		SectionCount: SectionsCount,
	}
	if len(externalSurfaceFDs) > 0 {
		args.Flags = LoadFlagExternalSurfaces
		args.ExternalSurfacesPtr = uint64(uintptr(unsafe.Pointer(&externalSurfaceFDs[0])))
		args.ExternalSurfaceCount = uint32(len(externalSurfaceFDs))
	}
	err := linuxIoctl(fd, IoctlH16LoadExt, unsafe.Pointer(&args))
	runtime.KeepAlive(hwx)
	runtime.KeepAlive(&sections)
	runtime.KeepAlive(&secEntries)
	runtime.KeepAlive(externalSurfaceFDs)
	return args, err
}

func (LinuxTransport) H16ExecSync(fd int, surfaceCount int, inFenceFD int32, outFence bool) (int32, error) {
	flags := ExecInPlace
	if outFence {
		flags |= ExecSyncOutFence
	}
	args := H16ExecSyncArgs{
		BuffersPtr: 0,
		Count:      uint32(surfaceCount),
		Flags:      flags,
		InFenceFD:  inFenceFD,
		OutFenceFD: -1,
	}
	if err := linuxIoctl(fd, IoctlH16ExecSync, unsafe.Pointer(&args)); err != nil {
		return -1, err
	}
	return args.OutFenceFD, nil
}

const (
	pollIn   = 0x1
	pollErr  = 0x8
	pollNval = 0x20
	// sigsetSize is the kernel sigset_t size that ppoll(2) expects.
	sigsetSize = 8
)

// WaitFence blocks in ppoll(2) until the sync_file fence fenceFD signals (POLLIN),
// retrying on EINTR. It has no timeout on purpose: returning while a job may still
// be writing its surfaces would bring back the race the wait exists to close. The
// accel/ane driver bounds a stuck job instead: it ends the job at its execution
// deadline with -ETIMEDOUT and then signals the job's fence with that error, and a
// signalled sync_file reports POLLIN whatever its error.
func (LinuxTransport) WaitFence(fenceFD int32) error {
	// ppoll(2) skips negative fds and would never report one ready.
	if fenceFD < 0 {
		return syscall.EBADF
	}
	pfd := struct {
		fd      int32
		events  int16
		revents int16
	}{fd: fenceFD, events: pollIn}
	for {
		pfd.revents = 0
		n, _, errno := syscall.Syscall6(syscall.SYS_PPOLL, uintptr(unsafe.Pointer(&pfd)), 1, 0, 0, sigsetSize, 0)
		if errno == syscall.EINTR {
			continue
		}
		if errno != 0 {
			return errno
		}
		if n != 1 {
			continue
		}
		switch {
		case pfd.revents&pollNval != 0:
			return syscall.EBADF
		case pfd.revents&pollErr != 0:
			return syscall.EIO
		case pfd.revents&pollIn != 0:
			return nil
		default:
			return syscall.EIO
		}
	}
}

// ExternalSurfaceBindings binds stage 0's physical input and output surfaces of a
// single-stage DAG chain to caller-owned session-scoped ANE dma-bufs.
type ExternalSurfaceBindings struct {
	Stage0Inputs map[int]int32
	Stage0Output *int32
}

// ExternalSurface owns a session-scoped ANE dma-buf surface and optional CPU mmap.
type ExternalSurface struct {
	tr          Transport
	FD          int32
	LogicalSize int
	AllocSize   uint64
	mapping     []byte
	closed      bool
}

// Bytes returns the CPU-mapped slice clamped to LogicalSize, or nil if not CPU-mapped.
func (s *ExternalSurface) Bytes() []byte {
	if s == nil || s.closed || s.mapping == nil {
		return nil
	}
	return s.mapping[:s.LogicalSize:s.LogicalSize]
}

// Close unmaps any CPU mapping and closes the underlying dma-buf fd. Idempotent.
func (s *ExternalSurface) Close() error {
	if s == nil || s.closed {
		return nil
	}
	s.closed = true
	var firstErr error
	if s.mapping != nil {
		if err := s.tr.Munmap(s.mapping); err != nil && firstErr == nil {
			firstErr = err
		}
		s.mapping = nil
	}
	if s.FD >= 0 {
		if err := s.tr.Close(int(s.FD)); err != nil && firstErr == nil {
			firstErr = err
		}
		s.FD = -1
	}
	return firstErr
}

// ProbeExternalSurfaces checks whether the matching accel/ane device advertises
// DRM_ANE_CAP_H16_EXTERNAL_SURFACES and runs on a 16 KiB page host.
func ProbeExternalSurfaces(tr Transport, devicePath string, expectedChip uint32) (bool, string, error) {
	extTr, ok := tr.(ExternalSurfaceTransport)
	if !ok || tr.PageSize() != PageSize16K {
		return false, "", nil
	}
	fd, caps, err := DiscoverDevice(tr, devicePath, expectedChip)
	if err != nil {
		return false, "", err
	}
	defer func() { _ = tr.Close(fd) }()

	extCaps, err := extTr.GetCapsExt(fd)
	if err != nil {
		return false, caps.Path, nil
	}
	supported := extCaps.Size >= uint32(unsafe.Sizeof(GetCapsExtArgs{})) &&
		(extCaps.CapFlags&CapH16ExternalSurfaces) != 0
	return supported, caps.Path, nil
}

// mmapRetry retries mmap on EAGAIN when the kernel driver queues an asynchronous
// wake of a parked ANE engine instead of blocking under mmap_lock (uapi/drm/ane_accel.h).
func mmapRetry(tr Transport, fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	const maxAttempts = 100
	for attempt := 0; attempt < maxAttempts; attempt++ {
		mm, err := tr.Mmap(fd, offset, length, prot, flags)
		if err == nil || !errors.Is(err, syscall.EAGAIN) {
			return mm, err
		}
		time.Sleep(5 * time.Millisecond)
	}
	return tr.Mmap(fd, offset, length, prot, flags)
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
	if logicalSize <= 0 {
		return nil, fmt.Errorf("external surface size %d must be positive", logicalSize)
	}
	extTr, ok := tr.(ExternalSurfaceTransport)
	if !ok {
		return nil, errors.New("transport does not support external ANE surfaces")
	}
	if mapCPU && tr.PageSize() != PageSize16K {
		return nil, fmt.Errorf("external surface mmap requires 16 KiB pages, got %d", tr.PageSize())
	}
	devFD, _, err := DiscoverDevice(tr, devicePath, expectedChip)
	if err != nil {
		return nil, err
	}
	defer func() { _ = tr.Close(devFD) }()

	flags := SurfaceFlagCloexec
	if writable {
		flags |= SurfaceFlagRDWR
	}
	dmabufFD, actualSize, err := extTr.H16SurfaceCreate(devFD, uint64(logicalSize), flags)
	if err != nil {
		return nil, fmt.Errorf("DRM_IOCTL_ANE_H16_SURFACE_CREATE(size=%d): %w", logicalSize, err)
	}
	if actualSize < uint64(logicalSize) || actualSize > uint64(math.MaxInt) {
		_ = tr.Close(int(dmabufFD))
		return nil, fmt.Errorf("external surface alloc size %d invalid for requested %d", actualSize, logicalSize)
	}

	surf := &ExternalSurface{
		tr:          tr,
		FD:          dmabufFD,
		LogicalSize: logicalSize,
		AllocSize:   actualSize,
	}
	if mapCPU {
		prot := syscall.PROT_READ
		if writable {
			prot |= syscall.PROT_WRITE
		}
		mm, err := mmapRetry(tr, int(dmabufFD), 0, int(actualSize), prot, syscall.MAP_SHARED)
		if err != nil {
			_ = tr.Close(int(dmabufFD))
			return nil, fmt.Errorf("mmap external surface fd=%d: %w", dmabufFD, err)
		}
		surf.mapping = mm
	}
	return surf, nil
}

// RequiresNeNormInputs reports whether any stage in this chain rejects FP16 -0.0 inputs.
func (pc *PreparedChain) RequiresNeNormInputs() bool {
	if pc == nil {
		return false
	}
	return pc.effReqNeNorm
}

// OutputSlice returns a direct read-only slice into the mapped in-place ANE output
// surface for graph output idx. Returns (nil, false) when closed, in copy mode, out of
// range, or externally bound without a PreparedChain mmap view.
func (pc *PreparedChain) OutputSlice(idx int) ([]byte, bool) {
	if pc == nil || pc.closed || !pc.inPlace || idx < 0 || idx >= len(pc.graphOutputs) {
		return nil, false
	}
	goBind := pc.graphOutputs[idx]
	st := &pc.stages[goBind.stageIdx]
	view := st.surfaceViews[st.outIdx]
	if view == nil || goBind.end > len(view) {
		return nil, false
	}
	return view[goBind.offset:goBind.end:goBind.end], true
}

// ExecDirect executes a single-stage in-place chain directly without input copying or
// output copying. Callers must ensure all input surfaces (whether mapped via InputSlice
// or bound externally via PrepareChainExternal) already hold valid inputs.
func (pc *PreparedChain) ExecDirect() error {
	if pc == nil || pc.closed {
		return errors.New("prepared chain is closed")
	}
	if !pc.inPlace || len(pc.stages) != 1 {
		return errors.New("ExecDirect requires a single-stage in-place PreparedChain")
	}
	st := &pc.stages[0]
	if err := execH16(pc.tr, st.fd, st.surfaceViews, st.loaded.SurfaceCount, true); err != nil {
		return fmt.Errorf("stage %q DRM_IOCTL_ANE_H16_EXEC (in-place direct): %w", st.name, err)
	}
	pc.stepCount++
	return nil
}

// ExecSync executes a single-stage in-place chain via DRM_IOCTL_ANE_H16_EXEC_SYNC.
// When inFenceFD >= 0, execution waits in-kernel on that sync_file fence.
// When outFence is true, returns immediately with a newly created sync_file fd that
// signals upon completion (caller must close it); otherwise blocks until done and returns -1.
func (pc *PreparedChain) ExecSync(inFenceFD int32, outFence bool) (int32, error) {
	if pc == nil || pc.closed {
		return -1, errors.New("prepared chain is closed")
	}
	if !pc.inPlace || len(pc.stages) != 1 {
		return -1, errors.New("ExecSync requires a single-stage in-place PreparedChain")
	}
	extTr, ok := pc.tr.(ExternalSurfaceTransport)
	if !ok {
		return -1, errors.New("transport does not support H16_EXEC_SYNC")
	}
	st := &pc.stages[0]
	outFD, err := extTr.H16ExecSync(st.fd, st.loaded.SurfaceCount, inFenceFD, outFence)
	if err != nil {
		return -1, fmt.Errorf("stage %q DRM_IOCTL_ANE_H16_EXEC_SYNC: %w", st.name, err)
	}
	pc.stepCount++
	return outFD, nil
}

type hwxSurfaceLayout struct {
	direction   uint32 // 1 = input, 2 = output
	logicalSize uint64 // exact logical byte span (tensor n * batchStride)
	allocSize   uint64 // 16 KiB-aligned allocation size: AlignUp(max(vmsize, logicalSize), 16384)
}

// parseHWXSurfaceLayouts scans __FVMLIB segments, LC_BUF_REF (cmd == 0x40), and
// tensor descriptors (cmd == 4, subtype == 3) in hwx to return physical surface
// directions, exact logical byte sizes, and 16 KiB-aligned allocation sizes in
// exact HWX surface order.
//
// Real H16/H17 HWX files emitted by Vane/Hwx.lean name __FVMLIB sections "__const"
// (inputs) and "__data" (outputs), and on H16 both segment vmsize and section size
// are 16 KiB-aligned; resolving through LC_BUF_REF -> tensor descriptor recovers
// the true logical byte span while preserving the required 16 KiB allocSize.
func parseHWXSurfaceLayouts(hwx []byte) ([]hwxSurfaceLayout, error) {
	if len(hwx) < 32 {
		return nil, errors.New("HWX too small (< 32 bytes)")
	}
	ncmds := binary.LittleEndian.Uint32(hwx[0x10:])
	sizeofcmds := binary.LittleEndian.Uint32(hwx[0x14:])
	cmdEnd := 32 + int(sizeofcmds)
	if cmdEnd > len(hwx) {
		return nil, errors.New("HWX load commands exceed file length")
	}

	type rawSurf struct {
		direction uint32
		vmsize    uint64
		addr      uint64
		sectName  string
		sectSize  uint64
	}
	var rawSurfs []rawSurf
	var bufRefs []string
	bufRefByAddr := map[uint64]string{}
	tensorSpans := map[string]uint64{}

	cursor := 32
	for ci := uint32(0); ci < ncmds; ci++ {
		if cursor+8 > cmdEnd {
			return nil, fmt.Errorf("truncated load command %d", ci)
		}
		cmd := binary.LittleEndian.Uint32(hwx[cursor:])
		cmdsize := int(binary.LittleEndian.Uint32(hwx[cursor+4:]))
		if cmdsize < 8 || cursor+cmdsize > cmdEnd {
			return nil, fmt.Errorf("invalid cmdsize %d at 0x%x", cmdsize, cursor)
		}
		switch cmd {
		case 0x19: // LC_SEGMENT_64
			if cmdsize < 72 {
				return nil, fmt.Errorf("LC_SEGMENT_64 cmdsize %d < 72", cmdsize)
			}
			segname, err := readFixedASCII(hwx, cursor+8, 16)
			if err != nil {
				return nil, err
			}
			if segname == "__FVMLIB" {
				vmsize := binary.LittleEndian.Uint64(hwx[cursor+0x20:])
				initprot := binary.LittleEndian.Uint32(hwx[cursor+0x3c:])
				nsects := int(binary.LittleEndian.Uint32(hwx[cursor+0x40:]))
				if nsects < 0 || cmdsize != 72+nsects*80 {
					return nil, fmt.Errorf("__FVMLIB segment cmdsize mismatch (%d vs %d sections)", cmdsize, nsects)
				}
				for si := 0; si < nsects; si++ {
					soff := cursor + 72 + si*80
					sectName, err := readFixedASCII(hwx, soff, 16)
					if err != nil {
						return nil, err
					}
					saddr := binary.LittleEndian.Uint64(hwx[soff+0x20:])
					ssize := binary.LittleEndian.Uint64(hwx[soff+0x28:])
					rawSurfs = append(rawSurfs, rawSurf{
						direction: initprot,
						vmsize:    vmsize,
						addr:      saddr,
						sectName:  sectName,
						sectSize:  ssize,
					})
				}
			}
		case 0x40: // LC_BUF_REF
			if cmdsize >= 32 {
				addr := binary.LittleEndian.Uint64(hwx[cursor+0x10:])
				if shortName, err := readFixedASCII(hwx, cursor+0x18, 8); err == nil && shortName != "" {
					bufRefs = append(bufRefs, shortName)
					if addr != 0 {
						bufRefByAddr[addr] = shortName
					}
				}
			}
		case 4: // Descriptor
			if cmdsize >= 0x80 {
				subtype := binary.LittleEndian.Uint32(hwx[cursor+8:])
				if subtype == 3 {
					n := uint64(binary.LittleEndian.Uint32(hwx[cursor+0x28:]))
					batchStride := binary.LittleEndian.Uint64(hwx[cursor+0x50:])
					shortOff := int(binary.LittleEndian.Uint32(hwx[cursor+0x7c:]))
					if shortOff >= 0 && shortOff < cmdsize {
						rest := hwx[cursor+shortOff : cursor+cmdsize]
						if nul := bytes.IndexByte(rest, 0); nul > 0 && n > 0 && batchStride > 0 && batchStride <= math.MaxUint64/n {
							tensorSpans[string(rest[:nul])] = n * batchStride
						}
					}
				}
			}
		}
		cursor += cmdsize
	}

	if len(rawSurfs) < 2 || len(rawSurfs) > MaxSurfaces {
		return nil, fmt.Errorf("HWX surface count %d out of range [2, %d]", len(rawSurfs), MaxSurfaces)
	}

	layouts := make([]hwxSurfaceLayout, len(rawSurfs))
	var inCount, outCount int
	for surfIdx, rs := range rawSurfs {
		switch rs.direction {
		case 1:
			inCount++
		case 2:
			outCount++
		default:
			return nil, fmt.Errorf("HWX surface %d has invalid direction %d", surfIdx, rs.direction)
		}

		var logicalSize uint64
		if rs.addr != 0 {
			if shortName, ok := bufRefByAddr[rs.addr]; ok {
				logicalSize = tensorSpans[shortName]
			}
		}
		if logicalSize == 0 && surfIdx < len(bufRefs) {
			logicalSize = tensorSpans[bufRefs[surfIdx]]
		}
		if logicalSize == 0 {
			logicalSize = tensorSpans[rs.sectName]
		}
		if logicalSize == 0 {
			if rs.sectSize > 0 {
				logicalSize = rs.sectSize
			} else {
				logicalSize = rs.vmsize
			}
		}
		if logicalSize == 0 || logicalSize > uint64(math.MaxInt) {
			return nil, fmt.Errorf("HWX surface %d has invalid logical size %d", surfIdx, logicalSize)
		}
		allocBase := rs.vmsize
		if logicalSize > allocBase {
			allocBase = logicalSize
		}
		allocSize, okAlign := alignUpU64(allocBase, PageSize16K)
		if !okAlign || allocSize == 0 || allocSize > uint64(math.MaxInt) {
			return nil, fmt.Errorf("HWX surface %d alloc size %d overflows int", surfIdx, allocBase)
		}
		layouts[surfIdx] = hwxSurfaceLayout{
			direction:   rs.direction,
			logicalSize: logicalSize,
			allocSize:   allocSize,
		}
	}
	if inCount < 1 || outCount != 1 {
		return nil, fmt.Errorf("HWX requires >=1 input and 1 output surface, got %d inputs and %d outputs", inCount, outCount)
	}
	return layouts, nil
}

// parseHWXSurfaceDirections scans the LC_SEGMENT_64 __FVMLIB commands in hwx to return
// physical surface directions (1=input, 2=output) in exact HWX surface order.
func parseHWXSurfaceDirections(hwx []byte) ([]uint32, error) {
	layouts, err := parseHWXSurfaceLayouts(hwx)
	if err != nil {
		return nil, err
	}
	dirs := make([]uint32, len(layouts))
	for i, l := range layouts {
		dirs[i] = l.direction
	}
	return dirs, nil
}

func loadProgramExternal(
	tr Transport,
	fd int,
	hwx []byte,
	sections map[uint32][]byte,
	extFDs []int32,
) (LoadedProgram, error) {
	if len(extFDs) == 0 {
		return LoadProgram(tr, fd, hwx, sections)
	}
	extTr, ok := tr.(ExternalSurfaceTransport)
	if !ok {
		return LoadedProgram{}, errors.New("transport does not support external ANE surfaces")
	}
	if len(hwx) == 0 {
		return LoadedProgram{}, errors.New("empty HWX buffer")
	}
	kinds := [4]uint32{SectionGeneric, SectionOperation, SectionProcedure, SectionTextProperties}
	var ordered [4]struct {
		Kind uint32
		Data []byte
	}
	for i, kind := range kinds {
		data, ok := sections[kind]
		if !ok {
			return LoadedProgram{}, fmt.Errorf("missing required LOAD section kind %d", kind)
		}
		if len(data) < SectionMin || len(data) > SectionMax || len(data)%4 != 0 {
			return LoadedProgram{}, fmt.Errorf("section kind %d has invalid size %d", kind, len(data))
		}
		ordered[i].Kind = kind
		ordered[i].Data = data
	}

	args, err := extTr.H16LoadExternal(fd, hwx, ordered, extFDs)
	if err != nil {
		return LoadedProgram{}, fmt.Errorf("DRM_IOCTL_ANE_H16_LOAD(external) failed: %w", err)
	}
	sc := int(args.SurfaceCount)
	if sc < 2 || sc > MaxSurfaces {
		return LoadedProgram{}, fmt.Errorf("kernel returned invalid surface_count %d", sc)
	}
	sizes := make([]uint64, sc)
	dirs := make([]uint32, sc)
	for i := 0; i < sc; i++ {
		if args.SurfaceSize[i] == 0 {
			return LoadedProgram{}, fmt.Errorf("kernel returned zero size for surface %d", i)
		}
		sizes[i] = args.SurfaceSize[i]
		dirs[i] = args.SurfaceDirection[i]
	}
	return LoadedProgram{
		SurfaceCount:      sc,
		SurfaceSizes:      sizes,
		SurfaceDirections: dirs,
	}, nil
}

// PrepareChainExternal prepares a single-stage in-place DAG chain with optional
// session-scoped external dma-buf surface bindings (DRM_ANE_H16_LOAD_EXTERNAL_SURFACES).
// Non-external surfaces are mmapped normally and bundled static constants are uploaded once.
func PrepareChainExternal(
	tr Transport,
	manifest *ChainManifest,
	opts ChainPrepareOptions,
	ext *ExternalSurfaceBindings,
) (*PreparedChain, error) {
	if ext == nil {
		return PrepareChain(tr, manifest, opts)
	}
	if tr == nil {
		return nil, errors.New("nil Transport")
	}
	if !opts.InPlace {
		return nil, errors.New("PrepareChainExternal requires InPlace=true")
	}
	if err := ValidateChainManifest(manifest); err != nil {
		return nil, err
	}
	if manifest.EffectiveKind() != ChainKindDAG {
		return nil, fmt.Errorf("PrepareChainExternal only supports kind %q, got %q", ChainKindDAG, manifest.EffectiveKind())
	}
	assets, err := loadDAGChainAssets(manifest)
	if err != nil {
		return nil, err
	}
	if len(assets.prepared) != 1 {
		return nil, fmt.Errorf("PrepareChainExternal requires a single-stage chain, got %d stages", len(assets.prepared))
	}

	pool := newSurfaceProgramPool(tr)
	ok := false
	defer func() {
		if !ok {
			pool.Close()
		}
	}()

	if err := pool.CheckInPlacePageSize(); err != nil {
		return nil, err
	}

	ps := assets.prepared[0]
	fd, caps, err := DiscoverDevice(tr, opts.Device, assets.expectedChip)
	if err != nil {
		if errors.Is(err, ErrNoMatchingDevice) {
			return nil, err
		}
		return nil, fmt.Errorf("stage %q discover/open device: %w", ps.spec.Name, err)
	}
	pool.TrackFD(fd)

	hwxDirs, err := parseHWXSurfaceDirections(ps.asset.hwxBytes)
	if err != nil {
		return nil, fmt.Errorf("stage %q parse HWX surfaces: %w", ps.spec.Name, err)
	}
	var inPhys []int
	outPhys := -1
	for sIdx, dir := range hwxDirs {
		if dir == 1 {
			inPhys = append(inPhys, sIdx)
		} else if dir == 2 {
			outPhys = sIdx
		}
	}
	extFDs := make([]int32, len(hwxDirs))
	extBound := make([]bool, len(hwxDirs))
	for j := range extFDs {
		extFDs[j] = -1
	}
	hasAnyExt := false
	for k, efd := range ext.Stage0Inputs {
		if efd < 0 {
			continue
		}
		if k < 0 || k >= len(inPhys) {
			return nil, fmt.Errorf("stage %q external input slot %d out of range [0, %d)", ps.spec.Name, k, len(inPhys))
		}
		extFDs[inPhys[k]] = efd
		extBound[inPhys[k]] = true
		hasAnyExt = true
	}
	if ext.Stage0Output != nil && *ext.Stage0Output >= 0 {
		if outPhys < 0 {
			return nil, fmt.Errorf("stage %q has no output surface for external binding", ps.spec.Name)
		}
		extFDs[outPhys] = *ext.Stage0Output
		extBound[outPhys] = true
		hasAnyExt = true
	}

	var loaded LoadedProgram
	if hasAnyExt {
		loaded, err = loadProgramExternal(tr, fd, ps.asset.hwxBytes, ps.asset.sections, extFDs)
	} else {
		loaded, err = LoadProgram(tr, fd, ps.asset.hwxBytes, ps.asset.sections)
	}
	if err != nil {
		return nil, fmt.Errorf("stage %q load program: %w", ps.spec.Name, err)
	}

	inIndices, outIndices, err := classifySurfaces(loaded, fmt.Sprintf("stage %q", ps.spec.Name))
	if err != nil {
		return nil, err
	}
	if len(outIndices) != 1 {
		return nil, fmt.Errorf("stage %q ABI v3 program must have exactly 1 output surface, got %d", ps.spec.Name, len(outIndices))
	}
	outIdx := outIndices[0]
	if len(ps.spec.Inputs) != len(inIndices) {
		return nil, fmt.Errorf("stage %q declares %d inputs in chain manifest, HWX expects %d input surfaces",
			ps.spec.Name, len(ps.spec.Inputs), len(inIndices))
	}

	outSize := int(loaded.SurfaceSizes[outIdx])
	var logicalOuts []StageLogicalOutput
	if len(ps.manifestOutputs) > 0 {
		logicalOuts = make([]StageLogicalOutput, len(ps.manifestOutputs))
		for oi, lo := range ps.manifestOutputs {
			end, err := CheckedSliceRange(lo.Offset, lo.Bytes, outSize)
			if err != nil {
				return nil, fmt.Errorf("stage %q logical output[%d] (%s): %w", ps.spec.Name, oi, lo.Name, err)
			}
			lo.End = end
			logicalOuts[oi] = lo
		}
	} else {
		logicalOuts = []StageLogicalOutput{{
			Name:   "",
			Offset: 0,
			Bytes:  outSize,
			End:    outSize,
		}}
	}

	stages := []runtimeStage{{
		name:           ps.spec.Name,
		fd:             fd,
		loaded:         loaded,
		inIndices:      inIndices,
		outIdx:         outIdx,
		outSize:        outSize,
		logicalOutputs: logicalOuts,
	}}

	requiredGraphInputSize := make([]int, len(manifest.Inputs))
	for g, inp := range manifest.Inputs {
		if inp.Bytes > 0 {
			requiredGraphInputSize[g] = inp.Bytes
		}
	}
	for k, src := range ps.spec.Inputs {
		dstSurfIdx := stages[0].inIndices[k]
		dstSurfSize := int(stages[0].loaded.SurfaceSizes[dstSurfIdx])
		inCtx := fmt.Sprintf("stage %q input[%d]", ps.spec.Name, k)
		switch src.From {
		case "input", "stage":
			refLeaf := stageInputLeafRef{from: src.From, index: src.Index, stage: src.Stage, output: src.Output}
			if err := bindStageInputLeaf(
				inCtx, "surface size", refLeaf, 0, dstSurfIdx, 0, dstSurfSize,
				manifest.Inputs, requiredGraphInputSize, assets.stageByName, stages,
			); err != nil {
				return nil, err
			}
		case "const":
			if src.Bytes != dstSurfSize {
				return nil, fmt.Errorf("stage %q input[%d] const slice bytes %d != HWX surface size %d",
					ps.spec.Name, k, src.Bytes, dstSurfSize)
			}
			if _, err := CheckedSliceRange(src.Offset, src.Bytes, len(assets.constantsData)); err != nil {
				return nil, fmt.Errorf("stage %q input[%d] const slice: %w", ps.spec.Name, k, err)
			}
			stages[0].constBinds = append(stages[0].constBinds, staticConstBind{
				dstSurfIdx: dstSurfIdx,
				offset:     src.Offset,
				bytes:      src.Bytes,
			})
		case "packed":
			stages[0].packedSurfIdxs = append(stages[0].packedSurfIdxs, dstSurfIdx)
			for si, sl := range src.Slots {
				dstEnd, err := CheckedSliceRange(sl.DstOffset, sl.Bytes, dstSurfSize)
				if err != nil {
					return nil, fmt.Errorf("stage %q input[%d] packed slot[%d] exceeds physical input surface size %d: %w",
						ps.spec.Name, k, si, dstSurfSize, err)
				}
				slotCtx := fmt.Sprintf("%s packed slot[%d]", inCtx, si)
				refLeaf := stageInputLeafRef{from: sl.From, index: sl.Index, stage: sl.Stage, output: sl.Output}
				if err := bindStageInputLeaf(
					slotCtx, "bytes", refLeaf, 0, dstSurfIdx, sl.DstOffset, dstEnd,
					manifest.Inputs, requiredGraphInputSize, assets.stageByName, stages,
				); err != nil {
					return nil, err
				}
			}
		}
	}

	graphOutputs := make([]graphOutputBind, len(manifest.Outputs))
	for oi, outSpec := range manifest.Outputs {
		srcStageIdx := assets.stageByName[outSpec.Stage]
		srcOuts := stages[srcStageIdx].logicalOutputs
		if outSpec.Output < 0 || outSpec.Output >= len(srcOuts) {
			return nil, fmt.Errorf("chain output[%d] (%s) references stage %q output %d, which has only %d logical output(s)",
				oi, outSpec.Name, outSpec.Stage, outSpec.Output, len(srcOuts))
		}
		lo := srcOuts[outSpec.Output]
		name := outSpec.Name
		if name == "" {
			name = lo.Name
		}
		graphOutputs[oi] = graphOutputBind{
			name:      name,
			stageName: outSpec.Stage,
			stageIdx:  srcStageIdx,
			outIndex:  outSpec.Output,
			offset:    lo.Offset,
			bytes:     lo.Bytes,
			end:       lo.End,
		}
	}

	// Mmap only non-external surfaces; caller owns external dma-buf mappings.
	views := make([][]byte, loaded.SurfaceCount)
	for sIdx := 0; sIdx < loaded.SurfaceCount; sIdx++ {
		if extBound[sIdx] {
			continue
		}
		sz := loaded.SurfaceSizes[sIdx]
		mapLen, okAlign := alignUpU64(sz, PageSize16K)
		if !okAlign || mapLen > uint64(math.MaxInt) {
			return nil, fmt.Errorf("stage %q surface %d mmap size %d overflows int", ps.spec.Name, sIdx, sz)
		}
		prot := syscall.PROT_READ
		if loaded.SurfaceDirections[sIdx] == 1 {
			prot = syscall.PROT_READ | syscall.PROT_WRITE
		}
		mm, err := mmapRetry(tr, fd, MmapOffset(sIdx), int(mapLen), prot, syscall.MAP_SHARED)
		if err != nil {
			return nil, fmt.Errorf("stage %q mmap surface %d: %w", ps.spec.Name, sIdx, err)
		}
		pool.mappings = append(pool.mappings, mm)
		views[sIdx] = mm[:int(sz)]
	}
	stages[0].surfaceViews = views

	for _, surfIdx := range stages[0].packedSurfIdxs {
		if stages[0].surfaceViews[surfIdx] != nil {
			clear(stages[0].surfaceViews[surfIdx])
		}
	}
	for _, cb := range stages[0].constBinds {
		view := stages[0].surfaceViews[cb.dstSurfIdx]
		if view == nil {
			return nil, fmt.Errorf("stage %q const surface %d cannot be externally bound", ps.spec.Name, cb.dstSurfIdx)
		}
		parallelCopy(view, assets.constantsData[cb.offset:cb.offset+cb.bytes])
	}

	// Expose directInputSlices for uniquely-bound, non-packed, non-external input surfaces.
	bindCount := make([]int, len(manifest.Inputs))
	firstBind := make([]graphInputBind, len(manifest.Inputs))
	for _, b := range stages[0].inputBinds {
		g := b.graphInputIdx
		if bindCount[g] == 0 {
			firstBind[g] = b
		}
		bindCount[g]++
	}
	directInputSlices := make([][]byte, len(manifest.Inputs))
	for g := range manifest.Inputs {
		if bindCount[g] != 1 {
			continue
		}
		b := firstBind[g]
		isPacked := false
		for _, psIdx := range stages[0].packedSurfIdxs {
			if psIdx == b.dstSurfIdx {
				isPacked = true
				break
			}
		}
		if isPacked {
			continue
		}
		view := stages[0].surfaceViews[b.dstSurfIdx]
		if view != nil && b.dstOffset == 0 && b.dstEnd == len(view) {
			directInputSlices[g] = view[:len(view):len(view)]
		}
	}

	ok = true
	return &PreparedChain{
		tr:                     tr,
		manifest:               manifest,
		caps:                   caps,
		inPlace:                true,
		mode:                   execModeString(true),
		effReqNonNaN:           assets.effReqNonNaN,
		effReqNeNorm:           assets.effReqNeNorm,
		pool:                   pool,
		stages:                 stages,
		requiredGraphInputSize: requiredGraphInputSize,
		graphOutputs:           graphOutputs,
		directInputSlices:      directInputSlices,
	}, nil
}

type externalColorPlan struct {
	allocSize uint64
	mapCPU    bool
}

type multiStageExternalPlan struct {
	layouts     [][]hwxSurfaceLayout
	outPhys     []int
	colors      []externalColorPlan
	stageOutExt []int         // per stage: color index for output surface, or -1
	stageInExt  []map[int]int // per stage: physical input surfIdx -> color index
	anyExternal bool
}

// planMultiStageExternalSurfaces analyzes a multi-stage DAG chain and computes a
// minimal interval-colored pool of shared ExternalSurfaces for eligible inter-stage
// edges while strictly enforcing:
//   - whole-surface, non-packed destination input,
//   - source logical output starting at byte offset 0 (enabling kernel prefix-slicing),
//   - no intra-program aliasing (at most one slot of any stage binds a given external FD,
//     and closed live ranges [srcStage, lastUseStage] forbid reusing a stage's input color
//     for its own output),
//   - CPU mapping (mapCPU=true) and extended live range whenever a producer output is also
//     read as a graph output or by a fallback CPU downstreamCopy.
func planMultiStageExternalSurfaces(
	manifest *ChainManifest,
	assets dagChainAssets,
) (multiStageExternalPlan, bool) {
	numStages := len(assets.prepared)
	if numStages < 2 {
		return multiStageExternalPlan{}, false
	}

	layouts := make([][]hwxSurfaceLayout, numStages)
	inIndices := make([][]int, numStages)
	outPhys := make([]int, numStages)
	logicalOuts := make([][]StageLogicalOutput, numStages)

	for i, ps := range assets.prepared {
		ls, err := parseHWXSurfaceLayouts(ps.asset.hwxBytes)
		if err != nil {
			return multiStageExternalPlan{}, false
		}
		layouts[i] = ls
		outIdx := -1
		for sIdx, l := range ls {
			switch l.direction {
			case 1:
				inIndices[i] = append(inIndices[i], sIdx)
			case 2:
				if outIdx >= 0 {
					return multiStageExternalPlan{}, false
				}
				outIdx = sIdx
			default:
				return multiStageExternalPlan{}, false
			}
		}
		if outIdx < 0 || len(ps.spec.Inputs) != len(inIndices[i]) {
			return multiStageExternalPlan{}, false
		}
		outPhys[i] = outIdx
		outLogicalSize := int(ls[outIdx].logicalSize)
		if len(ps.manifestOutputs) > 0 {
			los := make([]StageLogicalOutput, len(ps.manifestOutputs))
			for oi, lo := range ps.manifestOutputs {
				end, err := CheckedSliceRange(lo.Offset, lo.Bytes, outLogicalSize)
				if err != nil {
					return multiStageExternalPlan{}, false
				}
				lo.End = end
				los[oi] = lo
			}
			logicalOuts[i] = los
		} else {
			logicalOuts[i] = []StageLogicalOutput{{
				Name:   "",
				Offset: 0,
				Bytes:  outLogicalSize,
				End:    outLogicalSize,
			}}
		}
	}

	type prodInfo struct {
		eligible  bool
		lastUse   int
		allocSize uint64
		needCPU   bool
	}
	prods := make([]prodInfo, numStages)

	type edgeChoice struct {
		srcStage   int
		dstStage   int
		dstSurfIdx int
	}
	var eligibleEdges []edgeChoice

	for dstStage, ps := range assets.prepared {
		seenProducer := make(map[int]bool, len(ps.spec.Inputs))
		for k, src := range ps.spec.Inputs {
			dstSurfIdx := inIndices[dstStage][k]
			dstLayout := layouts[dstStage][dstSurfIdx]
			dstLogicalSize := int(dstLayout.logicalSize)
			switch src.From {
			case "stage":
				srcStage := assets.stageByName[src.Stage]
				if src.Output < 0 || src.Output >= len(logicalOuts[srcStage]) {
					return multiStageExternalPlan{}, false
				}
				lo := logicalOuts[srcStage][src.Output]
				if lo.Bytes != dstLogicalSize {
					return multiStageExternalPlan{}, false
				}
				if lo.Offset == 0 && !seenProducer[srcStage] {
					seenProducer[srcStage] = true
					eligibleEdges = append(eligibleEdges, edgeChoice{
						srcStage:   srcStage,
						dstStage:   dstStage,
						dstSurfIdx: dstSurfIdx,
					})
					p := &prods[srcStage]
					if !p.eligible {
						p.eligible = true
						p.allocSize = layouts[srcStage][outPhys[srcStage]].allocSize
					}
					if dstStage > p.lastUse {
						p.lastUse = dstStage
					}
					if dstLayout.allocSize > p.allocSize {
						p.allocSize = dstLayout.allocSize
					}
				} else {
					// Fallback CPU copy (multi-output offset > 0 or duplicate producer slot).
					prods[srcStage].needCPU = true
					if numStages > prods[srcStage].lastUse {
						prods[srcStage].lastUse = numStages
					}
				}
			case "packed":
				for _, sl := range src.Slots {
					if sl.From == "stage" {
						srcStage := assets.stageByName[sl.Stage]
						prods[srcStage].needCPU = true
						if numStages > prods[srcStage].lastUse {
							prods[srcStage].lastUse = numStages
						}
					}
				}
			}
		}
	}

	for _, outSpec := range manifest.Outputs {
		srcStage := assets.stageByName[outSpec.Stage]
		prods[srcStage].needCPU = true
		if numStages > prods[srcStage].lastUse {
			prods[srcStage].lastUse = numStages
		}
	}

	stageOutExt := make([]int, numStages)
	for i := range stageOutExt {
		stageOutExt[i] = -1
	}
	type colorState struct {
		lastEnd   int
		allocSize uint64
		mapCPU    bool
	}
	var colors []colorState

	for srcStage := 0; srcStage < numStages; srcStage++ {
		p := prods[srcStage]
		if !p.eligible {
			continue
		}
		bestIdx := -1
		// Pass 1: reuse the smallest free color that already fits via prefix-slicing.
		for c := range colors {
			if colors[c].lastEnd < srcStage && colors[c].allocSize >= p.allocSize {
				if bestIdx < 0 || colors[c].allocSize < colors[bestIdx].allocSize {
					bestIdx = c
				}
			}
		}
		// Pass 2: reuse the largest free color (growing its allocation size to fit).
		if bestIdx < 0 {
			for c := range colors {
				if colors[c].lastEnd < srcStage {
					if bestIdx < 0 || colors[c].allocSize > colors[bestIdx].allocSize {
						bestIdx = c
					}
				}
			}
		}
		if bestIdx < 0 {
			bestIdx = len(colors)
			colors = append(colors, colorState{
				lastEnd:   p.lastUse,
				allocSize: p.allocSize,
				mapCPU:    p.needCPU,
			})
		} else {
			colors[bestIdx].lastEnd = p.lastUse
			if p.allocSize > colors[bestIdx].allocSize {
				colors[bestIdx].allocSize = p.allocSize
			}
			colors[bestIdx].mapCPU = colors[bestIdx].mapCPU || p.needCPU
		}
		stageOutExt[srcStage] = bestIdx
	}

	if len(colors) == 0 {
		return multiStageExternalPlan{}, false
	}

	colorPlans := make([]externalColorPlan, len(colors))
	for c, cs := range colors {
		colorPlans[c] = externalColorPlan{
			allocSize: cs.allocSize,
			mapCPU:    cs.mapCPU,
		}
	}

	stageInExt := make([]map[int]int, numStages)
	for _, e := range eligibleEdges {
		c := stageOutExt[e.srcStage]
		if c < 0 {
			continue
		}
		if stageInExt[e.dstStage] == nil {
			stageInExt[e.dstStage] = map[int]int{}
		}
		stageInExt[e.dstStage][e.dstSurfIdx] = c
	}

	return multiStageExternalPlan{
		layouts:     layouts,
		outPhys:     outPhys,
		colors:      colorPlans,
		stageOutExt: stageOutExt,
		stageInExt:  stageInExt,
		anyExternal: true,
	}, true
}

// tryPrepareMultiStageExternal attempts to prepare a multi-stage in-place DAG chain
// using an interval-colored pool of session-scoped external dma-buf surfaces for
// zero-copy inter-stage handoffs and H16_EXEC_SYNC fence chaining.
//
// Returns (pc, false, nil) on success, (nil, true, nil) when external surfaces are
// unavailable or unsupported (caller should fall back to standard PreparedChain),
// or (nil, false, err) on a hard error after strict LIFO cleanup of all resources.
func tryPrepareMultiStageExternal(
	tr Transport,
	manifest *ChainManifest,
	opts ChainPrepareOptions,
	assets dagChainAssets,
) (*PreparedChain, bool, error) {
	if !opts.InPlace || len(assets.prepared) < 2 {
		return nil, true, nil
	}
	supported, devPath, probeErr := ProbeExternalSurfaces(tr, opts.Device, assets.expectedChip)
	if probeErr != nil || !supported {
		return nil, true, nil
	}
	plan, planOK := planMultiStageExternalSurfaces(manifest, assets)
	if !planOK || !plan.anyExternal {
		return nil, true, nil
	}

	pool := newSurfaceProgramPool(tr)
	ok := false
	defer func() {
		if !ok {
			pool.Close()
		}
	}()

	if err := pool.CheckInPlacePageSize(); err != nil {
		return nil, false, err
	}

	extSurfs := make([]*ExternalSurface, len(plan.colors))
	for ci, col := range plan.colors {
		surf, err := AllocateExternalSurface(tr, devPath, assets.expectedChip, int(col.allocSize), true, col.mapCPU)
		if err != nil {
			if errors.Is(err, syscall.EOPNOTSUPP) {
				return nil, true, nil
			}
			return nil, false, fmt.Errorf("allocate external surface[%d] (%d bytes): %w", ci, col.allocSize, err)
		}
		pool.TrackExternalSurface(surf)
		extSurfs[ci] = surf
	}

	stages := make([]runtimeStage, len(assets.prepared))
	var firstCaps DeviceCaps
	targetDevice := devPath
	for i, ps := range assets.prepared {
		fd, caps, err := DiscoverDevice(tr, targetDevice, assets.expectedChip)
		if err != nil {
			if errors.Is(err, ErrNoMatchingDevice) {
				return nil, false, err
			}
			return nil, false, fmt.Errorf("stage %q discover/open device: %w", ps.spec.Name, err)
		}
		pool.TrackFD(fd)
		if i == 0 {
			firstCaps = caps
			targetDevice = caps.Path
		}

		numSurfs := len(plan.layouts[i])
		extFDs := make([]int32, numSurfs)
		for j := range extFDs {
			extFDs[j] = -1
		}
		hasAnyExt := false
		if c := plan.stageOutExt[i]; c >= 0 {
			extFDs[plan.outPhys[i]] = extSurfs[c].FD
			hasAnyExt = true
		}
		for sIdx, c := range plan.stageInExt[i] {
			extFDs[sIdx] = extSurfs[c].FD
			hasAnyExt = true
		}

		var loaded LoadedProgram
		if hasAnyExt {
			loaded, err = loadProgramExternal(tr, fd, ps.asset.hwxBytes, ps.asset.sections, extFDs)
			if err != nil {
				if errors.Is(err, syscall.EOPNOTSUPP) {
					return nil, true, nil
				}
				return nil, false, fmt.Errorf("stage %q load program: %w", ps.spec.Name, err)
			}
		} else {
			loaded, err = LoadProgram(tr, fd, ps.asset.hwxBytes, ps.asset.sections)
			if err != nil {
				return nil, false, fmt.Errorf("stage %q load program: %w", ps.spec.Name, err)
			}
		}

		inIndices, outIndices, err := classifySurfaces(loaded, fmt.Sprintf("stage %q", ps.spec.Name))
		if err != nil {
			return nil, false, err
		}
		if len(outIndices) != 1 {
			return nil, false, fmt.Errorf("stage %q ABI v3 program must have exactly 1 output surface, got %d", ps.spec.Name, len(outIndices))
		}
		outIdx := outIndices[0]
		if len(ps.spec.Inputs) != len(inIndices) {
			return nil, false, fmt.Errorf("stage %q declares %d inputs in chain manifest, HWX expects %d input surfaces",
				ps.spec.Name, len(ps.spec.Inputs), len(inIndices))
		}
		if outIdx != plan.outPhys[i] || loaded.SurfaceCount != numSurfs {
			return nil, false, fmt.Errorf("stage %q kernel surface layout mismatch after external load", ps.spec.Name)
		}
		if c := plan.stageOutExt[i]; c >= 0 && loaded.SurfaceSizes[outIdx] > extSurfs[c].AllocSize {
			return nil, false, fmt.Errorf("stage %q output surface size %d exceeds external surface alloc %d",
				ps.spec.Name, loaded.SurfaceSizes[outIdx], extSurfs[c].AllocSize)
		}
		for sIdx, c := range plan.stageInExt[i] {
			if loaded.SurfaceSizes[sIdx] > extSurfs[c].AllocSize {
				return nil, false, fmt.Errorf("stage %q input surface %d size %d exceeds external surface alloc %d",
					ps.spec.Name, sIdx, loaded.SurfaceSizes[sIdx], extSurfs[c].AllocSize)
			}
		}

		outSize := int(loaded.SurfaceSizes[outIdx])
		var logicalOuts []StageLogicalOutput
		if len(ps.manifestOutputs) > 0 {
			logicalOuts = make([]StageLogicalOutput, len(ps.manifestOutputs))
			for oi, lo := range ps.manifestOutputs {
				end, err := CheckedSliceRange(lo.Offset, lo.Bytes, outSize)
				if err != nil {
					return nil, false, fmt.Errorf("stage %q logical output[%d] (%s): %w", ps.spec.Name, oi, lo.Name, err)
				}
				lo.End = end
				logicalOuts[oi] = lo
			}
		} else {
			logicalOuts = []StageLogicalOutput{{
				Name:   "",
				Offset: 0,
				Bytes:  outSize,
				End:    outSize,
			}}
		}

		stages[i] = runtimeStage{
			name:           ps.spec.Name,
			fd:             fd,
			loaded:         loaded,
			inIndices:      inIndices,
			outIdx:         outIdx,
			outSize:        outSize,
			logicalOutputs: logicalOuts,
		}
	}

	requiredGraphInputSize := make([]int, len(manifest.Inputs))
	for g, inp := range manifest.Inputs {
		if inp.Bytes > 0 {
			requiredGraphInputSize[g] = inp.Bytes
		}
	}

	for i, ps := range assets.prepared {
		for k, src := range ps.spec.Inputs {
			dstSurfIdx := stages[i].inIndices[k]
			dstSurfSize := int(stages[i].loaded.SurfaceSizes[dstSurfIdx])
			inCtx := fmt.Sprintf("stage %q input[%d]", ps.spec.Name, k)
			switch src.From {
			case "input":
				refLeaf := stageInputLeafRef{from: src.From, index: src.Index, stage: src.Stage, output: src.Output}
				if err := bindStageInputLeaf(
					inCtx, "surface size", refLeaf, i, dstSurfIdx, 0, dstSurfSize,
					manifest.Inputs, requiredGraphInputSize, assets.stageByName, stages,
				); err != nil {
					return nil, false, err
				}
			case "stage":
				if _, isExt := plan.stageInExt[i][dstSurfIdx]; isExt {
					// Zero-copied inter-stage edge: validate exact sizes, omit CPU downstreamCopy.
					srcStageIdx := assets.stageByName[src.Stage]
					srcOuts := stages[srcStageIdx].logicalOutputs
					if src.Output < 0 || src.Output >= len(srcOuts) {
						return nil, false, fmt.Errorf("%s references stage %q output %d, which has only %d logical output(s)",
							inCtx, src.Stage, src.Output, len(srcOuts))
					}
					lo := srcOuts[src.Output]
					if lo.Bytes != dstSurfSize {
						return nil, false, fmt.Errorf("%s surface size %d != stage %q output[%d] slice size %d",
							inCtx, dstSurfSize, src.Stage, src.Output, lo.Bytes)
					}
					if lo.Offset != 0 {
						return nil, false, fmt.Errorf("%s external edge requires source offset 0, got %d", inCtx, lo.Offset)
					}
					continue
				}
				refLeaf := stageInputLeafRef{from: src.From, index: src.Index, stage: src.Stage, output: src.Output}
				if err := bindStageInputLeaf(
					inCtx, "surface size", refLeaf, i, dstSurfIdx, 0, dstSurfSize,
					manifest.Inputs, requiredGraphInputSize, assets.stageByName, stages,
				); err != nil {
					return nil, false, err
				}
			case "const":
				if src.Bytes != dstSurfSize {
					return nil, false, fmt.Errorf("stage %q input[%d] const slice bytes %d != HWX surface size %d",
						ps.spec.Name, k, src.Bytes, dstSurfSize)
				}
				if _, err := CheckedSliceRange(src.Offset, src.Bytes, len(assets.constantsData)); err != nil {
					return nil, false, fmt.Errorf("stage %q input[%d] const slice: %w", ps.spec.Name, k, err)
				}
				stages[i].constBinds = append(stages[i].constBinds, staticConstBind{
					dstSurfIdx: dstSurfIdx,
					offset:     src.Offset,
					bytes:      src.Bytes,
				})
			case "packed":
				stages[i].packedSurfIdxs = append(stages[i].packedSurfIdxs, dstSurfIdx)
				for si, sl := range src.Slots {
					dstEnd, err := CheckedSliceRange(sl.DstOffset, sl.Bytes, dstSurfSize)
					if err != nil {
						return nil, false, fmt.Errorf("stage %q input[%d] packed slot[%d] exceeds physical input surface size %d: %w",
							ps.spec.Name, k, si, dstSurfSize, err)
					}
					slotCtx := fmt.Sprintf("%s packed slot[%d]", inCtx, si)
					refLeaf := stageInputLeafRef{from: sl.From, index: sl.Index, stage: sl.Stage, output: sl.Output}
					if err := bindStageInputLeaf(
						slotCtx, "bytes", refLeaf, i, dstSurfIdx, sl.DstOffset, dstEnd,
						manifest.Inputs, requiredGraphInputSize, assets.stageByName, stages,
					); err != nil {
						return nil, false, err
					}
				}
			}
		}
	}

	graphOutputs := make([]graphOutputBind, len(manifest.Outputs))
	for oi, outSpec := range manifest.Outputs {
		srcStageIdx := assets.stageByName[outSpec.Stage]
		srcOuts := stages[srcStageIdx].logicalOutputs
		if outSpec.Output < 0 || outSpec.Output >= len(srcOuts) {
			return nil, false, fmt.Errorf("chain output[%d] (%s) references stage %q output %d, which has only %d logical output(s)",
				oi, outSpec.Name, outSpec.Stage, outSpec.Output, len(srcOuts))
		}
		lo := srcOuts[outSpec.Output]
		name := outSpec.Name
		if name == "" {
			name = lo.Name
		}
		graphOutputs[oi] = graphOutputBind{
			name:      name,
			stageName: outSpec.Stage,
			stageIdx:  srcStageIdx,
			outIndex:  outSpec.Output,
			offset:    lo.Offset,
			bytes:     lo.Bytes,
			end:       lo.End,
		}
	}

	// Mmap only non-external surfaces; attach CPU-mapped external views only when needed.
	for i := range stages {
		st := &stages[i]
		views := make([][]byte, st.loaded.SurfaceCount)
		for sIdx := 0; sIdx < st.loaded.SurfaceCount; sIdx++ {
			if sIdx == st.outIdx && plan.stageOutExt[i] >= 0 {
				es := extSurfs[plan.stageOutExt[i]]
				if b := es.Bytes(); b != nil {
					sz := int(st.loaded.SurfaceSizes[sIdx])
					if sz > len(b) {
						return nil, false, fmt.Errorf("stage %q external output view %d < surface size %d", st.name, len(b), sz)
					}
					views[sIdx] = b[:sz:sz]
				}
				continue
			}
			if _, isExtIn := plan.stageInExt[i][sIdx]; isExtIn {
				continue
			}
			sz := st.loaded.SurfaceSizes[sIdx]
			mapLen, okAlign := alignUpU64(sz, PageSize16K)
			if !okAlign || mapLen > uint64(math.MaxInt) {
				return nil, false, fmt.Errorf("stage %q surface %d mmap size %d overflows int", st.name, sIdx, sz)
			}
			prot := syscall.PROT_READ
			if st.loaded.SurfaceDirections[sIdx] == 1 {
				prot = syscall.PROT_READ | syscall.PROT_WRITE
			}
			mm, err := mmapRetry(tr, st.fd, MmapOffset(sIdx), int(mapLen), prot, syscall.MAP_SHARED)
			if err != nil {
				return nil, false, fmt.Errorf("stage %q mmap surface %d: %w", st.name, sIdx, err)
			}
			pool.mappings = append(pool.mappings, mm)
			views[sIdx] = mm[:int(sz)]
		}
		st.surfaceViews = views
		for _, surfIdx := range st.packedSurfIdxs {
			if st.surfaceViews[surfIdx] != nil {
				clear(st.surfaceViews[surfIdx])
			}
		}
		for _, cb := range st.constBinds {
			view := st.surfaceViews[cb.dstSurfIdx]
			if view == nil {
				return nil, false, fmt.Errorf("stage %q const surface %d cannot be externally bound", st.name, cb.dstSurfIdx)
			}
			parallelCopy(view, assets.constantsData[cb.offset:cb.offset+cb.bytes])
		}
	}

	// Verify CPU readability for every fallback downstream copy and graph output.
	for i := range stages {
		st := &stages[i]
		if len(st.downstream) > 0 && st.surfaceViews[st.outIdx] == nil {
			return nil, false, fmt.Errorf("internal error: stage %q has CPU downstream copy without CPU-mapped output surface", st.name)
		}
	}
	for oi, goBind := range graphOutputs {
		st := &stages[goBind.stageIdx]
		if st.surfaceViews[st.outIdx] == nil {
			return nil, false, fmt.Errorf("internal error: graph output[%d] (%s) stage %q output surface is not CPU-mapped", oi, goBind.name, st.name)
		}
	}

	// Expose directInputSlices for uniquely-bound, non-packed, non-external input surfaces.
	bindCount := make([]int, len(manifest.Inputs))
	type singleBind struct {
		stageIdx int
		bind     graphInputBind
	}
	firstBind := make([]singleBind, len(manifest.Inputs))
	for si := range stages {
		for _, b := range stages[si].inputBinds {
			g := b.graphInputIdx
			if bindCount[g] == 0 {
				firstBind[g] = singleBind{stageIdx: si, bind: b}
			}
			bindCount[g]++
		}
	}
	directInputSlices := make([][]byte, len(manifest.Inputs))
	for g := range manifest.Inputs {
		if bindCount[g] != 1 {
			continue
		}
		sb := firstBind[g]
		st := &stages[sb.stageIdx]
		isPacked := false
		for _, psIdx := range st.packedSurfIdxs {
			if psIdx == sb.bind.dstSurfIdx {
				isPacked = true
				break
			}
		}
		if isPacked {
			continue
		}
		view := st.surfaceViews[sb.bind.dstSurfIdx]
		if view != nil && sb.bind.dstOffset == 0 && sb.bind.dstEnd == len(view) {
			directInputSlices[g] = view[:len(view):len(view)]
		}
	}

	ok = true
	return &PreparedChain{
		tr:                     tr,
		manifest:               manifest,
		caps:                   firstCaps,
		inPlace:                true,
		mode:                   execModeString(true),
		zeroCopyInterStage:     true,
		effReqNonNaN:           assets.effReqNonNaN,
		effReqNeNorm:           assets.effReqNeNorm,
		pool:                   pool,
		stages:                 stages,
		requiredGraphInputSize: requiredGraphInputSize,
		graphOutputs:           graphOutputs,
		directInputSlices:      directInputSlices,
	}, false, nil
}

// ---------------------------------------------------------------------------
// ExternalMockTransport: in-memory ExternalSurfaceTransport wrapper over MockTransport
// (keeps spec-pinned mock.go completely unmodified)
// ---------------------------------------------------------------------------

type mockExtSurface struct {
	buf      []byte
	writable bool
}

// ExternalMockTransport wraps a MockTransport to add CapH16ExternalSurfaces,
// H16SurfaceCreate, H16LoadExternal, and H16ExecSync support for offline tests.
type ExternalMockTransport struct {
	*MockTransport
	CapFlags           uint64
	extSurfaces        map[int32]*mockExtSurface
	openFences         map[int32]bool
	LoadExternalCalls  int
	ExecSyncCalls      int
	SurfaceCreateCalls int
}

// NewExternalMockTransport wraps base with external-surface capabilities.
func NewExternalMockTransport(base *MockTransport, capFlags uint64) *ExternalMockTransport {
	return &ExternalMockTransport{
		MockTransport: base,
		CapFlags:      capFlags,
		extSurfaces:   map[int32]*mockExtSurface{},
		openFences:    map[int32]bool{},
	}
}

func (m *ExternalMockTransport) OpenFencesCount() int      { return len(m.openFences) }
func (m *ExternalMockTransport) OpenExtSurfacesCount() int { return len(m.extSurfaces) }

func (m *ExternalMockTransport) Close(fd int) error {
	delete(m.extSurfaces, int32(fd))
	delete(m.openFences, int32(fd))
	return m.MockTransport.Close(fd)
}

func (m *ExternalMockTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	if ext, ok := m.extSurfaces[int32(fd)]; ok {
		m.mmapCount++
		if m.MmapFailAt > 0 && m.mmapCount == m.MmapFailAt {
			return nil, syscall.ENOMEM
		}
		if offset != 0 || length <= 0 || length > len(ext.buf) {
			return nil, syscall.EINVAL
		}
		if !ext.writable && (prot&syscall.PROT_WRITE) != 0 {
			return nil, syscall.EACCES
		}
		return ext.buf[:length], nil
	}
	return m.MockTransport.Mmap(fd, offset, length, prot, flags)
}

func (m *ExternalMockTransport) GetCapsExt(fd int) (GetCapsExtArgs, error) {
	base, err := m.MockTransport.GetCaps(fd)
	if err != nil {
		return GetCapsExtArgs{}, err
	}
	return GetCapsExtArgs{
		Size:           uint32(unsafe.Sizeof(GetCapsExtArgs{})),
		ABIVersion:     base.ABIVersion,
		ChipFamily:     base.ChipFamily,
		SectionSize:    base.SectionSize,
		BindSize:       base.BindSize,
		ExecIOSize:     base.ExecIOSize,
		H16MaxSurfaces: MaxSurfacesAll,
		H16MaxOutputs:  MaxSurfacesAll - 1,
		CapFlags:       m.CapFlags,
	}, nil
}

func (m *ExternalMockTransport) H16SurfaceCreate(fd int, size uint64, flags uint32) (int32, uint64, error) {
	if _, ok := m.openFDs[fd]; !ok {
		return -1, 0, syscall.EBADF
	}
	if (m.CapFlags & CapH16ExternalSurfaces) == 0 {
		return -1, 0, syscall.EOPNOTSUPP
	}
	if size == 0 || (flags&^(SurfaceFlagCloexec|SurfaceFlagRDWR)) != 0 {
		return -1, 0, syscall.EINVAL
	}
	aligned := uint64(ref.AlignUp(int(size), PageSize16K))
	sfd := int32(m.nextFD)
	m.nextFD++
	m.extSurfaces[sfd] = &mockExtSurface{
		buf:      make([]byte, int(aligned)),
		writable: (flags & SurfaceFlagRDWR) != 0,
	}
	m.SurfaceCreateCalls++
	return sfd, aligned, nil
}

func (m *ExternalMockTransport) H16LoadExternal(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}, externalSurfaceFDs []int32) (H16LoadExtArgs, error) {
	m.LoadCalls++
	m.LoadExternalCalls++
	st, ok := m.openFDs[fd]
	if !ok {
		return H16LoadExtArgs{}, syscall.EBADF
	}
	if (m.CapFlags & CapH16ExternalSurfaces) == 0 {
		return H16LoadExtArgs{}, syscall.EINVAL
	}
	if st.loaded != nil {
		return H16LoadExtArgs{}, syscall.EBUSY
	}
	seen := map[uint32]bool{}
	for _, s := range sections {
		seen[s.Kind] = true
		cp := make([]byte, len(s.Data))
		copy(cp, s.Data)
		m.LoadedSections[s.Kind] = cp
	}
	if len(seen) != 4 {
		return H16LoadExtArgs{}, syscall.EINVAL
	}
	sizes, dirs, err := parseHWXSurfaces(hwx)
	if err != nil {
		return H16LoadExtArgs{}, syscall.EINVAL
	}
	if len(externalSurfaceFDs) != len(sizes) {
		return H16LoadExtArgs{}, syscall.EINVAL
	}
	surfaces := make([][]byte, len(sizes))
	usedExt := map[*mockExtSurface]bool{}
	for i, sz := range sizes {
		efd := externalSurfaceFDs[i]
		if efd == -1 {
			surfaces[i] = make([]byte, ref.AlignUp(int(sz), PageSize16K))
			continue
		}
		ext, ok := m.extSurfaces[efd]
		if !ok {
			return H16LoadExtArgs{}, syscall.EBADF
		}
		if dirs[i] == 2 && !ext.writable {
			return H16LoadExtArgs{}, syscall.EACCES
		}
		if uint64(len(ext.buf)) < sz {
			return H16LoadExtArgs{}, syscall.EINVAL
		}
		if usedExt[ext] {
			return H16LoadExtArgs{}, syscall.EINVAL
		}
		usedExt[ext] = true
		surfaces[i] = ext.buf
	}
	st.loaded = &LoadedProgram{
		SurfaceCount:      len(sizes),
		SurfaceSizes:      sizes,
		SurfaceDirections: dirs,
	}
	st.surfaces = surfaces
	var out H16LoadExtArgs
	out.SectionCount = SectionsCount
	out.SurfaceCount = uint32(len(sizes))
	for i, sz := range sizes {
		out.SurfaceSize[i] = sz
		out.SurfaceDirection[i] = dirs[i]
	}
	return out, nil
}

func (m *ExternalMockTransport) H16ExecSync(fd int, surfaceCount int, inFenceFD int32, outFence bool) (int32, error) {
	if inFenceFD >= 0 && !m.openFences[inFenceFD] {
		return -1, syscall.EINVAL
	}
	m.ExecSyncCalls++
	if err := m.MockTransport.H16Exec(fd, nil, surfaceCount, true); err != nil {
		return -1, err
	}
	if !outFence {
		return -1, nil
	}
	ffd := int32(m.nextFD)
	m.nextFD++
	m.openFences[ffd] = true
	return ffd, nil
}

// WaitFence returns at once for open fences: mock H16ExecSync completes every job before it returns.
func (m *ExternalMockTransport) WaitFence(fenceFD int32) error {
	if !m.openFences[fenceFD] {
		return syscall.EBADF
	}
	return nil
}
