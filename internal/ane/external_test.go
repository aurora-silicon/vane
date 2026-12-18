package ane

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"unsafe"

	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/ref"
)

func TestExternalSurfaceUapiLayoutAndIoctls(t *testing.T) {
	if got := unsafe.Sizeof(GetCapsExtArgs{}); got != 48 {
		t.Fatalf("sizeof(GetCapsExtArgs) = %d, want 48", got)
	}
	if got := unsafe.Sizeof(H16LoadExtArgs{}); got != 248 {
		t.Fatalf("sizeof(H16LoadExtArgs) = %d, want 248", got)
	}
	if got := unsafe.Sizeof(H16ExecSyncArgs{}); got != 32 {
		t.Fatalf("sizeof(H16ExecSyncArgs) = %d, want 32", got)
	}
	if got := unsafe.Sizeof(H16SurfaceCreateArgs{}); got != 16 {
		t.Fatalf("sizeof(H16SurfaceCreateArgs) = %d, want 16", got)
	}

	wantGetCapsExt := uintptr((3 << 30) | (48 << 16) | (0x64 << 8) | (0x40 + 0x00))
	wantLoadExt := uintptr((3 << 30) | (248 << 16) | (0x64 << 8) | (0x40 + 0x07))
	wantExecSync := uintptr((3 << 30) | (32 << 16) | (0x64 << 8) | (0x40 + 0x0a))
	wantSurfCreate := uintptr((3 << 30) | (16 << 16) | (0x64 << 8) | (0x40 + 0x0c))

	if IoctlGetCapsExt != wantGetCapsExt {
		t.Fatalf("IoctlGetCapsExt = 0x%x, want 0x%x", IoctlGetCapsExt, wantGetCapsExt)
	}
	if IoctlH16LoadExt != wantLoadExt {
		t.Fatalf("IoctlH16LoadExt = 0x%x, want 0x%x", IoctlH16LoadExt, wantLoadExt)
	}
	if IoctlH16ExecSync != wantExecSync {
		t.Fatalf("IoctlH16ExecSync = 0x%x, want 0x%x", IoctlH16ExecSync, wantExecSync)
	}
	if IoctlH16SurfaceCreate != wantSurfCreate {
		t.Fatalf("IoctlH16SurfaceCreate = 0x%x, want 0x%x", IoctlH16SurfaceCreate, wantSurfCreate)
	}
}

func TestExternalSurfacePingPongAndExecSync(t *testing.T) {
	dir := t.TempDir()
	const surfBytes = 128

	// Stage A increments every byte by 1; Stage B increments every byte by 2.
	callIdx := 0
	baseTr := NewMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {
			ABIVersion: ABIV3,
			ChipFamily: ChipH17,
		},
	}, func(inputs [][]byte, _ int) []byte {
		callIdx++
		out := make([]byte, surfBytes)
		delta := byte(1)
		if callIdx%2 == 0 {
			delta = 2
		}
		for i := 0; i < surfBytes; i++ {
			out[i] = inputs[0][i] + delta
		}
		return out
	})
	tr := NewExternalMockTransport(baseTr, CapH16ExternalSurfaces)

	ok, devPath, err := ProbeExternalSurfaces(tr, "", ChipH17)
	if err != nil || !ok || devPath != "/dev/accel/accel0" {
		t.Fatalf("ProbeExternalSurfaces = (%v, %q, %v), want (true, /dev/accel/accel0, nil)", ok, devPath, err)
	}

	writeChain := func(sub string) *ChainManifest {
		cdir := filepath.Join(dir, sub)
		if err := os.MkdirAll(cdir, 0o755); err != nil {
			t.Fatal(err)
		}
		hwx := buildSyntheticHWX(ChipH17, []syntheticSurface{
			{dir: 1, size: surfBytes},
			{dir: 2, size: surfBytes},
		})
		if err := os.WriteFile(filepath.Join(cdir, "program.hwx"), hwx, 0o644); err != nil {
			t.Fatal(err)
		}
		cm := ChainManifest{
			Version:      ChainManifestVersionV2,
			Kind:         ChainKindDAG,
			Verification: ChainVerificationSemantic,
			Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
			Stages: []ChainStageSpec{{
				Name:   "stage_0",
				HWX:    "program.hwx",
				Inputs: []ChainStageInputSource{{From: "input", Index: 0}},
			}},
			Outputs: []ChainOutputSpec{{Name: "y", Stage: "stage_0", Output: 0}},
		}
		raw, _ := json.Marshal(cm)
		if err := os.WriteFile(filepath.Join(cdir, "chain.json"), raw, 0o644); err != nil {
			t.Fatal(err)
		}
		loaded, err := LoadChainManifest(filepath.Join(cdir, "chain.json"))
		if err != nil {
			t.Fatal(err)
		}
		return loaded
	}

	cmA := writeChain("stage_a")
	cmB := writeChain("stage_b")

	midSurf, err := AllocateExternalSurface(tr, devPath, ChipH17, surfBytes, true, false)
	if err != nil {
		t.Fatalf("AllocateExternalSurface(mid): %v", err)
	}
	outSurf, err := AllocateExternalSurface(tr, devPath, ChipH17, surfBytes, true, true)
	if err != nil {
		_ = midSurf.Close()
		t.Fatalf("AllocateExternalSurface(out): %v", err)
	}

	midFD := midSurf.FD
	outFD := outSurf.FD
	pcA, err := PrepareChainExternal(tr, cmA, ChainPrepareOptions{
		Device:  devPath,
		InPlace: true,
	}, &ExternalSurfaceBindings{Stage0Output: &midFD})
	if err != nil {
		t.Fatalf("PrepareChainExternal(A): %v", err)
	}
	pcB, err := PrepareChainExternal(tr, cmB, ChainPrepareOptions{
		Device:  devPath,
		InPlace: true,
	}, &ExternalSurfaceBindings{
		Stage0Inputs: map[int]int32{0: midFD},
		Stage0Output: &outFD,
	})
	if err != nil {
		_ = pcA.Close()
		t.Fatalf("PrepareChain(B): %v", err)
	}

	inA, ok := pcA.InputSlice(0)
	if !ok || len(inA) != surfBytes {
		t.Fatalf("pcA.InputSlice(0) unavailable")
	}
	for i := range inA {
		inA[i] = byte(i)
	}

	f0, err := pcA.ExecSync(-1, true)
	if err != nil || f0 < 0 {
		t.Fatalf("pcA.ExecSync: f0=%d err=%v", f0, err)
	}
	f1, err := pcB.ExecSync(f0, false)
	_ = tr.Close(int(f0))
	if err != nil || f1 != -1 {
		t.Fatalf("pcB.ExecSync: f1=%d err=%v", f1, err)
	}

	want := make([]byte, surfBytes)
	for i := range want {
		want[i] = byte(i) + 3
	}
	if !bytes.Equal(outSurf.Bytes(), want) {
		t.Fatalf("outSurf mismatch: got[0..4]=%v want[0..4]=%v", outSurf.Bytes()[:4], want[:4])
	}

	if err := pcB.Close(); err != nil {
		t.Fatal(err)
	}
	if err := pcA.Close(); err != nil {
		t.Fatal(err)
	}
	if err := outSurf.Close(); err != nil {
		t.Fatal(err)
	}
	if err := midSurf.Close(); err != nil {
		t.Fatal(err)
	}
	if tr.OpenFencesCount() != 0 {
		t.Fatalf("leaked fences: %d", tr.OpenFencesCount())
	}
	if tr.OpenExtSurfacesCount() != 0 {
		t.Fatalf("leaked external surfaces: %d", tr.OpenExtSurfacesCount())
	}
	if tr.LoadExternalCalls != 2 || tr.ExecSyncCalls != 2 {
		t.Fatalf("unexpected call counts: loadExt=%d execSync=%d", tr.LoadExternalCalls, tr.ExecSyncCalls)
	}
}

// buildRealisticHWX builds an HWX binary matching Vane/Hwx.lean's exact layout:
// __FVMLIB sections are named "__const" (inputs) / "__data" (outputs), LC_BUF_REF
// binds each section VM address to its shortName, tensor descriptors carry the exact
// logical span, and on ChipH16 both segment vmsize and section sectSize are 16 KiB-aligned.
func buildRealisticHWX(chip uint32, surfaces []syntheticSurface) []byte {
	var subtype uint32
	switch chip {
	case ChipH16:
		subtype = 7
	case ChipH17:
		subtype = 9
	default:
		panic(fmt.Sprintf("unsupported chip %d", chip))
	}

	taskWords := 9 + 2*len(surfaces)
	textBytes := make([]byte, PrologueFrameBytes+4*taskWords)
	binary.LittleEndian.PutUint32(textBytes[PrologueFrameBytes:], uint32(taskWords)<<16)
	recOff := PrologueFrameBytes + 4*9
	for k := range surfaces {
		hdr := (uint32(1) << 29) | (uint32(k) << 23)
		binary.LittleEndian.PutUint32(textBytes[recOff:], hdr)
		binary.LittleEndian.PutUint32(textBytes[recOff+4:], 0)
		recOff += 8
	}

	var cmds bytes.Buffer
	ncmds := uint32(0)

	const (
		textSegSize    = 72 + 80
		fvmlibSegSize  = 72 + 80
		bufRefSize     = 32
		tensorDescSize = 0x90
	)
	progDescSize := 0x10 * (len(surfaces) + 2)
	sizeofcmds := textSegSize + len(surfaces)*(fvmlibSegSize+bufRefSize+tensorDescSize) + progDescSize
	textFileOff := uint32(32 + sizeofcmds)

	{
		seg := make([]byte, textSegSize)
		binary.LittleEndian.PutUint32(seg[0:], 0x19)
		binary.LittleEndian.PutUint32(seg[4:], textSegSize)
		copy(seg[8:24], "__TEXT")
		binary.LittleEndian.PutUint32(seg[0x40:], 1)
		sec := seg[72:]
		copy(sec[0:16], "__text")
		binary.LittleEndian.PutUint64(sec[0x20:], 0x10000)
		binary.LittleEndian.PutUint64(sec[0x28:], uint64(len(textBytes)))
		binary.LittleEndian.PutUint32(sec[0x30:], textFileOff)
		cmds.Write(seg)
		ncmds++
	}

	vmCursor := uint64(0x200000)
	vmBases := make([]uint64, len(surfaces))
	for k, sf := range surfaces {
		allocSize := uint64(ref.AlignUp(int(sf.size), PageSize16K))
		sectSize := sf.size
		if chip == ChipH16 {
			// H16 real HWX aligns both segment vmsize AND section sectSize to 16 KiB.
			sectSize = allocSize
		}
		sectName := "__const"
		if sf.dir == 2 {
			sectName = "__data"
		}
		shortName := fmt.Sprintf("t%d", k)
		vmBase := vmCursor
		vmBases[k] = vmBase
		vmCursor += allocSize

		seg := make([]byte, fvmlibSegSize)
		binary.LittleEndian.PutUint32(seg[0:], 0x19)
		binary.LittleEndian.PutUint32(seg[4:], fvmlibSegSize)
		copy(seg[8:24], "__FVMLIB")
		binary.LittleEndian.PutUint64(seg[0x18:], vmBase)
		binary.LittleEndian.PutUint64(seg[0x20:], allocSize)
		binary.LittleEndian.PutUint32(seg[0x3c:], sf.dir)
		binary.LittleEndian.PutUint32(seg[0x40:], 1)
		sec := seg[72:]
		copy(sec[0:16], sectName)
		copy(sec[16:32], "__FVMLIB")
		binary.LittleEndian.PutUint64(sec[0x20:], vmBase)
		binary.LittleEndian.PutUint64(sec[0x28:], sectSize)
		cmds.Write(seg)
		ncmds++

		refCmd := make([]byte, bufRefSize)
		binary.LittleEndian.PutUint32(refCmd[0:], 0x40)
		binary.LittleEndian.PutUint32(refCmd[4:], bufRefSize)
		binary.LittleEndian.PutUint64(refCmd[8:], 0x18)
		binary.LittleEndian.PutUint64(refCmd[0x10:], vmBase)
		copy(refCmd[0x18:0x20], shortName)
		cmds.Write(refCmd)
		ncmds++

		td := make([]byte, tensorDescSize)
		binary.LittleEndian.PutUint32(td[0:], 4)
		binary.LittleEndian.PutUint32(td[4:], tensorDescSize)
		binary.LittleEndian.PutUint32(td[8:], 3)
		binary.LittleEndian.PutUint32(td[0x14:], sf.dir)
		binary.LittleEndian.PutUint32(td[0x28:], 1)
		binary.LittleEndian.PutUint64(td[0x50:], sf.size)
		binary.LittleEndian.PutUint32(td[0x7c:], 0x80)
		copy(td[0x80:0x90], shortName)
		cmds.Write(td)
		ncmds++
	}

	{
		pd := make([]byte, progDescSize)
		binary.LittleEndian.PutUint32(pd[0:], 4)
		binary.LittleEndian.PutUint32(pd[4:], uint32(progDescSize))
		binary.LittleEndian.PutUint32(pd[8:], 4)
		for k, vmBase := range vmBases {
			binary.LittleEndian.PutUint64(pd[0x10*(k+1):], vmBase)
		}
		cmds.Write(pd)
		ncmds++
	}

	hdr := make([]byte, 32)
	binary.LittleEndian.PutUint32(hdr[0x00:], 0xbeefface)
	binary.LittleEndian.PutUint32(hdr[0x04:], 0x80)
	binary.LittleEndian.PutUint32(hdr[0x08:], subtype)
	binary.LittleEndian.PutUint32(hdr[0x0c:], 2)
	binary.LittleEndian.PutUint32(hdr[0x10:], ncmds)
	binary.LittleEndian.PutUint32(hdr[0x14:], uint32(cmds.Len()))
	binary.LittleEndian.PutUint32(hdr[0x18:], 0x200000)
	binary.LittleEndian.PutUint32(hdr[0x1c:], 0)

	var out bytes.Buffer
	out.Write(hdr)
	out.Write(cmds.Bytes())
	out.Write(textBytes)
	return out.Bytes()
}

// trackingExtMock wraps ExternalMockTransport to verify per-stage execution, strict
// LIFO teardown (mmaps unmapped before stage fds closed before external surfaces closed),
// and fault injection without mutating MockTransport.
type trackingExtMock struct {
	*ExternalMockTransport
	stageCompute         func(stageIdx int, inputs [][]byte, stageCall int) []byte
	fdToStage            map[int]int
	stageFDs             map[int]bool
	stageCalls           map[int]int
	nextStageIdx         int
	activeMmaps          map[uintptr]int
	closedBeforeUnmap    int
	extClosedBeforeStage int
	surfaceCreateAttempt int
	surfaceCreateFailAt  int
	surfaceCreateErr     error
	loadExtAttempt       int
	loadExtFailAt        int
	loadExtErr           error
	execSyncAttempt      int
	execSyncFailAt       int
	execSyncErr          error
}

func newTrackingExtMock(chip uint32, capFlags uint64, fn func(stageIdx int, inputs [][]byte, stageCall int) []byte) *trackingExtMock {
	base := NewMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {
			ABIVersion:  ABIV3,
			ChipFamily:  chip,
			SectionSize: 16 << 20,
			BindSize:    64 << 20,
			ExecIOSize:  64 << 20,
		},
	}, nil)
	return &trackingExtMock{
		ExternalMockTransport: NewExternalMockTransport(base, capFlags),
		stageCompute:          fn,
		fdToStage:             map[int]int{},
		stageFDs:              map[int]bool{},
		stageCalls:            map[int]int{},
		activeMmaps:           map[uintptr]int{},
	}
}

func (m *trackingExtMock) H16SurfaceCreate(fd int, size uint64, flags uint32) (int32, uint64, error) {
	m.surfaceCreateAttempt++
	if m.surfaceCreateFailAt > 0 && m.surfaceCreateAttempt == m.surfaceCreateFailAt {
		err := m.surfaceCreateErr
		if err == nil {
			err = syscall.ENOMEM
		}
		return -1, 0, err
	}
	return m.ExternalMockTransport.H16SurfaceCreate(fd, size, flags)
}

func (m *trackingExtMock) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (H16LoadArgs, error) {
	args, err := m.ExternalMockTransport.H16Load(fd, hwx, sections)
	if err == nil {
		m.fdToStage[fd] = m.nextStageIdx
		m.stageFDs[fd] = true
		m.nextStageIdx++
	}
	return args, err
}

func (m *trackingExtMock) H16LoadExternal(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}, externalSurfaceFDs []int32) (H16LoadExtArgs, error) {
	m.loadExtAttempt++
	if m.loadExtFailAt > 0 && m.loadExtAttempt == m.loadExtFailAt {
		err := m.loadExtErr
		if err == nil {
			err = syscall.ENOMEM
		}
		return H16LoadExtArgs{}, err
	}
	args, err := m.ExternalMockTransport.H16LoadExternal(fd, hwx, sections, externalSurfaceFDs)
	if err == nil {
		m.fdToStage[fd] = m.nextStageIdx
		m.stageFDs[fd] = true
		m.nextStageIdx++
	}
	return args, err
}

func (m *trackingExtMock) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	b, err := m.ExternalMockTransport.Mmap(fd, offset, length, prot, flags)
	if err == nil && len(b) > 0 {
		m.activeMmaps[uintptr(unsafe.Pointer(&b[0]))] = fd
	}
	return b, err
}

func (m *trackingExtMock) Munmap(b []byte) error {
	if len(b) > 0 {
		delete(m.activeMmaps, uintptr(unsafe.Pointer(&b[0])))
	}
	return m.ExternalMockTransport.Munmap(b)
}

func (m *trackingExtMock) Close(fd int) error {
	for _, mappedFD := range m.activeMmaps {
		if mappedFD == fd {
			m.closedBeforeUnmap++
		}
	}
	if _, isExt := m.extSurfaces[int32(fd)]; isExt && len(m.stageFDs) > 0 {
		m.extClosedBeforeStage++
	}
	delete(m.stageFDs, fd)
	return m.ExternalMockTransport.Close(fd)
}

func (m *trackingExtMock) bindStageCompute(fd int) error {
	stIdx, ok := m.fdToStage[fd]
	if !ok {
		return syscall.EINVAL
	}
	m.stageCalls[stIdx]++
	call := m.stageCalls[stIdx]
	if m.stageCompute != nil {
		m.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
			return m.stageCompute(stIdx, inputs, call)
		}
	}
	return nil
}

func (m *trackingExtMock) H16Exec(fd int, bufs [][]byte, surfaceCount int, inPlace bool) error {
	if err := m.bindStageCompute(fd); err != nil {
		return err
	}
	return m.ExternalMockTransport.H16Exec(fd, bufs, surfaceCount, inPlace)
}

func (m *trackingExtMock) H16ExecSync(fd int, surfaceCount int, inFenceFD int32, outFence bool) (int32, error) {
	m.execSyncAttempt++
	if m.execSyncFailAt > 0 && m.execSyncAttempt == m.execSyncFailAt {
		err := m.execSyncErr
		if err == nil {
			err = syscall.EIO
		}
		return -1, err
	}
	if err := m.bindStageCompute(fd); err != nil {
		return -1, err
	}
	return m.ExternalMockTransport.H16ExecSync(fd, surfaceCount, inFenceFD, outFence)
}

func assertNoExtLeaks(t *testing.T, m *trackingExtMock) {
	t.Helper()
	if len(m.openFDs) != 0 {
		t.Fatalf("leaked accel fds: %d", len(m.openFDs))
	}
	if len(m.activeMmaps) != 0 {
		t.Fatalf("leaked active mmaps: %d", len(m.activeMmaps))
	}
	if m.OpenExtSurfacesCount() != 0 {
		t.Fatalf("leaked external surfaces: %d", m.OpenExtSurfacesCount())
	}
	if m.OpenFencesCount() != 0 {
		t.Fatalf("leaked sync_file fences: %d", m.OpenFencesCount())
	}
	if m.closedBeforeUnmap != 0 {
		t.Fatalf("closed fd before munmap %d times", m.closedBeforeUnmap)
	}
	if m.extClosedBeforeStage != 0 {
		t.Fatalf("closed external surface before stage fd %d times", m.extClosedBeforeStage)
	}
}

// asyncFenceExtMock models the real H16_EXEC_SYNC contract: a submission that asks
// for an out-fence returns at once and its job stays queued until something waits on
// it (a later blocking submission or WaitFence). Closing a fence fd does not cancel or
// complete the job, so stages still queued when Step returns would keep writing the
// chain's surfaces after the caller regained them.
type asyncFenceExtMock struct {
	*trackingExtMock
	pending []asyncExecJob
	// strayFenceOnBlocking returns an open fence from a blocking submission.
	strayFenceOnBlocking bool
	// dropOutFenceAt queues the job of that attempt but returns out_fence_fd -1.
	dropOutFenceAt int
}

type asyncExecJob struct {
	fence        int32
	fd           int
	surfaceCount int
}

func (m *asyncFenceExtMock) runJob(j asyncExecJob) error {
	if err := m.bindStageCompute(j.fd); err != nil {
		return err
	}
	_, err := m.ExternalMockTransport.H16ExecSync(j.fd, j.surfaceCount, -1, false)
	return err
}

// drainThrough completes queued jobs in submission order up to and including the job
// that owns fence (or every job when fence < 0).
func (m *asyncFenceExtMock) drainThrough(fence int32) error {
	for len(m.pending) > 0 {
		j := m.pending[0]
		m.pending = m.pending[1:]
		if err := m.runJob(j); err != nil {
			return err
		}
		if fence >= 0 && j.fence == fence {
			return nil
		}
	}
	return nil
}

func (m *asyncFenceExtMock) H16ExecSync(fd int, surfaceCount int, inFenceFD int32, outFence bool) (int32, error) {
	m.execSyncAttempt++
	if m.execSyncFailAt > 0 && m.execSyncAttempt == m.execSyncFailAt {
		err := m.execSyncErr
		if err == nil {
			err = syscall.EIO
		}
		return -1, err
	}
	if inFenceFD >= 0 && !m.openFences[inFenceFD] {
		return -1, syscall.EINVAL
	}
	if !outFence {
		if err := m.drainThrough(-1); err != nil {
			return -1, err
		}
		if err := m.runJob(asyncExecJob{fd: fd, surfaceCount: surfaceCount}); err != nil {
			return -1, err
		}
		if !m.strayFenceOnBlocking {
			return -1, nil
		}
		ffd := int32(m.nextFD)
		m.nextFD++
		m.openFences[ffd] = true
		return ffd, nil
	}
	ffd := int32(m.nextFD)
	m.nextFD++
	m.pending = append(m.pending, asyncExecJob{fence: ffd, fd: fd, surfaceCount: surfaceCount})
	if m.dropOutFenceAt > 0 && m.execSyncAttempt == m.dropOutFenceAt {
		return -1, nil
	}
	m.openFences[ffd] = true
	return ffd, nil
}

func (m *asyncFenceExtMock) WaitFence(fenceFD int32) error {
	if !m.openFences[fenceFD] {
		return syscall.EBADF
	}
	return m.drainThrough(fenceFD)
}

func TestParseHWXSurfaceLayoutsH16AndH17(t *testing.T) {
	for _, chip := range []uint32{ChipH16, ChipH17} {
		hwx := buildRealisticHWX(chip, []syntheticSurface{
			{dir: 1, size: 128},
			{dir: 1, size: 256},
			{dir: 2, size: 192},
		})
		layouts, err := parseHWXSurfaceLayouts(hwx)
		if err != nil {
			t.Fatalf("chip H%d parseHWXSurfaceLayouts: %v", chip, err)
		}
		if len(layouts) != 3 {
			t.Fatalf("chip H%d len(layouts)=%d, want 3", chip, len(layouts))
		}
		wantLogical := []uint64{128, 256, 192}
		wantDirs := []uint32{1, 1, 2}
		for i := range layouts {
			if layouts[i].direction != wantDirs[i] {
				t.Fatalf("chip H%d surf[%d] dir=%d, want %d", chip, i, layouts[i].direction, wantDirs[i])
			}
			if layouts[i].logicalSize != wantLogical[i] {
				t.Fatalf("chip H%d surf[%d] logicalSize=%d, want %d", chip, i, layouts[i].logicalSize, wantLogical[i])
			}
			if layouts[i].allocSize != PageSize16K {
				t.Fatalf("chip H%d surf[%d] allocSize=%d, want %d", chip, i, layouts[i].allocSize, PageSize16K)
			}
		}
	}

	// If VANE_BIN is available, also verify real vane-compiled H16 and H17 HWX containers.
	vaneBin := os.Getenv("VANE_BIN")
	if vaneBin == "" {
		return
	}
	modelPath := filepath.Join("..", "..", "tests", "models", "relu_fp16.onnx")
	if _, err := os.Stat(modelPath); err != nil {
		return
	}
	for _, tc := range []struct {
		target string
		chip   uint32
	}{
		{"h16", ChipH16},
		{"h17", ChipH17},
	} {
		outDir := filepath.Join(t.TempDir(), tc.target)
		cmd := exec.Command(vaneBin, "compile-onnx", "--target", tc.target, "--model", modelPath, "--out-dir", outDir)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("vane compile-onnx (%s) failed: %v\n%s", tc.target, err, string(out))
		}
		hwxBytes, err := os.ReadFile(filepath.Join(outDir, "program.hwx"))
		if err != nil {
			t.Fatalf("read compiled %s hwx: %v", tc.target, err)
		}
		layouts, err := parseHWXSurfaceLayouts(hwxBytes)
		if err != nil {
			t.Fatalf("parseHWXSurfaceLayouts(real %s hwx): %v", tc.target, err)
		}
		wantSizes, wantDirs, err := parseHWXSurfaces(hwxBytes)
		if err != nil {
			t.Fatalf("parseHWXSurfaces(real %s hwx): %v", tc.target, err)
		}
		if len(layouts) != len(wantSizes) {
			t.Fatalf("real %s surface count=%d, want %d", tc.target, len(layouts), len(wantSizes))
		}
		for i := range layouts {
			if layouts[i].direction != wantDirs[i] || layouts[i].logicalSize != wantSizes[i] {
				t.Fatalf("real %s surf[%d] got (dir=%d, logical=%d), want (%d, %d)",
					tc.target, i, layouts[i].direction, layouts[i].logicalSize, wantDirs[i], wantSizes[i])
			}
			if layouts[i].allocSize < layouts[i].logicalSize || layouts[i].allocSize%PageSize16K != 0 {
				t.Fatalf("real %s surf[%d] invalid allocSize=%d for logical=%d",
					tc.target, i, layouts[i].allocSize, layouts[i].logicalSize)
			}
		}
	}
}

func TestMultiStageZeroCopyLinearChainParityAndPoolReuse(t *testing.T) {
	for _, chip := range []uint32{ChipH16, ChipH17} {
		t.Run(fmt.Sprintf("H%d", chip), func(t *testing.T) {
			const numStages = 6
			const surfBytes = 128
			dir := t.TempDir()

			stages := make([]ChainStageSpec, numStages)
			for i := 0; i < numStages; i++ {
				rel := fmt.Sprintf("s%d/program.hwx", i)
				// Alternate surface direction ordering across stages to verify order-independence.
				surfs := []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}
				if i%2 == 1 {
					surfs = []syntheticSurface{{dir: 2, size: surfBytes}, {dir: 1, size: surfBytes}}
				}
				writeStageFile(t, dir, rel, buildRealisticHWX(chip, surfs))
				var inp ChainStageInputSource
				if i == 0 {
					inp = ChainStageInputSource{From: "input", Index: 0}
				} else {
					inp = ChainStageInputSource{From: "stage", Stage: fmt.Sprintf("s%d", i-1), Output: 0}
				}
				stages[i] = ChainStageSpec{
					Name:   fmt.Sprintf("s%d", i),
					HWX:    rel,
					Inputs: []ChainStageInputSource{inp},
				}
			}
			manifest := &ChainManifest{
				Version:      ChainManifestVersionV2,
				Kind:         ChainKindDAG,
				Verification: ChainVerificationSemantic,
				Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
				Stages:       stages,
				Outputs:      []ChainOutputSpec{{Name: "y", Stage: fmt.Sprintf("s%d", numStages-1), Output: 0}},
				BaseDir:      dir,
			}

			compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
				out := make([]byte, surfBytes)
				for k := 0; k < surfBytes; k += 2 {
					v := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][k:]))
					u := fp16.FromFloat32(v + float32(stageIdx+1)*0.25)
					binary.LittleEndian.PutUint16(out[k:], u)
				}
				return out
			}

			inPrimary := make([]byte, surfBytes)
			inAlt := make([]byte, surfBytes)
			for k := 0; k < surfBytes; k += 2 {
				binary.LittleEndian.PutUint16(inPrimary[k:], fp16.FromFloat32(float32(k/2)*0.5))
				binary.LittleEndian.PutUint16(inAlt[k:], fp16.FromFloat32(float32(k/2)*0.25+1.0))
			}

			// Baseline: CapFlags = 0 (CPU in-place copy between stages).
			trBase := newTrackingExtMock(chip, 0, compute)
			baseOuts, baseRep, err := ExecuteChain(trBase, manifest, [][]byte{inPrimary}, ChainExecOptions{
				Runs:      2,
				InPlace:   true,
				AltInputs: [][]byte{inAlt},
			})
			if err != nil {
				t.Fatalf("baseline ExecuteChain: %v", err)
			}
			if baseRep.ExternalSurfaces {
				t.Fatalf("expected ExternalSurfaces=false when CapFlags=0")
			}
			assertNoExtLeaks(t, trBase)

			// Zero-copy: CapFlags = CapH16ExternalSurfaces.
			trExt := newTrackingExtMock(chip, CapH16ExternalSurfaces, compute)
			zeroULP := 0
			extOuts, extRep, err := ExecuteChain(trExt, manifest, [][]byte{inPrimary}, ChainExecOptions{
				Runs:      2,
				Warmup:    1,
				InPlace:   true,
				AltInputs: [][]byte{inAlt},
				Expected:  [][]byte{baseOuts[0]},
				MaxULP:    &zeroULP,
			})
			if err != nil {
				t.Fatalf("zero-copy ExecuteChain: %v", err)
			}
			if !extRep.ExternalSurfaces {
				t.Fatalf("expected ChainReport.ExternalSurfaces=true")
			}
			if !bytes.Equal(extOuts[0], baseOuts[0]) {
				t.Fatalf("zero-copy output mismatch vs baseline")
			}
			if extRep.Outputs[0].Comparison == nil || !extRep.Outputs[0].Comparison.Passed || extRep.Outputs[0].Comparison.MaxULPErr != 0 {
				t.Fatalf("expected 0-ULP comparison pass, got %+v", extRep.Outputs[0].Comparison)
			}
			if extRep.Outputs[0].AltOutputSHA256 != baseRep.Outputs[0].AltOutputSHA256 {
				t.Fatalf("alt-input sha256 mismatch: got %s, want %s", extRep.Outputs[0].AltOutputSHA256, baseRep.Outputs[0].AltOutputSHA256)
			}
			// 6-stage linear chain needs only 2 ping-pong shared dma-bufs!
			if trExt.SurfaceCreateCalls != 2 {
				t.Fatalf("SurfaceCreateCalls=%d, want 2 (interval-colored ping-pong pool)", trExt.SurfaceCreateCalls)
			}
			if trExt.LoadExternalCalls != numStages {
				t.Fatalf("LoadExternalCalls=%d, want %d", trExt.LoadExternalCalls, numStages)
			}
			// 3 total runs (1 warmup + 2 timed) * 6 stages = 18 H16_EXEC_SYNC calls.
			if trExt.ExecSyncCalls != 3*numStages {
				t.Fatalf("ExecSyncCalls=%d, want %d", trExt.ExecSyncCalls, 3*numStages)
			}
			assertNoExtLeaks(t, trExt)

			// Verify PreparedChain Step + StepInto + ZeroCopyInterStage directly.
			trPC := newTrackingExtMock(chip, CapH16ExternalSurfaces, compute)
			pc, err := PrepareChain(trPC, manifest, ChainPrepareOptions{InPlace: true})
			if err != nil {
				t.Fatalf("PrepareChain: %v", err)
			}
			if !pc.ZeroCopyInterStage() {
				_ = pc.Close()
				t.Fatalf("expected pc.ZeroCopyInterStage()=true")
			}
			stepOut, timings, err := pc.Step([][]byte{inPrimary})
			if err != nil {
				_ = pc.Close()
				t.Fatalf("pc.Step: %v", err)
			}
			if len(timings) != numStages || !bytes.Equal(stepOut[0], baseOuts[0]) {
				_ = pc.Close()
				t.Fatalf("pc.Step mismatch: len(timings)=%d", len(timings))
			}
			intoBuf := make([]byte, surfBytes)
			if _, err := pc.StepInto([][]byte{inAlt}, [][]byte{intoBuf}); err != nil {
				_ = pc.Close()
				t.Fatalf("pc.StepInto: %v", err)
			}
			if err := pc.Close(); err != nil {
				t.Fatalf("pc.Close: %v", err)
			}
			assertNoExtLeaks(t, trPC)
		})
	}
}

func TestMultiStageZeroCopyDiamondAndResidualPoolReuse(t *testing.T) {
	const surfBytes = 128
	dir := t.TempDir()

	// 6-stage residual + diamond DAG:
	//   s0(x) -> s1(s0), s2(s0)
	//   s3(s1, s2) -> diamond join
	//   s4(s3, s0) -> residual skip from s0
	//   s5(s4)     -> final output
	writeStageFile(t, dir, "s0.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s1.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s2.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s3.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s4.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s5.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
			{Name: "s2", HWX: "s2.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
			{Name: "s3", HWX: "s3.hwx", Inputs: []ChainStageInputSource{
				{From: "stage", Stage: "s1", Output: 0},
				{From: "stage", Stage: "s2", Output: 0},
			}},
			{Name: "s4", HWX: "s4.hwx", Inputs: []ChainStageInputSource{
				{From: "stage", Stage: "s3", Output: 0},
				{From: "stage", Stage: "s0", Output: 0},
			}},
			{Name: "s5", HWX: "s5.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s4", Output: 0}}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s5", Output: 0}},
		BaseDir: dir,
	}

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		out := make([]byte, surfBytes)
		switch stageIdx {
		case 0:
			for i := range out {
				out[i] = inputs[0][i] + 1
			}
		case 1:
			for i := range out {
				out[i] = inputs[0][i] + 2
			}
		case 2:
			for i := range out {
				out[i] = inputs[0][i] + 5
			}
		case 3, 4:
			for i := range out {
				out[i] = inputs[0][i] + inputs[1][i]
			}
		case 5:
			for i := range out {
				out[i] = inputs[0][i] ^ 0x33
			}
		}
		return out
	}

	in := make([]byte, surfBytes)
	for i := range in {
		in[i] = byte(i)
	}

	trBase := newTrackingExtMock(ChipH17, 0, compute)
	wantOuts, _, err := ExecuteChain(trBase, manifest, [][]byte{in}, ChainExecOptions{Runs: 1, InPlace: true})
	if err != nil {
		t.Fatalf("baseline diamond/residual: %v", err)
	}
	assertNoExtLeaks(t, trBase)

	trExt := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
	gotOuts, rep, err := ExecuteChain(trExt, manifest, [][]byte{in}, ChainExecOptions{Runs: 2, InPlace: true})
	if err != nil {
		t.Fatalf("zero-copy diamond/residual: %v", err)
	}
	if !rep.ExternalSurfaces || !bytes.Equal(gotOuts[0], wantOuts[0]) {
		t.Fatalf("diamond/residual parity mismatch: ext=%v", rep.ExternalSurfaces)
	}
	// 5 producer outputs (s0..s4), max live simultaneously is 4 (at s3: s0, s1, s2, s3),
	// so s4 reuses s1's color -> strictly fewer than 5 surfaces!
	if trExt.SurfaceCreateCalls != 4 {
		t.Fatalf("SurfaceCreateCalls=%d, want 4 (< 5 producers via interval coloring)", trExt.SurfaceCreateCalls)
	}
	if trExt.ExecSyncCalls != 12 {
		t.Fatalf("ExecSyncCalls=%d, want 12", trExt.ExecSyncCalls)
	}
	assertNoExtLeaks(t, trExt)
}

func TestMultiStageZeroCopySelfEdgeNoAliasing(t *testing.T) {
	const surfBytes = 128
	dir := t.TempDir()

	// s0(x) -> s1(s0, s0) [self-edge Add(x, x)] -> s2(s1)
	writeStageFile(t, dir, "s0.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s1.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s2.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{
				{From: "stage", Stage: "s0", Output: 0},
				{From: "stage", Stage: "s0", Output: 0},
			}},
			{Name: "s2", HWX: "s2.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s1", Output: 0}}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s2", Output: 0}},
		BaseDir: dir,
	}

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		out := make([]byte, surfBytes)
		switch stageIdx {
		case 0:
			for i := range out {
				out[i] = inputs[0][i] + 3
			}
		case 1:
			for i := range out {
				out[i] = inputs[0][i] + inputs[1][i]
			}
		case 2:
			for i := range out {
				out[i] = inputs[0][i] + 7
			}
		}
		return out
	}

	in := make([]byte, surfBytes)
	for i := range in {
		in[i] = byte(i + 1)
	}

	trBase := newTrackingExtMock(ChipH17, 0, compute)
	wantOuts, _, err := ExecuteChain(trBase, manifest, [][]byte{in}, ChainExecOptions{Runs: 1, InPlace: true})
	if err != nil {
		t.Fatalf("baseline self-edge: %v", err)
	}
	assertNoExtLeaks(t, trBase)

	trExt := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
	gotOuts, rep, err := ExecuteChain(trExt, manifest, [][]byte{in}, ChainExecOptions{Runs: 2, InPlace: true})
	if err != nil {
		t.Fatalf("zero-copy self-edge (no-aliasing fallback): %v", err)
	}
	if !rep.ExternalSurfaces || !bytes.Equal(gotOuts[0], wantOuts[0]) {
		t.Fatalf("self-edge parity mismatch: ext=%v", rep.ExternalSurfaces)
	}
	if trExt.LoadExternalCalls != 3 {
		t.Fatalf("LoadExternalCalls=%d, want 3", trExt.LoadExternalCalls)
	}
	// s1->s2 is a contiguous fenced run of length 2 -> 2 H16_EXEC_SYNC calls per run * 2 runs = 4.
	if trExt.ExecSyncCalls != 4 {
		t.Fatalf("ExecSyncCalls=%d, want 4", trExt.ExecSyncCalls)
	}
	assertNoExtLeaks(t, trExt)
}

func TestMultiStageZeroCopyPackedAndMultiOutputFallback(t *testing.T) {
	const halfBytes = 128
	const fullBytes = 256
	dir := t.TempDir()

	// s0 produces 256B split into output[0]=[0,128) and output[1]=[128,256).
	// s1 reads s0:0 (offset 0 -> eligible zero-copy via prefix-slicing!).
	// s2 reads s0:1 (offset 128 -> fallback CPU copy!).
	// s3 takes a packed 256B input combining s1:0 at 0 and s2:0 at 128 (fallback CPU copies!).
	writeStageFile(t, dir, "s0.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: halfBytes}, {dir: 2, size: fullBytes}}))
	writeStageFile(t, dir, "s0.manifest.json", []byte(`{
		"verification": "semantic",
		"outputs": [
			{"name": "lo", "offset": 0, "bytes": 128},
			{"name": "hi", "offset": 128, "bytes": 128}
		]
	}`))
	writeStageFile(t, dir, "s1.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: halfBytes}, {dir: 2, size: halfBytes}}))
	writeStageFile(t, dir, "s2.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: halfBytes}, {dir: 2, size: halfBytes}}))
	writeStageFile(t, dir, "s3.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: fullBytes}, {dir: 2, size: fullBytes}}))

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: halfBytes}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Manifest: "s0.manifest.json", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
			{Name: "s2", HWX: "s2.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 1}}},
			{Name: "s3", HWX: "s3.hwx", Inputs: []ChainStageInputSource{{
				From: "packed",
				Slots: []ChainPackedInputSlot{
					{From: "stage", Stage: "s1", Output: 0, DstOffset: 0, Bytes: halfBytes},
					{From: "stage", Stage: "s2", Output: 0, DstOffset: halfBytes, Bytes: halfBytes},
				},
			}}},
		},
		Outputs: []ChainOutputSpec{
			{Name: "y", Stage: "s3", Output: 0},
			{Name: "s0_lo", Stage: "s0", Output: 0},
		},
		BaseDir: dir,
	}

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		switch stageIdx {
		case 0:
			out := make([]byte, fullBytes)
			for i := 0; i < halfBytes; i++ {
				out[i] = inputs[0][i] + 1
				out[halfBytes+i] = inputs[0][i] + 10
			}
			return out
		case 1:
			out := make([]byte, halfBytes)
			for i := range out {
				out[i] = inputs[0][i] * 2
			}
			return out
		case 2:
			out := make([]byte, halfBytes)
			for i := range out {
				out[i] = inputs[0][i] + 5
			}
			return out
		default:
			out := make([]byte, fullBytes)
			for i := range out {
				out[i] = inputs[0][i] ^ 0x5a
			}
			return out
		}
	}

	in := make([]byte, halfBytes)
	for i := range in {
		in[i] = byte(i + 2)
	}

	trBase := newTrackingExtMock(ChipH17, 0, compute)
	wantOuts, _, err := ExecuteChain(trBase, manifest, [][]byte{in}, ChainExecOptions{Runs: 1, InPlace: true})
	if err != nil {
		t.Fatalf("baseline packed/multi-output: %v", err)
	}
	assertNoExtLeaks(t, trBase)

	trExt := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
	gotOuts, rep, err := ExecuteChain(trExt, manifest, [][]byte{in}, ChainExecOptions{Runs: 2, InPlace: true})
	if err != nil {
		t.Fatalf("zero-copy packed/multi-output: %v", err)
	}
	if !rep.ExternalSurfaces {
		t.Fatalf("expected ExternalSurfaces=true (s0:0->s1 is zero-copy)")
	}
	if !bytes.Equal(gotOuts[0], wantOuts[0]) || !bytes.Equal(gotOuts[1], wantOuts[1]) {
		t.Fatalf("packed/multi-output parity mismatch")
	}
	// Only s0->s1 is external -> exactly 1 external surface allocated (with mapCPU=true for s0:1 + graph output).
	if trExt.SurfaceCreateCalls != 1 {
		t.Fatalf("SurfaceCreateCalls=%d, want 1", trExt.SurfaceCreateCalls)
	}
	assertNoExtLeaks(t, trExt)
}

func TestMultiStageZeroCopyFP16PreconditionsEnforced(t *testing.T) {
	const surfBytes = 64
	dir := t.TempDir()

	writeStageFile(t, dir, "s0.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s1.hwx", buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
	writeStageFile(t, dir, "s1.manifest.json", []byte(`{
		"verification": "semantic",
		"requires_non_nan_inputs": true,
		"requires_ne_norm_inputs": true,
		"outputs": [{"name": "y", "offset": 0, "bytes": 64}]
	}`))

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Manifest: "s1.manifest.json", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s1", Output: 0}},
		BaseDir: dir,
	}

	tr := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, func(_ int, inputs [][]byte, _ int) []byte {
		cp := make([]byte, surfBytes)
		copy(cp, inputs[0])
		return cp
	})
	pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
	if err != nil {
		t.Fatalf("PrepareChain: %v", err)
	}
	if !pc.ZeroCopyInterStage() || !pc.RequiresNeNormInputs() {
		_ = pc.Close()
		t.Fatalf("expected ZeroCopyInterStage=true and RequiresNeNormInputs=true")
	}

	// -0.0 (0x8000) must be rejected before H16_EXEC_SYNC!
	negZero := make([]byte, surfBytes)
	binary.LittleEndian.PutUint16(negZero[4:], 0x8000)
	if _, _, err := pc.Step([][]byte{negZero}); err == nil || !strings.Contains(err.Error(), "-0.0") {
		_ = pc.Close()
		t.Fatalf("expected -0.0 rejection on Step, got %v", err)
	}
	if tr.ExecSyncCalls != 0 {
		_ = pc.Close()
		t.Fatalf("ExecSyncCalls=%d after -0.0 rejection, want 0", tr.ExecSyncCalls)
	}

	// NaN (0x7e00) must be rejected on StepInto before H16_EXEC_SYNC!
	nanBuf := make([]byte, surfBytes)
	binary.LittleEndian.PutUint16(nanBuf[2:], 0x7e00)
	outBuf := make([]byte, surfBytes)
	if _, err := pc.StepInto([][]byte{nanBuf}, [][]byte{outBuf}); err == nil || !strings.Contains(err.Error(), "NaN") {
		_ = pc.Close()
		t.Fatalf("expected NaN rejection on StepInto, got %v", err)
	}
	if tr.ExecSyncCalls != 0 {
		_ = pc.Close()
		t.Fatalf("ExecSyncCalls=%d after NaN rejection, want 0", tr.ExecSyncCalls)
	}

	// Valid FP16 input succeeds via H16_EXEC_SYNC.
	good := make([]byte, surfBytes)
	binary.LittleEndian.PutUint16(good[0:], fp16.FromFloat32(1.5))
	if _, err := pc.StepInto([][]byte{good}, [][]byte{outBuf}); err != nil {
		_ = pc.Close()
		t.Fatalf("valid StepInto failed: %v", err)
	}
	if tr.ExecSyncCalls != 2 || !bytes.Equal(outBuf, good) {
		_ = pc.Close()
		t.Fatalf("unexpected valid run state: ExecSyncCalls=%d", tr.ExecSyncCalls)
	}
	if err := pc.Close(); err != nil {
		t.Fatal(err)
	}
	assertNoExtLeaks(t, tr)

	// ExecuteChain must also reject -0.0 in AltInputs before opening devices.
	trExec := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, nil)
	if _, _, err := ExecuteChain(trExec, manifest, [][]byte{good}, ChainExecOptions{
		Runs:      2,
		InPlace:   true,
		AltInputs: [][]byte{negZero},
	}); err == nil || !strings.Contains(err.Error(), "-0.0") {
		t.Fatalf("expected ExecuteChain AltInputs -0.0 rejection, got %v", err)
	}
	assertNoExtLeaks(t, trExec)
}

func TestMultiStageZeroCopyMidChainErrorsAndEOPNOTSUPPFallback(t *testing.T) {
	const surfBytes = 128
	dir := t.TempDir()

	stages := make([]ChainStageSpec, 4)
	for i := 0; i < 4; i++ {
		rel := fmt.Sprintf("s%d.hwx", i)
		writeStageFile(t, dir, rel, buildRealisticHWX(ChipH17, []syntheticSurface{{dir: 1, size: surfBytes}, {dir: 2, size: surfBytes}}))
		var inp ChainStageInputSource
		if i == 0 {
			inp = ChainStageInputSource{From: "input", Index: 0}
		} else {
			inp = ChainStageInputSource{From: "stage", Stage: fmt.Sprintf("s%d", i-1), Output: 0}
		}
		stages[i] = ChainStageSpec{Name: fmt.Sprintf("s%d", i), HWX: rel, Inputs: []ChainStageInputSource{inp}}
	}
	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
		Stages:       stages,
		Outputs:      []ChainOutputSpec{{Name: "y", Stage: "s3", Output: 0}},
		BaseDir:      dir,
	}
	compute := func(_ int, inputs [][]byte, _ int) []byte {
		out := make([]byte, surfBytes)
		for i := range out {
			out[i] = inputs[0][i] + 1
		}
		return out
	}
	in := make([]byte, surfBytes)
	for i := range in {
		in[i] = byte(i)
	}

	// 1. H16SurfaceCreate returns EOPNOTSUPP -> graceful fallback to standard in-place PreparedChain.
	{
		tr := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
		tr.surfaceCreateFailAt = 2
		tr.surfaceCreateErr = syscall.EOPNOTSUPP
		outs, rep, err := ExecuteChain(tr, manifest, [][]byte{in}, ChainExecOptions{Runs: 1, InPlace: true})
		if err != nil {
			t.Fatalf("EOPNOTSUPP surface create fallback failed: %v", err)
		}
		if rep.ExternalSurfaces {
			t.Fatalf("expected fallback ExternalSurfaces=false")
		}
		if outs[0][0] != 4 {
			t.Fatalf("unexpected fallback output[0]=%d, want 4", outs[0][0])
		}
		assertNoExtLeaks(t, tr)
	}

	// 2. H16LoadExternal returns EOPNOTSUPP on stage 2 -> strict LIFO cleanup + graceful fallback.
	{
		tr := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
		tr.loadExtFailAt = 3
		tr.loadExtErr = syscall.EOPNOTSUPP
		outs, rep, err := ExecuteChain(tr, manifest, [][]byte{in}, ChainExecOptions{Runs: 1, InPlace: true})
		if err != nil {
			t.Fatalf("EOPNOTSUPP load external fallback failed: %v", err)
		}
		if rep.ExternalSurfaces || outs[0][0] != 4 {
			t.Fatalf("unexpected load-EOPNOTSUPP fallback: ext=%v out0=%d", rep.ExternalSurfaces, outs[0][0])
		}
		assertNoExtLeaks(t, tr)
	}

	// 3. Mid-chain H16LoadExternal hard error (ENOMEM) -> error + 0 leaked FDs/mmaps/extSurfaces.
	{
		tr := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
		tr.loadExtFailAt = 3
		tr.loadExtErr = syscall.ENOMEM
		if _, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true}); err == nil {
			t.Fatalf("expected mid-chain H16LoadExternal ENOMEM error")
		}
		assertNoExtLeaks(t, tr)
	}

	// 4. Mid-init Mmap error -> error + strict LIFO rollback (0 leaks).
	{
		tr := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
		tr.MmapFailAt = 2
		if _, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true}); err == nil {
			t.Fatalf("expected mid-init Mmap ENOMEM error")
		}
		assertNoExtLeaks(t, tr)
	}

	// 5. Mid-chain H16ExecSync error on stage 2 -> returns error AND closes open sync_file fence!
	{
		tr := newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)
		tr.execSyncFailAt = 3
		tr.execSyncErr = syscall.EIO
		pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
		if err != nil {
			t.Fatalf("PrepareChain: %v", err)
		}
		if _, _, err := pc.Step([][]byte{in}); err == nil || !strings.Contains(err.Error(), "H16_EXEC_SYNC") {
			_ = pc.Close()
			t.Fatalf("expected H16_EXEC_SYNC error, got %v", err)
		}
		// Critical: inFence from stage 1 MUST already be closed even before pc.Close()!
		if tr.OpenFencesCount() != 0 {
			_ = pc.Close()
			t.Fatalf("leaked sync_file fences after mid-chain H16ExecSync error: %d", tr.OpenFencesCount())
		}
		if err := pc.Close(); err != nil {
			t.Fatal(err)
		}
		assertNoExtLeaks(t, tr)
	}

	// 6. Mid-chain H16ExecSync error on stage 2 with real async fences -> Step must not
	// return while stages s0 and s1 are still queued on the device.
	{
		tr := &asyncFenceExtMock{trackingExtMock: newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute)}
		pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
		if err != nil {
			t.Fatalf("PrepareChain: %v", err)
		}
		outs, _, err := pc.Step([][]byte{in})
		if err != nil || outs[0][0] != 4 || len(tr.pending) != 0 {
			_ = pc.Close()
			t.Fatalf("async fenced Step: err=%v out=%v pending=%d, want nil/4/0", err, outs, len(tr.pending))
		}
		tr.execSyncFailAt = tr.execSyncAttempt + 3
		tr.execSyncErr = syscall.EIO
		if _, _, err := pc.Step([][]byte{in}); err == nil || !strings.Contains(err.Error(), "H16_EXEC_SYNC") {
			_ = pc.Close()
			t.Fatalf("expected H16_EXEC_SYNC error, got %v", err)
		}
		if len(tr.pending) != 0 {
			_ = pc.Close()
			t.Fatalf("Step returned with %d submitted stage(s) still in flight after mid-chain H16ExecSync error", len(tr.pending))
		}
		if tr.OpenFencesCount() != 0 {
			_ = pc.Close()
			t.Fatalf("leaked sync_file fences after mid-chain H16ExecSync error: %d", tr.OpenFencesCount())
		}
		if err := pc.Close(); err != nil {
			t.Fatal(err)
		}
		assertNoExtLeaks(t, tr.trackingExtMock)
	}

	// 7. Blocking last-stage submission that still hands back a fence -> Step closes it.
	{
		tr := &asyncFenceExtMock{trackingExtMock: newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute), strayFenceOnBlocking: true}
		pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
		if err != nil {
			t.Fatalf("PrepareChain: %v", err)
		}
		if outs, _, err := pc.Step([][]byte{in}); err != nil || outs[0][0] != 4 {
			_ = pc.Close()
			t.Fatalf("Step with stray last-stage fence: err=%v out=%v, want nil/4", err, outs)
		}
		if tr.OpenFencesCount() != 0 {
			_ = pc.Close()
			t.Fatalf("leaked stray last-stage sync_file fence: %d", tr.OpenFencesCount())
		}
		if err := pc.Close(); err != nil {
			t.Fatal(err)
		}
		assertNoExtLeaks(t, tr.trackingExtMock)
	}

	// 8. Stage s1 accepted without an out-fence -> Step drains s0 before returning the error.
	{
		tr := &asyncFenceExtMock{trackingExtMock: newTrackingExtMock(ChipH17, CapH16ExternalSurfaces, compute), dropOutFenceAt: 2}
		pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
		if err != nil {
			t.Fatalf("PrepareChain: %v", err)
		}
		if _, _, err := pc.Step([][]byte{in}); err == nil || !strings.Contains(err.Error(), "invalid out_fence_fd") {
			_ = pc.Close()
			t.Fatalf("expected invalid out_fence_fd error, got %v", err)
		}
		// Only s1 itself may still be queued: it has no fence, so nothing can wait on it.
		if len(tr.pending) != 1 || tr.fdToStage[tr.pending[0].fd] != 1 {
			_ = pc.Close()
			t.Fatalf("queued after missing out-fence: %d job(s), want only stage s1", len(tr.pending))
		}
		if tr.OpenFencesCount() != 0 {
			_ = pc.Close()
			t.Fatalf("leaked sync_file fences after missing out-fence: %d", tr.OpenFencesCount())
		}
		if err := pc.Close(); err != nil {
			t.Fatal(err)
		}
		assertNoExtLeaks(t, tr.trackingExtMock)
	}
}

// TestLinuxTransportWaitFence checks the ppoll(2) wait on plain pipe fds: a pipe read
// end turns POLLIN when a byte is written, as a sync_file does when its fence signals.
func TestLinuxTransportWaitFence(t *testing.T) {
	var p [2]int
	if err := syscall.Pipe2(p[:], syscall.O_CLOEXEC); err != nil {
		t.Fatal(err)
	}
	defer syscall.Close(p[1])
	wrote := make(chan error, 1)
	go func() {
		_, err := syscall.Write(p[1], []byte{1})
		wrote <- err
	}()
	if err := (LinuxTransport{}).WaitFence(int32(p[0])); err != nil {
		t.Fatalf("WaitFence on signalled pipe: %v", err)
	}
	if err := <-wrote; err != nil {
		t.Fatal(err)
	}
	closedFD := p[0]
	if err := syscall.Close(closedFD); err != nil {
		t.Fatal(err)
	}
	if err := (LinuxTransport{}).WaitFence(int32(closedFD)); err != syscall.EBADF {
		t.Fatalf("WaitFence on closed fd: %v, want EBADF", err)
	}
	if err := (LinuxTransport{}).WaitFence(-1); err != syscall.EBADF {
		t.Fatalf("WaitFence(-1): %v, want EBADF", err)
	}
}

func TestMultiStageZeroCopyRealVaneCompiledH16AndH17(t *testing.T) {
	vaneBin := os.Getenv("VANE_BIN")
	if vaneBin == "" {
		t.Skip("VANE_BIN not set")
	}
	modelPath := filepath.Join("..", "..", "tests", "models", "resnet18_compact_fp16.onnx")
	if _, err := os.Stat(modelPath); err != nil {
		t.Skipf("model %s not present: %v", modelPath, err)
	}

	for _, tc := range []struct {
		target string
		chip   uint32
	}{
		{"h16", ChipH16},
		{"h17", ChipH17},
	} {
		t.Run(tc.target, func(t *testing.T) {
			outDir := filepath.Join(t.TempDir(), tc.target)
			cmd := exec.Command(vaneBin, "compile-onnx", "--target", tc.target, "--model", modelPath, "--partition", "4", "--out-dir", outDir)
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("vane compile-onnx (%s) failed: %v\n%s", tc.target, err, string(out))
			}
			manifest, err := LoadChainManifest(filepath.Join(outDir, "chain.json"))
			if err != nil {
				t.Fatalf("LoadChainManifest(%s): %v", tc.target, err)
			}
			if len(manifest.Stages) < 2 {
				t.Fatalf("expected multi-stage chain for %s, got %d stages", tc.target, len(manifest.Stages))
			}

			// Deterministic mock compute matching each stage's actual output surface size.
			computeFor := func(sizes []uint64) func(stageIdx int, inputs [][]byte, call int) []byte {
				return func(stageIdx int, inputs [][]byte, _ int) []byte {
					outSz := int(sizes[stageIdx])
					out := make([]byte, outSz)
					if len(inputs) > 0 && len(inputs[0]) > 0 {
						for i := range out {
							out[i] = inputs[0][i%len(inputs[0])] ^ byte(stageIdx+1)
						}
					}
					return out
				}
			}

			// Read exact output sizes via parseHWXSurfaceLayouts for each stage.
			outSizes := make([]uint64, len(manifest.Stages))
			for i, st := range manifest.Stages {
				raw, err := os.ReadFile(filepath.Join(outDir, st.HWX))
				if err != nil {
					t.Fatalf("read %s stage %d hwx: %v", tc.target, i, err)
				}
				ls, err := parseHWXSurfaceLayouts(raw)
				if err != nil {
					t.Fatalf("parseHWXSurfaceLayouts(%s stage %d): %v", tc.target, i, err)
				}
				for _, l := range ls {
					if l.direction == 2 {
						outSizes[i] = l.logicalSize
					}
				}
			}

			trBase := newTrackingExtMock(tc.chip, 0, computeFor(outSizes))
			wantOuts, _, err := ExecuteChain(trBase, manifest, nil, ChainExecOptions{Runs: 1, InPlace: true})
			if err != nil {
				t.Fatalf("baseline ExecuteChain(%s): %v", tc.target, err)
			}
			assertNoExtLeaks(t, trBase)

			trExt := newTrackingExtMock(tc.chip, CapH16ExternalSurfaces, computeFor(outSizes))
			gotOuts, rep, err := ExecuteChain(trExt, manifest, nil, ChainExecOptions{Runs: 2, InPlace: true})
			if err != nil {
				t.Fatalf("zero-copy ExecuteChain(%s): %v", tc.target, err)
			}
			if !rep.ExternalSurfaces {
				t.Fatalf("expected ExternalSurfaces=true on real %s partitioned chain", tc.target)
			}
			if trExt.SurfaceCreateCalls <= 0 || trExt.SurfaceCreateCalls >= len(manifest.Stages) {
				t.Fatalf("%s SurfaceCreateCalls=%d, want in [1, %d)", tc.target, trExt.SurfaceCreateCalls, len(manifest.Stages))
			}
			if trExt.LoadExternalCalls == 0 || trExt.ExecSyncCalls == 0 {
				t.Fatalf("%s expected LoadExternalCalls>0 (%d) and ExecSyncCalls>0 (%d)", tc.target, trExt.LoadExternalCalls, trExt.ExecSyncCalls)
			}
			if len(gotOuts) != len(wantOuts) {
				t.Fatalf("%s output count mismatch: %d vs %d", tc.target, len(gotOuts), len(wantOuts))
			}
			for oi := range gotOuts {
				if !bytes.Equal(gotOuts[oi], wantOuts[oi]) {
					t.Fatalf("%s output[%d] mismatch vs baseline", tc.target, oi)
				}
			}
			assertNoExtLeaks(t, trExt)
		})
	}
}
