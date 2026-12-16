package ane

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"unsafe"

	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/ref"
)

type syntheticSurface struct {
	dir  uint32 // 1 = input, 2 = output
	size uint64
}

// buildSyntheticHWX constructs a minimal valid ABI v3 HWX binary accepted by
// ExpectedChipFromHWX, BuildSectionsFromHWX, and MockTransport.H16Load.
func buildSyntheticHWX(chip uint32, surfaces []syntheticSurface) []byte {
	var subtype uint32
	switch chip {
	case ChipH16:
		subtype = 7
	case ChipH17:
		subtype = 9
	default:
		panic(fmt.Sprintf("unsupported chip %d", chip))
	}

	// Build minimal __TEXT,__text stream: 16B prologue + 1 task referencing BAR slots 0..len(surfaces)-1.
	taskWords := 9 + 2*len(surfaces)
	textBytes := make([]byte, PrologueFrameBytes+4*taskWords)
	binary.LittleEndian.PutUint32(textBytes[PrologueFrameBytes:], uint32(taskWords)<<16)
	recOff := PrologueFrameBytes + 4*9
	for k := range surfaces {
		// bit 31 = 0, bit 29 = 1 (BAR ref), bits [28:23] = slot k, count-1 = 0 (1 payload word)
		hdr := (uint32(1) << 29) | (uint32(k) << 23)
		binary.LittleEndian.PutUint32(textBytes[recOff:], hdr)
		binary.LittleEndian.PutUint32(textBytes[recOff+4:], 0)
		recOff += 8
	}

	// Load commands:
	// 1) __TEXT,__text LC_SEGMENT_64 (152B)
	// 2) For each surface: __FVMLIB LC_SEGMENT_64 (152B), cmd 0x40 bufref (32B), cmd 4/sub 3 tensor desc (0x90B)
	// 3) Program descriptor cmd 4/sub 4 (0x10 * (len(surfaces)+2))
	var cmds bytes.Buffer
	ncmds := uint32(0)

	const textSegSize = 72 + 80
	const fvmlibSegSize = 72 + 80
	const bufRefSize = 32
	const tensorDescSize = 0x90
	progDescSize := 0x10 * (len(surfaces) + 2)
	sizeofcmds := textSegSize + len(surfaces)*(fvmlibSegSize+bufRefSize+tensorDescSize) + progDescSize
	textFileOff := uint32(32 + sizeofcmds)

	// 1. __TEXT segment + __text section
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

	// 2. Surface segments + buffer refs + tensor descriptors
	for k, sf := range surfaces {
		vmBase := uint64(0x200000) + uint64(k)*0x100000
		shortName := fmt.Sprintf("b%d", k)

		seg := make([]byte, fvmlibSegSize)
		binary.LittleEndian.PutUint32(seg[0:], 0x19)
		binary.LittleEndian.PutUint32(seg[4:], fvmlibSegSize)
		copy(seg[8:24], "__FVMLIB")
		binary.LittleEndian.PutUint64(seg[0x20:], sf.size)
		binary.LittleEndian.PutUint32(seg[0x3c:], sf.dir)
		binary.LittleEndian.PutUint32(seg[0x40:], 1)
		sec := seg[72:]
		copy(sec[0:16], shortName)
		binary.LittleEndian.PutUint64(sec[0x20:], vmBase)
		binary.LittleEndian.PutUint64(sec[0x28:], sf.size)
		cmds.Write(seg)
		ncmds++

		refCmd := make([]byte, bufRefSize)
		binary.LittleEndian.PutUint32(refCmd[0:], 0x40)
		binary.LittleEndian.PutUint32(refCmd[4:], bufRefSize)
		copy(refCmd[24:32], shortName)
		cmds.Write(refCmd)
		ncmds++

		td := make([]byte, tensorDescSize)
		binary.LittleEndian.PutUint32(td[0:], 4)
		binary.LittleEndian.PutUint32(td[4:], tensorDescSize)
		binary.LittleEndian.PutUint32(td[8:], 3) // tensor descriptor subtype
		binary.LittleEndian.PutUint32(td[0x14:], sf.dir)
		binary.LittleEndian.PutUint32(td[0x28:], 1) // n = 1
		binary.LittleEndian.PutUint64(td[0x50:], sf.size)
		binary.LittleEndian.PutUint32(td[0x7c:], 0x80)
		copy(td[0x80:0x90], shortName)
		cmds.Write(td)
		ncmds++
	}

	// 3. Program descriptor mapping BAR slot k -> vmBase of surface k
	{
		pd := make([]byte, progDescSize)
		binary.LittleEndian.PutUint32(pd[0:], 4)
		binary.LittleEndian.PutUint32(pd[4:], uint32(progDescSize))
		binary.LittleEndian.PutUint32(pd[8:], 4) // program descriptor subtype
		for k := range surfaces {
			vmBase := uint64(0x200000) + uint64(k)*0x100000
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

// chainMockTransport wraps *MockTransport to track multi-fd lifecycle, mmap ordering,
// per-stage dispatch, and fault injection without modifying MockTransport.
type chainMockTransport struct {
	*MockTransport
	stageCompute      func(stageIdx int, inputs [][]byte, stageCall int) []byte
	fdToStage         map[int]int
	stageCalls        map[int]int
	nextStageIdx      int
	openCount         int
	closeCount        int
	loadCount         int
	mmapCount         int
	munmapCount       int
	execCount         int
	maxConcurrentFDs  int
	activeMmaps       map[uintptr]int // pointer -> fd
	closedBeforeUnmap int
	execStageOrder    []int
	openFailAt        int
	loadFailAt        int
	mmapFailAt        int
	execFailAt        int
}

func newChainMockTransport(devices map[string]MockDeviceSpec, fn func(stageIdx int, inputs [][]byte, stageCall int) []byte) *chainMockTransport {
	return &chainMockTransport{
		MockTransport: NewMockTransport(devices, nil),
		stageCompute:  fn,
		fdToStage:     map[int]int{},
		stageCalls:    map[int]int{},
		activeMmaps:   map[uintptr]int{},
	}
}

func (c *chainMockTransport) Open(path string) (int, error) {
	c.openCount++
	if c.openFailAt > 0 && c.openCount == c.openFailAt {
		return -1, syscall.EMFILE
	}
	fd, err := c.MockTransport.Open(path)
	if err == nil && len(c.MockTransport.openFDs) > c.maxConcurrentFDs {
		c.maxConcurrentFDs = len(c.MockTransport.openFDs)
	}
	return fd, err
}

func (c *chainMockTransport) Close(fd int) error {
	for _, mappedFD := range c.activeMmaps {
		if mappedFD == fd {
			c.closedBeforeUnmap++
		}
	}
	c.closeCount++
	return c.MockTransport.Close(fd)
}

func (c *chainMockTransport) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (H16LoadArgs, error) {
	c.loadCount++
	if c.loadFailAt > 0 && c.loadCount == c.loadFailAt {
		return H16LoadArgs{}, syscall.ENOMEM
	}
	args, err := c.MockTransport.H16Load(fd, hwx, sections)
	if err == nil {
		c.fdToStage[fd] = c.nextStageIdx
		c.nextStageIdx++
	}
	return args, err
}

func (c *chainMockTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	c.mmapCount++
	if c.mmapFailAt > 0 && c.mmapCount == c.mmapFailAt {
		return nil, syscall.ENOMEM
	}
	b, err := c.MockTransport.Mmap(fd, offset, length, prot, flags)
	if err == nil && len(b) > 0 {
		c.activeMmaps[uintptr(unsafe.Pointer(&b[0]))] = fd
	}
	return b, err
}

func (c *chainMockTransport) Munmap(b []byte) error {
	c.munmapCount++
	if len(b) > 0 {
		delete(c.activeMmaps, uintptr(unsafe.Pointer(&b[0])))
	}
	return c.MockTransport.Munmap(b)
}

func (c *chainMockTransport) H16Exec(fd int, bufs [][]byte, surfaceCount int, inPlace bool) error {
	c.execCount++
	if c.execFailAt > 0 && c.execCount == c.execFailAt {
		return syscall.EIO
	}
	stIdx, ok := c.fdToStage[fd]
	if !ok {
		return syscall.EINVAL
	}
	c.stageCalls[stIdx]++
	call := c.stageCalls[stIdx]
	c.execStageOrder = append(c.execStageOrder, stIdx)
	if c.stageCompute != nil {
		c.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
			return c.stageCompute(stIdx, inputs, call)
		}
	}
	return c.MockTransport.H16Exec(fd, bufs, surfaceCount, inPlace)
}

func writeStageFile(t *testing.T, dir, rel string, data []byte) string {
	t.Helper()
	p := filepath.Join(dir, rel)
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, data, 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestExecuteChainLinearTwoStageCopyAndInPlace(t *testing.T) {
	dir := t.TempDir()
	hwx0 := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}})
	// Put output at surface 0 and input at surface 1 on stage 1 to verify direction-order independence.
	hwx1 := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 2, size: 64}, {dir: 1, size: 64}})
	writeStageFile(t, dir, "s0/program.hwx", hwx0)
	writeStageFile(t, dir, "s1/program.hwx", hwx1)

	manifestJSON := `{
		"version": 2,
		"kind": "dag",
		"verification": "semantic",
		"inputs": [{"name": "x", "bytes": 64}],
		"stages": [
			{
				"name": "s0",
				"hwx": "s0/program.hwx",
				"inputs": [{"from": "input", "index": 0}]
			},
			{
				"name": "s1",
				"hwx": "s1/program.hwx",
				"inputs": [{"from": "stage", "stage": "s0", "output": 0}]
			}
		],
		"outputs": [{"name": "y", "stage": "s1", "output": 0}]
	}`
	manifestPath := writeStageFile(t, dir, "chain.json", []byte(manifestJSON))
	manifest, err := LoadChainManifest(manifestPath)
	if err != nil {
		t.Fatalf("LoadChainManifest: %v", err)
	}

	inData := make([]byte, 64)
	wantOut := make([]byte, 64)
	for i := range inData {
		inData[i] = byte(i + 5)
		// stage 0: b ^ 0x33; stage 1: (b ^ 0x33) + 7
		wantOut[i] = (inData[i] ^ 0x33) + 7
	}

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		out := make([]byte, len(inputs[0]))
		for i, b := range inputs[0] {
			if stageIdx == 0 {
				out[i] = b ^ 0x33
			} else {
				out[i] = b + 7
			}
		}
		return out
	}

	// 1. Copy mode
	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, compute)
	outs, rep, err := ExecuteChain(tr, manifest, [][]byte{inData}, ChainExecOptions{Runs: 3})
	if err != nil {
		t.Fatalf("ExecuteChain copy mode failed: %v", err)
	}
	if len(outs) != 1 || !bytes.Equal(outs[0], wantOut) {
		t.Fatalf("copy mode output mismatch")
	}
	if rep.Mode != "copy" || rep.ABIVersion != ABIV3 || rep.ChipFamily != ChipH17 || rep.Device != "/dev/accel/accel0" {
		t.Fatalf("unexpected report header: %+v", rep)
	}
	if rep.StageCount != 2 || len(rep.StageReports) != 2 || rep.Runs != 3 || !rep.Repeatable {
		t.Fatalf("unexpected report metadata: %+v", rep)
	}
	if len(rep.LatenciesMS) != 3 || len(rep.StageReports[0].LatenciesMS) != 3 || len(rep.StageReports[1].LatenciesMS) != 3 {
		t.Fatalf("unexpected latency counts: chain=%d s0=%d s1=%d",
			len(rep.LatenciesMS), len(rep.StageReports[0].LatenciesMS), len(rep.StageReports[1].LatenciesMS))
	}
	if rep.StageReports[0].Name != "s0" || rep.StageReports[1].Name != "s1" {
		t.Fatalf("unexpected stage report names: %+v", rep.StageReports)
	}
	if !(rep.MinMS <= rep.MedianMS && rep.MedianMS <= rep.P95MS) {
		t.Fatalf("invalid chain latency ordering: min=%v med=%v p95=%v", rep.MinMS, rep.MedianMS, rep.P95MS)
	}
	// Verify both stages were open concurrently (pre-loaded up front), then all closed cleanly.
	if tr.maxConcurrentFDs != 2 || len(tr.MockTransport.openFDs) != 0 || tr.openCount != tr.closeCount {
		t.Fatalf("unexpected fd lifecycle: maxConcurrent=%d active=%d opens=%d closes=%d",
			tr.maxConcurrentFDs, len(tr.MockTransport.openFDs), tr.openCount, tr.closeCount)
	}
	// Verify copy mode poisoned every stage output on every run (2 stages * 3 runs = 6).
	if len(tr.ObservedOutputPoisonOK) != 6 {
		t.Fatalf("expected 6 poison observations, got %d", len(tr.ObservedOutputPoisonOK))
	}
	for i, ok := range tr.ObservedOutputPoisonOK {
		if !ok {
			t.Fatalf("stage exec %d did not observe 0xff output poison", i)
		}
	}
	wantOrder := []int{0, 1, 0, 1, 0, 1}
	if len(tr.execStageOrder) != len(wantOrder) {
		t.Fatalf("exec order %v != %v", tr.execStageOrder, wantOrder)
	}
	for i := range wantOrder {
		if tr.execStageOrder[i] != wantOrder[i] {
			t.Fatalf("exec order[%d]=%d, want %d", i, tr.execStageOrder[i], wantOrder[i])
		}
	}

	// 2. In-place mode (16 KiB pages)
	trIP := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, compute)
	outsIP, repIP, err := ExecuteChain(trIP, manifest, [][]byte{inData}, ChainExecOptions{Runs: 2, InPlace: true})
	if err != nil {
		t.Fatalf("ExecuteChain in-place mode failed: %v", err)
	}
	if len(outsIP) != 1 || !bytes.Equal(outsIP[0], wantOut) || repIP.Mode != "in-place" {
		t.Fatalf("in-place mode mismatch: rep=%+v", repIP)
	}
	if trIP.maxConcurrentFDs != 2 || len(trIP.MockTransport.openFDs) != 0 ||
		len(trIP.activeMmaps) != 0 || trIP.mmapCount != 4 || trIP.munmapCount != 4 || trIP.closedBeforeUnmap != 0 {
		t.Fatalf("in-place resource lifecycle error: maxFD=%d openFDs=%d activeMmaps=%d mmap=%d munmap=%d closedBeforeUnmap=%d",
			trIP.maxConcurrentFDs, len(trIP.MockTransport.openFDs), len(trIP.activeMmaps),
			trIP.mmapCount, trIP.munmapCount, trIP.closedBeforeUnmap)
	}

	// 3. In-place mode rejects 4 KiB host page size and closes all opened fds cleanly.
	tr4K := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, compute)
	tr4K.HostPageSize = 4096
	if _, _, err := ExecuteChain(tr4K, manifest, [][]byte{inData}, ChainExecOptions{Runs: 1, InPlace: true}); err == nil || !strings.Contains(err.Error(), "16 KiB") {
		t.Fatalf("expected 4 KiB rejection, got %v", err)
	}
	if len(tr4K.MockTransport.openFDs) != 0 {
		t.Fatalf("fd leak after 4 KiB rejection: %d open", len(tr4K.MockTransport.openFDs))
	}
}

func TestExecuteChainUNetSkipDAGMultiOutput(t *testing.T) {
	dir := t.TempDir()

	// Stage 0 (s0_enc): 1 input (64B) -> 1 packed output surface (128B: out0=enc [0,64), out1=skip [64,128))
	// Stage 1 (s1_mid): 1 input (64B from s0_enc:0) -> 1 output surface (64B, no manifest)
	// Stage 2 (s2_dec): 2 inputs (64B from s1_mid:0, 64B from s0_enc:1 skip) -> 1 packed output surface (128B: y_main [0,64), y_aux [64,128))
	hwx0 := buildSyntheticHWX(ChipH16, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 2, size: 128},
	})
	man0 := []byte(`{
		"verification": "semantic",
		"target": "h16",
		"outputs": [
			{"name": "enc", "offset": 0, "bytes": 64},
			{"name": "skip", "offset": 64, "bytes": 64}
		]
	}`)
	writeStageFile(t, dir, "s0/program.hwx", hwx0)
	writeStageFile(t, dir, "s0/manifest.json", man0)

	hwx1 := buildSyntheticHWX(ChipH16, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 2, size: 64},
	})
	writeStageFile(t, dir, "s1/program.hwx", hwx1)

	hwx2 := buildSyntheticHWX(ChipH16, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 1, size: 64},
		{dir: 2, size: 128},
	})
	man2 := []byte(`{
		"verification": "semantic",
		"outputs": [
			{"name": "y_main", "offset": 0, "bytes": 64},
			{"name": "y_aux", "offset": 64, "bytes": 64}
		]
	}`)
	writeStageFile(t, dir, "s2/program.hwx", hwx2)
	writeStageFile(t, dir, "s2/manifest.json", man2)

	chainJSON := `{
		"version": 2,
		"kind": "dag",
		"verification": "semantic",
		"inputs": [{"name": "x", "bytes": 64}],
		"stages": [
			{
				"name": "s0_enc",
				"hwx": "s0/program.hwx",
				"manifest": "s0/manifest.json",
				"inputs": [{"from": "input", "index": 0}]
			},
			{
				"name": "s1_mid",
				"hwx": "s1/program.hwx",
				"inputs": [{"from": "stage", "stage": "s0_enc", "output": 0}]
			},
			{
				"name": "s2_dec",
				"hwx": "s2/program.hwx",
				"manifest": "s2/manifest.json",
				"inputs": [
					{"from": "stage", "stage": "s1_mid", "output": 0},
					{"from": "stage", "stage": "s0_enc", "output": 1}
				]
			}
		],
		"outputs": [
			{"name": "y_main", "stage": "s2_dec", "output": 0},
			{"name": "y_aux", "stage": "s2_dec", "output": 1},
			{"stage": "s0_enc", "output": 1}
		]
	}`
	manifestPath := writeStageFile(t, dir, "unet.json", []byte(chainJSON))
	manifest, err := LoadChainManifest(manifestPath)
	if err != nil {
		t.Fatalf("LoadChainManifest: %v", err)
	}

	// Build fp16 input values so we can also test ref.CompareFP16Bytes on all outputs.
	inVals := make([]uint16, 32)
	wantSkip := make([]uint16, 32)
	wantMain := make([]uint16, 32)
	wantAux := make([]uint16, 32)
	for i := range inVals {
		v := float64(i%8+1) * 0.25
		inVals[i] = fp16.FromFloat64(v)
		enc := v * 2.0
		skip := v + 1.0
		mid := enc + 0.5
		mainV := mid + skip
		auxV := mid - skip
		wantSkip[i] = fp16.FromFloat64(skip)
		wantMain[i] = fp16.FromFloat64(mainV)
		wantAux[i] = fp16.FromFloat64(auxV)
	}
	inBytes := fp16.EncodeLE(inVals)
	wantMainBytes := fp16.EncodeLE(wantMain)
	wantAuxBytes := fp16.EncodeLE(wantAux)
	wantSkipBytes := fp16.EncodeLE(wantSkip)

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		switch stageIdx {
		case 0:
			vals, _ := fp16.DecodeLE(inputs[0])
			enc := make([]uint16, len(vals))
			skip := make([]uint16, len(vals))
			for i, v := range vals {
				f := fp16.ToFloat64(v)
				enc[i] = fp16.FromFloat64(f * 2.0)
				skip[i] = fp16.FromFloat64(f + 1.0)
			}
			return append(fp16.EncodeLE(enc), fp16.EncodeLE(skip)...)
		case 1:
			vals, _ := fp16.DecodeLE(inputs[0])
			mid := make([]uint16, len(vals))
			for i, v := range vals {
				mid[i] = fp16.FromFloat64(fp16.ToFloat64(v) + 0.5)
			}
			return fp16.EncodeLE(mid)
		case 2:
			midV, _ := fp16.DecodeLE(inputs[0])
			skipV, _ := fp16.DecodeLE(inputs[1])
			mainV := make([]uint16, len(midV))
			auxV := make([]uint16, len(midV))
			for i := range midV {
				m := fp16.ToFloat64(midV[i])
				s := fp16.ToFloat64(skipV[i])
				mainV[i] = fp16.FromFloat64(m + s)
				auxV[i] = fp16.FromFloat64(m - s)
			}
			return append(fp16.EncodeLE(mainV), fp16.EncodeLE(auxV)...)
		default:
			panic("unexpected stage")
		}
	}

	zeroULP := 0
	for _, inPlace := range []bool{false, true} {
		name := "copy"
		if inPlace {
			name = "in-place"
		}
		t.Run(name, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH16},
			}, compute)
			outs, rep, err := ExecuteChain(tr, manifest, [][]byte{inBytes}, ChainExecOptions{
				Runs:     2,
				InPlace:  inPlace,
				Expected: [][]byte{wantMainBytes, wantAuxBytes, wantSkipBytes},
				Atol:     1e-3,
				Rtol:     1e-3,
				MaxULP:   &zeroULP,
			})
			if err != nil {
				t.Fatalf("ExecuteChain (%s) failed: %v", name, err)
			}
			if len(outs) != 3 {
				t.Fatalf("got %d outputs, want 3", len(outs))
			}
			if !bytes.Equal(outs[0], wantMainBytes) || !bytes.Equal(outs[1], wantAuxBytes) || !bytes.Equal(outs[2], wantSkipBytes) {
				t.Fatalf("U-Net skip-DAG output mismatch")
			}
			if len(rep.Outputs) != 3 || rep.Outputs[0].Name != "y_main" || rep.Outputs[1].Name != "y_aux" || rep.Outputs[2].Name != "skip" {
				t.Fatalf("unexpected output metadata: %+v", rep.Outputs)
			}
			if rep.Outputs[1].Offset != 64 || rep.Outputs[2].Offset != 64 || rep.Outputs[2].Stage != "s0_enc" {
				t.Fatalf("unexpected output offsets/stages: %+v", rep.Outputs)
			}
			for oi, o := range rep.Outputs {
				if o.Comparison == nil || !o.Comparison.Passed {
					t.Fatalf("output[%d] comparison did not pass: %+v", oi, o.Comparison)
				}
			}
			if tr.maxConcurrentFDs != 3 || len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
				t.Fatalf("resource lifecycle violation: maxFD=%d open=%d mmaps=%d closedBeforeUnmap=%d",
					tr.maxConcurrentFDs, len(tr.MockTransport.openFDs), len(tr.activeMmaps), tr.closedBeforeUnmap)
			}
		})
	}
}

func TestExecuteChainWarmupAltInputAndRepeatability(t *testing.T) {
	dir := t.TempDir()
	hwx0 := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}})
	hwx1 := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}})
	writeStageFile(t, dir, "s0.hwx", hwx0)
	writeStageFile(t, dir, "s1.hwx", hwx1)

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: 64}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s1", Output: 0}},
		BaseDir: dir,
	}

	inA := bytes.Repeat([]byte{0x11}, 64)
	inB := bytes.Repeat([]byte{0x22}, 64)
	deterministic := func(stageIdx int, inputs [][]byte, _ int) []byte {
		out := make([]byte, len(inputs[0]))
		for i, b := range inputs[0] {
			out[i] = b + byte(stageIdx+1)
		}
		return out
	}

	// 1. Warmup=2, Runs=4, AltInputs -> 6 total iterations (12 stage execs), 4 recorded latencies.
	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, deterministic)
	outs, rep, err := ExecuteChain(tr, manifest, [][]byte{inA}, ChainExecOptions{
		Warmup:    2,
		Runs:      4,
		AltInputs: [][]byte{inB},
	})
	if err != nil {
		t.Fatalf("ExecuteChain warmup+alt failed: %v", err)
	}
	if tr.execCount != 12 {
		t.Fatalf("expected 12 stage execs ((2+4)*2), got %d", tr.execCount)
	}
	if rep.Warmup != 2 || rep.Runs != 4 || len(rep.LatenciesMS) != 4 || !rep.Repeatable {
		t.Fatalf("unexpected report counts: %+v", rep)
	}
	for si, sr := range rep.StageReports {
		if len(sr.LatenciesMS) != 4 {
			t.Fatalf("stage %d latencies=%d, want 4", si, len(sr.LatenciesMS))
		}
	}
	if !bytes.Equal(outs[0], bytes.Repeat([]byte{0x11 + 3}, 64)) {
		t.Fatalf("primary output mismatch: got %x", outs[0][:4])
	}
	if rep.Outputs[0].AltOutputSHA256 == "" || rep.Outputs[0].AltOutputSHA256 == rep.Outputs[0].OutputSHA256 {
		t.Fatalf("expected distinct primary and alt output hashes: %+v", rep.Outputs[0])
	}

	// 2. Non-determinism between warmup run 1 and timed run fails.
	trBadWarmup := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, func(stageIdx int, inputs [][]byte, stageCall int) []byte {
		out := deterministic(stageIdx, inputs, stageCall)
		if stageIdx == 1 && stageCall == 1 {
			out[0] ^= 0x01 // corrupt warmup run 1
		}
		return out
	})
	if _, _, err := ExecuteChain(trBadWarmup, manifest, [][]byte{inA}, ChainExecOptions{Warmup: 1, Runs: 2}); err == nil || !strings.Contains(err.Error(), "non-deterministic") {
		t.Fatalf("expected non-deterministic warmup mismatch error, got %v", err)
	}

	// 3. Non-determinism on alt-input run fails.
	trBadAlt := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, func(stageIdx int, inputs [][]byte, stageCall int) []byte {
		out := deterministic(stageIdx, inputs, stageCall)
		if stageIdx == 1 && stageCall == 4 { // 2nd alt run (r=3, 1-based call 4)
			out[3] ^= 0x80
		}
		return out
	})
	if _, _, err := ExecuteChain(trBadAlt, manifest, [][]byte{inA}, ChainExecOptions{
		Runs:      4,
		AltInputs: [][]byte{inB},
	}); err == nil || !strings.Contains(err.Error(), "non-deterministic alt-input") {
		t.Fatalf("expected non-deterministic alt-input error, got %v", err)
	}

	// 4. --alt-input with --runs 1 rejected.
	if _, _, err := ExecuteChain(tr, manifest, [][]byte{inA}, ChainExecOptions{
		Runs:      1,
		AltInputs: [][]byte{inB},
	}); err == nil || !strings.Contains(err.Error(), "--runs >= 2") {
		t.Fatalf("expected --alt-input runs>=2 error, got %v", err)
	}
}

func TestExecuteChainResourceCleanupOnFailure(t *testing.T) {
	dir := t.TempDir()
	for i := 0; i < 3; i++ {
		writeStageFile(t, dir, fmt.Sprintf("s%d.hwx", i), buildSyntheticHWX(ChipH17, []syntheticSurface{
			{dir: 1, size: 64},
			{dir: 2, size: 64},
		}))
	}
	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: 64}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
			{Name: "s2", HWX: "s2.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s1", Output: 0}}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s2", Output: 0}},
		BaseDir: dir,
	}

	cases := []struct {
		name    string
		inPlace bool
		setup   func(tr *chainMockTransport)
	}{
		{"open_fail_stage2", false, func(tr *chainMockTransport) { tr.openFailAt = 2 }},
		{"load_fail_stage3", false, func(tr *chainMockTransport) { tr.loadFailAt = 3 }},
		{"mmap_fail_mid_chain", true, func(tr *chainMockTransport) { tr.mmapFailAt = 4 }},
		{"exec_fail_stage2_inplace", true, func(tr *chainMockTransport) { tr.execFailAt = 2 }},
		{"exec_fail_stage2_copy", false, func(tr *chainMockTransport) { tr.execFailAt = 2 }},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, nil)
			tc.setup(tr)
			if _, _, err := ExecuteChain(tr, manifest, nil, ChainExecOptions{Runs: 1, InPlace: tc.inPlace}); err == nil {
				t.Fatalf("expected failure for %s", tc.name)
			}
			if len(tr.MockTransport.openFDs) != 0 {
				t.Fatalf("%s leaked %d open fds", tc.name, len(tr.MockTransport.openFDs))
			}
			if len(tr.activeMmaps) != 0 {
				t.Fatalf("%s leaked %d active mmaps", tc.name, len(tr.activeMmaps))
			}
			if tr.closedBeforeUnmap != 0 {
				t.Fatalf("%s closed %d fds before munmap", tc.name, tr.closedBeforeUnmap)
			}
		})
	}
}

func TestChainValidationErrors(t *testing.T) {
	// 1. Structural / JSON parse & DAG validation errors
	parseErrCases := []struct {
		name    string
		raw     string
		wantSub string
	}{
		{
			name:    "bad_version_0",
			raw:     `{"version":0,"kind":"dag","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "version",
		},
		{
			name:    "bad_version_1",
			raw:     `{"version":1,"inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "version 1 unsupported",
		},
		{
			name:    "unknown_field",
			raw:     `{"version":2,"kind":"dag","extra":true,"inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "unknown field",
		},
		{
			name:    "trailing_data",
			raw:     `{"version":2,"kind":"dag","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]} {}`,
			wantSub: "trailing",
		},
		{
			name:    "empty_inputs",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "at least 1 input",
		},
		{
			name:    "negative_input_bytes",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x","bytes":-64}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "non-negative",
		},
		{
			name:    "empty_stages",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[],"outputs":[{"stage":"s0"}]}`,
			wantSub: "at least 1 stage",
		},
		{
			name:    "empty_outputs",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[]}`,
			wantSub: "at least 1 output",
		},
		{
			name:    "empty_stage_name",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "missing stage name",
		},
		{
			name:    "duplicate_stage_name",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]},{"name":"s0","hwx":"b.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "duplicate stage name",
		},
		{
			name:    "self_reference_cycle",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"stage","stage":"s0","output":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "cannot reference itself",
		},
		{
			name:    "forward_reference",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"stage","stage":"s1","output":0}]},{"name":"s1","hwx":"b.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s1"}]}`,
			wantSub: "topological order",
		},
		{
			name:    "unknown_stage_in_input",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"stage","stage":"nope","output":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "unknown stage",
		},
		{
			name:    "unknown_stage_in_output",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"missing"}]}`,
			wantSub: "unknown stage",
		},
		{
			name:    "input_index_out_of_range",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":1}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "out of range",
		},
		{
			name:    "invalid_from",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"magic","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid from",
		},
	}

	for _, tc := range parseErrCases {
		t.Run("parse_"+tc.name, func(t *testing.T) {
			if _, err := ParseChainManifest([]byte(tc.raw), "."); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ParseChainManifest(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
		})
	}

	// 2. Checked integer arithmetic boundary tests
	alignedMax := (math.MaxInt / 64) * 64
	if end, err := CheckedSliceRange(64, 64, 128); err != nil || end != 128 {
		t.Fatalf("CheckedSliceRange valid failed: end=%d err=%v", end, err)
	}
	if end, err := CheckedSliceRange(math.MaxInt-64, 64, math.MaxInt); err != nil || end != math.MaxInt {
		t.Fatalf("CheckedSliceRange max_int boundary failed: end=%d err=%v", end, err)
	}
	for _, tc := range []struct {
		name                 string
		offset, size, bufLen int
		wantSub              string
	}{
		{"neg_offset", -64, 64, 128, "invalid slice"},
		{"zero_size", 0, 0, 128, "invalid slice"},
		{"neg_size", 0, -64, 128, "invalid slice"},
		{"neg_buflen", 0, 64, -1, "exceeds output size"},
		{"overflow_aligned_max", alignedMax, 64, math.MaxInt, "overflows int"},
		{"overflow_max_minus_63", math.MaxInt - 63, 128, 256, "overflows int"},
		{"overflow_max_size", 64, math.MaxInt, 256, "overflows int"},
		{"overflow_max_offset_plus_1", math.MaxInt, 1, math.MaxInt, "overflows int"},
		{"exceeds_buf", 64, 128, 128, "exceeds output size"},
	} {
		t.Run("range_"+tc.name, func(t *testing.T) {
			if end, err := CheckedSliceRange(tc.offset, tc.size, tc.bufLen); err == nil {
				t.Fatalf("CheckedSliceRange(%d,%d,%d) unexpectedly succeeded with end=%d", tc.offset, tc.size, tc.bufLen, end)
			} else if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("CheckedSliceRange(%d,%d,%d) err=%q, want substring %q", tc.offset, tc.size, tc.bufLen, err.Error(), tc.wantSub)
			}
		})
	}

	// 3. Runtime / HWX / surface / manifest validation errors
	dir := t.TempDir()
	h17_64_64 := writeStageFile(t, dir, "h17_64_64.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}}))
	h17_128_64 := writeStageFile(t, dir, "h17_128_64.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 128}, {dir: 2, size: 64}}))
	h16_64_64 := writeStageFile(t, dir, "h16_64_64.hwx", buildSyntheticHWX(ChipH16, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}}))
	h17_2in := writeStageFile(t, dir, "h17_2in.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 1, size: 64}, {dir: 2, size: 64}}))

	oobMan := writeStageFile(t, dir, "oob.json", []byte(`{"verification":"semantic","outputs":[{"name":"y0","offset":64,"bytes":64}]}`))
	overflowMan := writeStageFile(t, dir, "overflow.json", []byte(fmt.Sprintf(`{"verification":"semantic","outputs":[{"name":"y0","offset":%d,"bytes":64}]}`, alignedMax)))
	unalignedMan := writeStageFile(t, dir, "unaligned.json", []byte(`{"verification":"semantic","outputs":[{"name":"y0","offset":32,"bytes":32}]}`))
	overlapMan := writeStageFile(t, dir, "overlap.json", []byte(`{"verification":"semantic","outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":0,"bytes":64}]}`))

	baseTr := func() *chainMockTransport {
		return newChainMockTransport(map[string]MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
		}, nil)
	}

	runtimeCases := []struct {
		name     string
		manifest *ChainManifest
		inputs   [][]byte
		wantSub  string
	}{
		{
			name: "mixed_chip_families",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
					{Name: "s1", HWX: h16_64_64, Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s1", Output: 0}},
			},
			wantSub: "mixed chip families",
		},
		{
			name: "stage_input_count_mismatch",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_2in, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
			},
			wantSub: "HWX expects 2 input surfaces",
		},
		{
			name: "stage_to_stage_size_mismatch",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
					{Name: "s1", HWX: h17_128_64, Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s1", Output: 0}},
			},
			wantSub: "surface size 128 != stage \"s0\" output[0] slice size 64",
		},
		{
			name: "graph_input_declared_bytes_mismatch",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 128}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
			},
			wantSub: "declares 128 bytes",
		},
		{
			name: "supplied_input_payload_size_mismatch",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
			},
			inputs:  [][]byte{make([]byte, 32)},
			wantSub: "size mismatch: got 32, expected 64",
		},
		{
			name: "stage_manifest_oob_offset",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Manifest: oobMan, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
			},
			wantSub: "exceeds output size 64",
		},
		{
			name: "stage_manifest_overflow",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Manifest: overflowMan, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
			},
			wantSub: "overflows int",
		},
		{
			name: "stage_manifest_unaligned",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Manifest: unalignedMan, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
			},
			wantSub: "64-byte aligned",
		},
		{
			name: "stage_manifest_overlap",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Manifest: overlapMan, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
			},
			wantSub: "overlap",
		},
		{
			name: "stage_output_index_out_of_range",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
					{Name: "s1", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 1}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s1", Output: 0}},
			},
			wantSub: "has only 1 logical output",
		},
		{
			name: "graph_output_index_out_of_range",
			manifest: &ChainManifest{
				Version: 1,
				Inputs:  []ChainInputSpec{{Name: "x", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
				},
				Outputs: []ChainOutputSpec{{Stage: "s0", Output: 2}},
			},
			wantSub: "has only 1 logical output",
		},
	}

	for _, tc := range runtimeCases {
		t.Run("runtime_"+tc.name, func(t *testing.T) {
			tr := baseTr()
			tc.manifest.Version = ChainManifestVersionV2
			tc.manifest.Kind = ChainKindDAG
			tc.manifest.Verification = ChainVerificationSemantic
			_, _, err := ExecuteChain(tr, tc.manifest, tc.inputs, ChainExecOptions{Runs: 1})
			if err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ExecuteChain(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
				t.Fatalf("ExecuteChain(%s) leaked fds=%d mmaps=%d", tc.name, len(tr.MockTransport.openFDs), len(tr.activeMmaps))
			}
		})
	}

	// 4. ErrNoMatchingDevice propagation
	emptyTr := newChainMockTransport(map[string]MockDeviceSpec{}, nil)
	_, _, err := ExecuteChain(emptyTr, &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: 64}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: h17_64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
		},
		Outputs: []ChainOutputSpec{{Stage: "s0", Output: 0}},
	}, nil, ChainExecOptions{Runs: 1})
	if !errors.Is(err, ErrNoMatchingDevice) {
		t.Fatalf("expected ErrNoMatchingDevice, got %v", err)
	}

	// 5. ChainReport JSON round-trip sanity check
	rawRep, err := json.Marshal(ChainReport{Mode: "copy", StageCount: 1})
	if err != nil || !strings.Contains(string(rawRep), `"stage_count":1`) {
		t.Fatalf("unexpected ChainReport JSON: %s (err=%v)", string(rawRep), err)
	}
}

func fillPatternBytes(buf []byte, seed byte) {
	for i := range buf {
		buf[i] = byte((i*31 + int(seed)*17 + (i >> 8)) & 0xff)
	}
}

func TestParallelCopy(t *testing.T) {
	// 1. Direct slicesOverlap boundary checks.
	arr := make([]byte, 32)
	if slicesOverlap(nil, arr) || slicesOverlap(arr, nil) || slicesOverlap(arr[:0], arr) {
		t.Fatalf("empty slices must not overlap")
	}
	if slicesOverlap(arr[:10], arr[10:20]) || slicesOverlap(arr[10:20], arr[:10]) {
		t.Fatalf("adjacent disjoint slices must not overlap")
	}
	if !slicesOverlap(arr[:11], arr[10:20]) || !slicesOverlap(arr[10:20], arr[:11]) {
		t.Fatalf("1-byte overlapping slices must report overlap")
	}
	if !slicesOverlap(arr, arr) {
		t.Fatalf("identical slices must report overlap")
	}

	// 2. Non-overlapping sizes across small, threshold, large (> 2 MiB), and odd lengths.
	sizeCases := []struct {
		name   string
		dstLen int
		srcLen int
	}{
		{"empty", 0, 0},
		{"tiny_1", 1, 1},
		{"small_17", 17, 17},
		{"below_threshold_64k", 64 << 10, 64 << 10},
		{"exact_threshold_1m", parallelCopyThreshold, parallelCopyThreshold},
		{"threshold_plus_odd", parallelCopyThreshold + 17, parallelCopyThreshold + 17},
		{"large_2m_aligned", 2 << 20, 2 << 20},
		{"large_2m_odd", (2 << 20) + 12345, (2 << 20) + 12345},
		{"dst_shorter_than_src", (2 << 20) + 333, (2 << 20) + 7777},
		{"dst_longer_than_src", (2 << 20) + 7777, (2 << 20) + 333},
	}

	for _, tc := range sizeCases {
		t.Run(tc.name, func(t *testing.T) {
			src := make([]byte, tc.srcLen)
			fillPatternBytes(src, 0x3a)
			dst := make([]byte, tc.dstLen)
			want := make([]byte, tc.dstLen)
			for i := range dst {
				dst[i] = 0xa5
				want[i] = 0xa5
			}

			parallelCopy(dst, src)
			copy(want, src)

			if !bytes.Equal(dst, want) {
				t.Fatalf("parallelCopy mismatch for %s (dstLen=%d srcLen=%d)", tc.name, tc.dstLen, tc.srcLen)
			}
		})
	}

	// 3. Overlapping slices larger than 2 MiB must safely fall back to memmove semantics.
	const overlapSize = (2 << 20) + 8192
	overlapCases := []struct {
		name   string
		dstOff int
		srcOff int
		copyN  int
	}{
		{"identical", 0, 0, overlapSize},
		{"forward_page_aligned", 4096, 0, overlapSize - 4096},
		{"forward_unaligned", 7, 0, overlapSize - 7},
		{"backward_page_aligned", 0, 4096, overlapSize - 4096},
		{"backward_unaligned", 0, 7, overlapSize - 7},
	}
	for _, tc := range overlapCases {
		t.Run("overlap_"+tc.name, func(t *testing.T) {
			gotBuf := make([]byte, overlapSize)
			fillPatternBytes(gotBuf, 0x71)
			wantBuf := append([]byte(nil), gotBuf...)

			parallelCopy(gotBuf[tc.dstOff:tc.dstOff+tc.copyN], gotBuf[tc.srcOff:tc.srcOff+tc.copyN])
			copy(wantBuf[tc.dstOff:tc.dstOff+tc.copyN], wantBuf[tc.srcOff:tc.srcOff+tc.copyN])

			if !bytes.Equal(gotBuf, wantBuf) {
				t.Fatalf("parallelCopy overlap_%s mismatch", tc.name)
			}
		})
	}
}

func TestExecuteChainLargeInterStageRepeatabilityAltAndNoAliasing(t *testing.T) {
	dir := t.TempDir()
	// > 2 MiB inter-stage tensor so both input copy, downstream stage-to-stage copy,
	// and first-run snapshot exercise parallelCopy across CPU cores under -race.
	const surfBytes = (2 << 20) + 4096

	hwx0 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: surfBytes},
		{dir: 2, size: surfBytes},
	})
	hwx1 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: surfBytes},
		{dir: 2, size: surfBytes},
	})
	writeStageFile(t, dir, "s0.hwx", hwx0)
	writeStageFile(t, dir, "s1.hwx", hwx1)

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: surfBytes}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s1", Output: 0}},
		BaseDir: dir,
	}

	inPrimary := make([]byte, surfBytes)
	inAlt := make([]byte, surfBytes)
	fillPatternBytes(inPrimary, 0x11)
	fillPatternBytes(inAlt, 0x99)

	// Fast deterministic transform over the full >2 MiB buffer (keeps -race tests snappy
	// while exercising boundaries and interior offsets across every 4 KiB page).
	applyStage := func(stageIdx int, in []byte) []byte {
		out := make([]byte, len(in))
		copy(out, in)
		xorVal := byte(0x3c)
		if stageIdx == 1 {
			xorVal = 0x5a
		}
		for i := 0; i < len(out); i += 256 {
			out[i] ^= xorVal
		}
		for i := 0; i < 64; i++ {
			out[i] ^= xorVal
			out[len(out)-1-i] ^= xorVal
		}
		return out
	}

	wantPrimary := applyStage(1, applyStage(0, inPrimary))
	wantAlt := applyStage(1, applyStage(0, inAlt))
	wantPrimarySHA := sha256.Sum256(wantPrimary)
	wantAltSHA := sha256.Sum256(wantAlt)

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		return applyStage(stageIdx, inputs[0])
	}

	for _, inPlace := range []bool{false, true} {
		modeName := "copy"
		if inPlace {
			modeName = "in-place"
		}
		t.Run(modeName, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, compute)

			// Warmup=2, Runs=4 => totalRuns=6, so the final iteration (r=5) runs AltInputs.
			// If firstOutputs[0] aliased the stage surface buffer, returned outs[0] would be
			// overwritten by wantAlt instead of preserving wantPrimary.
			outs, rep, err := ExecuteChain(tr, manifest, [][]byte{inPrimary}, ChainExecOptions{
				Warmup:    2,
				Runs:      4,
				InPlace:   inPlace,
				AltInputs: [][]byte{inAlt},
			})
			if err != nil {
				t.Fatalf("ExecuteChain (%s) failed: %v", modeName, err)
			}
			if len(outs) != 1 || !bytes.Equal(outs[0], wantPrimary) {
				t.Fatalf("ExecuteChain (%s) returned output mismatch or aliased alt run", modeName)
			}
			if !rep.Repeatable || rep.Warmup != 2 || rep.Runs != 4 || len(rep.LatenciesMS) != 4 {
				t.Fatalf("unexpected report metadata (%s): %+v", modeName, rep)
			}
			if rep.Outputs[0].OutputSHA256 != hex.EncodeToString(wantPrimarySHA[:]) {
				t.Fatalf("primary SHA mismatch (%s): got %s, want %x", modeName, rep.Outputs[0].OutputSHA256, wantPrimarySHA)
			}
			if rep.Outputs[0].AltOutputSHA256 != hex.EncodeToString(wantAltSHA[:]) {
				t.Fatalf("alt SHA mismatch (%s): got %s, want %x", modeName, rep.Outputs[0].AltOutputSHA256, wantAltSHA)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
				t.Fatalf("resource lifecycle violation (%s): openFDs=%d activeMmaps=%d closedBeforeUnmap=%d",
					modeName, len(tr.MockTransport.openFDs), len(tr.activeMmaps), tr.closedBeforeUnmap)
			}
		})
	}

	// Verify direct comparison catches a 1-byte non-deterministic flip on a later primary run
	// and on a later alt run in the >2 MiB buffer.
	t.Run("non_deterministic_primary", func(t *testing.T) {
		tr := newChainMockTransport(map[string]MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
		}, func(stageIdx int, inputs [][]byte, stageCall int) []byte {
			out := applyStage(stageIdx, inputs[0])
			if stageIdx == 1 && stageCall == 3 { // r=2 (second primary run)
				out[len(out)-3] ^= 0x01
			}
			return out
		})
		if _, _, err := ExecuteChain(tr, manifest, [][]byte{inPrimary}, ChainExecOptions{
			Warmup:    1,
			Runs:      4,
			InPlace:   true,
			AltInputs: [][]byte{inAlt},
		}); err == nil || !strings.Contains(err.Error(), "non-deterministic output") {
			t.Fatalf("expected non-deterministic output error, got %v", err)
		}
	})

	t.Run("non_deterministic_alt", func(t *testing.T) {
		tr := newChainMockTransport(map[string]MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
		}, func(stageIdx int, inputs [][]byte, stageCall int) []byte {
			out := applyStage(stageIdx, inputs[0])
			if stageIdx == 1 && stageCall == 4 { // r=3 (second alt run)
				out[len(out)-5] ^= 0x02
			}
			return out
		})
		if _, _, err := ExecuteChain(tr, manifest, [][]byte{inPrimary}, ChainExecOptions{
			Warmup:    1,
			Runs:      4,
			InPlace:   true,
			AltInputs: [][]byte{inAlt},
		}); err == nil || !strings.Contains(err.Error(), "non-deterministic alt-input") {
			t.Fatalf("expected non-deterministic alt-input error, got %v", err)
		}
	})
}

func TestUnifiedChainV2ValidationRejectsBadVersionKindAndMixedFields(t *testing.T) {
	cases := []struct {
		name    string
		raw     string
		wantSub string
	}{
		{
			name:    "bad_version_3",
			raw:     `{"version":3,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "version 3 unsupported",
		},
		{
			name:    "v2_missing_kind",
			raw:     `{"version":2,"verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "version 2 invalid kind",
		},
		{
			name:    "v2_unknown_kind",
			raw:     `{"version":2,"kind":"pipeline","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid kind",
		},
		{
			name:    "v2_dag_mixed_with_spatial_tile_fields",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}],"border_mode":"zero"}`,
			wantSub: "must not set spatial_tile fields",
		},
		{
			name:    "v2_spatial_tile_mixed_with_dag_fields",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}]}`,
			wantSub: "must not set dag fields",
		},
		{
			name:    "v2_spatial_tile_empty_stages_array",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}],"stages":[]}`,
			wantSub: "must not set dag fields",
		},
		{
			name:    "v2_spatial_tile_empty_inputs_array",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}],"inputs":[]}`,
			wantSub: "must not set dag fields",
		},
		{
			name:    "v2_spatial_tile_empty_outputs_array",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}],"outputs":[]}`,
			wantSub: "must not set dag fields",
		},
		{
			name:    "v2_dag_empty_tiles_array",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}],"tiles":[]}`,
			wantSub: "must not set spatial_tile fields",
		},
		{
			name:    "v2_dag_empty_programs_array",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}],"programs":[]}`,
			wantSub: "must not set spatial_tile fields",
		},
		{
			name:    "v1_dag_rejected",
			raw:     `{"version":1,"inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "version 1 unsupported",
		},
		{
			name:    "v1_spatial_tile_rejected",
			raw:     `{"version":1,"input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "version 1 unsupported",
		},
		{
			name:    "v2_dag_omitted_verification",
			raw:     `{"version":2,"kind":"dag","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_dag_empty_verification",
			raw:     `{"version":2,"kind":"dag","verification":"","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_dag_semantic_post_ptq_rejected",
			raw:     `{"version":2,"kind":"dag","verification":"semantic_post_ptq","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_dag_misspelled_verification",
			raw:     `{"version":2,"kind":"dag","verification":"semantc","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_dag_legacy_hwx_only_verification",
			raw:     `{"version":2,"kind":"dag","verification":"hwx_only","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_spatial_tile_omitted_verification",
			raw:     `{"version":2,"kind":"spatial_tile","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_spatial_tile_semantic_post_ptq_rejected",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic_post_ptq","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_spatial_tile_misspelled_verification",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic_ptq","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: "invalid verification",
		},
		{
			name:    "v2_spatial_tile_edge_border_rejected",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic","border_mode":"edge","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantSub: `border_mode "edge" is unverified`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseChainManifest([]byte(tc.raw), "/tmp"); err == nil {
				t.Fatalf("expected error containing %q, got nil", tc.wantSub)
			} else if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("error = %q, want substring %q", err.Error(), tc.wantSub)
			}
		})
	}
}

func TestChainManifestVerificationLabelsAccepted(t *testing.T) {
	validCases := []struct {
		name         string
		raw          string
		wantKind     string
		wantVerifTag string
	}{
		{
			name:         "dag_semantic",
			raw:          `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantKind:     ChainKindDAG,
			wantVerifTag: ChainVerificationSemantic,
		},
		{
			name:         "spatial_tile_semantic",
			raw:          `{"version":2,"kind":"spatial_tile","verification":"semantic","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}]}`,
			wantKind:     ChainKindSpatialTile,
			wantVerifTag: ChainVerificationSemantic,
		},
	}

	for _, tc := range validCases {
		t.Run(tc.name, func(t *testing.T) {
			m, err := ParseChainManifest([]byte(tc.raw), "/tmp")
			if err != nil {
				t.Fatalf("ParseChainManifest(%s) unexpected error: %v", tc.name, err)
			}
			if m.EffectiveKind() != tc.wantKind || m.Verification != tc.wantVerifTag {
				t.Fatalf("ParseChainManifest(%s) = (kind=%q, verification=%q), want (%q, %q)",
					tc.name, m.EffectiveKind(), m.Verification, tc.wantKind, tc.wantVerifTag)
			}
		})
	}
}

func TestExecuteUnifiedChainV2SingleStageAndMultiStageDAG(t *testing.T) {
	dir := t.TempDir()
	hwx := buildSyntheticHWX(ChipH17, []syntheticSurface{{1, 64}, {2, 64}})
	manBytes := []byte(`{"verification":"semantic","outputs":[{"name":"y","offset":0,"bytes":64}]}`)
	writeStageFile(t, dir, "program.hwx", hwx)
	writeStageFile(t, dir, "manifest.json", manBytes)
	singleJSON := `{
		"version": 2,
		"kind": "dag",
		"verification": "semantic",
		"inputs": [{"name": "x", "bytes": 64}],
		"stages": [{
			"name": "stage_0",
			"hwx": "program.hwx",
			"manifest": "manifest.json",
			"inputs": [{"from": "input", "index": 0}]
		}],
		"outputs": [{"name": "y", "stage": "stage_0", "output": 0}]
	}`
	singlePath := writeStageFile(t, dir, "chain.json", []byte(singleJSON))
	manifest, err := LoadChainManifest(singlePath)
	if err != nil {
		t.Fatalf("LoadChainManifest v2 single-stage failed: %v", err)
	}
	if manifest.EffectiveKind() != ChainKindDAG || manifest.Verification != ChainVerificationSemantic || manifest.OutputCount() != 1 {
		t.Fatalf("unexpected v2 single manifest: %+v", manifest)
	}

	inVals := make([]uint16, 32)
	wantVals := make([]uint16, 32)
	for i := range inVals {
		v := float64(i+1) * 0.25
		inVals[i] = fp16.FromFloat64(v)
		wantVals[i] = fp16.FromFloat64(v * 3.0)
	}
	inBytes := fp16.EncodeLE(inVals)
	wantBytes := fp16.EncodeLE(wantVals)

	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, func(_ int, inputs [][]byte, _ int) []byte {
		vals, _ := fp16.DecodeLE(inputs[0])
		out := make([]uint16, len(vals))
		for i, v := range vals {
			out[i] = fp16.FromFloat64(fp16.ToFloat64(v) * 3.0)
		}
		return fp16.EncodeLE(out)
	})

	zeroULP := 0
	outs, rep, err := ExecuteChain(tr, manifest, [][]byte{inBytes}, ChainExecOptions{
		Runs:     2,
		Expected: [][]byte{wantBytes},
		MaxULP:   &zeroULP,
	})
	if err != nil {
		t.Fatalf("ExecuteChain v2 single-stage failed: %v", err)
	}
	if rep.Kind != ChainKindDAG || rep.Verification != ChainVerificationSemantic || rep.StageCount != 1 {
		t.Fatalf("unexpected v2 single report: %+v", rep)
	}
	if len(outs) != 1 || !bytes.Equal(outs[0], wantBytes) {
		t.Fatalf("v2 single-stage output mismatch")
	}
	if rep.Outputs[0].Comparison == nil || !rep.Outputs[0].Comparison.Passed {
		t.Fatalf("v2 single-stage expected comparison pass: %+v", rep.Outputs[0].Comparison)
	}
}

func TestExecuteUnifiedChainV2SpatialTileAndRunTiledCompat(t *testing.T) {
	dir := t.TempDir()
	const C, fullH, fullW = 2, 8, 8
	const tileH, tileW = 6, 6
	tileRS := ref.AlignUp(tileW*2, 64)
	tileBytes := uint64(C * tileH * tileRS)

	progHwx := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: tileBytes},
		{dir: 2, size: tileBytes},
	})
	writeStageFile(t, dir, "prog_0/program.hwx", progHwx)

	chainJSON := fmt.Sprintf(`{
		"version": 2,
		"kind": "spatial_tile",
		"verification": "semantic",
		"input":  {"name": "x", "c": %d, "h": %d, "w": %d},
		"output": {"name": "y", "c": %d, "h": %d, "w": %d},
		"border_mode": "zero",
		"programs": [
			{"name": "prog_0", "hwx": "prog_0/program.hwx", "in_h": %d, "in_w": %d, "out_h": %d, "out_w": %d}
		],
		"tiles": [
			{"name": "tile_0_0", "program": "prog_0", "in_y0": -1, "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 0, "out_h": 4, "out_w": 4},
			{"name": "tile_0_1", "program": "prog_0", "in_y0": -1, "in_x0": 3,  "crop_y": 1, "crop_x": 1, "out_y0": 0, "out_x0": 4, "out_h": 4, "out_w": 4},
			{"name": "tile_1_0", "program": "prog_0", "in_y0": 3,  "in_x0": -1, "crop_y": 1, "crop_x": 1, "out_y0": 4, "out_x0": 0, "out_h": 4, "out_w": 4},
			{"name": "tile_1_1", "program": "prog_0", "in_y0": 3,  "in_x0": 3,  "crop_y": 1, "crop_x": 1, "out_y0": 4, "out_x0": 4, "out_h": 4, "out_w": 4}
		]
	}`, C, fullH, fullW, C, fullH, fullW, tileH, tileW, tileH, tileW)
	chainPath := writeStageFile(t, dir, "chain.json", []byte(chainJSON))

	// Both LoadChainManifest and backward-compatible LoadTileManifest accept chain.json v2 spatial_tile.
	manifest, err := LoadChainManifest(chainPath)
	if err != nil {
		t.Fatalf("LoadChainManifest v2 spatial_tile failed: %v", err)
	}
	if manifest.EffectiveKind() != ChainKindSpatialTile || manifest.OutputCount() != 1 {
		t.Fatalf("unexpected v2 spatial_tile manifest: %+v", manifest)
	}
	tmCompat, err := LoadTileManifest(chainPath)
	if err != nil {
		t.Fatalf("LoadTileManifest v2 spatial_tile compat failed: %v", err)
	}
	if len(tmCompat.Tiles) != 4 || len(tmCompat.Programs) != 1 {
		t.Fatalf("unexpected compat TileManifest: %+v", tmCompat)
	}
	// LoadTileManifest must reject v2 kind="dag".
	if _, err := ParseTileManifest([]byte(`{"version":2,"kind":"dag","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`), dir); err == nil {
		t.Fatalf("expected ParseTileManifest to reject v2 kind=\"dag\"")
	}

	inT, _ := ref.NewTensor(1, C, fullH, fullW)
	outT, _ := ref.NewTensor(1, C, fullH, fullW)
	for ci := 0; ci < C; ci++ {
		for hi := 0; hi < fullH; hi++ {
			for wi := 0; wi < fullW; wi++ {
				v := float64(ci*7+hi+wi+1) * 0.25
				inT.Data[inT.Index(0, ci, hi, wi)] = fp16.FromFloat64(v)
				outT.Data[outT.Index(0, ci, hi, wi)] = fp16.FromFloat64(v*2.0 + 0.5)
			}
		}
	}
	fullRS := ref.AlignUp(fullW*2, 64)
	inBytes, _ := ref.PackSurface(inT, 0, 0, fullRS, 0)
	wantBytes, _ := ref.PackSurface(outT, 0, 0, fullRS, 0)

	zeroULP := 0
	for _, pipeline := range []bool{false, true} {
		name := "sequential"
		if pipeline {
			name = "pipeline"
		}
		t.Run(name, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, func(_ int, inputs [][]byte, _ int) []byte {
				vals, _ := fp16.DecodeLE(inputs[0])
				out := make([]uint16, len(vals))
				for i, u := range vals {
					out[i] = fp16.FromFloat64(fp16.ToFloat64(u)*2.0 + 0.5)
				}
				return fp16.EncodeLE(out)
			})
			outs, rep, err := ExecuteChain(tr, manifest, [][]byte{inBytes}, ChainExecOptions{
				Runs:     2,
				Warmup:   1,
				Pipeline: pipeline,
				Expected: [][]byte{wantBytes},
				MaxULP:   &zeroULP,
			})
			if err != nil {
				t.Fatalf("ExecuteChain spatial_tile (%s) failed: %v", name, err)
			}
			if rep.Kind != ChainKindSpatialTile || rep.Verification != ChainVerificationSemantic ||
				rep.Pipeline != pipeline || rep.ProgramCount != 1 || rep.TileCount != 4 || rep.StageCount != 4 {
				t.Fatalf("unexpected spatial_tile ChainReport (%s): %+v", name, rep)
			}
			if len(outs) != 1 || !bytes.Equal(outs[0], wantBytes) {
				t.Fatalf("spatial_tile stitched output mismatch (%s)", name)
			}
			if len(rep.Outputs) != 1 || rep.Outputs[0].Comparison == nil || !rep.Outputs[0].Comparison.Passed {
				t.Fatalf("spatial_tile comparison failed (%s): %+v", name, rep.Outputs)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
				t.Fatalf("resource leak (%s): fds=%d mmaps=%d", name, len(tr.MockTransport.openFDs), len(tr.activeMmaps))
			}
		})
	}
}

func TestStageManifestVerificationRejected(t *testing.T) {
	dir := t.TempDir()
	cases := []struct {
		name string
		raw  string
	}{
		{"omitted", `{"outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"empty", `{"verification":"","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"semantic_post_ptq", `{"verification":"semantic_post_ptq","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"hwx_only", `{"verification":"hwx_only","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"unknown", `{"verification":"bogus","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := writeStageFile(t, dir, tc.name+".json", []byte(tc.raw))
			if _, err := LoadStageManifestMeta(p); err == nil || !strings.Contains(err.Error(), "invalid verification") {
				t.Fatalf("LoadStageManifestMeta(%s) err=%v, want substring %q", tc.name, err, "invalid verification")
			}
		})
	}
}

func TestValidateFP16InputsPreconditions(t *testing.T) {
	encode := func(vals ...uint16) []byte {
		return fp16.EncodeLE(vals)
	}
	finiteBuf := encode(0x0000, fp16.FromFloat64(1.5), fp16.FromFloat64(-2.25), 0x7c00, 0xfc00) // +0.0, 1.5, -2.25, +inf, -inf
	negZeroBuf := encode(0x0000, 0x8000, fp16.FromFloat64(1.0))                                 // contains -0.0 (0x8000)
	qNaNBuf := encode(fp16.FromFloat64(1.0), 0x7e00)                                            // quiet NaN
	sNaNBuf := encode(0x7c01, fp16.FromFloat64(1.0))                                            // signaling NaN
	negNaNBuf := encode(fp16.FromFloat64(1.0), 0xfe01)                                          // negative NaN

	// 1. Both flags false -> even NaN / -0.0 pass without error.
	if err := ValidateFP16Inputs([][]byte{qNaNBuf, negZeroBuf}, false, false, "in"); err != nil {
		t.Fatalf("unexpected error when preconditions disabled: %v", err)
	}

	// 2. RequiresNonNaNInputs=true: accepts finite, +0.0, -0.0, +-inf; rejects any NaN.
	if err := ValidateFP16Inputs([][]byte{finiteBuf, negZeroBuf}, true, false, "in"); err != nil {
		t.Fatalf("RequiresNonNaNInputs should accept finite and -0.0: %v", err)
	}
	for _, tc := range []struct {
		name string
		buf  []byte
	}{
		{"qNaN", qNaNBuf},
		{"sNaN", sNaNBuf},
		{"negNaN", negNaNBuf},
	} {
		t.Run("non_nan_"+tc.name, func(t *testing.T) {
			if err := ValidateFP16Inputs([][]byte{finiteBuf, tc.buf}, true, false, "input"); err == nil || !strings.Contains(err.Error(), "FP16 NaN") {
				t.Fatalf("expected FP16 NaN rejection for %s, got %v", tc.name, err)
			}
		})
	}

	// 3. RequiresNeNormInputs=true: accepts finite, +0.0, +-inf; rejects -0.0 AND any NaN.
	if err := ValidateFP16Inputs([][]byte{finiteBuf}, false, true, "in"); err != nil {
		t.Fatalf("RequiresNeNormInputs should accept finite and +0.0: %v", err)
	}
	if err := ValidateFP16Inputs([][]byte{negZeroBuf}, false, true, "input"); err == nil || !strings.Contains(err.Error(), "-0.0") {
		t.Fatalf("expected FP16 -0.0 rejection when RequiresNeNormInputs=true, got %v", err)
	}
	for _, tc := range []struct {
		name string
		buf  []byte
	}{
		{"qNaN", qNaNBuf},
		{"sNaN", sNaNBuf},
		{"negNaN", negNaNBuf},
	} {
		t.Run("ne_norm_"+tc.name, func(t *testing.T) {
			if err := ValidateFP16Inputs([][]byte{tc.buf}, false, true, "input"); err == nil || !strings.Contains(err.Error(), "FP16 NaN") {
				t.Fatalf("expected FP16 NaN rejection for %s when RequiresNeNormInputs=true, got %v", tc.name, err)
			}
		})
	}

	// 4. Odd byte length rejected when checking is enabled.
	if err := ValidateFP16Inputs([][]byte{{0x00, 0x00, 0x00}}, true, false, "input"); err == nil || !strings.Contains(err.Error(), "multiple of 2") {
		t.Fatalf("expected odd byte length rejection, got %v", err)
	}
}

func TestExecuteChainFP16PreconditionEnforcement(t *testing.T) {
	dir := t.TempDir()
	hwx := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}})
	writeStageFile(t, dir, "s0.hwx", hwx)

	stageNonNaNMan := writeStageFile(t, dir, "s0_non_nan.json", []byte(`{
		"verification": "semantic",
		"requires_non_nan_inputs": true,
		"outputs": [{"name": "y", "offset": 0, "bytes": 64}]
	}`))
	stageNeNormMan := writeStageFile(t, dir, "s0_ne_norm.json", []byte(`{
		"verification": "semantic",
		"requires_ne_norm_inputs": true,
		"outputs": [{"name": "y", "offset": 0, "bytes": 64}]
	}`))

	makeBuf := func(firstElem uint16) []byte {
		vals := make([]uint16, 32)
		vals[0] = firstElem
		for i := 1; i < len(vals); i++ {
			vals[i] = fp16.FromFloat64(1.0)
		}
		return fp16.EncodeLE(vals)
	}
	cleanBuf := makeBuf(fp16.FromFloat64(0.5))
	negZeroBuf := makeBuf(0x8000)
	nanBuf := makeBuf(0x7e00)

	mkManifest := func(reqNonNaN, reqNeNorm bool, stageMan string) *ChainManifest {
		return &ChainManifest{
			Version:              ChainManifestVersionV2,
			Kind:                 ChainKindDAG,
			Verification:         ChainVerificationSemantic,
			RequiresNonNaNInputs: reqNonNaN,
			RequiresNeNormInputs: reqNeNorm,
			Inputs:               []ChainInputSpec{{Name: "x", Bytes: 64}},
			Stages: []ChainStageSpec{{
				Name:     "s0",
				HWX:      "s0.hwx",
				Manifest: stageMan,
				Inputs:   []ChainStageInputSource{{From: "input", Index: 0}},
			}},
			Outputs: []ChainOutputSpec{{Name: "y", Stage: "s0", Output: 0}},
			BaseDir: dir,
		}
	}

	cases := []struct {
		name     string
		manifest *ChainManifest
		input    []byte
		altInput []byte
		wantSub  string
	}{
		{
			name:     "manifest_non_nan_rejects_nan_primary",
			manifest: mkManifest(true, false, ""),
			input:    nanBuf,
			wantSub:  "FP16 NaN",
		},
		{
			name:     "manifest_non_nan_rejects_nan_alt",
			manifest: mkManifest(true, false, ""),
			input:    cleanBuf,
			altInput: nanBuf,
			wantSub:  "graph alt-input[0] contains FP16 NaN",
		},
		{
			name:     "manifest_ne_norm_rejects_neg_zero_primary",
			manifest: mkManifest(false, true, ""),
			input:    negZeroBuf,
			wantSub:  "FP16 -0.0",
		},
		{
			name:     "manifest_ne_norm_rejects_nan_primary",
			manifest: mkManifest(false, true, ""),
			input:    nanBuf,
			wantSub:  "FP16 NaN",
		},
		{
			name:     "manifest_ne_norm_rejects_neg_zero_alt",
			manifest: mkManifest(false, true, ""),
			input:    cleanBuf,
			altInput: negZeroBuf,
			wantSub:  "graph alt-input[0] contains FP16 -0.0",
		},
		{
			name:     "stage_manifest_non_nan_propagates_and_rejects_nan",
			manifest: mkManifest(false, false, stageNonNaNMan),
			input:    nanBuf,
			wantSub:  "FP16 NaN",
		},
		{
			name:     "stage_manifest_ne_norm_propagates_and_rejects_neg_zero",
			manifest: mkManifest(false, false, stageNeNormMan),
			input:    negZeroBuf,
			wantSub:  "FP16 -0.0",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, nil)
			opts := ChainExecOptions{Runs: 1}
			if tc.altInput != nil {
				opts.Runs = 2
				opts.AltInputs = [][]byte{tc.altInput}
			}
			_, _, err := ExecuteChain(tr, tc.manifest, [][]byte{tc.input}, opts)
			if err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ExecuteChain(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
			if tr.OpenCalls != 0 || tr.LoadCalls != 0 || tr.execCount != 0 || len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
				t.Fatalf("ExecuteChain(%s) must reject invalid FP16 input before opening/loading/execing device (opens=%d loads=%d execs=%d openFDs=%d mmaps=%d)",
					tc.name, tr.OpenCalls, tr.LoadCalls, tr.execCount, len(tr.MockTransport.openFDs), len(tr.activeMmaps))
			}
		})
	}
}

func TestExecuteChainStaticConstantsCopyAndInPlace(t *testing.T) {
	dir := t.TempDir()
	// Stage 0: 2 input surfaces (64B runtime + 64B static const) -> 64B output
	// Stage 1: 2 input surfaces (64B from stage 0 + 128B static const surface with exact 128B slice) -> 64B output
	hwx0 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 1, size: 64},
		{dir: 2, size: 64},
	})
	hwx1 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 1, size: 128},
		{dir: 2, size: 64},
	})
	writeStageFile(t, dir, "s0/program.hwx", hwx0)
	writeStageFile(t, dir, "s1/program.hwx", hwx1)

	constBlob := make([]byte, 192)
	for i := 0; i < 64; i++ {
		constBlob[i] = byte(0x10 + i)     // stage 0 const slice [0, 64)
		constBlob[64+i] = byte(0x80 + i)  // stage 1 const slice first half [64, 128)
		constBlob[128+i] = byte(0x40 + i) // stage 1 const slice second half [128, 192)
	}
	writeStageFile(t, dir, "constants.bin", constBlob)

	manifestJSON := `{
		"version": 2,
		"kind": "dag",
		"verification": "semantic",
		"inputs": [{"name": "x", "bytes": 64}],
		"constants": "constants.bin",
		"constants_bytes": 192,
		"stages": [
			{
				"name": "s0",
				"hwx": "s0/program.hwx",
				"inputs": [
					{"from": "input", "index": 0},
					{"from": "const", "offset": 0, "bytes": 64}
				]
			},
			{
				"name": "s1",
				"hwx": "s1/program.hwx",
				"inputs": [
					{"from": "stage", "stage": "s0", "output": 0},
					{"from": "const", "offset": 64, "bytes": 128}
				]
			}
		],
		"outputs": [{"name": "y", "stage": "s1", "output": 0}]
	}`
	manifestPath := writeStageFile(t, dir, "chain.json", []byte(manifestJSON))
	manifest, err := LoadChainManifest(manifestPath)
	if err != nil {
		t.Fatalf("LoadChainManifest: %v", err)
	}

	inData := make([]byte, 64)
	wantOut := make([]byte, 64)
	for i := range inData {
		inData[i] = byte(i + 3)
		wantOut[i] = inData[i] + constBlob[i] + constBlob[64+i] + constBlob[128+i]
	}

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		if len(inputs) != 2 {
			t.Fatalf("stage %d expected 2 inputs, got %d", stageIdx, len(inputs))
		}
		out := make([]byte, 64)
		if stageIdx == 1 {
			if len(inputs[1]) != 128 {
				t.Fatalf("stage 1 const surface expected 128 bytes, got %d", len(inputs[1]))
			}
			for i := 0; i < 64; i++ {
				out[i] = inputs[0][i] + inputs[1][i] + inputs[1][64+i]
			}
			return out
		}
		for i := 0; i < 64; i++ {
			out[i] = inputs[0][i] + inputs[1][i]
		}
		return out
	}

	for _, inPlace := range []bool{false, true} {
		mode := "copy"
		if inPlace {
			mode = "in-place"
		}
		t.Run(mode, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, compute)
			outs, rep, err := ExecuteChain(tr, manifest, [][]byte{inData}, ChainExecOptions{
				Warmup:  1,
				Runs:    3,
				InPlace: inPlace,
			})
			if err != nil {
				t.Fatalf("ExecuteChain (%s) with constants failed: %v", mode, err)
			}
			if len(outs) != 1 || !bytes.Equal(outs[0], wantOut) {
				t.Fatalf("ExecuteChain (%s) output mismatch", mode)
			}
			if !rep.Repeatable || rep.StageCount != 2 || len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
				t.Fatalf("unexpected report/resources (%s): rep=%+v openFDs=%d mmaps=%d",
					mode, rep, len(tr.MockTransport.openFDs), len(tr.activeMmaps))
			}
		})
	}
}

func TestChainConstantsValidationErrors(t *testing.T) {
	cases := []struct {
		name    string
		raw     string
		wantSub string
	}{
		{
			name:    "constants_without_bytes",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants":"constants.bin","stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "positive constants_bytes",
		},
		{
			name:    "constants_bytes_without_path",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants_bytes":64,"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "requires constants path",
		},
		{
			name:    "negative_constants_bytes",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants":"constants.bin","constants_bytes":-64,"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "non-negative",
		},
		{
			name:    "const_input_without_constants_file",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"const","offset":0,"bytes":64}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "requires top-level constants file",
		},
		{
			name:    "const_input_unaligned_offset",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants":"constants.bin","constants_bytes":128,"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"const","offset":32,"bytes":64}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "64-byte aligned",
		},
		{
			name:    "const_input_out_of_bounds",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants":"constants.bin","constants_bytes":64,"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"const","offset":64,"bytes":64}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "out of constants_bytes",
		},
		{
			name:    "const_input_forbids_index",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants":"constants.bin","constants_bytes":64,"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"const","index":1,"offset":0,"bytes":64}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set index",
		},
		{
			name:    "input_forbids_offset",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0,"offset":64}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set stage, output, offset, bytes, or slots",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseChainManifest([]byte(tc.raw), t.TempDir()); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ParseChainManifest(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
		})
	}

	// Missing constants.bin or size mismatch must fail before opening /dev/accel.
	dir := t.TempDir()
	hwx := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 1, size: 64}, {dir: 2, size: 64}})
	writeStageFile(t, dir, "s0.hwx", hwx)
	manifest := &ChainManifest{
		Version:        ChainManifestVersionV2,
		Kind:           ChainKindDAG,
		Verification:   ChainVerificationSemantic,
		Inputs:         []ChainInputSpec{{Name: "x", Bytes: 64}},
		Constants:      "constants.bin",
		ConstantsBytes: 128,
		Stages: []ChainStageSpec{{
			Name: "s0",
			HWX:  "s0.hwx",
			Inputs: []ChainStageInputSource{
				{From: "input", Index: 0},
				{From: "const", Offset: 0, Bytes: 64},
			},
		}},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s0", Output: 0}},
		BaseDir: dir,
	}

	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, nil)
	if _, _, err := ExecuteChain(tr, manifest, [][]byte{make([]byte, 64)}, ChainExecOptions{Runs: 1}); err == nil || !strings.Contains(err.Error(), "read chain constants") {
		t.Fatalf("expected missing constants.bin error, got %v", err)
	}
	if tr.OpenCalls != 0 {
		t.Fatalf("missing constants.bin opened device %d times", tr.OpenCalls)
	}

	writeStageFile(t, dir, "constants.bin", make([]byte, 64)) // shorter than constants_bytes=128
	if _, _, err := ExecuteChain(tr, manifest, [][]byte{make([]byte, 64)}, ChainExecOptions{Runs: 1}); err == nil || !strings.Contains(err.Error(), "size 64 != manifest constants_bytes 128") {
		t.Fatalf("expected constants.bin size mismatch error, got %v", err)
	}
	if tr.OpenCalls != 0 {
		t.Fatalf("size-mismatched constants.bin opened device %d times", tr.OpenCalls)
	}

	// Const slice larger than HWX surface size must fail closed with zero fd leaks.
	writeStageFile(t, dir, "constants.bin", make([]byte, 128))
	manifest.Stages[0].Inputs[1].Bytes = 128 // HWX surface 1 is only 64B
	if _, _, err := ExecuteChain(tr, manifest, [][]byte{make([]byte, 64)}, ChainExecOptions{Runs: 1}); err == nil || !strings.Contains(err.Error(), "const slice bytes 128 != HWX surface size 64") {
		t.Fatalf("expected const slice > surface size error, got %v", err)
	}
	if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
		t.Fatalf("resource leak after const slice > surface size error: openFDs=%d mmaps=%d", len(tr.MockTransport.openFDs), len(tr.activeMmaps))
	}

	// Const slice smaller than HWX surface size must also fail closed (no silent zero-fill) with zero fd leaks.
	hwx128 := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 1, size: 128}, {dir: 2, size: 64}})
	writeStageFile(t, dir, "s0_128.hwx", hwx128)
	manifest.Stages[0].HWX = "s0_128.hwx"
	manifest.Stages[0].Inputs[1].Bytes = 64 // HWX surface 1 is 128B
	if _, _, err := ExecuteChain(tr, manifest, [][]byte{make([]byte, 64)}, ChainExecOptions{Runs: 1}); err == nil || !strings.Contains(err.Error(), "const slice bytes 64 != HWX surface size 128") {
		t.Fatalf("expected const slice < surface size error, got %v", err)
	}
	if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
		t.Fatalf("resource leak after const slice < surface size error: openFDs=%d mmaps=%d", len(tr.MockTransport.openFDs), len(tr.activeMmaps))
	}
}

func TestExecuteChainPackedRuntimeInputs(t *testing.T) {
	dir := t.TempDir()
	// Stage 0: 1 input (64B) -> 192B packed output with 2 slots:
	//   output[0] at [0..64), gap [64..128), output[1] at [128..192).
	hwx0 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 2, size: 192},
	})
	// Stage 1: 3 physical inputs:
	//   surf 0 (dedicated 128B): graph input 1
	//   surf 1 (packed 320B): s0 output[1] @ 0 (64B), zero gap @ 64..128,
	//                         graph input 2 @ 128 (64B), graph input 3 @ 192 (64B),
	//                         zero tail @ 256..320
	//   surf 2 (const 64B): constants.bin [0..64)
	hwx1 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 128},
		{dir: 1, size: 320},
		{dir: 1, size: 64},
		{dir: 2, size: 64},
	})
	writeStageFile(t, dir, "s0.hwx", hwx0)
	writeStageFile(t, dir, "s1.hwx", hwx1)
	writeStageFile(t, dir, "s0_manifest.json", []byte(`{
		"verification": "semantic",
		"outputs": [
			{"name": "skip0", "offset": 0, "bytes": 64},
			{"name": "skip1", "offset": 128, "bytes": 64}
		]
	}`))
	constData := make([]byte, 64)
	fillPatternBytes(constData, 0x5c)
	writeStageFile(t, dir, "constants.bin", constData)

	rawManifest := `{
		"version": 2,
		"kind": "dag",
		"verification": "semantic",
		"inputs": [
			{"name": "x0", "bytes": 64},
			{"name": "x1", "bytes": 128},
			{"name": "x2", "bytes": 64},
			{"name": "x3", "bytes": 64}
		],
		"constants": "constants.bin",
		"constants_bytes": 64,
		"stages": [
			{
				"name": "s0",
				"hwx": "s0.hwx",
				"manifest": "s0_manifest.json",
				"inputs": [{"from": "input", "index": 0}]
			},
			{
				"name": "s1",
				"hwx": "s1.hwx",
				"inputs": [
					{"from": "input", "index": 1},
					{
						"from": "packed",
						"slots": [
							{"from": "stage", "stage": "s0", "output": 1, "dst_offset": 0, "bytes": 64},
							{"from": "input", "index": 2, "dst_offset": 128, "bytes": 64},
							{"from": "input", "index": 3, "dst_offset": 192, "bytes": 64}
						]
					},
					{"from": "const", "offset": 0, "bytes": 64}
				]
			}
		],
		"outputs": [{"name": "y", "stage": "s1", "output": 0}]
	}`
	manifest, err := ParseChainManifest([]byte(rawManifest), dir)
	if err != nil {
		t.Fatalf("ParseChainManifest packed failed: %v", err)
	}

	makeInputs := func(seed byte) [][]byte {
		x0 := make([]byte, 64)
		x1 := make([]byte, 128)
		x2 := make([]byte, 64)
		x3 := make([]byte, 64)
		fillPatternBytes(x0, seed+1)
		fillPatternBytes(x1, seed+2)
		fillPatternBytes(x2, seed+3)
		fillPatternBytes(x3, seed+4)
		return [][]byte{x0, x1, x2, x3}
	}
	inPrimary := makeInputs(0x10)
	inAlt := makeInputs(0x70)

	expectedOut := func(ins [][]byte) []byte {
		s0Out1 := make([]byte, 64)
		for i := 0; i < 64; i++ {
			s0Out1[i] = ins[0][i] ^ 0x33
		}
		out := make([]byte, 64)
		for i := 0; i < 64; i++ {
			out[i] = ins[1][i] ^ ins[1][i+64] ^ s0Out1[i] ^ ins[2][i] ^ ins[3][i] ^ constData[i]
		}
		return out
	}
	wantPrimary := expectedOut(inPrimary)
	wantAlt := expectedOut(inAlt)
	wantPrimarySHA := sha256.Sum256(wantPrimary)
	wantAltSHA := sha256.Sum256(wantAlt)

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		if stageIdx == 0 {
			out := make([]byte, 192)
			for i := 0; i < 64; i++ {
				out[i] = inputs[0][i] ^ 0x11
				out[64+i] = 0xee // non-zero gap in stage 0 output
				out[128+i] = inputs[0][i] ^ 0x33
			}
			return out
		}
		if len(inputs) != 3 || len(inputs[0]) != 128 || len(inputs[1]) != 320 || len(inputs[2]) != 64 {
			t.Errorf("unexpected stage 1 input sizes: count=%d", len(inputs))
			return make([]byte, 64)
		}
		// Packed input surface alignment gap [64..128) and tail padding [256..320) must be zero.
		for i := 64; i < 128; i++ {
			if inputs[1][i] != 0 {
				t.Errorf("packed surface gap byte[%d]=0x%02x, want 0x00", i, inputs[1][i])
				break
			}
		}
		for i := 256; i < 320; i++ {
			if inputs[1][i] != 0 {
				t.Errorf("packed surface tail byte[%d]=0x%02x, want 0x00", i, inputs[1][i])
				break
			}
		}
		out := make([]byte, 64)
		for i := 0; i < 64; i++ {
			out[i] = inputs[0][i] ^ inputs[0][i+64] ^ inputs[1][i] ^ inputs[1][128+i] ^ inputs[1][192+i] ^ inputs[2][i]
		}
		return out
	}

	for _, inPlace := range []bool{false, true} {
		mode := "copy"
		if inPlace {
			mode = "in-place"
		}
		t.Run(mode, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, compute)
			outs, rep, err := ExecuteChain(tr, manifest, inPrimary, ChainExecOptions{
				Warmup:    1,
				Runs:      4,
				InPlace:   inPlace,
				AltInputs: inAlt,
			})
			if err != nil {
				t.Fatalf("ExecuteChain (%s) packed failed: %v", mode, err)
			}
			if len(outs) != 1 || !bytes.Equal(outs[0], wantPrimary) {
				t.Fatalf("ExecuteChain (%s) packed primary output mismatch", mode)
			}
			if !rep.Repeatable || rep.StageCount != 2 || len(rep.LatenciesMS) != 4 {
				t.Fatalf("unexpected report (%s): %+v", mode, rep)
			}
			if rep.Outputs[0].OutputSHA256 != hex.EncodeToString(wantPrimarySHA[:]) {
				t.Fatalf("primary SHA mismatch (%s): got %s, want %x", mode, rep.Outputs[0].OutputSHA256, wantPrimarySHA)
			}
			if rep.Outputs[0].AltOutputSHA256 != hex.EncodeToString(wantAltSHA[:]) {
				t.Fatalf("alt SHA mismatch (%s): got %s, want %x", mode, rep.Outputs[0].AltOutputSHA256, wantAltSHA)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
				t.Fatalf("resource lifecycle violation (%s): openFDs=%d activeMmaps=%d closedBeforeUnmap=%d",
					mode, len(tr.MockTransport.openFDs), len(tr.activeMmaps), tr.closedBeforeUnmap)
			}
		})
	}
}

func TestChainPackedInputsValidationErrors(t *testing.T) {
	alignedMax := (math.MaxInt / 64) * 64
	parseCases := []struct {
		name    string
		raw     string
		wantSub string
	}{
		{
			name:    "packed_empty_slots",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "at least 1 slot",
		},
		{
			name:    "packed_forbids_index",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","index":1,"slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set index, stage, output, offset, or bytes",
		},
		{
			name:    "packed_forbids_stage",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","stage":"s0","slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set index, stage, output, offset, or bytes",
		},
		{
			name:    "packed_forbids_offset",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","offset":64,"slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set index, stage, output, offset, or bytes",
		},
		{
			name:    "packed_forbids_bytes",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","bytes":64,"slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set index, stage, output, offset, or bytes",
		},
		{
			name:    "input_forbids_slots",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0,"slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set stage, output, offset, bytes, or slots",
		},
		{
			name:    "stage_forbids_slots",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]},{"name":"s1","hwx":"b.hwx","inputs":[{"from":"stage","stage":"s0","slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s1"}]}`,
			wantSub: "must not set index, offset, bytes, or slots",
		},
		{
			name:    "const_forbids_slots",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants":"c.bin","constants_bytes":64,"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"const","offset":0,"bytes":64,"slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set index, stage, output, or slots",
		},
		{
			name:    "packed_slot_nested_packed",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"packed","dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid from",
		},
		{
			name:    "packed_slot_const_forbidden",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"constants":"c.bin","constants_bytes":64,"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"const","dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "invalid from",
		},
		{
			name:    "packed_slot_unknown_field",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64,"bogus":1}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "unknown field",
		},
		{
			name:    "packed_slot_negative_dst_offset",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":-64,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "64-byte aligned",
		},
		{
			name:    "packed_slot_unaligned_dst_offset",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":32,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "64-byte aligned",
		},
		{
			name:    "packed_slot_zero_bytes",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":0,"bytes":0}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "positive",
		},
		{
			name:    "packed_slot_overflow",
			raw:     fmt.Sprintf(`{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":%d,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`, alignedMax),
			wantSub: "overflows int",
		},
		{
			name:    "packed_slot_overlap",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"},{"name":"y"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":0,"bytes":128},{"from":"input","index":1,"dst_offset":64,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "overlaps or precedes",
		},
		{
			name:    "packed_slot_non_monotonic",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"},{"name":"y"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":128,"bytes":64},{"from":"input","index":1,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "overlaps or precedes",
		},
		{
			name:    "packed_slot_input_oob_index",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":2,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "out of range",
		},
		{
			name:    "packed_slot_input_forbids_stage",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"stage":"s0","dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "must not set stage or output",
		},
		{
			name:    "packed_slot_stage_self_cycle",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"stage","stage":"s0","dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s0"}]}`,
			wantSub: "cannot reference itself",
		},
		{
			name:    "packed_slot_stage_forward_ref",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"stage","stage":"s1","dst_offset":0,"bytes":64}]}]},{"name":"s1","hwx":"b.hwx","inputs":[{"from":"input","index":0}]}],"outputs":[{"stage":"s1"}]}`,
			wantSub: "topological order",
		},
		{
			name:    "packed_slot_stage_forbids_index",
			raw:     `{"version":2,"kind":"dag","verification":"semantic","inputs":[{"name":"x"}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"input","index":0}]},{"name":"s1","hwx":"b.hwx","inputs":[{"from":"packed","slots":[{"from":"stage","stage":"s0","index":1,"dst_offset":0,"bytes":64}]}]}],"outputs":[{"stage":"s1"}]}`,
			wantSub: "must not set index",
		},
		{
			name:    "spatial_tile_forbids_packed_stages",
			raw:     `{"version":2,"kind":"spatial_tile","verification":"semantic","input":{"c":1,"h":4,"w":4},"output":{"c":1,"h":4,"w":4},"programs":[{"name":"p","hwx":"a.hwx","in_h":4,"in_w":4,"out_h":4,"out_w":4}],"tiles":[{"program":"p","out_h":4,"out_w":4}],"stages":[{"name":"s0","hwx":"a.hwx","inputs":[{"from":"packed","slots":[{"from":"input","index":0,"dst_offset":0,"bytes":64}]}]}]}`,
			wantSub: "must not set dag fields",
		},
	}

	for _, tc := range parseCases {
		t.Run("parse_"+tc.name, func(t *testing.T) {
			if _, err := ParseChainManifest([]byte(tc.raw), t.TempDir()); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ParseChainManifest(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
		})
	}

	// Runtime validation errors for packed slots (must fail closed with zero FD/mmap leaks).
	dir := t.TempDir()
	h64_64 := writeStageFile(t, dir, "h64_64.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}}))
	h128_64 := writeStageFile(t, dir, "h128_64.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 128}, {dir: 2, size: 64}}))

	runtimeCases := []struct {
		name     string
		manifest *ChainManifest
		inputs   [][]byte
		wantSub  string
	}{
		{
			name: "slot_oob_physical_surface",
			manifest: &ChainManifest{
				Version:      ChainManifestVersionV2,
				Kind:         ChainKindDAG,
				Verification: ChainVerificationSemantic,
				Inputs:       []ChainInputSpec{{Name: "x0", Bytes: 64}, {Name: "x1", Bytes: 64}},
				Stages: []ChainStageSpec{{
					Name: "s0",
					HWX:  h128_64,
					Inputs: []ChainStageInputSource{{
						From: "packed",
						Slots: []ChainPackedInputSlot{
							{From: "input", Index: 0, DstOffset: 0, Bytes: 64},
							{From: "input", Index: 1, DstOffset: 128, Bytes: 64},
						},
					}},
				}},
				Outputs: []ChainOutputSpec{{Name: "y", Stage: "s0", Output: 0}},
			},
			inputs:  [][]byte{make([]byte, 64), make([]byte, 64)},
			wantSub: "exceeds output size 128",
		},
		{
			name: "slot_graph_input_bytes_mismatch",
			manifest: &ChainManifest{
				Version:      ChainManifestVersionV2,
				Kind:         ChainKindDAG,
				Verification: ChainVerificationSemantic,
				Inputs:       []ChainInputSpec{{Name: "x0", Bytes: 128}},
				Stages: []ChainStageSpec{{
					Name: "s0",
					HWX:  h128_64,
					Inputs: []ChainStageInputSource{{
						From:  "packed",
						Slots: []ChainPackedInputSlot{{From: "input", Index: 0, DstOffset: 0, Bytes: 64}},
					}},
				}},
				Outputs: []ChainOutputSpec{{Name: "y", Stage: "s0", Output: 0}},
			},
			inputs:  [][]byte{make([]byte, 128)},
			wantSub: "declares 128 bytes",
		},
		{
			name: "slot_stage_output_bytes_mismatch",
			manifest: &ChainManifest{
				Version:      ChainManifestVersionV2,
				Kind:         ChainKindDAG,
				Verification: ChainVerificationSemantic,
				Inputs:       []ChainInputSpec{{Name: "x0", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
					{
						Name: "s1",
						HWX:  h128_64,
						Inputs: []ChainStageInputSource{{
							From:  "packed",
							Slots: []ChainPackedInputSlot{{From: "stage", Stage: "s0", Output: 0, DstOffset: 0, Bytes: 128}},
						}},
					},
				},
				Outputs: []ChainOutputSpec{{Name: "y", Stage: "s1", Output: 0}},
			},
			inputs:  [][]byte{make([]byte, 64)},
			wantSub: "bytes 128 != stage \"s0\" output[0] slice size 64",
		},
		{
			name: "slot_stage_output_index_oob",
			manifest: &ChainManifest{
				Version:      ChainManifestVersionV2,
				Kind:         ChainKindDAG,
				Verification: ChainVerificationSemantic,
				Inputs:       []ChainInputSpec{{Name: "x0", Bytes: 64}},
				Stages: []ChainStageSpec{
					{Name: "s0", HWX: h64_64, Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
					{
						Name: "s1",
						HWX:  h128_64,
						Inputs: []ChainStageInputSource{{
							From:  "packed",
							Slots: []ChainPackedInputSlot{{From: "stage", Stage: "s0", Output: 1, DstOffset: 0, Bytes: 64}},
						}},
					},
				},
				Outputs: []ChainOutputSpec{{Name: "y", Stage: "s1", Output: 0}},
			},
			inputs:  [][]byte{make([]byte, 64)},
			wantSub: "has only 1 logical output",
		},
	}

	for _, tc := range runtimeCases {
		t.Run("runtime_"+tc.name, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, nil)
			_, _, err := ExecuteChain(tr, tc.manifest, tc.inputs, ChainExecOptions{Runs: 1})
			if err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("ExecuteChain(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 {
				t.Fatalf("ExecuteChain(%s) leaked fds=%d mmaps=%d", tc.name, len(tr.MockTransport.openFDs), len(tr.activeMmaps))
			}
		})
	}
}

func TestPreparedChainMultiStepPackedConstMultiOutput(t *testing.T) {
	dir := t.TempDir()
	// Stage 0: 1 input (64B) -> 192B packed output:
	//   output[0] "skip0" at [0..64) (also exported as graph output 1)
	//   gap [64..128)
	//   output[1] "skip1" at [128..192) (fed into stage 1 packed surface)
	hwx0 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 2, size: 192},
	})
	// Stage 1: 3 physical inputs (>3 logical graph inputs via from="packed"):
	//   surf 0 (dedicated 128B): graph input 1
	//   surf 1 (packed 320B): s0 output[1] @ 0 (64B), zero gap @ 64..128,
	//                         graph input 2 @ 128 (64B), graph input 3 @ 192 (64B),
	//                         zero tail @ 256..320
	//   surf 2 (const 64B): constants.bin [0..64)
	hwx1 := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 128},
		{dir: 1, size: 320},
		{dir: 1, size: 64},
		{dir: 2, size: 64},
	})
	writeStageFile(t, dir, "s0.hwx", hwx0)
	writeStageFile(t, dir, "s1.hwx", hwx1)
	writeStageFile(t, dir, "s0_manifest.json", []byte(`{
		"verification": "semantic",
		"outputs": [
			{"name": "skip0", "offset": 0, "bytes": 64},
			{"name": "skip1", "offset": 128, "bytes": 64}
		]
	}`))
	constData := make([]byte, 64)
	fillPatternBytes(constData, 0x5c)
	writeStageFile(t, dir, "constants.bin", constData)

	rawManifest := `{
		"version": 2,
		"kind": "dag",
		"verification": "semantic",
		"inputs": [
			{"name": "x0", "bytes": 64},
			{"name": "x1", "bytes": 128},
			{"name": "x2", "bytes": 64},
			{"name": "x3", "bytes": 64}
		],
		"constants": "constants.bin",
		"constants_bytes": 64,
		"stages": [
			{
				"name": "s0",
				"hwx": "s0.hwx",
				"manifest": "s0_manifest.json",
				"inputs": [{"from": "input", "index": 0}]
			},
			{
				"name": "s1",
				"hwx": "s1.hwx",
				"inputs": [
					{"from": "input", "index": 1},
					{
						"from": "packed",
						"slots": [
							{"from": "stage", "stage": "s0", "output": 1, "dst_offset": 0, "bytes": 64},
							{"from": "input", "index": 2, "dst_offset": 128, "bytes": 64},
							{"from": "input", "index": 3, "dst_offset": 192, "bytes": 64}
						]
					},
					{"from": "const", "offset": 0, "bytes": 64}
				]
			}
		],
		"outputs": [
			{"name": "y_main", "stage": "s1", "output": 0},
			{"name": "y_skip", "stage": "s0", "output": 0}
		]
	}`
	manifest, err := ParseChainManifest([]byte(rawManifest), dir)
	if err != nil {
		t.Fatalf("ParseChainManifest: %v", err)
	}

	makeInputs := func(seed byte) [][]byte {
		x0 := make([]byte, 64)
		x1 := make([]byte, 128)
		x2 := make([]byte, 64)
		x3 := make([]byte, 64)
		fillPatternBytes(x0, seed+1)
		fillPatternBytes(x1, seed+2)
		fillPatternBytes(x2, seed+3)
		fillPatternBytes(x3, seed+4)
		return [][]byte{x0, x1, x2, x3}
	}

	expectedOuts := func(ins [][]byte) (wantMain, wantSkip []byte) {
		wantSkip = make([]byte, 64)
		s0Out1 := make([]byte, 64)
		for i := 0; i < 64; i++ {
			wantSkip[i] = ins[0][i] ^ 0x11
			s0Out1[i] = ins[0][i] ^ 0x33
		}
		wantMain = make([]byte, 64)
		for i := 0; i < 64; i++ {
			wantMain[i] = ins[1][i] ^ ins[1][i+64] ^ s0Out1[i] ^ ins[2][i] ^ ins[3][i] ^ constData[i]
		}
		return wantMain, wantSkip
	}

	compute := func(stageIdx int, inputs [][]byte, _ int) []byte {
		if stageIdx == 0 {
			out := make([]byte, 192)
			for i := 0; i < 64; i++ {
				out[i] = inputs[0][i] ^ 0x11
				out[64+i] = 0xee // non-zero gap in stage 0 output
				out[128+i] = inputs[0][i] ^ 0x33
			}
			return out
		}
		if len(inputs) != 3 || len(inputs[0]) != 128 || len(inputs[1]) != 320 || len(inputs[2]) != 64 {
			t.Errorf("unexpected stage 1 input sizes: count=%d", len(inputs))
			return make([]byte, 64)
		}
		for i := 64; i < 128; i++ {
			if inputs[1][i] != 0 {
				t.Errorf("packed surface gap byte[%d]=0x%02x, want 0x00", i, inputs[1][i])
				break
			}
		}
		for i := 256; i < 320; i++ {
			if inputs[1][i] != 0 {
				t.Errorf("packed surface tail byte[%d]=0x%02x, want 0x00", i, inputs[1][i])
				break
			}
		}
		out := make([]byte, 64)
		for i := 0; i < 64; i++ {
			out[i] = inputs[0][i] ^ inputs[0][i+64] ^ inputs[1][i] ^ inputs[1][128+i] ^ inputs[1][192+i] ^ inputs[2][i]
		}
		return out
	}

	for _, inPlace := range []bool{false, true} {
		mode := "copy"
		if inPlace {
			mode = "in-place"
		}
		t.Run(mode, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, compute)
			pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: inPlace})
			if err != nil {
				t.Fatalf("PrepareChain (%s): %v", mode, err)
			}

			// Verify metadata accessors.
			if pc.Manifest() != manifest || pc.InPlace() != inPlace ||
				pc.InputCount() != 4 || pc.OutputCount() != 2 || pc.StageCount() != 2 ||
				pc.Device().Path != "/dev/accel/accel0" || pc.Device().ChipFamily != ChipH17 {
				t.Fatalf("unexpected PreparedChain metadata (%s): inPlace=%v in=%d out=%d stages=%d dev=%+v",
					mode, pc.InPlace(), pc.InputCount(), pc.OutputCount(), pc.StageCount(), pc.Device())
			}
			wantInSizes := []int{64, 128, 64, 64}
			for i, wantSz := range wantInSizes {
				gotSz, ok := pc.InputSize(i)
				if !ok || gotSz != wantSz {
					t.Fatalf("InputSize(%d)=(%d,%v), want (%d,true)", i, gotSz, ok, wantSz)
				}
			}
			if _, ok := pc.InputSize(-1); ok {
				t.Fatalf("InputSize(-1) should be false")
			}
			if _, ok := pc.InputSize(4); ok {
				t.Fatalf("InputSize(4) should be false")
			}
			for i := 0; i < 2; i++ {
				gotSz, ok := pc.OutputSize(i)
				if !ok || gotSz != 64 {
					t.Fatalf("OutputSize(%d)=(%d,%v), want (64,true)", i, gotSz, ok)
				}
			}
			if _, ok := pc.OutputSize(2); ok {
				t.Fatalf("OutputSize(2) should be false")
			}

			// Verify InputSlice semantics: direct unshared inputs exposed only in in-place mode;
			// packed inputs never exposed.
			sl0, ok0 := pc.InputSlice(0)
			sl1, ok1 := pc.InputSlice(1)
			sl2, ok2 := pc.InputSlice(2)
			sl3, ok3 := pc.InputSlice(3)
			if inPlace {
				if !ok0 || len(sl0) != 64 || !ok1 || len(sl1) != 128 {
					t.Fatalf("expected direct InputSlice for inputs 0,1 in in-place mode: ok0=%v(%d) ok1=%v(%d)", ok0, len(sl0), ok1, len(sl1))
				}
			} else {
				if ok0 || sl0 != nil || ok1 || sl1 != nil {
					t.Fatalf("copy mode must not expose direct InputSlice: ok0=%v ok1=%v", ok0, ok1)
				}
			}
			if ok2 || sl2 != nil || ok3 || sl3 != nil {
				t.Fatalf("packed inputs 2,3 must not expose direct InputSlice: ok2=%v ok3=%v", ok2, ok3)
			}

			// Run 5 steps with changing inputs, mixing Step and StepInto (and direct InputSlice writes in in-place mode).
			var step0SavedMain, step0SavedSkip []byte
			var step0WantMain, step0WantSkip []byte
			reusedOuts := [][]byte{make([]byte, 64), make([]byte, 64)}

			for step := 0; step < 5; step++ {
				ins := makeInputs(byte(0x10 + step*0x13))
				wantMain, wantSkip := expectedOuts(ins)

				// On odd steps in in-place mode, write directly into mapped InputSlice(0) and pass it in.
				callIns := ins
				if inPlace && step%2 == 1 {
					copy(sl0, ins[0])
					callIns = [][]byte{sl0, ins[1], ins[2], ins[3]}
				}

				if step%2 == 0 {
					outs, timings, err := pc.Step(callIns)
					if err != nil {
						t.Fatalf("Step %d (%s) failed: %v", step, mode, err)
					}
					if len(timings) != 2 || timings[0] < 0 || timings[1] < 0 {
						t.Fatalf("Step %d (%s) invalid timings: %v", step, mode, timings)
					}
					if len(outs) != 2 || !bytes.Equal(outs[0], wantMain) || !bytes.Equal(outs[1], wantSkip) {
						t.Fatalf("Step %d (%s) output mismatch", step, mode)
					}
					if step == 0 {
						step0SavedMain = outs[0]
						step0SavedSkip = outs[1]
						step0WantMain = wantMain
						step0WantSkip = wantSkip
					}
				} else {
					timings, err := pc.StepInto(callIns, reusedOuts)
					if err != nil {
						t.Fatalf("StepInto %d (%s) failed: %v", step, mode, err)
					}
					if len(timings) != 2 || timings[0] < 0 || timings[1] < 0 {
						t.Fatalf("StepInto %d (%s) invalid timings: %v", step, mode, timings)
					}
					if !bytes.Equal(reusedOuts[0], wantMain) || !bytes.Equal(reusedOuts[1], wantSkip) {
						t.Fatalf("StepInto %d (%s) output mismatch", step, mode)
					}
				}

				// Verify programs were opened & loaded ONLY ONCE across all steps.
				if tr.openCount != 2 || tr.loadCount != 2 || tr.execCount != 2*(step+1) {
					t.Fatalf("step %d (%s) unexpected lifecycle counts: opens=%d loads=%d execs=%d",
						step, mode, tr.openCount, tr.loadCount, tr.execCount)
				}
			}

			// Verify Step(0) returned copies were not aliased or overwritten by steps 1..4.
			if !bytes.Equal(step0SavedMain, step0WantMain) || !bytes.Equal(step0SavedSkip, step0WantSkip) {
				t.Fatalf("Step 0 outputs (%s) were mutated by subsequent steps (aliasing bug)", mode)
			}

			// Verify copy mode poisoned outputs on every step (5 steps * 2 stages = 10).
			if !inPlace {
				if len(tr.ObservedOutputPoisonOK) != 10 {
					t.Fatalf("expected 10 poison observations, got %d", len(tr.ObservedOutputPoisonOK))
				}
				for i, ok := range tr.ObservedOutputPoisonOK {
					if !ok {
						t.Fatalf("copy-mode step exec %d did not observe 0xff output poison", i)
					}
				}
			}

			// Close must be idempotent and release all fds & mmaps in LIFO order.
			if err := pc.Close(); err != nil {
				t.Fatalf("first Close (%s): %v", mode, err)
			}
			if err := pc.Close(); err != nil {
				t.Fatalf("second Close (%s): %v", mode, err)
			}
			if tr.closeCount != 2 || len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
				t.Fatalf("Close lifecycle violation (%s): closes=%d openFDs=%d activeMmaps=%d closedBeforeUnmap=%d",
					mode, tr.closeCount, len(tr.MockTransport.openFDs), len(tr.activeMmaps), tr.closedBeforeUnmap)
			}

			// Post-Close: InputSlice returns (nil, false) and Step/StepInto return error without execing.
			if sl, ok := pc.InputSlice(0); ok || sl != nil {
				t.Fatalf("InputSlice after Close must return (nil, false)")
			}
			execBefore := tr.execCount
			if _, _, err := pc.Step(makeInputs(0x99)); err == nil || !strings.Contains(err.Error(), "closed") {
				t.Fatalf("Step after Close expected closed error, got %v", err)
			}
			if _, err := pc.StepInto(makeInputs(0x99), reusedOuts); err == nil || !strings.Contains(err.Error(), "closed") {
				t.Fatalf("StepInto after Close expected closed error, got %v", err)
			}
			if tr.execCount != execBefore {
				t.Fatalf("Step/StepInto after Close unexpectedly executed transport")
			}

			// Verify Step(0) copies remain valid even after Close/Munmap.
			if !bytes.Equal(step0SavedMain, step0WantMain) || !bytes.Equal(step0SavedSkip, step0WantSkip) {
				t.Fatalf("Step 0 outputs (%s) corrupted after Close", mode)
			}
		})
	}
}

func TestPreparedChainInputSliceRejectsSharedInput(t *testing.T) {
	dir := t.TempDir()
	// Graph input 0 fans out to both s0 and s1; graph input 1 is used only by s1.
	hwx0 := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 2, size: 64}})
	hwx1 := buildSyntheticHWX(ChipH17, []syntheticSurface{{dir: 1, size: 64}, {dir: 1, size: 64}, {dir: 1, size: 64}, {dir: 2, size: 64}})
	writeStageFile(t, dir, "s0.hwx", hwx0)
	writeStageFile(t, dir, "s1.hwx", hwx1)

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "shared", Bytes: 64}, {Name: "unique", Bytes: 64}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{
				{From: "stage", Stage: "s0", Output: 0},
				{From: "input", Index: 0},
				{From: "input", Index: 1},
			}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s1", Output: 0}},
		BaseDir: dir,
	}

	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, nil)
	pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
	if err != nil {
		t.Fatalf("PrepareChain: %v", err)
	}
	defer pc.Close()

	if sl, ok := pc.InputSlice(0); ok || sl != nil {
		t.Fatalf("shared graph input 0 must not expose InputSlice, got ok=%v len=%d", ok, len(sl))
	}
	if sl, ok := pc.InputSlice(1); !ok || len(sl) != 64 {
		t.Fatalf("unshared graph input 1 should expose 64B InputSlice, got ok=%v len=%d", ok, len(sl))
	}
}

func TestPreparedChainResourceCleanupAndValidationErrors(t *testing.T) {
	dir := t.TempDir()
	for i := 0; i < 3; i++ {
		writeStageFile(t, dir, fmt.Sprintf("s%d.hwx", i), buildSyntheticHWX(ChipH17, []syntheticSurface{
			{dir: 1, size: 64},
			{dir: 2, size: 64},
		}))
	}
	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: 64}},
		Stages: []ChainStageSpec{
			{Name: "s0", HWX: "s0.hwx", Inputs: []ChainStageInputSource{{From: "input", Index: 0}}},
			{Name: "s1", HWX: "s1.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s0", Output: 0}}},
			{Name: "s2", HWX: "s2.hwx", Inputs: []ChainStageInputSource{{From: "stage", Stage: "s1", Output: 0}}},
		},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s2", Output: 0}},
		BaseDir: dir,
	}

	// 1. Pre-device validation errors (nil transport, unverified manifest, spatial_tile manifest).
	if _, err := PrepareChain(nil, manifest, ChainPrepareOptions{}); err == nil || !strings.Contains(err.Error(), "nil Transport") {
		t.Fatalf("expected nil Transport error, got %v", err)
	}
	trPre := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, nil)
	unverified := *manifest
	unverified.Verification = ""
	if _, err := PrepareChain(trPre, &unverified, ChainPrepareOptions{}); err == nil || !strings.Contains(err.Error(), "verification") {
		t.Fatalf("expected verification error, got %v", err)
	}
	spatialManifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindSpatialTile,
		Verification: ChainVerificationSemantic,
		Input:        &TileTensorSpec{C: 1, H: 4, W: 4},
		Output:       &TileTensorSpec{C: 1, H: 4, W: 4},
		Programs:     []TileProgramSpec{{Name: "p", HWX: "s0.hwx", InH: 4, InW: 4, OutH: 4, OutW: 4}},
		Tiles:        []TileSpec{{Program: "p", OutH: 4, OutW: 4}},
		BaseDir:      dir,
	}
	if _, err := PrepareChain(trPre, spatialManifest, ChainPrepareOptions{}); err == nil || !strings.Contains(err.Error(), "only supports kind") {
		t.Fatalf("expected spatial_tile rejection, got %v", err)
	}
	if trPre.OpenCalls != 0 {
		t.Fatalf("pre-device validation opened device %d times", trPre.OpenCalls)
	}

	// 2. Partial-load / mmap / 4K-page failure cleanup must leak 0 fds and 0 mmaps.
	failCases := []struct {
		name    string
		inPlace bool
		setup   func(tr *chainMockTransport)
	}{
		{"open_fail_stage2", false, func(tr *chainMockTransport) { tr.openFailAt = 2 }},
		{"load_fail_stage3", false, func(tr *chainMockTransport) { tr.loadFailAt = 3 }},
		{"mmap_fail_mid_chain", true, func(tr *chainMockTransport) { tr.mmapFailAt = 4 }},
		{"inplace_4k_page_size", true, func(tr *chainMockTransport) { tr.HostPageSize = 4096 }},
	}
	for _, tc := range failCases {
		t.Run(tc.name, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, nil)
			tc.setup(tr)
			if pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: tc.inPlace}); err == nil || pc != nil {
				t.Fatalf("expected PrepareChain(%s) failure, got pc=%v err=%v", tc.name, pc, err)
			}
			if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
				t.Fatalf("%s resource leak: openFDs=%d activeMmaps=%d closedBeforeUnmap=%d",
					tc.name, len(tr.MockTransport.openFDs), len(tr.activeMmaps), tr.closedBeforeUnmap)
			}
		})
	}

	// 3. Nil PreparedChain safety.
	var nilPC *PreparedChain
	if err := nilPC.Close(); err != nil {
		t.Fatalf("nil Close error: %v", err)
	}
	if _, _, err := nilPC.Step(nil); err == nil || !strings.Contains(err.Error(), "nil PreparedChain") {
		t.Fatalf("expected nil PreparedChain error from Step, got %v", err)
	}
	if _, err := nilPC.StepInto(nil, nil); err == nil || !strings.Contains(err.Error(), "nil PreparedChain") {
		t.Fatalf("expected nil PreparedChain error from StepInto, got %v", err)
	}

	// 4. Step / StepInto input count, input size, output count, output size, and exec failure checks.
	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, nil)
	pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
	if err != nil {
		t.Fatalf("PrepareChain: %v", err)
	}

	if _, _, err := pc.Step(nil); err == nil || !strings.Contains(err.Error(), "provided 0 input buffers, chain expects 1") {
		t.Fatalf("expected input count mismatch, got %v", err)
	}
	if _, _, err := pc.Step([][]byte{make([]byte, 64), make([]byte, 64)}); err == nil || !strings.Contains(err.Error(), "provided 2 input buffers, chain expects 1") {
		t.Fatalf("expected input count mismatch (2), got %v", err)
	}
	if _, _, err := pc.Step([][]byte{make([]byte, 32)}); err == nil || !strings.Contains(err.Error(), "size mismatch: got 32, expected 64") {
		t.Fatalf("expected input size mismatch, got %v", err)
	}
	if _, err := pc.StepInto([][]byte{make([]byte, 64)}, nil); err == nil || !strings.Contains(err.Error(), "provided 0 output buffers, chain declares 1") {
		t.Fatalf("expected output count mismatch, got %v", err)
	}
	if _, err := pc.StepInto([][]byte{make([]byte, 64)}, [][]byte{make([]byte, 32)}); err == nil || !strings.Contains(err.Error(), "buffer size mismatch: got 32, expected 64") {
		t.Fatalf("expected output size mismatch, got %v", err)
	}
	if tr.execCount != 0 {
		t.Fatalf("invalid Step/StepInto arguments triggered %d H16Exec calls", tr.execCount)
	}

	// Mid-chain exec failure returns error and subsequent Close cleans up cleanly.
	tr.execFailAt = 2
	if _, _, err := pc.Step([][]byte{make([]byte, 64)}); err == nil || !strings.Contains(err.Error(), "step 1") {
		t.Fatalf("expected step 1 exec failure, got %v", err)
	}
	if err := pc.Close(); err != nil {
		t.Fatalf("Close after exec error: %v", err)
	}
	if len(tr.MockTransport.openFDs) != 0 || len(tr.activeMmaps) != 0 || tr.closedBeforeUnmap != 0 {
		t.Fatalf("resource leak after exec error + Close: openFDs=%d activeMmaps=%d closedBeforeUnmap=%d",
			len(tr.MockTransport.openFDs), len(tr.activeMmaps), tr.closedBeforeUnmap)
	}
}

func TestPreparedChainFP16PreconditionEnforcement(t *testing.T) {
	dir := t.TempDir()
	hwxPath := writeStageFile(t, dir, "s0.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 2, size: 64},
	}))
	stageNonNaNMan := writeStageFile(t, dir, "stage_non_nan.json", []byte(`{"verification":"semantic","requires_non_nan_inputs":true,"outputs":[{"name":"y","offset":0,"bytes":64}]}`))
	stageNeNormMan := writeStageFile(t, dir, "stage_ne_norm.json", []byte(`{"verification":"semantic","requires_ne_norm_inputs":true,"outputs":[{"name":"y","offset":0,"bytes":64}]}`))

	cleanBuf := make([]byte, 64)
	nanBuf := make([]byte, 64)
	binary.LittleEndian.PutUint16(nanBuf[6:], 0x7e00) // canonical qNaN
	negZeroBuf := make([]byte, 64)
	binary.LittleEndian.PutUint16(negZeroBuf[10:], 0x8000) // -0.0

	mkManifest := func(reqNonNaN, reqNeNorm bool, stageMan string) *ChainManifest {
		return &ChainManifest{
			Version:              ChainManifestVersionV2,
			Kind:                 ChainKindDAG,
			Verification:         ChainVerificationSemantic,
			RequiresNonNaNInputs: reqNonNaN,
			RequiresNeNormInputs: reqNeNorm,
			Inputs:               []ChainInputSpec{{Name: "x", Bytes: 64}},
			Stages: []ChainStageSpec{{
				Name:     "s0",
				HWX:      hwxPath,
				Manifest: stageMan,
				Inputs:   []ChainStageInputSource{{From: "input", Index: 0}},
			}},
			Outputs: []ChainOutputSpec{{Name: "y", Stage: "s0", Output: 0}},
		}
	}

	cases := []struct {
		name     string
		manifest *ChainManifest
		badInput []byte
		wantSub  string
	}{
		{"manifest_non_nan_rejects_nan", mkManifest(true, false, ""), nanBuf, "FP16 NaN"},
		{"manifest_ne_norm_rejects_neg_zero", mkManifest(false, true, ""), negZeroBuf, "FP16 -0.0"},
		{"manifest_ne_norm_rejects_nan", mkManifest(false, true, ""), nanBuf, "FP16 NaN"},
		{"stage_manifest_non_nan_rejects_nan", mkManifest(false, false, stageNonNaNMan), nanBuf, "FP16 NaN"},
		{"stage_manifest_ne_norm_rejects_neg_zero", mkManifest(false, false, stageNeNormMan), negZeroBuf, "FP16 -0.0"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tr := newChainMockTransport(map[string]MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
			}, nil)
			pc, err := PrepareChain(tr, tc.manifest, ChainPrepareOptions{InPlace: true})
			if err != nil {
				t.Fatalf("PrepareChain(%s): %v", tc.name, err)
			}
			defer pc.Close()

			// Clean input succeeds.
			outBuf := make([]byte, 64)
			if _, err := pc.StepInto([][]byte{cleanBuf}, [][]byte{outBuf}); err != nil {
				t.Fatalf("StepInto clean(%s) failed: %v", tc.name, err)
			}
			execAfterClean := tr.execCount

			// Bad input via Step is rejected without executing.
			if _, _, err := pc.Step([][]byte{tc.badInput}); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("Step bad(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
			// Bad input via StepInto is rejected without executing.
			if _, err := pc.StepInto([][]byte{tc.badInput}, [][]byte{outBuf}); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("StepInto bad(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
			// Bad input written directly into InputSlice(0) is still rejected without executing.
			sl, ok := pc.InputSlice(0)
			if !ok {
				t.Fatalf("expected InputSlice(0) in in-place mode")
			}
			copy(sl, tc.badInput)
			if _, err := pc.StepInto([][]byte{sl}, [][]byte{outBuf}); err == nil || !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("StepInto direct-slice bad(%s) err=%v, want substring %q", tc.name, err, tc.wantSub)
			}
			if tr.execCount != execAfterClean {
				t.Fatalf("invalid FP16 input executed %d extra times", tr.execCount-execAfterClean)
			}
		})
	}
}

func TestPreparedChainAliasingAndCapacityGuards(t *testing.T) {
	dir := t.TempDir()
	// Single stage with 2 direct 64B inputs and 1 packed 128B output (2 logical 64B outputs).
	hwx := buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 1, size: 64},
		{dir: 2, size: 128},
	})
	writeStageFile(t, dir, "s0.hwx", hwx)
	writeStageFile(t, dir, "s0.json", []byte(`{
		"verification": "semantic",
		"outputs": [
			{"name": "y0", "offset": 0, "bytes": 64},
			{"name": "y1", "offset": 64, "bytes": 64}
		]
	}`))

	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs: []ChainInputSpec{
			{Name: "a", Bytes: 64},
			{Name: "b", Bytes: 64},
		},
		Stages: []ChainStageSpec{{
			Name:     "s0",
			HWX:      "s0.hwx",
			Manifest: "s0.json",
			Inputs: []ChainStageInputSource{
				{From: "input", Index: 0},
				{From: "input", Index: 1},
			},
		}},
		Outputs: []ChainOutputSpec{
			{Name: "y0", Stage: "s0", Output: 0},
			{Name: "y1", Stage: "s0", Output: 1},
		},
		BaseDir: dir,
	}

	compute := func(_ int, inputs [][]byte, _ int) []byte {
		out := make([]byte, 128)
		for i := 0; i < 64; i++ {
			out[i] = inputs[0][i] ^ 0x11
			out[64+i] = inputs[1][i] ^ 0x22
		}
		return out
	}

	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, compute)
	pc, err := PrepareChain(tr, manifest, ChainPrepareOptions{InPlace: true})
	if err != nil {
		t.Fatalf("PrepareChain: %v", err)
	}
	defer pc.Close()

	sl0, ok0 := pc.InputSlice(0)
	sl1, ok1 := pc.InputSlice(1)
	if !ok0 || !ok1 {
		t.Fatalf("expected direct InputSlice(0) and InputSlice(1): ok0=%v ok1=%v", ok0, ok1)
	}
	// 1. Capacity must be clamped to length so callers cannot reslice into 16 KiB mmap padding.
	if len(sl0) != 64 || cap(sl0) != 64 {
		t.Fatalf("InputSlice(0) len=%d cap=%d, want 64/64", len(sl0), cap(sl0))
	}
	if len(sl1) != 64 || cap(sl1) != 64 {
		t.Fatalf("InputSlice(1) len=%d cap=%d, want 64/64", len(sl1), cap(sl1))
	}

	otherBuf := make([]byte, 64)
	fillPatternBytes(otherBuf, 0x33)
	out0 := make([]byte, 64)
	out1 := make([]byte, 64)

	// 2. Cross-input aliasing must fail closed before executing.
	if _, _, err := pc.Step([][]byte{otherBuf, sl0}); err == nil || !strings.Contains(err.Error(), "aliases mapped in-place surface") {
		t.Fatalf("Step([otherBuf, sl0]) err=%v, want cross-input alias error", err)
	}
	if _, _, err := pc.Step([][]byte{sl1, sl0}); err == nil || !strings.Contains(err.Error(), "aliases mapped in-place surface") {
		t.Fatalf("Step([sl1, sl0]) err=%v, want swapped alias error", err)
	}
	if _, err := pc.StepInto([][]byte{sl1, sl0}, [][]byte{out0, out1}); err == nil || !strings.Contains(err.Error(), "aliases mapped in-place surface") {
		t.Fatalf("StepInto([sl1, sl0]) err=%v, want swapped alias error", err)
	}

	// 3. Partial-overlap sub-slice on the same input index must fail closed before executing.
	// White-box construction using the underlying 16 KiB mmap view backing surface 0.
	fullView0 := pc.stages[0].surfaceViews[0]
	if cap(fullView0) < 80 {
		t.Fatalf("expected >=80B backing capacity on mmap surface view, got %d", cap(fullView0))
	}
	partialOverlap0 := fullView0[16 : 16+64]
	if _, _, err := pc.Step([][]byte{partialOverlap0, otherBuf}); err == nil || !strings.Contains(err.Error(), "partially overlaps mapped in-place surface") {
		t.Fatalf("Step(partialOverlap0) err=%v, want partial-overlap error", err)
	}
	if _, err := pc.StepInto([][]byte{partialOverlap0, otherBuf}, [][]byte{out0, out1}); err == nil || !strings.Contains(err.Error(), "partially overlaps mapped in-place surface") {
		t.Fatalf("StepInto(partialOverlap0) err=%v, want partial-overlap error", err)
	}

	// 4. Pairwise overlapping outputs in StepInto must fail closed before executing.
	backing := make([]byte, 128)
	if _, err := pc.StepInto([][]byte{sl0, sl1}, [][]byte{out0, out0}); err == nil || !strings.Contains(err.Error(), "overlaps output") {
		t.Fatalf("StepInto(identical outputs) err=%v, want overlap error", err)
	}
	if _, err := pc.StepInto([][]byte{sl0, sl1}, [][]byte{backing[0:64], backing[32:96]}); err == nil || !strings.Contains(err.Error(), "overlaps output") {
		t.Fatalf("StepInto(partially overlapping outputs) err=%v, want overlap error", err)
	}
	if tr.execCount != 0 {
		t.Fatalf("rejected aliasing calls executed ANE %d times, want 0", tr.execCount)
	}

	// 5. Adjacent disjoint output sub-slices and matching direct inputs succeed.
	fillPatternBytes(sl0, 0x41)
	fillPatternBytes(sl1, 0x52)
	if _, err := pc.StepInto([][]byte{sl0, sl1}, [][]byte{backing[0:64], backing[64:128]}); err != nil {
		t.Fatalf("StepInto(disjoint adjacent outputs) failed: %v", err)
	}
	if tr.execCount != 1 {
		t.Fatalf("expected 1 ANE exec, got %d", tr.execCount)
	}
	for i := 0; i < 64; i++ {
		if backing[i] != sl0[i]^0x11 || backing[64+i] != sl1[i]^0x22 {
			t.Fatalf("output mismatch at byte %d", i)
		}
	}
}

func TestPreparedChainZeroValueSafety(t *testing.T) {
	pc := &PreparedChain{}
	if pc.Manifest() != nil || pc.Device() != (DeviceCaps{}) || pc.InPlace() ||
		pc.InputCount() != 0 || pc.OutputCount() != 0 || pc.StageCount() != 0 {
		t.Fatalf("unexpected zero-value PreparedChain accessor results")
	}
	if sz, ok := pc.InputSize(0); ok || sz != 0 {
		t.Fatalf("zero-value InputSize(0)=(%d,%v), want (0,false)", sz, ok)
	}
	if sz, ok := pc.OutputSize(0); ok || sz != 0 {
		t.Fatalf("zero-value OutputSize(0)=(%d,%v), want (0,false)", sz, ok)
	}
	if sl, ok := pc.InputSlice(0); ok || sl != nil {
		t.Fatalf("zero-value InputSlice(0)=(%v,%v), want (nil,false)", sl, ok)
	}
	if _, _, err := pc.Step(nil); err == nil || !strings.Contains(err.Error(), "uninitialized PreparedChain") {
		t.Fatalf("zero-value Step err=%v, want uninitialized PreparedChain", err)
	}
	if _, err := pc.StepInto(nil, nil); err == nil || !strings.Contains(err.Error(), "uninitialized PreparedChain") {
		t.Fatalf("zero-value StepInto err=%v, want uninitialized PreparedChain", err)
	}
	if err := pc.Close(); err != nil {
		t.Fatalf("zero-value Close err=%v, want nil", err)
	}
}

func TestExecuteChainDeclaredInputSizeRejectedBeforeDeviceOpen(t *testing.T) {
	dir := t.TempDir()
	hwxPath := writeStageFile(t, dir, "s0.hwx", buildSyntheticHWX(ChipH17, []syntheticSurface{
		{dir: 1, size: 64},
		{dir: 2, size: 64},
	}))
	manifest := &ChainManifest{
		Version:      ChainManifestVersionV2,
		Kind:         ChainKindDAG,
		Verification: ChainVerificationSemantic,
		Inputs:       []ChainInputSpec{{Name: "x", Bytes: 64}},
		Stages: []ChainStageSpec{{
			Name:   "s0",
			HWX:    hwxPath,
			Inputs: []ChainStageInputSource{{From: "input", Index: 0}},
		}},
		Outputs: []ChainOutputSpec{{Name: "y", Stage: "s0", Output: 0}},
	}
	tr := newChainMockTransport(map[string]MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ABIV3, ChipFamily: ChipH17},
	}, nil)
	if _, _, err := ExecuteChain(tr, manifest, [][]byte{make([]byte, 32)}, ChainExecOptions{Runs: 1}); err == nil || !strings.Contains(err.Error(), "size mismatch: got 32, expected 64") {
		t.Fatalf("expected declared input size mismatch, got %v", err)
	}
	if _, _, err := ExecuteChain(tr, manifest, [][]byte{make([]byte, 64)}, ChainExecOptions{
		Runs:      2,
		AltInputs: [][]byte{make([]byte, 32)},
	}); err == nil || !strings.Contains(err.Error(), "graph alt-input[0] (x) size mismatch: got 32, expected 64") {
		t.Fatalf("expected declared alt-input size mismatch, got %v", err)
	}
	if tr.OpenCalls != 0 {
		t.Fatalf("explicitly declared input size mismatch opened device %d times, want 0", tr.OpenCalls)
	}
}
