package main

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"syscall"
	"testing"
	"unsafe"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/internal/fp16"
)

// writeDedicatedXMultiLayerChunkChain writes a 1-stage ABI v3 decoder chain matching
// real exported multi-layer decode chunks:
//   - Physical input 0: dedicated x [1, D, 1, 1] (supports zero-copy inter-chunk chaining!)
//   - Physical input 1: packed [cos, sin, attn_mask] (supports shared extRopeMask!)
//   - Physical input 2: packed [k_cache_0, v_cache_0, ..., k_cache_{L-1}, v_cache_{L-1}]
//     (supports direct CPU-mapped ExternalSurface KV cache without per-token copies!)
//   - Physical output 0: packed [x_out, k_new_0, v_new_0, ..., k_new_{L-1}, v_new_{L-1}]
//     with x_out starting at byte offset 0.
func writeDedicatedXMultiLayerChunkChain(
	t *testing.T,
	dir string,
	layerCount int,
	xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes int,
) string {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", dir, err)
	}

	offCos := 0
	offSin := AlignUp(offCos+ropeBytes, 64)
	offMask := AlignUp(offSin+ropeBytes, 64)
	packedRopeMaskBytes := AlignUp(offMask+maskBytes, 64)

	kvSlots := make([]any, 0, 2*layerCount)
	kvOff := 0
	for k := 0; k < layerCount; k++ {
		kvSlots = append(kvSlots, map[string]any{
			"from": "input", "index": 4 + 2*k, "dst_offset": kvOff, "bytes": kvCacheBytes,
		})
		kvOff = AlignUp(kvOff+kvCacheBytes, 64)
		kvSlots = append(kvSlots, map[string]any{
			"from": "input", "index": 5 + 2*k, "dst_offset": kvOff, "bytes": kvCacheBytes,
		})
		kvOff = AlignUp(kvOff+kvCacheBytes, 64)
	}
	packedKVBytes := kvOff

	stageOuts := make([]any, 0, 1+2*layerCount)
	graphOuts := make([]any, 0, 1+2*layerCount)
	outOff := 0
	stageOuts = append(stageOuts, map[string]any{"name": "x_out", "offset": outOff, "bytes": xBytes})
	graphOuts = append(graphOuts, map[string]any{"name": "x_out", "stage": "s0", "output": 0})
	outOff = AlignUp(outOff+xBytes, 64)
	for k := 0; k < layerCount; k++ {
		stageOuts = append(stageOuts, map[string]any{"name": "k_new", "offset": outOff, "bytes": kvNewBytes})
		graphOuts = append(graphOuts, map[string]any{"name": "k_new", "stage": "s0", "output": 1 + 2*k})
		outOff = AlignUp(outOff+kvNewBytes, 64)
		stageOuts = append(stageOuts, map[string]any{"name": "v_new", "offset": outOff, "bytes": kvNewBytes})
		graphOuts = append(graphOuts, map[string]any{"name": "v_new", "stage": "s0", "output": 2 + 2*k})
		outOff = AlignUp(outOff+kvNewBytes, 64)
	}
	totalOutBytes := outOff

	hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(xBytes)},
		{dir: 1, size: uint64(packedRopeMaskBytes)},
		{dir: 1, size: uint64(packedKVBytes)},
		{dir: 2, size: uint64(totalOutBytes)},
	})
	if err := os.WriteFile(filepath.Join(dir, "stage0.hwx"), hwx, 0o600); err != nil {
		t.Fatalf("write hwx: %v", err)
	}

	rawStageMan, _ := json.Marshal(map[string]any{
		"verification": "semantic",
		"outputs":      stageOuts,
	})
	if err := os.WriteFile(filepath.Join(dir, "stage0_manifest.json"), rawStageMan, 0o600); err != nil {
		t.Fatalf("write stage manifest: %v", err)
	}

	graphIns := make([]any, 0, 4+2*layerCount)
	graphIns = append(graphIns,
		map[string]any{"name": "x", "bytes": xBytes},
		map[string]any{"name": "cos", "bytes": ropeBytes},
		map[string]any{"name": "sin", "bytes": ropeBytes},
		map[string]any{"name": "attn_mask", "bytes": maskBytes},
	)
	for k := 0; k < layerCount; k++ {
		graphIns = append(graphIns,
			map[string]any{"name": "k_cache", "bytes": kvCacheBytes},
			map[string]any{"name": "v_cache", "bytes": kvCacheBytes},
		)
	}

	chainMan := map[string]any{
		"version":      2,
		"kind":         "dag",
		"verification": "semantic",
		"inputs":       graphIns,
		"stages": []any{
			map[string]any{
				"name":     "s0",
				"hwx":      "stage0.hwx",
				"manifest": "stage0_manifest.json",
				"inputs": []any{
					map[string]any{"from": "input", "index": 0},
					map[string]any{
						"from": "packed",
						"slots": []any{
							map[string]any{"from": "input", "index": 1, "dst_offset": offCos, "bytes": ropeBytes},
							map[string]any{"from": "input", "index": 2, "dst_offset": offSin, "bytes": ropeBytes},
							map[string]any{"from": "input", "index": 3, "dst_offset": offMask, "bytes": maskBytes},
						},
					},
					map[string]any{
						"from":  "packed",
						"slots": kvSlots,
					},
				},
			},
		},
		"outputs": graphOuts,
	}
	rawChain, _ := json.Marshal(chainMan)
	chainPath := filepath.Join(dir, "chain.json")
	if err := os.WriteFile(chainPath, rawChain, 0o600); err != nil {
		t.Fatalf("write chain.json: %v", err)
	}
	return chainPath
}

type fenceEvent struct {
	op string // "wait" or "close"
	fd int32
}

// extTrackingMockTransport wraps *ane.ExternalMockTransport to dispatch compute by
// HWX bytes, inject capacity/IO faults, and track every FD, mmap, external surface,
// and sync_file fence for strict zero-leak verification.
type extTrackingMockTransport struct {
	*ane.ExternalMockTransport
	hwxCompute            func(hwx []byte, inputs [][]byte) []byte
	loadHook              func(fd int, hwx []byte, external bool) error
	surfaceCreateHook     func(fd int, size uint64) error
	mmapHook              func(fd int, hwx []byte) error
	execSyncHook          func(fd int, hwx []byte, inFence int32, outFence bool) error
	execSyncReturnHook    func(fd int, hwx []byte, inFence int32, outFence bool) (handled bool, outFD int32, err error)
	waitFenceHook         func(fenceFD int32) error
	maxLoadedPrograms     int
	loadCapacityErr       error // defaults to syscall.ENOSPC when nil
	openFDs               map[int]bool
	openFenceFDs          map[int]bool
	fenceEvents           []fenceEvent
	loadedFDs             map[int]bool
	fdToHWX               map[int][]byte
	openCount             int
	closeCount            int
	mmapCount             int
	munmapCount           int
	surfaceCreateAttempts int
	loadExternalAttempts  int
	activeMmaps           map[uintptr]int
	closedBeforeUnmap     int
}

func newExtTrackingMockTransport(capFlags uint64) *extTrackingMockTransport {
	base := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {
			ABIVersion: ane.ABIV3,
			ChipFamily: ane.ChipH17,
		},
	}, nil)
	return &extTrackingMockTransport{
		ExternalMockTransport: ane.NewExternalMockTransport(base, capFlags),
		openFDs:               map[int]bool{},
		openFenceFDs:          map[int]bool{},
		loadedFDs:             map[int]bool{},
		fdToHWX:               map[int][]byte{},
		activeMmaps:           map[uintptr]int{},
	}
}

func (m *extTrackingMockTransport) Open(path string) (int, error) {
	fd, err := m.ExternalMockTransport.Open(path)
	if err == nil {
		m.openCount++
		m.openFDs[fd] = true
	}
	return fd, err
}

func (m *extTrackingMockTransport) Close(fd int) error {
	for _, mappedFD := range m.activeMmaps {
		if mappedFD == fd {
			m.closedBeforeUnmap++
		}
	}
	if m.openFenceFDs[fd] {
		m.fenceEvents = append(m.fenceEvents, fenceEvent{op: "close", fd: int32(fd)})
		delete(m.openFenceFDs, fd)
	}
	m.closeCount++
	delete(m.openFDs, fd)
	delete(m.loadedFDs, fd)
	delete(m.fdToHWX, fd)
	return m.ExternalMockTransport.Close(fd)
}

func (m *extTrackingMockTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	if m.mmapHook != nil {
		if err := m.mmapHook(fd, m.fdToHWX[fd]); err != nil {
			return nil, err
		}
	}
	b, err := m.ExternalMockTransport.Mmap(fd, offset, length, prot, flags)
	if err == nil {
		m.mmapCount++
		if len(b) > 0 {
			m.activeMmaps[uintptr(unsafe.Pointer(&b[0]))] = fd
		}
	}
	return b, err
}

func (m *extTrackingMockTransport) Munmap(b []byte) error {
	m.munmapCount++
	if len(b) > 0 {
		delete(m.activeMmaps, uintptr(unsafe.Pointer(&b[0])))
	}
	return m.ExternalMockTransport.Munmap(b)
}

func (m *extTrackingMockTransport) H16SurfaceCreate(fd int, size uint64, flags uint32) (int32, uint64, error) {
	m.surfaceCreateAttempts++
	if m.surfaceCreateHook != nil {
		if err := m.surfaceCreateHook(fd, size); err != nil {
			return -1, 0, err
		}
	}
	sfd, aligned, err := m.ExternalMockTransport.H16SurfaceCreate(fd, size, flags)
	if err == nil {
		m.openCount++
		m.openFDs[int(sfd)] = true
	}
	return sfd, aligned, err
}

func (m *extTrackingMockTransport) capacityErr() error {
	if m.loadCapacityErr != nil {
		return m.loadCapacityErr
	}
	return syscall.ENOSPC
}

func (m *extTrackingMockTransport) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (ane.H16LoadArgs, error) {
	if m.loadHook != nil {
		if err := m.loadHook(fd, hwx, false); err != nil {
			return ane.H16LoadArgs{}, err
		}
	}
	if m.maxLoadedPrograms > 0 && len(m.loadedFDs) >= m.maxLoadedPrograms {
		return ane.H16LoadArgs{}, m.capacityErr()
	}
	args, err := m.ExternalMockTransport.H16Load(fd, hwx, sections)
	if err == nil {
		m.loadedFDs[fd] = true
		m.fdToHWX[fd] = append([]byte(nil), hwx...)
	}
	return args, err
}

func (m *extTrackingMockTransport) H16LoadExternal(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}, externalSurfaceFDs []int32) (ane.H16LoadExtArgs, error) {
	m.loadExternalAttempts++
	if m.loadHook != nil {
		if err := m.loadHook(fd, hwx, true); err != nil {
			return ane.H16LoadExtArgs{}, err
		}
	}
	if m.maxLoadedPrograms > 0 && len(m.loadedFDs) >= m.maxLoadedPrograms {
		return ane.H16LoadExtArgs{}, m.capacityErr()
	}
	args, err := m.ExternalMockTransport.H16LoadExternal(fd, hwx, sections, externalSurfaceFDs)
	if err == nil {
		m.loadedFDs[fd] = true
		m.fdToHWX[fd] = append([]byte(nil), hwx...)
	}
	return args, err
}

func (m *extTrackingMockTransport) H16Exec(fd int, bufs [][]byte, surfaceCount int, inPlace bool) error {
	hwx := m.fdToHWX[fd]
	m.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
		return m.hwxCompute(hwx, inputs)
	}
	return m.ExternalMockTransport.H16Exec(fd, bufs, surfaceCount, inPlace)
}

func (m *extTrackingMockTransport) H16ExecSync(fd int, surfaceCount int, inFenceFD int32, outFence bool) (int32, error) {
	hwx := m.fdToHWX[fd]
	if m.execSyncReturnHook != nil {
		if handled, outFD, err := m.execSyncReturnHook(fd, hwx, inFenceFD, outFence); handled {
			if err == nil && outFD >= 0 {
				m.openCount++
				m.openFDs[int(outFD)] = true
				if m.openFenceFDs == nil {
					m.openFenceFDs = map[int]bool{}
				}
				m.openFenceFDs[int(outFD)] = true
			}
			return outFD, err
		}
	}
	if m.execSyncHook != nil {
		if err := m.execSyncHook(fd, hwx, inFenceFD, outFence); err != nil {
			return -1, err
		}
	}
	m.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
		return m.hwxCompute(hwx, inputs)
	}
	outFD, err := m.ExternalMockTransport.H16ExecSync(fd, surfaceCount, inFenceFD, outFence)
	if err == nil && outFD >= 0 {
		m.openCount++
		m.openFDs[int(outFD)] = true
		if m.openFenceFDs == nil {
			m.openFenceFDs = map[int]bool{}
		}
		m.openFenceFDs[int(outFD)] = true
	}
	return outFD, err
}

func (m *extTrackingMockTransport) WaitFence(fenceFD int32) error {
	m.fenceEvents = append(m.fenceEvents, fenceEvent{op: "wait", fd: fenceFD})
	if m.waitFenceHook != nil {
		return m.waitFenceHook(fenceFD)
	}
	return m.ExternalMockTransport.WaitFence(fenceFD)
}

func (m *extTrackingMockTransport) fenceEventsFor(fd int32) []fenceEvent {
	var out []fenceEvent
	for _, ev := range m.fenceEvents {
		if ev.fd == fd {
			out = append(out, ev)
		}
	}
	return out
}

func (m *extTrackingMockTransport) assertZeroLeaks(t *testing.T) {
	t.Helper()
	if len(m.openFDs) != 0 {
		t.Fatalf("leaked open FDs: %v (open=%d close=%d)", m.openFDs, m.openCount, m.closeCount)
	}
	if m.openCount != m.closeCount {
		t.Fatalf("openCount=%d != closeCount=%d", m.openCount, m.closeCount)
	}
	if len(m.activeMmaps) != 0 {
		t.Fatalf("leaked active mmaps: %d (mmap=%d munmap=%d)", len(m.activeMmaps), m.mmapCount, m.munmapCount)
	}
	if m.mmapCount != m.munmapCount {
		t.Fatalf("mmapCount=%d != munmapCount=%d", m.mmapCount, m.munmapCount)
	}
	if m.closedBeforeUnmap != 0 {
		t.Fatalf("closed %d FD(s) before munmap", m.closedBeforeUnmap)
	}
	if m.OpenExtSurfacesCount() != 0 {
		t.Fatalf("leaked external surfaces: %d", m.OpenExtSurfacesCount())
	}
	if m.OpenFencesCount() != 0 {
		t.Fatalf("leaked sync_file fences: %d", m.OpenFencesCount())
	}
}

func TestLoadErrTagTransportPreservesInterfacesAndDistinguishesMmap(t *testing.T) {
	// 1. Plain Transport wrapper must NOT falsely advertise ExternalSurfaceTransport.
	plainTr := newTrackingMockTransport(nil)
	wrappedPlain := wrapTransportForLoadErrors(plainTr)
	if _, ok := wrappedPlain.(ane.ExternalSurfaceTransport); ok {
		t.Fatalf("loadErrTagTransport falsely advertised ane.ExternalSurfaceTransport for plain transport")
	}

	// 2. ExternalSurfaceTransport wrapper MUST preserve ExternalSurfaceTransport.
	extTr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	wrappedExt := wrapTransportForLoadErrors(extTr)
	extIface, ok := wrappedExt.(ane.ExternalSurfaceTransport)
	if !ok {
		t.Fatalf("wrapTransportForLoadErrors dropped ane.ExternalSurfaceTransport")
	}

	// 3. H16Load ENOSPC / ENOMEM are tagged as loadCapacityError and preserve errors.Is.
	fd, err := wrappedExt.Open("/dev/accel/accel0")
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer wrappedExt.Close(fd)

	var emptySecs [4]struct {
		Kind uint32
		Data []byte
	}
	for _, wantErr := range []error{syscall.ENOSPC, syscall.ENOMEM} {
		extTr.loadHook = func(_ int, _ []byte, _ bool) error { return wantErr }
		_, err = wrappedExt.H16Load(fd, nil, emptySecs)
		if !isLoadCapacityErr(err) || !errors.Is(err, wantErr) {
			t.Fatalf("H16Load(%v): isLoadCapacityErr=%v errors.Is=%v", wantErr, isLoadCapacityErr(err), errors.Is(err, wantErr))
		}
		_, err = extIface.H16LoadExternal(fd, nil, emptySecs, nil)
		if !isLoadCapacityErr(err) || !errors.Is(err, wantErr) {
			t.Fatalf("H16LoadExternal(%v): isLoadCapacityErr=%v errors.Is=%v", wantErr, isLoadCapacityErr(err), errors.Is(err, wantErr))
		}

		extTr.surfaceCreateHook = func(_ int, _ uint64) error { return wantErr }
		_, _, err = extIface.H16SurfaceCreate(fd, 64, ane.SurfaceFlagCloexec|ane.SurfaceFlagRDWR)
		if !isLoadCapacityErr(err) || !errors.Is(err, wantErr) {
			t.Fatalf("H16SurfaceCreate(%v): isLoadCapacityErr=%v errors.Is=%v", wantErr, isLoadCapacityErr(err), errors.Is(err, wantErr))
		}
	}

	// 4. Non-capacity error (EIO) on H16Load is NOT tagged as loadCapacityError.
	extTr.loadHook = func(_ int, _ []byte, _ bool) error { return syscall.EIO }
	_, err = wrappedExt.H16Load(fd, nil, emptySecs)
	if isLoadCapacityErr(err) || !errors.Is(err, syscall.EIO) {
		t.Fatalf("H16Load(EIO): isLoadCapacityErr=%v errors.Is=%v", isLoadCapacityErr(err), errors.Is(err, syscall.EIO))
	}

	// 5. Mmap ENOMEM MUST remain unwrapped (!isLoadCapacityErr) while preserving errors.Is(ENOMEM).
	extTr.MockTransport.MmapFailAt = 1
	_, err = wrappedExt.Mmap(fd, 0, ane.PageSize16K, syscall.PROT_READ, syscall.MAP_SHARED)
	if isLoadCapacityErr(err) {
		t.Fatalf("Mmap ENOMEM was wrongly wrapped as loadCapacityError: %v", err)
	}
	if !errors.Is(err, syscall.ENOMEM) {
		t.Fatalf("Mmap ENOMEM lost syscall.ENOMEM identity: %v", err)
	}
}

func TestLazyPrefillAndP0BoundedKVCopy(t *testing.T) {
	const (
		D          = 2
		numLayers  = 1
		numKVHeads = 2
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 12
		prefillLen = 2
		P          = ctxLen - 1
		Ppre       = ctxLen - prefillLen
	)

	// Direct unit check on CopyKVCacheRowsToPrefill.
	{
		rowStride := SurfRow(headDim)
		srcPlane := SurfPlane(P, headDim)
		dstPlane := SurfPlane(Ppre, headDim)
		persist := make([]byte, SurfSpan(numKVHeads, P, headDim))
		prefill := make([]byte, SurfSpan(numKVHeads, Ppre, headDim))
		for h := 0; h < numKVHeads; h++ {
			for r := 0; r < Ppre; r++ {
				v := fp16.FromFloat32(float32(10*(h+1) + r + 1))
				binary.LittleEndian.PutUint16(persist[h*srcPlane+r*rowStride:], v)
			}
		}
		// Copy only rows [0..1] (rows=2).
		CopyKVCacheRowsToPrefill(prefill, persist, numKVHeads, P, Ppre, 2, headDim)
		for h := 0; h < numKVHeads; h++ {
			for r := 0; r < Ppre; r++ {
				got := binary.LittleEndian.Uint16(prefill[h*dstPlane+r*rowStride:])
				var want uint16
				if r < 2 {
					want = fp16.FromFloat32(float32(10*(h+1) + r + 1))
				}
				if got != want {
					t.Fatalf("CopyKVCacheRowsToPrefill h=%d r=%d: got 0x%04x want 0x%04x", h, r, got, want)
				}
			}
		}
	}

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D] = fp16.FromFloat32(float32(id))
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatalf("write embed.bin: %v", err)
	}

	xDecBytes := SurfSpan(D, 1, 1)
	ropeDecBytes := SurfSpan(headDim/2, 1, 1)
	maskDecBytes := SurfRow(ctxLen)
	kvDecCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvDecNewBytes := SurfSpan(numKVHeads, 1, headDim)

	xPreBytes := SurfSpan(D, 1, prefillLen)
	ropePreBytes := SurfSpan(headDim/2, 1, prefillLen)
	maskPreBytes := SurfSpan(1, prefillLen, ctxLen)
	kvPreCacheBytes := SurfSpan(numKVHeads, Ppre, headDim)
	kvPreNewBytes := SurfSpan(numKVHeads, prefillLen, headDim)

	writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xDecBytes, ropeDecBytes, maskDecBytes, kvDecCacheBytes, kvDecNewBytes)
	writeLayerChunkChain(t, filepath.Join(modelDir, "pre0"), xPreBytes, ropePreBytes, maskPreBytes, kvPreCacheBytes, kvPreNewBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDecBytes, SurfSpan(vocabSize, 1, 1))

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "qwen2", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"prefill_len": prefillLen, "rope_theta": 1000000.0, "eos_token_ids": []int32{256},
		"embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
		"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1}},
		"prefill_chunks": []any{map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": 1}},
		"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatalf("write model.json: %v", err)
	}

	readHWX := func(sub string) []byte {
		b, err := os.ReadFile(filepath.Join(modelDir, sub, "stage0.hwx"))
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	hwxDec := readHWX("dec0")
	hwxPre := readHWX("pre0")
	hwxLM := readHWX("lm0")

	decTotalOut := AlignUp(AlignUp(AlignUp(xDecBytes, 64)+kvDecNewBytes, 64)+kvDecNewBytes, 64)
	preOutOffK := AlignUp(xPreBytes, 64)
	preOutOffV := AlignUp(preOutOffK+kvPreNewBytes, 64)
	preTotalOut := AlignUp(preOutOffV+kvPreNewBytes, 64)
	rowStride := SurfRow(headDim)
	prePlane := SurfPlane(Ppre, headDim)
	persistPlane := SurfPlane(P, headDim)

	// Subtest 1: Short prompt (< prefillLen) loads 0 prefill chains; multi-step prefill copies
	// strictly [0..p0-1] rows and Reset() clears stale rows before turn 2 at p0 == 0.
	t.Run("lazy_short_prompt_and_p0_bounded_reset", func(t *testing.T) {
		preLoads := 0
		preStepIdx := 0
		tr := newTrackingMockTransport(nil)
		tr.loadHook = func(_ int, hwx []byte) error {
			if bytes.Equal(hwx, hwxPre) {
				preLoads++
			}
			return nil
		}
		tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec):
				out := make([]byte, decTotalOut)
				copy(out[:xDecBytes], inputs[0][:xDecBytes])
				return out
			case bytes.Equal(hwx, hwxPre):
				kIn := inputs[1]
				if preStepIdx == 0 {
					// p0 == 0: prefill KV input must be all zeros (canary at row 2 was NOT copied!).
					for h := 0; h < numKVHeads; h++ {
						for r := 0; r < Ppre; r++ {
							if got := binary.LittleEndian.Uint16(kIn[h*prePlane+r*rowStride:]); got != 0 {
								t.Errorf("prefill step 0 (p0=0) saw non-zero KV at h=%d r=%d: 0x%04x", h, r, got)
							}
						}
					}
				} else if preStepIdx == 1 {
					// p0 == 2: rows 0..1 must have 77.0 / 88.0, and canary at row 2 must NOT be copied!
					for h := 0; h < numKVHeads; h++ {
						got0 := fp16.ToFloat32(binary.LittleEndian.Uint16(kIn[h*prePlane+0*rowStride:]))
						got1 := fp16.ToFloat32(binary.LittleEndian.Uint16(kIn[h*prePlane+1*rowStride:]))
						got2 := binary.LittleEndian.Uint16(kIn[h*prePlane+2*rowStride:])
						if got0 != 77.0 || got1 != 88.0 {
							t.Errorf("prefill step 1 (p0=2) h=%d: rows[0..1]=(%v,%v), want (77,88)", h, got0, got1)
						}
						if got2 != 0 {
							t.Errorf("prefill step 1 (p0=2) copied unpopulated canary row 2 (got 0x%04x)", got2)
						}
					}
				} else if preStepIdx == 2 {
					// Turn 2 after Reset() at p0 == 0: rows 0..1 from turn 1 MUST be zeroed!
					for h := 0; h < numKVHeads; h++ {
						for r := 0; r < Ppre; r++ {
							if got := binary.LittleEndian.Uint16(kIn[h*prePlane+r*rowStride:]); got != 0 {
								t.Errorf("turn 2 prefill (p0=0 after Reset) saw stale KV at h=%d r=%d: 0x%04x", h, r, got)
							}
						}
					}
				}
				preStepIdx++
				out := make([]byte, preTotalOut)
				copy(out[:xPreBytes], inputs[0][:xPreBytes])
				for h := 0; h < numKVHeads; h++ {
					binary.LittleEndian.PutUint16(out[preOutOffK+h*SurfPlane(prefillLen, headDim)+0*rowStride:], fp16.FromFloat32(77.0))
					binary.LittleEndian.PutUint16(out[preOutOffK+h*SurfPlane(prefillLen, headDim)+1*rowStride:], fp16.FromFloat32(88.0))
				}
				return out
			case bytes.Equal(hwx, hwxLM):
				out := make([]byte, SurfSpan(vocabSize, 1, 1))
				binary.LittleEndian.PutUint16(out[256*64:], fp16.FromFloat32(9.0))
				return out
			default:
				t.Fatalf("unexpected hwx")
				return nil
			}
		}

		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if preLoads != 0 || eng.prefillLoaded {
			t.Fatalf("OpenEngine eagerly loaded prefill: preLoads=%d prefillLoaded=%v", preLoads, eng.prefillLoaded)
		}

		// Short 1-token prompt (< prefillLen=2): must NOT load prefill!
		if _, err := eng.Generate([]int32{65}, GenerateConfig{MaxTokens: 1, Sample: SampleParams{Temp: 0}}, nil); err != nil {
			t.Fatalf("Generate short prompt: %v", err)
		}
		if preLoads != 0 || eng.prefillLoaded {
			t.Fatalf("short prompt triggered prefill load: preLoads=%d prefillLoaded=%v", preLoads, eng.prefillLoaded)
		}

		eng.Reset()
		// Place canary at row 2 (>= p0 for step 0 and step 1) in persistent kCache.
		for h := 0; h < numKVHeads; h++ {
			binary.LittleEndian.PutUint16(eng.kCache[0][h*persistPlane+2*rowStride:], fp16.FromFloat32(99.0))
		}
		// 4-token prompt = 2 prefill steps (p0=0, p0=2). Both phases fit -> stays resident without swap!
		if _, err := eng.Generate([]int32{65, 66, 67, 68}, GenerateConfig{MaxTokens: 1, Sample: SampleParams{Temp: 0}}, nil); err != nil {
			t.Fatalf("Generate long prompt #1: %v", err)
		}
		if preLoads != 1 || !eng.prefillLoaded || !eng.decodeLoaded || eng.phaseSwappedPrefill {
			t.Fatalf("expected resident lazy prefill: preLoads=%d pre=%v dec=%v swapped=%v",
				preLoads, eng.prefillLoaded, eng.decodeLoaded, eng.phaseSwappedPrefill)
		}

		// Reset and run turn 2 at p0 == 0 -> stale rows must be zeroed.
		eng.Reset()
		if _, err := eng.Generate([]int32{65, 66}, GenerateConfig{MaxTokens: 1, Sample: SampleParams{Temp: 0}}, nil); err != nil {
			t.Fatalf("Generate long prompt #2: %v", err)
		}
		if preStepIdx != 3 {
			t.Fatalf("expected 3 prefill steps total, got %d", preStepIdx)
		}
		if err := eng.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		tr.assertZeroLeaks(t)
	})

	// Subtest 2: Lazy prefill hits LOAD ENOMEM while decode is resident -> phase-swaps cleanly!
	t.Run("lazy_prefill_phase_swap_on_load_enomem", func(t *testing.T) {
		tr := newTrackingMockTransport(nil)
		// Cap = 2: dec0 + lm0 fit during OpenEngine, so phaseSwappedPrefill starts false.
		// First PrefillStep tries resident load, hits LOAD ENOMEM (at loadedFDs == 2),
		// unloads decode, and loads pre0 cleanly!
		tr.loadHook = func(_ int, _ []byte) error {
			if len(tr.loadedFDs) >= 2 {
				return syscall.ENOMEM
			}
			return nil
		}
		sawKV := false
		tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec):
				if fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[1][0:])) == 77.0 {
					sawKV = true
				}
				out := make([]byte, decTotalOut)
				copy(out[:xDecBytes], inputs[0][:xDecBytes])
				return out
			case bytes.Equal(hwx, hwxPre):
				out := make([]byte, preTotalOut)
				copy(out[:xPreBytes], inputs[0][:xPreBytes])
				binary.LittleEndian.PutUint16(out[preOutOffK:], fp16.FromFloat32(77.0))
				return out
			case bytes.Equal(hwx, hwxLM):
				out := make([]byte, SurfSpan(vocabSize, 1, 1))
				binary.LittleEndian.PutUint16(out[256*64:], fp16.FromFloat32(9.0))
				return out
			default:
				t.Fatalf("unexpected hwx")
				return nil
			}
		}

		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if eng.phaseSwappedPrefill || eng.prefillLoaded {
			t.Fatalf("expected phaseSwappedPrefill=false, prefillLoaded=false after OpenEngine")
		}
		// 3-token prompt: 1 prefill step (2 tok) + 1 tail decode step (verifies KV survived phase swap!).
		if _, err := eng.Generate([]int32{65, 66, 67}, GenerateConfig{MaxTokens: 1, Sample: SampleParams{Temp: 0}}, nil); err != nil {
			t.Fatalf("Generate: %v", err)
		}
		if !eng.phaseSwappedPrefill || !sawKV {
			t.Fatalf("expected phaseSwappedPrefill=true and sawKV=true, got %v, %v", eng.phaseSwappedPrefill, sawKV)
		}
		if err := eng.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		tr.assertZeroLeaks(t)
	})
}

func TestENOMEMPhaseSwapStreamLMHeadAndStreamDecode(t *testing.T) {
	const (
		D          = 2
		numLayers  = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 16
		prefillLen = 2
		P          = ctxLen - 1
		Ppre       = ctxLen - prefillLen
	)

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for tok := 0; tok < vocabSize; tok++ {
		embedVals[tok*D] = fp16.FromFloat32(float32(tok))
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatalf("write embed.bin: %v", err)
	}

	xDecBytes := SurfSpan(D, 1, 1)
	ropeDecBytes := SurfSpan(headDim/2, 1, 1)
	maskDecBytes := SurfRow(ctxLen)
	kvDecCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvDecNewBytes := SurfSpan(numKVHeads, 1, headDim)

	xPreBytes := SurfSpan(D, 1, prefillLen)
	ropePreBytes := SurfSpan(headDim/2, 1, prefillLen)
	maskPreBytes := SurfSpan(1, prefillLen, ctxLen)
	kvPreCacheBytes := SurfSpan(numKVHeads, Ppre, headDim)
	kvPreNewBytes := SurfSpan(numKVHeads, prefillLen, headDim)

	writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xDecBytes, ropeDecBytes, maskDecBytes, kvDecCacheBytes, kvDecNewBytes)
	writeLayerChunkChain(t, filepath.Join(modelDir, "dec1"), xDecBytes, ropeDecBytes, maskDecBytes, kvDecCacheBytes, kvDecNewBytes)
	writeLayerChunkChain(t, filepath.Join(modelDir, "pre0"), xPreBytes, ropePreBytes, maskPreBytes, kvPreCacheBytes, kvPreNewBytes)
	writeLayerChunkChain(t, filepath.Join(modelDir, "pre1"), xPreBytes, ropePreBytes, maskPreBytes, kvPreCacheBytes, kvPreNewBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "final_norm"), xDecBytes, xDecBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDecBytes, SurfSpan(90, 1, 1))
	writeUnaryChain(t, filepath.Join(modelDir, "lm1"), xDecBytes, SurfSpan(100, 1, 1))
	writeUnaryChain(t, filepath.Join(modelDir, "lm2"), xDecBytes, SurfSpan(70, 1, 1))

	readHWX := func(sub string) []byte {
		b, err := os.ReadFile(filepath.Join(modelDir, sub, "stage0.hwx"))
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	hwxDec := readHWX("dec0")
	hwxPre := readHWX("pre0")
	hwxFN := readHWX("final_norm")
	hwxLM0 := readHWX("lm0")
	hwxLM1 := readHWX("lm1")
	hwxLM2 := readHWX("lm2")

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "qwen2", "hidden_size": D, "num_layers": numLayers, "num_heads": 1,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"prefill_len": prefillLen, "rope_theta": 1000000.0, "mask_value": -10000.0,
		"eos_token_ids": []int32{256}, "embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
		"final_norm_chain": "final_norm/chain.json",
		"decode_chunks": []any{
			map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
			map[string]any{"chain": "dec1/chain.json", "layer_start": 1, "layer_count": 1},
		},
		"prefill_chunks": []any{
			map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": 1},
			map[string]any{"chain": "pre1/chain.json", "layer_start": 1, "layer_count": 1},
		},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": 90},
			map[string]any{"chain": "lm1/chain.json", "vocab_start": 90, "vocab_count": 100},
			map[string]any{"chain": "lm2/chain.json", "vocab_start": 190, "vocab_count": 70},
		},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatalf("write model.json: %v", err)
	}

	decOutOffK := AlignUp(xDecBytes, 64)
	decOutOffV := AlignUp(decOutOffK+kvDecNewBytes, 64)
	decTotalOut := AlignUp(decOutOffV+kvDecNewBytes, 64)
	preOutOffK := AlignUp(xPreBytes, 64)
	preOutOffV := AlignUp(preOutOffK+kvPreNewBytes, 64)
	preTotalOut := AlignUp(preOutOffV+kvPreNewBytes, 64)

	makeTr := func(capLimit int, capErr error, sawKV *bool) *trackingMockTransport {
		tr := newTrackingMockTransport(nil)
		if capLimit > 0 {
			tr.loadHook = func(_ int, _ []byte) error {
				if len(tr.loadedFDs) >= capLimit {
					return capErr
				}
				return nil
			}
		}
		tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec):
				if fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[1][0:])) == 77.0 {
					*sawKV = true
				}
				out := make([]byte, decTotalOut)
				x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
				binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+0.5))
				binary.LittleEndian.PutUint16(out[decOutOffK:], fp16.FromFloat32(77.0))
				return out
			case bytes.Equal(hwx, hwxPre):
				out := make([]byte, preTotalOut)
				copy(out[:xPreBytes], inputs[0][:xPreBytes])
				binary.LittleEndian.PutUint16(out[preOutOffK:], fp16.FromFloat32(77.0))
				return out
			case bytes.Equal(hwx, hwxFN):
				out := make([]byte, xDecBytes)
				copy(out, inputs[0][:xDecBytes])
				return out
			case bytes.Equal(hwx, hwxLM0), bytes.Equal(hwx, hwxLM1), bytes.Equal(hwx, hwxLM2):
				var vStart, vCount int
				switch {
				case bytes.Equal(hwx, hwxLM0):
					vStart, vCount = 0, 90
				case bytes.Equal(hwx, hwxLM1):
					vStart, vCount = 90, 100
				default:
					vStart, vCount = 190, 70
				}
				x0 := int(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
				pick := x0
				if pick > 'D' {
					pick = 256
				}
				out := make([]byte, SurfSpan(vCount, 1, 1))
				for v := 0; v < vCount; v++ {
					val := float32(-2.0)
					if vStart+v == pick {
						val = 8.0
					}
					binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
				}
				return out
			default:
				t.Fatalf("unexpected hwx")
				return nil
			}
		}
		return tr
	}

	// Reference run (unlimited capacity).
	promptLong := []int32{64, 64, 64, 64, 64} // 2 prefill steps + 1 tail decode -> ABCD + EOS
	promptShort := []int32{64}                // 1 decode token -> ABCD + EOS
	var refSawKV bool
	trRef := makeTr(0, nil, &refSawKV)
	engRef, err := OpenEngine(trRef, modelDir, EngineOptions{InPlace: true})
	if err != nil {
		t.Fatalf("OpenEngine ref: %v", err)
	}
	resRefLong, err := engRef.Generate(promptLong, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate ref long: %v", err)
	}
	logitsRefLong := append([]float32(nil), engRef.LastLogits()...)
	engRef.Reset()
	resRefShort, err := engRef.Generate(promptShort, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate ref short: %v", err)
	}
	logitsRefShort := append([]float32(nil), engRef.LastLogits()...)
	_ = engRef.Close()
	trRef.assertZeroLeaks(t)

	// Case 1: LOAD ENOMEM at cap=4 -> phaseSwappedPrefill + streamLMHead (no streamDecode needed).
	t.Run("enomem_phase_swap_and_stream_lm_head", func(t *testing.T) {
		var sawKV bool
		tr := makeTr(4, syscall.ENOMEM, &sawKV)
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine ENOMEM cap=4: %v", err)
		}
		if !eng.phaseSwappedPrefill || !eng.streamLMHead || eng.streamDecode {
			t.Fatalf("unexpected flags: phaseSwap=%v streamLM=%v streamDec=%v",
				eng.phaseSwappedPrefill, eng.streamLMHead, eng.streamDecode)
		}
		res, err := eng.Generate(promptLong, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate: %v", err)
		}
		if !sawKV || !reflect.DeepEqual(res.GeneratedTokens, resRefLong.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), logitsRefLong) {
			t.Fatalf("mismatch vs ref: sawKV=%v got=%v want=%v", sawKV, res.GeneratedTokens, resRefLong.GeneratedTokens)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Case 2: LOAD ENOMEM at cap=2 (automatic streamDecode even with StreamDecode: false!)
	// covering prefill + decode + Reset() + second prompt.
	t.Run("enomem_auto_stream_decode_cap2", func(t *testing.T) {
		var sawKV bool
		tr := makeTr(2, syscall.ENOMEM, &sawKV)
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true, StreamDecode: false})
		if err != nil {
			t.Fatalf("OpenEngine ENOMEM cap=2: %v", err)
		}
		if !eng.streamDecode || !eng.phaseSwappedPrefill || !eng.streamLMHead {
			t.Fatalf("expected streamDecode+phaseSwappedPrefill+streamLMHead, got %v/%v/%v",
				eng.streamDecode, eng.phaseSwappedPrefill, eng.streamLMHead)
		}
		res, err := eng.Generate(promptLong, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate #1: %v", err)
		}
		if !res.StreamDecode || !sawKV || res.Text != resRefLong.Text || !reflect.DeepEqual(eng.LastLogits(), logitsRefLong) {
			t.Fatalf("cap=2 mismatch: streamDecode=%v sawKV=%v text=%q want=%q", res.StreamDecode, sawKV, res.Text, resRefLong.Text)
		}
		eng.Reset()
		sawKV = false
		res2, err := eng.Generate(promptLong, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate #2 after Reset: %v", err)
		}
		if !sawKV || !reflect.DeepEqual(res2.GeneratedTokens, resRefLong.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), logitsRefLong) {
			t.Fatalf("cap=2 turn #2 mismatch")
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Case 3: LOAD ENOMEM at cap=1 (only 1 program fits at a time across 2 dec + 1 fn + 3 lm!).
	t.Run("enomem_auto_stream_decode_cap1", func(t *testing.T) {
		var sawKV bool
		tr := makeTr(1, syscall.ENOMEM, &sawKV)
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine ENOMEM cap=1: %v", err)
		}
		res, err := eng.Generate(promptShort, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate cap=1: %v", err)
		}
		if !res.StreamDecode || !sawKV || res.Text != resRefShort.Text || !reflect.DeepEqual(eng.LastLogits(), logitsRefShort) {
			t.Fatalf("cap=1 mismatch: streamDecode=%v sawKV=%v text=%q want=%q", res.StreamDecode, sawKV, res.Text, resRefShort.Text)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Case 4: Opt-in --stream-decode CLI flag enables streamDecode on ENOSPC (cap=1) and emits JSON fields.
	t.Run("cli_stream_decode_flag_on_enospc", func(t *testing.T) {
		var sawKV bool
		tr := makeTr(1, syscall.ENOSPC, &sawKV)
		var stdout, stderr bytes.Buffer
		rc := runCLI([]string{
			"--model-dir", modelDir,
			"--prompt-tokens", "64",
			"--max-tokens", "8",
			"--stream-decode",
			"--json",
		}, tr, &stdout, &stderr)
		if rc != 0 {
			t.Fatalf("runCLI --stream-decode failed rc=%d stderr=%s", rc, stderr.String())
		}
		var res GenerateResult
		if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
			t.Fatalf("unmarshal JSON: %v (raw=%s)", err, stdout.String())
		}
		if !res.StreamDecode || res.Text != resRefShort.Text {
			t.Fatalf("unexpected CLI result: %+v", res)
		}
		tr.assertZeroLeaks(t)
	})

	// Case 5: Mmap ENOMEM remains strictly fatal even with StreamDecode: true (0 leaks).
	t.Run("mmap_enomem_fatal_even_with_stream_decode", func(t *testing.T) {
		var sawKV bool
		tr := makeTr(0, nil, &sawKV)
		tr.MockTransport.MmapFailAt = 6 // midway through dec1
		if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true, StreamDecode: true}); !errors.Is(err, syscall.ENOMEM) {
			t.Fatalf("expected fatal Mmap ENOMEM, got %v", err)
		}
		tr.assertZeroLeaks(t)
	})
}

func TestExternalSurfacesZeroCopyAndExecSync(t *testing.T) {
	const (
		D          = 4
		numLayers  = 4 // 2 decode chunks x 2 layers/chunk (packed KV caches + dedicated x!)
		numHeads   = 2
		numKVHeads = 2
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 16
		prefillLen = 2
		P          = ctxLen - 1
		Ppre       = ctxLen - prefillLen
	)

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))

	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D+0] = fp16.FromFloat32(float32(id))
		embedVals[id*D+1] = fp16.FromFloat32(1.0)
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatalf("write embed.bin: %v", err)
	}

	xDecBytes := SurfSpan(D, 1, 1)
	ropeDecBytes := SurfSpan(headDim/2, 1, 1)
	maskDecBytes := SurfRow(ctxLen)
	kvDecCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvDecNewBytes := SurfSpan(numKVHeads, 1, headDim)

	xPreBytes := SurfSpan(D, 1, prefillLen)
	ropePreBytes := SurfSpan(headDim/2, 1, prefillLen)
	maskPreBytes := SurfSpan(1, prefillLen, ctxLen)
	kvPreCacheBytes := SurfSpan(numKVHeads, Ppre, headDim)
	kvPreNewBytes := SurfSpan(numKVHeads, prefillLen, headDim)

	// 2 multi-layer decode chunks (dec0: 1 layer, dec1: 3 layers -> distinct HWX bytes,
	// dedicated x, packed [cos,sin,mask], and multi-layer packed KV caches on dec1).
	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), 1, xDecBytes, ropeDecBytes, maskDecBytes, kvDecCacheBytes, kvDecNewBytes)
	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec1"), 3, xDecBytes, ropeDecBytes, maskDecBytes, kvDecCacheBytes, kvDecNewBytes)
	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "pre0"), 4, xPreBytes, ropePreBytes, maskPreBytes, kvPreCacheBytes, kvPreNewBytes)

	writeUnaryChain(t, filepath.Join(modelDir, "final_norm"), xDecBytes, xDecBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDecBytes, SurfSpan(120, 1, 1))
	writeUnaryChain(t, filepath.Join(modelDir, "lm1"), xDecBytes, SurfSpan(140, 1, 1))

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "llama", "hidden_size": D, "num_layers": numLayers, "num_heads": numHeads,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"prefill_len": prefillLen, "rope_theta": 10000.0, "mask_value": -1000.0,
		"eos_token_ids": []int32{256}, "embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
		"final_norm_chain": "final_norm/chain.json",
		"decode_chunks": []any{
			map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
			map[string]any{"chain": "dec1/chain.json", "layer_start": 1, "layer_count": 3},
		},
		"prefill_chunks": []any{
			map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": 4},
		},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": 120},
			map[string]any{"chain": "lm1/chain.json", "vocab_start": 120, "vocab_count": 140},
		},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatalf("write model.json: %v", err)
	}

	readHWX := func(sub string) []byte {
		b, err := os.ReadFile(filepath.Join(modelDir, sub, "stage0.hwx"))
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	hwxDec0 := readHWX("dec0")
	hwxDec1 := readHWX("dec1")
	hwxPre0 := readHWX("pre0")
	hwxFN := readHWX("final_norm")
	hwxLM0 := readHWX("lm0")
	hwxLM1 := readHWX("lm1")

	rowStride := SurfRow(headDim)
	cachePlane := SurfPlane(P, headDim)
	kvSpanAligned := AlignUp(kvDecCacheBytes, 64)
	kvNewAligned := AlignUp(kvDecNewBytes, 64)
	xAligned := AlignUp(xDecBytes, 64)

	preKVNewAligned := AlignUp(kvPreNewBytes, 64)
	preXAligned := AlignUp(xPreBytes, 64)

	type extCounters struct {
		verifiedDec1PackedKV int
		sawPrefillKVInDecode bool
		verifiedChaining     int
	}

	makeExtTr := func(capFlags uint64, ctr *extCounters) *extTrackingMockTransport {
		tr := newExtTrackingMockTransport(capFlags)
		dec0Call := 0
		dec1Call := 0
		tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec0):
				pos := dec0Call
				dec0Call++
				totalOut := xAligned + 2*kvNewAligned
				out := make([]byte, totalOut)
				copy(out[:xDecBytes], inputs[0][:xDecBytes])
				x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
				binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+0.5))
				binary.LittleEndian.PutUint16(out[2*64:], fp16.FromFloat32(13.0)) // dec0->dec1 chaining marker
				// Write distinct k_new / v_new for layer 0.
				for h := 0; h < numKVHeads; h++ {
					binary.LittleEndian.PutUint16(out[xAligned+h*rowStride:], fp16.FromFloat32(float32(20+pos+h)))
					binary.LittleEndian.PutUint16(out[xAligned+kvNewAligned+h*rowStride:], fp16.FromFloat32(float32(40+pos+h)))
				}
				return out

			case bytes.Equal(hwx, hwxDec1):
				pos := dec1Call
				dec1Call++
				// Verify dec0 -> dec1 zero-copy x chaining marker in inputs[0].
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][2*64:])); got != 13.0 {
					t.Errorf("dec1 pos=%d expected dec0 marker 13.0, got %v", pos, got)
				}
				ctr.verifiedChaining++
				// Verify packed KV cache in inputs[2] contains previous decode writes for layers 1..3
				// or prefill writes (77.0) after phase swap!
				packedKV := inputs[2]
				if fp16.ToFloat32(binary.LittleEndian.Uint16(packedKV[0:])) == 77.0 {
					ctr.sawPrefillKVInDecode = true
				}
				if pos > 0 {
					for k := 0; k < 3; k++ {
						kBase := (2 * k) * kvSpanAligned
						vBase := (2*k + 1) * kvSpanAligned
						layer := 1 + k
						gotK := fp16.ToFloat32(binary.LittleEndian.Uint16(packedKV[kBase+0*cachePlane+(pos-1)*rowStride:]))
						gotV := fp16.ToFloat32(binary.LittleEndian.Uint16(packedKV[vBase+0*cachePlane+(pos-1)*rowStride:]))
						wantK := float32(10*layer + (pos - 1))
						wantV := float32(50*layer + (pos - 1))
						if gotK == wantK && gotV == wantV {
							ctr.verifiedDec1PackedKV++
						} else if gotK == 77.0 {
							ctr.verifiedDec1PackedKV++
						}
					}
				}
				totalOut := xAligned + 6*kvNewAligned
				out := make([]byte, totalOut)
				copy(out[:xDecBytes], inputs[0][:xDecBytes])
				x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
				binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+0.5))
				binary.LittleEndian.PutUint16(out[3*64:], fp16.FromFloat32(19.0)) // dec1->final_norm marker
				for k := 0; k < 3; k++ {
					layer := 1 + k
					kOff := xAligned + (2*k)*kvNewAligned
					vOff := xAligned + (2*k+1)*kvNewAligned
					for h := 0; h < numKVHeads; h++ {
						binary.LittleEndian.PutUint16(out[kOff+h*rowStride:], fp16.FromFloat32(float32(10*layer+pos+h)))
						binary.LittleEndian.PutUint16(out[vOff+h*rowStride:], fp16.FromFloat32(float32(50*layer+pos+h)))
					}
				}
				return out

			case bytes.Equal(hwx, hwxPre0):
				totalOut := preXAligned + 8*preKVNewAligned
				out := make([]byte, totalOut)
				copy(out[:xPreBytes], inputs[0][:xPreBytes])
				// Mark last token column channel 3 with 19.0 so final_norm sees valid hidden state.
				preRow := SurfRow(prefillLen)
				binary.LittleEndian.PutUint16(out[3*preRow+2*(prefillLen-1):], fp16.FromFloat32(19.0))
				// Set x[0] of last prefill token to 65 ('A').
				binary.LittleEndian.PutUint16(out[0*preRow+2*(prefillLen-1):], fp16.FromFloat32(65.0))
				for k := 0; k < 4; k++ {
					kOff := preXAligned + (2*k)*preKVNewAligned
					binary.LittleEndian.PutUint16(out[kOff+0*rowStride:], fp16.FromFloat32(77.0))
					binary.LittleEndian.PutUint16(out[kOff+1*rowStride:], fp16.FromFloat32(77.0))
				}
				return out

			case bytes.Equal(hwx, hwxFN):
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][3*64:])); got != 19.0 {
					t.Errorf("final_norm expected marker 19.0, got %v", got)
				}
				ctr.verifiedChaining++
				out := make([]byte, xDecBytes)
				copy(out, inputs[0][:xDecBytes])
				// Add a recognizable channel-1 scale so we prove lm_head read final_norm's output.
				binary.LittleEndian.PutUint16(out[1*64:], fp16.FromFloat32(23.0))
				return out

			case bytes.Equal(hwx, hwxLM0), bytes.Equal(hwx, hwxLM1):
				if got := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][1*64:])); got != 23.0 {
					t.Errorf("lm_head expected final_norm marker 23.0, got %v", got)
				}
				vStart, vCount := 0, 120
				if bytes.Equal(hwx, hwxLM1) {
					vStart, vCount = 120, 140
				}
				x0 := int(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
				pick := x0
				if pick > 'D' {
					pick = 256
				}
				out := make([]byte, SurfSpan(vCount, 1, 1))
				for v := 0; v < vCount; v++ {
					// Give every vocab entry a deterministic non-constant logit to verify exact float32 equality!
					val := float32(-3.0) + float32(vStart+v)*0.005
					if vStart+v == pick {
						val = 11.5
					}
					binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
				}
				return out

			default:
				t.Fatalf("unexpected hwx len=%d", len(hwx))
				return nil
			}
		}
		return tr
	}

	// Reference run with CapFlags = 0 (external surfaces disabled).
	var refCtr extCounters
	trRef := makeExtTr(0, &refCtr)
	engRef, err := OpenEngine(trRef, modelDir, EngineOptions{InPlace: true})
	if err != nil {
		t.Fatalf("OpenEngine CapFlags=0: %v", err)
	}
	resRef, err := engRef.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate CapFlags=0: %v", err)
	}
	logitsRef := append([]float32(nil), engRef.LastLogits()...)
	if resRef.ExternalSurfaces || trRef.LoadExternalCalls != 0 || trRef.ExecSyncCalls != 0 || trRef.SurfaceCreateCalls != 0 {
		t.Fatalf("CapFlags=0 unexpectedly used external surfaces: flag=%v loadExt=%d execSync=%d surfCreate=%d",
			resRef.ExternalSurfaces, trRef.LoadExternalCalls, trRef.ExecSyncCalls, trRef.SurfaceCreateCalls)
	}
	if err := engRef.Close(); err != nil {
		t.Fatalf("Close ref: %v", err)
	}
	trRef.assertZeroLeaks(t)

	// Subtest 1: CapFlags = CapH16ExternalSurfaces -> byte-identical logits, LoadExternalCalls > 0,
	// ExecSyncCalls > 0, shared extRopeMask, packed-KV direct write, 0 leaks!
	t.Run("cap_enabled_byte_identical_and_packed_kv_direct", func(t *testing.T) {
		var extCtr extCounters
		trExt := makeExtTr(ane.CapH16ExternalSurfaces, &extCtr)
		engExt, err := OpenEngine(trExt, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine ext: %v", err)
		}
		if !engExt.extEnabled || !engExt.extDecodeActive || !engExt.extFinalNorm || !engExt.extFinalNormInExt || !engExt.extLMHeadActive {
			t.Fatalf("expected all external flags active: enabled=%v dec=%v fn=%v fnIn=%v lm=%v",
				engExt.extEnabled, engExt.extDecodeActive, engExt.extFinalNorm, engExt.extFinalNormInExt, engExt.extLMHeadActive)
		}
		if engExt.extRopeMask == nil {
			t.Fatalf("expected shared extRopeMask across decode chunks")
		}
		if !engExt.decodeChunks[1].extXChainedIn {
			t.Fatalf("expected decode_chunks[1] x chained zero-copy from decode_chunks[0].extOut")
		}
		// Verify packed KV cache slices for layers 1..3 point directly inside dec1's CPU-mapped ExternalSurface!
		if len(engExt.decodeChunks[1].extPackedSurfs) != 1 {
			t.Fatalf("expected 1 packed KV external surface on dec1, got %d", len(engExt.decodeChunks[1].extPackedSurfs))
		}
		packedBytes := engExt.decodeChunks[1].extPackedSurfs[0].Bytes()
		pStart := uintptr(unsafe.Pointer(&packedBytes[0]))
		pEnd := uintptr(unsafe.Pointer(&packedBytes[len(packedBytes)-1]))
		for layer := 1; layer <= 3; layer++ {
			kPtr := uintptr(unsafe.Pointer(&engExt.kCache[layer][0]))
			vPtr := uintptr(unsafe.Pointer(&engExt.vCache[layer][0]))
			if kPtr < pStart || kPtr > pEnd || vPtr < pStart || vPtr > pEnd {
				t.Fatalf("layer %d KV cache did not alias dec1 packed ExternalSurface", layer)
			}
		}

		resExt, err := engExt.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate ext: %v", err)
		}
		if !resExt.ExternalSurfaces {
			t.Fatalf("expected GenerateResult.ExternalSurfaces=true")
		}
		if resExt.Text != resRef.Text || !reflect.DeepEqual(resExt.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(engExt.LastLogits(), logitsRef) {
			t.Fatalf("ext output mismatch vs CapFlags=0 reference: got text=%q tokens=%v want text=%q tokens=%v",
				resExt.Text, resExt.GeneratedTokens, resRef.Text, resRef.GeneratedTokens)
		}
		if trExt.LoadExternalCalls == 0 || trExt.ExecSyncCalls == 0 || trExt.SurfaceCreateCalls == 0 {
			t.Fatalf("expected external calls > 0, got loadExt=%d execSync=%d surfCreate=%d",
				trExt.LoadExternalCalls, trExt.ExecSyncCalls, trExt.SurfaceCreateCalls)
		}
		if extCtr.verifiedDec1PackedKV == 0 || extCtr.verifiedChaining == 0 {
			t.Fatalf("expected packed KV and chaining checks to run, got kv=%d chain=%d",
				extCtr.verifiedDec1PackedKV, extCtr.verifiedChaining)
		}

		if err := engExt.Close(); err != nil {
			t.Fatalf("Close ext: %v", err)
		}
		trExt.assertZeroLeaks(t)
	})

	// Subtest 2: External surfaces + streamLMHead (extNormedX stays active while lm_head streams!).
	t.Run("ext_surfaces_with_stream_lm_head", func(t *testing.T) {
		var extCtr extCounters
		trExt := makeExtTr(ane.CapH16ExternalSurfaces, &extCtr)
		trExt.maxLoadedPrograms = 4 // fits dec0 + dec1 + final_norm + lm0; lm1 triggers streamLMHead
		engExt, err := OpenEngine(trExt, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine ext streamLMHead: %v", err)
		}
		if !engExt.extEnabled || !engExt.streamLMHead || !engExt.extLMHeadActive || engExt.extNormedX == nil {
			t.Fatalf("expected extEnabled+streamLMHead+extLMHeadActive+extNormedX, got %v/%v/%v/%v",
				engExt.extEnabled, engExt.streamLMHead, engExt.extLMHeadActive, engExt.extNormedX != nil)
		}
		resExt, err := engExt.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate ext streamLMHead: %v", err)
		}
		if resExt.Text != resRef.Text || !reflect.DeepEqual(resExt.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(engExt.LastLogits(), logitsRef) {
			t.Fatalf("ext+streamLMHead mismatch vs ref")
		}
		if err := engExt.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		trExt.assertZeroLeaks(t)
	})

	// Subtest 3: External surfaces + phaseSwappedPrefill (exact prefill multiple + tail decode + Reset).
	t.Run("ext_surfaces_with_phase_swapped_prefill", func(t *testing.T) {
		var extCtr extCounters
		trExt := makeExtTr(ane.CapH16ExternalSurfaces, &extCtr)
		trExt.maxLoadedPrograms = 5 // fits 2 dec + 1 fn + 2 lm = 5; pre0 triggers phase swap
		engExt, err := OpenEngine(trExt, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		// Exact prefill multiple (2 tokens -> pre0 -> ExtractLastPrefillToken -> ComputeLogits -> decode loop).
		res1, err := engExt.Generate([]int32{64, 64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate exact prefill: %v", err)
		}
		if !engExt.phaseSwappedPrefill || !res1.ExternalSurfaces || !extCtr.sawPrefillKVInDecode || res1.Text != "ABCD" {
			t.Fatalf("unexpected phase-swapped ext result: phaseSwap=%v ext=%v sawPrefillKV=%v text=%q",
				engExt.phaseSwappedPrefill, res1.ExternalSurfaces, extCtr.sawPrefillKVInDecode, res1.Text)
		}
		engExt.Reset()
		extCtr.sawPrefillKVInDecode = false
		// Mixed prefill + tail decode (3 tokens).
		res2, err := engExt.Generate([]int32{64, 64, 64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate mixed prefill: %v", err)
		}
		if res2.Text != "ABCD" || !extCtr.sawPrefillKVInDecode {
			t.Fatalf("unexpected mixed prefill result: text=%q sawPrefillKV=%v", res2.Text, extCtr.sawPrefillKVInDecode)
		}
		if err := engExt.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		trExt.assertZeroLeaks(t)
	})

	// Subtest 3b: ExternalMockTransport + LOAD ENOMEM (cap=2) falls back cleanly to streamDecode
	// with 0 leaked surfaces/FDs/mmaps and byte-identical logits.
	t.Run("ext_transport_enomem_falls_back_to_stream_decode", func(t *testing.T) {
		var ctr extCounters
		tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
		tr.maxLoadedPrograms = 2
		tr.loadCapacityErr = syscall.ENOMEM
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine ext ENOMEM cap=2: %v", err)
		}
		if !eng.streamDecode || eng.extEnabled {
			t.Fatalf("expected streamDecode=true and extEnabled=false, got %v/%v", eng.streamDecode, eng.extEnabled)
		}
		if tr.OpenExtSurfacesCount() != 0 {
			t.Fatalf("expected 0 open external surfaces after fallback to streamDecode, got %d", tr.OpenExtSurfacesCount())
		}
		res, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate: %v", err)
		}
		if !res.StreamDecode || !reflect.DeepEqual(res.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), logitsRef) {
			t.Fatalf("ext->streamDecode fallback output mismatch vs ref")
		}
		if err := eng.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		tr.assertZeroLeaks(t)
	})

	// Subtest 4: Gracefully disabled when !opts.InPlace or PageSize != 16K.
	t.Run("disabled_when_copy_mode_or_non_16k_page", func(t *testing.T) {
		for _, tc := range []struct {
			name     string
			inPlace  bool
			pageSize int
		}{
			{"copy_mode", false, ane.PageSize16K},
			{"4k_page_copy_mode", false, 4096},
		} {
			t.Run(tc.name, func(t *testing.T) {
				var ctr extCounters
				tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
				tr.HostPageSize = tc.pageSize
				eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: tc.inPlace})
				if err != nil {
					t.Fatalf("OpenEngine: %v", err)
				}
				res, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
				if err != nil {
					t.Fatalf("Generate: %v", err)
				}
				if res.ExternalSurfaces || tr.LoadExternalCalls != 0 || tr.ExecSyncCalls != 0 || tr.SurfaceCreateCalls != 0 {
					t.Fatalf("expected external surfaces disabled in %s", tc.name)
				}
				if !reflect.DeepEqual(res.GeneratedTokens, resRef.GeneratedTokens) {
					t.Fatalf("output mismatch in %s", tc.name)
				}
				_ = eng.Close()
				tr.assertZeroLeaks(t)
			})
		}
	})

	// Subtest 5: Partial-load rollback, surface-create fallback, ExecSync error fence cleanup,
	// and intra-program aliasing guard -> 0 leaked surfaces/fences/FDs/mmaps!
	t.Run("partial_load_rollback_and_fault_leak_free", func(t *testing.T) {
		// 5a: H16LoadExternal EIO on dec1 -> rolls back dec0 + all allocated external surfaces,
		// disables external surfaces, and falls back cleanly to standard PrepareChain with 0 leaks.
		// If standard H16Load also fails with EIO, OpenEngine fails with EIO and 0 leaks.
		{
			var ctr extCounters
			tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
			tr.loadHook = func(_ int, hwx []byte, external bool) error {
				if external && bytes.Equal(hwx, hwxDec1) {
					return syscall.EIO
				}
				return nil
			}
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("expected graceful fallback on external-only dec1 EIO, got %v", err)
			}
			if eng.extEnabled || eng.extSupported {
				t.Fatalf("expected extEnabled=false extSupported=false after dec1 external EIO fallback")
			}
			res, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
			if err != nil {
				t.Fatalf("Generate after dec1 external EIO fallback: %v", err)
			}
			if !reflect.DeepEqual(res.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), logitsRef) {
				t.Fatalf("dec1 external EIO fallback output mismatch vs ref")
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}
		{
			var ctr extCounters
			tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
			tr.loadHook = func(_ int, hwx []byte, _ bool) error {
				if bytes.Equal(hwx, hwxDec1) {
					return syscall.EIO
				}
				return nil
			}
			if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO when dec1 fails both external and standard load, got %v", err)
			}
			tr.assertZeroLeaks(t)
		}

		// 5b: H16LoadExternal EIO on lm1 -> rolls back dec0, dec1, final_norm, lm0 + all external surfaces
		// and falls back cleanly; persistent EIO on both external and standard load returns EIO with 0 leaks.
		{
			var ctr extCounters
			tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
			tr.loadHook = func(_ int, hwx []byte, external bool) error {
				if external && bytes.Equal(hwx, hwxLM1) {
					return syscall.EIO
				}
				return nil
			}
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("expected graceful fallback on external-only lm1 EIO, got %v", err)
			}
			if eng.extEnabled || eng.extSupported {
				t.Fatalf("expected extEnabled=false extSupported=false after lm1 external EIO fallback")
			}
			res, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
			if err != nil {
				t.Fatalf("Generate after lm1 external EIO fallback: %v", err)
			}
			if !reflect.DeepEqual(res.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), logitsRef) {
				t.Fatalf("lm1 external EIO fallback output mismatch vs ref")
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}
		{
			var ctr extCounters
			tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
			tr.loadHook = func(_ int, hwx []byte, _ bool) error {
				if bytes.Equal(hwx, hwxLM1) {
					return syscall.EIO
				}
				return nil
			}
			if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO when lm1 fails both external and standard load, got %v", err)
			}
			tr.assertZeroLeaks(t)
		}

		// 5c: H16SurfaceCreate ENOMEM mid-setup -> rolls back partial external surfaces and falls
		// back cleanly to standard PrepareChain with 0 leaks and identical logits!
		{
			var ctr extCounters
			tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
			createCalls := 0
			tr.surfaceCreateHook = func(_ int, _ uint64) error {
				createCalls++
				if createCalls == 3 {
					return syscall.ENOMEM
				}
				return nil
			}
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("expected graceful fallback on H16SurfaceCreate ENOMEM, got %v", err)
			}
			if eng.extEnabled {
				t.Fatalf("expected extEnabled=false after H16SurfaceCreate ENOMEM fallback")
			}
			res, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
			if err != nil {
				t.Fatalf("Generate after fallback: %v", err)
			}
			if !reflect.DeepEqual(res.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), logitsRef) {
				t.Fatalf("fallback output mismatch vs ref")
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}

		// 5d: Mmap ENOMEM during AllocateExternalSurface -> strictly fatal, 0 leaked surfaces/FDs.
		{
			var ctr extCounters
			tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
			tr.MockTransport.MmapFailAt = 2
			if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, syscall.ENOMEM) {
				t.Fatalf("expected fatal Mmap ENOMEM during external surface mmap, got %v", err)
			}
			tr.assertZeroLeaks(t)
		}

		// 5e: H16ExecSync error mid-fence-chain (at dec1 while holding dec0's outFence!) -> 0 leaked fences!
		{
			var ctr extCounters
			tr := makeExtTr(ane.CapH16ExternalSurfaces, &ctr)
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine: %v", err)
			}
			tr.execSyncHook = func(_ int, hwx []byte, inFence int32, _ bool) error {
				if bytes.Equal(hwx, hwxDec1) {
					if inFence < 0 {
						t.Errorf("expected live inFence from dec0 on dec1 ExecSync")
					}
					return syscall.EIO
				}
				return nil
			}
			if _, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 2, Sample: SampleParams{Temp: 0}}, nil); !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO from dec1 ExecSync, got %v", err)
			}
			if tr.OpenFencesCount() != 0 {
				t.Fatalf("leaked %d sync_file fence(s) after mid-chain ExecSync error", tr.OpenFencesCount())
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}

		// 5f: Intra-program aliasing guard rejects duplicate FD across slots.
		{
			dupFD := int32(42)
			if err := validateNoIntraProgramAliasing(&ane.ExternalSurfaceBindings{
				Stage0Inputs: map[int]int32{0: dupFD, 1: dupFD},
			}); err == nil {
				t.Fatalf("expected aliasing rejection for duplicate input fds")
			}
			if err := validateNoIntraProgramAliasing(&ane.ExternalSurfaceBindings{
				Stage0Inputs: map[int]int32{0: dupFD},
				Stage0Output: &dupFD,
			}); err == nil {
				t.Fatalf("expected aliasing rejection for input/output fd collision")
			}
		}
	})
}

// buildRealisticAlignedHWX mirrors real Vane/Hwx.lean output:
//   - __FVMLIB segment vmsize (+0x20) is 16 KiB-aligned allocSize
//   - __FVMLIB section name is "__const" (inputs) or "__data" (outputs), NOT shortName
//   - On H16 (alignSectSize=true), section header size (soff+0x28) is ALSO 16 KiB-aligned allocSize
//   - LC_BUF_REF (cmd=0x40) carries vmBase at [0x10..0x18] and shortName at [0x18..0x20]
//   - Tensor descriptors (cmd=4, subtype=3) carry exact logical span (n * batchStride)
func buildRealisticAlignedHWX(chip uint32, surfaces []syntheticSurface, alignSectSize bool) []byte {
	hwx := buildSyntheticHWX(chip, surfaces)
	ncmds := binary.LittleEndian.Uint32(hwx[0x10:])
	cursor := 32
	var lastVmBase uint64
	for ci := uint32(0); ci < ncmds; ci++ {
		cmd := binary.LittleEndian.Uint32(hwx[cursor:])
		cmdsize := int(binary.LittleEndian.Uint32(hwx[cursor+4:]))
		if cmd == 0x19 && cmdsize >= 72 {
			segname, err := readFixedASCIIZero(hwx, cursor+8, 16)
			if err == nil && segname == "__FVMLIB" {
				vmsize := binary.LittleEndian.Uint64(hwx[cursor+0x20:])
				initprot := binary.LittleEndian.Uint32(hwx[cursor+0x3c:])
				aligned := uint64(AlignUp(int(vmsize), ane.PageSize16K))
				binary.LittleEndian.PutUint64(hwx[cursor+0x20:], aligned)
				soff := cursor + 72
				sectName := "__const"
				if initprot == 2 {
					sectName = "__data"
				}
				clear(hwx[soff : soff+16])
				copy(hwx[soff:soff+16], sectName)
				lastVmBase = binary.LittleEndian.Uint64(hwx[soff+0x20:])
				if alignSectSize {
					binary.LittleEndian.PutUint64(hwx[soff+0x28:], aligned)
				}
			}
		} else if cmd == 0x40 && cmdsize >= 32 {
			binary.LittleEndian.PutUint64(hwx[cursor+0x10:], lastVmBase)
		}
		cursor += cmdsize
	}
	return hwx
}

// TestExternalSurfaces16KAlignedHWXVMSize is a regression test for real Vane/Hwx.lean
// binaries on both H16 (M4: "__const"/"__data" sections with BOTH vmsize AND sectSize
// 16 KiB-aligned, resolving exact logical span via LC_BUF_REF -> tensor descriptor) and
// H17 (M5: "__const"/"__data" sections with 16 KiB-aligned vmsize). Non-16 KiB-multiple
// sizes like xBytes=57344 (Qwen2.5-0.5B D=896) and outBytes=286720 (Qwen3 last lm_head)
// must activate external surfaces cleanly and produce bit-exact logits on both chips.
func TestExternalSurfaces16KAlignedHWXVMSize(t *testing.T) {
	for _, tc := range []struct {
		name          string
		chip          uint32
		alignSectSize bool
	}{
		{"h16_m4_aligned_vmsize_and_sectsize", ane.ChipH16, true},
		{"h17_m5_aligned_vmsize", ane.ChipH17, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			const (
				D          = 896 // xBytes = 896*64 = 57344 (not 16 KiB aligned; vmsize = 65536)
				numLayers  = 1
				numHeads   = 1
				numKVHeads = 1
				headDim    = 4
				vocabSize  = 4480 // outBytes = 4480*64 = 286720 (not 16 KiB aligned; vmsize = 294912)
				ctxLen     = 8
				P          = ctxLen - 1
			)

			xBytes := SurfSpan(D, 1, 1)
			ropeBytes := SurfSpan(headDim/2, 1, 1)
			maskBytes := SurfRow(ctxLen)
			kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
			kvNewBytes := SurfSpan(numKVHeads, 1, headDim)
			lmOutBytes := SurfSpan(vocabSize, 1, 1)

			if xBytes != 57344 || lmOutBytes != 286720 {
				t.Fatalf("unexpected test sizes: xBytes=%d lmOutBytes=%d", xBytes, lmOutBytes)
			}

			modelDir := t.TempDir()
			buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
			embedVals := make([]uint16, vocabSize*D)
			for id := 0; id < 260; id++ {
				embedVals[id*D+0] = fp16.FromFloat32(float32(id))
			}
			if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
				t.Fatal(err)
			}

			writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), 1, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
			writeUnaryChain(t, filepath.Join(modelDir, "final_norm"), xBytes, xBytes)
			writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, lmOutBytes)

			patchAligned := func(sub string) []byte {
				p := filepath.Join(modelDir, sub, "stage0.hwx")
				orig, err := os.ReadFile(p)
				if err != nil {
					t.Fatal(err)
				}
				specs, err := parseHWXSurfaceSpecs(orig)
				if err != nil {
					t.Fatalf("parse orig %s: %v", sub, err)
				}
				var surfs []syntheticSurface
				for _, sp := range specs {
					surfs = append(surfs, syntheticSurface{dir: sp.dir, size: uint64(sp.logicalSize)})
				}
				aligned := buildRealisticAlignedHWX(tc.chip, surfs, tc.alignSectSize)
				if err := os.WriteFile(p, aligned, 0o600); err != nil {
					t.Fatal(err)
				}
				// Verify parseHWXSurfaceSpecs recovers exact logicalSize AND 16K-aligned allocSize
				// even when __FVMLIB section names are "__const"/"__data" and sectSize == vmsize (H16)!
				gotSpecs, err := parseHWXSurfaceSpecs(aligned)
				if err != nil {
					t.Fatalf("parse aligned %s: %v", sub, err)
				}
				for i, sp := range gotSpecs {
					if sp.logicalSize != specs[i].logicalSize {
						t.Fatalf("%s surf[%d] logicalSize=%d, want %d", sub, i, sp.logicalSize, specs[i].logicalSize)
					}
					wantAlloc := AlignUp(specs[i].logicalSize, ane.PageSize16K)
					if sp.allocSize != wantAlloc {
						t.Fatalf("%s surf[%d] allocSize=%d, want %d", sub, i, sp.allocSize, wantAlloc)
					}
				}
				return aligned
			}
			hwxDec := patchAligned("dec0")
			hwxFN := patchAligned("final_norm")
			hwxLM := patchAligned("lm0")

			rawModel, _ := json.Marshal(map[string]any{
				"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": numHeads,
				"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
				"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
				"tokenizer_path": "tokenizer.json", "final_norm_chain": "final_norm/chain.json",
				"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1}},
				"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
			})
			if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
				t.Fatal(err)
			}

			xAligned := AlignUp(xBytes, 64)
			kvNewAligned := AlignUp(kvNewBytes, 64)
			makeTr := func(capFlags uint64) *extTrackingMockTransport {
				base := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
					"/dev/accel/accel0": {
						ABIVersion: ane.ABIV3,
						ChipFamily: tc.chip,
					},
				}, nil)
				tr := &extTrackingMockTransport{
					ExternalMockTransport: ane.NewExternalMockTransport(base, capFlags),
					openFDs:               map[int]bool{},
					loadedFDs:             map[int]bool{},
					fdToHWX:               map[int][]byte{},
					activeMmaps:           map[uintptr]int{},
				}
				tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
					switch {
					case bytes.Equal(hwx, hwxDec):
						out := make([]byte, xAligned+2*kvNewAligned)
						x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
						binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+1.0))
						return out
					case bytes.Equal(hwx, hwxFN):
						out := make([]byte, xBytes)
						copy(out, inputs[0][:xBytes])
						return out
					case bytes.Equal(hwx, hwxLM):
						x0 := int(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
						pick := x0
						if pick > 'B' {
							pick = 256
						}
						out := make([]byte, lmOutBytes)
						for v := 0; v < vocabSize; v++ {
							val := float32(-2.0)
							if v == pick {
								val = 9.5
							}
							binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
						}
						return out
					default:
						t.Fatalf("unexpected hwx")
						return nil
					}
				}
				return tr
			}

			trRef := makeTr(0)
			engRef, err := OpenEngine(trRef, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine ref: %v", err)
			}
			resRef, err := engRef.Generate([]int32{64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
			if err != nil {
				t.Fatalf("Generate ref: %v", err)
			}
			logitsRef := append([]float32(nil), engRef.LastLogits()...)
			_ = engRef.Close()
			trRef.assertZeroLeaks(t)

			trExt := makeTr(ane.CapH16ExternalSurfaces)
			engExt, err := OpenEngine(trExt, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine ext: %v", err)
			}
			resExt, err := engExt.Generate([]int32{64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
			if err != nil {
				t.Fatalf("Generate ext: %v", err)
			}
			if !resExt.ExternalSurfaces || !engExt.extDecodeActive || !engExt.extLMHeadActive {
				t.Fatalf("expected external surfaces active on %s: res=%v dec=%v lm=%v",
					tc.name, resExt.ExternalSurfaces, engExt.extDecodeActive, engExt.extLMHeadActive)
			}
			if trExt.LoadExternalCalls == 0 || trExt.ExecSyncCalls == 0 {
				t.Fatalf("expected LoadExternalCalls/ExecSyncCalls > 0, got %d/%d", trExt.LoadExternalCalls, trExt.ExecSyncCalls)
			}
			if resExt.Text != "AB" || !reflect.DeepEqual(resExt.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(engExt.LastLogits(), logitsRef) {
				t.Fatalf("bit-exact mismatch on %s: got %q (%v) want %q (%v)",
					tc.name, resExt.Text, resExt.GeneratedTokens, resRef.Text, resRef.GeneratedTokens)
			}
			_ = engExt.Close()
			trExt.assertZeroLeaks(t)
		})
	}
}

// writeTwoStageDecodeChain writes a 2-stage DAG decode chunk so inspectSingleStageChain
// marks it ineligible (!plans.allDecOK) while 1-stage final_norm -> lm_head remains eligible.
func writeTwoStageDecodeChain(
	t *testing.T,
	dir string,
	xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes int,
) (hwx0, hwx1 []byte) {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	offX := 0
	offCos := AlignUp(offX+xBytes, 64)
	offSin := AlignUp(offCos+ropeBytes, 64)
	offMask := AlignUp(offSin+ropeBytes, 64)
	packedIn := AlignUp(offMask+maskBytes, 64)

	outOffK := AlignUp(xBytes, 64)
	outOffV := AlignUp(outOffK+kvNewBytes, 64)
	totalOut := AlignUp(outOffV+kvNewBytes, 64)

	hwx0 = buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(packedIn)},
		{dir: 1, size: uint64(kvCacheBytes)},
		{dir: 1, size: uint64(kvCacheBytes)},
		{dir: 2, size: uint64(totalOut)},
	})
	hwx1 = buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(xBytes)},
		{dir: 2, size: uint64(xBytes)},
	})
	if err := os.WriteFile(filepath.Join(dir, "s0.hwx"), hwx0, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "s1.hwx"), hwx1, 0o600); err != nil {
		t.Fatal(err)
	}
	s0Man, _ := json.Marshal(map[string]any{
		"verification": "semantic",
		"outputs": []any{
			map[string]any{"name": "x_mid", "offset": 0, "bytes": xBytes},
			map[string]any{"name": "k_new", "offset": outOffK, "bytes": kvNewBytes},
			map[string]any{"name": "v_new", "offset": outOffV, "bytes": kvNewBytes},
		},
	})
	if err := os.WriteFile(filepath.Join(dir, "s0_manifest.json"), s0Man, 0o600); err != nil {
		t.Fatal(err)
	}
	chainRaw, _ := json.Marshal(map[string]any{
		"version": 2, "kind": "dag", "verification": "semantic",
		"inputs": []any{
			map[string]any{"name": "x", "bytes": xBytes},
			map[string]any{"name": "cos", "bytes": ropeBytes},
			map[string]any{"name": "sin", "bytes": ropeBytes},
			map[string]any{"name": "attn_mask", "bytes": maskBytes},
			map[string]any{"name": "k_cache", "bytes": kvCacheBytes},
			map[string]any{"name": "v_cache", "bytes": kvCacheBytes},
		},
		"stages": []any{
			map[string]any{
				"name": "s0", "hwx": "s0.hwx", "manifest": "s0_manifest.json",
				"inputs": []any{
					map[string]any{"from": "packed", "slots": []any{
						map[string]any{"from": "input", "index": 0, "dst_offset": offX, "bytes": xBytes},
						map[string]any{"from": "input", "index": 1, "dst_offset": offCos, "bytes": ropeBytes},
						map[string]any{"from": "input", "index": 2, "dst_offset": offSin, "bytes": ropeBytes},
						map[string]any{"from": "input", "index": 3, "dst_offset": offMask, "bytes": maskBytes},
					}},
					map[string]any{"from": "input", "index": 4},
					map[string]any{"from": "input", "index": 5},
				},
			},
			map[string]any{
				"name": "s1", "hwx": "s1.hwx",
				"inputs": []any{
					map[string]any{"from": "stage", "stage": "s0", "output": 0},
				},
			},
		},
		"outputs": []any{
			map[string]any{"name": "x_out", "stage": "s1", "output": 0},
			map[string]any{"name": "k_new", "stage": "s0", "output": 1},
			map[string]any{"name": "v_new", "stage": "s0", "output": 2},
		},
	})
	if err := os.WriteFile(filepath.Join(dir, "chain.json"), chainRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	return hwx0, hwx1
}

// TestExternalWin1WithMultiStageDecodeChunk is a regression test for Defect 2:
// when !plans.allDecOK (2-stage decode chunk) && plans.fnChainLM (1-stage final_norm -> lm_head),
// loadDecodePhaseExternal MUST bind non-nil e.kCache/e.vCache and preserve them across
// PrefillStep phase swaps and DecodeStep.
func TestExternalWin1WithMultiStageDecodeChunk(t *testing.T) {
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 12
		prefillLen = 2
		P          = ctxLen - 1
		Ppre       = ctxLen - prefillLen
	)

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D] = fp16.FromFloat32(float32(id))
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatal(err)
	}

	xDec := SurfSpan(D, 1, 1)
	ropeDec := SurfSpan(headDim/2, 1, 1)
	maskDec := SurfRow(ctxLen)
	kvDec := SurfSpan(numKVHeads, P, headDim)
	kvNewDec := SurfSpan(numKVHeads, 1, headDim)

	xPre := SurfSpan(D, 1, prefillLen)
	ropePre := SurfSpan(headDim/2, 1, prefillLen)
	maskPre := SurfSpan(1, prefillLen, ctxLen)
	kvPre := SurfSpan(numKVHeads, Ppre, headDim)
	kvNewPre := SurfSpan(numKVHeads, prefillLen, headDim)

	hwxDecS0, hwxDecS1 := writeTwoStageDecodeChain(t, filepath.Join(modelDir, "dec0"), xDec, ropeDec, maskDec, kvDec, kvNewDec)
	writeLayerChunkChain(t, filepath.Join(modelDir, "pre0"), xPre, ropePre, maskPre, kvPre, kvNewPre)
	writeUnaryChain(t, filepath.Join(modelDir, "final_norm"), xDec, xDec)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDec, SurfSpan(vocabSize, 1, 1))

	hwxPre, _ := os.ReadFile(filepath.Join(modelDir, "pre0", "stage0.hwx"))
	hwxFN, _ := os.ReadFile(filepath.Join(modelDir, "final_norm", "stage0.hwx"))
	hwxLM, _ := os.ReadFile(filepath.Join(modelDir, "lm0", "stage0.hwx"))

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "llama", "hidden_size": D, "num_layers": 1, "num_heads": 1,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"prefill_len": prefillLen, "rope_theta": 10000.0, "eos_token_ids": []int32{256},
		"embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
		"final_norm_chain": "final_norm/chain.json",
		"decode_chunks":    []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1}},
		"prefill_chunks":   []any{map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": 1}},
		"lm_head_chunks":   []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatal(err)
	}

	decOutOffK := AlignUp(xDec, 64)
	decTotalOut := AlignUp(AlignUp(decOutOffK+kvNewDec, 64)+kvNewDec, 64)
	preOutOffK := AlignUp(xPre, 64)
	preTotalOut := AlignUp(AlignUp(preOutOffK+kvNewPre, 64)+kvNewPre, 64)

	sawPrefillKV := false
	tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	tr.maxLoadedPrograms = 4 // fits 2-stage dec0 + final_norm + lm0 = 4; pre0 forces phase swap
	tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
		switch {
		case bytes.Equal(hwx, hwxDecS0):
			if fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[1][0:])) == 77.0 {
				sawPrefillKV = true
			}
			out := make([]byte, decTotalOut)
			x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
			binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+1.0))
			binary.LittleEndian.PutUint16(out[decOutOffK:], fp16.FromFloat32(77.0))
			return out
		case bytes.Equal(hwx, hwxDecS1):
			out := make([]byte, xDec)
			copy(out, inputs[0][:xDec])
			return out
		case bytes.Equal(hwx, hwxPre):
			out := make([]byte, preTotalOut)
			copy(out[:xPre], inputs[0][:xPre])
			binary.LittleEndian.PutUint16(out[preOutOffK:], fp16.FromFloat32(77.0))
			return out
		case bytes.Equal(hwx, hwxFN):
			out := make([]byte, xDec)
			copy(out, inputs[0][:xDec])
			return out
		case bytes.Equal(hwx, hwxLM):
			x0 := int(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
			pick := x0
			if pick > 'B' {
				pick = 256
			}
			out := make([]byte, SurfSpan(vocabSize, 1, 1))
			for v := 0; v < vocabSize; v++ {
				val := float32(-1.0)
				if v == pick {
					val = 9.0
				}
				binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
			}
			return out
		default:
			t.Fatalf("unexpected hwx")
			return nil
		}
	}

	eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
	if err != nil {
		t.Fatalf("OpenEngine: %v", err)
	}
	if !eng.extEnabled || eng.extDecodeActive || !eng.extFinalNorm || !eng.extLMHeadActive {
		t.Fatalf("expected Win1 active with multi-stage decode: enabled=%v dec=%v fn=%v lm=%v",
			eng.extEnabled, eng.extDecodeActive, eng.extFinalNorm, eng.extLMHeadActive)
	}
	if eng.kCache[0] == nil || eng.vCache[0] == nil {
		t.Fatalf("expected non-nil kCache/vCache when !plans.allDecOK && plans.fnChainLM")
	}

	// Run 3-token prompt (1 prefill step causing phase swap + 1 tail decode step + autoregressive decode).
	res, err := eng.Generate([]int32{64, 64, 64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}
	if !sawPrefillKV || res.Text != "AB" || !res.ExternalSurfaces {
		t.Fatalf("unexpected result: sawPrefillKV=%v text=%q ext=%v", sawPrefillKV, res.Text, res.ExternalSurfaces)
	}
	_ = eng.Close()
	tr.assertZeroLeaks(t)
}

// TestExternalSurfacesFP16PreconditionsEnforced is a regression test for Defect 3:
// requires_ne_norm_inputs and requires_non_nan_inputs (whether declared on chain.json
// or stage manifest.json) must reject -0.0 / NaN inputs under ExternalMockTransport,
// both on direct ComputeLogits calls and across inter-chunk edges.
func TestExternalSurfacesFP16PreconditionsEnforced(t *testing.T) {
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		P          = ctxLen - 1
	)

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	setupModel := func(t *testing.T, dec1StageNeNorm, fnNeNorm, fnNonNaN bool) (string, []byte, []byte, []byte, []byte) {
		t.Helper()
		dir := t.TempDir()
		buildByteLevelTokenizerFile(t, filepath.Join(dir, "tokenizer.json"))
		if err := os.WriteFile(filepath.Join(dir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600); err != nil {
			t.Fatal(err)
		}
		writeDedicatedXMultiLayerChunkChain(t, filepath.Join(dir, "dec0"), 1, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
		writeDedicatedXMultiLayerChunkChain(t, filepath.Join(dir, "dec1"), 1, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
		writeUnaryChain(t, filepath.Join(dir, "final_norm"), xBytes, xBytes)
		writeUnaryChain(t, filepath.Join(dir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))

		if dec1StageNeNorm {
			// Set requires_ne_norm_inputs in dec1's STAGE manifest (not chain.json!) to verify LoadStageManifestMeta!
			p := filepath.Join(dir, "dec1", "stage0_manifest.json")
			raw, _ := os.ReadFile(p)
			var doc map[string]any
			_ = json.Unmarshal(raw, &doc)
			doc["requires_ne_norm_inputs"] = true
			out, _ := json.Marshal(doc)
			_ = os.WriteFile(p, out, 0o600)
		}
		if fnNeNorm || fnNonNaN {
			p := filepath.Join(dir, "final_norm", "chain.json")
			raw, _ := os.ReadFile(p)
			var doc map[string]any
			_ = json.Unmarshal(raw, &doc)
			if fnNeNorm {
				doc["requires_ne_norm_inputs"] = true
			}
			if fnNonNaN {
				doc["requires_non_nan_inputs"] = true
			}
			out, _ := json.Marshal(doc)
			_ = os.WriteFile(p, out, 0o600)
		}

		rawModel, _ := json.Marshal(map[string]any{
			"version": 1, "arch": "llama", "hidden_size": D, "num_layers": 2, "num_heads": 1,
			"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
			"rope_theta": 10000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
			"tokenizer_path": "tokenizer.json", "final_norm_chain": "final_norm/chain.json",
			"decode_chunks": []any{
				map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
				map[string]any{"chain": "dec1/chain.json", "layer_start": 1, "layer_count": 1},
			},
			"lm_head_chunks": []any{
				map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize},
			},
		})
		if err := os.WriteFile(filepath.Join(dir, "model.json"), rawModel, 0o600); err != nil {
			t.Fatal(err)
		}
		h0, _ := os.ReadFile(filepath.Join(dir, "dec0", "stage0.hwx"))
		h1, _ := os.ReadFile(filepath.Join(dir, "dec1", "stage0.hwx"))
		hfn, _ := os.ReadFile(filepath.Join(dir, "final_norm", "stage0.hwx"))
		hlm, _ := os.ReadFile(filepath.Join(dir, "lm0", "stage0.hwx"))
		return dir, h0, h1, hfn, hlm
	}

	xAligned := AlignUp(xBytes, 64)
	kvNewAligned := AlignUp(kvNewBytes, 64)

	// Subtest A: final_norm requires_ne_norm_inputs=true -> rejects -0.0 and NaN on ComputeLogits!
	t.Run("final_norm_ne_norm_rejects_negzero_and_nan", func(t *testing.T) {
		dir, _, _, hfn, hlm := setupModel(t, false, true, false)
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
			if bytes.Equal(hwx, hfn) {
				return make([]byte, xBytes)
			}
			if bytes.Equal(hwx, hlm) {
				return make([]byte, SurfSpan(vocabSize, 1, 1))
			}
			return make([]byte, xAligned+2*kvNewAligned)
		}
		eng, err := OpenEngine(tr, dir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if !eng.extFinalNorm || eng.extFinalNormInExt {
			t.Fatalf("expected extFinalNorm=true (Win1) and extFinalNormInExt=false (guard), got %v/%v",
				eng.extFinalNorm, eng.extFinalNormInExt)
		}
		badNegZero := make([]byte, xBytes)
		binary.LittleEndian.PutUint16(badNegZero[0:], fp16.NegZero)
		if _, err := eng.ComputeLogits(badNegZero); err == nil {
			t.Fatalf("expected ComputeLogits to reject -0.0 when final_norm requires_ne_norm_inputs")
		}
		badNaN := make([]byte, xBytes)
		binary.LittleEndian.PutUint16(badNaN[0:], 0x7e00)
		if _, err := eng.ComputeLogits(badNaN); err == nil {
			t.Fatalf("expected ComputeLogits to reject NaN when final_norm requires_ne_norm_inputs")
		}
		good := make([]byte, xBytes)
		if _, err := eng.ComputeLogits(good); err != nil {
			t.Fatalf("expected ComputeLogits to accept canonical +0.0, got %v", err)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Subtest B: final_norm requires_non_nan_inputs=true -> rejects NaN, allows -0.0!
	t.Run("final_norm_non_nan_rejects_nan_allows_negzero", func(t *testing.T) {
		dir, _, _, hfn, hlm := setupModel(t, false, false, true)
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
			if bytes.Equal(hwx, hfn) {
				return make([]byte, xBytes)
			}
			if bytes.Equal(hwx, hlm) {
				return make([]byte, SurfSpan(vocabSize, 1, 1))
			}
			return make([]byte, xAligned+2*kvNewAligned)
		}
		eng, err := OpenEngine(tr, dir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		badNaN := make([]byte, xBytes)
		binary.LittleEndian.PutUint16(badNaN[0:], 0x7e00)
		if _, err := eng.ComputeLogits(badNaN); err == nil {
			t.Fatalf("expected ComputeLogits to reject NaN")
		}
		negZero := make([]byte, xBytes)
		binary.LittleEndian.PutUint16(negZero[0:], fp16.NegZero)
		if _, err := eng.ComputeLogits(negZero); err != nil {
			t.Fatalf("expected ComputeLogits to accept -0.0 when only requires_non_nan_inputs=true, got %v", err)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Subtest C: dec0 outputs -0.0 into dec1 (which has stage manifest requires_ne_norm_inputs=true) ->
	// zero-copy chaining dec0->dec1 is declined and ValidateFP16Inputs rejects -0.0 before dec1 ExecSync!
	t.Run("inter_chunk_stage_manifest_ne_norm_rejects_negzero_output", func(t *testing.T) {
		dir, _, _, hfn, hlm := setupModel(t, true, false, false)
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		decCalls := 0
		tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
			if bytes.Equal(hwx, hfn) {
				return make([]byte, xBytes)
			}
			if bytes.Equal(hwx, hlm) {
				return make([]byte, SurfSpan(vocabSize, 1, 1))
			}
			decCalls++
			out := make([]byte, xAligned+2*kvNewAligned)
			if decCalls == 1 {
				// Emit -0.0 in dec0's x_out!
				binary.LittleEndian.PutUint16(out[0:], fp16.NegZero)
			}
			return out
		}
		eng, err := OpenEngine(tr, dir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if eng.decodeChunks[1].extXChainedIn {
			t.Fatalf("expected dec1.extXChainedIn=false when dec1 stage manifest sets requires_ne_norm_inputs=true")
		}
		if _, err := eng.DecodeLayersStep(0); err == nil {
			t.Fatalf("expected DecodeLayersStep to reject -0.0 passed from dec0 to dec1")
		}
		if decCalls != 1 {
			t.Fatalf("expected dec1 ExecSync to be blocked before executing, got decCalls=%d", decCalls)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})
}

// TestRuntimeStreamDecodeTransitionPreservesNonExtHidden is a regression test for Defect 4:
// when extDecodeActive == true && extLMHeadActive == false (e.g. 2-stage lm_head, extLMHeadIn == nil)
// and ensureLMHeadChunkLoaded hits LOAD ENOMEM at runtime, enterStreamDecodeFromRuntime MUST
// snapshot xHidden BEFORE unloadDecodeChains unmaps decodeChunks[N-1]'s output surface.
func TestRuntimeStreamDecodeTransitionPreservesNonExtHidden(t *testing.T) {
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		P          = ctxLen - 1
	)

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D] = fp16.FromFloat32(float32(id))
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatal(err)
	}

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), 1, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)

	// Write two 2-stage lm_head chunks so plans.allLMOK == false (extLMHeadActive == false, extLMHeadIn == nil!).
	writeTwoStageLM := func(sub string, vCount int) ([]byte, []byte) {
		dir := filepath.Join(modelDir, sub)
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		outBytes := SurfSpan(vCount, 1, 1)
		h0 := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
			{dir: 1, size: uint64(xBytes)},
			{dir: 2, size: uint64(xBytes)},
		})
		h1 := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
			{dir: 1, size: uint64(xBytes)},
			{dir: 2, size: uint64(outBytes)},
		})
		_ = os.WriteFile(filepath.Join(dir, "s0.hwx"), h0, 0o600)
		_ = os.WriteFile(filepath.Join(dir, "s1.hwx"), h1, 0o600)
		cm, _ := json.Marshal(map[string]any{
			"version": 2, "kind": "dag", "verification": "semantic",
			"inputs": []any{map[string]any{"name": "x", "bytes": xBytes}},
			"stages": []any{
				map[string]any{"name": "s0", "hwx": "s0.hwx", "inputs": []any{map[string]any{"from": "input", "index": 0}}},
				map[string]any{"name": "s1", "hwx": "s1.hwx", "inputs": []any{map[string]any{"from": "stage", "stage": "s0", "output": 0}}},
			},
			"outputs": []any{map[string]any{"name": "y", "stage": "s1", "output": 0}},
		})
		_ = os.WriteFile(filepath.Join(dir, "chain.json"), cm, 0o600)
		return h0, h1
	}
	hwxDec0, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
	hwxLM0S0, hwxLM0S1 := writeTwoStageLM("lm0", 120)
	hwxLM1S0, hwxLM1S1 := writeTwoStageLM("lm1", 140)

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "llama", "hidden_size": D, "num_layers": 1, "num_heads": 1,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"rope_theta": 10000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
		"tokenizer_path": "tokenizer.json",
		"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1}},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": 120},
			map[string]any{"chain": "lm1/chain.json", "vocab_start": 120, "vocab_count": 140},
		},
	})
	_ = os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600)

	xAligned := AlignUp(xBytes, 64)
	kvNewAligned := AlignUp(kvNewBytes, 64)

	baseTr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	// Cap = 3 during OpenEngine: dec0 (1) + lm0 (2 stages) = 3; lm1 hits ENOMEM -> streamLMHead=true!
	baseTr.maxLoadedPrograms = 3
	baseTr.loadCapacityErr = syscall.ENOMEM
	baseTr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
		switch {
		case bytes.Equal(hwx, hwxDec0):
			out := make([]byte, xAligned+2*kvNewAligned)
			x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
			binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+1.0))
			return out
		case bytes.Equal(hwx, hwxLM0S0), bytes.Equal(hwx, hwxLM1S0):
			out := make([]byte, xBytes)
			copy(out, inputs[0][:xBytes])
			return out
		case bytes.Equal(hwx, hwxLM0S1), bytes.Equal(hwx, hwxLM1S1):
			vStart, vCount := 0, 120
			if bytes.Equal(hwx, hwxLM1S1) {
				vStart, vCount = 120, 140
			}
			x0 := int(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
			pick := x0
			if pick > 'B' {
				pick = 256
			}
			out := make([]byte, SurfSpan(vCount, 1, 1))
			for v := 0; v < vCount; v++ {
				val := float32(-2.0)
				if vStart+v == pick {
					val = 9.0
				}
				binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
			}
			return out
		default:
			t.Fatalf("unexpected hwx")
			return nil
		}
	}

	// Poison every unmapped buffer so reading xHidden after unloadDecodeChains would fail immediately!
	origTr := &poisonOnMunmapExtTransport{extTrackingMockTransport: baseTr}
	eng, err := OpenEngine(origTr, modelDir, EngineOptions{InPlace: true})
	if err != nil {
		t.Fatalf("OpenEngine: %v", err)
	}
	if !eng.extDecodeActive || eng.extLMHeadActive || eng.extLMHeadIn != nil {
		t.Fatalf("expected extDecodeActive=true, extLMHeadActive=false, extLMHeadIn=nil; got %v/%v/%v",
			eng.extDecodeActive, eng.extLMHeadActive, eng.extLMHeadIn != nil)
	}

	// Shrink runtime capacity to 2 (fits 2-stage lm1 ONLY after evicting dec0 via enterStreamDecodeFromRuntime!).
	baseTr.maxLoadedPrograms = 2
	res, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate during runtime streamDecode transition: %v", err)
	}
	if !res.StreamDecode || res.Text != "AB" {
		t.Fatalf("unexpected result after runtime transition: streamDecode=%v text=%q want \"AB\"", res.StreamDecode, res.Text)
	}
	_ = eng.Close()
	baseTr.assertZeroLeaks(t)
}

type poisonOnMunmapExtTransport struct {
	*extTrackingMockTransport
}

func (p *poisonOnMunmapExtTransport) Munmap(b []byte) error {
	for i := range b {
		b[i] = 0xDD
	}
	return p.extTrackingMockTransport.Munmap(b)
}

// TestExternalPartialRopeMaskPackedAndDuplicateDedicatedFailClosed is a regression test for Defect 5:
//  1. A chunk packing [cos, sin] (subset of {1,2,3}) into shared extRopeMask with dedicated attn_mask
//     MUST still write attn_mask on every decode step.
//  2. A chunk duplicating a logical input across two dedicated physical input slots MUST fail closed
//     out of external ExecSync mode into standard StepInto without silently skipping writes.
func TestExternalPartialRopeMaskPackedAndDuplicateDedicatedFailClosed(t *testing.T) {
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		P          = ctxLen - 1
	)

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	// Subtest A: packed [cos, sin] (shared extRopeMask) + dedicated attn_mask + packed [x, k_cache, v_cache].
	t.Run("partial_rope_packed_still_writes_dedicated_mask", func(t *testing.T) {
		modelDir := t.TempDir()
		buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
		embedVals := make([]uint16, vocabSize*D)
		for id := 0; id < vocabSize; id++ {
			embedVals[id*D] = fp16.FromFloat32(float32(id))
		}
		_ = os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600)

		decDir := filepath.Join(modelDir, "dec0")
		_ = os.MkdirAll(decDir, 0o755)
		offCos := 0
		offSin := AlignUp(ropeBytes, 64)
		packedCosSin := AlignUp(offSin+ropeBytes, 64)

		offX := 0
		offK := AlignUp(xBytes, 64)
		offV := AlignUp(offK+kvCacheBytes, 64)
		packedXKV := AlignUp(offV+kvCacheBytes, 64)

		outOffK := AlignUp(xBytes, 64)
		outOffV := AlignUp(outOffK+kvNewBytes, 64)
		totalOut := AlignUp(outOffV+kvNewBytes, 64)

		hwxDec := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
			{dir: 1, size: uint64(packedCosSin)},
			{dir: 1, size: uint64(maskBytes)},
			{dir: 1, size: uint64(packedXKV)},
			{dir: 2, size: uint64(totalOut)},
		})
		_ = os.WriteFile(filepath.Join(decDir, "stage0.hwx"), hwxDec, 0o600)
		s0Man, _ := json.Marshal(map[string]any{
			"verification": "semantic",
			"outputs": []any{
				map[string]any{"name": "x_out", "offset": 0, "bytes": xBytes},
				map[string]any{"name": "k_new", "offset": outOffK, "bytes": kvNewBytes},
				map[string]any{"name": "v_new", "offset": outOffV, "bytes": kvNewBytes},
			},
		})
		_ = os.WriteFile(filepath.Join(decDir, "stage0_manifest.json"), s0Man, 0o600)
		cm, _ := json.Marshal(map[string]any{
			"version": 2, "kind": "dag", "verification": "semantic",
			"inputs": []any{
				map[string]any{"name": "x", "bytes": xBytes},
				map[string]any{"name": "cos", "bytes": ropeBytes},
				map[string]any{"name": "sin", "bytes": ropeBytes},
				map[string]any{"name": "attn_mask", "bytes": maskBytes},
				map[string]any{"name": "k_cache", "bytes": kvCacheBytes},
				map[string]any{"name": "v_cache", "bytes": kvCacheBytes},
			},
			"stages": []any{
				map[string]any{
					"name": "s0", "hwx": "stage0.hwx", "manifest": "stage0_manifest.json",
					"inputs": []any{
						map[string]any{"from": "packed", "slots": []any{
							map[string]any{"from": "input", "index": 1, "dst_offset": offCos, "bytes": ropeBytes},
							map[string]any{"from": "input", "index": 2, "dst_offset": offSin, "bytes": ropeBytes},
						}},
						map[string]any{"from": "input", "index": 3},
						map[string]any{"from": "packed", "slots": []any{
							map[string]any{"from": "input", "index": 0, "dst_offset": offX, "bytes": xBytes},
							map[string]any{"from": "input", "index": 4, "dst_offset": offK, "bytes": kvCacheBytes},
							map[string]any{"from": "input", "index": 5, "dst_offset": offV, "bytes": kvCacheBytes},
						}},
					},
				},
			},
			"outputs": []any{
				map[string]any{"name": "x_out", "stage": "s0", "output": 0},
				map[string]any{"name": "k_new", "stage": "s0", "output": 1},
				map[string]any{"name": "v_new", "stage": "s0", "output": 2},
			},
		})
		_ = os.WriteFile(filepath.Join(decDir, "chain.json"), cm, 0o600)
		writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))
		hwxLM, _ := os.ReadFile(filepath.Join(modelDir, "lm0", "stage0.hwx"))

		rawModel, _ := json.Marshal(map[string]any{
			"version": 1, "arch": "llama", "hidden_size": D, "num_layers": 1, "num_heads": 1,
			"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
			"rope_theta": 10000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
			"tokenizer_path": "tokenizer.json",
			"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1}},
			"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
		})
		_ = os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600)

		maskChecks := 0
		stepPos := 0
		wantMaskVal := fp16.FromFloat32(-1000.0)
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
			if bytes.Equal(hwx, hwxDec) {
				// inputs[1] is dedicated attn_mask! Verify it was written for stepPos!
				maskIn := inputs[1]
				for col := 0; col < ctxLen; col++ {
					got := binary.LittleEndian.Uint16(maskIn[2*col:])
					want := wantMaskVal
					if col < stepPos || col == ctxLen-1 {
						want = fp16.PosZero
					}
					if got != want {
						t.Errorf("stepPos=%d dedicated attn_mask col=%d: got 0x%04x want 0x%04x", stepPos, col, got, want)
					}
				}
				maskChecks++
				stepPos++
				out := make([]byte, totalOut)
				copy(out[:xBytes], inputs[2][:xBytes])
				return out
			}
			if bytes.Equal(hwx, hwxLM) {
				out := make([]byte, SurfSpan(vocabSize, 1, 1))
				pick := int32('A')
				if stepPos >= 3 {
					pick = 256
				}
				binary.LittleEndian.PutUint16(out[int(pick)*64:], fp16.FromFloat32(9.0))
				return out
			}
			t.Fatalf("unexpected hwx")
			return nil
		}

		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if !eng.extDecodeActive || !eng.decodeChunks[0].usesSharedRope || len(eng.decodeChunks[0].maskInSlices) != 1 {
			t.Fatalf("expected usesSharedRope=true and 1 dedicated maskInSlice, got extDec=%v shared=%v maskSlices=%d",
				eng.extDecodeActive, eng.decodeChunks[0].usesSharedRope, len(eng.decodeChunks[0].maskInSlices))
		}
		if _, err := eng.Generate([]int32{65}, GenerateConfig{MaxTokens: 3, Sample: SampleParams{Temp: 0}}, nil); err != nil {
			t.Fatalf("Generate: %v", err)
		}
		if maskChecks != 3 {
			t.Fatalf("expected 3 dedicated attn_mask checks, got %d", maskChecks)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Subtest B: Duplicate dedicated physical input slot fails closed out of inspectSingleStageChain.
	t.Run("duplicate_dedicated_input_fails_closed", func(t *testing.T) {
		dir := t.TempDir()
		hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
			{dir: 1, size: uint64(xBytes)},
			{dir: 1, size: uint64(xBytes)},
			{dir: 2, size: uint64(xBytes)},
		})
		_ = os.WriteFile(filepath.Join(dir, "stage0.hwx"), hwx, 0o600)
		cm, _ := json.Marshal(map[string]any{
			"version": 2, "kind": "dag", "verification": "semantic",
			"inputs": []any{map[string]any{"name": "x", "bytes": xBytes}},
			"stages": []any{
				map[string]any{
					"name": "s0", "hwx": "stage0.hwx",
					"inputs": []any{
						map[string]any{"from": "input", "index": 0},
						map[string]any{"from": "input", "index": 0},
					},
				},
			},
			"outputs": []any{map[string]any{"name": "y", "stage": "s0", "output": 0}},
		})
		chainPath := filepath.Join(dir, "chain.json")
		_ = os.WriteFile(chainPath, cm, 0o600)

		info, err := inspectSingleStageChain(chainPath, []int{xBytes}, []int{xBytes})
		if err != nil || info != nil {
			t.Fatalf("expected (nil, nil) fail-closed for duplicated dedicated input, got (%v, %v)", info, err)
		}
	})
}

// TestOpenEngineEagerPrefillShapeValidation verifies Polish Item 1:
// OpenEngine validates prefill chain manifest kind, input/output counts, and declared
// input byte sizes on disk before opening any ANE device.
func TestOpenEngineEagerPrefillShapeValidation(t *testing.T) {
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		prefillLen = 2
		P          = ctxLen - 1
	)
	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	_ = os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600)

	xDec := SurfSpan(D, 1, 1)
	ropeDec := SurfSpan(headDim/2, 1, 1)
	maskDec := SurfRow(ctxLen)
	kvDec := SurfSpan(numKVHeads, P, headDim)
	kvNewDec := SurfSpan(numKVHeads, 1, headDim)
	writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xDec, ropeDec, maskDec, kvDec, kvNewDec)
	// Intentionally point prefill_chunks[0] at a unary chain (wrong input/output count!).
	writeUnaryChain(t, filepath.Join(modelDir, "bad_pre"), xDec, xDec)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDec, SurfSpan(vocabSize, 1, 1))

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "qwen2", "hidden_size": D, "num_layers": 1, "num_heads": 1,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"prefill_len": prefillLen, "rope_theta": 1000000.0, "eos_token_ids": []int32{256},
		"embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
		"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1}},
		"prefill_chunks": []any{map[string]any{"chain": "bad_pre/chain.json", "layer_start": 0, "layer_count": 1}},
		"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
	})
	_ = os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600)

	tr := newTrackingMockTransport(nil)
	if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); err == nil {
		t.Fatalf("expected OpenEngine to reject prefill_chunks[0] shape mismatch on disk")
	}
	if tr.openCount != 0 {
		t.Fatalf("expected 0 ANE Open calls on disk prefill validation failure, got %d", tr.openCount)
	}
	tr.assertZeroLeaks(t)
}

func setChainFP16Preconditions(t *testing.T, chainPath string, reqNonNaN, reqNeNorm bool) {
	t.Helper()
	raw, err := os.ReadFile(chainPath)
	if err != nil {
		t.Fatalf("read %s: %v", chainPath, err)
	}
	var doc map[string]any
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatalf("unmarshal %s: %v", chainPath, err)
	}
	doc["requires_non_nan_inputs"] = reqNonNaN
	doc["requires_ne_norm_inputs"] = reqNeNorm
	out, err := json.Marshal(doc)
	if err != nil {
		t.Fatalf("marshal %s: %v", chainPath, err)
	}
	if err := os.WriteFile(chainPath, out, 0o600); err != nil {
		t.Fatalf("write %s: %v", chainPath, err)
	}
}

// TestIncrementalKVValidationDecodeRejectsNaNAndNegZeroAndResetRecovers verifies that
// poisoned k_new / v_new rows (NaN or -0.0) emitted during external-surface decode are
// caught incrementally before the next decode step executes ExecSync, without writing
// poisoned bytes into the persistent KV cache, and that Reset() clears the error.
func TestIncrementalKVValidationDecodeRejectsNaNAndNegZeroAndResetRecovers(t *testing.T) {
	runCase := func(t *testing.T, name string, headDim int, poisonV bool, poisonBits uint16, wantErrSubstr string, useFullDecode bool) {
		t.Run(name, func(t *testing.T) {
			const (
				D          = 2
				numLayers  = 2
				numKVHeads = 2
				vocabSize  = 260
				ctxLen     = 8
				P          = ctxLen - 1
			)
			modelDir := t.TempDir()
			buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
			embedVals := make([]uint16, vocabSize*D)
			for id := 0; id < vocabSize; id++ {
				embedVals[id*D] = fp16.FromFloat32(float32(id))
			}
			if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
				t.Fatal(err)
			}

			xBytes := SurfSpan(D, 1, 1)
			ropeBytes := SurfSpan(headDim/2, 1, 1)
			maskBytes := SurfRow(ctxLen)
			kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
			kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

			decPath := writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), numLayers, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
			setChainFP16Preconditions(t, decPath, true, true)
			writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))

			rawModel, _ := json.Marshal(map[string]any{
				"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
				"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
				"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
				"tokenizer_path": "tokenizer.json",
				"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
			})
			if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
				t.Fatal(err)
			}

			hwxDec, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
			hwxLM, _ := os.ReadFile(filepath.Join(modelDir, "lm0", "stage0.hwx"))

			xAligned := AlignUp(xBytes, 64)
			kvNewAligned := AlignUp(kvNewBytes, 64)
			totalOut := xAligned + 2*numLayers*kvNewAligned
			rowStride := SurfRow(headDim)

			decExecs := 0
			emitPoison := true
			tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
				if bytes.Equal(hwx, hwxLM) {
					out := make([]byte, SurfSpan(vocabSize, 1, 1))
					binary.LittleEndian.PutUint16(out[65*64:], fp16.FromFloat32(5.0))
					return out
				}
				if bytes.Equal(hwx, hwxDec) {
					decExecs++
					out := make([]byte, totalOut)
					if emitPoison {
						// Poison layer 1's k_new or layer 0's v_new at head 1, element 1.
						if poisonV {
							v0Off := xAligned + kvNewAligned
							binary.LittleEndian.PutUint16(out[v0Off+rowStride+2:], poisonBits)
						} else {
							k1Off := xAligned + 2*kvNewAligned
							binary.LittleEndian.PutUint16(out[k1Off+rowStride+2:], poisonBits)
						}
					} else {
						// Emit valid non-zero FP16 values across all K/V outputs.
						for k := 0; k < numLayers; k++ {
							kOff := xAligned + (2*k)*kvNewAligned
							vOff := xAligned + (2*k+1)*kvNewAligned
							binary.LittleEndian.PutUint16(out[kOff:], fp16.FromFloat32(1.5))
							binary.LittleEndian.PutUint16(out[vOff:], fp16.FromFloat32(2.5))
						}
					}
					return out
				}
				t.Fatalf("unexpected hwx")
				return nil
			}

			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine: %v", err)
			}
			if !eng.extDecodeActive {
				t.Fatalf("expected extDecodeActive=true")
			}

			// Step 0 consumes clean zero-initialized KV and emits poisoned k_new/v_new.
			if useFullDecode {
				if _, err := eng.decodeTokenToLogits(65); err != nil {
					t.Fatalf("step 0 decodeTokenToLogits: %v", err)
				}
			} else {
				if _, err := eng.DecodeLayersStep(65); err != nil {
					t.Fatalf("step 0 DecodeLayersStep: %v", err)
				}
			}
			if decExecs != 1 {
				t.Fatalf("expected 1 decode exec after step 0, got %d", decExecs)
			}

			// Poisoned bytes MUST be written into the persistent KV cache (exact parity
			// with non-external mode for any subsequent PrefillStep or standard fallback),
			// while e.kvInvalidErr[layer] still blocks the next external decode ExecSync.
			cachePlane := SurfPlane(P, headDim)
			if poisonV {
				if got := binary.LittleEndian.Uint16(eng.vCache[0][cachePlane+2:]); got != poisonBits {
					t.Fatalf("expected poisoned v_new written into vCache[0] for parity: got 0x%04x, want 0x%04x", got, poisonBits)
				}
			} else {
				if got := binary.LittleEndian.Uint16(eng.kCache[1][cachePlane+2:]); got != poisonBits {
					t.Fatalf("expected poisoned k_new written into kCache[1] for parity: got 0x%04x, want 0x%04x", got, poisonBits)
				}
			}

			// Step 1 must reject BEFORE ExecSync runs on the poisoned KV layer.
			var step1Err error
			if useFullDecode {
				_, step1Err = eng.decodeTokenToLogits(66)
			} else {
				_, step1Err = eng.DecodeLayersStep(66)
			}
			if step1Err == nil || !strings.Contains(step1Err.Error(), wantErrSubstr) {
				t.Fatalf("expected step 1 error containing %q, got %v", wantErrSubstr, step1Err)
			}
			if decExecs != 1 {
				t.Fatalf("expected ExecSync to be blocked on step 1, got decExecs=%d", decExecs)
			}

			// Reset() zeroes KV caches and clears recorded kvInvalidErr so clean decode succeeds.
			emitPoison = false
			eng.Reset()
			if poisonV {
				if got := binary.LittleEndian.Uint16(eng.vCache[0][cachePlane+2:]); got != 0 {
					t.Fatalf("expected Reset() to zero vCache[0]: got 0x%04x, want 0x0000", got)
				}
			} else {
				if got := binary.LittleEndian.Uint16(eng.kCache[1][cachePlane+2:]); got != 0 {
					t.Fatalf("expected Reset() to zero kCache[1]: got 0x%04x, want 0x0000", got)
				}
			}
			for step := 0; step < 2; step++ {
				if useFullDecode {
					if _, err := eng.decodeTokenToLogits(int32(65 + step)); err != nil {
						t.Fatalf("post-reset step %d decodeTokenToLogits: %v", step, err)
					}
				} else {
					if _, err := eng.DecodeLayersStep(int32(65 + step)); err != nil {
						t.Fatalf("post-reset step %d DecodeLayersStep: %v", step, err)
					}
				}
			}
			if decExecs != 3 {
				t.Fatalf("expected 3 total decode execs after 2 post-reset steps, got %d", decExecs)
			}

			_ = eng.Close()
			tr.assertZeroLeaks(t)
		})
	}

	runCase(t, "k_new_nan_headdim64_layers_step", 64, false, 0x7e00, "FP16 NaN", false)
	runCase(t, "v_new_negzero_headdim64_full_decode_fence", 64, true, fp16.NegZero, "-0.0", true)
	runCase(t, "k_new_nan_headdim4_sub64_row", 4, false, 0x7e01, "FP16 NaN", false)

	// Subtest: uncopied row-padding NaN when 2*headDim < 64 must not cause false positives.
	t.Run("sub64_row_padding_nan_ignored", func(t *testing.T) {
		const (
			D          = 2
			numLayers  = 1
			numKVHeads = 2
			headDim    = 4
			vocabSize  = 260
			ctxLen     = 8
			P          = ctxLen - 1
		)
		modelDir := t.TempDir()
		buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
		_ = os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600)

		xBytes := SurfSpan(D, 1, 1)
		ropeBytes := SurfSpan(headDim/2, 1, 1)
		maskBytes := SurfRow(ctxLen)
		kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
		kvNewBytes := SurfSpan(numKVHeads, 1, headDim)
		decPath := writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), numLayers, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
		setChainFP16Preconditions(t, decPath, true, true)
		writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))

		rawModel, _ := json.Marshal(map[string]any{
			"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
			"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
			"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
			"tokenizer_path": "tokenizer.json",
			"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
			"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
		})
		_ = os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600)

		hwxDec, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
		xAligned := AlignUp(xBytes, 64)
		kvNewAligned := AlignUp(kvNewBytes, 64)
		totalOut := xAligned + 2*kvNewAligned

		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
			if bytes.Equal(hwx, hwxDec) {
				out := make([]byte, totalOut)
				// Place NaN ONLY in uncopied padding bytes [2*headDim..64) of k_new!
				binary.LittleEndian.PutUint16(out[xAligned+2*headDim:], 0x7e00)
				return out
			}
			return make([]byte, SurfSpan(vocabSize, 1, 1))
		}

		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		for step := 0; step < 3; step++ {
			if _, err := eng.DecodeLayersStep(0); err != nil {
				t.Fatalf("step %d unexpected error on uncopied row padding: %v", step, err)
			}
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})
}

// TestIncrementalKVValidationPrefillRejectsPoisonedKVBeforeDecode verifies that
// NaN or -0.0 emitted in prefill new_k/new_v is caught during PrefillStep (from
// cached prefill output buffers) and blocks subsequent decode ExecSync across both
// resident and phase-swapped prefill/decode configurations.
func TestIncrementalKVValidationPrefillRejectsPoisonedKVBeforeDecode(t *testing.T) {
	runCase := func(t *testing.T, name string, phaseSwapped, poisonV bool, poisonBits uint16, wantErrSubstr string) {
		t.Run(name, func(t *testing.T) {
			const (
				D          = 2
				numLayers  = 2
				numKVHeads = 2
				headDim    = 64
				vocabSize  = 260
				ctxLen     = 16
				prefillLen = 4
				P          = ctxLen - 1
				Ppre       = ctxLen - prefillLen
			)
			modelDir := t.TempDir()
			buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
			_ = os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600)

			xDec := SurfSpan(D, 1, 1)
			ropeDec := SurfSpan(headDim/2, 1, 1)
			maskDec := SurfRow(ctxLen)
			kvDec := SurfSpan(numKVHeads, P, headDim)
			kvNewDec := SurfSpan(numKVHeads, 1, headDim)
			decPath := writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), numLayers, xDec, ropeDec, maskDec, kvDec, kvNewDec)
			setChainFP16Preconditions(t, decPath, true, true)

			xPre := SurfSpan(D, 1, prefillLen)
			ropePre := SurfSpan(headDim/2, 1, prefillLen)
			maskPre := SurfSpan(1, prefillLen, ctxLen)
			kvPre := SurfSpan(numKVHeads, Ppre, headDim)
			kvNewPre := SurfSpan(numKVHeads, prefillLen, headDim)
			writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "pre0"), numLayers, xPre, ropePre, maskPre, kvPre, kvNewPre)

			writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDec, SurfSpan(vocabSize, 1, 1))

			rawModel, _ := json.Marshal(map[string]any{
				"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
				"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
				"prefill_len": prefillLen, "rope_theta": 1000000.0, "eos_token_ids": []int32{256},
				"embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
				"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"prefill_chunks": []any{map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
			})
			if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
				t.Fatal(err)
			}

			hwxDec, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
			hwxPre, _ := os.ReadFile(filepath.Join(modelDir, "pre0", "stage0.hwx"))
			hwxLM, _ := os.ReadFile(filepath.Join(modelDir, "lm0", "stage0.hwx"))

			xPreAligned := AlignUp(xPre, 64)
			kvNewPreAligned := AlignUp(kvNewPre, 64)
			totalPreOut := xPreAligned + 2*numLayers*kvNewPreAligned

			xDecAligned := AlignUp(xDec, 64)
			kvNewDecAligned := AlignUp(kvNewDec, 64)
			totalDecOut := xDecAligned + 2*numLayers*kvNewDecAligned

			decExecs := 0
			emitPoison := true
			tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			if phaseSwapped {
				// Fits decode (dec0 + lm0 = 2) OR prefill (pre0 = 1), forcing phase swap!
				tr.maxLoadedPrograms = 2
				tr.loadCapacityErr = syscall.ENOSPC
			}
			tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
				switch {
				case bytes.Equal(hwx, hwxPre):
					out := make([]byte, totalPreOut)
					if emitPoison {
						rowStride := SurfRow(headDim)
						srcPlane := SurfPlane(prefillLen, headDim)
						if poisonV {
							// Poison layer 1 v_new at head 1, row 2.
							v1Off := xPreAligned + 3*kvNewPreAligned
							binary.LittleEndian.PutUint16(out[v1Off+srcPlane+2*rowStride+4:], poisonBits)
						} else {
							// Poison layer 0 k_new at head 0, row 1.
							k0Off := xPreAligned
							binary.LittleEndian.PutUint16(out[k0Off+rowStride+2:], poisonBits)
						}
					}
					return out
				case bytes.Equal(hwx, hwxDec):
					decExecs++
					return make([]byte, totalDecOut)
				case bytes.Equal(hwx, hwxLM):
					return make([]byte, SurfSpan(vocabSize, 1, 1))
				default:
					t.Fatalf("unexpected hwx")
					return nil
				}
			}

			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine: %v", err)
			}
			if !eng.extDecodeActive {
				t.Fatalf("expected extDecodeActive=true")
			}

			if _, err := eng.PrefillStep([]int32{1, 2, 3, 4}); err != nil {
				t.Fatalf("PrefillStep: %v", err)
			}
			if phaseSwapped && !eng.phaseSwappedPrefill {
				t.Fatalf("expected phaseSwappedPrefill=true under maxLoadedPrograms=2")
			}

			// Subsequent decode must reject BEFORE calling decode ExecSync.
			_, err = eng.decodeTokenToLogits(5)
			if err == nil || !strings.Contains(err.Error(), wantErrSubstr) {
				t.Fatalf("expected decode after poisoned prefill to fail with %q, got %v", wantErrSubstr, err)
			}
			if decExecs != 0 {
				t.Fatalf("expected 0 decode ExecSync calls on poisoned prefill KV, got %d", decExecs)
			}

			// Reset + clean prefill -> decode must succeed!
			emitPoison = false
			eng.Reset()
			if _, err := eng.PrefillStep([]int32{1, 2, 3, 4}); err != nil {
				t.Fatalf("post-reset PrefillStep: %v", err)
			}
			if _, err := eng.decodeTokenToLogits(5); err != nil {
				t.Fatalf("post-reset decodeTokenToLogits: %v", err)
			}
			if decExecs != 1 {
				t.Fatalf("expected 1 decode ExecSync after clean reset+prefill, got %d", decExecs)
			}

			_ = eng.Close()
			tr.assertZeroLeaks(t)
		})
	}

	runCase(t, "resident_prefill_k_nan", false, false, 0x7e00, "FP16 NaN")
	runCase(t, "resident_prefill_v_negzero", false, true, fp16.NegZero, "-0.0")
	runCase(t, "phase_swapped_prefill_k_nan", true, false, 0x7e00, "FP16 NaN")
	runCase(t, "phase_swapped_prefill_v_negzero", true, true, fp16.NegZero, "-0.0")
}

// TestExternalLPC2IncrementalKVSkipsFullKVCacheRescan verifies that lpc=2 packed
// external-surface decode validates xBufA/RoPE/mask and newly written kNew/vNew rows
// without rescanning the full extPackedSurfs KV cache on every decode step.
func TestExternalLPC2IncrementalKVSkipsFullKVCacheRescan(t *testing.T) {
	const (
		D          = 2
		numLayers  = 2
		numKVHeads = 2
		headDim    = 64
		vocabSize  = 260
		ctxLen     = 16
		P          = ctxLen - 1
	)
	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D] = fp16.FromFloat32(float32(id))
	}
	// Put a NaN in token 10's embedding to verify xBufA is still validated from cached RAM!
	embedVals[10*D] = 0x7e00
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatal(err)
	}

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	decPath := writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), numLayers, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
	setChainFP16Preconditions(t, decPath, true, true)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
		"tokenizer_path": "tokenizer.json",
		"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
		"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatal(err)
	}

	hwxDec, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
	xAligned := AlignUp(xBytes, 64)
	kvNewAligned := AlignUp(kvNewBytes, 64)
	totalOut := xAligned + 2*numLayers*kvNewAligned

	decExecs := 0
	poisonNextKNew := false
	tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
		if bytes.Equal(hwx, hwxDec) {
			decExecs++
			out := make([]byte, totalOut)
			if poisonNextKNew {
				k1Off := xAligned + 2*kvNewAligned
				binary.LittleEndian.PutUint16(out[k1Off:], 0x7e00)
			} else {
				binary.LittleEndian.PutUint16(out[xAligned:], fp16.FromFloat32(float32(decExecs)))
			}
			return out
		}
		return make([]byte, SurfSpan(vocabSize, 1, 1))
	}

	eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
	if err != nil {
		t.Fatalf("OpenEngine: %v", err)
	}
	if !eng.extDecodeActive || len(eng.decodeChunks[0].extPackedSurfs) == 0 {
		t.Fatalf("expected extDecodeActive=true with packed external KV surface")
	}

	// Place a canary NaN in an unused future slot (P-1) of extPackedSurfs kCache[1].
	// If validateDecodeChunkFP16Inputs still scanned the full KV cache on every step,
	// step 0 would erroneously read WC extPackedSurfs and fail immediately.
	rowStride := SurfRow(headDim)
	binary.LittleEndian.PutUint16(eng.kCache[1][(P-1)*rowStride:], 0x7e00)

	// 1. NaN in embed (xBufA) must STILL be rejected from cached RAM before ExecSync!
	if _, err := eng.DecodeLayersStep(10); err == nil || !strings.Contains(err.Error(), "FP16 NaN") {
		t.Fatalf("expected NaN embed token 10 to be rejected, got %v", err)
	}
	if decExecs != 0 {
		t.Fatalf("expected 0 decode execs on NaN xBufA, got %d", decExecs)
	}

	// 2. Valid tokens succeed without scanning the full extPackedSurfs KV cache!
	if _, err := eng.DecodeLayersStep(1); err != nil {
		t.Fatalf("step 0 (valid token with unused-slot canary) failed: %v", err)
	}
	poisonNextKNew = true
	if _, err := eng.DecodeLayersStep(2); err != nil {
		t.Fatalf("step 1 (emits poisoned k_new for next step) failed: %v", err)
	}
	if decExecs != 2 {
		t.Fatalf("expected 2 decode execs, got %d", decExecs)
	}

	// 3. Step 2 rejects the incrementally-caught poisoned k_new from step 1 before ExecSync!
	if _, err := eng.DecodeLayersStep(3); err == nil || !strings.Contains(err.Error(), "FP16 NaN") {
		t.Fatalf("expected step 2 to reject poisoned k_new from step 1, got %v", err)
	}
	if decExecs != 2 {
		t.Fatalf("expected step 2 ExecSync to be blocked, got decExecs=%d", decExecs)
	}

	_ = eng.Close()
	tr.assertZeroLeaks(t)
}

// TestIncrementalKVValidationReloadAfterStandardDecodeFallback is a regression test for the
// cycle: external decode -> phase-swapped prefill -> transient ENOMEM standard-decode fallback
// writing poisoned k_new/v_new -> phase-swapped prefill -> external decode reload.
// Clearing kvLayerReq* on standard fallback ensures bindDecodeKVCachesFromDirectSlices
// validates the cached Go-heap KV buffers before copying to WC dma-bufs and blocks ExecSync.
func TestIncrementalKVValidationReloadAfterStandardDecodeFallback(t *testing.T) {
	runCase := func(t *testing.T, name string, poisonV bool, poisonBits uint16, wantErrSubstr string) {
		t.Run(name, func(t *testing.T) {
			const (
				D          = 2
				numLayers  = 2
				numKVHeads = 2
				headDim    = 64
				vocabSize  = 260
				ctxLen     = 16
				prefillLen = 4
				P          = ctxLen - 1
				Ppre       = ctxLen - prefillLen
			)
			modelDir := t.TempDir()
			buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
			_ = os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600)

			xDec := SurfSpan(D, 1, 1)
			ropeDec := SurfSpan(headDim/2, 1, 1)
			maskDec := SurfRow(ctxLen)
			kvDec := SurfSpan(numKVHeads, P, headDim)
			kvNewDec := SurfSpan(numKVHeads, 1, headDim)
			decPath := writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), numLayers, xDec, ropeDec, maskDec, kvDec, kvNewDec)
			setChainFP16Preconditions(t, decPath, true, true)

			xPre := SurfSpan(D, 1, prefillLen)
			ropePre := SurfSpan(headDim/2, 1, prefillLen)
			maskPre := SurfSpan(1, prefillLen, ctxLen)
			kvPre := SurfSpan(numKVHeads, Ppre, headDim)
			kvNewPre := SurfSpan(numKVHeads, prefillLen, headDim)
			writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "pre0"), numLayers, xPre, ropePre, maskPre, kvPre, kvNewPre)

			writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDec, SurfSpan(vocabSize, 1, 1))

			rawModel, _ := json.Marshal(map[string]any{
				"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
				"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
				"prefill_len": prefillLen, "rope_theta": 1000000.0, "eos_token_ids": []int32{256},
				"embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
				"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"prefill_chunks": []any{map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
			})
			if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
				t.Fatal(err)
			}

			hwxDec, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
			hwxPre, _ := os.ReadFile(filepath.Join(modelDir, "pre0", "stage0.hwx"))
			hwxLM, _ := os.ReadFile(filepath.Join(modelDir, "lm0", "stage0.hwx"))

			xPreAligned := AlignUp(xPre, 64)
			kvNewPreAligned := AlignUp(kvNewPre, 64)
			totalPreOut := xPreAligned + 2*numLayers*kvNewPreAligned

			xDecAligned := AlignUp(xDec, 64)
			kvNewDecAligned := AlignUp(kvNewDec, 64)
			totalDecOut := xDecAligned + 2*numLayers*kvNewDecAligned
			rowStride := SurfRow(headDim)

			emitPoisonDec := false
			decExecSyncs := 0
			tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			// Forces phase-swapped prefill (dec0 + lm0 = 2; pre0 = 1).
			tr.maxLoadedPrograms = 2
			tr.loadCapacityErr = syscall.ENOSPC
			tr.execSyncHook = func(_ int, hwx []byte, _ int32, _ bool) error {
				if bytes.Equal(hwx, hwxDec) {
					decExecSyncs++
				}
				return nil
			}
			tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
				switch {
				case bytes.Equal(hwx, hwxPre):
					return make([]byte, totalPreOut)
				case bytes.Equal(hwx, hwxDec):
					out := make([]byte, totalDecOut)
					if emitPoisonDec {
						if poisonV {
							// Poison layer 1 v_new at head 1, element 1.
							v1Off := xDecAligned + 3*kvNewDecAligned
							binary.LittleEndian.PutUint16(out[v1Off+rowStride+2:], poisonBits)
						} else {
							// Poison layer 0 k_new at head 1, element 1.
							k0Off := xDecAligned
							binary.LittleEndian.PutUint16(out[k0Off+rowStride+2:], poisonBits)
						}
					}
					return out
				case bytes.Equal(hwx, hwxLM):
					return make([]byte, SurfSpan(vocabSize, 1, 1))
				default:
					t.Fatalf("unexpected hwx")
					return nil
				}
			}

			// 1. OpenEngine loads decode externally (sets kvLayerReqNonNaN / kvLayerReqNeNorm = true).
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine: %v", err)
			}
			if !eng.extDecodeActive {
				t.Fatalf("expected initial extDecodeActive=true")
			}

			// 2. Phase-swapped prefill 1 unloads external decode chains and writes clean KV.
			if _, err := eng.PrefillStep([]int32{1, 2, 3, 4}); err != nil {
				t.Fatalf("prefill 1: %v", err)
			}
			if !eng.phaseSwappedPrefill {
				t.Fatalf("expected phaseSwappedPrefill=true")
			}

			// 3. Inject ENOMEM on H16SurfaceCreate so loadDecodeChains falls back to standard
			// PrepareChain and disables external surfaces permanently for subsequent phase swaps,
			// then run standard DecodeLayersStep emitting poisoned kNew/vNew!
			tr.surfaceCreateHook = func(_ int, _ uint64) error {
				return syscall.ENOMEM
			}
			emitPoisonDec = true
			if _, err := eng.DecodeLayersStep(5); err != nil {
				t.Fatalf("standard fallback DecodeLayersStep: %v", err)
			}
			if eng.extDecodeActive || eng.extSupported {
				t.Fatalf("expected extDecodeActive=false and extSupported=false after ENOMEM fallback")
			}
			for layer := 0; layer < numLayers; layer++ {
				if eng.kvLayerReqNonNaN[layer] || eng.kvLayerReqNeNorm[layer] {
					t.Fatalf("expected kvLayerReq* cleared on standard fallback for layer %d", layer)
				}
			}
			createsAfterFallback := tr.surfaceCreateAttempts
			extLoadsAfterFallback := tr.loadExternalAttempts

			// 4. Clear ENOMEM hook and run phase-swapped prefill 2 (unloads standard decode).
			tr.surfaceCreateHook = nil
			emitPoisonDec = false
			if _, err := eng.PrefillStep([]int32{6, 7, 8, 9}); err != nil {
				t.Fatalf("prefill 2: %v", err)
			}

			// 5. Next decode phase reload must NOT retry external setup (no repeated retry+rollback
			// on phase swaps) and standard PreparedChain.StepInto must still reject the poisoned KV!
			_, err = eng.decodeTokenToLogits(10)
			if err == nil || !strings.Contains(err.Error(), wantErrSubstr) {
				t.Fatalf("expected decode reload to reject poisoned heap KV with %q, got %v", wantErrSubstr, err)
			}
			if eng.extDecodeActive || eng.extSupported {
				t.Fatalf("expected external decode to remain disabled after prior fallback")
			}
			if tr.surfaceCreateAttempts != createsAfterFallback || tr.loadExternalAttempts != extLoadsAfterFallback {
				t.Fatalf("expected zero external retry attempts on phase swap: creates=%d->%d loads=%d->%d",
					createsAfterFallback, tr.surfaceCreateAttempts, extLoadsAfterFallback, tr.loadExternalAttempts)
			}
			if decExecSyncs != 0 {
				t.Fatalf("expected 0 decode ExecSync calls on poisoned heap KV, got %d", decExecSyncs)
			}

			// 6. Reset() clears KV and kvInvalidErr so subsequent decode succeeds cleanly.
			eng.Reset()
			if _, err := eng.decodeTokenToLogits(10); err != nil {
				t.Fatalf("post-reset decodeTokenToLogits: %v", err)
			}

			_ = eng.Close()
			tr.assertZeroLeaks(t)
		})
	}

	runCase(t, "k_new_nan_across_fallback_reload", false, 0x7e00, "FP16 NaN")
	runCase(t, "v_new_negzero_across_fallback_reload", true, fp16.NegZero, "-0.0")
}

// TestLoadErrTagExtTransportWaitFenceForwarding verifies that loadErrTagExtTransport.WaitFence
// forwards fenceFD to the underlying ExternalSurfaceTransport and returns errors raw/unwrapped
// (never wrapped as loadCapacityError, even for ENOSPC/ENOMEM).
func TestLoadErrTagExtTransportWaitFenceForwarding(t *testing.T) {
	extTr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	wrapped := wrapTransportForLoadErrors(extTr)
	extIface, ok := wrapped.(ane.ExternalSurfaceTransport)
	if !ok {
		t.Fatalf("wrapTransportForLoadErrors dropped ane.ExternalSurfaceTransport")
	}

	var gotFD int32
	extTr.waitFenceHook = func(fenceFD int32) error {
		gotFD = fenceFD
		return nil
	}
	if err := extIface.WaitFence(77); err != nil {
		t.Fatalf("WaitFence(77) nil hook: unexpected error %v", err)
	}
	if gotFD != 77 {
		t.Fatalf("WaitFence forwarded fd=%d, want 77", gotFD)
	}

	for _, wantErr := range []error{syscall.EBADF, syscall.EIO, syscall.ENOMEM, syscall.ENOSPC, syscall.ETIMEDOUT} {
		extTr.waitFenceHook = func(fenceFD int32) error {
			gotFD = fenceFD
			return wantErr
		}
		err := extIface.WaitFence(88)
		if gotFD != 88 {
			t.Fatalf("WaitFence(%v) forwarded fd=%d, want 88", wantErr, gotFD)
		}
		if err != wantErr {
			t.Fatalf("WaitFence(%v) returned %v, want exact unwrapped error %v", wantErr, err, wantErr)
		}
		if isLoadCapacityErr(err) {
			t.Fatalf("WaitFence(%v) was wrongly tagged as loadCapacityError", wantErr)
		}
	}
}

// TestExecDecodeLayersSyncDrainsFenceOnError verifies that execDecodeLayersSync waits on
// any live prior fence via WaitFence strictly before Close on every error path (mid-chain
// ExecSync failure, missing out_fence_fd, and FP16 validation failure), joins WaitFence
// errors via errors.Join, closes stray fences on blocking stages, and leaks zero FDs.
func TestExecDecodeLayersSyncDrainsFenceOnError(t *testing.T) {
	const (
		D          = 2
		numLayers  = 3
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		P          = ctxLen - 1
	)

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D] = fp16.FromFloat32(float32(id))
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatal(err)
	}

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	// Give dec0 (1 layer) and dec1 (2 layers) distinct HWX binaries so hooks can match each chunk unambiguously.
	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), 1, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec1"), 2, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 1,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
		"tokenizer_path": "tokenizer.json",
		"decode_chunks": []any{
			map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
			map[string]any{"chain": "dec1/chain.json", "layer_start": 1, "layer_count": 2},
		},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize},
		},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatal(err)
	}

	hwxDec0, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
	hwxDec1, _ := os.ReadFile(filepath.Join(modelDir, "dec1", "stage0.hwx"))
	if bytes.Equal(hwxDec0, hwxDec1) {
		t.Fatalf("expected distinct HWX binaries for dec0 and dec1")
	}
	dec0OutTotal := AlignUp(xBytes, 64) + 2*AlignUp(kvNewBytes, 64)
	dec1OutTotal := AlignUp(xBytes, 64) + 4*AlignUp(kvNewBytes, 64)

	openEngine := func(t *testing.T) (*Engine, *extTrackingMockTransport) {
		t.Helper()
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec0):
				return make([]byte, dec0OutTotal)
			case bytes.Equal(hwx, hwxDec1):
				return make([]byte, dec1OutTotal)
			default:
				return make([]byte, SurfSpan(vocabSize, 1, 1))
			}
		}
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if !eng.extDecodeActive || !eng.decodeChunks[1].extXChainedIn {
			t.Fatalf("expected external decode chaining between dec0 and dec1")
		}
		return eng, tr
	}

	assertDrainedBeforeClose := func(t *testing.T, tr *extTrackingMockTransport, fd int32) {
		t.Helper()
		got := tr.fenceEventsFor(fd)
		want := []fenceEvent{{op: "wait", fd: fd}, {op: "close", fd: fd}}
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("fence %d events = %+v, want %+v", fd, got, want)
		}
	}

	t.Run("mid_chain_exec_sync_error_and_wait_error_joined", func(t *testing.T) {
		for _, injectWaitErr := range []bool{false, true} {
			eng, tr := openEngine(t)
			var dec0Fence int32 = -1
			tr.execSyncHook = func(_ int, hwx []byte, inFence int32, _ bool) error {
				if bytes.Equal(hwx, hwxDec1) {
					dec0Fence = inFence
					return syscall.EIO
				}
				return nil
			}
			if injectWaitErr {
				tr.waitFenceHook = func(fenceFD int32) error {
					if fenceFD != dec0Fence {
						t.Errorf("WaitFence got fd=%d, want %d", fenceFD, dec0Fence)
					}
					return syscall.ETIMEDOUT
				}
			}

			outFence, err := eng.execDecodeLayersSync(1, false)
			if outFence != -1 {
				t.Fatalf("expected outFence=-1 on error, got %d", outFence)
			}
			if !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO, got %v", err)
			}
			if injectWaitErr && !errors.Is(err, syscall.ETIMEDOUT) {
				t.Fatalf("expected joined WaitFence ETIMEDOUT error, got %v", err)
			}
			if dec0Fence < 0 {
				t.Fatalf("expected live fence from dec0 on dec1 call")
			}
			assertDrainedBeforeClose(t, tr, dec0Fence)
			if tr.OpenFencesCount() != 0 {
				t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}
	})

	t.Run("missing_out_fence_drains_prior_fence", func(t *testing.T) {
		for _, injectWaitErr := range []bool{false, true} {
			eng, tr := openEngine(t)
			var dec0Fence int32 = -1
			tr.execSyncReturnHook = func(_ int, hwx []byte, inFence int32, outFence bool) (bool, int32, error) {
				if bytes.Equal(hwx, hwxDec1) {
					if !outFence {
						t.Errorf("expected wantOutFence=true on dec1 when chainToNext=true")
					}
					dec0Fence = inFence
					return true, -1, nil
				}
				return false, -1, nil
			}
			if injectWaitErr {
				tr.waitFenceHook = func(int32) error { return syscall.ETIMEDOUT }
			}

			outFence, err := eng.execDecodeLayersSync(1, true)
			if outFence != -1 {
				t.Fatalf("expected outFence=-1 on missing out_fence_fd, got %d", outFence)
			}
			if err == nil || !strings.Contains(err.Error(), "invalid out_fence_fd") {
				t.Fatalf("expected invalid out_fence_fd error, got %v", err)
			}
			if injectWaitErr && !errors.Is(err, syscall.ETIMEDOUT) {
				t.Fatalf("expected joined WaitFence ETIMEDOUT error, got %v", err)
			}
			if dec0Fence < 0 {
				t.Fatalf("expected live dec0 fence")
			}
			assertDrainedBeforeClose(t, tr, dec0Fence)
			if tr.OpenFencesCount() != 0 {
				t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}
	})

	t.Run("validation_error_with_live_fence_drains_prior_fence", func(t *testing.T) {
		eng, tr := openEngine(t)
		var dec0Fence int32 = -1
		tr.execSyncReturnHook = func(fd int, hwx []byte, inFence int32, outFence bool) (bool, int32, error) {
			if bytes.Equal(hwx, hwxDec0) {
				tr.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
					return tr.hwxCompute(hwx, inputs)
				}
				outFD, err := tr.ExternalMockTransport.H16ExecSync(fd, 4, inFence, outFence)
				dec0Fence = outFD
				return true, outFD, err
			}
			return false, -1, nil
		}
		tr.waitFenceHook = func(int32) error { return syscall.ETIMEDOUT }

		// Trigger validateDecodeChunkFP16Inputs error on dec1 while dec0's fence is live.
		poisonErr := errors.New("poisoned kv on dec1")
		eng.decodeChunks[1].reqNonNaN = true
		eng.kvInvalidErr[1] = poisonErr

		outFence, err := eng.execDecodeLayersSync(1, false)
		if outFence != -1 {
			t.Fatalf("expected outFence=-1 on validation error, got %d", outFence)
		}
		if !errors.Is(err, poisonErr) || !errors.Is(err, syscall.ETIMEDOUT) {
			t.Fatalf("expected joined poisonErr + ETIMEDOUT, got %v", err)
		}
		if dec0Fence < 0 {
			t.Fatalf("expected dec0 to emit a live fence")
		}
		assertDrainedBeforeClose(t, tr, dec0Fence)
		if tr.OpenFencesCount() != 0 {
			t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	t.Run("blocking_stage_closes_stray_out_fence", func(t *testing.T) {
		eng, tr := openEngine(t)
		var strayFence int32 = -1
		tr.execSyncReturnHook = func(fd int, hwx []byte, inFence int32, outFence bool) (bool, int32, error) {
			if bytes.Equal(hwx, hwxDec1) && !outFence {
				tr.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
					return tr.hwxCompute(hwx, inputs)
				}
				// Simulate buggy kernel returning a stray out_fence_fd on a blocking call.
				outFD, err := tr.ExternalMockTransport.H16ExecSync(fd, 4, inFence, true)
				strayFence = outFD
				return true, outFD, err
			}
			return false, -1, nil
		}

		outFence, err := eng.execDecodeLayersSync(1, false)
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if outFence != -1 {
			t.Fatalf("expected outFence=-1 on blocking decode, got %d", outFence)
		}
		if strayFence < 0 {
			t.Fatalf("expected mock to return a stray fence")
		}
		if got := tr.fenceEventsFor(strayFence); !reflect.DeepEqual(got, []fenceEvent{{op: "close", fd: strayFence}}) {
			t.Fatalf("stray fence %d events = %+v, want close only", strayFence, got)
		}
		if tr.OpenFencesCount() != 0 {
			t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})
}

// TestExecLogitsWithFenceDrainsIncomingFenceOnError verifies that execLogitsWithFence
// drains any incoming sync_file fence (or intermediate final_norm/lm_head fence) via
// WaitFence strictly before Close on ExecSync error, missing out_fence_fd, validation
// error, and non-external fallback paths, with zero leaked FDs.
func TestExecLogitsWithFenceDrainsIncomingFenceOnError(t *testing.T) {
	const (
		D          = 2
		numLayers  = 1
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		P          = ctxLen - 1
	)

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D] = fp16.FromFloat32(float32(id))
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatal(err)
	}

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), 1, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "final_norm"), xBytes, xBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(120, 1, 1))
	writeUnaryChain(t, filepath.Join(modelDir, "lm1"), xBytes, SurfSpan(140, 1, 1))

	rawModel, _ := json.Marshal(map[string]any{
		"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 1,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
		"tokenizer_path":   "tokenizer.json",
		"final_norm_chain": "final_norm/chain.json",
		"decode_chunks": []any{
			map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
		},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": 120},
			map[string]any{"chain": "lm1/chain.json", "vocab_start": 120, "vocab_count": 140},
		},
	})
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatal(err)
	}

	hwxDec, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
	hwxFN, _ := os.ReadFile(filepath.Join(modelDir, "final_norm", "stage0.hwx"))
	hwxLM0, _ := os.ReadFile(filepath.Join(modelDir, "lm0", "stage0.hwx"))
	hwxLM1, _ := os.ReadFile(filepath.Join(modelDir, "lm1", "stage0.hwx"))
	if bytes.Equal(hwxLM0, hwxLM1) {
		t.Fatalf("expected distinct HWX binaries for lm0 and lm1")
	}
	decOutTotal := AlignUp(xBytes, 64) + 2*AlignUp(kvNewBytes, 64)

	openEngine := func(t *testing.T) (*Engine, *extTrackingMockTransport) {
		t.Helper()
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec):
				return make([]byte, decOutTotal)
			case bytes.Equal(hwx, hwxFN):
				return make([]byte, xBytes)
			case bytes.Equal(hwx, hwxLM0):
				return make([]byte, SurfSpan(120, 1, 1))
			default:
				return make([]byte, SurfSpan(140, 1, 1))
			}
		}
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if !eng.extDecodeActive || !eng.extFinalNormInExt || !eng.extLMHeadActive {
			t.Fatalf("expected full external chain dec0 -> final_norm -> lm0 -> lm1")
		}
		return eng, tr
	}

	assertDrainedBeforeClose := func(t *testing.T, tr *extTrackingMockTransport, fd int32) {
		t.Helper()
		got := tr.fenceEventsFor(fd)
		want := []fenceEvent{{op: "wait", fd: fd}, {op: "close", fd: fd}}
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("fence %d events = %+v, want %+v", fd, got, want)
		}
	}

	t.Run("final_norm_exec_sync_error_drains_incoming_decode_fence", func(t *testing.T) {
		for _, injectWaitErr := range []bool{false, true} {
			eng, tr := openEngine(t)
			var inFenceSeen int32 = -1
			tr.execSyncHook = func(_ int, hwx []byte, inFence int32, _ bool) error {
				if bytes.Equal(hwx, hwxFN) {
					inFenceSeen = inFence
					return syscall.EIO
				}
				return nil
			}
			if injectWaitErr {
				tr.waitFenceHook = func(int32) error { return syscall.ETIMEDOUT }
			}

			_, err := eng.decodeTokenToLogits(1)
			if !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO from final_norm, got %v", err)
			}
			if injectWaitErr && !errors.Is(err, syscall.ETIMEDOUT) {
				t.Fatalf("expected joined WaitFence ETIMEDOUT, got %v", err)
			}
			if eng.pos != 0 {
				t.Fatalf("expected pos=0 on error, got %d", eng.pos)
			}
			if inFenceSeen < 0 {
				t.Fatalf("expected live incoming decode fence on final_norm")
			}
			assertDrainedBeforeClose(t, tr, inFenceSeen)
			if tr.OpenFencesCount() != 0 {
				t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}
	})

	t.Run("lm_head_mid_chain_error_and_missing_out_fence_drain_prior_fence", func(t *testing.T) {
		// Case 1: lm1 ExecSync fails while holding lm0's out-fence.
		{
			eng, tr := openEngine(t)
			var lm0Fence int32 = -1
			tr.execSyncHook = func(_ int, hwx []byte, inFence int32, _ bool) error {
				if bytes.Equal(hwx, hwxLM1) {
					lm0Fence = inFence
					return syscall.EIO
				}
				return nil
			}
			if _, err := eng.decodeTokenToLogits(1); !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO from lm1, got %v", err)
			}
			if lm0Fence < 0 {
				t.Fatalf("expected live fence from lm0 on lm1")
			}
			assertDrainedBeforeClose(t, tr, lm0Fence)
			if tr.OpenFencesCount() != 0 {
				t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}

		// Case 2: lm0 returns missing out_fence_fd (-1) while holding final_norm's out-fence.
		{
			eng, tr := openEngine(t)
			var fnFence int32 = -1
			tr.execSyncReturnHook = func(_ int, hwx []byte, inFence int32, outFence bool) (bool, int32, error) {
				if bytes.Equal(hwx, hwxLM0) {
					if !outFence {
						t.Errorf("expected wantOutFence=true on lm0")
					}
					fnFence = inFence
					return true, -1, nil
				}
				return false, -1, nil
			}
			if _, err := eng.decodeTokenToLogits(1); err == nil || !strings.Contains(err.Error(), "invalid out_fence_fd") {
				t.Fatalf("expected invalid out_fence_fd on lm0, got %v", err)
			}
			if fnFence < 0 {
				t.Fatalf("expected live fence from final_norm on lm0")
			}
			assertDrainedBeforeClose(t, tr, fnFence)
			if tr.OpenFencesCount() != 0 {
				t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		}
	})

	t.Run("final_norm_validation_error_drains_incoming_fence", func(t *testing.T) {
		eng, tr := openEngine(t)
		inFence, err := eng.execDecodeLayersSync(1, true)
		if err != nil || inFence < 0 {
			t.Fatalf("execDecodeLayersSync: fence=%d err=%v", inFence, err)
		}

		// Poison finalNormInSlice and require non-NaN validation while inFence is live.
		eng.finalNormReqNonNaN = true
		binary.LittleEndian.PutUint16(eng.finalNormInSlice[0:], 0x7e00)
		tr.waitFenceHook = func(int32) error { return syscall.ETIMEDOUT }

		synced := false
		_, err = eng.execLogitsWithFence(inFence, eng.decodeChunks[0].xOutSlice, true, func() { synced = true })
		if err == nil || !strings.Contains(err.Error(), "FP16 NaN") || !errors.Is(err, syscall.ETIMEDOUT) {
			t.Fatalf("expected joined FP16 NaN + ETIMEDOUT, got %v", err)
		}
		if synced {
			t.Fatalf("expected onDecodeSynced NOT to run on validation error")
		}
		assertDrainedBeforeClose(t, tr, inFence)
		if tr.OpenFencesCount() != 0 {
			t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	t.Run("non_external_final_norm_drains_incoming_fence_before_notify", func(t *testing.T) {
		eng, tr := openEngine(t)
		inFence, err := eng.execDecodeLayersSync(1, true)
		if err != nil || inFence < 0 {
			t.Fatalf("execDecodeLayersSync: fence=%d err=%v", inFence, err)
		}

		// Unload the externally-bound final_norm so ensureFinalNormLoaded prepares a standard
		// (non-external) PreparedChain for the !e.extFinalNorm StepInto path.
		if err := eng.finalNormChain.Close(); err != nil {
			t.Fatalf("close finalNormChain: %v", err)
		}
		eng.finalNormChain = nil
		eng.extFinalNorm = false
		synced := false
		var eventsAtNotify []fenceEvent
		_, err = eng.execLogitsWithFence(inFence, eng.decodeChunks[0].xOutSlice, false, func() {
			synced = true
			eventsAtNotify = append([]fenceEvent(nil), tr.fenceEventsFor(inFence)...)
		})
		if err != nil {
			t.Fatalf("execLogitsWithFence: %v", err)
		}
		if !synced {
			t.Fatalf("expected onDecodeSynced to be called")
		}
		want := []fenceEvent{{op: "wait", fd: inFence}, {op: "close", fd: inFence}}
		if !reflect.DeepEqual(eventsAtNotify, want) {
			t.Fatalf("events at notifySynced = %+v, want %+v", eventsAtNotify, want)
		}
		assertDrainedBeforeClose(t, tr, inFence)
		if tr.OpenFencesCount() != 0 {
			t.Fatalf("leaked %d fence(s)", tr.OpenFencesCount())
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})
}

func buildSmallResilienceModel(t *testing.T, withPrefill bool, lmChunks int) (modelDir string, hwxDec, hwxPre, hwxFN []byte, hwxLMs [][]byte) {
	t.Helper()
	const (
		D          = 2
		numLayers  = 2
		numKVHeads = 2
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 16
		prefillLen = 2
		P          = ctxLen - 1
		Ppre       = ctxLen - prefillLen
	)

	modelDir = t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D] = fp16.FromFloat32(float32(id))
		embedVals[id*D+1] = fp16.FromFloat32(1.0)
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatal(err)
	}

	xDec := SurfSpan(D, 1, 1)
	ropeDec := SurfSpan(headDim/2, 1, 1)
	maskDec := SurfRow(ctxLen)
	kvDec := SurfSpan(numKVHeads, P, headDim)
	kvNewDec := SurfSpan(numKVHeads, 1, headDim)
	writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), numLayers, xDec, ropeDec, maskDec, kvDec, kvNewDec)
	writeUnaryChain(t, filepath.Join(modelDir, "final_norm"), xDec, xDec)

	lmRefs := make([]any, 0, lmChunks)
	hwxLMs = make([][]byte, 0, lmChunks)
	vStart := 0
	for i := 0; i < lmChunks; i++ {
		vCount := vocabSize / lmChunks
		if lmChunks == 2 && i == 0 {
			vCount = 120
		}
		if i == lmChunks-1 {
			vCount = vocabSize - vStart
		}
		name := "lm" + string(rune('0'+i))
		writeUnaryChain(t, filepath.Join(modelDir, name), xDec, SurfSpan(vCount, 1, 1))
		lmRefs = append(lmRefs, map[string]any{
			"chain":       name + "/chain.json",
			"vocab_start": vStart,
			"vocab_count": vCount,
		})
		b, err := os.ReadFile(filepath.Join(modelDir, name, "stage0.hwx"))
		if err != nil {
			t.Fatal(err)
		}
		hwxLMs = append(hwxLMs, b)
		vStart += vCount
	}

	m := map[string]any{
		"version": 1, "arch": "llama", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
		"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
		"rope_theta": 10000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
		"tokenizer_path": "tokenizer.json", "final_norm_chain": "final_norm/chain.json",
		"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
		"lm_head_chunks": lmRefs,
	}
	if withPrefill {
		xPre := SurfSpan(D, 1, prefillLen)
		ropePre := SurfSpan(headDim/2, 1, prefillLen)
		maskPre := SurfSpan(1, prefillLen, ctxLen)
		kvPre := SurfSpan(numKVHeads, Ppre, headDim)
		kvNewPre := SurfSpan(numKVHeads, prefillLen, headDim)
		writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "pre0"), numLayers, xPre, ropePre, maskPre, kvPre, kvNewPre)
		m["prefill_len"] = prefillLen
		m["prefill_chunks"] = []any{map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": numLayers}}
		var err error
		hwxPre, err = os.ReadFile(filepath.Join(modelDir, "pre0", "stage0.hwx"))
		if err != nil {
			t.Fatal(err)
		}
	}

	rawModel, err := json.Marshal(m)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatal(err)
	}

	hwxDec, err = os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
	if err != nil {
		t.Fatal(err)
	}
	hwxFN, err = os.ReadFile(filepath.Join(modelDir, "final_norm", "stage0.hwx"))
	if err != nil {
		t.Fatal(err)
	}
	return modelDir, hwxDec, hwxPre, hwxFN, hwxLMs
}

func makeSmallResilienceCompute(t *testing.T, hwxDec, hwxPre, hwxFN []byte, hwxLMs [][]byte) func([]byte, [][]byte) []byte {
	t.Helper()
	const (
		D          = 2
		numLayers  = 2
		numKVHeads = 2
		headDim    = 4
		vocabSize  = 260
		prefillLen = 2
	)
	xDec := SurfSpan(D, 1, 1)
	kvNewDec := SurfSpan(numKVHeads, 1, headDim)
	decOutLen := AlignUp(xDec, 64) + 2*numLayers*AlignUp(kvNewDec, 64)

	xPre := SurfSpan(D, 1, prefillLen)
	kvNewPre := SurfSpan(numKVHeads, prefillLen, headDim)
	preOutLen := AlignUp(xPre, 64) + 2*numLayers*AlignUp(kvNewPre, 64)

	lmStarts := make([]int, len(hwxLMs))
	lmCounts := make([]int, len(hwxLMs))
	vStart := 0
	for i := range hwxLMs {
		vCount := vocabSize / len(hwxLMs)
		if len(hwxLMs) == 2 && i == 0 {
			vCount = 120
		}
		if i == len(hwxLMs)-1 {
			vCount = vocabSize - vStart
		}
		lmStarts[i] = vStart
		lmCounts[i] = vCount
		vStart += vCount
	}

	return func(hwx []byte, inputs [][]byte) []byte {
		switch {
		case bytes.Equal(hwx, hwxDec):
			out := make([]byte, decOutLen)
			copy(out[:xDec], inputs[0][:xDec])
			x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
			binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+1.0))
			return out
		case len(hwxPre) > 0 && bytes.Equal(hwx, hwxPre):
			out := make([]byte, preOutLen)
			copy(out[:xPre], inputs[0][:xPre])
			return out
		case bytes.Equal(hwx, hwxFN):
			out := make([]byte, xDec)
			copy(out, inputs[0][:xDec])
			return out
		default:
			for i, lmHWX := range hwxLMs {
				if bytes.Equal(hwx, lmHWX) {
					x0 := int(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
					pick := x0
					if pick < 65 || pick > 68 {
						pick = 256
					}
					out := make([]byte, SurfSpan(lmCounts[i], 1, 1))
					for v := 0; v < lmCounts[i]; v++ {
						val := float32(-1.0)
						if lmStarts[i]+v == pick {
							val = 6.0
						}
						binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
					}
					return out
				}
			}
			t.Fatalf("unexpected hwx")
			return nil
		}
	}
}

func TestDisableExternalSurfacesOption(t *testing.T) {
	modelDir, hwxDec, hwxPre, hwxFN, hwxLMs := buildSmallResilienceModel(t, true, 2)
	compute := makeSmallResilienceCompute(t, hwxDec, hwxPre, hwxFN, hwxLMs)

	// Reference run with external surfaces enabled.
	trExt := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	trExt.hwxCompute = compute
	engExt, err := OpenEngine(trExt, modelDir, EngineOptions{InPlace: true})
	if err != nil {
		t.Fatalf("OpenEngine external: %v", err)
	}
	if !engExt.extEnabled || !engExt.extDecodeActive {
		t.Fatalf("expected external surfaces active by default")
	}
	resExt, err := engExt.Generate([]int32{64, 64, 64}, GenerateConfig{MaxTokens: 6, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate external: %v", err)
	}
	logitsExt := append([]float32(nil), engExt.LastLogits()...)
	_ = engExt.Close()
	trExt.assertZeroLeaks(t)

	// Opt-out via EngineOptions.DisableExternalSurfaces = true.
	trDis := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	trDis.hwxCompute = compute
	engDis, err := OpenEngine(trDis, modelDir, EngineOptions{InPlace: true, DisableExternalSurfaces: true})
	if err != nil {
		t.Fatalf("OpenEngine DisableExternalSurfaces: %v", err)
	}
	if engDis.extSupported || engDis.extEnabled || engDis.extDecodeActive || engDis.extFinalNorm || engDis.extLMHeadActive {
		t.Fatalf("expected all external flags false when DisableExternalSurfaces=true")
	}
	resDis, err := engDis.Generate([]int32{64, 64, 64}, GenerateConfig{MaxTokens: 6, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate disabled external: %v", err)
	}
	if resDis.ExternalSurfaces || trDis.surfaceCreateAttempts != 0 || trDis.loadExternalAttempts != 0 || trDis.ExecSyncCalls != 0 {
		t.Fatalf("expected zero external calls when DisableExternalSurfaces=true: ext=%v creates=%d loads=%d sync=%d",
			resDis.ExternalSurfaces, trDis.surfaceCreateAttempts, trDis.loadExternalAttempts, trDis.ExecSyncCalls)
	}
	if !reflect.DeepEqual(resDis.GeneratedTokens, resExt.GeneratedTokens) || !reflect.DeepEqual(engDis.LastLogits(), logitsExt) {
		t.Fatalf("DisableExternalSurfaces output mismatch vs external ref")
	}
	_ = engDis.Close()
	trDis.assertZeroLeaks(t)
}

func TestExternalNonCapacityFallbackDisablesRetriesAcrossPhaseSwaps(t *testing.T) {
	modelDir, hwxDec, hwxPre, hwxFN, hwxLMs := buildSmallResilienceModel(t, true, 1)
	compute := makeSmallResilienceCompute(t, hwxDec, hwxPre, hwxFN, hwxLMs)

	runOpenFallback := func(t *testing.T, name string, injectOnSurfaceCreate bool, injectErr error) {
		t.Run(name, func(t *testing.T) {
			tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			tr.hwxCompute = compute
			// Cap at 3 loaded programs so decode (dec0+fn+lm0 = 3) and prefill (pre0 = 1) phase-swap.
			tr.maxLoadedPrograms = 3
			tr.loadCapacityErr = syscall.ENOSPC
			if injectOnSurfaceCreate {
				tr.surfaceCreateHook = func(_ int, _ uint64) error { return injectErr }
			} else {
				tr.loadHook = func(_ int, _ []byte, external bool) error {
					if external {
						return injectErr
					}
					return nil
				}
			}

			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine should fall back cleanly on %v, got %v", injectErr, err)
			}
			if eng.extSupported || eng.extEnabled || eng.extDecodeActive {
				t.Fatalf("expected extSupported=false extEnabled=false extDecodeActive=false after fallback")
			}
			createsAfterOpen := tr.surfaceCreateAttempts
			loadsAfterOpen := tr.loadExternalAttempts

			// Run multiple prefill <-> decode phase swaps; external load MUST NOT be retried.
			for turn := 0; turn < 2; turn++ {
				if _, err := eng.PrefillStep([]int32{64, 64}); err != nil {
					t.Fatalf("turn %d PrefillStep: %v", turn, err)
				}
				if _, err := eng.decodeTokenToLogits(64); err != nil {
					t.Fatalf("turn %d decodeTokenToLogits: %v", turn, err)
				}
				eng.Reset()
			}
			if tr.surfaceCreateAttempts != createsAfterOpen || tr.loadExternalAttempts != loadsAfterOpen {
				t.Fatalf("external setup was retried across phase swaps: creates %d->%d loads %d->%d",
					createsAfterOpen, tr.surfaceCreateAttempts, loadsAfterOpen, tr.loadExternalAttempts)
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		})
	}

	runOpenFallback(t, "open_surface_create_eopnotsupp", true, syscall.EOPNOTSUPP)
	runOpenFallback(t, "open_load_external_einval", false, syscall.EINVAL)

	runPhaseSwapFallback := func(t *testing.T, name string, injectOnSurfaceCreate bool, injectErr error) {
		t.Run(name, func(t *testing.T) {
			tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			tr.hwxCompute = compute
			tr.maxLoadedPrograms = 3 // dec0 + fn + lm0 = 3 -> forces phase-swapped prefill
			tr.loadCapacityErr = syscall.ENOSPC

			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine: %v", err)
			}
			if !eng.extSupported || !eng.extDecodeActive {
				t.Fatalf("expected initial external decode active")
			}
			// Phase swap 1: prefill unloads decode.
			if _, err := eng.PrefillStep([]int32{64, 64}); err != nil {
				t.Fatalf("PrefillStep 1: %v", err)
			}
			// Inject non-capacity error on reload inside loadDecodeChains.
			if injectOnSurfaceCreate {
				tr.surfaceCreateHook = func(_ int, _ uint64) error { return injectErr }
			} else {
				tr.loadHook = func(_ int, _ []byte, external bool) error {
					if external {
						return injectErr
					}
					return nil
				}
			}
			if _, err := eng.decodeTokenToLogits(64); err != nil {
				t.Fatalf("decodeTokenToLogits fallback on %v: %v", injectErr, err)
			}
			if eng.extSupported || eng.extEnabled || eng.extDecodeActive {
				t.Fatalf("expected external surfaces disabled after loadDecodeChains fallback")
			}
			createsAfterFallback := tr.surfaceCreateAttempts
			loadsAfterFallback := tr.loadExternalAttempts

			// Subsequent phase swaps MUST NOT retry external setup.
			if _, err := eng.PrefillStep([]int32{64, 64}); err != nil {
				t.Fatalf("PrefillStep 2: %v", err)
			}
			if _, err := eng.decodeTokenToLogits(64); err != nil {
				t.Fatalf("decodeTokenToLogits 2: %v", err)
			}
			if tr.surfaceCreateAttempts != createsAfterFallback || tr.loadExternalAttempts != loadsAfterFallback {
				t.Fatalf("external setup retried on later phase swap: creates %d->%d loads %d->%d",
					createsAfterFallback, tr.surfaceCreateAttempts, loadsAfterFallback, tr.loadExternalAttempts)
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		})
	}

	runPhaseSwapFallback(t, "phase_swap_surface_create_eopnotsupp", true, syscall.EOPNOTSUPP)
	runPhaseSwapFallback(t, "phase_swap_load_external_einval", false, syscall.EINVAL)

	t.Run("no_matching_device_remains_fatal", func(t *testing.T) {
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = compute
		tr.surfaceCreateHook = func(_ int, _ uint64) error { return ane.ErrNoMatchingDevice }
		if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, ane.ErrNoMatchingDevice) {
			t.Fatalf("expected fatal ErrNoMatchingDevice, got %v", err)
		}
		tr.assertZeroLeaks(t)
	})
}

func TestLazyPrefillMmapENOMEMPhaseSwapAndRetryFatal(t *testing.T) {
	modelDir, hwxDec, hwxPre, hwxFN, hwxLMs := buildSmallResilienceModel(t, true, 1)
	compute := makeSmallResilienceCompute(t, hwxDec, hwxPre, hwxFN, hwxLMs)

	t.Run("first_resident_prefill_mmap_enomem_triggers_phase_swap_and_succeeds", func(t *testing.T) {
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = compute
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if eng.phaseSwappedPrefill || !eng.decodeLoaded {
			t.Fatalf("expected decode loaded with phaseSwappedPrefill=false initially")
		}

		// Fail Mmap with ENOMEM ONLY while decode chains remain loaded (simulating RAM
		// exhaustion during resident lazy prefill that clears once decode is unloaded).
		mmapFails := 0
		tr.mmapHook = func(_ int, hwx []byte) error {
			if bytes.Equal(hwx, hwxPre) && eng.decodeLoaded {
				mmapFails++
				return syscall.ENOMEM
			}
			return nil
		}

		if _, err := eng.PrefillStep([]int32{64, 64}); err != nil {
			t.Fatalf("PrefillStep should phase-swap and succeed after resident Mmap ENOMEM, got %v", err)
		}
		if mmapFails != 1 {
			t.Fatalf("expected exactly 1 resident prefill Mmap ENOMEM before phase swap, got %d", mmapFails)
		}
		if !eng.phaseSwappedPrefill || !eng.prefillLoaded || eng.decodeLoaded {
			t.Fatalf("expected phaseSwappedPrefill=true prefillLoaded=true decodeLoaded=false, got %v/%v/%v",
				eng.phaseSwappedPrefill, eng.prefillLoaded, eng.decodeLoaded)
		}
		// Subsequent decode reload works cleanly.
		if _, err := eng.decodeTokenToLogits(64); err != nil {
			t.Fatalf("decodeTokenToLogits after phase swap: %v", err)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	t.Run("persistent_prefill_mmap_enomem_on_retry_is_fatal", func(t *testing.T) {
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = compute
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}

		mmapFails := 0
		tr.mmapHook = func(_ int, hwx []byte) error {
			if bytes.Equal(hwx, hwxPre) {
				mmapFails++
				return syscall.ENOMEM
			}
			return nil
		}

		_, err = eng.PrefillStep([]int32{64, 64})
		if !errors.Is(err, syscall.ENOMEM) {
			t.Fatalf("expected fatal ENOMEM on persistent prefill Mmap ENOMEM, got %v", err)
		}
		if mmapFails != 2 {
			t.Fatalf("expected 2 Mmap attempts (resident + 1 retry after unload), got %d", mmapFails)
		}
		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})
}

func TestComputeLogitsInputLengthValidation(t *testing.T) {
	modelDir, hwxDec, hwxPre, hwxFN, hwxLMs := buildSmallResilienceModel(t, false, 2)
	compute := makeSmallResilienceCompute(t, hwxDec, hwxPre, hwxFN, hwxLMs)

	for _, disableExt := range []bool{false, true} {
		name := "external_mode"
		if disableExt {
			name = "standard_mode"
		}
		t.Run(name, func(t *testing.T) {
			tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			tr.hwxCompute = compute
			eng, err := OpenEngine(tr, modelDir, EngineOptions{
				InPlace:                 true,
				DisableExternalSurfaces: disableExt,
			})
			if err != nil {
				t.Fatalf("OpenEngine: %v", err)
			}
			wantBytes := SurfSpan(eng.manifest.HiddenSize, 1, 1)

			badInputs := []struct {
				label string
				buf   []byte
			}{
				{"nil", nil},
				{"empty", []byte{}},
				{"undersized", make([]byte, wantBytes-2)},
				{"oversized", make([]byte, wantBytes+64)},
			}
			for _, tc := range badInputs {
				if _, err := eng.ComputeLogits(tc.buf); err == nil || !strings.Contains(err.Error(), "xHidden len") {
					t.Fatalf("%s: expected xHidden length error, got %v", tc.label, err)
				}
			}
			if tr.ExecCalls != 0 || tr.ExecSyncCalls != 0 {
				t.Fatalf("expected 0 ANE execs on invalid ComputeLogits inputs, got exec=%d sync=%d",
					tr.ExecCalls, tr.ExecSyncCalls)
			}

			good := make([]byte, wantBytes)
			if _, err := eng.ComputeLogits(good); err != nil {
				t.Fatalf("ComputeLogits valid len=%d failed: %v", wantBytes, err)
			}
			_ = eng.Close()
			tr.assertZeroLeaks(t)
		})
	}
}

func TestPoisonedDecodeKVPrefillParityExternalVsStandard(t *testing.T) {
	runCase := func(t *testing.T, name string, poisonV bool, poisonBits uint16, wantErrSubstr string) {
		t.Run(name, func(t *testing.T) {
			const (
				D          = 2
				numLayers  = 2
				numKVHeads = 2
				headDim    = 64
				vocabSize  = 260
				ctxLen     = 16
				prefillLen = 2
				P          = ctxLen - 1
				Ppre       = ctxLen - prefillLen
			)
			modelDir := t.TempDir()
			buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
			_ = os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600)

			xDec := SurfSpan(D, 1, 1)
			ropeDec := SurfSpan(headDim/2, 1, 1)
			maskDec := SurfRow(ctxLen)
			kvDec := SurfSpan(numKVHeads, P, headDim)
			kvNewDec := SurfSpan(numKVHeads, 1, headDim)
			decPath := writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "dec0"), numLayers, xDec, ropeDec, maskDec, kvDec, kvNewDec)
			setChainFP16Preconditions(t, decPath, true, true)

			xPre := SurfSpan(D, 1, prefillLen)
			ropePre := SurfSpan(headDim/2, 1, prefillLen)
			maskPre := SurfSpan(1, prefillLen, ctxLen)
			kvPre := SurfSpan(numKVHeads, Ppre, headDim)
			kvNewPre := SurfSpan(numKVHeads, prefillLen, headDim)
			prePath := writeDedicatedXMultiLayerChunkChain(t, filepath.Join(modelDir, "pre0"), numLayers, xPre, ropePre, maskPre, kvPre, kvNewPre)
			writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDec, SurfSpan(vocabSize, 1, 1))

			rawModel, _ := json.Marshal(map[string]any{
				"version": 1, "arch": "qwen3", "hidden_size": D, "num_layers": numLayers, "num_heads": 2,
				"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
				"prefill_len": prefillLen, "rope_theta": 1000000.0, "eos_token_ids": []int32{256},
				"embed_path": "embed.bin", "tokenizer_path": "tokenizer.json",
				"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"prefill_chunks": []any{map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"lm_head_chunks": []any{map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize}},
			})
			if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
				t.Fatal(err)
			}

			hwxDec, _ := os.ReadFile(filepath.Join(modelDir, "dec0", "stage0.hwx"))
			hwxPre, _ := os.ReadFile(filepath.Join(modelDir, "pre0", "stage0.hwx"))
			hwxLM, _ := os.ReadFile(filepath.Join(modelDir, "lm0", "stage0.hwx"))

			xDecAligned := AlignUp(xDec, 64)
			kvNewDecAligned := AlignUp(kvNewDec, 64)
			totalDecOut := xDecAligned + 2*numLayers*kvNewDecAligned
			xPreAligned := AlignUp(xPre, 64)
			kvNewPreAligned := AlignUp(kvNewPre, 64)
			totalPreOut := xPreAligned + 2*numLayers*kvNewPreAligned
			rowStride := SurfRow(headDim)

			// Phase 1: prefill without FP16 preconditions -> inspect exact KV bytes seen by PrefillStep
			// in both external and non-external mode.
			runObservation := func(disableExt bool) (observedPreKV []byte, decBlockedErr error) {
				tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
				decExecs := 0
				tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
					switch {
					case bytes.Equal(hwx, hwxDec):
						decExecs++
						out := make([]byte, totalDecOut)
						if poisonV {
							v0Off := xDecAligned + kvNewDecAligned
							binary.LittleEndian.PutUint16(out[v0Off+rowStride+2:], poisonBits)
						} else {
							k1Off := xDecAligned + 2*kvNewDecAligned
							binary.LittleEndian.PutUint16(out[k1Off+rowStride+2:], poisonBits)
						}
						return out
					case bytes.Equal(hwx, hwxPre):
						// Physical input[2] is the packed KV cache input to pre0.
						observedPreKV = append([]byte(nil), inputs[2]...)
						return make([]byte, totalPreOut)
					case bytes.Equal(hwx, hwxLM):
						return make([]byte, SurfSpan(vocabSize, 1, 1))
					default:
						t.Fatalf("unexpected hwx")
						return nil
					}
				}
				eng, err := OpenEngine(tr, modelDir, EngineOptions{
					InPlace:                 true,
					DisableExternalSurfaces: disableExt,
				})
				if err != nil {
					t.Fatalf("OpenEngine(disableExt=%v): %v", disableExt, err)
				}
				if disableExt == eng.extDecodeActive {
					t.Fatalf("unexpected extDecodeActive=%v for disableExt=%v", eng.extDecodeActive, disableExt)
				}
				if _, err := eng.DecodeLayersStep(1); err != nil {
					t.Fatalf("step 0 DecodeLayersStep: %v", err)
				}
				// Next decode step must be blocked BEFORE ExecSync / StepInto executes.
				_, decBlockedErr = eng.DecodeLayersStep(2)
				if decExecs != 1 {
					t.Fatalf("disableExt=%v: expected 1 decode exec (step 1 blocked), got %d", disableExt, decExecs)
				}
				// Multi-turn PrefillStep at pos=1 MUST copy the exact poisoned KV row into prefill!
				if _, err := eng.PrefillStep([]int32{3, 4}); err != nil {
					t.Fatalf("disableExt=%v PrefillStep: %v", disableExt, err)
				}
				_ = eng.Close()
				tr.assertZeroLeaks(t)
				return observedPreKV, decBlockedErr
			}

			extKV, extErr := runObservation(false)
			stdKV, stdErr := runObservation(true)
			if extErr == nil || !strings.Contains(extErr.Error(), wantErrSubstr) {
				t.Fatalf("expected external decode rejection %q, got %v", wantErrSubstr, extErr)
			}
			if stdErr == nil || !strings.Contains(stdErr.Error(), wantErrSubstr) {
				t.Fatalf("expected standard decode rejection %q, got %v", wantErrSubstr, stdErr)
			}
			if !bytes.Equal(extKV, stdKV) {
				t.Fatalf("PrefillStep observed different KV bytes between external and standard decode")
			}

			// Verify the poisoned bits actually landed in prefill's packed KV input at slot 0.
			preKVSpanAligned := AlignUp(kvPre, 64)
			preCachePlane := SurfPlane(Ppre, headDim)
			var checkOff int
			if poisonV {
				checkOff = 1*preKVSpanAligned + preCachePlane + 2 // layer 0 v_cache, head 1, elem 1
			} else {
				checkOff = 2*preKVSpanAligned + preCachePlane + 2 // layer 1 k_cache, head 1, elem 1
			}
			if got := binary.LittleEndian.Uint16(extKV[checkOff:]); got != poisonBits {
				t.Fatalf("PrefillStep did not observe poisoned bits at offset %d: got 0x%04x, want 0x%04x", checkOff, got, poisonBits)
			}

			// Phase 2: when prefill ALSO enforces FP16 preconditions, both external and standard
			// reject PrefillStep identically on the poisoned KV written by decode step 0.
			setChainFP16Preconditions(t, prePath, true, true)
			for _, disableExt := range []bool{false, true} {
				tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
				tr.hwxCompute = func(hwx []byte, _ [][]byte) []byte {
					if bytes.Equal(hwx, hwxDec) {
						out := make([]byte, totalDecOut)
						if poisonV {
							binary.LittleEndian.PutUint16(out[xDecAligned+kvNewDecAligned+rowStride+2:], poisonBits)
						} else {
							binary.LittleEndian.PutUint16(out[xDecAligned+2*kvNewDecAligned+rowStride+2:], poisonBits)
						}
						return out
					}
					return make([]byte, totalPreOut)
				}
				eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true, DisableExternalSurfaces: disableExt})
				if err != nil {
					t.Fatalf("OpenEngine phase2(disableExt=%v): %v", disableExt, err)
				}
				if _, err := eng.DecodeLayersStep(1); err != nil {
					t.Fatalf("phase2 step 0: %v", err)
				}
				if _, err := eng.PrefillStep([]int32{3, 4}); err == nil || !strings.Contains(err.Error(), wantErrSubstr) {
					t.Fatalf("phase2(disableExt=%v): expected PrefillStep to reject poisoned KV with %q, got %v",
						disableExt, wantErrSubstr, err)
				}
				_ = eng.Close()
				tr.assertZeroLeaks(t)
			}
		})
	}

	runCase(t, "k_new_nan_parity", false, 0x7e00, "FP16 NaN")
	runCase(t, "v_new_negzero_parity", true, fp16.NegZero, "-0.0")
}

func TestDuplicatePackedLogicalInputsAndHWXOverflowGuards(t *testing.T) {
	t.Run("duplicate_packed_within_single_surface", func(t *testing.T) {
		dir := t.TempDir()
		const sz = 64
		hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
			{dir: 1, size: sz},
			{dir: 1, size: 2 * sz},
			{dir: 2, size: sz},
		})
		if err := os.WriteFile(filepath.Join(dir, "stage0.hwx"), hwx, 0o600); err != nil {
			t.Fatal(err)
		}
		rawChain, _ := json.Marshal(map[string]any{
			"version": 2, "kind": "dag", "verification": "semantic",
			"inputs":  []any{map[string]any{"name": "x", "bytes": sz}, map[string]any{"name": "y", "bytes": sz}},
			"outputs": []any{map[string]any{"name": "out", "stage": "s0", "output": 0}},
			"stages": []any{map[string]any{
				"name": "s0",
				"hwx":  "stage0.hwx",
				"inputs": []any{
					map[string]any{"from": "input", "index": 0},
					map[string]any{
						"from": "packed",
						"slots": []any{
							map[string]any{"from": "input", "index": 1, "dst_offset": 0, "bytes": sz},
							map[string]any{"from": "input", "index": 1, "dst_offset": sz, "bytes": sz},
						},
					},
				},
			}},
		})
		chainPath := filepath.Join(dir, "chain.json")
		if err := os.WriteFile(chainPath, rawChain, 0o600); err != nil {
			t.Fatal(err)
		}
		info, err := inspectSingleStageChain(chainPath, []int{sz, sz}, []int{sz})
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if info != nil {
			t.Fatalf("expected nil info (fail closed) on duplicate packed logical input index within one surface")
		}
	})

	t.Run("duplicate_packed_across_two_surfaces", func(t *testing.T) {
		dir := t.TempDir()
		const sz = 64
		hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
			{dir: 1, size: sz},
			{dir: 1, size: sz},
			{dir: 1, size: sz},
			{dir: 2, size: sz},
		})
		if err := os.WriteFile(filepath.Join(dir, "stage0.hwx"), hwx, 0o600); err != nil {
			t.Fatal(err)
		}
		rawChain, _ := json.Marshal(map[string]any{
			"version": 2, "kind": "dag", "verification": "semantic",
			"inputs":  []any{map[string]any{"name": "x", "bytes": sz}, map[string]any{"name": "y", "bytes": sz}},
			"outputs": []any{map[string]any{"name": "out", "stage": "s0", "output": 0}},
			"stages": []any{map[string]any{
				"name": "s0",
				"hwx":  "stage0.hwx",
				"inputs": []any{
					map[string]any{"from": "input", "index": 0},
					map[string]any{
						"from": "packed",
						"slots": []any{
							map[string]any{"from": "input", "index": 1, "dst_offset": 0, "bytes": sz},
						},
					},
					map[string]any{
						"from": "packed",
						"slots": []any{
							map[string]any{"from": "input", "index": 1, "dst_offset": 0, "bytes": sz},
						},
					},
				},
			}},
		})
		chainPath := filepath.Join(dir, "chain.json")
		if err := os.WriteFile(chainPath, rawChain, 0o600); err != nil {
			t.Fatal(err)
		}
		info, err := inspectSingleStageChain(chainPath, []int{sz, sz}, []int{sz})
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		if info != nil {
			t.Fatalf("expected nil info (fail closed) on duplicate packed logical input index across surfaces")
		}
	})

	t.Run("parseHWXSurfaceSpecs_n_times_batchStride_overflow", func(t *testing.T) {
		hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{{dir: 1, size: 128}, {dir: 2, size: 128}})
		// Corrupt the first tensor descriptor (cmd=4, subtype=3) so n * batchStride overflows uint64
		// to a small non-zero wraparound value (2 * (MaxUint64/2 + 2) == 2).
		ncmds := binary.LittleEndian.Uint32(hwx[0x10:])
		cursor := 32
		patched := false
		for ci := uint32(0); ci < ncmds; ci++ {
			cmd := binary.LittleEndian.Uint32(hwx[cursor:])
			cmdsize := int(binary.LittleEndian.Uint32(hwx[cursor+4:]))
			if cmd == 4 && cmdsize >= 0x80 && binary.LittleEndian.Uint32(hwx[cursor+8:]) == 3 {
				binary.LittleEndian.PutUint32(hwx[cursor+0x28:], 2)
				binary.LittleEndian.PutUint64(hwx[cursor+0x50:], math.MaxUint64/2+2)
				patched = true
				break
			}
			cursor += cmdsize
		}
		if !patched {
			t.Fatalf("failed to locate tensor descriptor in mock HWX")
		}
		specs, err := parseHWXSurfaceSpecs(hwx)
		if err != nil {
			t.Fatalf("parseHWXSurfaceSpecs: %v", err)
		}
		// Overflowing descriptor must be ignored rather than producing wrapped logicalSize == 2!
		if specs[0].logicalSize != 128 {
			t.Fatalf("expected overflowing tensor descriptor to be ignored (logicalSize=128), got %d", specs[0].logicalSize)
		}
	})

	t.Run("parseHWXSurfaceSpecs_alloc_alignup_overflow", func(t *testing.T) {
		hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{{dir: 1, size: 128}, {dir: 2, size: 128}})
		// Set first __FVMLIB segment vmsize to MaxUint64 - 16 so AlignUp(..., 16384) overflows uint64.
		ncmds := binary.LittleEndian.Uint32(hwx[0x10:])
		cursor := 32
		patched := false
		for ci := uint32(0); ci < ncmds; ci++ {
			cmd := binary.LittleEndian.Uint32(hwx[cursor:])
			cmdsize := int(binary.LittleEndian.Uint32(hwx[cursor+4:]))
			if cmd == 0x19 && cmdsize >= 72 {
				if name, err := readFixedASCIIZero(hwx, cursor+8, 16); err == nil && name == "__FVMLIB" {
					binary.LittleEndian.PutUint64(hwx[cursor+0x20:], math.MaxUint64-16)
					patched = true
					break
				}
			}
			cursor += cmdsize
		}
		if !patched {
			t.Fatalf("failed to locate __FVMLIB segment in mock HWX")
		}
		if _, err := parseHWXSurfaceSpecs(hwx); err == nil {
			t.Fatalf("expected overflow error on __FVMLIB vmsize=MaxUint64-16")
		}
	})

	t.Run("parseHWXSurfaceSpecs_rejects_gt_max_surfaces", func(t *testing.T) {
		// 5 physical surfaces (> ane.MaxSurfaces == 4) must be rejected to match internal/ane/external.go.
		hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
			{dir: 1, size: 64},
			{dir: 1, size: 64},
			{dir: 1, size: 64},
			{dir: 1, size: 64},
			{dir: 2, size: 64},
		})
		if _, err := parseHWXSurfaceSpecs(hwx); err == nil {
			t.Fatalf("expected parseHWXSurfaceSpecs to reject 5 physical surfaces (> ane.MaxSurfaces=%d)", ane.MaxSurfaces)
		}
	})
}

func TestLMHeadEvictionSetsStreamLMHeadAndEnablesPingPong(t *testing.T) {
	modelDir, hwxDec, hwxPre, hwxFN, hwxLMs := buildSmallResilienceModel(t, false, 2)
	compute := makeSmallResilienceCompute(t, hwxDec, hwxPre, hwxFN, hwxLMs)

	tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
	tr.hwxCompute = compute

	// Open with standard mode so ComputeLogits exercises ensureLMHeadChunkLoaded directly.
	eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true, DisableExternalSurfaces: true})
	if err != nil {
		t.Fatalf("OpenEngine: %v", err)
	}
	if eng.streamLMHead || eng.maxResidentLMHead != 2 {
		t.Fatalf("expected initial streamLMHead=false maxResidentLMHead=2, got %v / %d",
			eng.streamLMHead, eng.maxResidentLMHead)
	}

	// Unload lm_head_chunks[1] while lm_head_chunks[0] remains loaded, and cap loaded programs
	// to current count so loading lm_head_chunks[1] hits capacity and evicts lm_head_chunks[0]!
	if err := eng.lmHeadChunks[1].chain.Close(); err != nil {
		t.Fatalf("close lm1: %v", err)
	}
	eng.lmHeadChunks[1].chain = nil
	tr.maxLoadedPrograms = len(tr.loadedFDs) // dec0 + fn + lm0 = 3
	tr.loadCapacityErr = syscall.ENOSPC

	x := make([]byte, SurfSpan(eng.manifest.HiddenSize, 1, 1))
	if _, err := eng.ComputeLogits(x); err != nil {
		t.Fatalf("ComputeLogits #1 (triggering lm0 eviction): %v", err)
	}
	if !eng.streamLMHead {
		t.Fatalf("expected lm_head eviction to set eng.streamLMHead=true")
	}
	if eng.maxResidentLMHead != 1 {
		t.Fatalf("expected maxResidentLMHead=1 after eviction, got %d", eng.maxResidentLMHead)
	}
	if !eng.lmHeadReverse {
		t.Fatalf("expected ping-pong reversal (lmHeadReverse=true) after first ComputeLogits")
	}

	// Second ComputeLogits runs in reverse order (starting with already-resident lm1!), toggling back.
	var loadOrder []int
	tr.loadHook = func(_ int, hwx []byte, _ bool) error {
		for idx, lmHWX := range hwxLMs {
			if bytes.Equal(hwx, lmHWX) {
				loadOrder = append(loadOrder, idx)
			}
		}
		return nil
	}
	if _, err := eng.ComputeLogits(x); err != nil {
		t.Fatalf("ComputeLogits #2 (reverse ping-pong): %v", err)
	}
	// lm1 was already resident, so reverse order only had to reload lm0 (saving 1 swap!).
	if !reflect.DeepEqual(loadOrder, []int{0}) {
		t.Fatalf("expected reverse ping-pong to reuse resident lm1 and load only lm0, got loads %v", loadOrder)
	}
	if eng.lmHeadReverse {
		t.Fatalf("expected lmHeadReverse toggled back to false after second ComputeLogits")
	}

	_ = eng.Close()
	tr.assertZeroLeaks(t)
}

func TestExternalLMHeadGuardedFP16ResidentAndFenceChaining(t *testing.T) {
	const (
		D          = 2
		numLayers  = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		P          = ctxLen - 1
	)

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)
	xAligned := AlignUp(xBytes, 64)
	kvNewAligned := AlignUp(kvNewBytes, 64)
	decOutLen := xAligned + 2*numLayers*kvNewAligned

	lmCounts := []int{80, 88, 92} // 80 + 88 + 92 = 260 (3 distinct resident lm_head chunks)
	lmStarts := []int{0, 80, 168}

	buildModel := func(t *testing.T, withFinalNorm, fnReqNonNaN, fnReqNeNorm bool, lmReqNonNaN, lmReqNeNorm []bool) (string, []byte, []byte, [][]byte) {
		t.Helper()
		dir := t.TempDir()
		buildByteLevelTokenizerFile(t, filepath.Join(dir, "tokenizer.json"))
		embedVals := make([]uint16, vocabSize*D)
		for id := 0; id < vocabSize; id++ {
			embedVals[id*D] = fp16.FromFloat32(float32(id))
			embedVals[id*D+1] = fp16.FromFloat32(1.0)
		}
		if err := os.WriteFile(filepath.Join(dir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
			t.Fatal(err)
		}

		writeDedicatedXMultiLayerChunkChain(t, filepath.Join(dir, "dec0"), numLayers, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
		hwxDec, err := os.ReadFile(filepath.Join(dir, "dec0", "stage0.hwx"))
		if err != nil {
			t.Fatal(err)
		}

		var hwxFN []byte
		if withFinalNorm {
			fnChain := writeUnaryChain(t, filepath.Join(dir, "final_norm"), xBytes, xBytes)
			if fnReqNonNaN || fnReqNeNorm {
				setChainFP16Preconditions(t, fnChain, fnReqNonNaN, fnReqNeNorm)
			}
			hwxFN, err = os.ReadFile(filepath.Join(dir, "final_norm", "stage0.hwx"))
			if err != nil {
				t.Fatal(err)
			}
		}

		lmRefs := make([]any, 0, len(lmCounts))
		hwxLMs := make([][]byte, 0, len(lmCounts))
		for i, cnt := range lmCounts {
			name := fmt.Sprintf("lm%d", i)
			p := writeUnaryChain(t, filepath.Join(dir, name), xBytes, SurfSpan(cnt, 1, 1))
			if lmReqNonNaN[i] || lmReqNeNorm[i] {
				setChainFP16Preconditions(t, p, lmReqNonNaN[i], lmReqNeNorm[i])
			}
			b, err := os.ReadFile(filepath.Join(dir, name, "stage0.hwx"))
			if err != nil {
				t.Fatal(err)
			}
			hwxLMs = append(hwxLMs, b)
			lmRefs = append(lmRefs, map[string]any{
				"chain":       name + "/chain.json",
				"vocab_start": lmStarts[i],
				"vocab_count": cnt,
			})
		}

		m := map[string]any{
			"version": 1, "arch": "qwen2", "hidden_size": D, "num_layers": numLayers, "num_heads": 1,
			"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
			"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
			"tokenizer_path": "tokenizer.json",
			"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
			"lm_head_chunks": lmRefs,
		}
		if withFinalNorm {
			m["final_norm_chain"] = "final_norm/chain.json"
		}
		rawModel, err := json.Marshal(m)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "model.json"), rawModel, 0o600); err != nil {
			t.Fatal(err)
		}
		return dir, hwxDec, hwxFN, hwxLMs
	}

	makeCompute := func(hwxDec, hwxFN []byte, hwxLMs [][]byte, fnEmitBits *uint16) func([]byte, [][]byte) []byte {
		return func(hwx []byte, inputs [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec):
				out := make([]byte, decOutLen)
				copy(out[:xBytes], inputs[0][:xBytes])
				x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
				binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+1.0))
				return out
			case len(hwxFN) > 0 && bytes.Equal(hwx, hwxFN):
				out := make([]byte, xBytes)
				copy(out, inputs[0][:xBytes])
				if fnEmitBits != nil && *fnEmitBits != 0 {
					binary.LittleEndian.PutUint16(out[0:], *fnEmitBits)
				}
				return out
			default:
				for i, lmHWX := range hwxLMs {
					if bytes.Equal(hwx, lmHWX) {
						x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
						pick := int(x0)
						if pick < 65 || pick > 68 {
							pick = 256
						}
						out := make([]byte, SurfSpan(lmCounts[i], 1, 1))
						for v := 0; v < lmCounts[i]; v++ {
							val := float32(-2.0) + float32((lmStarts[i]+v)%7)*0.125
							if lmStarts[i]+v == pick {
								val = 7.5
							}
							binary.LittleEndian.PutUint16(out[v*RowAlignBytes:], fp16.FromFloat32(val))
						}
						return out
					}
				}
				t.Fatalf("unexpected hwx")
				return nil
			}
		}
	}

	type syncRec struct {
		stage    string
		inFence  int32
		outFence bool
	}

	classifyStage := func(hwx, hwxDec, hwxFN []byte, hwxLMs [][]byte) string {
		if bytes.Equal(hwx, hwxDec) {
			return "dec0"
		}
		if len(hwxFN) > 0 && bytes.Equal(hwx, hwxFN) {
			return "fn"
		}
		for i, lmHWX := range hwxLMs {
			if bytes.Equal(hwx, lmHWX) {
				return fmt.Sprintf("lm%d", i)
			}
		}
		return "unknown"
	}

	// Subtest 1: Qwen2.5-0.5B profile (final_norm + all lm_head chunks have requires_non_nan_inputs=true).
	t.Run("qwen2_final_norm_and_lm_head_non_nan_fence_chain_and_guards", func(t *testing.T) {
		dir, hwxDec, hwxFN, hwxLMs := buildModel(t, true, true, false, []bool{true, true, true}, []bool{false, false, false})

		var fnEmit uint16
		trRef := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		trRef.hwxCompute = makeCompute(hwxDec, hwxFN, hwxLMs, nil)
		engRef, err := OpenEngine(trRef, dir, EngineOptions{InPlace: true, DisableExternalSurfaces: true})
		if err != nil {
			t.Fatalf("OpenEngine ref: %v", err)
		}
		resRef, err := engRef.Generate([]int32{64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate ref: %v", err)
		}
		refLogits := append([]float32(nil), engRef.LastLogits()...)
		_ = engRef.Close()
		trRef.assertZeroLeaks(t)

		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = makeCompute(hwxDec, hwxFN, hwxLMs, &fnEmit)
		var recs []syncRec
		tr.execSyncHook = func(_ int, hwx []byte, inFence int32, outFence bool) error {
			recs = append(recs, syncRec{stage: classifyStage(hwx, hwxDec, hwxFN, hwxLMs), inFence: inFence, outFence: outFence})
			return nil
		}
		eng, err := OpenEngine(tr, dir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine ext: %v", err)
		}
		plans := eng.inspectDecodeExternalPlans()
		if plans.decChainFN || plans.fnChainLM || !plans.fnBindExtOut {
			t.Fatalf("unexpected plans: decChainFN=%v fnChainLM=%v fnBindExtOut=%v",
				plans.decChainFN, plans.fnChainLM, plans.fnBindExtOut)
		}
		if !eng.extEnabled || !eng.extDecodeActive || !eng.extFinalNorm || eng.extFinalNormInExt || eng.extFNChainLM || !eng.extLMHeadActive {
			t.Fatalf("unexpected ext flags: enabled=%v dec=%v fn=%v fnInExt=%v fnChainLM=%v lm=%v",
				eng.extEnabled, eng.extDecodeActive, eng.extFinalNorm, eng.extFinalNormInExt, eng.extFNChainLM, eng.extLMHeadActive)
		}

		// Valid run: bit-exact parity + unbroken fence chain across lm0 -> lm1 -> lm2,
		// with final_norm finishing synchronously (outFence=false) before lm0.
		resExt, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate ext: %v", err)
		}
		if !resExt.ExternalSurfaces || !reflect.DeepEqual(resExt.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), refLogits) {
			t.Fatalf("external mismatch vs reference: ext=%v tokens=%v want=%v",
				resExt.ExternalSurfaces, resExt.GeneratedTokens, resRef.GeneratedTokens)
		}

		// Check single decodeTokenToLogits fence sequence directly.
		eng.Reset()
		recs = nil
		if _, err := eng.decodeTokenToLogits(64); err != nil {
			t.Fatalf("decodeTokenToLogits: %v", err)
		}
		if len(recs) != 5 {
			t.Fatalf("expected 5 ExecSync calls (dec0, fn, lm0, lm1, lm2), got %+v", recs)
		}
		if recs[0].stage != "dec0" || recs[0].outFence {
			t.Fatalf("dec0 must not fence-chain into guarded final_norm: %+v", recs[0])
		}
		if recs[1].stage != "fn" || recs[1].inFence >= 0 || recs[1].outFence {
			t.Fatalf("final_norm must run synchronously before guarded lm_head: %+v", recs[1])
		}
		if recs[2].stage != "lm0" || recs[2].inFence >= 0 || !recs[2].outFence {
			t.Fatalf("lm0 must start lm_head fence chain (inFence=-1, outFence=true): %+v", recs[2])
		}
		if recs[3].stage != "lm1" || recs[3].inFence < 0 || !recs[3].outFence {
			t.Fatalf("lm1 must continue lm_head fence chain (inFence>=0, outFence=true): %+v", recs[3])
		}
		if recs[4].stage != "lm2" || recs[4].inFence < 0 || recs[4].outFence {
			t.Fatalf("lm2 must terminate lm_head fence chain (inFence>=0, outFence=false): %+v", recs[4])
		}

		// Poisoned final_norm output (NaN): rejected BEFORE lm0 ExecSync (0 lm_head calls!).
		posBefore := eng.pos
		recs = nil
		fnEmit = 0x7e00
		if _, err := eng.decodeTokenToLogits(64); err == nil || !strings.Contains(err.Error(), "FP16 NaN") {
			t.Fatalf("expected FP16 NaN rejection on final_norm output, got %v", err)
		}
		if eng.pos != posBefore {
			t.Fatalf("expected pos unchanged (%d) on lm_head validation failure, got %d", posBefore, eng.pos)
		}
		for _, r := range recs {
			if strings.HasPrefix(r.stage, "lm") {
				t.Fatalf("expected 0 lm_head ExecSync calls on poisoned final_norm output, saw %+v", recs)
			}
		}

		// Only requires_non_nan_inputs=true (requires_ne_norm_inputs=false): -0.0 must be accepted!
		fnEmit = fp16.NegZero
		if _, err := eng.decodeTokenToLogits(64); err != nil {
			t.Fatalf("expected -0.0 allowed when only requires_non_nan_inputs=true, got %v", err)
		}

		// Direct ComputeLogits with NaN rejected before final_norm & lm_head.
		fnEmit = 0
		recs = nil
		badNaN := make([]byte, xBytes)
		binary.LittleEndian.PutUint16(badNaN[0:], 0x7e00)
		if _, err := eng.ComputeLogits(badNaN); err == nil || !strings.Contains(err.Error(), "FP16 NaN") {
			t.Fatalf("expected ComputeLogits to reject NaN, got %v", err)
		}
		if len(recs) != 0 {
			t.Fatalf("expected 0 ExecSync calls on poisoned ComputeLogits input, got %+v", recs)
		}

		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Subtest 2: Unguarded final_norm + heterogeneous guarded lm_head (lm2 sets requires_ne_norm_inputs=true).
	// Verifies dec0 -> final_norm STILL fence-chains, final_norm -> lm0 does NOT fence-chain,
	// and both NaN and -0.0 emitted by final_norm (or passed via ComputeLogits) are rejected with 0 lm ExecSyncs.
	t.Run("unguarded_final_norm_into_ne_norm_lm_head", func(t *testing.T) {
		dir, hwxDec, hwxFN, hwxLMs := buildModel(t, true, false, false, []bool{false, true, false}, []bool{false, false, true})

		var fnEmit uint16
		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = makeCompute(hwxDec, hwxFN, hwxLMs, &fnEmit)
		var recs []syncRec
		tr.execSyncHook = func(_ int, hwx []byte, inFence int32, outFence bool) error {
			recs = append(recs, syncRec{stage: classifyStage(hwx, hwxDec, hwxFN, hwxLMs), inFence: inFence, outFence: outFence})
			return nil
		}
		eng, err := OpenEngine(tr, dir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		if !eng.extFinalNorm || !eng.extFinalNormInExt || eng.extFNChainLM || !eng.extLMHeadActive {
			t.Fatalf("expected dec->fn chained, fn->lm unchained, extLMHeadActive=true; got fn=%v fnInExt=%v fnChainLM=%v lm=%v",
				eng.extFinalNorm, eng.extFinalNormInExt, eng.extFNChainLM, eng.extLMHeadActive)
		}

		// Valid run: dec0 -> fn fence-chained, then lm0 -> lm1 -> lm2 fence-chained.
		if _, err := eng.decodeTokenToLogits(64); err != nil {
			t.Fatalf("decodeTokenToLogits valid: %v", err)
		}
		if len(recs) != 5 || !recs[0].outFence || recs[1].inFence < 0 || recs[1].outFence || recs[2].inFence >= 0 || !recs[2].outFence || recs[3].inFence < 0 || !recs[3].outFence || recs[4].inFence < 0 || recs[4].outFence {
			t.Fatalf("unexpected fence sequence for dec->fn | lm0->lm1->lm2: %+v", recs)
		}

		// Poison final_norm output with -0.0 and NaN -> 0 lm_head ExecSyncs, 0 leaked fences!
		for _, tc := range []struct {
			name string
			bits uint16
			want string
		}{
			{"neg_zero", fp16.NegZero, "-0.0"},
			{"nan", 0x7e00, "FP16 NaN"},
		} {
			recs = nil
			fnEmit = tc.bits
			if _, err := eng.decodeTokenToLogits(64); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("%s: expected error containing %q, got %v", tc.name, tc.want, err)
			}
			for _, r := range recs {
				if strings.HasPrefix(r.stage, "lm") {
					t.Fatalf("%s: expected 0 lm_head ExecSync calls, saw %+v", tc.name, recs)
				}
			}
			if tr.OpenFencesCount() != 0 {
				t.Fatalf("%s: leaked %d fence(s)", tc.name, tr.OpenFencesCount())
			}

			// ComputeLogits with poisoned input also rejected before lm0 (final_norm passes it through).
			recs = nil
			fnEmit = 0
			bad := make([]byte, xBytes)
			binary.LittleEndian.PutUint16(bad[0:], tc.bits)
			if _, err := eng.ComputeLogits(bad); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("%s ComputeLogits: expected %q, got %v", tc.name, tc.want, err)
			}
			for _, r := range recs {
				if strings.HasPrefix(r.stage, "lm") {
					t.Fatalf("%s ComputeLogits: expected 0 lm_head ExecSync calls, saw %+v", tc.name, recs)
				}
			}
		}

		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})

	// Subtest 3: No final_norm + guarded lm_head (standaloneLMIn=true, decChainLM=false, extLMHeadActive=true).
	// Verifies validate-before-copy into extLMHeadIn and unbroken fence chain across lm0 -> lm1 -> lm2.
	t.Run("no_final_norm_standalone_ext_lm_head_validates_before_copy", func(t *testing.T) {
		dir, hwxDec, _, hwxLMs := buildModel(t, false, false, false, []bool{true, true, true}, []bool{true, true, true})

		tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
		tr.hwxCompute = makeCompute(hwxDec, nil, hwxLMs, nil)
		var recs []syncRec
		tr.execSyncHook = func(_ int, hwx []byte, inFence int32, outFence bool) error {
			recs = append(recs, syncRec{stage: classifyStage(hwx, hwxDec, nil, hwxLMs), inFence: inFence, outFence: outFence})
			return nil
		}
		eng, err := OpenEngine(tr, dir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}
		plans := eng.inspectDecodeExternalPlans()
		if plans.decChainLM || !plans.standaloneLMIn {
			t.Fatalf("expected decChainLM=false standaloneLMIn=true, got %v/%v", plans.decChainLM, plans.standaloneLMIn)
		}
		if !eng.extLMHeadActive || eng.extDecChainLM || eng.extLMHeadIn == nil {
			t.Fatalf("expected extLMHeadActive=true extDecChainLM=false extLMHeadIn!=nil")
		}

		// Fill extLMHeadIn with a sentinel and verify poisoned ComputeLogits does NOT overwrite it.
		sentinel := bytes.Repeat([]byte{0x5A}, xBytes)
		copy(eng.extLMHeadIn.Bytes()[:xBytes], sentinel)

		for _, bits := range []uint16{0x7e00, fp16.NegZero} {
			recs = nil
			bad := make([]byte, xBytes)
			binary.LittleEndian.PutUint16(bad[0:], bits)
			if _, err := eng.ComputeLogits(bad); err == nil {
				t.Fatalf("expected ComputeLogits to reject 0x%04x", bits)
			}
			if len(recs) != 0 {
				t.Fatalf("expected 0 ExecSync calls for 0x%04x, got %+v", bits, recs)
			}
			if !bytes.Equal(eng.extLMHeadIn.Bytes()[:xBytes], sentinel) {
				t.Fatalf("extLMHeadIn was overwritten BEFORE FP16 validation rejected 0x%04x", bits)
			}
		}

		// Valid decodeTokenToLogits: dec0 completes synchronously (decChainLM=false),
		// then lm0 -> lm1 -> lm2 run in one unbroken fence chain!
		recs = nil
		if _, err := eng.decodeTokenToLogits(64); err != nil {
			t.Fatalf("decodeTokenToLogits: %v", err)
		}
		if len(recs) != 4 || recs[0].stage != "dec0" || recs[0].outFence || recs[1].stage != "lm0" || recs[1].inFence >= 0 || !recs[1].outFence || recs[2].stage != "lm1" || recs[2].inFence < 0 || !recs[2].outFence || recs[3].stage != "lm2" || recs[3].inFence < 0 || recs[3].outFence {
			t.Fatalf("unexpected fence sequence for no-final-norm guarded lm_head: %+v", recs)
		}

		_ = eng.Close()
		tr.assertZeroLeaks(t)
	})
}

func TestExternalLMHeadGuardedFP16StreamingValidatesBeforeCopy(t *testing.T) {
	const (
		D          = 2
		numLayers  = 1
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 8
		P          = ctxLen - 1
	)

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)
	xAligned := AlignUp(xBytes, 64)
	kvNewAligned := AlignUp(kvNewBytes, 64)
	decOutLen := xAligned + 2*numLayers*kvNewAligned
	lmCounts := []int{80, 88, 92}
	lmStarts := []int{0, 80, 168}

	runCase := func(t *testing.T, name string, withFinalNorm bool) {
		t.Run(name, func(t *testing.T) {
			dir := t.TempDir()
			buildByteLevelTokenizerFile(t, filepath.Join(dir, "tokenizer.json"))
			embedVals := make([]uint16, vocabSize*D)
			for id := 0; id < vocabSize; id++ {
				embedVals[id*D] = fp16.FromFloat32(float32(id))
			}
			if err := os.WriteFile(filepath.Join(dir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
				t.Fatal(err)
			}

			writeDedicatedXMultiLayerChunkChain(t, filepath.Join(dir, "dec0"), numLayers, xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
			hwxDec, _ := os.ReadFile(filepath.Join(dir, "dec0", "stage0.hwx"))

			var hwxFN []byte
			if withFinalNorm {
				writeUnaryChain(t, filepath.Join(dir, "final_norm"), xBytes, xBytes)
				hwxFN, _ = os.ReadFile(filepath.Join(dir, "final_norm", "stage0.hwx"))
			}

			lmRefs := make([]any, 0, len(lmCounts))
			hwxLMs := make([][]byte, 0, len(lmCounts))
			for i, cnt := range lmCounts {
				sub := fmt.Sprintf("lm%d", i)
				p := writeUnaryChain(t, filepath.Join(dir, sub), xBytes, SurfSpan(cnt, 1, 1))
				// Put requires_ne_norm_inputs on chunk 2 (which is NOT loaded during OpenEngine when streaming!)
				// to verify inspectDecodeExternalPlans captures preconditions across all streaming chunks.
				setChainFP16Preconditions(t, p, true, i == 2)
				b, _ := os.ReadFile(filepath.Join(dir, sub, "stage0.hwx"))
				hwxLMs = append(hwxLMs, b)
				lmRefs = append(lmRefs, map[string]any{"chain": sub + "/chain.json", "vocab_start": lmStarts[i], "vocab_count": cnt})
			}

			m := map[string]any{
				"version": 1, "arch": "qwen2", "hidden_size": D, "num_layers": numLayers, "num_heads": 1,
				"num_kv_heads": numKVHeads, "head_dim": headDim, "vocab_size": vocabSize, "ctx_len": ctxLen,
				"rope_theta": 1000000.0, "eos_token_ids": []int32{256}, "embed_path": "embed.bin",
				"tokenizer_path": "tokenizer.json",
				"decode_chunks":  []any{map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": numLayers}},
				"lm_head_chunks": lmRefs,
			}
			if withFinalNorm {
				m["final_norm_chain"] = "final_norm/chain.json"
			}
			rawModel, _ := json.Marshal(m)
			if err := os.WriteFile(filepath.Join(dir, "model.json"), rawModel, 0o600); err != nil {
				t.Fatal(err)
			}

			var fnEmit uint16
			compute := func(hwx []byte, inputs [][]byte) []byte {
				switch {
				case bytes.Equal(hwx, hwxDec):
					out := make([]byte, decOutLen)
					x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
					binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+1.0))
					return out
				case len(hwxFN) > 0 && bytes.Equal(hwx, hwxFN):
					out := make([]byte, xBytes)
					copy(out, inputs[0][:xBytes])
					if fnEmit != 0 {
						binary.LittleEndian.PutUint16(out[0:], fnEmit)
					}
					return out
				default:
					for i, lmHWX := range hwxLMs {
						if bytes.Equal(hwx, lmHWX) {
							x0 := int(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
							pick := x0
							if pick < 65 || pick > 67 {
								pick = 256
							}
							out := make([]byte, SurfSpan(lmCounts[i], 1, 1))
							for v := 0; v < lmCounts[i]; v++ {
								val := float32(-1.5)
								if lmStarts[i]+v == pick {
									val = 8.0
								}
								binary.LittleEndian.PutUint16(out[v*RowAlignBytes:], fp16.FromFloat32(val))
							}
							return out
						}
					}
					t.Fatalf("unexpected hwx")
					return nil
				}
			}

			// Reference non-external run.
			trRef := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			trRef.hwxCompute = compute
			engRef, err := OpenEngine(trRef, dir, EngineOptions{InPlace: true, DisableExternalSurfaces: true})
			if err != nil {
				t.Fatalf("OpenEngine ref: %v", err)
			}
			resRef, err := engRef.Generate([]int32{64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
			if err != nil {
				t.Fatalf("Generate ref: %v", err)
			}
			refLogits := append([]float32(nil), engRef.LastLogits()...)
			_ = engRef.Close()
			trRef.assertZeroLeaks(t)

			// Cap loaded programs so only dec0 (+ optional fn) + lm0 fit -> streamLMHead=true, extLMHeadActive=true!
			tr := newExtTrackingMockTransport(ane.CapH16ExternalSurfaces)
			tr.hwxCompute = compute
			tr.maxLoadedPrograms = 2
			if withFinalNorm {
				tr.maxLoadedPrograms = 3
			}
			tr.loadCapacityErr = syscall.ENOSPC

			eng, err := OpenEngine(tr, dir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine ext streaming: %v", err)
			}
			if !eng.streamLMHead || !eng.extLMHeadActive || eng.extLMHeadIn == nil || eng.extFNChainLM {
				t.Fatalf("expected streamLMHead=true extLMHeadActive=true extLMHeadIn!=nil extFNChainLM=false, got %v/%v/%v/%v",
					eng.streamLMHead, eng.extLMHeadActive, eng.extLMHeadIn != nil, eng.extFNChainLM)
			}
			if !eng.lmAnyReqNonNaN || !eng.lmAnyReqNeNorm {
				t.Fatalf("expected lmAnyReqNonNaN=true lmAnyReqNeNorm=true (from unloaded chunk 2!), got %v/%v",
					eng.lmAnyReqNonNaN, eng.lmAnyReqNeNorm)
			}

			lmExecs := 0
			lmLoads := 0
			tr.execSyncHook = func(_ int, hwx []byte, _ int32, _ bool) error {
				for _, lmHWX := range hwxLMs {
					if bytes.Equal(hwx, lmHWX) {
						lmExecs++
					}
				}
				return nil
			}
			tr.loadHook = func(_ int, hwx []byte, _ bool) error {
				for _, lmHWX := range hwxLMs {
					if bytes.Equal(hwx, lmHWX) {
						lmLoads++
					}
				}
				return nil
			}

			// Poisoned inputs must be rejected BEFORE any streaming lm_head reload or ExecSync,
			// and (without final_norm) BEFORE copying into extLMHeadIn!
			sentinel := bytes.Repeat([]byte{0x42}, xBytes)
			for _, tc := range []struct {
				name string
				bits uint16
			}{
				{"nan", 0x7e00},
				{"neg_zero", fp16.NegZero},
			} {
				lmExecs = 0
				lmLoads = 0
				copy(eng.extLMHeadIn.Bytes()[:xBytes], sentinel)
				bad := make([]byte, xBytes)
				binary.LittleEndian.PutUint16(bad[0:], tc.bits)
				if _, err := eng.ComputeLogits(bad); err == nil {
					t.Fatalf("%s: expected ComputeLogits rejection", tc.name)
				}
				if lmExecs != 0 || lmLoads != 0 {
					t.Fatalf("%s: expected 0 lm_head ExecSyncs and 0 streaming reloads, got execs=%d loads=%d", tc.name, lmExecs, lmLoads)
				}
				if !withFinalNorm && !bytes.Equal(eng.extLMHeadIn.Bytes()[:xBytes], sentinel) {
					t.Fatalf("%s: extLMHeadIn was modified BEFORE FP16 validation rejected poisoned input", tc.name)
				}
				if withFinalNorm {
					lmExecs = 0
					lmLoads = 0
					fnEmit = tc.bits
					if _, err := eng.decodeTokenToLogits(64); err == nil {
						t.Fatalf("%s: expected decodeTokenToLogits rejection on poisoned final_norm output", tc.name)
					}
					if lmExecs != 0 || lmLoads != 0 {
						t.Fatalf("%s: expected 0 lm_head ExecSyncs and 0 reloads on poisoned final_norm output, got execs=%d loads=%d", tc.name, lmExecs, lmLoads)
					}
					fnEmit = 0
				}
			}

			// Valid streaming generation matches reference bit-exact.
			resExt, err := eng.Generate([]int32{64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
			if err != nil {
				t.Fatalf("Generate ext streaming: %v", err)
			}
			if !resExt.ExternalSurfaces || !reflect.DeepEqual(resExt.GeneratedTokens, resRef.GeneratedTokens) || !reflect.DeepEqual(eng.LastLogits(), refLogits) {
				t.Fatalf("streaming external mismatch vs ref: ext=%v tokens=%v want=%v",
					resExt.ExternalSurfaces, resExt.GeneratedTokens, resRef.GeneratedTokens)
			}

			_ = eng.Close()
			tr.assertZeroLeaks(t)
		})
	}

	runCase(t, "without_final_norm", false)
	runCase(t, "with_final_norm", true)
}

func TestUnpackLMHeadChunkBulkReadScratchBitExact(t *testing.T) {
	// Representative Qwen2.5-0.5B-like heterogeneous chunk sizes (aligned 32768 + odd tail 20864
	// plus tiny/unaligned chunks like 1, 7, 13, 127) exercising all IEEE-754 binary16 classes.
	chunkSizes := []int{1, 7, 13, 127, 513, 32768, 20864}
	totalVocab := 0
	for _, n := range chunkSizes {
		totalVocab += n
	}

	specialBits := []uint16{
		fp16.PosZero, // +0.0
		fp16.NegZero, // -0.0
		0x0001,       // smallest positive subnormal
		0x8001,       // smallest negative subnormal
		0x03ff,       // largest positive subnormal
		0x0400,       // smallest positive normal
		0x3c00,       // 1.0
		0xbc00,       // -1.0
		0x7bff,       // max finite fp16
		0xfbff,       // -max finite fp16
		0x7c00,       // +Inf
		0xfc00,       // -Inf
		0x7e00,       // quiet NaN
		0x7c01,       // signaling NaN
	}

	eng := &Engine{
		logits:            make([]float32, totalVocab+2), // +2 guard sentinels around output range
		lmHeadReadScratch: make([]byte, SurfSpan(32768, 1, 1)),
	}
	wantLogits := make([]float32, totalVocab+2)
	const sentinel float32 = -1234.5
	eng.logits[0] = sentinel
	eng.logits[totalVocab+1] = sentinel
	wantLogits[0] = sentinel
	wantLogits[totalVocab+1] = sentinel

	scratchPtrBefore := &eng.lmHeadReadScratch[0]
	scratchCapBefore := cap(eng.lmHeadReadScratch)

	vocabOffset := 1
	for ci, count := range chunkSizes {
		raw := make([]byte, SurfSpan(count, 1, 1))
		// Populate padding bytes with non-zero noise to ensure unpacking ignores alignment padding.
		for i := range raw {
			raw[i] = 0xCC
		}
		for v := 0; v < count; v++ {
			var bits uint16
			if v < len(specialBits) {
				bits = specialBits[v]
			} else {
				bits = uint16((ci*4099 + v*257) & 0xffff)
			}
			binary.LittleEndian.PutUint16(raw[v*RowAlignBytes:], bits)
		}

		UnpackLMHeadChunk(wantLogits, raw, vocabOffset, count)
		eng.unpackLMHeadChunkFromDevice(raw, vocabOffset, count)
		vocabOffset += count
	}

	if &eng.lmHeadReadScratch[0] != scratchPtrBefore || cap(eng.lmHeadReadScratch) != scratchCapBefore {
		t.Fatalf("expected lmHeadReadScratch to be reused without reallocation")
	}

	for i := range wantLogits {
		gotBits := math.Float32bits(eng.logits[i])
		wantBits := math.Float32bits(wantLogits[i])
		if gotBits != wantBits {
			t.Fatalf("logit[%d] bit mismatch: got 0x%08x (%v), want 0x%08x (%v)",
				i, gotBits, eng.logits[i], wantBits, wantLogits[i])
		}
	}

	// Verify dynamic scratch growth when lmHeadReadScratch starts nil/smaller than chunk.
	smallEng := &Engine{logits: make([]float32, 19)}
	raw19 := make([]byte, SurfSpan(19, 1, 1))
	for v := 0; v < 19; v++ {
		binary.LittleEndian.PutUint16(raw19[v*RowAlignBytes:], fp16.FromFloat32(float32(v)-9.5))
	}
	smallEng.unpackLMHeadChunkFromDevice(raw19, 0, 19)
	want19 := make([]float32, 19)
	UnpackLMHeadChunk(want19, raw19, 0, 19)
	for i := range want19 {
		if math.Float32bits(smallEng.logits[i]) != math.Float32bits(want19[i]) {
			t.Fatalf("dynamic scratch logit[%d] mismatch: got %v, want %v", i, smallEng.logits[i], want19[i])
		}
	}
}
