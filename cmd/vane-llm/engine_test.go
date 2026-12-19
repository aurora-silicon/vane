package main

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/rand"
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

type syntheticSurface struct {
	dir  uint32 // 1 = input, 2 = output
	size uint64
}

// buildSyntheticHWX constructs a minimal valid ABI v3 HWX binary accepted by
// ane.PrepareChain and ane.MockTransport.
func buildSyntheticHWX(chip uint32, surfaces []syntheticSurface) []byte {
	var subtype uint32
	switch chip {
	case ane.ChipH16:
		subtype = 7
	case ane.ChipH17:
		subtype = 9
	default:
		panic(fmt.Sprintf("unsupported chip %d", chip))
	}

	taskWords := 9 + 2*len(surfaces)
	textBytes := make([]byte, ane.PrologueFrameBytes+4*taskWords)
	binary.LittleEndian.PutUint32(textBytes[ane.PrologueFrameBytes:], uint32(taskWords)<<16)
	recOff := ane.PrologueFrameBytes + 4*9
	for k := range surfaces {
		hdr := (uint32(1) << 29) | (uint32(k) << 23)
		binary.LittleEndian.PutUint32(textBytes[recOff:], hdr)
		binary.LittleEndian.PutUint32(textBytes[recOff+4:], 0)
		recOff += 8
	}

	var cmds bytes.Buffer
	ncmds := uint32(0)

	const textSegSize = 72 + 80
	const fvmlibSegSize = 72 + 80
	const bufRefSize = 32
	const tensorDescSize = 0x90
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

// trackingMockTransport wraps *ane.MockTransport to dispatch per-loaded-stage compute
// callbacks and track every Open/Close and Mmap/Munmap handle for leak verification.
type trackingMockTransport struct {
	*ane.MockTransport
	stageCompute      func(stageIdx int, inputs [][]byte, stageCall int) []byte
	fdToStage         map[int]int
	stageCalls        map[int]int
	nextStageIdx      int
	openFDs           map[int]bool
	openCount         int
	closeCount        int
	mmapCount         int
	munmapCount       int
	activeMmaps       map[uintptr]int
	closedBeforeUnmap int
	maxLoadedPrograms int
	loadedFDs         map[int]bool
	loadHook          func(fd int, hwx []byte) error
	hwxCompute        func(hwx []byte, inputs [][]byte) []byte
	fdToHWX           map[int][]byte
}

func newTrackingMockTransport(fn func(stageIdx int, inputs [][]byte, stageCall int) []byte) *trackingMockTransport {
	devices := map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {
			ABIVersion: ane.ABIV3,
			ChipFamily: ane.ChipH17,
		},
	}
	return &trackingMockTransport{
		MockTransport: ane.NewMockTransport(devices, nil),
		stageCompute:  fn,
		fdToStage:     map[int]int{},
		stageCalls:    map[int]int{},
		openFDs:       map[int]bool{},
		activeMmaps:   map[uintptr]int{},
		loadedFDs:     map[int]bool{},
		fdToHWX:       map[int][]byte{},
	}
}

func (m *trackingMockTransport) Open(path string) (int, error) {
	fd, err := m.MockTransport.Open(path)
	if err == nil {
		m.openCount++
		m.openFDs[fd] = true
	}
	return fd, err
}

func (m *trackingMockTransport) Close(fd int) error {
	for _, mappedFD := range m.activeMmaps {
		if mappedFD == fd {
			m.closedBeforeUnmap++
		}
	}
	m.closeCount++
	delete(m.openFDs, fd)
	delete(m.loadedFDs, fd)
	delete(m.fdToHWX, fd)
	return m.MockTransport.Close(fd)
}

func (m *trackingMockTransport) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (ane.H16LoadArgs, error) {
	if m.loadHook != nil {
		if err := m.loadHook(fd, hwx); err != nil {
			return ane.H16LoadArgs{}, err
		}
	}
	if m.maxLoadedPrograms > 0 && len(m.loadedFDs) >= m.maxLoadedPrograms {
		return ane.H16LoadArgs{}, syscall.ENOSPC
	}
	args, err := m.MockTransport.H16Load(fd, hwx, sections)
	if err == nil {
		m.fdToStage[fd] = m.nextStageIdx
		m.nextStageIdx++
		m.loadedFDs[fd] = true
		m.fdToHWX[fd] = append([]byte(nil), hwx...)
	}
	return args, err
}

func (m *trackingMockTransport) Mmap(fd int, offset int64, length int, prot int, flags int) ([]byte, error) {
	b, err := m.MockTransport.Mmap(fd, offset, length, prot, flags)
	if err == nil {
		m.mmapCount++
		if len(b) > 0 {
			m.activeMmaps[uintptr(unsafe.Pointer(&b[0]))] = fd
		}
	}
	return b, err
}

func (m *trackingMockTransport) Munmap(b []byte) error {
	m.munmapCount++
	if len(b) > 0 {
		delete(m.activeMmaps, uintptr(unsafe.Pointer(&b[0])))
	}
	return m.MockTransport.Munmap(b)
}

func (m *trackingMockTransport) H16Exec(fd int, bufs [][]byte, surfaceCount int, inPlace bool) error {
	stageIdx, ok := m.fdToStage[fd]
	if !ok {
		return syscall.EINVAL
	}
	m.stageCalls[stageIdx]++
	callNum := m.stageCalls[stageIdx]
	hwx := m.fdToHWX[fd]
	m.MockTransport.ComputeFn = func(inputs [][]byte, _ int) []byte {
		if m.hwxCompute != nil {
			return m.hwxCompute(hwx, inputs)
		}
		return m.stageCompute(stageIdx, inputs, callNum)
	}
	return m.MockTransport.H16Exec(fd, bufs, surfaceCount, inPlace)
}

func (m *trackingMockTransport) assertZeroLeaks(t *testing.T) {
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
}

func TestModelManifestValidation(t *testing.T) {
	validJSON := `{
		"version": 1,
		"arch": "llama",
		"hidden_size": 576,
		"num_layers": 4,
		"num_heads": 9,
		"num_kv_heads": 3,
		"head_dim": 64,
		"vocab_size": 1000,
		"ctx_len": 64,
		"rope_theta": 100000.0,
		"eos_token_ids": [2],
		"chat_template": "chatml",
		"embed_path": "embed.bin",
		"tokenizer_path": "tokenizer.json",
		"decode_chunks": [
			{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 2},
			{"chain": "dec1/chain.json", "layer_start": 2, "layer_count": 2}
		],
		"final_norm_chain": "norm/chain.json",
		"lm_head_chunks": [
			{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": 500},
			{"chain": "lm1/chain.json", "vocab_start": 500, "vocab_count": 500}
		]
	}`

	m, err := ParseModelManifest([]byte(validJSON), "/models/smol")
	if err != nil {
		t.Fatalf("ParseModelManifest valid: %v", err)
	}
	if m.EffectiveMaskValue() != -1000.0 {
		t.Fatalf("default mask_value = %v, want -1000.0", m.EffectiveMaskValue())
	}
	if m.BOSTokenID != -1 {
		t.Fatalf("default bos_token_id = %d, want -1", m.BOSTokenID)
	}
	if got := m.ResolvePath(m.EmbedPath); got != "/models/smol/embed.bin" {
		t.Fatalf("ResolvePath = %q, want /models/smol/embed.bin", got)
	}
	if got := m.ResolvePath("/abs/tok.json"); got != "/abs/tok.json" {
		t.Fatalf("ResolvePath abs = %q, want /abs/tok.json", got)
	}
	if m.HasPrefill() {
		t.Fatalf("expected HasPrefill=false for decode-only manifest")
	}

	// Verify explicit bos_token_id=0 is preserved (distinct from omitted=-1).
	bosZeroJSON := strings.Replace(validJSON, `"eos_token_ids": [2],`, `"bos_token_id": 0, "eos_token_ids": [0, 2],`, 1)
	mBos, err := ParseModelManifest([]byte(bosZeroJSON), "/models/smol")
	if err != nil {
		t.Fatalf("ParseModelManifest bos=0: %v", err)
	}
	if mBos.BOSTokenID != 0 {
		t.Fatalf("bos_token_id = %d, want 0", mBos.BOSTokenID)
	}

	// Negative validation cases.
	mutate := func(fn func(*ModelManifest)) *ModelManifest {
		cp := *m
		cp.DecodeChunks = append([]LayerChunkRef(nil), m.DecodeChunks...)
		cp.LMHeadChunks = append([]LmHeadChunkRef(nil), m.LMHeadChunks...)
		cp.EOSTokenIDs = append([]int32(nil), m.EOSTokenIDs...)
		fn(&cp)
		return &cp
	}

	badCases := []struct {
		name string
		m    *ModelManifest
	}{
		{"bad_version", mutate(func(x *ModelManifest) { x.Version = 2 })},
		{"bad_arch", mutate(func(x *ModelManifest) { x.Arch = "gpt2" })},
		{"zero_hidden", mutate(func(x *ModelManifest) { x.HiddenSize = 0 })},
		{"odd_head_dim", mutate(func(x *ModelManifest) { x.HeadDim = 63 })},
		{"indivisible_gqa", mutate(func(x *ModelManifest) { x.NumHeads = 10; x.NumKVHeads = 3 })},
		{"ctx_too_small", mutate(func(x *ModelManifest) { x.CtxLen = 1 })},
		{"prefill_without_chunks", mutate(func(x *ModelManifest) { x.PrefillLen = 16 })},
		{"prefill_ge_ctx", mutate(func(x *ModelManifest) {
			x.PrefillLen = 64
			x.PrefillChunks = []LayerChunkRef{{Chain: "p/chain.json", LayerStart: 0, LayerCount: 4}}
		})},
		{"positive_mask", mutate(func(x *ModelManifest) { x.MaskValue = 1.0 })},
		{"overflow_fp16_mask", mutate(func(x *ModelManifest) { x.MaskValue = -1e9 })},
		{"bad_rope_theta", mutate(func(x *ModelManifest) { x.RopeTheta = 0 })},
		{"bad_bos", mutate(func(x *ModelManifest) { x.BOSTokenID = 1000 })},
		{"bad_eos", mutate(func(x *ModelManifest) { x.EOSTokenIDs = []int32{-1} })},
		{"bad_chat_template", mutate(func(x *ModelManifest) { x.ChatTemplate = "alpaca" })},
		{"gap_decode_chunks", mutate(func(x *ModelManifest) { x.DecodeChunks[1].LayerStart = 3 })},
		{"incomplete_decode_chunks", mutate(func(x *ModelManifest) { x.DecodeChunks = x.DecodeChunks[:1] })},
		{"incomplete_lm_head", mutate(func(x *ModelManifest) { x.LMHeadChunks[1].VocabCount = 499 })},
		{"missing_embed", mutate(func(x *ModelManifest) { x.EmbedPath = "" })},
		{"missing_tokenizer", mutate(func(x *ModelManifest) { x.TokenizerPath = "" })},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			if err := tc.m.Validate(); err == nil {
				t.Fatalf("expected validation error for %s, got nil", tc.name)
			}
		})
	}

	// Unknown JSON field must fail strict parse.
	if _, err := ParseModelManifest([]byte(strings.Replace(validJSON, `"version": 1,`, `"version": 1, "unknown_field": 123,`, 1)), ""); err == nil {
		t.Fatalf("expected unknown JSON field error")
	}
}

func TestSurfaceHelpersAndEmbedPacking(t *testing.T) {
	if got := SurfRow(1); got != 64 {
		t.Fatalf("SurfRow(1) = %d, want 64", got)
	}
	if got := SurfRow(32); got != 64 {
		t.Fatalf("SurfRow(32) = %d, want 64", got)
	}
	if got := SurfRow(33); got != 128 {
		t.Fatalf("SurfRow(33) = %d, want 128", got)
	}
	if got := SurfPlane(15, 64); got != 15*128 {
		t.Fatalf("SurfPlane(15, 64) = %d, want %d", got, 15*128)
	}
	if got := SurfSpan(3, 15, 64); got != 3*15*128 {
		t.Fatalf("SurfSpan(3, 15, 64) = %d, want %d", got, 3*15*128)
	}

	// Build [vocab=4, D=3] FP16 embed table.
	const D = 3
	embedVals := []uint16{
		fp16.FromFloat32(0.5), fp16.FromFloat32(1.0), fp16.FromFloat32(1.5),
		fp16.FromFloat32(-2.0), fp16.FromFloat32(2.5), fp16.FromFloat32(-3.0),
		fp16.FromFloat32(4.0), fp16.FromFloat32(4.5), fp16.FromFloat32(5.0),
		fp16.FromFloat32(6.0), fp16.FromFloat32(6.5), fp16.FromFloat32(7.0),
	}
	embed := fp16.EncodeLE(embedVals)

	decBuf := bytes.Repeat([]byte{0xaa}, SurfSpan(D, 1, 1))
	if err := PackEmbedDecode(decBuf, embed, 1, D); err != nil {
		t.Fatalf("PackEmbedDecode: %v", err)
	}
	for d := 0; d < D; d++ {
		got := binary.LittleEndian.Uint16(decBuf[d*64:])
		if got != embedVals[1*D+d] {
			t.Fatalf("decode embed[%d] = 0x%04x, want 0x%04x", d, got, embedVals[1*D+d])
		}
		for b := 2; b < 64; b++ {
			if decBuf[d*64+b] != 0 {
				t.Fatalf("non-zero padding at channel %d byte %d", d, b)
			}
		}
	}

	preBuf := make([]byte, SurfSpan(D, 1, 2))
	if err := PackEmbedPrefill(preBuf, embed, []int32{0, 2}, D); err != nil {
		t.Fatalf("PackEmbedPrefill: %v", err)
	}
	rowStride := SurfRow(2)
	for d := 0; d < D; d++ {
		got0 := binary.LittleEndian.Uint16(preBuf[d*rowStride:])
		got1 := binary.LittleEndian.Uint16(preBuf[d*rowStride+2:])
		if got0 != embedVals[0*D+d] || got1 != embedVals[2*D+d] {
			t.Fatalf("prefill embed[%d] = (0x%04x, 0x%04x), want (0x%04x, 0x%04x)",
				d, got0, got1, embedVals[0*D+d], embedVals[2*D+d])
		}
	}
}

func TestRoPETableAndCausalMasks(t *testing.T) {
	const (
		ctxLen    = 16
		headDim   = 8
		ropeTheta = 10000.0
	)
	cosTab, sinTab := BuildRoPETable(ctxLen, headDim, ropeTheta)
	half := headDim / 2

	// At pos=0: cos=1.0, sin=0.0 for all j.
	for j := 0; j < half; j++ {
		if cosTab[j] != fp16.FromFloat32(1.0) || sinTab[j] != fp16.PosZero {
			t.Fatalf("pos=0 j=%d: cos=0x%04x sin=0x%04x", j, cosTab[j], sinTab[j])
		}
	}
	// At pos=5, j=2: inv_freq = 1 / 10000^(4/8) = 1 / 100 = 0.01, angle = 0.05.
	wantCos := fp16.FromFloat32(float32(math.Cos(0.05)))
	wantSin := fp16.FromFloat32(float32(math.Sin(0.05)))
	if cosTab[5*half+2] != wantCos || sinTab[5*half+2] != wantSin {
		t.Fatalf("pos=5 j=2: got (0x%04x, 0x%04x), want (0x%04x, 0x%04x)",
			cosTab[5*half+2], sinTab[5*half+2], wantCos, wantSin)
	}

	// Verify PackRoPEDecode.
	cosBuf := make([]byte, SurfSpan(half, 1, 1))
	sinBuf := make([]byte, SurfSpan(half, 1, 1))
	PackRoPEDecode(cosBuf, sinBuf, cosTab, sinTab, 5, headDim)
	if binary.LittleEndian.Uint16(cosBuf[2*64:]) != wantCos || binary.LittleEndian.Uint16(sinBuf[2*64:]) != wantSin {
		t.Fatalf("PackRoPEDecode mismatch at channel 2")
	}

	// Verify FillDecodeMask for pos=0, pos=3, pos=15.
	maskVal := fp16.FromFloat32(-1000.0)
	maskBuf := make([]byte, SurfRow(ctxLen))
	for _, pos := range []int{0, 3, ctxLen - 1} {
		FillDecodeMask(maskBuf, pos, ctxLen, maskVal)
		for col := 0; col < ctxLen; col++ {
			got := binary.LittleEndian.Uint16(maskBuf[2*col:])
			want := maskVal
			if col < pos || col == ctxLen-1 {
				want = fp16.PosZero
			}
			if got != want {
				t.Fatalf("decode mask pos=%d col=%d: got 0x%04x, want 0x%04x", pos, col, got, want)
			}
		}
	}

	// Verify FillPrefillMask for p0=4, W_p=4, ctxLen=16 (P_pre=12).
	const Wp = 4
	const p0 = 4
	const pPre = ctxLen - Wp
	preMask := make([]byte, SurfSpan(1, Wp, ctxLen))
	FillPrefillMask(preMask, p0, Wp, ctxLen, maskVal)
	rowStride := SurfRow(ctxLen)
	for r := 0; r < Wp; r++ {
		for col := 0; col < ctxLen; col++ {
			got := binary.LittleEndian.Uint16(preMask[r*rowStride+2*col:])
			want := maskVal
			if col < p0 || (col >= pPre && col <= pPre+r) {
				want = fp16.PosZero
			}
			if got != want {
				t.Fatalf("prefill mask r=%d col=%d: got 0x%04x, want 0x%04x", r, col, got, want)
			}
		}
	}
}

func TestKVCacheSlotWrites(t *testing.T) {
	const (
		Hkv     = 2
		ctxLen  = 8
		P       = ctxLen - 1 // 7
		headDim = 4
		Wp      = 3
		Ppre    = ctxLen - Wp // 5
	)
	cache := make([]byte, SurfSpan(Hkv, P, headDim))
	newDec := make([]byte, SurfSpan(Hkv, 1, headDim))
	rowStride := SurfRow(headDim)
	cachePlane := SurfPlane(P, headDim)

	// Write decode slot at pos=2.
	for h := 0; h < Hkv; h++ {
		for d := 0; d < headDim; d++ {
			v := fp16.FromFloat32(float32(10*(h+1) + d))
			binary.LittleEndian.PutUint16(newDec[h*rowStride+2*d:], v)
		}
	}
	WriteKVDecodeSlot(cache, newDec, 2, Hkv, P, headDim)
	// Slot at pos=P must be a safe no-op.
	WriteKVDecodeSlot(cache, newDec, P, Hkv, P, headDim)

	for h := 0; h < Hkv; h++ {
		for d := 0; d < headDim; d++ {
			got := binary.LittleEndian.Uint16(cache[h*cachePlane+2*rowStride+2*d:])
			want := fp16.FromFloat32(float32(10*(h+1) + d))
			if got != want {
				t.Fatalf("decode KV slot h=%d d=%d: got 0x%04x, want 0x%04x", h, d, got, want)
			}
		}
	}

	// Copy prefix into prefill cache [Hkv, Ppre, headDim].
	preCache := make([]byte, SurfSpan(Hkv, Ppre, headDim))
	CopyKVCacheToPrefill(preCache, cache, Hkv, P, Ppre, headDim)
	prePlane := SurfPlane(Ppre, headDim)
	for h := 0; h < Hkv; h++ {
		for d := 0; d < headDim; d++ {
			got := binary.LittleEndian.Uint16(preCache[h*prePlane+2*rowStride+2*d:])
			want := fp16.FromFloat32(float32(10*(h+1) + d))
			if got != want {
				t.Fatalf("copied prefill KV h=%d d=%d: got 0x%04x, want 0x%04x", h, d, got, want)
			}
		}
	}

	// Write Wp=3 prefill rows at p0=5 (boundary: P=7, so rows 5 & 6 write and row 7 clamps cleanly!).
	preNew := make([]byte, SurfSpan(Hkv, Wp, headDim))
	newPlane := SurfPlane(Wp, headDim)
	for h := 0; h < Hkv; h++ {
		for r := 0; r < Wp; r++ {
			for d := 0; d < headDim; d++ {
				v := fp16.FromFloat32(float32(100*(h+1) + 10*r + d))
				binary.LittleEndian.PutUint16(preNew[h*newPlane+r*rowStride+2*d:], v)
			}
		}
	}
	WriteKVPrefillSlots(cache, preNew, 5, Wp, Hkv, P, headDim)
	for h := 0; h < Hkv; h++ {
		for r := 0; r < 2; r++ {
			for d := 0; d < headDim; d++ {
				got := binary.LittleEndian.Uint16(cache[h*cachePlane+(5+r)*rowStride+2*d:])
				want := fp16.FromFloat32(float32(100*(h+1) + 10*r + d))
				if got != want {
					t.Fatalf("prefill KV write h=%d slot=%d d=%d: got 0x%04x, want 0x%04x", h, 5+r, d, got, want)
				}
			}
		}
	}
}

func TestSamplingGreedyAndSeeded(t *testing.T) {
	logits := []float32{-1.0, 3.5, 2.0, 3.5, float32(math.NaN()), -5.0}

	// Greedy argmax picks smallest index on tie (index 1, skipping NaN).
	got, err := SampleToken(logits, SampleParams{Temp: 0.0}, nil)
	if err != nil || got != 1 {
		t.Fatalf("greedy SampleToken = (%d, %v), want (1, nil)", got, err)
	}

	// Seeded top-k / top-p determinism.
	seqA := make([]int32, 16)
	seqB := make([]int32, 16)
	rngA := rand.New(rand.NewSource(12345))
	rngB := rand.New(rand.NewSource(12345))
	params := SampleParams{Temp: 0.8, TopK: 2, TopP: 0.95}
	for i := range seqA {
		a, err := SampleToken(logits, params, rngA)
		if err != nil {
			t.Fatalf("SampleToken A[%d]: %v", i, err)
		}
		b, err := SampleToken(logits, params, rngB)
		if err != nil {
			t.Fatalf("SampleToken B[%d]: %v", i, err)
		}
		seqA[i], seqB[i] = a, b
		// TopK=2 restricts candidates strictly to indices {1, 3}.
		if a != 1 && a != 3 {
			t.Fatalf("TopK=2 sampled out-of-set token %d", a)
		}
	}
	if !reflect.DeepEqual(seqA, seqB) {
		t.Fatalf("seeded sampling not deterministic:\nA=%v\nB=%v", seqA, seqB)
	}

	// Top-p=0.5 on sharply peaked distribution must always pick the dominant token (id=2).
	peaked := []float32{0.0, 0.0, 10.0, 0.0}
	rngP := rand.New(rand.NewSource(7))
	for i := 0; i < 10; i++ {
		tok, err := SampleToken(peaked, SampleParams{Temp: 1.0, TopK: 0, TopP: 0.5}, rngP)
		if err != nil || tok != 2 {
			t.Fatalf("top-p peaked draw %d = (%d, %v), want (2, nil)", i, tok, err)
		}
	}

	// Error cases.
	if _, err := SampleToken(nil, SampleParams{}, nil); err == nil {
		t.Fatalf("expected error on empty logits")
	}
	if _, err := SampleToken([]float32{float32(math.NaN())}, SampleParams{}, nil); err == nil {
		t.Fatalf("expected error on all-NaN logits")
	}
	if _, err := SampleToken(logits, SampleParams{Temp: 1.0, TopP: 1.5}, rngP); err == nil {
		t.Fatalf("expected error on invalid top_p")
	}
}

// buildByteLevelTokenizerFile writes a complete 256-byte ByteLevel BPE tokenizer.json
// with EOS token <|im_end|> at ID 256 and <|im_start|> at ID 257.
func buildByteLevelTokenizerFile(t *testing.T, path string) {
	t.Helper()
	var direct [256]bool
	for b := 33; b <= 126; b++ {
		direct[b] = true
	}
	for b := 161; b <= 172; b++ {
		direct[b] = true
	}
	for b := 174; b <= 255; b++ {
		direct[b] = true
	}
	vocab := make(map[string]int32, 256)
	nextExtra := rune(256)
	for b := 0; b < 256; b++ {
		var r rune
		if direct[b] {
			r = rune(b)
		} else {
			r = nextExtra
			nextExtra++
		}
		vocab[string(r)] = int32(b)
	}

	doc := map[string]any{
		"version": "1.0",
		"added_tokens": []any{
			map[string]any{"id": 256, "content": "<|im_end|>", "special": true},
			map[string]any{"id": 257, "content": "<|im_start|>", "special": true},
		},
		"pre_tokenizer": map[string]any{
			"type":             "ByteLevel",
			"add_prefix_space": false,
			"trim_offsets":     true,
			"use_regex":        true,
		},
		"model": map[string]any{
			"type":   "BPE",
			"vocab":  vocab,
			"merges": []any{},
		},
	}
	raw, err := json.Marshal(doc)
	if err != nil {
		t.Fatalf("marshal tokenizer: %v", err)
	}
	if err := os.WriteFile(path, raw, 0o600); err != nil {
		t.Fatalf("write tokenizer: %v", err)
	}
}

// writeLayerChunkChain writes a valid ABI v3 chain.json + stage manifest.json + HWX
// for a 1-layer decoder (decode or prefill) chunk:
//   - Logical inputs (6): x, cos, sin, attn_mask, k_cache, v_cache
//   - Physical input 0: packed [x, cos, sin, attn_mask]
//   - Physical input 1: direct k_cache (supports PreparedChain.InputSlice!)
//   - Physical input 2: direct v_cache (supports PreparedChain.InputSlice!)
//   - Logical outputs (3): x_out, k_new, v_new packed in physical output 0.
func writeLayerChunkChain(
	t *testing.T,
	dir string,
	xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes int,
) string {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", dir, err)
	}

	offX := 0
	offCos := AlignUp(offX+xBytes, 64)
	offSin := AlignUp(offCos+ropeBytes, 64)
	offMask := AlignUp(offSin+ropeBytes, 64)
	packedInBytes := AlignUp(offMask+maskBytes, 64)

	outOffX := 0
	outOffK := AlignUp(outOffX+xBytes, 64)
	outOffV := AlignUp(outOffK+kvNewBytes, 64)
	totalOutBytes := AlignUp(outOffV+kvNewBytes, 64)

	hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(packedInBytes)},
		{dir: 1, size: uint64(kvCacheBytes)},
		{dir: 1, size: uint64(kvCacheBytes)},
		{dir: 2, size: uint64(totalOutBytes)},
	})
	if err := os.WriteFile(filepath.Join(dir, "stage0.hwx"), hwx, 0o600); err != nil {
		t.Fatalf("write hwx: %v", err)
	}

	stageMan := map[string]any{
		"verification": "semantic",
		"outputs": []any{
			map[string]any{"name": "x_out", "offset": outOffX, "bytes": xBytes},
			map[string]any{"name": "k_new", "offset": outOffK, "bytes": kvNewBytes},
			map[string]any{"name": "v_new", "offset": outOffV, "bytes": kvNewBytes},
		},
	}
	rawStageMan, _ := json.Marshal(stageMan)
	if err := os.WriteFile(filepath.Join(dir, "stage0_manifest.json"), rawStageMan, 0o600); err != nil {
		t.Fatalf("write stage manifest: %v", err)
	}

	chainMan := map[string]any{
		"version":      2,
		"kind":         "dag",
		"verification": "semantic",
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
				"name":     "s0",
				"hwx":      "stage0.hwx",
				"manifest": "stage0_manifest.json",
				"inputs": []any{
					map[string]any{
						"from": "packed",
						"slots": []any{
							map[string]any{"from": "input", "index": 0, "dst_offset": offX, "bytes": xBytes},
							map[string]any{"from": "input", "index": 1, "dst_offset": offCos, "bytes": ropeBytes},
							map[string]any{"from": "input", "index": 2, "dst_offset": offSin, "bytes": ropeBytes},
							map[string]any{"from": "input", "index": 3, "dst_offset": offMask, "bytes": maskBytes},
						},
					},
					map[string]any{"from": "input", "index": 4},
					map[string]any{"from": "input", "index": 5},
				},
			},
		},
		"outputs": []any{
			map[string]any{"name": "x_out", "stage": "s0", "output": 0},
			map[string]any{"name": "k_new", "stage": "s0", "output": 1},
			map[string]any{"name": "v_new", "stage": "s0", "output": 2},
		},
	}
	rawChain, _ := json.Marshal(chainMan)
	chainPath := filepath.Join(dir, "chain.json")
	if err := os.WriteFile(chainPath, rawChain, 0o600); err != nil {
		t.Fatalf("write chain.json: %v", err)
	}
	return chainPath
}

func writeUnaryChain(t *testing.T, dir string, inBytes, outBytes int) string {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", dir, err)
	}
	hwx := buildSyntheticHWX(ane.ChipH17, []syntheticSurface{
		{dir: 1, size: uint64(inBytes)},
		{dir: 2, size: uint64(outBytes)},
	})
	if err := os.WriteFile(filepath.Join(dir, "stage0.hwx"), hwx, 0o600); err != nil {
		t.Fatalf("write hwx: %v", err)
	}
	chainMan := map[string]any{
		"version":      2,
		"kind":         "dag",
		"verification": "semantic",
		"inputs": []any{
			map[string]any{"name": "x", "bytes": inBytes},
		},
		"stages": []any{
			map[string]any{
				"name": "s0",
				"hwx":  "stage0.hwx",
				"inputs": []any{
					map[string]any{"from": "input", "index": 0},
				},
			},
		},
		"outputs": []any{
			map[string]any{"name": "y", "stage": "s0", "output": 0},
		},
	}
	rawChain, _ := json.Marshal(chainMan)
	chainPath := filepath.Join(dir, "chain.json")
	if err := os.WriteFile(chainPath, rawChain, 0o600); err != nil {
		t.Fatalf("write chain.json: %v", err)
	}
	return chainPath
}

func TestEndToEndMultiStepGeneration(t *testing.T) {
	for _, inPlace := range []bool{true, false} {
		modeName := "copy"
		if inPlace {
			modeName = "in_place"
		}
		t.Run(modeName, func(t *testing.T) {
			runEndToEndDecodeTest(t, inPlace)
		})
	}
}

func runEndToEndDecodeTest(t *testing.T, inPlace bool) {
	t.Helper()
	const (
		D          = 4
		numLayers  = 2
		numHeads   = 2
		numKVHeads = 2
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 16
		P          = ctxLen - 1
	)

	modelDir := t.TempDir()
	buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))

	// Build FP16 embed table [vocabSize, D]:
	// channel 0 = float32(tokenID), channel 1 = 1.0, channel 2 = 0.0, channel 3 = 0.0.
	embedVals := make([]uint16, vocabSize*D)
	for id := 0; id < vocabSize; id++ {
		embedVals[id*D+0] = fp16.FromFloat32(float32(id))
		embedVals[id*D+1] = fp16.FromFloat32(1.0)
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatalf("write embed.bin: %v", err)
	}

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
	writeLayerChunkChain(t, filepath.Join(modelDir, "dec1"), xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "norm"), xBytes, xBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(130, 1, 1))
	writeUnaryChain(t, filepath.Join(modelDir, "lm1"), xBytes, SurfSpan(130, 1, 1))

	modelJSON := map[string]any{
		"version":          1,
		"arch":             "llama",
		"hidden_size":      D,
		"num_layers":       numLayers,
		"num_heads":        numHeads,
		"num_kv_heads":     numKVHeads,
		"head_dim":         headDim,
		"vocab_size":       vocabSize,
		"ctx_len":          ctxLen,
		"rope_theta":       10000.0,
		"mask_value":       -1000.0,
		"bos_token_id":     -1,
		"eos_token_ids":    []int32{256},
		"embed_path":       "embed.bin",
		"tokenizer_path":   "tokenizer.json",
		"final_norm_chain": "norm/chain.json",
		"decode_chunks": []any{
			map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
			map[string]any{"chain": "dec1/chain.json", "layer_start": 1, "layer_count": 1},
		},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": 130},
			map[string]any{"chain": "lm1/chain.json", "vocab_start": 130, "vocab_count": 130},
		},
	}
	rawModel, _ := json.Marshal(modelJSON)
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatalf("write model.json: %v", err)
	}

	// Generated sequence for 3-token prompt "Hi!" -> 4 generated tokens stopping at EOS:
	//   gen[0] = 0xC5 (byte 0 of UTF-8 'ż', in lm_head_1)
	//   gen[1] = 0xBC (byte 1 of UTF-8 'ż', in lm_head_1)
	//   gen[2] = '!'  (0x21 = 33, in lm_head_0)
	//   gen[3] = 256  (<|im_end|> EOS, in lm_head_1)
	// Together they stream "ż!" without emitting any spurious U+FFFD!
	targetGen := []int32{0xC5, 0xBC, '!', 256}

	outOffK := AlignUp(xBytes, 64)
	outOffV := AlignUp(outOffK+kvNewBytes, 64)
	totalDecOut := AlignUp(outOffV+kvNewBytes, 64)
	rowStride := SurfRow(headDim)
	cachePlane := SurfPlane(P, headDim)

	// Stage loading order in OpenEngine:
	//   stage 0: decode_chunks[0] (layer 0)
	//   stage 1: decode_chunks[1] (layer 1)
	//   stage 2: final_norm_chain
	//   stage 3: lm_head_chunks[0] (vocab 0..129)
	//   stage 4: lm_head_chunks[1] (vocab 130..259)
	lmCall := 0
	var verifiedKVChecks int
	var verifiedChaining int

	tr := newTrackingMockTransport(func(stageIdx int, inputs [][]byte, stageCall int) []byte {
		switch stageIdx {
		case 0, 1:
			// Verify KV cache contains all previously written slots 0..pos-1 (pos = stageCall - 1).
			pos := stageCall - 1
			kCacheIn := inputs[1]
			vCacheIn := inputs[2]
			for prevPos := 0; prevPos < pos; prevPos++ {
				for h := 0; h < numKVHeads; h++ {
					wantK := fp16.FromFloat32(float32(10*(stageIdx+1) + prevPos + h))
					wantV := fp16.FromFloat32(float32(50*(stageIdx+1) + prevPos + h))
					gotK := binary.LittleEndian.Uint16(kCacheIn[h*cachePlane+prevPos*rowStride:])
					gotV := binary.LittleEndian.Uint16(vCacheIn[h*cachePlane+prevPos*rowStride:])
					if gotK != wantK || gotV != wantV {
						t.Errorf("layer %d pos=%d prevPos=%d h=%d: KV mismatch got (0x%04x, 0x%04x) want (0x%04x, 0x%04x)",
							stageIdx, pos, prevPos, h, gotK, gotV, wantK, wantV)
					}
					verifiedKVChecks++
				}
			}

			// Verify chunk 0 -> chunk 1 chaining via channel 2 marker.
			packed := inputs[0]
			xIn := packed[:xBytes]
			if stageIdx == 1 {
				gotMark := fp16.ToFloat32(binary.LittleEndian.Uint16(xIn[2*64:]))
				if gotMark != 7.0 {
					t.Errorf("decode_chunk[1] expected chunk0 marker 7.0 in x[2], got %v", gotMark)
				}
				verifiedChaining++
			}

			out := make([]byte, totalDecOut)
			copy(out[:xBytes], xIn)
			if stageIdx == 0 {
				binary.LittleEndian.PutUint16(out[2*64:], fp16.FromFloat32(7.0))
			} else {
				binary.LittleEndian.PutUint16(out[3*64:], fp16.FromFloat32(11.0))
			}

			// Emit distinct k_new and v_new for this layer & position.
			for h := 0; h < numKVHeads; h++ {
				kVal := fp16.FromFloat32(float32(10*(stageIdx+1) + pos + h))
				vVal := fp16.FromFloat32(float32(50*(stageIdx+1) + pos + h))
				binary.LittleEndian.PutUint16(out[outOffK+h*rowStride:], kVal)
				binary.LittleEndian.PutUint16(out[outOffV+h*rowStride:], vVal)
			}
			return out

		case 2:
			// final_norm: verify chunk 1 marker x[3] == 11.0, write step index into x[1].
			xIn := inputs[0]
			if got := fp16.ToFloat32(binary.LittleEndian.Uint16(xIn[3*64:])); got != 11.0 {
				t.Errorf("final_norm expected chunk1 marker 11.0 in x[3], got %v", got)
			}
			verifiedChaining++
			out := make([]byte, xBytes)
			copy(out, xIn)
			binary.LittleEndian.PutUint16(out[1*64:], fp16.FromFloat32(float32(lmCall)))
			lmCall++
			return out

		case 3, 4:
			// lm_head_chunks[0] (start=0) and [1] (start=130):
			// Read generation step from x[1] (written by final_norm) and set peak logit at targetGen[step].
			xIn := inputs[0]
			step := int(fp16.ToFloat32(binary.LittleEndian.Uint16(xIn[1*64:])))
			vocabStart := 0
			if stageIdx == 4 {
				vocabStart = 130
			}
			out := make([]byte, SurfSpan(130, 1, 1))
			for v := 0; v < 130; v++ {
				val := float32(-2.0)
				if step < len(targetGen) && int32(vocabStart+v) == targetGen[step] {
					val = 12.0
				}
				binary.LittleEndian.PutUint16(out[v*64:], fp16.FromFloat32(val))
			}
			return out

		default:
			t.Fatalf("unexpected stageIdx %d", stageIdx)
			return nil
		}
	})

	eng, err := OpenEngine(tr, modelDir, EngineOptions{
		Device:  "/dev/accel/accel0",
		InPlace: inPlace,
	})
	if err != nil {
		t.Fatalf("OpenEngine: %v", err)
	}

	// Verify in-place mode bound KV caches directly via InputSlice!
	if inPlace {
		for ci, dc := range eng.decodeChunks {
			slK, okK := dc.chain.InputSlice(4)
			slV, okV := dc.chain.InputSlice(5)
			if !okK || !okV {
				t.Fatalf("decode_chunks[%d] expected InputSlice(4/5) in in-place mode", ci)
			}
			if &eng.kCache[ci][0] != &slK[0] || &eng.vCache[ci][0] != &slV[0] {
				t.Fatalf("decode_chunks[%d] did not bind KV cache directly to InputSlice", ci)
			}
		}
	}

	promptTokens := eng.Tokenizer().Encode("Hi!")
	if len(promptTokens) != 3 {
		t.Fatalf("expected 3 prompt tokens for \"Hi!\", got %v", promptTokens)
	}

	var streamed []string
	res, err := eng.Generate(promptTokens, GenerateConfig{
		MaxTokens: 10,
		Sample:    SampleParams{Temp: 0.0},
		Seed:      42,
	}, func(_ int32, chunk string) {
		if strings.ContainsRune(chunk, '\uFFFD') {
			t.Errorf("spurious replacement rune in streamed chunk %q", chunk)
		}
		streamed = append(streamed, chunk)
	})
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}

	if res.StopReason != "eos" {
		t.Fatalf("StopReason = %q, want \"eos\"", res.StopReason)
	}
	if !reflect.DeepEqual(res.GeneratedTokens, targetGen) {
		t.Fatalf("GeneratedTokens = %v, want %v", res.GeneratedTokens, targetGen)
	}
	if res.Text != "ż!" {
		t.Fatalf("Text = %q, want \"ż!\"", res.Text)
	}
	if !reflect.DeepEqual(streamed, []string{"ż", "!"}) {
		t.Fatalf("streamed chunks = %q, want [\"ż\" \"!\"]", streamed)
	}
	if res.PrefillTokens != 3 || res.DecodeTokens != 4 || res.DecodeSteps != 3 {
		t.Fatalf("unexpected counts: prefill=%d decode=%d steps=%d", res.PrefillTokens, res.DecodeTokens, res.DecodeSteps)
	}
	if eng.Pos() != 6 {
		t.Fatalf("final pos = %d, want 6 (3 prompt + 3 decode steps before EOS)", eng.Pos())
	}
	if verifiedKVChecks == 0 {
		t.Fatalf("expected KV cache slot checks to execute")
	}
	if verifiedChaining < 10 {
		t.Fatalf("expected chunk chaining checks to execute, got %d", verifiedChaining)
	}

	// Verify Close is idempotent and releases 100% of FDs and mmaps.
	if err := eng.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	if err := eng.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	tr.assertZeroLeaks(t)
}

func TestEndToEndPrefillAndCLI(t *testing.T) {
	const (
		D          = 2
		numLayers  = 1
		numHeads   = 1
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
		embedVals[id*D+0] = fp16.FromFloat32(float32(id))
		embedVals[id*D+1] = fp16.FromFloat32(1.0)
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatalf("write embed.bin: %v", err)
	}

	xDecBytes := SurfSpan(D, 1, 1)
	ropeDecBytes := SurfSpan(headDim/2, 1, 1)
	maskDecBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewDecBytes := SurfSpan(numKVHeads, 1, headDim)

	xPreBytes := SurfSpan(D, 1, prefillLen)
	ropePreBytes := SurfSpan(headDim/2, 1, prefillLen)
	maskPreBytes := SurfSpan(1, prefillLen, ctxLen)
	kvPreCacheBytes := SurfSpan(numKVHeads, Ppre, headDim)
	kvPreNewBytes := SurfSpan(numKVHeads, prefillLen, headDim)

	writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xDecBytes, ropeDecBytes, maskDecBytes, kvCacheBytes, kvNewDecBytes)
	writeLayerChunkChain(t, filepath.Join(modelDir, "pre0"), xPreBytes, ropePreBytes, maskPreBytes, kvPreCacheBytes, kvPreNewBytes)
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDecBytes, SurfSpan(vocabSize, 1, 1))

	modelJSON := map[string]any{
		"version":        1,
		"arch":           "qwen2",
		"hidden_size":    D,
		"num_layers":     numLayers,
		"num_heads":      numHeads,
		"num_kv_heads":   numKVHeads,
		"head_dim":       headDim,
		"vocab_size":     vocabSize,
		"ctx_len":        ctxLen,
		"prefill_len":    prefillLen,
		"rope_theta":     1000000.0,
		"eos_token_ids":  []int32{256},
		"chat_template":  "chatml",
		"embed_path":     "embed.bin",
		"tokenizer_path": "tokenizer.json",
		"prefill_chunks": []any{
			map[string]any{"chain": "pre0/chain.json", "layer_start": 0, "layer_count": 1},
		},
		"decode_chunks": []any{
			map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
		},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize},
		},
	}
	rawModel, _ := json.Marshal(modelJSON)
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatalf("write model.json: %v", err)
	}

	preOutOffK := AlignUp(xPreBytes, 64)
	preOutOffV := AlignUp(preOutOffK+kvPreNewBytes, 64)
	preTotalOut := AlignUp(preOutOffV+kvPreNewBytes, 64)

	decOutOffK := AlignUp(xDecBytes, 64)
	decOutOffV := AlignUp(decOutOffK+kvNewDecBytes, 64)
	decTotalOut := AlignUp(decOutOffV+kvNewDecBytes, 64)

	rowStride := SurfRow(headDim)
	preRow := SurfRow(prefillLen)

	readHWX := func(sub string) []byte {
		b, err := os.ReadFile(filepath.Join(modelDir, sub, "stage0.hwx"))
		if err != nil {
			t.Fatalf("read %s/stage0.hwx: %v", sub, err)
		}
		return b
	}
	hwxDec := readHWX("dec0")
	hwxPre := readHWX("pre0")
	hwxLM := readHWX("lm0")

	// Dispatch by HWX bytes (independent of lazy prefill load order).
	makeTransport := func(prefillCalls, decodeCalls *int, sawPrefillKVInDecode *bool) *trackingMockTransport {
		tr := newTrackingMockTransport(nil)
		tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec): // decode
				*decodeCalls++
				// Check that KV slot 0 written by prefill (value 77.0) is present in k_cache!
				kSlot0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[1][0:]))
				if kSlot0 == 77.0 {
					*sawPrefillKVInDecode = true
				}
				out := make([]byte, decTotalOut)
				copy(out[:xDecBytes], inputs[0][:xDecBytes])
				return out
			case bytes.Equal(hwx, hwxPre): // prefill
				*prefillCalls++
				out := make([]byte, preTotalOut)
				copy(out[:xPreBytes], inputs[0][:xPreBytes])
				// Write marker 77.0 into k_new row 0 and 88.0 into k_new row 1.
				binary.LittleEndian.PutUint16(out[preOutOffK+0*rowStride:], fp16.FromFloat32(77.0))
				binary.LittleEndian.PutUint16(out[preOutOffK+1*rowStride:], fp16.FromFloat32(88.0))
				// Mark last token column (col=prefillLen-1) channel 0 with 'O' (79) so lm_head picks 'O'.
				binary.LittleEndian.PutUint16(out[0*preRow+2*(prefillLen-1):], fp16.FromFloat32('O'))
				return out
			case bytes.Equal(hwx, hwxLM): // lm_head: pick token ID equal to x[0] if 'O', else EOS (256)
				x0 := int32(fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:])))
				pick := int32(256)
				if x0 == 'O' {
					pick = 'K'
				}
				out := make([]byte, SurfSpan(vocabSize, 1, 1))
				for v := 0; v < vocabSize; v++ {
					val := float32(-1.0)
					if int32(v) == pick {
						val = 9.0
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

	// Case 1: exact multiple of prefillLen (4 tokens -> 2 prefill steps, 0 tail decode steps, then 'K' -> EOS).
	{
		var preCalls, decCalls int
		var sawKV bool
		tr := makeTransport(&preCalls, &decCalls, &sawKV)
		logitsPath := filepath.Join(t.TempDir(), "logits.bin")
		var stdout, stderr bytes.Buffer
		rc := runCLI([]string{
			"--model-dir", modelDir,
			"--prompt-tokens", "65,66,67,68",
			"--max-tokens", "4",
			"--dump-logits", logitsPath,
			"--json",
		}, tr, &stdout, &stderr)
		if rc != 0 {
			t.Fatalf("runCLI exact prefill failed rc=%d stderr=%s", rc, stderr.String())
		}
		var res GenerateResult
		if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
			t.Fatalf("unmarshal CLI JSON: %v (raw=%s)", err, stdout.String())
		}
		if res.Text != "K" || !reflect.DeepEqual(res.GeneratedTokens, []int32{'K', 256}) {
			t.Fatalf("unexpected exact-prefill CLI result: %+v", res)
		}
		if preCalls != 2 || decCalls != 1 || !sawKV {
			t.Fatalf("expected 2 prefill calls, 1 decode call (for 'K'), sawKV=true; got pre=%d dec=%d sawKV=%v",
				preCalls, decCalls, sawKV)
		}
		rawLogits, err := os.ReadFile(logitsPath)
		if err != nil || len(rawLogits) != vocabSize*4 {
			t.Fatalf("dumped logits err=%v len=%d want %d", err, len(rawLogits), vocabSize*4)
		}
		tr.assertZeroLeaks(t)
	}

	// Case 2: prompt length 3 (1 prefill step of width 2 + 1 tail decode step) via streaming CLI.
	{
		var preCalls, decCalls int
		var sawKV bool
		tr := makeTransport(&preCalls, &decCalls, &sawKV)
		var stdout, stderr bytes.Buffer
		rc := runCLI([]string{
			"--model-dir", modelDir,
			"--prompt-tokens", "65,66,79", // token 2 is 'O' -> tail decode produces 'K', then EOS
			"--max-tokens", "4",
		}, tr, &stdout, &stderr)
		if rc != 0 {
			t.Fatalf("runCLI mixed prefill+decode failed rc=%d stderr=%s", rc, stderr.String())
		}
		if stdout.String() != "K" {
			t.Fatalf("streamed stdout = %q, want \"K\"", stdout.String())
		}
		if !strings.Contains(stderr.String(), "prefill_tokens=3") {
			t.Fatalf("expected timing summary on stderr, got %q", stderr.String())
		}
		if preCalls != 1 || decCalls != 2 || !sawKV {
			t.Fatalf("expected 1 prefill call, 2 decode calls (tail + 'K'), sawKV=true; got pre=%d dec=%d sawKV=%v",
				preCalls, decCalls, sawKV)
		}
		tr.assertZeroLeaks(t)
	}
}

// maxRandSource always yields (1<<63)-(1<<10) so rand.Float64() returns 1 - 2^-53
// (the largest float64 strictly less than 1.0), exercising the CDF upper-boundary fallback.
type maxRandSource struct{}

func (maxRandSource) Int63() int64 { return (1 << 63) - (1 << 10) }
func (maxRandSource) Seed(int64)   {}

func TestSampleTokenInfTinyTempAndTrailingNegInf(t *testing.T) {
	unsortedParams := SampleParams{Temp: 1.0, TopK: 0, TopP: 1.0}
	rng := rand.New(rand.NewSource(99))

	// 1) +Inf logit at non-zero index with !needSort (top-k=0, top-p=1.0) must return maxID (2), not cands[0].id (0).
	infLogits := []float32{1.0, 2.0, float32(math.Inf(1)), 0.5}
	got, err := SampleToken(infLogits, unsortedParams, rng)
	if err != nil || got != 2 {
		t.Fatalf("+Inf SampleToken = (%d, %v), want (2, nil)", got, err)
	}

	// 2) Tiny temperature where 1/temp overflows to +Inf (NaN sumExp) must return maxID (3), not 0.
	finiteLogits := []float32{-1.0, 0.5, 2.0, 4.5, 1.0}
	got, err = SampleToken(finiteLogits, SampleParams{Temp: 1e-320, TopK: 0, TopP: 1.0}, rng)
	if err != nil || got != 3 {
		t.Fatalf("tiny-temp overflow SampleToken = (%d, %v), want (3, nil)", got, err)
	}

	// 3) Tiny temperature where non-max logits underflow to 0.0 must return maxID (3), never a trailing token.
	got, err = SampleToken(finiteLogits, SampleParams{Temp: 1e-300, TopK: 0, TopP: 1.0}, rand.New(maxRandSource{}))
	if err != nil || got != 3 {
		t.Fatalf("tiny-temp underflow SampleToken = (%d, %v), want (3, nil)", got, err)
	}

	// 4) Trailing -Inf logits with !needSort and u ≈ 1.0 must never select a trailing -Inf token.
	// Use 3 equal finite logits (prob = 1/3 each; 3*(1/3) or rounding gap) followed by -Inf.
	trailingNegInf := []float32{
		1.0,
		1.0,
		1.0,
		float32(math.Inf(-1)),
		float32(math.Inf(-1)),
	}
	maxRNG := rand.New(maxRandSource{})
	for i := 0; i < 8; i++ {
		tok, err := SampleToken(trailingNegInf, unsortedParams, maxRNG)
		if err != nil {
			t.Fatalf("trailing -Inf draw %d: %v", i, err)
		}
		if tok < 0 || tok > 2 {
			t.Fatalf("trailing -Inf draw %d selected zero-prob token %d", i, tok)
		}
	}
	// Also test when sum of 7 finite probs rounds slightly below 1.0 with trailing -Inf.
	sevenEqual := []float32{
		0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
		float32(math.Inf(-1)),
	}
	tok, err := SampleToken(sevenEqual, unsortedParams, maxRNG)
	if err != nil || tok == 7 {
		t.Fatalf("sevenEqual with trailing -Inf selected (%d, %v), must never select -Inf token 7", tok, err)
	}
}

func TestFP16NegZeroCanonicalizationAndNeNormPrecondition(t *testing.T) {
	// Unit checks on packing and mask helpers directly.
	embedWithNegZero := fp16.EncodeLE([]uint16{fp16.NegZero, fp16.FromFloat32(1.5), fp16.NegZero, fp16.FromFloat32(-2.0)})
	decBuf := make([]byte, SurfSpan(2, 1, 1))
	if err := PackEmbedDecode(decBuf, embedWithNegZero, 0, 2); err != nil {
		t.Fatalf("PackEmbedDecode: %v", err)
	}
	if got := binary.LittleEndian.Uint16(decBuf[0:]); got != fp16.PosZero {
		t.Fatalf("PackEmbedDecode did not canonicalize -0.0: got 0x%04x", got)
	}
	preBuf := make([]byte, SurfSpan(2, 1, 2))
	if err := PackEmbedPrefill(preBuf, embedWithNegZero, []int32{0, 1}, 2); err != nil {
		t.Fatalf("PackEmbedPrefill: %v", err)
	}
	if got := binary.LittleEndian.Uint16(preBuf[0:]); got != fp16.PosZero {
		t.Fatalf("PackEmbedPrefill token 0 did not canonicalize -0.0: got 0x%04x", got)
	}
	if got := binary.LittleEndian.Uint16(preBuf[2:]); got != fp16.PosZero {
		t.Fatalf("PackEmbedPrefill token 1 did not canonicalize -0.0: got 0x%04x", got)
	}
	maskBuf := make([]byte, SurfRow(4))
	FillDecodeMask(maskBuf, 0, 4, fp16.NegZero)
	for col := 0; col < 4; col++ {
		if got := binary.LittleEndian.Uint16(maskBuf[2*col:]); got == fp16.NegZero {
			t.Fatalf("FillDecodeMask left -0.0 at col %d", col)
		}
	}
	preMask := make([]byte, SurfSpan(1, 2, 4))
	FillPrefillMask(preMask, 0, 2, 4, fp16.NegZero)
	for off := 0; off < len(preMask); off += 2 {
		if got := binary.LittleEndian.Uint16(preMask[off:]); got == fp16.NegZero {
			t.Fatalf("FillPrefillMask left -0.0 at byte offset %d", off)
		}
	}
	cosTab, sinTab := BuildRoPETable(64, 16, 10000.0)
	for i, u := range cosTab {
		if u == fp16.NegZero {
			t.Fatalf("BuildRoPETable cosTable[%d] is -0.0", i)
		}
	}
	for i, u := range sinTab {
		if u == fp16.NegZero {
			t.Fatalf("BuildRoPETable sinTable[%d] is -0.0", i)
		}
	}

	// Integration check: chain declares requires_ne_norm_inputs=true and embed.bin contains 0x8000 (-0.0).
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
	for i := range embedVals {
		embedVals[i] = fp16.NegZero // every entry is -0.0 (0x8000)!
	}
	if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
		t.Fatalf("write embed.bin: %v", err)
	}

	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	decChainPath := writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
	// Enable requires_ne_norm_inputs=true on dec0/chain.json so ValidateFP16Inputs enforces no -0.0!
	rawDecChain, err := os.ReadFile(decChainPath)
	if err != nil {
		t.Fatalf("read dec0 chain: %v", err)
	}
	var decDoc map[string]any
	if err := json.Unmarshal(rawDecChain, &decDoc); err != nil {
		t.Fatalf("unmarshal dec0 chain: %v", err)
	}
	decDoc["requires_ne_norm_inputs"] = true
	rawDecChain, _ = json.Marshal(decDoc)
	if err := os.WriteFile(decChainPath, rawDecChain, 0o600); err != nil {
		t.Fatalf("rewrite dec0 chain: %v", err)
	}

	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))
	modelJSON := map[string]any{
		"version":        1,
		"arch":           "llama",
		"hidden_size":    D,
		"num_layers":     1,
		"num_heads":      1,
		"num_kv_heads":   numKVHeads,
		"head_dim":       headDim,
		"vocab_size":     vocabSize,
		"ctx_len":        ctxLen,
		"rope_theta":     10000.0,
		"eos_token_ids":  []int32{256},
		"embed_path":     "embed.bin",
		"tokenizer_path": "tokenizer.json",
		"decode_chunks": []any{
			map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
		},
		"lm_head_chunks": []any{
			map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize},
		},
	}
	rawModel, _ := json.Marshal(modelJSON)
	if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
		t.Fatalf("write model.json: %v", err)
	}

	decOutBytes := AlignUp(AlignUp(AlignUp(xBytes, 64)+kvNewBytes, 64)+kvNewBytes, 64)
	tr := newTrackingMockTransport(func(stageIdx int, _ [][]byte, _ int) []byte {
		if stageIdx == 0 {
			return make([]byte, decOutBytes)
		}
		out := make([]byte, SurfSpan(vocabSize, 1, 1))
		binary.LittleEndian.PutUint16(out[256*64:], fp16.FromFloat32(5.0))
		return out
	})

	eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
	if err != nil {
		t.Fatalf("OpenEngine with -0.0 embed and requires_ne_norm_inputs: %v", err)
	}
	defer func() {
		eng.Close()
		tr.assertZeroLeaks(t)
	}()

	res, err := eng.Generate([]int32{1, 2}, GenerateConfig{MaxTokens: 2, Sample: SampleParams{Temp: 0}}, nil)
	if err != nil {
		t.Fatalf("Generate failed on canonicalized -0.0 inputs: %v", err)
	}
	if res.StopReason != "eos" {
		t.Fatalf("StopReason = %q, want \"eos\"", res.StopReason)
	}
}

func TestPartialInitLeakFreePrefillValidationAndCtxLenStop(t *testing.T) {
	const (
		D          = 2
		numKVHeads = 1
		headDim    = 4
		vocabSize  = 260
		ctxLen     = 4
		P          = ctxLen - 1
	)
	xBytes := SurfSpan(D, 1, 1)
	ropeBytes := SurfSpan(headDim/2, 1, 1)
	maskBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(numKVHeads, P, headDim)
	kvNewBytes := SurfSpan(numKVHeads, 1, headDim)

	// 1) Partial-init failure: decode_chunks[0] loads & mmaps, then decode_chunks[1] fails Mmap -> 0 leaked handles!
	{
		modelDir := t.TempDir()
		buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
		if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600); err != nil {
			t.Fatalf("write embed.bin: %v", err)
		}
		writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
		writeLayerChunkChain(t, filepath.Join(modelDir, "dec1"), xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
		writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))
		rawModel, _ := json.Marshal(map[string]any{
			"version":        1,
			"arch":           "llama",
			"hidden_size":    D,
			"num_layers":     2,
			"num_heads":      1,
			"num_kv_heads":   numKVHeads,
			"head_dim":       headDim,
			"vocab_size":     vocabSize,
			"ctx_len":        ctxLen,
			"rope_theta":     10000.0,
			"eos_token_ids":  []int32{256},
			"embed_path":     "embed.bin",
			"tokenizer_path": "tokenizer.json",
			"decode_chunks": []any{
				map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
				map[string]any{"chain": "dec1/chain.json", "layer_start": 1, "layer_count": 1},
			},
			"lm_head_chunks": []any{
				map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize},
			},
		})
		if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
			t.Fatalf("write model.json: %v", err)
		}

		tr := newTrackingMockTransport(nil)
		// dec0 maps 4 surfaces; fail on the 6th Mmap (midway through dec1!).
		tr.MockTransport.MmapFailAt = 6
		if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); err == nil {
			t.Fatalf("expected OpenEngine failure on injected Mmap ENOMEM")
		}
		if tr.openCount < 2 || tr.mmapCount < 5 {
			t.Fatalf("expected partial init before failure, got open=%d mmap=%d", tr.openCount, tr.mmapCount)
		}
		tr.assertZeroLeaks(t)
	}

	// 2) Up-front prompt token validation (no state mutation on bad token) + StopReason=="ctx_len" + DecodeLayersStep at pos==ctxLen.
	{
		modelDir := t.TempDir()
		buildByteLevelTokenizerFile(t, filepath.Join(modelDir, "tokenizer.json"))
		if err := os.WriteFile(filepath.Join(modelDir, "embed.bin"), make([]byte, vocabSize*D*2), 0o600); err != nil {
			t.Fatalf("write embed.bin: %v", err)
		}
		writeLayerChunkChain(t, filepath.Join(modelDir, "dec0"), xBytes, ropeBytes, maskBytes, kvCacheBytes, kvNewBytes)
		writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xBytes, SurfSpan(vocabSize, 1, 1))
		rawModel, _ := json.Marshal(map[string]any{
			"version":        1,
			"arch":           "llama",
			"hidden_size":    D,
			"num_layers":     1,
			"num_heads":      1,
			"num_kv_heads":   numKVHeads,
			"head_dim":       headDim,
			"vocab_size":     vocabSize,
			"ctx_len":        ctxLen,
			"rope_theta":     10000.0,
			"eos_token_ids":  []int32{256},
			"embed_path":     "embed.bin",
			"tokenizer_path": "tokenizer.json",
			"decode_chunks": []any{
				map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
			},
			"lm_head_chunks": []any{
				map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize},
			},
		})
		if err := os.WriteFile(filepath.Join(modelDir, "model.json"), rawModel, 0o600); err != nil {
			t.Fatalf("write model.json: %v", err)
		}

		decOutBytes := AlignUp(AlignUp(AlignUp(xBytes, 64)+kvNewBytes, 64)+kvNewBytes, 64)
		tr := newTrackingMockTransport(func(stageIdx int, _ [][]byte, _ int) []byte {
			if stageIdx == 0 {
				return make([]byte, decOutBytes)
			}
			// Always pick non-EOS token 'A' (65) so generation hits ctx_len.
			out := make([]byte, SurfSpan(vocabSize, 1, 1))
			binary.LittleEndian.PutUint16(out['A'*64:], fp16.FromFloat32(6.0))
			return out
		})

		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}

		// Invalid trailing prompt token must fail up front without mutating pos or executing ANE.
		if _, err := eng.PrefillPrompt([]int32{65, 9999}); err == nil {
			t.Fatalf("expected error on out-of-range prompt token 9999")
		}
		if eng.Pos() != 0 || tr.ExecCalls != 0 {
			t.Fatalf("PrefillPrompt mutated state on invalid token: pos=%d execCalls=%d", eng.Pos(), tr.ExecCalls)
		}

		// Prompt of 2 tokens with ctx_len=4 and max_tokens=10 -> generates 3 tokens (pos 2 -> 3 -> 4), stops with "ctx_len".
		res, err := eng.Generate([]int32{'x', 'y'}, GenerateConfig{
			MaxTokens: 10,
			Sample:    SampleParams{Temp: 0},
		}, nil)
		if err != nil {
			t.Fatalf("Generate ctx_len stop: %v", err)
		}
		if res.StopReason != "ctx_len" {
			t.Fatalf("StopReason = %q, want \"ctx_len\"", res.StopReason)
		}
		if eng.Pos() != ctxLen {
			t.Fatalf("Pos = %d, want ctx_len=%d", eng.Pos(), ctxLen)
		}
		if res.Text != "AAA" {
			t.Fatalf("Text = %q, want \"AAA\"", res.Text)
		}

		// Calling DecodeLayersStep at pos == ctxLen must return an error.
		if _, err := eng.DecodeLayersStep('A'); err == nil {
			t.Fatalf("expected error calling DecodeLayersStep at pos == ctxLen")
		}

		if err := eng.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		tr.assertZeroLeaks(t)
	}
}

func TestENOSPCPhaseSwapAndStreamLMHead(t *testing.T) {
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

	// Encode embed[tok] = [float16(tok), 0] so we can trace token identity cleanly.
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
	// Three lm_head chunks with distinct vocab counts [90, 100, 70] -> distinct HWX surface sizes.
	writeUnaryChain(t, filepath.Join(modelDir, "lm0"), xDecBytes, SurfSpan(90, 1, 1))
	writeUnaryChain(t, filepath.Join(modelDir, "lm1"), xDecBytes, SurfSpan(100, 1, 1))
	writeUnaryChain(t, filepath.Join(modelDir, "lm2"), xDecBytes, SurfSpan(70, 1, 1))

	readHWX := func(sub string) []byte {
		b, err := os.ReadFile(filepath.Join(modelDir, sub, "stage0.hwx"))
		if err != nil {
			t.Fatalf("read %s/stage0.hwx: %v", sub, err)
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
		"version":          1,
		"arch":             "qwen2",
		"hidden_size":      D,
		"num_layers":       numLayers,
		"num_heads":        1,
		"num_kv_heads":     numKVHeads,
		"head_dim":         headDim,
		"vocab_size":       vocabSize,
		"ctx_len":          ctxLen,
		"prefill_len":      prefillLen,
		"rope_theta":       1000000.0,
		"mask_value":       -10000.0,
		"eos_token_ids":    []int32{256},
		"embed_path":       "embed.bin",
		"tokenizer_path":   "tokenizer.json",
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
	rowStride := SurfRow(headDim)

	type runCounters struct {
		sawKV        bool
		prefillCalls int
		lmOrder      []int
	}

	makeTransport := func(maxLoaded int, ctr *runCounters) *trackingMockTransport {
		tr := newTrackingMockTransport(nil)
		tr.maxLoadedPrograms = maxLoaded
		tr.hwxCompute = func(hwx []byte, inputs [][]byte) []byte {
			switch {
			case bytes.Equal(hwx, hwxDec):
				kSlot0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[1][0:]))
				if kSlot0 == 77.0 {
					ctr.sawKV = true
				}
				out := make([]byte, decTotalOut)
				// Each layer adds +0.5 -> 2 layers add +1.0 per decode token, producing a multi-step
				// sequence 'A' (65), 'B' (66), 'C' (67), 'D' (68), EOS (256).
				x0 := fp16.ToFloat32(binary.LittleEndian.Uint16(inputs[0][0:]))
				binary.LittleEndian.PutUint16(out[0:], fp16.FromFloat32(x0+0.5))
				return out
			case bytes.Equal(hwx, hwxPre):
				ctr.prefillCalls++
				out := make([]byte, preTotalOut)
				copy(out[:xPreBytes], inputs[0][:xPreBytes])
				binary.LittleEndian.PutUint16(out[preOutOffK+0*rowStride:], fp16.FromFloat32(77.0))
				return out
			case bytes.Equal(hwx, hwxFN):
				out := make([]byte, xDecBytes)
				copy(out, inputs[0][:xDecBytes])
				return out
			case bytes.Equal(hwx, hwxLM0), bytes.Equal(hwx, hwxLM1), bytes.Equal(hwx, hwxLM2):
				var chunkID, vStart, vCount int
				switch {
				case bytes.Equal(hwx, hwxLM0):
					chunkID, vStart, vCount = 0, 0, 90
				case bytes.Equal(hwx, hwxLM1):
					chunkID, vStart, vCount = 1, 90, 100
				default:
					chunkID, vStart, vCount = 2, 190, 70
				}
				ctr.lmOrder = append(ctr.lmOrder, chunkID)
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
				t.Fatalf("unexpected hwx len=%d", len(hwx))
				return nil
			}
		}
		return tr
	}

	// Subtest 1: Multi-chunk prefill (5 tokens = 2x2 prefill + 1 tail decode) + >= 5 ComputeLogits
	// calls (full forward -> reverse -> forward ping-pong cycle) + Reset() + second prompt generation!
	t.Run("multi_chunk_ping_pong_and_reset", func(t *testing.T) {
		prompt1 := []int32{64, 64, 64, 64, 64} // 2 prefill steps (4 tok) + 1 tail decode -> 'A','B','C','D',EOS (5 ComputeLogits calls)
		prompt2 := []int32{65, 65, 65, 65, 65} // after Reset(): 2 prefill steps + 1 tail decode -> 'B','C','D',EOS (4 ComputeLogits calls)

		var ctrRef runCounters
		trRef := makeTransport(0, &ctrRef)
		engRef, err := OpenEngine(trRef, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine ref: %v", err)
		}
		resRef1, err := engRef.Generate(prompt1, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate ref #1: %v", err)
		}
		logitsRef1 := append([]float32(nil), engRef.LastLogits()...)
		engRef.Reset()
		ctrRef.sawKV = false
		resRef2, err := engRef.Generate(prompt2, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate ref #2: %v", err)
		}
		logitsRef2 := append([]float32(nil), engRef.LastLogits()...)
		if err := engRef.Close(); err != nil {
			t.Fatalf("Close ref: %v", err)
		}
		trRef.assertZeroLeaks(t)

		// Constrained run: max 4 simultaneously loaded programs (2 decode + 1 final_norm + 1 lm_head).
		var ctrCon runCounters
		trCon := makeTransport(4, &ctrCon)
		engCon, err := OpenEngine(trCon, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine constrained: %v", err)
		}
		if !engCon.phaseSwappedPrefill || !engCon.streamLMHead || engCon.maxResidentLMHead != 1 {
			t.Fatalf("expected phaseSwappedPrefill=true, streamLMHead=true, maxResidentLMHead=1; got %v, %v, %d",
				engCon.phaseSwappedPrefill, engCon.streamLMHead, engCon.maxResidentLMHead)
		}
		resCon1, err := engCon.Generate(prompt1, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate constrained #1: %v", err)
		}
		logitsCon1 := append([]float32(nil), engCon.LastLogits()...)
		if !ctrCon.sawKV {
			t.Fatalf("expected KV cache written during prefill #1 to survive into decode")
		}
		// Verify full forward -> reverse -> forward ping-pong cycle across the first 3 ComputeLogits calls.
		wantPingPongPrefix := []int{0, 1, 2, 2, 1, 0, 0, 1, 2}
		if len(ctrCon.lmOrder) < len(wantPingPongPrefix) || !reflect.DeepEqual(ctrCon.lmOrder[:len(wantPingPongPrefix)], wantPingPongPrefix) {
			t.Fatalf("lm_head ping-pong order prefix = %v, want %v", ctrCon.lmOrder, wantPingPongPrefix)
		}

		// Reset and run a second multi-chunk prompt.
		engCon.Reset()
		ctrCon.sawKV = false
		resCon2, err := engCon.Generate(prompt2, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
		if err != nil {
			t.Fatalf("Generate constrained #2: %v", err)
		}
		logitsCon2 := append([]float32(nil), engCon.LastLogits()...)
		if err := engCon.Close(); err != nil {
			t.Fatalf("Close constrained: %v", err)
		}
		trCon.assertZeroLeaks(t)

		if !ctrRef.sawKV || !ctrCon.sawKV {
			t.Fatalf("expected KV cache written during prefill #2 to survive into decode: ref=%v con=%v", ctrRef.sawKV, ctrCon.sawKV)
		}
		// 2 prompts * 2 prefill steps/prompt * 2 layers = 8 prefill chunk invocations.
		if ctrRef.prefillCalls != 8 || ctrCon.prefillCalls != 8 {
			t.Fatalf("expected 8 prefill chunk calls (multi-chunk across 2 prompts), got ref=%d con=%d", ctrRef.prefillCalls, ctrCon.prefillCalls)
		}
		if resRef1.Text != "ABCD" || resRef2.Text != "BCD" {
			t.Fatalf("unexpected reference texts: #1=%q #2=%q", resRef1.Text, resRef2.Text)
		}
		if !reflect.DeepEqual(resCon1.GeneratedTokens, resRef1.GeneratedTokens) || resCon1.Text != resRef1.Text || !reflect.DeepEqual(logitsCon1, logitsRef1) {
			t.Fatalf("prompt #1 constrained mismatch vs resident reference")
		}
		if !reflect.DeepEqual(resCon2.GeneratedTokens, resRef2.GeneratedTokens) || resCon2.Text != resRef2.Text || !reflect.DeepEqual(logitsCon2, logitsRef2) {
			t.Fatalf("prompt #2 constrained mismatch vs resident reference")
		}
	})

	// Subtest 2: Atomic rollback on mid-load failure in BOTH ensurePrefillPhase and ensureDecodePhase.
	t.Run("mid_load_rollback_prefill_and_decode", func(t *testing.T) {
		var ctr runCounters
		tr := makeTransport(4, &ctr)
		eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
		if err != nil {
			t.Fatalf("OpenEngine: %v", err)
		}

		// Inject failure on the 2nd prefill chunk load (ci == 1) inside ensurePrefillPhase.
		preLoadCount := 0
		tr.loadHook = func(_ int, hwx []byte) error {
			if bytes.Equal(hwx, hwxPre) {
				preLoadCount++
				if preLoadCount == 2 {
					return syscall.EIO
				}
			}
			return nil
		}
		if err := eng.ensurePrefillPhase(); err == nil {
			t.Fatalf("expected injected error on prefill_chunks[1]")
		}
		// Atomic rollback must have closed prefill_chunks[0] so ZERO FDs/mmaps remain open.
		if len(tr.loadedFDs) != 0 || len(tr.openFDs) != 0 || len(tr.activeMmaps) != 0 {
			t.Fatalf("ensurePrefillPhase leaked after mid-load failure: loaded=%d open=%d mmaps=%d",
				len(tr.loadedFDs), len(tr.openFDs), len(tr.activeMmaps))
		}
		if eng.prefillLoaded || eng.decodeLoaded {
			t.Fatalf("unexpected loaded flags after failed prefill load: prefill=%v decode=%v", eng.prefillLoaded, eng.decodeLoaded)
		}

		// Clear hook and retry ensurePrefillPhase -> must succeed cleanly!
		tr.loadHook = nil
		if err := eng.ensurePrefillPhase(); err != nil {
			t.Fatalf("retry ensurePrefillPhase after rollback: %v", err)
		}

		// Inject failure on the 2nd decode chunk load (ci == 1) inside ensureDecodePhase.
		decLoadCount := 0
		tr.loadHook = func(_ int, hwx []byte) error {
			if bytes.Equal(hwx, hwxDec) {
				decLoadCount++
				if decLoadCount == 2 {
					return syscall.EIO
				}
			}
			return nil
		}
		if err := eng.ensureDecodePhase(); err == nil {
			t.Fatalf("expected injected error on decode_chunks[1]")
		}
		// Atomic rollback must have closed decode_chunks[0] (and prefill was already unloaded) -> 0 open handles!
		if len(tr.loadedFDs) != 0 || len(tr.openFDs) != 0 || len(tr.activeMmaps) != 0 {
			t.Fatalf("ensureDecodePhase leaked after mid-load failure: loaded=%d open=%d mmaps=%d",
				len(tr.loadedFDs), len(tr.openFDs), len(tr.activeMmaps))
		}
		if eng.prefillLoaded || eng.decodeLoaded {
			t.Fatalf("unexpected loaded flags after failed decode load: prefill=%v decode=%v", eng.prefillLoaded, eng.decodeLoaded)
		}

		// Clear hook, retry ensureDecodePhase, run a prompt, and Close -> 0 leaks!
		tr.loadHook = nil
		if err := eng.ensureDecodePhase(); err != nil {
			t.Fatalf("retry ensureDecodePhase after rollback: %v", err)
		}
		if _, err := eng.Generate([]int32{64, 64, 64}, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil); err != nil {
			t.Fatalf("Generate after rollback recovery: %v", err)
		}
		if err := eng.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		tr.assertZeroLeaks(t)
	})

	// Subtest 3: Aperture exhaustion where even a single phase cannot fit (ENOSPC + 0 leaks).
	t.Run("aperture_exhaustion_single_phase", func(t *testing.T) {
		// Case 3a: cap=3 fits 2 decode + 1 final_norm, but cannot fit even lm_head_chunks[0].
		{
			var ctr runCounters
			tr := makeTransport(3, &ctr)
			if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, syscall.ENOSPC) {
				t.Fatalf("expected ENOSPC when lm_head_chunks[0] does not fit, got %v", err)
			}
			tr.assertZeroLeaks(t)
		}
		// Case 3b: cap=1 cannot even fit 2 decode chunks.
		{
			var ctr runCounters
			tr := makeTransport(1, &ctr)
			if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, syscall.ENOSPC) {
				t.Fatalf("expected ENOSPC when decode_chunks[1] does not fit, got %v", err)
			}
			tr.assertZeroLeaks(t)
		}
		// Case 3c: OpenEngine succeeds at cap=4, then runtime aperture shrinks to 1 so prefill alone (2 chunks) hits ENOSPC.
		{
			var ctr runCounters
			tr := makeTransport(4, &ctr)
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine: %v", err)
			}
			tr.maxLoadedPrograms = 1
			if _, err := eng.PrefillStep([]int32{64, 64}); !errors.Is(err, syscall.ENOSPC) {
				t.Fatalf("expected ENOSPC when prefill phase alone exceeds aperture, got %v", err)
			}
			if len(tr.loadedFDs) != 0 || len(tr.openFDs) != 0 || len(tr.activeMmaps) != 0 {
				t.Fatalf("PrefillStep ENOSPC left leaked handles: loaded=%d open=%d mmaps=%d",
					len(tr.loadedFDs), len(tr.openFDs), len(tr.activeMmaps))
			}
			if err := eng.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			tr.assertZeroLeaks(t)
		}
	})

	// Subtest 4: Non-ENOSPC errors must never be masked by ENOSPC fallback paths and must leak 0 handles.
	t.Run("non_enospc_passthrough", func(t *testing.T) {
		// Case 4a: non-ENOSPC error on prefill_chunks[1] during lazy ensurePrefillPhase propagates directly.
		{
			var ctr runCounters
			tr := makeTransport(0, &ctr)
			preLoads := 0
			tr.loadHook = func(_ int, hwx []byte) error {
				if bytes.Equal(hwx, hwxPre) {
					preLoads++
					if preLoads == 2 {
						return syscall.EIO
					}
				}
				return nil
			}
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine with lazy prefill: %v", err)
			}
			if preLoads != 0 {
				t.Fatalf("expected 0 eager prefill loads during OpenEngine, got %d", preLoads)
			}
			if err := eng.ensurePrefillPhase(); !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO from prefill_chunks[1] not masked as ENOSPC, got %v", err)
			}
			if err := eng.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			tr.assertZeroLeaks(t)
		}
		// Case 4b: non-ENOSPC error on lm_head_chunks[1] during OpenEngine propagates directly.
		{
			var ctr runCounters
			tr := makeTransport(0, &ctr)
			tr.loadHook = func(_ int, hwx []byte) error {
				if bytes.Equal(hwx, hwxLM1) {
					return syscall.EIO
				}
				return nil
			}
			if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, syscall.EIO) {
				t.Fatalf("expected EIO from lm_head_chunks[1] not masked as ENOSPC, got %v", err)
			}
			tr.assertZeroLeaks(t)
		}
		// Case 4c: missing prefill chain file (ENOENT) fails cleanly with 0 leaks.
		{
			badModelDir := t.TempDir()
			buildByteLevelTokenizerFile(t, filepath.Join(badModelDir, "tokenizer.json"))
			if err := os.WriteFile(filepath.Join(badModelDir, "embed.bin"), fp16.EncodeLE(embedVals), 0o600); err != nil {
				t.Fatalf("write embed.bin: %v", err)
			}
			writeLayerChunkChain(t, filepath.Join(badModelDir, "dec0"), xDecBytes, ropeDecBytes, maskDecBytes, kvDecCacheBytes, kvDecNewBytes)
			writeUnaryChain(t, filepath.Join(badModelDir, "lm0"), xDecBytes, SurfSpan(vocabSize, 1, 1))
			badRaw, _ := json.Marshal(map[string]any{
				"version":        1,
				"arch":           "qwen2",
				"hidden_size":    D,
				"num_layers":     1,
				"num_heads":      1,
				"num_kv_heads":   numKVHeads,
				"head_dim":       headDim,
				"vocab_size":     vocabSize,
				"ctx_len":        ctxLen,
				"prefill_len":    prefillLen,
				"rope_theta":     1000000.0,
				"eos_token_ids":  []int32{256},
				"embed_path":     "embed.bin",
				"tokenizer_path": "tokenizer.json",
				"decode_chunks": []any{
					map[string]any{"chain": "dec0/chain.json", "layer_start": 0, "layer_count": 1},
				},
				"prefill_chunks": []any{
					map[string]any{"chain": "missing_pre0/chain.json", "layer_start": 0, "layer_count": 1},
				},
				"lm_head_chunks": []any{
					map[string]any{"chain": "lm0/chain.json", "vocab_start": 0, "vocab_count": vocabSize},
				},
			})
			if err := os.WriteFile(filepath.Join(badModelDir, "model.json"), badRaw, 0o600); err != nil {
				t.Fatalf("write model.json: %v", err)
			}
			var ctr runCounters
			tr := makeTransport(0, &ctr)
			if _, err := OpenEngine(tr, badModelDir, EngineOptions{InPlace: true}); !errors.Is(err, os.ErrNotExist) {
				t.Fatalf("expected ENOENT for missing prefill chain, got %v", err)
			}
			tr.assertZeroLeaks(t)
		}
	})

	// Subtest 5: ENOMEM on LOAD (host RAM pressure on 16 GB machines) triggers lazy
	// phase-swapped prefill, streamDecode, and/or streamLMHead with 0 leaked handles,
	// while persistent ENOMEM that cannot fit even after all evictions surfaces as ENOMEM.
	t.Run("enomem_falls_back_to_phase_swapped_prefill", func(t *testing.T) {
		prompt := []int32{64, 64, 64, 64, 64}
		assertNoPrefillResident := func(t *testing.T, tr *trackingMockTransport) {
			t.Helper()
			for fd, hwx := range tr.fdToHWX {
				if bytes.Equal(hwx, hwxPre) {
					t.Fatalf("prefill program still loaded on fd %d after ENOMEM fallback", fd)
				}
			}
		}
		// failOnce returns a loadHook that fails the nth LOAD of want with ENOMEM, once.
		failOnce := func(want []byte, nth int) func(int, []byte) error {
			seen := 0
			return func(_ int, hwx []byte) error {
				if bytes.Equal(hwx, want) {
					seen++
					if seen == nth {
						return syscall.ENOMEM
					}
				}
				return nil
			}
		}
		cases := []struct {
			name             string
			hook             func(int, []byte) error
			wantOpenSwap     bool
			wantOpenStreamLM bool
			wantOpenStreamDC bool
		}{
			// Prefill is lazy: OpenEngine loads only decode+final_norm+lm_head, then
			// PrefillStep hits ENOMEM on prefill_chunks[1] and switches to phase-swapped prefill.
			{"lazy_prefill_chunk_1", failOnce(hwxPre, 2), false, false, false},
			// final_norm_chain hits ENOMEM once during OpenEngine -> enters streamDecode + phase-swapped prefill.
			{"final_norm_enomem_enters_stream_decode", failOnce(hwxFN, 1), true, false, true},
			// lm_head_chunks[1] hits ENOMEM once during OpenEngine -> enters streamLMHead + phase-swapped prefill.
			{"lm_head_1_enomem_enters_stream_lm_head", failOnce(hwxLM1, 1), true, true, false},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				var ctr runCounters
				tr := makeTransport(0, &ctr)
				tr.loadHook = tc.hook
				eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
				if err != nil {
					t.Fatalf("OpenEngine after ENOMEM: %v", err)
				}
				if eng.phaseSwappedPrefill != tc.wantOpenSwap || eng.prefillLoaded || eng.streamLMHead != tc.wantOpenStreamLM || eng.streamDecode != tc.wantOpenStreamDC {
					t.Fatalf("after OpenEngine: got phaseSwappedPrefill=%v prefillLoaded=%v streamLMHead=%v streamDecode=%v; want %v, false, %v, %v",
						eng.phaseSwappedPrefill, eng.prefillLoaded, eng.streamLMHead, eng.streamDecode,
						tc.wantOpenSwap, tc.wantOpenStreamLM, tc.wantOpenStreamDC)
				}
				assertNoPrefillResident(t, tr)
				res, err := eng.Generate(prompt, GenerateConfig{MaxTokens: 8, Sample: SampleParams{Temp: 0}}, nil)
				if err != nil {
					t.Fatalf("Generate after ENOMEM fallback: %v", err)
				}
				if !eng.phaseSwappedPrefill || eng.prefillLoaded {
					t.Fatalf("after Generate: expected phaseSwappedPrefill=true prefillLoaded=false; got %v, %v",
						eng.phaseSwappedPrefill, eng.prefillLoaded)
				}
				assertNoPrefillResident(t, tr)
				if res.Text != "ABCD" || !ctr.sawKV || ctr.prefillCalls != 4 {
					t.Fatalf("phase-swapped run mismatch: text=%q sawKV=%v prefillCalls=%d", res.Text, ctr.sawKV, ctr.prefillCalls)
				}
				if err := eng.Close(); err != nil {
					t.Fatalf("Close: %v", err)
				}
				tr.assertZeroLeaks(t)
			})
		}

		// ENOMEM that persists after all evictions surfaces as ENOMEM with 0 leaks.
		t.Run("persistent_enomem_propagates", func(t *testing.T) {
			var ctr runCounters
			tr := makeTransport(0, &ctr)
			tr.loadHook = func(_ int, hwx []byte) error {
				if bytes.Equal(hwx, hwxFN) {
					return syscall.ENOMEM
				}
				return nil
			}
			if _, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true}); !errors.Is(err, syscall.ENOMEM) {
				t.Fatalf("expected ENOMEM when final_norm_chain never fits, got %v", err)
			}
			tr.assertZeroLeaks(t)
		})

		// Persistent ENOMEM on lm_head_chunks[1] (ci > 0) enters streamLMHead at OpenEngine,
		// then during Generate exhausts lm_head and streamDecode evictions before propagating
		// ENOMEM (not ENOSPC) cleanly with 0 leaks.
		t.Run("persistent_enomem_on_lm_head_1_propagates_after_stream_fallback", func(t *testing.T) {
			var ctr runCounters
			tr := makeTransport(0, &ctr)
			lm1Loads := 0
			tr.loadHook = func(_ int, hwx []byte) error {
				if bytes.Equal(hwx, hwxLM1) {
					lm1Loads++
					return syscall.ENOMEM
				}
				return nil
			}
			eng, err := OpenEngine(tr, modelDir, EngineOptions{InPlace: true})
			if err != nil {
				t.Fatalf("OpenEngine should enter streamLMHead on lm_head_chunks[1] LOAD ENOMEM: %v", err)
			}
			if !eng.streamLMHead || !eng.phaseSwappedPrefill {
				t.Fatalf("expected streamLMHead=true phaseSwappedPrefill=true, got %v, %v",
					eng.streamLMHead, eng.phaseSwappedPrefill)
			}
			if lm1Loads != 1 {
				t.Fatalf("expected 1 lm_head_chunks[1] LOAD attempt during OpenEngine, got %d", lm1Loads)
			}
			_, err = eng.Generate(prompt, GenerateConfig{MaxTokens: 4, Sample: SampleParams{Temp: 0}}, nil)
			if !errors.Is(err, syscall.ENOMEM) || errors.Is(err, syscall.ENOSPC) {
				t.Fatalf("expected ENOMEM (not ENOSPC) when lm_head_chunks[1] never fits, got %v", err)
			}
			if !eng.streamDecode {
				t.Fatalf("expected persistent lm_head_chunks[1] LOAD ENOMEM to also attempt streamDecode fallback before failing")
			}
			if lm1Loads <= 2 {
				t.Fatalf("expected multiple lm_head_chunks[1] retry attempts across lm_head + streamDecode evictions, got %d", lm1Loads)
			}
			if err := eng.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			tr.assertZeroLeaks(t)
		})
	})
}
