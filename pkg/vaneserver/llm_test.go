package vaneserver

import (
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"io"
	"math"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

// sampleLlmMetaJSON builds a valid server_meta.json payload (the shape
// emitted by scripts/export_llm_decoder.py) for the given geometry.
func sampleLlmMetaJSON(t *testing.T, maxSlots, topK, vocabSize, ctxLen, maxPrefillTokens, prefillLen int) []byte {
	t.Helper()
	lay, err := CanonicalLlmShmLayout(maxSlots, topK)
	if err != nil {
		t.Fatalf("CanonicalLlmShmLayout(%d, %d): %v", maxSlots, topK, err)
	}
	m := LlmServerMeta{
		Version:          1,
		Format:           "vaneserver-llm",
		Arch:             "qwen2",
		ElfPath:          "model.elf",
		BundlePath:       "model.bundle",
		TokenizerPath:    "tokenizer.json",
		ElfBytes:         123456,
		BundleBytes:      16384,
		NumProgs:         3,
		HiddenSize:       128,
		NumLayers:        2,
		NumHeads:         4,
		NumKVHeads:       2,
		HeadDim:          32,
		VocabSize:        vocabSize,
		CtxLen:           ctxLen,
		PrefillLen:       prefillLen,
		MaxSlots:         maxSlots,
		TopK:             topK,
		MaxPrefillTokens: maxPrefillTokens,
		RopeTheta:        10000,
		MaskValue:        -65504,
		MaskFP16:         0xfc00, // -inf is a valid non-NaN mask word
		BosTokenID:       -1,
		EosTokenIDs:      []int{2, 151643 % vocabSize},
		ShmSlotLayout:    lay,
		ChatTemplate:     "chatml",
	}
	data, err := json.Marshal(m)
	if err != nil {
		t.Fatalf("marshal sample llm meta: %v", err)
	}
	return data
}

func mustParseLlmMeta(t *testing.T, data []byte) LlmServerMeta {
	t.Helper()
	m, err := ParseLlmMeta(data)
	if err != nil {
		t.Fatalf("ParseLlmMeta: %v", err)
	}
	return m
}

func mustMockLlmClient(t *testing.T, m LlmServerMeta) *LlmClient {
	t.Helper()
	c, err := NewMockLlmClient(m)
	if err != nil {
		t.Fatalf("NewMockLlmClient: %v", err)
	}
	return c
}

func mutateLlmMetaJSON(t *testing.T, data []byte, fn func(m map[string]any)) []byte {
	t.Helper()
	var m map[string]any
	if err := json.Unmarshal(data, &m); err != nil {
		t.Fatalf("unmarshal meta for mutation: %v", err)
	}
	fn(m)
	out, err := json.Marshal(m)
	if err != nil {
		t.Fatalf("marshal mutated meta: %v", err)
	}
	return out
}

func TestParseLlmMetaValid(t *testing.T) {
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 4, 8, 32000, 128, 32, 32))
	if m.Version != 1 || m.Format != "vaneserver-llm" || m.MaxSlots != 4 || m.TopK != 8 {
		t.Fatalf("unexpected meta: %+v", m)
	}
	if m.ShmSlotLayout.TopK != 8 || m.ShmSlotLayout.TotalSize%PageSize16K != 0 {
		t.Fatalf("unexpected layout: %+v", m.ShmSlotLayout)
	}
	if m.ShmSlotLayout.InBytes != 64 || m.ShmSlotLayout.OutOffset != 64 {
		t.Fatalf("layout windows wrong: %+v", m.ShmSlotLayout)
	}
	if !m.IsEos(2) || m.IsEos(1) {
		t.Fatalf("IsEos wrong for %+v", m.EosTokenIDs)
	}
	// Prefill-disabled geometry (prefill_len == 0) with valid max_prefill_tokens >= 1 is valid.
	mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 1, 0))
}

func TestParseLlmMetaInvalid(t *testing.T) {
	base := sampleLlmMetaJSON(t, 4, 8, 32000, 128, 32, 32)
	cases := []struct {
		name string
		fn   func(m map[string]any)
	}{
		{"bad version", func(m map[string]any) { m["version"] = 2 }},
		{"zero version", func(m map[string]any) { m["version"] = 0 }},
		{"bad format", func(m map[string]any) { m["format"] = "vaneserver" }},
		{"max_slots < 2", func(m map[string]any) { m["max_slots"] = 1 }},
		{"top_k zero", func(m map[string]any) { m["top_k"] = 0 }},
		{"top_k > vocab", func(m map[string]any) { m["top_k"] = 32001 }},
		{"max_prefill_tokens zero", func(m map[string]any) { m["prefill_len"] = 0; m["max_prefill_tokens"] = 0 }},
		{"max_prefill_tokens > ctx", func(m map[string]any) { m["max_prefill_tokens"] = 129 }},
		{"max_prefill_tokens < prefill_len", func(m map[string]any) { m["max_prefill_tokens"] = 16 }},
		{"prefill_len >= ctx", func(m map[string]any) { m["prefill_len"] = 128 }},
		{"prefill_len == 1", func(m map[string]any) { m["prefill_len"] = 1 }},
		{"bundle unaligned", func(m map[string]any) { m["bundle_bytes"] = 1000 }},
		{"bundle zero", func(m map[string]any) { m["bundle_bytes"] = 0 }},
		{"head_dim odd", func(m map[string]any) { m["head_dim"] = 31 }},
		{"mask_fp16 NaN", func(m map[string]any) { m["mask_fp16"] = 0x7e00 }},
		{"mask_fp16 -0.0", func(m map[string]any) { m["mask_fp16"] = 0x8000 }},
		{"bos out of range", func(m map[string]any) { m["bos_token_id"] = 32000 }},
		{"eos empty", func(m map[string]any) { m["eos_token_ids"] = []any{} }},
		{"eos out of range", func(m map[string]any) { m["eos_token_ids"] = []any{32000} }},
		{"elf_path absolute", func(m map[string]any) { m["elf_path"] = "/tmp/model.elf" }},
		{"elf_path traversal", func(m map[string]any) { m["elf_path"] = "../model.elf" }},
		{"bundle_path traversal", func(m map[string]any) { m["bundle_path"] = "../model.bundle" }},
		{"tokenizer_path empty", func(m map[string]any) { m["tokenizer_path"] = "" }},
		{"tokenizer_path absolute", func(m map[string]any) { m["tokenizer_path"] = "/abs/tok.json" }},
		{"tokenizer_path traversal", func(m map[string]any) { m["tokenizer_path"] = "../../etc/passwd" }},
		{"tokenizer_path nul", func(m map[string]any) { m["tokenizer_path"] = "tok\x00.json" }},
		{"layout out_bytes tampered", func(m map[string]any) {
			lay := m["shm_slot_layout"].(map[string]any)
			lay["out_bytes"] = 999
		}},
		{"layout num_slots tampered", func(m map[string]any) {
			lay := m["shm_slot_layout"].(map[string]any)
			lay["num_slots"] = 3
		}},
		{"layout missing field", func(m map[string]any) {
			lay := m["shm_slot_layout"].(map[string]any)
			delete(lay, "total_size")
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseLlmMeta(mutateLlmMetaJSON(t, base, tc.fn)); err == nil {
				t.Fatalf("expected ParseLlmMeta error for %s", tc.name)
			}
		})
	}
	// Missing top-level required field.
	if _, err := ParseLlmMeta(mutateLlmMetaJSON(t, base, func(m map[string]any) { delete(m, "top_k") })); err == nil {
		t.Fatal("expected error for missing top_k")
	}
	if _, err := ParseLlmMeta(mutateLlmMetaJSON(t, base, func(m map[string]any) { delete(m, "shm_slot_layout") })); err == nil {
		t.Fatal("expected error for missing shm_slot_layout")
	}
	if _, err := ParseLlmMeta([]byte("{not json")); err == nil {
		t.Fatal("expected error for malformed JSON")
	}
}

func TestCanonicalLlmShmLayout(t *testing.T) {
	lay, err := CanonicalLlmShmLayout(2, 1)
	if err != nil {
		t.Fatal(err)
	}
	// outBytes = alignUp64(16 + 8) = 64; slotStride = 64 + 64 = 128;
	// total = alignUp16K(2 * 128) = 16384.
	if lay.OutBytes != 64 || lay.SlotStride != 128 || lay.TotalSize != 16384 || lay.InBytes != 64 || lay.OutOffset != 64 {
		t.Fatalf("unexpected layout: %+v", lay)
	}
	lay, err = CanonicalLlmShmLayout(4, 64)
	if err != nil {
		t.Fatal(err)
	}
	// outBytes = alignUp64(16 + 512) = 576; stride = 640; total = alignUp16K(2560) = 16384.
	if lay.OutBytes != 576 || lay.SlotStride != 640 || lay.TotalSize != 16384 {
		t.Fatalf("unexpected layout: %+v", lay)
	}
	if _, err := CanonicalLlmShmLayout(1, 8); err == nil {
		t.Fatal("expected error for maxSlots < 2")
	}
	if _, err := CanonicalLlmShmLayout(2, 0); err == nil {
		t.Fatal("expected error for topK < 1")
	}
	if _, err := CanonicalLlmShmLayout(2, math.MaxInt/2); err == nil {
		t.Fatal("expected overflow error for huge topK")
	}
}

func TestLoadLlmMetaFile(t *testing.T) {
	path := filepath.Join(t.TempDir(), "server_meta.json")
	if err := os.WriteFile(path, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0), 0o600); err != nil {
		t.Fatal(err)
	}
	m, err := LoadLlmMeta(path)
	if err != nil {
		t.Fatalf("LoadLlmMeta: %v", err)
	}
	if m.TopK != 4 || m.ShmSlotLayout.TopK != 4 {
		t.Fatalf("unexpected meta: %+v", m)
	}
	if _, err := LoadLlmMeta(filepath.Join(t.TempDir(), "missing.json")); err == nil {
		t.Fatal("expected error for missing file")
	}
}

func TestEncodePrefillChunkBytes(t *testing.T) {
	got := EncodePrefillChunk(0x1122334455667788, 3, 10, []uint32{5, 6, 7})
	want := make([]byte, 0, 40)
	var hdr [HeaderSize]byte
	binary.LittleEndian.PutUint32(hdr[0:4], TagPrefillChunk)
	binary.LittleEndian.PutUint64(hdr[8:16], 0x1122334455667788)
	want = append(want, hdr[:]...)
	for _, v := range []uint32{3, 10, 3, 5, 6, 7} {
		var b [4]byte
		binary.LittleEndian.PutUint32(b[:], v)
		want = append(want, b[:]...)
	}
	if string(got) != string(want) {
		t.Fatalf("EncodePrefillChunk mismatch:\n got %x\nwant %x", got, want)
	}
}

func TestEncodeDecodeBatchBytes(t *testing.T) {
	items := []DecodeItem{
		{SlotID: 1, Pos: 2, TokenID: 9, Flags: 0},
		{SlotID: 0, Pos: 5, TokenID: 42, Flags: DecodeFlagNoLogits},
	}
	got := EncodeDecodeBatch(77, 0xdeadbeefcafebabe, items)
	if len(got) != LlmDecodeBatchFixedBytes+2*LlmDecodeBatchItemBytes {
		t.Fatalf("len = %d", len(got))
	}
	if hdr := DecodeHeader([HeaderSize]byte(got[:HeaderSize])); hdr.Tag != TagDecodeBatch || hdr.Flags != 0 || hdr.ReqID != 77 {
		t.Fatalf("bad header: %+v", hdr)
	}
	if n := binary.LittleEndian.Uint32(got[16:20]); n != 2 {
		t.Fatalf("count = %d", n)
	}
	if r := binary.LittleEndian.Uint32(got[20:24]); r != 0 {
		t.Fatalf("reserved = %d", r)
	}
	if seed := binary.LittleEndian.Uint64(got[24:32]); seed != 0xdeadbeefcafebabe {
		t.Fatalf("seed = %#x", seed)
	}
	for i, it := range items {
		off := LlmDecodeBatchFixedBytes + LlmDecodeBatchItemBytes*i
		fields := []uint32{binary.LittleEndian.Uint32(got[off:]), binary.LittleEndian.Uint32(got[off+4:]), binary.LittleEndian.Uint32(got[off+8:]), binary.LittleEndian.Uint32(got[off+12:])}
		if fields[0] != it.SlotID || fields[1] != it.Pos || fields[2] != it.TokenID || fields[3] != it.Flags {
			t.Fatalf("item %d fields %v, want %+v", i, fields, it)
		}
	}
}

func TestEncodeFreeSlotAndResponses(t *testing.T) {
	pkt := EncodeFreeSlot(9, 2)
	if binary.LittleEndian.Uint32(pkt[0:4]) != TagFreeSlot || binary.LittleEndian.Uint64(pkt[8:16]) != 9 || binary.LittleEndian.Uint32(pkt[16:20]) != 2 {
		t.Fatalf("bad free slot packet: %x", pkt)
	}
	resp := EncodePrefillOK(11, 3, 40)
	if hdr := DecodeHeader([HeaderSize]byte(resp[:HeaderSize])); hdr.Tag != TagPrefillOK || hdr.ReqID != 11 {
		t.Fatalf("bad prefill-ok header: %+v", hdr)
	}
	if binary.LittleEndian.Uint32(resp[16:20]) != 3 || binary.LittleEndian.Uint32(resp[20:24]) != 40 {
		t.Fatalf("bad prefill-ok payload: %x", resp)
	}
	toks := EncodeDecodeTokens(12, []uint32{TokenInvalid, 7})
	if hdr := DecodeHeader([HeaderSize]byte(toks[:HeaderSize])); hdr.Tag != TagDecodeTokens {
		t.Fatalf("bad decode-tokens header: %+v", hdr)
	}
	if binary.LittleEndian.Uint32(toks[16:20]) != 2 || binary.LittleEndian.Uint32(toks[20:24]) != TokenInvalid || binary.LittleEndian.Uint32(toks[24:28]) != 7 {
		t.Fatalf("bad decode-tokens payload: %x", toks)
	}
	freeOK := EncodeFreeOK(13, 1)
	if binary.LittleEndian.Uint32(freeOK[0:4]) != TagFreeOK || binary.LittleEndian.Uint32(freeOK[16:20]) != 1 {
		t.Fatalf("bad free-ok packet: %x", freeOK)
	}
	errPkt := encodeErrResponse(14, ErrBadPos)
	if hdr := DecodeHeader([HeaderSize]byte(errPkt[:HeaderSize])); hdr.Tag != TagErr || hdr.ReqID != 14 {
		t.Fatalf("bad err header: %+v", hdr)
	}
	if binary.LittleEndian.Uint32(errPkt[16:20]) != ErrBadPos {
		t.Fatalf("bad err payload: %x", errPkt)
	}
	// Header-only bad-tag packet yields exactly 16 bytes.
	bad := EncodeBadTag(PacketHeader{Tag: 0x99, ReqID: 15})
	if len(bad) != HeaderSize || bad[0] != 0x99 {
		t.Fatalf("bad bad-tag packet: %x", bad)
	}
}

func TestEncodeDecodeSlotTopKRoundTrip(t *testing.T) {
	lay, err := CanonicalLlmShmLayout(2, 4)
	if err != nil {
		t.Fatal(err)
	}
	lay.TopK = 4
	shm := make([]byte, lay.TotalSize)
	entries := []TopKEntry{
		{TokenID: 10, LogitFP16: 0x3c00},
		{TokenID: 11, LogitFP16: 0x3800},
		{TokenID: 12, LogitFP16: 0x3400},
		{TokenID: 13, LogitFP16: 0x3000},
	}
	win := EncodeSlotTopKBytes(4, entries, false, 0, 0)
	if len(win) != lay.OutBytes {
		t.Fatalf("window len %d != outBytes %d", len(win), lay.OutBytes)
	}
	if binary.LittleEndian.Uint32(win[0:4]) != LlmStatusOK || binary.LittleEndian.Uint32(win[4:8]) != 4 {
		t.Fatalf("bad OK header: %x", win[:16])
	}
	copy(shm[1*lay.SlotStride+lay.OutOffset:], win)
	res, err := DecodeSlotTopK(shm, lay, 1)
	if err != nil {
		t.Fatalf("DecodeSlotTopK: %v", err)
	}
	if res.Status != LlmStatusOK || res.TopKCount != 4 || res.Token != 10 || len(res.Entries) != 4 || res.Entries[3].LogitFP16 != 0x3000 {
		t.Fatalf("unexpected result: %+v", res)
	}
	// NaN-reset window.
	nanWin := EncodeSlotTopKBytes(4, nil, true, LlmFaultStageLMHead, 42)
	if binary.LittleEndian.Uint32(nanWin[0:4]) != LlmStatusNaNReset || binary.LittleEndian.Uint32(nanWin[4:8]) != 0 ||
		binary.LittleEndian.Uint32(nanWin[8:12]) != LlmFaultStageLMHead || binary.LittleEndian.Uint32(nanWin[12:16]) != 42 {
		t.Fatalf("bad NaN header: %x", nanWin[:16])
	}
	copy(shm[0*lay.SlotStride+lay.OutOffset:], nanWin)
	res, err = DecodeSlotTopK(shm, lay, 0)
	if err != nil {
		t.Fatalf("DecodeSlotTopK NaN: %v", err)
	}
	if !res.NaNDetected || res.Token != TokenInvalid || len(res.Entries) != 0 {
		t.Fatalf("unexpected NaN result: %+v", res)
	}
	// Bad status and bad pad are protocol errors.
	bad := make([]byte, lay.TotalSize)
	copy(bad[lay.OutOffset:], win)
	binary.LittleEndian.PutUint32(bad[lay.OutOffset:lay.OutOffset+4], 7)
	if _, err := DecodeSlotTopK(bad, lay, 0); err == nil {
		t.Fatal("expected error for unknown status")
	}
	copy(bad[lay.OutOffset:], win)
	binary.LittleEndian.PutUint16(bad[lay.OutOffset+LlmShmHeaderBytes+6:], 1)
	if _, err := DecodeSlotTopK(bad, lay, 0); err == nil {
		t.Fatal("expected error for non-zero pad")
	}
	if _, err := DecodeSlotTopK(shm, lay, 2); !errors.Is(err, ErrInvalidSlot) {
		t.Fatalf("expected ErrInvalidSlot, got %v", err)
	}
}

func TestFP16ToFloat32(t *testing.T) {
	cases := []struct {
		bits uint16
		want float32
	}{
		{0x0000, 0},
		{0x8000, float32(math.Copysign(0, -1))},
		{0x3c00, 1},
		{0xbc00, -1},
		{0x3800, 0.5},
		{0x0400, 1.0 / 16384},                    // min normal 2^-14
		{0x0001, float32(math.Ldexp(1, -24))},    // min subnormal
		{0x03ff, float32(math.Ldexp(1023, -24))}, // max subnormal
		{0x7c00, float32(math.Inf(1))},
		{0xfc00, float32(math.Inf(-1))},
		{0x7bff, 65504},
	}
	for _, tc := range cases {
		if got := FP16ToFloat32(tc.bits); got != tc.want {
			t.Errorf("FP16ToFloat32(0x%04x) = %v, want %v", tc.bits, got, tc.want)
		}
		if got := FP16ToFloat64(tc.bits); float32(got) != tc.want {
			t.Errorf("FP16ToFloat64(0x%04x) = %v, want %v", tc.bits, got, tc.want)
		}
	}
	for _, nan := range []uint16{0x7e00, 0x7c01, 0xfe00} {
		if !IsFP16NaN(nan) || !math.IsNaN(float64(FP16ToFloat32(nan))) {
			t.Errorf("0x%04x should be NaN", nan)
		}
	}
	if IsFP16NaN(0x7c00) || IsFP16NaN(0x3c00) {
		t.Fatal("inf/normal misclassified as NaN")
	}
	// -0.0 conversion must preserve the sign bit.
	if math.Signbit(float64(FP16ToFloat32(0x8000))) != true || math.Signbit(float64(FP16ToFloat32(0x0000))) {
		t.Fatal("-0.0 sign bit lost")
	}
	if CanonicalizeNegZeroFP16(0x8000) != 0 || CanonicalizeNegZeroFP16(0x3c00) != 0x3c00 {
		t.Fatal("CanonicalizeNegZeroFP16 wrong")
	}
}

func TestGreedy(t *testing.T) {
	entries := []TopKEntry{
		{TokenID: 9, LogitFP16: 0x3c00},
		{TokenID: 4, LogitFP16: 0x3c00}, // tie: lowest token wins
		{TokenID: 2, LogitFP16: 0x3800},
	}
	if tok, err := Greedy(entries); err != nil || tok != 4 {
		t.Fatalf("Greedy tie = (%d, %v), want (4, nil)", tok, err)
	}
	// NaN entries are skipped even with a maximal bit pattern.
	entries = append(entries, TopKEntry{TokenID: 1, LogitFP16: 0x7e00})
	if tok, err := Greedy(entries); err != nil || tok != 4 {
		t.Fatalf("Greedy with NaN = (%d, %v), want (4, nil)", tok, err)
	}
	if _, err := Greedy(nil); !errors.Is(err, ErrNoValidEntries) {
		t.Fatalf("Greedy(nil) err = %v", err)
	}
	if _, err := Greedy([]TopKEntry{{TokenID: 1, LogitFP16: 0x7e00}}); !errors.Is(err, ErrNoValidEntries) {
		t.Fatalf("Greedy all-NaN err = %v", err)
	}
}

func TestSample(t *testing.T) {
	entries := []TopKEntry{
		{TokenID: 10, LogitFP16: 0x3c00}, // 1.0
		{TokenID: 20, LogitFP16: 0x0000}, // 0.0
		{TokenID: 30, LogitFP16: 0x0000}, // 0.0
	}
	// Greedy via Temperature <= 0.
	if tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 0, Seed: 1}); err != nil || tok != 10 {
		t.Fatalf("Sample temp 0 = (%d, %v)", tok, err)
	}
	// TopP 0.5: top probability (e^1 / (e^1 + 2) ~ 0.576) already
	// covers the nucleus, so only token 10 is ever drawn.
	for seed := uint64(0); seed < 8; seed++ {
		if tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, TopP: 0.5, Seed: seed}); err != nil || tok != 10 {
			t.Fatalf("Sample TopP 0.5 seed %d = (%d, %v)", seed, tok, err)
		}
	}
	// MinP 0.5: only the max-probability entry survives.
	for seed := uint64(0); seed < 8; seed++ {
		if tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, MinP: 0.5, Seed: seed}); err != nil || tok != 10 {
			t.Fatalf("Sample MinP 0.5 seed %d = (%d, %v)", seed, tok, err)
		}
	}
	// Seed determinism: identical calls agree, and an explicit rng
	// with the same seed agrees with SampleWithSeed.
	cfg := SampleConfig{Temperature: 1, Seed: 42}
	a, err := SampleWithSeed(entries, cfg)
	if err != nil {
		t.Fatal(err)
	}
	if b, _ := SampleWithSeed(entries, cfg); b != a {
		t.Fatalf("seed determinism: %d != %d", a, b)
	}
	if b, _ := Sample(entries, cfg, rand.New(rand.NewPCG(42, 42^0x9e3779b97f4a7c15))); b != a {
		t.Fatalf("explicit rng determinism: %d != %d", a, b)
	}
	// All-NaN rejection and invalid configs.
	if _, err := SampleWithSeed([]TopKEntry{{TokenID: 1, LogitFP16: 0x7e00}}, SampleConfig{Temperature: 1}); !errors.Is(err, ErrNoValidEntries) {
		t.Fatalf("all-NaN Sample err = %v", err)
	}
	if _, err := SampleWithSeed(entries, SampleConfig{Temperature: math.NaN()}); err == nil {
		t.Fatal("expected error for NaN temperature")
	}
	if _, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, TopP: 1.5}); err == nil {
		t.Fatal("expected error for TopP > 1")
	}
	if _, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, MinP: -0.1}); err == nil {
		t.Fatal("expected error for MinP < 0")
	}
}

func TestSampleFull64BitSeedAndOrderIndependence(t *testing.T) {
	// Uniform 1000-entry distribution so distinct seeds produce distinct draws
	// (under legacy math/rand, Seed=0 and Seed=2147483647 collided modulo 2^31-1).
	uniform := make([]TopKEntry, 1000)
	for i := range uniform {
		uniform[i] = TopKEntry{TokenID: uint32(i + 1), LogitFP16: 0x3c00}
	}
	tok0, err := SampleWithSeed(uniform, SampleConfig{Temperature: 1, Seed: 0})
	if err != nil {
		t.Fatalf("Seed=0: %v", err)
	}
	tokMod, err := SampleWithSeed(uniform, SampleConfig{Temperature: 1, Seed: (1 << 31) - 1})
	if err != nil {
		t.Fatalf("Seed=2^31-1: %v", err)
	}
	if tok0 == tokMod {
		t.Fatalf("Seed=0 and Seed=2147483647 collided on token %d", tok0)
	}
	// High-bit seeds (differing only above bit 31) must also produce distinct streams.
	tokLow, err := SampleWithSeed(uniform, SampleConfig{Temperature: 1, Seed: 1})
	if err != nil {
		t.Fatalf("Seed=1: %v", err)
	}
	tokHigh, err := SampleWithSeed(uniform, SampleConfig{Temperature: 1, Seed: 1 | (1 << 40)})
	if err != nil {
		t.Fatalf("Seed=1|(1<<40): %v", err)
	}
	if tokLow == tokHigh {
		t.Fatalf("Seed=1 and Seed=1|(1<<40) collided on token %d", tokLow)
	}

	// Order independence: unsorted / permuted inputs must produce identical tokens
	// for TopP == 0, TopP == 1.0, and TopP < 1.0, and TopP == 1.0 must match TopP == 0.
	base := []TopKEntry{
		{TokenID: 10, LogitFP16: 0x3c00}, // 1.0
		{TokenID: 20, LogitFP16: 0x3800}, // 0.5
		{TokenID: 30, LogitFP16: 0x3800}, // 0.5 (tie with 20)
		{TokenID: 40, LogitFP16: 0x3400}, // 0.25
		{TokenID: 50, LogitFP16: 0x0000}, // 0.0
	}
	perm := []TopKEntry{base[4], base[2], base[0], base[3], base[1]}
	for _, topP := range []float64{0, 1.0, 0.8} {
		for seed := uint64(0); seed < 64; seed++ {
			cfg := SampleConfig{Temperature: 1, TopP: topP, Seed: seed}
			tBase, err := SampleWithSeed(base, cfg)
			if err != nil {
				t.Fatalf("base TopP=%v seed=%d: %v", topP, seed, err)
			}
			tPerm, err := SampleWithSeed(perm, cfg)
			if err != nil {
				t.Fatalf("perm TopP=%v seed=%d: %v", topP, seed, err)
			}
			if tBase != tPerm {
				t.Fatalf("order dependence for TopP=%v seed=%d: base=%d perm=%d", topP, seed, tBase, tPerm)
			}
		}
	}
	for seed := uint64(0); seed < 64; seed++ {
		t0, err := SampleWithSeed(perm, SampleConfig{Temperature: 1, TopP: 0, Seed: seed})
		if err != nil {
			t.Fatal(err)
		}
		t1, err := SampleWithSeed(perm, SampleConfig{Temperature: 1, TopP: 1.0, Seed: seed})
		if err != nil {
			t.Fatal(err)
		}
		if t0 != t1 {
			t.Fatalf("TopP=0 (%d) != TopP=1.0 (%d) for seed=%d", t0, t1, seed)
		}
	}
}

func TestMockLlmClientPrefillAndDecode(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 16))
	c := mustMockLlmClient(t, m)
	defer func() { _ = c.Close() }()

	res, err := c.PrefillChunk(ctx, 0, 0, []uint32{1, 2, 3, 4})
	if err != nil {
		t.Fatalf("PrefillChunk: %v", err)
	}
	if res.NewPos != 4 || res.NextPos != 4 || res.NaNDetected {
		t.Fatalf("unexpected prefill result: %+v", res)
	}
	results, err := c.DecodeBatch(ctx, []DecodeItem{
		{SlotID: 0, Pos: 4, TokenID: 5},
		{SlotID: 1, Pos: 0, TokenID: 6},
	})
	if err != nil {
		t.Fatalf("DecodeBatch: %v", err)
	}
	if len(results) != 2 || len(results[0].Entries) != 4 || len(results[1].Entries) != 4 {
		t.Fatalf("unexpected decode results: %+v", results)
	}
	// Mock's first entry is (tok*31+7) % vocab.
	if results[0].Token != (5*31+7)%128 || results[1].Token != (6*31+7)%128 {
		t.Fatalf("unexpected tokens: %+v", results)
	}
	if results[0].NextPos != 5 || results[1].NextPos != 1 {
		t.Fatalf("unexpected next positions: %+v", results)
	}
	if got := c.Positions(); got[0] != 5 || got[1] != 1 {
		t.Fatalf("tracked positions = %v", got)
	}
	// Client-side validation: oversized prefill must not reach the
	// server (which would exit), and the client stays usable.
	if _, err := c.PrefillChunk(ctx, 0, 5, make([]uint32, 17)); err == nil {
		t.Fatal("expected error for prefill above max_prefill_tokens")
	}
	if _, err := c.PrefillChunk(ctx, 0, 99, []uint32{1}); err == nil {
		t.Fatal("expected error for wrong pos")
	}
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 5, TokenID: 999}}); err == nil {
		t.Fatal("expected error for token >= vocab_size")
	}
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 5, TokenID: 1}, {SlotID: 0, Pos: 5, TokenID: 1}}); err == nil {
		t.Fatal("expected error for duplicate slot")
	}
	results, err = c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 5, TokenID: 5}})
	if err != nil || len(results) != 1 {
		t.Fatalf("decode after validation errors: %v %+v", err, results)
	}
}

func TestMockLlmClientNaNIsolation(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	c := mustMockLlmClient(t, m)
	defer func() { _ = c.Close() }()
	st := c.MockState()
	if st == nil {
		t.Fatal("MockState is nil")
	}
	st.nanSlots[1] = true

	results, err := c.DecodeBatch(ctx, []DecodeItem{
		{SlotID: 0, Pos: 0, TokenID: 5},
		{SlotID: 1, Pos: 0, TokenID: 6},
	})
	if !errors.Is(err, ErrSlotNaN) {
		t.Fatalf("expected ErrSlotNaN, got %v", err)
	}
	var sne *SlotNaNError
	if !errors.As(err, &sne) || sne.SlotID != 1 {
		t.Fatalf("expected SlotNaNError for slot 1, got %v", err)
	}
	if len(results) != 2 {
		t.Fatalf("expected both results, got %d", len(results))
	}
	if results[0].NaNDetected || len(results[0].Entries) != 4 || results[0].Token != (5*31+7)%128 {
		t.Fatalf("slot 0 corrupted by slot 1 NaN: %+v", results[0])
	}
	if !results[1].NaNDetected || results[1].Token != TokenInvalid || results[1].NextPos != 0 {
		t.Fatalf("slot 1 should be NaN-reset: %+v", results[1])
	}
	// Server is alive: slot 0 advances from its intact position, and
	// slot 1 (auto-reset to 0) decodes cleanly once the fault clears.
	delete(st.nanSlots, 1)
	if _, err := c.DecodeBatch(ctx, []DecodeItem{
		{SlotID: 0, Pos: 1, TokenID: 7},
		{SlotID: 1, Pos: 0, TokenID: 8},
	}); err != nil {
		t.Fatalf("decode after NaN isolation: %v", err)
	}
}

func TestMockLlmClientPrefillNaNPoison(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	c := mustMockLlmClient(t, m)
	defer func() { _ = c.Close() }()
	c.MockState().nanPrefillSlots[0] = true
	res, err := c.PrefillChunk(ctx, 0, 0, []uint32{1, 2, 3})
	if !errors.Is(err, ErrSlotNaN) {
		t.Fatalf("expected ErrSlotNaN, got %v", err)
	}
	if !res.Poisoned || res.NewPos != PosPoisoned || res.NextPos != 0 {
		t.Fatalf("unexpected poisoned result: %+v", res)
	}
	delete(c.MockState().nanPrefillSlots, 0)
	if _, err := c.PrefillChunk(ctx, 0, 0, []uint32{1, 2, 3}); err != nil {
		t.Fatalf("prefill after poison recovery: %v", err)
	}
}

func TestMockLlmClientDecodeOnlyAndNoLogits(t *testing.T) {
	ctx := context.Background()
	// max_prefill_tokens == 0 is rejected at metadata validation time (matching LlmServer.lean).
	if _, err := ParseLlmMeta(sampleLlmMetaJSON(t, 2, 4, 128, 64, 0, 0)); err == nil {
		t.Fatal("expected ParseLlmMeta error for max_prefill_tokens == 0")
	}
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	c := mustMockLlmClient(t, m)
	defer func() { _ = c.Close() }()
	// Defensive client-side guard still returns ErrPrefillUnsupported if MaxPrefillTokens is 0.
	c.meta.MaxPrefillTokens = 0
	if _, err := c.PrefillChunk(ctx, 0, 0, []uint32{1}); !errors.Is(err, ErrPrefillUnsupported) {
		t.Fatalf("decode-only PrefillChunk err = %v", err)
	}
	c.meta.MaxPrefillTokens = 16
	results, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 3, Flags: DecodeFlagNoLogits}})
	if err != nil {
		t.Fatalf("no-logits decode: %v", err)
	}
	if len(results) != 1 || !results[0].NoLogits || results[0].Token != 0 || results[0].NextPos != 1 || results[0].Entries != nil {
		t.Fatalf("unexpected no-logits result: %+v", results)
	}
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 1, TokenID: 3}}); err != nil {
		t.Fatalf("logits decode after no-logits: %v", err)
	}
}

func TestMockLlmClientTagErrSurvival(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	defHandler, _ := newMockLlmServerHandler(m)
	calls := 0
	handler := func(req []byte, shm []byte) ([]byte, error) {
		if len(req) >= HeaderSize && DecodeHeader([HeaderSize]byte(req[:HeaderSize])).Tag == TagDecodeBatch {
			calls++
			if calls == 1 {
				return encodeErrResponse(1, ErrBadPos), nil
			}
		}
		return defHandler(req, shm)
	}
	c, err := NewMockLlmClientWithHandler(m, handler)
	if err != nil {
		t.Fatalf("NewMockLlmClientWithHandler: %v", err)
	}
	defer func() { _ = c.Close() }()
	// The first DecodeBatch uses reqID 1, matching the TAG_ERR reply.
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5}}); err == nil {
		t.Fatal("expected TAG_ERR")
	}
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5}}); err != nil {
		t.Fatalf("decode after TAG_ERR survival: %v", err)
	}
}

func TestMockLlmClientFreeSlot(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	c := mustMockLlmClient(t, m)
	defer func() { _ = c.Close() }()
	if _, err := c.PrefillChunk(ctx, 1, 0, []uint32{1, 2}); err != nil {
		t.Fatal(err)
	}
	if err := c.FreeSlot(ctx, 1); err != nil {
		t.Fatalf("FreeSlot: %v", err)
	}
	if got := c.Positions(); got[1] != 0 {
		t.Fatalf("position after FreeSlot = %v", got)
	}
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 1, Pos: 0, TokenID: 9}}); err != nil {
		t.Fatalf("decode after FreeSlot: %v", err)
	}
	if err := c.FreeSlot(ctx, 7); !errors.Is(err, ErrInvalidSlot) {
		t.Fatalf("FreeSlot(7) err = %v", err)
	}
}

func TestMockLlmClientCloseAndContext(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	c := mustMockLlmClient(t, m)

	cancelled, cancel := context.WithCancel(ctx)
	cancel()
	if _, err := c.DecodeBatch(cancelled, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 1}}); !errors.Is(err, context.Canceled) {
		t.Fatalf("cancelled decode err = %v", err)
	}
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 1}}); err != nil {
		t.Fatalf("decode after cancelled call: %v", err)
	}
	if err := c.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	if err := c.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 1, TokenID: 1}}); !errors.Is(err, ErrClosed) {
		t.Fatalf("decode after Close err = %v", err)
	}
	if err := c.FreeSlot(ctx, 0); !errors.Is(err, ErrClosed) {
		t.Fatalf("FreeSlot after Close err = %v", err)
	}
}

func TestMockLlmClientConcurrentDecode(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 4, 4, 128, 64, 16, 0))
	c := mustMockLlmClient(t, m)
	defer func() { _ = c.Close() }()
	var wg sync.WaitGroup
	errs := make(chan error, 4)
	for slot := 0; slot < 4; slot++ {
		wg.Add(1)
		go func(slot int) {
			defer wg.Done()
			for pos := uint32(0); pos < 10; pos++ {
				if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: uint32(slot), Pos: pos, TokenID: 3}}); err != nil {
					errs <- err
					return
				}
			}
		}(slot)
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Fatalf("concurrent decode: %v", err)
	}
	if got := c.Positions(); len(got) != 4 || got[0] != 10 || got[1] != 10 || got[2] != 10 || got[3] != 10 {
		t.Fatalf("positions = %v", got)
	}
}

func TestStartLlmBadPaths(t *testing.T) {
	if _, err := StartLlm(context.Background(), filepath.Join(t.TempDir(), "nope"), nil); err == nil {
		t.Fatal("expected error for missing server_meta.json")
	}
	if _, err := StartLlm(context.Background(), "", nil); err == nil {
		t.Fatal("expected error for empty path")
	}
}

// --- Regression tests for the adversarial review of ecaa664 ---

func TestSampleInfLogits(t *testing.T) {
	entries := []TopKEntry{
		{TokenID: 10, LogitFP16: 0x7c00}, // +Inf
		{TokenID: 20, LogitFP16: 0x3c00}, // 1.0
		{TokenID: 30, LogitFP16: 0x7c00}, // +Inf
	}
	seen := map[uint32]bool{}
	for seed := uint64(0); seed < 32; seed++ {
		tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, Seed: seed})
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		if tok == 20 {
			t.Fatalf("seed %d: finite entry drawn despite +Inf entries", seed)
		}
		seen[tok] = true
	}
	if !seen[10] || !seen[30] {
		t.Fatalf("expected uniform draws over both +Inf entries, saw %v", seen)
	}
	// With MinP/TopP the +Inf tie still resolves deterministically.
	if tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, TopP: 0.5, Seed: 3}); err != nil || tok != 10 {
		t.Fatalf("TopP 0.5 with +Inf = (%d, %v), want (10, nil)", tok, err)
	}
}

func TestSampleAllNegInfLogits(t *testing.T) {
	entries := []TopKEntry{
		{TokenID: 10, LogitFP16: 0xfc00},
		{TokenID: 20, LogitFP16: 0xfc00},
		{TokenID: 30, LogitFP16: 0xfc00},
	}
	seen := map[uint32]bool{}
	for seed := uint64(0); seed < 32; seed++ {
		tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, Seed: seed})
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		seen[tok] = true
	}
	if len(seen) != 3 {
		t.Fatalf("expected uniform draws over all -Inf entries, saw %v", seen)
	}
}

func TestSampleTinyTemperature(t *testing.T) {
	entries := []TopKEntry{
		{TokenID: 10, LogitFP16: 0x3c00}, // 1.0
		{TokenID: 20, LogitFP16: 0x0000}, // 0.0
		{TokenID: 30, LogitFP16: 0xbc00}, // -1.0
	}
	for seed := uint64(0); seed < 8; seed++ {
		if tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 1e-300, Seed: seed}); err != nil || tok != 10 {
			t.Fatalf("tiny temperature seed %d = (%d, %v), want (10, nil)", seed, tok, err)
		}
	}
	// Positive finite logits (2.0, 1.0) at 1e-308 must NOT both overflow to +Inf
	// and must deterministically pick token 10 (logit 2.0) with probability 1.0.
	posFinite := []TopKEntry{
		{TokenID: 10, LogitFP16: 0x4000}, // 2.0
		{TokenID: 20, LogitFP16: 0x3c00}, // 1.0
	}
	for seed := uint64(0); seed < 32; seed++ {
		if tok, err := SampleWithSeed(posFinite, SampleConfig{Temperature: 1e-308, Seed: seed}); err != nil || tok != 10 {
			t.Fatalf("pos finite 1e-308 seed %d = (%d, %v), want (10, nil)", seed, tok, err)
		}
	}
	// Negative finite logits (-1.0, -2.0) at 1e-308 must NOT both underflow to -Inf
	// and must deterministically pick token 10 (logit -1.0) with probability 1.0.
	negFinite := []TopKEntry{
		{TokenID: 10, LogitFP16: 0xbc00}, // -1.0
		{TokenID: 20, LogitFP16: 0xc000}, // -2.0
	}
	for seed := uint64(0); seed < 32; seed++ {
		if tok, err := SampleWithSeed(negFinite, SampleConfig{Temperature: 1e-308, Seed: seed}); err != nil || tok != 10 {
			t.Fatalf("neg finite 1e-308 seed %d = (%d, %v), want (10, nil)", seed, tok, err)
		}
	}
}

func TestSampleTrailingNegInfNeverReturned(t *testing.T) {
	// Last entry has zero probability; sampling must never return it.
	entries := []TopKEntry{
		{TokenID: 10, LogitFP16: 0x3c00},
		{TokenID: 20, LogitFP16: 0xfc00},
	}
	for seed := uint64(0); seed < 64; seed++ {
		if tok, err := SampleWithSeed(entries, SampleConfig{Temperature: 1, Seed: seed}); err != nil || tok != 10 {
			t.Fatalf("seed %d = (%d, %v), want (10, nil)", seed, tok, err)
		}
	}
}

func TestPrefillPoisonErrorShape(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	c := mustMockLlmClient(t, m)
	defer func() { _ = c.Close() }()
	c.MockState().nanPrefillSlots[0] = true
	_, err := c.PrefillChunk(ctx, 0, 0, []uint32{1, 2})
	var sne *SlotNaNError
	if !errors.As(err, &sne) {
		t.Fatalf("expected *SlotNaNError, got %v", err)
	}
	if !sne.Poisoned || sne.FaultStage != 0 || sne.FaultOffset != 0 {
		t.Fatalf("prefill poison error shape = %+v", sne)
	}
	if !errors.Is(err, ErrSlotNaN) {
		t.Fatalf("expected errors.Is ErrSlotNaN, got %v", err)
	}
	if !strings.Contains(err.Error(), "prefill") {
		t.Fatalf("prefill poison message should mention prefill: %q", err.Error())
	}
}

func TestPrefillNewPosMismatchFailsClosed(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	handler := func(req []byte, shm []byte) ([]byte, error) {
		hdr := DecodeHeader([HeaderSize]byte(req[:HeaderSize]))
		if hdr.Tag != TagPrefillChunk {
			return encodeErrResponse(hdr.ReqID, ErrBadTag), nil
		}
		slot := binary.LittleEndian.Uint32(req[16:20])
		return EncodePrefillOK(hdr.ReqID, slot, 999), nil
	}
	c, err := NewMockLlmClientWithHandler(m, handler)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = c.Close() }()
	if _, err := c.PrefillChunk(ctx, 0, 0, []uint32{1, 2, 3}); err == nil {
		t.Fatal("expected error for newPos mismatch")
	}
	// Fail-closed: the client is now broken and stays broken.
	if _, err := c.PrefillChunk(ctx, 0, 0, []uint32{1}); err == nil {
		t.Fatal("expected sticky broken error after newPos mismatch")
	}
}

func TestDecodeNaNWireTokenMismatchFailsClosed(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	handler := func(req []byte, shm []byte) ([]byte, error) {
		hdr := DecodeHeader([HeaderSize]byte(req[:HeaderSize]))
		// SHM claims a NaN reset, but the wire token is not TOKEN_INVALID.
		win := EncodeSlotTopKBytes(m.TopK, nil, true, LlmFaultStageLMHead, 5)
		copy(shm[m.ShmSlotLayout.OutOffset:], win)
		return EncodeDecodeTokens(hdr.ReqID, []uint32{5}), nil
	}
	c, err := NewMockLlmClientWithHandler(m, handler)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = c.Close() }()
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5}}); err == nil {
		t.Fatal("expected fail-closed error for NaN SHM with non-sentinel wire token")
	}
}

func TestDecodeNoLogitsNonZeroTokenFailsClosed(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	handler := func(req []byte, shm []byte) ([]byte, error) {
		hdr := DecodeHeader([HeaderSize]byte(req[:HeaderSize]))
		return EncodeDecodeTokens(hdr.ReqID, []uint32{7}), nil
	}
	c, err := NewMockLlmClientWithHandler(m, handler)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = c.Close() }()
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5, Flags: DecodeFlagNoLogits}}); err == nil {
		t.Fatal("expected fail-closed error for no-logits token != 0")
	}
}

func TestMockTransportShortRead(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	handler := func(req []byte, shm []byte) ([]byte, error) {
		return []byte{1, 2, 3}, nil // truncated header
	}
	c, err := NewMockLlmClientWithHandler(m, handler)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = c.Close() }()
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5}}); !errors.Is(err, io.ErrUnexpectedEOF) {
		t.Fatalf("expected io.ErrUnexpectedEOF, got %v", err)
	}
}

func TestCanonicalLlmShmLayoutHugeMaxSlots(t *testing.T) {
	if _, err := CanonicalLlmShmLayout(math.MaxInt, 1); err == nil {
		t.Fatal("expected overflow error for maxSlots = MaxInt")
	}
}

func TestDecodeStatusOKNonZeroFaultMetadataRejected(t *testing.T) {
	lay, err := CanonicalLlmShmLayout(2, 2)
	if err != nil {
		t.Fatal(err)
	}
	shm := make([]byte, lay.TotalSize)
	win := EncodeSlotTopKBytes(2, []TopKEntry{
		{TokenID: 1, LogitFP16: 0x3c00},
		{TokenID: 2, LogitFP16: 0x3800},
	}, false, 0, 0)
	// Corrupt faultStage in an OK header (must be 0).
	binary.LittleEndian.PutUint32(win[8:12], LlmFaultStageLMHead)
	copy(shm[lay.OutOffset:], win)
	if _, err := DecodeSlotTopK(shm, lay, 0); err == nil {
		t.Fatal("expected error for LlmStatusOK header with non-zero faultStage")
	}
	binary.LittleEndian.PutUint32(win[8:12], 0)
	binary.LittleEndian.PutUint32(win[12:16], 42)
	copy(shm[lay.OutOffset:], win)
	if _, err := DecodeSlotTopK(shm, lay, 0); err == nil {
		t.Fatal("expected error for LlmStatusOK header with non-zero faultOffset")
	}
}

func TestDecodeOKWithTokenInvalidWireRejected(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 2, 128, 64, 16, 0))
	handler := func(req []byte, shm []byte) ([]byte, error) {
		hdr := DecodeHeader([HeaderSize]byte(req[:HeaderSize]))
		win := EncodeSlotTopKBytes(2, []TopKEntry{
			{TokenID: TokenInvalid, LogitFP16: 0x3c00},
			{TokenID: 1, LogitFP16: 0x3800},
		}, false, 0, 0)
		copy(shm[m.ShmSlotLayout.OutOffset:], win)
		return EncodeDecodeTokens(hdr.ReqID, []uint32{TokenInvalid}), nil
	}
	c, err := NewMockLlmClientWithHandler(m, handler)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = c.Close() }()
	if _, err := c.DecodeBatch(ctx, []DecodeItem{{SlotID: 0, Pos: 0, TokenID: 5}}); err == nil {
		t.Fatal("expected fail-closed error when OK SHM header returns TOKEN_INVALID")
	}
}

func TestParseLlmMetaNumProgsCap(t *testing.T) {
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	m.NumProgs = LlmMaxProgramSlots
	if err := m.Validate(); err != nil {
		t.Fatalf("expected NumProgs=%d to be valid, got %v", LlmMaxProgramSlots, err)
	}
	m.NumProgs = LlmMaxProgramSlots + 1
	if err := m.Validate(); err == nil {
		t.Fatalf("expected NumProgs=%d (> %d) to be rejected", LlmMaxProgramSlots+1, LlmMaxProgramSlots)
	}
}

func TestDecodeBatchMidBatchErrorDoesNotMutatePositions(t *testing.T) {
	ctx := context.Background()
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	handler := func(req []byte, shm []byte) ([]byte, error) {
		hdr := DecodeHeader([HeaderSize]byte(req[:HeaderSize]))
		// Slot 0 has valid matching SHM & wire token, while slot 1 has mismatched SHM top token.
		entries0 := mockTopKEntries(m, 5)
		win0 := EncodeSlotTopKBytes(m.TopK, entries0, false, 0, 0)
		copy(shm[0*m.ShmSlotLayout.SlotStride+m.ShmSlotLayout.OutOffset:], win0)

		entries1 := mockTopKEntries(m, 6)
		win1 := EncodeSlotTopKBytes(m.TopK, entries1, false, 0, 0)
		copy(shm[1*m.ShmSlotLayout.SlotStride+m.ShmSlotLayout.OutOffset:], win1)

		wrongTok1 := (entries1[0].TokenID + 1) % uint32(m.VocabSize)
		return EncodeDecodeTokens(hdr.ReqID, []uint32{entries0[0].TokenID, wrongTok1}), nil
	}
	c, err := NewMockLlmClientWithHandler(m, handler)
	if err != nil {
		t.Fatalf("NewMockLlmClientWithHandler: %v", err)
	}
	defer func() { _ = c.Close() }()

	if _, err := c.DecodeBatch(ctx, []DecodeItem{
		{SlotID: 0, Pos: 0, TokenID: 5},
		{SlotID: 1, Pos: 0, TokenID: 6},
	}); err == nil {
		t.Fatal("expected mid-batch DecodeBatch error on slot 1 token mismatch")
	}
	// Neither slot 0 nor slot 1 position may have been mutated.
	if got := c.Positions(); got[0] != 0 || got[1] != 0 {
		t.Fatalf("mid-batch error partially mutated positions: got %v, want [0 0]", got)
	}
}

func TestMockLlmServerHandlerHighBitUint32Bounds(t *testing.T) {
	m := mustParseLlmMeta(t, sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0))
	handler, _ := newMockLlmServerHandler(m)
	shm := make([]byte, m.ShmSlotLayout.TotalSize)

	checkBadSlot := func(name string, req []byte) {
		t.Helper()
		resp, err := handler(req, shm)
		if err != nil {
			t.Fatalf("%s: unexpected handler error: %v", name, err)
		}
		if len(resp) != RespPacketSize {
			t.Fatalf("%s: resp len = %d, want %d", name, len(resp), RespPacketSize)
		}
		dec := DecodeResponse([RespPacketSize]byte(resp))
		if dec.Tag != TagErr || dec.Payload != ErrBadSlot {
			t.Fatalf("%s: got tag=0x%x code=%d, want TagErr(ErrBadSlot)", name, dec.Tag, dec.Payload)
		}
	}

	// Prefill with high-bit slot (negative if converted to 32-bit int).
	checkBadSlot("prefill high-bit slot", EncodePrefillChunk(1, 0x80000000, 0, []uint32{1}))
	checkBadSlot("prefill max uint32 slot", EncodePrefillChunk(2, 0xffffffff, 0, []uint32{1}))

	// FreeSlot with high-bit slot.
	freePkt := EncodeFreeSlot(3, 0x80000000)
	checkBadSlot("free high-bit slot", freePkt[:])

	// DecodeBatch with high-bit count.
	decodeReq := make([]byte, LlmDecodeBatchFixedBytes)
	binary.LittleEndian.PutUint32(decodeReq[0:4], TagDecodeBatch)
	binary.LittleEndian.PutUint64(decodeReq[8:16], 4)
	binary.LittleEndian.PutUint32(decodeReq[16:20], 0x80000000)
	checkBadSlot("decode high-bit count", decodeReq)
}

func TestStartLlmStatDirectoryAndNonJsonMetaPath(t *testing.T) {
	// A directory whose name ends with ".json" must be treated as a directory
	// (loading <dir>/server_meta.json), NOT read directly as a file.
	jsonDir := filepath.Join(t.TempDir(), "model.json")
	if err := os.Mkdir(jsonDir, 0o755); err != nil {
		t.Fatal(err)
	}
	metaBytes := sampleLlmMetaJSON(t, 2, 4, 128, 64, 16, 0)
	if err := os.WriteFile(filepath.Join(jsonDir, "server_meta.json"), metaBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	_, err := StartLlm(context.Background(), jsonDir, nil)
	if err == nil {
		t.Fatal("expected error for missing model.elf")
	}
	// If StartLlm loaded server_meta.json from inside model.json/, the error must be
	// about stating model.elf (not "is a directory" reading model.json).
	if !strings.Contains(err.Error(), "stat elf") {
		t.Fatalf("expected StartLlm on .json dir to load server_meta.json and reach elf stat, got: %v", err)
	}

	// A regular metadata file whose extension is not ".json" must be loaded directly
	// as a file, NOT treated as a directory.
	txtDir := t.TempDir()
	txtMeta := filepath.Join(txtDir, "server_meta.txt")
	if err := os.WriteFile(txtMeta, metaBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	_, err = StartLlm(context.Background(), txtMeta, nil)
	if err == nil {
		t.Fatal("expected error for missing model.elf")
	}
	if !strings.Contains(err.Error(), "stat elf") {
		t.Fatalf("expected StartLlm on non-.json meta file to parse it and reach elf stat, got: %v", err)
	}
}
