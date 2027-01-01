package vaneserver

import (
	"encoding/json"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
)

// LlmMaxProgramSlots matches LLM_MAX_PROGRAM_SLOTS in Vane/Spec/LlmServer.lean.
const LlmMaxProgramSlots = 1019

// LlmServerMeta describes a compiled `vaneserver-llm` persistent static
// ELF64 server, as written to `server_meta.json` by
// scripts/export_llm_decoder.py (version 1, format "vaneserver-llm").
// Field names and types match the exporter exactly.
type LlmServerMeta struct {
	Version          int              `json:"version"`
	Format           string           `json:"format"`
	Arch             string           `json:"arch"`
	ElfPath          string           `json:"elf_path"`
	BundlePath       string           `json:"bundle_path"`
	TokenizerPath    string           `json:"tokenizer_path"`
	ElfBytes         int              `json:"elf_bytes"`
	BundleBytes      int              `json:"bundle_bytes"`
	NumProgs         int              `json:"num_progs"`
	HiddenSize       int              `json:"hidden_size"`
	NumLayers        int              `json:"num_layers"`
	NumHeads         int              `json:"num_heads"`
	NumKVHeads       int              `json:"num_kv_heads"`
	HeadDim          int              `json:"head_dim"`
	VocabSize        int              `json:"vocab_size"`
	CtxLen           int              `json:"ctx_len"`
	PrefillLen       int              `json:"prefill_len"`
	MaxSlots         int              `json:"max_slots"`
	TopK             int              `json:"top_k"`
	MaxPrefillTokens int              `json:"max_prefill_tokens"`
	RopeTheta        float64          `json:"rope_theta"`
	MaskValue        float64          `json:"mask_value"`
	MaskFP16         uint16           `json:"mask_fp16"`
	BosTokenID       int              `json:"bos_token_id"`
	EosTokenIDs      []int            `json:"eos_token_ids"`
	ShmSlotLayout    LlmShmSlotLayout `json:"shm_slot_layout"`
	ChatTemplate     string           `json:"chat_template,omitempty"`
}

// LlmShmSlotLayout is the canonical SHM_SLOT geometry from
// `llmShmSlotLayout` in Vane/Spec/LlmServer.lean: a 64-byte reserved
// input window, then an alignUp64(16 + 8*topK) Top-K output window, with
// totalSize = alignUp16K(maxSlots * slotStride).
type LlmShmSlotLayout struct {
	NumSlots   int `json:"num_slots"`
	SlotStride int `json:"slot_stride"`
	InOffset   int `json:"in_offset"`
	InBytes    int `json:"in_bytes"`
	OutOffset  int `json:"out_offset"`
	OutBytes   int `json:"out_bytes"`
	TotalSize  int `json:"total_size"`
	// TopK is derived from the parent meta (not serialized): the Top-K
	// capacity encoded in OutBytes.
	TopK int `json:"-"`
}

// TopKCapacity returns the number of Top-K entries per slot.
func (l LlmShmSlotLayout) TopKCapacity() int { return l.TopK }

// CanonicalLlmShmLayout computes the canonical layout for maxSlots and
// topK, exactly as llmShmSlotLayout in Vane/Spec/LlmServer.lean.
func CanonicalLlmShmLayout(maxSlots, topK int) (LlmShmSlotLayout, error) {
	if maxSlots < 2 {
		return LlmShmSlotLayout{}, fmt.Errorf("vaneserver: canonical llm shm layout: max_slots %d (must be >= 2)", maxSlots)
	}
	if topK < 1 {
		return LlmShmSlotLayout{}, fmt.Errorf("vaneserver: canonical llm shm layout: top_k %d (must be >= 1)", topK)
	}
	if topK > (math.MaxInt-LlmShmHeaderBytes)/LlmTopKEntryBytes {
		return LlmShmSlotLayout{}, fmt.Errorf("vaneserver: canonical llm shm layout: top_k %d overflows", topK)
	}
	outBytes := AlignUp(LlmShmHeaderBytes+LlmTopKEntryBytes*topK, 64)
	if outBytes <= 0 {
		return LlmShmSlotLayout{}, fmt.Errorf("vaneserver: canonical llm shm layout: top_k %d overflows", topK)
	}
	slotStride := LlmShmReservedInBytes + outBytes
	if slotStride <= 0 || maxSlots > math.MaxInt/slotStride {
		return LlmShmSlotLayout{}, fmt.Errorf("vaneserver: canonical llm shm layout: max_slots * slot_stride overflows")
	}
	total := AlignUp(maxSlots*slotStride, PageSize16K)
	if total <= 0 {
		return LlmShmSlotLayout{}, fmt.Errorf("vaneserver: canonical llm shm layout: total_size overflows")
	}
	return LlmShmSlotLayout{
		NumSlots:   maxSlots,
		SlotStride: slotStride,
		InOffset:   0,
		InBytes:    LlmShmReservedInBytes,
		OutOffset:  LlmShmReservedInBytes,
		OutBytes:   outBytes,
		TotalSize:  total,
		TopK:       topK,
	}, nil
}

var llmMetaRequiredKeys = []string{
	"version", "format", "arch", "elf_path", "bundle_path", "tokenizer_path",
	"elf_bytes", "bundle_bytes", "num_progs", "hidden_size", "num_layers",
	"num_heads", "num_kv_heads", "head_dim", "vocab_size", "ctx_len",
	"prefill_len", "max_slots", "top_k", "max_prefill_tokens", "rope_theta",
	"mask_value", "mask_fp16", "bos_token_id", "eos_token_ids", "shm_slot_layout",
}

var llmLayoutRequiredKeys = []string{
	"num_slots", "slot_stride", "in_offset", "in_bytes", "out_offset", "out_bytes", "total_size",
}

// LoadLlmMeta reads, parses, and validates a server_meta.json file.
func LoadLlmMeta(path string) (LlmServerMeta, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return LlmServerMeta{}, fmt.Errorf("vaneserver: read llm meta %q: %w", path, err)
	}
	m, err := ParseLlmMeta(data)
	if err != nil {
		return LlmServerMeta{}, fmt.Errorf("vaneserver: parse llm meta %q: %w", path, err)
	}
	return m, nil
}

// ParseLlmMeta decodes and validates a server_meta.json payload. All
// required exporter fields must be present (missing fields are rejected
// even when their zero value would otherwise look plausible).
func ParseLlmMeta(data []byte) (LlmServerMeta, error) {
	var raw map[string]json.RawMessage
	if err := json.Unmarshal(data, &raw); err != nil {
		return LlmServerMeta{}, fmt.Errorf("vaneserver: decode llm meta json: %w", err)
	}
	for _, k := range llmMetaRequiredKeys {
		if _, ok := raw[k]; !ok {
			return LlmServerMeta{}, fmt.Errorf("vaneserver: llm meta missing required field %q", k)
		}
	}
	var layoutRaw map[string]json.RawMessage
	if err := json.Unmarshal(raw["shm_slot_layout"], &layoutRaw); err != nil {
		return LlmServerMeta{}, fmt.Errorf("vaneserver: decode llm meta shm_slot_layout: %w", err)
	}
	for _, k := range llmLayoutRequiredKeys {
		if _, ok := layoutRaw[k]; !ok {
			return LlmServerMeta{}, fmt.Errorf("vaneserver: llm meta shm_slot_layout missing required field %q", k)
		}
	}
	var m LlmServerMeta
	if err := json.Unmarshal(data, &m); err != nil {
		return LlmServerMeta{}, fmt.Errorf("vaneserver: decode llm meta json: %w", err)
	}
	if err := m.Validate(); err != nil {
		return LlmServerMeta{}, err
	}
	m.ShmSlotLayout.TopK = m.TopK
	return m, nil
}

func validateRelativeMetaPath(name, p string) error {
	if p == "" {
		return fmt.Errorf("vaneserver: invalid llm meta %s (must be non-empty)", name)
	}
	if strings.ContainsRune(p, 0) {
		return fmt.Errorf("vaneserver: invalid llm meta %s %q (must not contain NUL)", name, p)
	}
	slashed := filepath.ToSlash(p)
	if filepath.IsAbs(p) || strings.HasPrefix(slashed, "/") {
		return fmt.Errorf("vaneserver: invalid llm meta %s %q (must be relative to the model directory)", name, p)
	}
	for _, seg := range strings.Split(slashed, "/") {
		if seg == ".." {
			return fmt.Errorf("vaneserver: invalid llm meta %s %q (must not contain \"..\")", name, p)
		}
	}
	return nil
}

// Validate checks version/format, relative paths, geometry bounds, sentinel
// safety, and that shm_slot_layout equals the canonical layout for
// (max_slots, top_k), matching LlmModelSpec.Valid in Vane/Spec/LlmServer.lean.
func (m LlmServerMeta) Validate() error {
	if m.Version != 1 {
		return fmt.Errorf("vaneserver: invalid llm meta version %d (must be 1)", m.Version)
	}
	if m.Format != "vaneserver-llm" {
		return fmt.Errorf("vaneserver: invalid llm meta format %q (must be \"vaneserver-llm\")", m.Format)
	}
	if m.Arch == "" {
		return fmt.Errorf("vaneserver: invalid llm meta arch (must be non-empty)")
	}
	for _, pf := range []struct {
		name string
		path string
	}{
		{"elf_path", m.ElfPath},
		{"bundle_path", m.BundlePath},
		{"tokenizer_path", m.TokenizerPath},
	} {
		if err := validateRelativeMetaPath(pf.name, pf.path); err != nil {
			return err
		}
	}
	if m.ElfBytes <= 0 {
		return fmt.Errorf("vaneserver: invalid llm meta elf_bytes %d (must be > 0)", m.ElfBytes)
	}
	if m.BundleBytes <= 0 || m.BundleBytes%PageSize16K != 0 {
		return fmt.Errorf("vaneserver: invalid llm meta bundle_bytes %d (must be a positive multiple of %d)", m.BundleBytes, PageSize16K)
	}
	if m.NumProgs <= 0 || m.NumProgs > LlmMaxProgramSlots {
		return fmt.Errorf("vaneserver: invalid llm meta num_progs %d (must satisfy 1 <= num_progs <= %d)", m.NumProgs, LlmMaxProgramSlots)
	}
	if m.HiddenSize <= 0 {
		return fmt.Errorf("vaneserver: invalid llm meta hidden_size %d (must be > 0)", m.HiddenSize)
	}
	if m.NumLayers <= 0 {
		return fmt.Errorf("vaneserver: invalid llm meta num_layers %d (must be > 0)", m.NumLayers)
	}
	if m.NumHeads <= 0 {
		return fmt.Errorf("vaneserver: invalid llm meta num_heads %d (must be > 0)", m.NumHeads)
	}
	if m.NumKVHeads <= 0 || m.NumKVHeads > m.NumHeads {
		return fmt.Errorf("vaneserver: invalid llm meta num_kv_heads %d (must satisfy 1 <= num_kv_heads <= num_heads=%d)", m.NumKVHeads, m.NumHeads)
	}
	if m.HeadDim <= 0 || m.HeadDim%2 != 0 {
		return fmt.Errorf("vaneserver: invalid llm meta head_dim %d (must be a positive even number)", m.HeadDim)
	}
	if m.VocabSize <= 0 || int64(m.VocabSize) >= int64(TokenInvalid) {
		return fmt.Errorf("vaneserver: invalid llm meta vocab_size %d (must satisfy 0 < vocab_size < 0xFFFFFFFF)", m.VocabSize)
	}
	if m.CtxLen < 2 || int64(m.CtxLen) >= int64(PosPoisoned) {
		return fmt.Errorf("vaneserver: invalid llm meta ctx_len %d (must satisfy 2 <= ctx_len < 0xFFFFFFFF)", m.CtxLen)
	}
	if m.PrefillLen != 0 && (m.PrefillLen <= 1 || m.PrefillLen >= m.CtxLen) {
		return fmt.Errorf("vaneserver: invalid llm meta prefill_len %d (must be 0 or satisfy 1 < prefill_len < ctx_len=%d)", m.PrefillLen, m.CtxLen)
	}
	if m.MaxSlots < 2 || int64(m.MaxSlots) >= int64(TokenInvalid) {
		return fmt.Errorf("vaneserver: invalid llm meta max_slots %d (must satisfy 2 <= max_slots < 0xFFFFFFFF)", m.MaxSlots)
	}
	if m.TopK < 1 || m.TopK > m.VocabSize {
		return fmt.Errorf("vaneserver: invalid llm meta top_k %d (must satisfy 1 <= top_k <= vocab_size=%d)", m.TopK, m.VocabSize)
	}
	if m.MaxPrefillTokens < 1 || m.MaxPrefillTokens > m.CtxLen {
		return fmt.Errorf("vaneserver: invalid llm meta max_prefill_tokens %d (must satisfy 1 <= max_prefill_tokens <= ctx_len=%d)", m.MaxPrefillTokens, m.CtxLen)
	}
	if m.PrefillLen > 0 && m.MaxPrefillTokens < m.PrefillLen {
		return fmt.Errorf("vaneserver: invalid llm meta max_prefill_tokens %d (must be >= prefill_len %d when prefill_len > 0)", m.MaxPrefillTokens, m.PrefillLen)
	}
	if math.IsNaN(m.RopeTheta) || math.IsInf(m.RopeTheta, 0) || m.RopeTheta <= 0 {
		return fmt.Errorf("vaneserver: invalid llm meta rope_theta %v (must be finite and > 0)", m.RopeTheta)
	}
	if math.IsNaN(m.MaskValue) || math.IsInf(m.MaskValue, 0) {
		return fmt.Errorf("vaneserver: invalid llm meta mask_value %v (must be finite)", m.MaskValue)
	}
	if IsFP16NaN(m.MaskFP16) || m.MaskFP16 == 0x8000 {
		return fmt.Errorf("vaneserver: invalid llm meta mask_fp16 0x%04x (must be non-NaN and not -0.0)", m.MaskFP16)
	}
	if m.BosTokenID != -1 && (m.BosTokenID < 0 || m.BosTokenID >= m.VocabSize) {
		return fmt.Errorf("vaneserver: invalid llm meta bos_token_id %d (must be -1 or in [0, vocab_size=%d))", m.BosTokenID, m.VocabSize)
	}
	if len(m.EosTokenIDs) == 0 {
		return fmt.Errorf("vaneserver: invalid llm meta eos_token_ids (must be non-empty)")
	}
	seen := make(map[int]bool, len(m.EosTokenIDs))
	for i, id := range m.EosTokenIDs {
		if id < 0 || id >= m.VocabSize {
			return fmt.Errorf("vaneserver: invalid llm meta eos_token_ids[%d] %d (must be in [0, vocab_size=%d))", i, id, m.VocabSize)
		}
		if seen[id] {
			return fmt.Errorf("vaneserver: invalid llm meta eos_token_ids duplicate %d", id)
		}
		seen[id] = true
	}
	want, err := CanonicalLlmShmLayout(m.MaxSlots, m.TopK)
	if err != nil {
		return err
	}
	got := m.ShmSlotLayout
	got.TopK = m.TopK
	if got != want {
		return fmt.Errorf("vaneserver: invalid llm meta shm_slot_layout %+v (must equal canonical layout for max_slots=%d, top_k=%d: %+v)", m.ShmSlotLayout, m.MaxSlots, m.TopK, want)
	}
	return nil
}

// Clone returns a deep copy of m.
func (m LlmServerMeta) Clone() LlmServerMeta {
	out := m
	if m.EosTokenIDs != nil {
		out.EosTokenIDs = make([]int, len(m.EosTokenIDs))
		copy(out.EosTokenIDs, m.EosTokenIDs)
	}
	return out
}

// ShmTotalBytes returns the exact SHM allocation size in bytes.
func (m LlmServerMeta) ShmTotalBytes() int { return m.ShmSlotLayout.TotalSize }

// IsEos reports whether id is one of the meta's EOS token ids.
func (m LlmServerMeta) IsEos(id uint32) bool {
	for _, e := range m.EosTokenIDs {
		if uint32(e) == id {
			return true
		}
	}
	return false
}
