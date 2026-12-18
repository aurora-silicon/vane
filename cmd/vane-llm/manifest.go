package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"

	"github.com/aurora-silicon/vane/internal/fp16"
)

const (
	ModelManifestVersion = 1
	DefaultMaskValue     = float32(-1000.0)
	RowAlignBytes        = 64
)

// LayerChunkRef locates one compiled ANE chain covering a contiguous range of decoder layers.
type LayerChunkRef struct {
	Chain      string `json:"chain"`
	LayerStart int    `json:"layer_start"`
	LayerCount int    `json:"layer_count"`
}

// LmHeadChunkRef locates one compiled ANE chain covering a contiguous range of vocabulary logits.
type LmHeadChunkRef struct {
	Chain      string `json:"chain"`
	VocabStart int    `json:"vocab_start"`
	VocabCount int    `json:"vocab_count"`
}

// ModelManifest describes an exported ANE LLM model directory (model.json).
type ModelManifest struct {
	Version        int              `json:"version"`
	Arch           string           `json:"arch"`
	HiddenSize     int              `json:"hidden_size"`
	NumLayers      int              `json:"num_layers"`
	NumHeads       int              `json:"num_heads"`
	NumKVHeads     int              `json:"num_kv_heads"`
	HeadDim        int              `json:"head_dim"`
	VocabSize      int              `json:"vocab_size"`
	CtxLen         int              `json:"ctx_len"`
	PrefillLen     int              `json:"prefill_len,omitempty"`
	RopeTheta      float64          `json:"rope_theta"`
	MaskValue      float32          `json:"mask_value,omitempty"`
	BOSTokenID     int32            `json:"bos_token_id,omitempty"`
	EOSTokenIDs    []int32          `json:"eos_token_ids"`
	ChatTemplate   string           `json:"chat_template,omitempty"`
	EmbedPath      string           `json:"embed_path"`
	TokenizerPath  string           `json:"tokenizer_path"`
	PrefillChunks  []LayerChunkRef  `json:"prefill_chunks,omitempty"`
	DecodeChunks   []LayerChunkRef  `json:"decode_chunks"`
	FinalNormChain string           `json:"final_norm_chain,omitempty"`
	LMHeadChunks   []LmHeadChunkRef `json:"lm_head_chunks"`
	BaseDir        string           `json:"-"`
}

// AlignUp rounds n up to a multiple of align (when align > 0).
func AlignUp(n, align int) int {
	if align <= 0 {
		return n
	}
	rem := n % align
	if rem == 0 {
		return n
	}
	return n + (align - rem)
}

// SurfRow returns the 64-byte-aligned row stride in bytes for w FP16 elements.
func SurfRow(w int) int {
	return AlignUp(2*w, RowAlignBytes)
}

// SurfPlane returns the byte stride of one [h, w] FP16 spatial plane.
func SurfPlane(h, w int) int {
	return h * SurfRow(w)
}

// SurfSpan returns the total byte size of a [1, c, h, w] FP16 ANE CHW surface.
func SurfSpan(c, h, w int) int {
	return c * SurfPlane(h, w)
}

// EffectiveMaskValue returns MaskValue or DefaultMaskValue (-1000.0) when unset.
func (m *ModelManifest) EffectiveMaskValue() float32 {
	if m == nil || m.MaskValue == 0 {
		return DefaultMaskValue
	}
	return m.MaskValue
}

// ResolvePath resolves p against m.BaseDir when p is relative.
func (m *ModelManifest) ResolvePath(p string) string {
	if p == "" || filepath.IsAbs(p) || m == nil || m.BaseDir == "" {
		return p
	}
	return filepath.Join(m.BaseDir, p)
}

// HasPrefill reports whether this manifest defines multi-token prefill chunks.
func (m *ModelManifest) HasPrefill() bool {
	return m != nil && len(m.PrefillChunks) > 0 && m.PrefillLen > 1
}

// IsEOS reports whether id is in EOSTokenIDs.
func (m *ModelManifest) IsEOS(id int32) bool {
	if m == nil {
		return false
	}
	for _, eos := range m.EOSTokenIDs {
		if eos == id {
			return true
		}
	}
	return false
}

// Validate checks all ModelManifest fields, invariants, and contiguous chunk coverage.
func (m *ModelManifest) Validate() error {
	if m == nil {
		return errors.New("nil ModelManifest")
	}
	if m.Version != ModelManifestVersion {
		return fmt.Errorf("model manifest version %d unsupported (expected %d)", m.Version, ModelManifestVersion)
	}
	switch m.Arch {
	case "llama", "qwen2", "qwen3":
	default:
		return fmt.Errorf("model manifest arch %q unsupported (expected \"llama\", \"qwen2\" or \"qwen3\")", m.Arch)
	}
	if m.HiddenSize <= 0 {
		return fmt.Errorf("model manifest hidden_size %d must be positive", m.HiddenSize)
	}
	if m.NumLayers <= 0 {
		return fmt.Errorf("model manifest num_layers %d must be positive", m.NumLayers)
	}
	if m.NumHeads <= 0 {
		return fmt.Errorf("model manifest num_heads %d must be positive", m.NumHeads)
	}
	if m.NumKVHeads <= 0 {
		return fmt.Errorf("model manifest num_kv_heads %d must be positive", m.NumKVHeads)
	}
	if m.NumHeads%m.NumKVHeads != 0 {
		return fmt.Errorf("model manifest num_heads (%d) must be divisible by num_kv_heads (%d)", m.NumHeads, m.NumKVHeads)
	}
	if m.HeadDim <= 0 || m.HeadDim%2 != 0 {
		return fmt.Errorf("model manifest head_dim %d must be a positive even integer", m.HeadDim)
	}
	if m.VocabSize <= 0 {
		return fmt.Errorf("model manifest vocab_size %d must be positive", m.VocabSize)
	}
	if m.CtxLen < 2 {
		return fmt.Errorf("model manifest ctx_len %d must be >= 2", m.CtxLen)
	}
	if m.PrefillLen < 0 {
		return fmt.Errorf("model manifest prefill_len %d must be non-negative", m.PrefillLen)
	}
	if len(m.PrefillChunks) > 0 {
		if m.PrefillLen <= 1 || m.PrefillLen >= m.CtxLen {
			return fmt.Errorf("model manifest prefill_len %d must satisfy 1 < prefill_len < ctx_len (%d) when prefill_chunks are configured", m.PrefillLen, m.CtxLen)
		}
		if err := validateLayerChunks("prefill_chunks", m.PrefillChunks, m.NumLayers); err != nil {
			return err
		}
	} else if m.PrefillLen > 1 {
		return fmt.Errorf("model manifest prefill_len %d > 1 requires non-empty prefill_chunks", m.PrefillLen)
	}
	if m.RopeTheta <= 0 || math.IsNaN(m.RopeTheta) || math.IsInf(m.RopeTheta, 0) {
		return fmt.Errorf("model manifest rope_theta %v must be finite and positive", m.RopeTheta)
	}
	mv := m.MaskValue
	if math.IsNaN(float64(mv)) || math.IsInf(float64(mv), 0) || mv > 0 {
		return fmt.Errorf("model manifest mask_value %v must be finite and <= 0", mv)
	}
	effMV := m.EffectiveMaskValue()
	if !fp16.IsFinite(fp16.FromFloat32(effMV)) {
		return fmt.Errorf("model manifest mask_value %v overflows IEEE-754 binary16", effMV)
	}
	if m.BOSTokenID < -1 || int(m.BOSTokenID) >= m.VocabSize {
		return fmt.Errorf("model manifest bos_token_id %d out of range [-1, %d)", m.BOSTokenID, m.VocabSize)
	}
	for i, eos := range m.EOSTokenIDs {
		if eos < 0 || int(eos) >= m.VocabSize {
			return fmt.Errorf("model manifest eos_token_ids[%d] = %d out of range [0, %d)", i, eos, m.VocabSize)
		}
	}
	switch m.ChatTemplate {
	case "", "chatml", "qwen3", "qwen3_thinking":
	default:
		return fmt.Errorf("model manifest chat_template %q unsupported (expected \"\", \"chatml\", \"qwen3\" or \"qwen3_thinking\")", m.ChatTemplate)
	}
	if m.EmbedPath == "" {
		return errors.New("model manifest missing embed_path")
	}
	if m.TokenizerPath == "" {
		return errors.New("model manifest missing tokenizer_path")
	}
	if err := validateLayerChunks("decode_chunks", m.DecodeChunks, m.NumLayers); err != nil {
		return err
	}
	if err := validateLMHeadChunks(m.LMHeadChunks, m.VocabSize); err != nil {
		return err
	}
	return nil
}

func validateLayerChunks(field string, chunks []LayerChunkRef, numLayers int) error {
	if len(chunks) == 0 {
		return fmt.Errorf("model manifest %s must be non-empty", field)
	}
	nextLayer := 0
	for i, c := range chunks {
		if c.Chain == "" {
			return fmt.Errorf("model manifest %s[%d] missing chain path", field, i)
		}
		if c.LayerCount <= 0 {
			return fmt.Errorf("model manifest %s[%d] layer_count %d must be positive", field, i, c.LayerCount)
		}
		if c.LayerStart != nextLayer {
			return fmt.Errorf("model manifest %s[%d] layer_start %d != expected contiguous %d", field, i, c.LayerStart, nextLayer)
		}
		nextLayer += c.LayerCount
	}
	if nextLayer != numLayers {
		return fmt.Errorf("model manifest %s covers %d layers, expected num_layers=%d", field, nextLayer, numLayers)
	}
	return nil
}

func validateLMHeadChunks(chunks []LmHeadChunkRef, vocabSize int) error {
	if len(chunks) == 0 {
		return errors.New("model manifest lm_head_chunks must be non-empty")
	}
	nextVocab := 0
	for i, c := range chunks {
		if c.Chain == "" {
			return fmt.Errorf("model manifest lm_head_chunks[%d] missing chain path", i)
		}
		if c.VocabCount <= 0 {
			return fmt.Errorf("model manifest lm_head_chunks[%d] vocab_count %d must be positive", i, c.VocabCount)
		}
		if c.VocabStart != nextVocab {
			return fmt.Errorf("model manifest lm_head_chunks[%d] vocab_start %d != expected contiguous %d", i, c.VocabStart, nextVocab)
		}
		nextVocab += c.VocabCount
	}
	if nextVocab != vocabSize {
		return fmt.Errorf("model manifest lm_head_chunks covers %d vocab entries, expected vocab_size=%d", nextVocab, vocabSize)
	}
	return nil
}

// ParseModelManifest parses a model.json payload, applies defaults (mask_value=-1000.0,
// bos_token_id=-1), records baseDir for relative path resolution, and validates it.
func ParseModelManifest(data []byte, baseDir string) (*ModelManifest, error) {
	m := ModelManifest{
		MaskValue:  DefaultMaskValue,
		BOSTokenID: -1,
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&m); err != nil {
		return nil, fmt.Errorf("parse model manifest: %w", err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return nil, errors.New("parse model manifest: trailing data after JSON object")
	}
	m.BaseDir = baseDir
	if err := m.Validate(); err != nil {
		return nil, err
	}
	return &m, nil
}

// LoadModelManifest reads model.json from modelDirOrFile (either a directory containing
// model.json or a direct path to a manifest JSON file).
func LoadModelManifest(modelDirOrFile string) (*ModelManifest, error) {
	if modelDirOrFile == "" {
		return nil, errors.New("model path must be non-empty")
	}
	path := modelDirOrFile
	if fi, err := os.Stat(path); err == nil && fi.IsDir() {
		path = filepath.Join(path, "model.json")
	}
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read model manifest %q: %w", path, err)
	}
	return ParseModelManifest(raw, filepath.Dir(path))
}
