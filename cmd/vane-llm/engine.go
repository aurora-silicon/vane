package main

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/rand"
	"os"
	"strings"
	"time"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/tokenizer"
)

// EngineOptions configures device selection and surface execution mode for Engine.
type EngineOptions struct {
	Device                  string
	InPlace                 bool
	StreamDecode            bool
	DisableExternalSurfaces bool
}

// GenerateConfig configures autoregressive generation and sampling.
type GenerateConfig struct {
	MaxTokens int
	Sample    SampleParams
	Seed      int64
}

// GenerateResult summarizes one prompt + generation run.
type GenerateResult struct {
	PromptTokens     []int32 `json:"prompt_tokens"`
	GeneratedTokens  []int32 `json:"generated_tokens"`
	Text             string  `json:"text"`
	StopReason       string  `json:"stop_reason"`
	PrefillTokens    int     `json:"prefill_tokens"`
	PrefillMS        float64 `json:"prefill_ms"`
	PrefillExecMS    float64 `json:"prefill_exec_ms,omitempty"`
	DecodeTokens     int     `json:"decode_tokens"`
	DecodeSteps      int     `json:"decode_steps"`
	DecodeMS         float64 `json:"decode_ms"`
	DecodeTokS       float64 `json:"decode_tok_s"`
	DecodeMSPerTok   float64 `json:"decode_ms_per_tok"`
	DecodeLayersMS   float64 `json:"decode_layers_ms,omitempty"`
	FinalNormMS      float64 `json:"final_norm_ms,omitempty"`
	LMHeadExecMS     float64 `json:"lm_head_exec_ms,omitempty"`
	LMHeadSwapMS     float64 `json:"lm_head_swap_ms,omitempty"`
	DecodeSwapMS     float64 `json:"decode_swap_ms,omitempty"`
	PhaseSwapMS      float64 `json:"phase_swap_ms,omitempty"`
	StreamDecode     bool    `json:"stream_decode,omitempty"`
	ExternalSurfaces bool    `json:"external_surfaces,omitempty"`
}

type decodeChunkRuntime struct {
	ref     LayerChunkRef
	chain   *ane.PreparedChain
	inputs  [][]byte
	outputs [][]byte
	kNew    [][]byte
	vNew    [][]byte
	lastUse uint64

	// External-surface / direct-execution bindings (active when e.extDecodeActive).
	extExec        bool
	extXChainedIn  bool
	extPackedSurfs []*ane.ExternalSurface
	extOut         *ane.ExternalSurface
	usesSharedRope bool
	xInSlices      [][]byte
	cosInSlices    [][]byte
	sinInSlices    [][]byte
	maskInSlices   [][]byte
	kInSlices      [][]byte
	vInSlices      [][]byte
	xOutSlice      []byte
	kNewSlices     [][]byte
	vNewSlices     [][]byte
	reqNonNaN      bool
	reqNeNorm      bool
	fp16InputLabel string
}

type prefillChunkRuntime struct {
	ref         LayerChunkRef
	chain       *ane.PreparedChain
	inputs      [][]byte
	outputs     [][]byte
	kCache      [][]byte
	vCache      [][]byte
	kNew        [][]byte
	vNew        [][]byte
	kvHighWater int
}

type lmHeadChunkRuntime struct {
	ref            LmHeadChunkRef
	chain          *ane.PreparedChain
	inputs         [][]byte
	outBuf         []byte
	outs           [][]byte
	extBoundIn     bool
	outSlice       []byte
	reqNonNaN      bool
	reqNeNorm      bool
	fp16InputLabel string
}

// Engine executes autoregressive LLM inference using persistent ANE PreparedChains
// and host-managed KV caches. When a model exceeds the hardware's simultaneous
// loaded-program aperture or memory budget (ENOSPC/ENOMEM on LOAD), Engine
// automatically switches to phase-swapped prefill/decode, ping-pong on-demand
// lm_head streaming, and/or bounded decode-chunk streaming.
type Engine struct {
	tr             ane.Transport
	extTr          ane.ExternalSurfaceTransport
	prepOpts       ane.ChainPrepareOptions
	manifest       *ModelManifest
	tok            *tokenizer.Tokenizer
	embed          []byte
	prefillChunks  []prefillChunkRuntime
	decodeChunks   []decodeChunkRuntime
	finalNormChain *ane.PreparedChain
	lmHeadChunks   []lmHeadChunkRuntime

	// Dynamic residency state when hardware aperture or memory cannot hold all chains at once.
	allowStreamDecode   bool
	phaseSwappedPrefill bool
	streamDecode        bool
	maxResidentDecode   int
	decodeLRUClock      uint64
	streamFinalNorm     bool
	streamLMHead        bool
	maxResidentLMHead   int
	lmHeadReverse       bool
	decodeLoaded        bool
	prefillLoaded       bool
	kvDetached          bool

	// External-surface & H16_EXEC_SYNC chaining state (probed when opts.InPlace).
	extSupported       bool
	extDevPath         string
	extChip            uint32
	extEnabled         bool
	extDecodeActive    bool
	extFinalNorm       bool
	extFinalNormInExt  bool
	extDecChainLM      bool
	extFNChainLM       bool
	extLMHeadActive    bool
	lmAnyReqNonNaN     bool
	lmAnyReqNeNorm     bool
	lmHeadFP16Label    string
	extRopeMask        *ane.ExternalSurface
	extRopeMaskLayout  packedSurfLayout
	extRopeCosSlice    []byte
	extRopeSinSlice    []byte
	extRopeMaskSlice   []byte
	extNormedX         *ane.ExternalSurface
	extLMHeadIn        *ane.ExternalSurface
	finalNormInSlice   []byte
	finalNormOutSlice  []byte
	finalNormReqNonNaN bool
	finalNormReqNeNorm bool
	extFallbackX       []byte
	lmHeadReadScratch  []byte // reusable cached Go-heap buffer for bulk WC lm_head output readback

	// Per-step timing accumulators (populated during PrefillPrompt / Generate).
	prefillExecDur  time.Duration
	decodeLayersDur time.Duration
	finalNormDur    time.Duration
	lmHeadExecDur   time.Duration
	lmHeadSwapDur   time.Duration
	decodeSwapDur   time.Duration
	phaseSwapDur    time.Duration

	cosTable []uint16
	sinTable []uint16
	maskFP16 uint16

	// Persistent KV caches [num_layers], each [1, H_kv, ctx_len-1, head_dim].
	kCache [][]byte
	vCache [][]byte

	// Incremental FP16 KV-cache validation state (avoids reading back WC dma-buf
	// KV caches on every decode step while preserving PreparedChain.StepInto parity).
	kvInvalidErr     []error
	kvLayerReqNonNaN []bool
	kvLayerReqNeNorm []bool
	kvKLabels        []string
	kvVLabels        []string
	kvRowScratch     []byte // reusable cached Go-heap scratch [numKVHeads * 2 * headDim]
	fp16Buf1         [1][]byte
	fp16Buf3         [3][]byte

	// Reusable step buffers (zero per-token heap allocations during decode).
	xBufA        []byte
	xBufB        []byte
	cosStep      []byte
	sinStep      []byte
	maskStep     []byte
	finalNormIn  [][]byte
	finalNormOut [][]byte

	// Reusable prefill buffers (allocated only when manifest.HasPrefill()).
	xPreA   []byte
	xPreB   []byte
	cosPre  []byte
	sinPre  []byte
	maskPre []byte

	logits []float32
	pos    int
	closed bool
}

// canonicalizeFP16 maps IEEE-754 binary16 -0.0 (0x8000) to +0.0 (0x0000) so
// ANE chains with requires_ne_norm_inputs=true never reject negative-zero inputs.
func canonicalizeFP16(u uint16) uint16 {
	if u == fp16.NegZero {
		return fp16.PosZero
	}
	return u
}

func canonicalizeFP16Bytes(buf []byte) {
	for i := 0; i+1 < len(buf); i += 2 {
		if buf[i] == 0x00 && buf[i+1] == 0x80 {
			buf[i+1] = 0x00
		}
	}
}

// BuildRoPETable precomputes FP16 cosine and sine tables of shape [ctxLen, headDim/2],
// canonicalizing -0.0 (0x8000) to +0.0 (0x0000).
func BuildRoPETable(ctxLen, headDim int, ropeTheta float64) (cosTable, sinTable []uint16) {
	half := headDim / 2
	invFreq := make([]float64, half)
	for j := 0; j < half; j++ {
		invFreq[j] = 1.0 / math.Pow(ropeTheta, float64(2*j)/float64(headDim))
	}
	cosTable = make([]uint16, ctxLen*half)
	sinTable = make([]uint16, ctxLen*half)
	for pos := 0; pos < ctxLen; pos++ {
		base := pos * half
		p := float64(pos)
		for j := 0; j < half; j++ {
			angle := p * invFreq[j]
			cosTable[base+j] = canonicalizeFP16(fp16.FromFloat32(float32(math.Cos(angle))))
			sinTable[base+j] = canonicalizeFP16(fp16.FromFloat32(float32(math.Sin(angle))))
		}
	}
	return cosTable, sinTable
}

// PackEmbedDecode packs a single token's FP16 embedding into a [1, D, 1, 1] ANE surface,
// canonicalizing -0.0 (0x8000) to +0.0 (0x0000).
func PackEmbedDecode(dst []byte, embed []byte, tokenID int32, hiddenSize int) error {
	if tokenID < 0 {
		return fmt.Errorf("token id %d out of range", tokenID)
	}
	rowBytes := hiddenSize * 2
	srcOff := int(tokenID) * rowBytes
	if srcOff+rowBytes > len(embed) {
		return fmt.Errorf("token id %d exceeds embedding table (%d bytes)", tokenID, len(embed))
	}
	wantDst := SurfSpan(hiddenSize, 1, 1)
	if len(dst) != wantDst {
		return fmt.Errorf("decode x buffer size %d != expected %d", len(dst), wantDst)
	}
	clear(dst)
	for d := 0; d < hiddenSize; d++ {
		dstOff := d * RowAlignBytes
		lo := embed[srcOff+2*d]
		hi := embed[srcOff+2*d+1]
		if lo == 0x00 && hi == 0x80 {
			hi = 0x00
		}
		dst[dstOff] = lo
		dst[dstOff+1] = hi
	}
	return nil
}

// PackEmbedPrefill packs W token embeddings into a [1, D, 1, W] ANE surface,
// canonicalizing -0.0 (0x8000) to +0.0 (0x0000).
func PackEmbedPrefill(dst []byte, embed []byte, tokenIDs []int32, hiddenSize int) error {
	w := len(tokenIDs)
	if w <= 0 {
		return errors.New("prefill token slice must be non-empty")
	}
	wantDst := SurfSpan(hiddenSize, 1, w)
	if len(dst) != wantDst {
		return fmt.Errorf("prefill x buffer size %d != expected %d", len(dst), wantDst)
	}
	rowBytes := hiddenSize * 2
	rowStride := SurfRow(w)
	clear(dst)
	for t, id := range tokenIDs {
		if id < 0 {
			return fmt.Errorf("prefill token[%d] id %d out of range", t, id)
		}
		srcOff := int(id) * rowBytes
		if srcOff+rowBytes > len(embed) {
			return fmt.Errorf("prefill token[%d] id %d exceeds embedding table (%d bytes)", t, id, len(embed))
		}
		for d := 0; d < hiddenSize; d++ {
			dstOff := d*rowStride + 2*t
			lo := embed[srcOff+2*d]
			hi := embed[srcOff+2*d+1]
			if lo == 0x00 && hi == 0x80 {
				hi = 0x00
			}
			dst[dstOff] = lo
			dst[dstOff+1] = hi
		}
	}
	return nil
}

// PackRoPEDecode packs cos/sin for one position into [1, 1, headDim/2, 1] ANE surfaces.
func PackRoPEDecode(cosDst, sinDst []byte, cosTable, sinTable []uint16, pos, headDim int) {
	half := headDim / 2
	clear(cosDst)
	clear(sinDst)
	base := pos * half
	for j := 0; j < half; j++ {
		off := j * RowAlignBytes
		binary.LittleEndian.PutUint16(cosDst[off:], cosTable[base+j])
		binary.LittleEndian.PutUint16(sinDst[off:], sinTable[base+j])
	}
}

// PackRoPEPrefill packs cos/sin for positions [startPos, startPos+width) into
// [1, 1, headDim/2, width] ANE surfaces.
func PackRoPEPrefill(cosDst, sinDst []byte, cosTable, sinTable []uint16, startPos, width, headDim int) {
	half := headDim / 2
	rowStride := SurfRow(width)
	clear(cosDst)
	clear(sinDst)
	for t := 0; t < width; t++ {
		base := (startPos + t) * half
		for j := 0; j < half; j++ {
			off := j*rowStride + 2*t
			binary.LittleEndian.PutUint16(cosDst[off:], cosTable[base+j])
			binary.LittleEndian.PutUint16(sinDst[off:], sinTable[base+j])
		}
	}
}

// FillDecodeMask builds the [1, 1, 1, ctxLen] causal attention mask for decode position pos:
// 0.0 at [0..pos-1] and ctxLen-1, maskFP16 at [pos..ctxLen-2].
func FillDecodeMask(dst []byte, pos, ctxLen int, maskFP16 uint16) {
	maskFP16 = canonicalizeFP16(maskFP16)
	clear(dst)
	for col := pos; col < ctxLen-1; col++ {
		binary.LittleEndian.PutUint16(dst[2*col:], maskFP16)
	}
}

// FillPrefillMask builds the [1, 1, prefillLen, ctxLen] causal attention mask starting
// at cache position p0 (with P_pre = ctxLen - prefillLen):
// row r in 0..prefillLen-1 has 0.0 at [0..p0-1] and [P_pre..P_pre+r], maskFP16 elsewhere.
func FillPrefillMask(dst []byte, p0, prefillLen, ctxLen int, maskFP16 uint16) {
	maskFP16 = canonicalizeFP16(maskFP16)
	pPre := ctxLen - prefillLen
	rowStride := SurfRow(ctxLen)
	clear(dst)
	for r := 0; r < prefillLen; r++ {
		rowOff := r * rowStride
		for col := p0; col < pPre; col++ {
			binary.LittleEndian.PutUint16(dst[rowOff+2*col:], maskFP16)
		}
		for col := pPre + r + 1; col < ctxLen; col++ {
			binary.LittleEndian.PutUint16(dst[rowOff+2*col:], maskFP16)
		}
	}
}

// WriteKVDecodeSlot writes one newly computed KV token [1, H_kv, 1, headDim] into slot pos
// of the persistent KV cache [1, H_kv, cacheSlots, headDim]. No-op when pos >= cacheSlots.
func WriteKVDecodeSlot(cache, newKV []byte, pos, numKVHeads, cacheSlots, headDim int) {
	if pos < 0 || pos >= cacheSlots {
		return
	}
	rowStride := SurfRow(headDim)
	cachePlane := SurfPlane(cacheSlots, headDim)
	copyBytes := 2 * headDim
	for h := 0; h < numKVHeads; h++ {
		srcOff := h * rowStride
		dstOff := h*cachePlane + pos*rowStride
		copy(cache[dstOff:dstOff+copyBytes], newKV[srcOff:srcOff+copyBytes])
	}
}

// CopyKVCacheRowsToPrefill copies populated prefix rows [0..rows-1] from the persistent
// KV cache [1, H_kv, persistSlots, headDim] into a prefill KV cache buffer
// [1, H_kv, prefillSlots, headDim]. It is a no-op when rows <= 0.
func CopyKVCacheRowsToPrefill(prefillCache, persistCache []byte, numKVHeads, persistSlots, prefillSlots, rows, headDim int) {
	if rows <= 0 {
		return
	}
	if rows > prefillSlots {
		rows = prefillSlots
	}
	if rows > persistSlots {
		rows = persistSlots
	}
	rowStride := SurfRow(headDim)
	srcPlane := SurfPlane(persistSlots, headDim)
	dstPlane := SurfPlane(prefillSlots, headDim)
	copyBytes := rows * rowStride
	for h := 0; h < numKVHeads; h++ {
		copy(prefillCache[h*dstPlane:h*dstPlane+copyBytes], persistCache[h*srcPlane:h*srcPlane+copyBytes])
	}
}

// CopyKVCacheToPrefill copies prefix rows [0..prefillSlots-1] from the persistent KV cache
// [1, H_kv, persistSlots, headDim] into a prefill KV cache buffer [1, H_kv, prefillSlots, headDim].
func CopyKVCacheToPrefill(prefillCache, persistCache []byte, numKVHeads, persistSlots, prefillSlots, headDim int) {
	CopyKVCacheRowsToPrefill(prefillCache, persistCache, numKVHeads, persistSlots, prefillSlots, prefillSlots, headDim)
}

func clearKVCacheRows(buf []byte, numKVHeads, slots, fromRow, toRow, headDim int) {
	if fromRow < 0 {
		fromRow = 0
	}
	if toRow > slots {
		toRow = slots
	}
	if fromRow >= toRow {
		return
	}
	rowStride := SurfRow(headDim)
	plane := SurfPlane(slots, headDim)
	clearBytes := (toRow - fromRow) * rowStride
	for h := 0; h < numKVHeads; h++ {
		off := h*plane + fromRow*rowStride
		clear(buf[off : off+clearBytes])
	}
}

// WriteKVPrefillSlots copies up to prefillLen rows from prefillNew [1, H_kv, prefillLen, headDim]
// into persistent KV cache rows [p0 .. min(p0+prefillLen, persistSlots)-1].
func WriteKVPrefillSlots(persistCache, prefillNew []byte, p0, prefillLen, numKVHeads, persistSlots, headDim int) {
	if p0 < 0 || p0 >= persistSlots {
		return
	}
	rowsToWrite := prefillLen
	if p0+rowsToWrite > persistSlots {
		rowsToWrite = persistSlots - p0
	}
	rowStride := SurfRow(headDim)
	dstPlane := SurfPlane(persistSlots, headDim)
	srcPlane := SurfPlane(prefillLen, headDim)
	copyBytes := 2 * headDim
	for h := 0; h < numKVHeads; h++ {
		for r := 0; r < rowsToWrite; r++ {
			srcOff := h*srcPlane + r*rowStride
			dstOff := h*dstPlane + (p0+r)*rowStride
			copy(persistCache[dstOff:dstOff+copyBytes], prefillNew[srcOff:srcOff+copyBytes])
		}
	}
}

// ExtractLastPrefillToken extracts token column prefillLen-1 from a [1, D, 1, prefillLen]
// prefill hidden-state surface into a [1, D, 1, 1] decode hidden-state surface.
func ExtractLastPrefillToken(dst, src []byte, hiddenSize, prefillLen int) {
	clear(dst)
	srcRow := SurfRow(prefillLen)
	colOff := 2 * (prefillLen - 1)
	for d := 0; d < hiddenSize; d++ {
		dstOff := d * RowAlignBytes
		dst[dstOff] = src[d*srcRow+colOff]
		dst[dstOff+1] = src[d*srcRow+colOff+1]
	}
}

// UnpackLMHeadChunk unpacks FP16 logits from a [1, vocabCount, 1, 1] ANE surface
// into logits[vocabStart : vocabStart+vocabCount].
func UnpackLMHeadChunk(logits []float32, chunkOut []byte, vocabStart, vocabCount int) {
	for v := 0; v < vocabCount; v++ {
		u := binary.LittleEndian.Uint16(chunkOut[v*RowAlignBytes:])
		logits[vocabStart+v] = fp16.ToFloat32(u)
	}
}

// unpackLMHeadChunkFromDevice streams a [1, vocabCount, 1, 1] ANE output surface from
// Write-Combining (WC) dma-buf memory in one contiguous bulk copy into cached Go-heap
// scratch before unpacking FP16 logits into e.logits[vocabStart : vocabStart+vocabCount].
// This avoids vocabCount separate uncached 2-byte WC loads on ARM64.
func (e *Engine) unpackLMHeadChunkFromDevice(chunkOut []byte, vocabStart, vocabCount int) {
	if vocabCount <= 0 {
		return
	}
	need := SurfSpan(vocabCount, 1, 1)
	if len(chunkOut) < need {
		need = len(chunkOut)
	}
	if len(e.lmHeadReadScratch) < need {
		e.lmHeadReadScratch = make([]byte, need)
	}
	scratch := e.lmHeadReadScratch[:need]
	copy(scratch, chunkOut[:need])
	UnpackLMHeadChunk(e.logits, scratch, vocabStart, vocabCount)
}

// OpenEngine loads a model directory, validates all assets and chain surface contracts,
// prepares persistent ANE decode chains, and pre-allocates KV-cache and step buffers.
// Prefill chains are validated on disk and loaded lazily on first PrefillStep.
func OpenEngine(tr ane.Transport, modelPath string, opts EngineOptions) (*Engine, error) {
	if tr == nil {
		return nil, errors.New("nil ane.Transport")
	}
	manifest, err := LoadModelManifest(modelPath)
	if err != nil {
		return nil, err
	}
	tok, err := tokenizer.Load(manifest.ResolvePath(manifest.TokenizerPath))
	if err != nil {
		return nil, err
	}
	embedPath := manifest.ResolvePath(manifest.EmbedPath)
	embed, err := os.ReadFile(embedPath)
	if err != nil {
		return nil, fmt.Errorf("read embed table %q: %w", embedPath, err)
	}
	wantEmbedBytes := manifest.VocabSize * manifest.HiddenSize * 2
	if len(embed) != wantEmbedBytes {
		return nil, fmt.Errorf("embed table %q size %d != expected vocab_size*hidden_size*2 (%d)", embedPath, len(embed), wantEmbedBytes)
	}
	canonicalizeFP16Bytes(embed)

	// Validate prefill chain manifests and declared shapes on disk eagerly (no ANE LOAD or
	// memory allocation) so missing/corrupt prefill bundles fail fast while loading stays lazy.
	if manifest.HasPrefill() {
		wp := manifest.PrefillLen
		preGeom := layerChunkGeom{
			xBytes:       SurfSpan(manifest.HiddenSize, 1, wp),
			ropeBytes:    SurfSpan(manifest.HeadDim/2, 1, wp),
			maskBytes:    SurfSpan(1, wp, manifest.CtxLen),
			kvCacheBytes: SurfSpan(manifest.NumKVHeads, manifest.CtxLen-wp, manifest.HeadDim),
			kvNewBytes:   SurfSpan(manifest.NumKVHeads, wp, manifest.HeadDim),
		}
		for ci, ref := range manifest.PrefillChunks {
			p := manifest.ResolvePath(ref.Chain)
			cm, err := ane.LoadChainManifest(p)
			if err != nil {
				return nil, fmt.Errorf("prefill_chunks[%d] load chain manifest %q: %w", ci, p, err)
			}
			wantIn, wantOut := preGeom.ioSizes(ref.LayerCount)
			if cm.EffectiveKind() != ane.ChainKindDAG {
				return nil, fmt.Errorf("prefill_chunks[%d] kind %q unsupported (expected %q)", ci, cm.EffectiveKind(), ane.ChainKindDAG)
			}
			if len(cm.Inputs) != len(wantIn) {
				return nil, fmt.Errorf("prefill_chunks[%d] input count %d != expected %d", ci, len(cm.Inputs), len(wantIn))
			}
			for i, want := range wantIn {
				if cm.Inputs[i].Bytes > 0 && cm.Inputs[i].Bytes != want {
					return nil, fmt.Errorf("prefill_chunks[%d] input[%d] size %d != expected %d", ci, i, cm.Inputs[i].Bytes, want)
				}
			}
			if len(cm.Outputs) != len(wantOut) {
				return nil, fmt.Errorf("prefill_chunks[%d] output count %d != expected %d", ci, len(cm.Outputs), len(wantOut))
			}
		}
	}

	wrappedTr := wrapTransportForLoadErrors(tr)
	extTr, _ := wrappedTr.(ane.ExternalSurfaceTransport)
	extSup, extDev, extChip, err := probeExternalSupport(wrappedTr, manifest, opts)
	if err != nil {
		return nil, err
	}

	prepOpts := ane.ChainPrepareOptions{
		Device:  opts.Device,
		InPlace: opts.InPlace,
	}

	e := &Engine{
		tr:                wrappedTr,
		extTr:             extTr,
		prepOpts:          prepOpts,
		manifest:          manifest,
		tok:               tok,
		embed:             embed,
		allowStreamDecode: opts.StreamDecode,
		extSupported:      extSup,
		extDevPath:        extDev,
		extChip:           extChip,
		maskFP16:          canonicalizeFP16(fp16.FromFloat32(manifest.EffectiveMaskValue())),
		kCache:            make([][]byte, manifest.NumLayers),
		vCache:            make([][]byte, manifest.NumLayers),
		kvInvalidErr:      make([]error, manifest.NumLayers),
		kvLayerReqNonNaN:  make([]bool, manifest.NumLayers),
		kvLayerReqNeNorm:  make([]bool, manifest.NumLayers),
		kvKLabels:         make([]string, manifest.NumLayers),
		kvVLabels:         make([]string, manifest.NumLayers),
		kvRowScratch:      make([]byte, manifest.NumKVHeads*2*manifest.HeadDim),
		logits:            make([]float32, manifest.VocabSize),
	}
	for layer := 0; layer < manifest.NumLayers; layer++ {
		e.kvKLabels[layer] = fmt.Sprintf("k_cache layer %d", layer)
		e.kvVLabels[layer] = fmt.Sprintf("v_cache layer %d", layer)
	}
	ok := false
	defer func() {
		if !ok {
			e.Close()
		}
	}()

	decGeom := e.decodeGeom()
	e.xBufA = make([]byte, decGeom.xBytes)
	e.xBufB = make([]byte, decGeom.xBytes)
	e.cosStep = make([]byte, decGeom.ropeBytes)
	e.sinStep = make([]byte, decGeom.ropeBytes)
	e.maskStep = make([]byte, decGeom.maskBytes)
	e.cosTable, e.sinTable = BuildRoPETable(manifest.CtxLen, manifest.HeadDim, manifest.RopeTheta)

	if manifest.FinalNormChain != "" {
		e.finalNormIn = make([][]byte, 1)
		e.finalNormOut = make([][]byte, 1)
	}

	// Pre-allocate prefill scratch buffers if manifest declares prefill chunks.
	if manifest.HasPrefill() {
		preGeom := e.prefillGeom()
		e.xPreA = make([]byte, preGeom.xBytes)
		e.xPreB = make([]byte, preGeom.xBytes)
		e.cosPre = make([]byte, preGeom.ropeBytes)
		e.sinPre = make([]byte, preGeom.ropeBytes)
		e.maskPre = make([]byte, preGeom.maskBytes)
	}

	// Initialize runtime descriptors for decode_chunks and lm_head_chunks.
	e.decodeChunks = make([]decodeChunkRuntime, len(manifest.DecodeChunks))
	for ci, ref := range manifest.DecodeChunks {
		L := ref.LayerCount
		dc := decodeChunkRuntime{
			ref:            ref,
			inputs:         make([][]byte, 4+2*L),
			outputs:        make([][]byte, 1+2*L),
			kNew:           make([][]byte, L),
			vNew:           make([][]byte, L),
			fp16InputLabel: fmt.Sprintf("decode_chunks[%d] input", ci),
		}
		dc.inputs[1] = e.cosStep
		dc.inputs[2] = e.sinStep
		dc.inputs[3] = e.maskStep
		for k := 0; k < L; k++ {
			dc.kNew[k] = make([]byte, decGeom.kvNewBytes)
			dc.vNew[k] = make([]byte, decGeom.kvNewBytes)
			dc.outputs[1+2*k] = dc.kNew[k]
			dc.outputs[2+2*k] = dc.vNew[k]
		}
		e.decodeChunks[ci] = dc
	}

	maxLMOutBytes := 0
	e.lmHeadChunks = make([]lmHeadChunkRuntime, len(manifest.LMHeadChunks))
	for ci, ref := range manifest.LMHeadChunks {
		outBytes := SurfSpan(ref.VocabCount, 1, 1)
		if outBytes > maxLMOutBytes {
			maxLMOutBytes = outBytes
		}
		outBuf := make([]byte, outBytes)
		e.lmHeadChunks[ci] = lmHeadChunkRuntime{
			ref:            ref,
			inputs:         make([][]byte, 1),
			outBuf:         outBuf,
			outs:           [][]byte{outBuf},
			fp16InputLabel: fmt.Sprintf("lm_head_chunks[%d] input", ci),
		}
	}
	if maxLMOutBytes > 0 {
		e.lmHeadReadScratch = make([]byte, maxLMOutBytes)
	}

	// Fast path: external-surface zero-copy inter-chunk chaining & H16_EXEC_SYNC when supported.
	if e.extSupported {
		usedExt, extErr := e.loadDecodePhaseExternal()
		if extErr == nil && usedExt {
			if e.maxResidentDecode == 0 {
				e.maxResidentDecode = len(e.decodeChunks)
			}
			ok = true
			return e, nil
		}
		if extErr != nil && isFatalExternalDecodeErr(extErr) {
			return nil, extErr
		}
		// Disable external surfaces after fallback (capacity, unsupported ioctl/flags,
		// or ineligible manifest) so subsequent phase swaps do not repeatedly retry
		// and roll back external setup.
		e.extSupported = false
	}

	// Standard path: prepare decode chunks and bind persistent KV caches (exploiting InputSlice
	// when available). On LOAD ENOMEM (or ENOSPC when opts.StreamDecode is set), switch to
	// bounded streamDecode with heap-backed KV caches.
	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		L := dc.ref.LayerCount
		if !e.streamDecode {
			wantIn, wantOut := decGeom.ioSizes(L)
			label := fmt.Sprintf("decode_chunks[%d]", ci)
			pc, err := prepareAndCheckChain(e.tr, manifest.ResolvePath(dc.ref.Chain), prepOpts, label, wantIn, wantOut)
			if err != nil {
				if e.canFallbackToStreamDecode(err) && ci > 0 {
					e.streamDecode = true
					e.maxResidentDecode = ci
					if manifest.HasPrefill() {
						e.phaseSwappedPrefill = true
					}
					e.detachDecodeKVCaches(decGeom.kvCacheBytes)
				} else {
					return nil, err
				}
			} else {
				dc.chain = pc
				e.decodeLRUClock++
				dc.lastUse = e.decodeLRUClock
				for k := 0; k < L; k++ {
					layer := dc.ref.LayerStart + k
					e.kCache[layer] = bindOrAllocInputSurface(pc, 4+2*k, decGeom.kvCacheBytes)
					e.vCache[layer] = bindOrAllocInputSurface(pc, 5+2*k, decGeom.kvCacheBytes)
					dc.inputs[4+2*k] = e.kCache[layer]
					dc.inputs[5+2*k] = e.vCache[layer]
				}
			}
		}
		if e.streamDecode {
			for k := 0; k < L; k++ {
				layer := dc.ref.LayerStart + k
				if e.kCache[layer] == nil {
					e.kCache[layer] = make([]byte, decGeom.kvCacheBytes)
				}
				if e.vCache[layer] == nil {
					e.vCache[layer] = make([]byte, decGeom.kvCacheBytes)
				}
				dc.inputs[4+2*k] = e.kCache[layer]
				dc.inputs[5+2*k] = e.vCache[layer]
			}
		}
	}
	if !e.streamDecode {
		e.maxResidentDecode = len(e.decodeChunks)
	}
	e.decodeLoaded = true

	// Prepare optional final_norm_chain (evicting decode chunks only when streamDecode
	// fallback is permitted).
	if manifest.FinalNormChain != "" {
		fnPath := manifest.ResolvePath(manifest.FinalNormChain)
		for {
			pc, err := prepareAndCheckChain(e.tr, fnPath, prepOpts, "final_norm_chain", []int{decGeom.xBytes}, []int{decGeom.xBytes})
			if err == nil {
				e.finalNormChain = pc
				break
			}
			if e.canFallbackToStreamDecode(err) {
				if !e.streamDecode {
					e.streamDecode = true
					if manifest.HasPrefill() {
						e.phaseSwappedPrefill = true
					}
					e.detachDecodeKVCaches(decGeom.kvCacheBytes)
				}
				evicted, evErr := e.evictFurthestDecodeChunk(-1)
				if evErr != nil {
					return nil, fmt.Errorf("evict decode chunk for final_norm_chain: %w", evErr)
				}
				if evicted {
					openDec := 0
					for j := range e.decodeChunks {
						if e.decodeChunks[j].chain != nil {
							openDec++
						}
					}
					e.maxResidentDecode = max(1, openDec)
					continue
				}
			}
			return nil, err
		}
	}

	// Prepare lm_head_chunks. On load capacity error: switch lm_head to ping-pong on-demand
	// streaming when ci > 0, or fall back to streamDecode on ci == 0 when permitted.
	for ci := range e.lmHeadChunks {
		if e.streamLMHead {
			break
		}
		ch := &e.lmHeadChunks[ci]
		outBytes := SurfSpan(ch.ref.VocabCount, 1, 1)
		label := fmt.Sprintf("lm_head_chunks[%d]", ci)
		lmPath := manifest.ResolvePath(ch.ref.Chain)
		for {
			pc, err := prepareAndCheckChain(e.tr, lmPath, prepOpts, label, []int{decGeom.xBytes}, []int{outBytes})
			if err == nil {
				ch.chain = pc
				break
			}
			if isLoadCapacityErr(err) && ci > 0 {
				e.streamLMHead = true
				e.maxResidentLMHead = ci
				if manifest.HasPrefill() {
					e.phaseSwappedPrefill = true
				}
				break
			}
			if ci == 0 && e.canFallbackToStreamDecode(err) {
				if !e.streamDecode {
					e.streamDecode = true
					if manifest.HasPrefill() {
						e.phaseSwappedPrefill = true
					}
					e.detachDecodeKVCaches(decGeom.kvCacheBytes)
				}
				if e.finalNormChain != nil {
					var closeErr error
					closeChain(&e.finalNormChain, &closeErr)
					if closeErr != nil {
						return nil, fmt.Errorf("evict final_norm for %s: %w", label, closeErr)
					}
					e.streamFinalNorm = true
					continue
				}
				evicted, evErr := e.evictFurthestDecodeChunk(-1)
				if evErr != nil {
					return nil, fmt.Errorf("evict decode chunk for %s: %w", label, evErr)
				}
				if evicted {
					openDec := 0
					for j := range e.decodeChunks {
						if e.decodeChunks[j].chain != nil {
							openDec++
						}
					}
					e.maxResidentDecode = max(1, openDec)
					continue
				}
			}
			return nil, err
		}
	}
	if !e.streamLMHead {
		e.maxResidentLMHead = len(e.lmHeadChunks)
	}

	if e.phaseSwappedPrefill {
		e.detachDecodeKVCaches(decGeom.kvCacheBytes)
	}

	ok = true
	return e, nil
}

// Manifest returns the loaded ModelManifest.
func (e *Engine) Manifest() *ModelManifest {
	if e == nil {
		return nil
	}
	return e.manifest
}

// Tokenizer returns the loaded Tokenizer.
func (e *Engine) Tokenizer() *tokenizer.Tokenizer {
	if e == nil {
		return nil
	}
	return e.tok
}

// Pos returns the current KV-cache token position.
func (e *Engine) Pos() int {
	if e == nil {
		return 0
	}
	return e.pos
}

// LastLogits returns the float32 logit vector from the most recent ComputeLogits call.
func (e *Engine) LastLogits() []float32 {
	if e == nil {
		return nil
	}
	return e.logits
}

// Reset zeroes all persistent KV caches and resets the sequence position to 0.
func (e *Engine) Reset() {
	if e == nil || e.closed {
		return
	}
	for i := range e.kCache {
		clear(e.kCache[i])
	}
	for i := range e.vCache {
		clear(e.vCache[i])
	}
	clear(e.kvInvalidErr)
	if e.prefillLoaded {
		Ppre := e.manifest.CtxLen - e.manifest.PrefillLen
		for ci := range e.prefillChunks {
			ch := &e.prefillChunks[ci]
			if ch.kvHighWater > 0 {
				for k := 0; k < ch.ref.LayerCount; k++ {
					clearKVCacheRows(ch.kCache[k], e.manifest.NumKVHeads, Ppre, 0, ch.kvHighWater, e.manifest.HeadDim)
					clearKVCacheRows(ch.vCache[k], e.manifest.NumKVHeads, Ppre, 0, ch.kvHighWater, e.manifest.HeadDim)
				}
				ch.kvHighWater = 0
			}
		}
	}
	e.pos = 0
}

// PrefillStep executes one W_p-token prefill block across all prefill_chunks at e.pos,
// writes the resulting K/V rows into the persistent KV cache, and advances e.pos by W_p.
// Returns the final prefill hidden-state surface [1, D, 1, W_p].
func (e *Engine) PrefillStep(tokens []int32) ([]byte, error) {
	if e == nil || e.closed {
		return nil, errors.New("engine is closed")
	}
	if !e.manifest.HasPrefill() {
		return nil, errors.New("model has no prefill_chunks configured")
	}
	Wp := e.manifest.PrefillLen
	if len(tokens) != Wp {
		return nil, fmt.Errorf("prefill step requires exactly %d tokens, got %d", Wp, len(tokens))
	}
	if e.pos+Wp > e.manifest.CtxLen {
		return nil, fmt.Errorf("prefill step at pos=%d width=%d exceeds ctx_len=%d", e.pos, Wp, e.manifest.CtxLen)
	}

	if err := e.ensurePrefillPhase(); err != nil {
		return nil, err
	}

	tExec := time.Now()
	p0 := e.pos
	P := e.manifest.CtxLen - 1
	Ppre := e.manifest.CtxLen - Wp

	if err := PackEmbedPrefill(e.xPreA, e.embed, tokens, e.manifest.HiddenSize); err != nil {
		return nil, err
	}
	PackRoPEPrefill(e.cosPre, e.sinPre, e.cosTable, e.sinTable, p0, Wp, e.manifest.HeadDim)
	FillPrefillMask(e.maskPre, p0, Wp, e.manifest.CtxLen, e.maskFP16)

	curIn, curOut := e.xPreA, e.xPreB
	for ci := range e.prefillChunks {
		ch := &e.prefillChunks[ci]
		L := ch.ref.LayerCount
		if ch.kvHighWater > p0 {
			for k := 0; k < L; k++ {
				clearKVCacheRows(ch.kCache[k], e.manifest.NumKVHeads, Ppre, p0, ch.kvHighWater, e.manifest.HeadDim)
				clearKVCacheRows(ch.vCache[k], e.manifest.NumKVHeads, Ppre, p0, ch.kvHighWater, e.manifest.HeadDim)
			}
			ch.kvHighWater = p0
		}
		if p0 > 0 {
			for k := 0; k < L; k++ {
				layer := ch.ref.LayerStart + k
				CopyKVCacheRowsToPrefill(ch.kCache[k], e.kCache[layer], e.manifest.NumKVHeads, P, Ppre, p0, e.manifest.HeadDim)
				CopyKVCacheRowsToPrefill(ch.vCache[k], e.vCache[layer], e.manifest.NumKVHeads, P, Ppre, p0, e.manifest.HeadDim)
			}
			if p0 > ch.kvHighWater {
				ch.kvHighWater = p0
			}
		}
		ch.inputs[0] = curIn
		ch.outputs[0] = curOut
		if _, err := ch.chain.StepInto(ch.inputs, ch.outputs); err != nil {
			return nil, fmt.Errorf("prefill_chunks[%d] step at pos=%d: %w", ci, p0, err)
		}
		for k := 0; k < L; k++ {
			layer := ch.ref.LayerStart + k
			e.validatePrefillKVForDecode(layer, ch.kNew[k], ch.vNew[k], p0, Wp, P)
			WriteKVPrefillSlots(e.kCache[layer], ch.kNew[k], p0, Wp, e.manifest.NumKVHeads, P, e.manifest.HeadDim)
			WriteKVPrefillSlots(e.vCache[layer], ch.vNew[k], p0, Wp, e.manifest.NumKVHeads, P, e.manifest.HeadDim)
		}
		curIn, curOut = curOut, curIn
	}
	e.prefillExecDur += time.Since(tExec)

	e.pos += Wp
	return curIn, nil
}

// DecodeLayersStep executes one single-token forward pass through all decode_chunks at e.pos,
// writes the newly computed K/V slot into the persistent KV cache, and advances e.pos by 1.
// Returns the final hidden-state surface [1, D, 1, 1].
func (e *Engine) DecodeLayersStep(tokenID int32) ([]byte, error) {
	if e == nil || e.closed {
		return nil, errors.New("engine is closed")
	}
	if e.pos >= e.manifest.CtxLen {
		return nil, fmt.Errorf("decode step at pos=%d exceeds ctx_len=%d", e.pos, e.manifest.CtxLen)
	}
	if err := e.ensureDecodePhase(); err != nil {
		return nil, err
	}
	if e.extDecodeActive {
		return e.decodeLayersStepExternal(tokenID)
	}

	tLayers := time.Now()
	pos := e.pos
	P := e.manifest.CtxLen - 1

	if err := PackEmbedDecode(e.xBufA, e.embed, tokenID, e.manifest.HiddenSize); err != nil {
		return nil, err
	}
	PackRoPEDecode(e.cosStep, e.sinStep, e.cosTable, e.sinTable, pos, e.manifest.HeadDim)
	FillDecodeMask(e.maskStep, pos, e.manifest.CtxLen, e.maskFP16)

	curIn, curOut := e.xBufA, e.xBufB
	for ci := range e.decodeChunks {
		if err := e.ensureDecodeChunkLoaded(ci); err != nil {
			return nil, err
		}
		ch := &e.decodeChunks[ci]
		for k := 0; k < ch.ref.LayerCount; k++ {
			layer := ch.ref.LayerStart + k
			if err := e.kvInvalidErr[layer]; err != nil {
				return nil, fmt.Errorf("decode_chunks[%d] at pos=%d: %w", ci, pos, err)
			}
		}
		ch.inputs[0] = curIn
		ch.outputs[0] = curOut
		if _, err := ch.chain.StepInto(ch.inputs, ch.outputs); err != nil {
			return nil, fmt.Errorf("decode_chunks[%d] step at pos=%d: %w", ci, pos, err)
		}
		if pos < P {
			for k := 0; k < ch.ref.LayerCount; k++ {
				layer := ch.ref.LayerStart + k
				e.kvLayerReqNonNaN[layer] = false
				e.kvLayerReqNeNorm[layer] = false
				WriteKVDecodeSlot(e.kCache[layer], ch.kNew[k], pos, e.manifest.NumKVHeads, P, e.manifest.HeadDim)
				WriteKVDecodeSlot(e.vCache[layer], ch.vNew[k], pos, e.manifest.NumKVHeads, P, e.manifest.HeadDim)
			}
		}
		curIn, curOut = curOut, curIn
	}
	e.decodeLayersDur += time.Since(tLayers)

	e.pos++
	return curIn, nil
}

// ComputeLogits runs the optional final_norm_chain and all lm_head_chunks on hidden state
// xHidden ([1, D, 1, 1]) and returns the full float32 logits vector of length vocab_size.
func (e *Engine) ComputeLogits(xHidden []byte) ([]float32, error) {
	if e == nil || e.closed {
		return nil, errors.New("engine is closed")
	}
	wantBytes := SurfSpan(e.manifest.HiddenSize, 1, 1)
	if len(xHidden) != wantBytes {
		return nil, fmt.Errorf("ComputeLogits: xHidden len %d != expected %d", len(xHidden), wantBytes)
	}
	if err := e.ensureDecodePhase(); err != nil {
		return nil, err
	}
	if e.extFinalNorm || e.extLMHeadActive {
		return e.execLogitsWithFence(-1, xHidden, false, nil)
	}

	normed := xHidden
	if e.manifest.FinalNormChain != "" {
		if err := e.ensureFinalNormLoaded(&normed); err != nil {
			return nil, err
		}
		tFN := time.Now()
		// Pick the ping-pong buffer not aliasing normed.
		dst := e.xBufB
		if len(normed) > 0 && &normed[0] == &e.xBufB[0] {
			dst = e.xBufA
		}
		e.finalNormIn[0] = normed
		e.finalNormOut[0] = dst
		if _, err := e.finalNormChain.StepInto(e.finalNormIn, e.finalNormOut); err != nil {
			return nil, fmt.Errorf("final_norm_chain step: %w", err)
		}
		e.finalNormDur += time.Since(tFN)
		normed = dst
	}

	nLM := len(e.lmHeadChunks)
	reverse := e.streamLMHead && e.lmHeadReverse
	for step := 0; step < nLM; step++ {
		ci := step
		if reverse {
			ci = nLM - 1 - step
		}
		if err := e.ensureLMHeadChunkLoaded(ci, &normed); err != nil {
			return nil, err
		}
		ch := &e.lmHeadChunks[ci]
		ch.inputs[0] = normed
		tExec := time.Now()
		if _, err := ch.chain.StepInto(ch.inputs, ch.outs); err != nil {
			return nil, fmt.Errorf("lm_head_chunks[%d] step: %w", ci, err)
		}
		e.lmHeadExecDur += time.Since(tExec)
		UnpackLMHeadChunk(e.logits, ch.outBuf, ch.ref.VocabStart, ch.ref.VocabCount)
	}
	if e.streamLMHead && nLM > 1 {
		e.lmHeadReverse = !e.lmHeadReverse
	}
	return e.logits, nil
}

// PrefillPrompt processes all promptTokens using prefill_chunks in W_p-sized blocks
// followed by decode_chunks for any remaining tail tokens, returning logits for the
// final prompt token.
func (e *Engine) PrefillPrompt(promptTokens []int32) ([]float32, error) {
	if e == nil || e.closed {
		return nil, errors.New("engine is closed")
	}
	if len(promptTokens) == 0 {
		return nil, errors.New("prompt must contain at least 1 token")
	}
	if e.pos+len(promptTokens) > e.manifest.CtxLen {
		return nil, fmt.Errorf("prompt length %d at pos=%d exceeds ctx_len=%d", len(promptTokens), e.pos, e.manifest.CtxLen)
	}
	for i, id := range promptTokens {
		if id < 0 || int(id) >= e.manifest.VocabSize {
			return nil, fmt.Errorf("prompt token[%d] id %d out of range [0, %d)", i, id, e.manifest.VocabSize)
		}
	}

	idx := 0
	var lastPreOut []byte
	if e.manifest.HasPrefill() {
		Wp := e.manifest.PrefillLen
		for len(promptTokens)-idx >= Wp {
			out, err := e.PrefillStep(promptTokens[idx : idx+Wp])
			if err != nil {
				return nil, err
			}
			lastPreOut = out
			idx += Wp
		}
	}

	if idx == len(promptTokens) {
		ExtractLastPrefillToken(e.xBufA, lastPreOut, e.manifest.HiddenSize, e.manifest.PrefillLen)
		return e.ComputeLogits(e.xBufA)
	}

	for idx < len(promptTokens)-1 {
		if _, err := e.DecodeLayersStep(promptTokens[idx]); err != nil {
			return nil, err
		}
		idx++
	}
	return e.decodeTokenToLogits(promptTokens[idx])
}

func durationMS(d time.Duration) float64 {
	return float64(d.Nanoseconds()) / 1e6
}

// Generate runs prompt prefill followed by autoregressive decoding up to cfg.MaxTokens,
// invoking onToken with each newly decoded valid UTF-8 chunk as tokens are generated.
func (e *Engine) Generate(
	promptTokens []int32,
	cfg GenerateConfig,
	onToken func(id int32, textChunk string),
) (GenerateResult, error) {
	if cfg.MaxTokens < 0 {
		return GenerateResult{}, fmt.Errorf("max_tokens %d must be non-negative", cfg.MaxTokens)
	}
	res := GenerateResult{
		PromptTokens:  append([]int32(nil), promptTokens...),
		PrefillTokens: len(promptTokens),
	}

	e.prefillExecDur = 0
	e.decodeLayersDur = 0
	e.finalNormDur = 0
	e.lmHeadExecDur = 0
	e.lmHeadSwapDur = 0
	e.decodeSwapDur = 0
	e.phaseSwapDur = 0

	tPrefill := time.Now()
	logits, err := e.PrefillPrompt(promptTokens)
	if err != nil {
		return res, err
	}
	res.PrefillMS = durationMS(time.Since(tPrefill))
	res.PrefillExecMS = durationMS(e.prefillExecDur)
	res.PhaseSwapMS = durationMS(e.phaseSwapDur)
	res.StreamDecode = e.streamDecode
	res.ExternalSurfaces = e.extEnabled

	if cfg.MaxTokens == 0 {
		res.StopReason = "max_tokens"
		return res, nil
	}

	// Reset decode-phase accumulators so component breakdown measures decodeSteps cleanly.
	e.decodeLayersDur = 0
	e.finalNormDur = 0
	e.lmHeadExecDur = 0
	e.lmHeadSwapDur = 0
	e.decodeSwapDur = 0

	rng := rand.New(rand.NewSource(cfg.Seed))
	sd := e.tok.NewStreamDecoder(true)
	var textBuf strings.Builder
	var decodeDur time.Duration
	decodeSteps := 0

	emit := func(id int32, chunk string) {
		if chunk == "" {
			return
		}
		textBuf.WriteString(chunk)
		if onToken != nil {
			onToken(id, chunk)
		}
	}

	for len(res.GeneratedTokens) < cfg.MaxTokens {
		nextID, err := SampleToken(logits, cfg.Sample, rng)
		if err != nil {
			return res, fmt.Errorf("sample token[%d]: %w", len(res.GeneratedTokens), err)
		}
		res.GeneratedTokens = append(res.GeneratedTokens, nextID)

		if e.manifest.IsEOS(nextID) {
			emit(nextID, sd.Flush())
			res.StopReason = "eos"
			break
		}

		emit(nextID, sd.Push(nextID))

		if len(res.GeneratedTokens) >= cfg.MaxTokens {
			emit(nextID, sd.Flush())
			res.StopReason = "max_tokens"
			break
		}

		if e.pos >= e.manifest.CtxLen {
			emit(nextID, sd.Flush())
			res.StopReason = "ctx_len"
			break
		}

		tStep := time.Now()
		logits, err = e.decodeTokenToLogits(nextID)
		if err != nil {
			return res, err
		}
		decodeDur += time.Since(tStep)
		decodeSteps++
	}

	res.Text = textBuf.String()
	res.DecodeTokens = len(res.GeneratedTokens)
	res.DecodeSteps = decodeSteps
	res.DecodeMS = durationMS(decodeDur)
	res.DecodeLayersMS = durationMS(e.decodeLayersDur)
	res.FinalNormMS = durationMS(e.finalNormDur)
	res.LMHeadExecMS = durationMS(e.lmHeadExecDur)
	res.LMHeadSwapMS = durationMS(e.lmHeadSwapDur)
	res.DecodeSwapMS = durationMS(e.decodeSwapDur)
	res.StreamDecode = e.streamDecode
	res.ExternalSurfaces = e.extEnabled
	if decodeSteps > 0 && res.DecodeMS > 0 {
		res.DecodeMSPerTok = res.DecodeMS / float64(decodeSteps)
		res.DecodeTokS = 1000.0 / res.DecodeMSPerTok
	}
	return res, nil
}
