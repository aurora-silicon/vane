package main

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/rand"
	"os"
	"strings"
	"syscall"
	"time"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/tokenizer"
)

// EngineOptions configures device selection and surface execution mode for Engine.
type EngineOptions struct {
	Device  string
	InPlace bool
}

// GenerateConfig configures autoregressive generation and sampling.
type GenerateConfig struct {
	MaxTokens int
	Sample    SampleParams
	Seed      int64
}

// GenerateResult summarizes one prompt + generation run.
type GenerateResult struct {
	PromptTokens    []int32 `json:"prompt_tokens"`
	GeneratedTokens []int32 `json:"generated_tokens"`
	Text            string  `json:"text"`
	StopReason      string  `json:"stop_reason"`
	PrefillTokens   int     `json:"prefill_tokens"`
	PrefillMS       float64 `json:"prefill_ms"`
	PrefillExecMS   float64 `json:"prefill_exec_ms,omitempty"`
	DecodeTokens    int     `json:"decode_tokens"`
	DecodeSteps     int     `json:"decode_steps"`
	DecodeMS        float64 `json:"decode_ms"`
	DecodeTokS      float64 `json:"decode_tok_s"`
	DecodeMSPerTok  float64 `json:"decode_ms_per_tok"`
	DecodeLayersMS  float64 `json:"decode_layers_ms,omitempty"`
	FinalNormMS     float64 `json:"final_norm_ms,omitempty"`
	LMHeadExecMS    float64 `json:"lm_head_exec_ms,omitempty"`
	LMHeadSwapMS    float64 `json:"lm_head_swap_ms,omitempty"`
	PhaseSwapMS     float64 `json:"phase_swap_ms,omitempty"`
}

type decodeChunkRuntime struct {
	ref     LayerChunkRef
	chain   *ane.PreparedChain
	inputs  [][]byte
	outputs [][]byte
	kNew    [][]byte
	vNew    [][]byte
}

type prefillChunkRuntime struct {
	ref     LayerChunkRef
	chain   *ane.PreparedChain
	inputs  [][]byte
	outputs [][]byte
	kCache  [][]byte
	vCache  [][]byte
	kNew    [][]byte
	vNew    [][]byte
}

type lmHeadChunkRuntime struct {
	ref    LmHeadChunkRef
	chain  *ane.PreparedChain
	inputs [][]byte
	outBuf []byte
	outs   [][]byte
}

// Engine executes autoregressive LLM inference using persistent ANE PreparedChains
// and host-managed KV caches. When a model exceeds the hardware's simultaneous
// loaded-program aperture (ENOSPC on LOAD), Engine automatically switches to
// phase-swapped prefill/decode and/or ping-pong on-demand lm_head streaming.
type Engine struct {
	tr             ane.Transport
	prepOpts       ane.ChainPrepareOptions
	manifest       *ModelManifest
	tok            *tokenizer.Tokenizer
	embed          []byte
	prefillChunks  []prefillChunkRuntime
	decodeChunks   []decodeChunkRuntime
	finalNormChain *ane.PreparedChain
	lmHeadChunks   []lmHeadChunkRuntime

	// Dynamic residency state when hardware aperture cannot hold all chains at once.
	phaseSwappedPrefill bool
	streamLMHead        bool
	maxResidentLMHead   int
	lmHeadReverse       bool
	decodeLoaded        bool
	prefillLoaded       bool

	// Per-step timing accumulators (populated during PrefillPrompt / Generate).
	prefillExecDur  time.Duration
	decodeLayersDur time.Duration
	finalNormDur    time.Duration
	lmHeadExecDur   time.Duration
	lmHeadSwapDur   time.Duration
	phaseSwapDur    time.Duration

	cosTable []uint16
	sinTable []uint16
	maskFP16 uint16

	// Persistent KV caches [num_layers], each [1, H_kv, ctx_len-1, head_dim].
	kCache [][]byte
	vCache [][]byte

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

// CopyKVCacheToPrefill copies prefix rows [0..prefillSlots-1] from the persistent KV cache
// [1, H_kv, persistSlots, headDim] into a prefill KV cache buffer [1, H_kv, prefillSlots, headDim].
func CopyKVCacheToPrefill(prefillCache, persistCache []byte, numKVHeads, persistSlots, prefillSlots, headDim int) {
	rowStride := SurfRow(headDim)
	srcPlane := SurfPlane(persistSlots, headDim)
	dstPlane := SurfPlane(prefillSlots, headDim)
	copyBytes := prefillSlots * rowStride
	for h := 0; h < numKVHeads; h++ {
		copy(prefillCache[h*dstPlane:h*dstPlane+copyBytes], persistCache[h*srcPlane:h*srcPlane+copyBytes])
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

func prepareAndCheckChain(
	tr ane.Transport,
	path string,
	opts ane.ChainPrepareOptions,
	label string,
	wantInputs []int,
	wantOutputs []int,
) (*ane.PreparedChain, error) {
	cm, err := ane.LoadChainManifest(path)
	if err != nil {
		return nil, fmt.Errorf("%s load chain manifest %q: %w", label, path, err)
	}
	pc, err := ane.PrepareChain(tr, cm, opts)
	if err != nil {
		return nil, fmt.Errorf("%s prepare chain %q: %w", label, path, err)
	}
	if err := validateChainGeometry(pc, label, wantInputs, wantOutputs); err != nil {
		pc.Close()
		return nil, err
	}
	return pc, nil
}

func validateChainGeometry(pc *ane.PreparedChain, label string, wantInputs, wantOutputs []int) error {
	if pc.InputCount() != len(wantInputs) {
		return fmt.Errorf("%s input count %d != expected %d", label, pc.InputCount(), len(wantInputs))
	}
	for i, want := range wantInputs {
		got, ok := pc.InputSize(i)
		if !ok || got != want {
			return fmt.Errorf("%s input[%d] size %d != expected %d", label, i, got, want)
		}
	}
	if pc.OutputCount() != len(wantOutputs) {
		return fmt.Errorf("%s output count %d != expected %d", label, pc.OutputCount(), len(wantOutputs))
	}
	for i, want := range wantOutputs {
		got, ok := pc.OutputSize(i)
		if !ok || got != want {
			return fmt.Errorf("%s output[%d] size %d != expected %d", label, i, got, want)
		}
	}
	return nil
}

// OpenEngine loads a model directory, validates all assets and chain surface contracts,
// prepares persistent ANE chains, and pre-allocates all KV-cache and step buffers.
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

	prepOpts := ane.ChainPrepareOptions{
		Device:  opts.Device,
		InPlace: opts.InPlace,
	}

	e := &Engine{
		tr:       tr,
		prepOpts: prepOpts,
		manifest: manifest,
		tok:      tok,
		embed:    embed,
		maskFP16: canonicalizeFP16(fp16.FromFloat32(manifest.EffectiveMaskValue())),
		kCache:   make([][]byte, manifest.NumLayers),
		vCache:   make([][]byte, manifest.NumLayers),
		logits:   make([]float32, manifest.VocabSize),
	}
	ok := false
	defer func() {
		if !ok {
			e.Close()
		}
	}()

	D := manifest.HiddenSize
	Hkv := manifest.NumKVHeads
	hd := manifest.HeadDim
	halfHD := hd / 2
	ctxLen := manifest.CtxLen
	P := ctxLen - 1

	xDecBytes := SurfSpan(D, 1, 1)
	ropeDecBytes := SurfSpan(halfHD, 1, 1)
	maskDecBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(Hkv, P, hd)
	kvNewDecBytes := SurfSpan(Hkv, 1, hd)

	e.xBufA = make([]byte, xDecBytes)
	e.xBufB = make([]byte, xDecBytes)
	e.cosStep = make([]byte, ropeDecBytes)
	e.sinStep = make([]byte, ropeDecBytes)
	e.maskStep = make([]byte, maskDecBytes)
	e.cosTable, e.sinTable = BuildRoPETable(ctxLen, hd, manifest.RopeTheta)

	// Pre-allocate prefill scratch buffers if manifest declares prefill chunks.
	if manifest.HasPrefill() {
		Wp := manifest.PrefillLen
		xPreBytes := SurfSpan(D, 1, Wp)
		ropePreBytes := SurfSpan(halfHD, 1, Wp)
		maskPreBytes := SurfSpan(1, Wp, ctxLen)
		e.xPreA = make([]byte, xPreBytes)
		e.xPreB = make([]byte, xPreBytes)
		e.cosPre = make([]byte, ropePreBytes)
		e.sinPre = make([]byte, ropePreBytes)
		e.maskPre = make([]byte, maskPreBytes)
	}

	// Prepare decode chunks and bind persistent KV caches (exploiting InputSlice when available).
	e.decodeChunks = make([]decodeChunkRuntime, 0, len(manifest.DecodeChunks))
	for ci, ref := range manifest.DecodeChunks {
		L := ref.LayerCount
		wantIn := make([]int, 4+2*L)
		wantIn[0] = xDecBytes
		wantIn[1] = ropeDecBytes
		wantIn[2] = ropeDecBytes
		wantIn[3] = maskDecBytes
		for k := 0; k < L; k++ {
			wantIn[4+2*k] = kvCacheBytes
			wantIn[5+2*k] = kvCacheBytes
		}
		wantOut := make([]int, 1+2*L)
		wantOut[0] = xDecBytes
		for k := 0; k < L; k++ {
			wantOut[1+2*k] = kvNewDecBytes
			wantOut[2+2*k] = kvNewDecBytes
		}
		label := fmt.Sprintf("decode_chunks[%d]", ci)
		pc, err := prepareAndCheckChain(tr, manifest.ResolvePath(ref.Chain), prepOpts, label, wantIn, wantOut)
		if err != nil {
			return nil, err
		}

		dc := decodeChunkRuntime{
			ref:     ref,
			chain:   pc,
			inputs:  make([][]byte, 4+2*L),
			outputs: make([][]byte, 1+2*L),
			kNew:    make([][]byte, L),
			vNew:    make([][]byte, L),
		}
		dc.inputs[1] = e.cosStep
		dc.inputs[2] = e.sinStep
		dc.inputs[3] = e.maskStep
		for k := 0; k < L; k++ {
			layer := ref.LayerStart + k
			if sl, ok := pc.InputSlice(4 + 2*k); ok && len(sl) == kvCacheBytes {
				clear(sl)
				e.kCache[layer] = sl
			} else {
				e.kCache[layer] = make([]byte, kvCacheBytes)
			}
			if sl, ok := pc.InputSlice(5 + 2*k); ok && len(sl) == kvCacheBytes {
				clear(sl)
				e.vCache[layer] = sl
			} else {
				e.vCache[layer] = make([]byte, kvCacheBytes)
			}
			dc.inputs[4+2*k] = e.kCache[layer]
			dc.inputs[5+2*k] = e.vCache[layer]

			dc.kNew[k] = make([]byte, kvNewDecBytes)
			dc.vNew[k] = make([]byte, kvNewDecBytes)
			dc.outputs[1+2*k] = dc.kNew[k]
			dc.outputs[2+2*k] = dc.vNew[k]
		}
		e.decodeChunks = append(e.decodeChunks, dc)
	}
	e.decodeLoaded = true

	// 1. Prepare optional prefill chunks eagerly (preserving decode -> prefill -> final_norm -> lm_head
	// load order when all chains fit). On ENOSPC, loadPrefillChains atomically rolls back any
	// partially opened prefill chunks and we defer prefill to phase-swapped loading.
	if manifest.HasPrefill() {
		if err := e.loadPrefillChains(); err != nil {
			if errors.Is(err, syscall.ENOSPC) {
				e.phaseSwappedPrefill = true
			} else {
				return nil, err
			}
		}
	}

	// 2. Prepare optional final_norm_chain. If ENOSPC while prefill is loaded, drop prefill
	// into phase-swapped mode and retry.
	if manifest.FinalNormChain != "" {
		pc, err := prepareAndCheckChain(
			tr,
			manifest.ResolvePath(manifest.FinalNormChain),
			prepOpts,
			"final_norm_chain",
			[]int{xDecBytes},
			[]int{xDecBytes},
		)
		if err != nil && errors.Is(err, syscall.ENOSPC) && e.prefillLoaded {
			_ = e.unloadPrefillChains()
			e.phaseSwappedPrefill = true
			pc, err = prepareAndCheckChain(
				tr,
				manifest.ResolvePath(manifest.FinalNormChain),
				prepOpts,
				"final_norm_chain",
				[]int{xDecBytes},
				[]int{xDecBytes},
			)
		}
		if err != nil {
			return nil, err
		}
		e.finalNormChain = pc
		e.finalNormIn = make([][]byte, 1)
		e.finalNormOut = make([][]byte, 1)
	}

	// 3. Prepare lm_head_chunks. On ENOSPC: first drop eager prefill into phase-swapped mode
	// and retry so lm_head stays resident when possible; if ENOSPC persists, switch lm_head
	// to ping-pong on-demand streaming across at least 1 resident slot.
	e.lmHeadChunks = make([]lmHeadChunkRuntime, 0, len(manifest.LMHeadChunks))
	for ci, ref := range manifest.LMHeadChunks {
		outBytes := SurfSpan(ref.VocabCount, 1, 1)
		outBuf := make([]byte, outBytes)
		var pc *ane.PreparedChain
		if !e.streamLMHead {
			label := fmt.Sprintf("lm_head_chunks[%d]", ci)
			var err error
			pc, err = prepareAndCheckChain(
				tr,
				manifest.ResolvePath(ref.Chain),
				prepOpts,
				label,
				[]int{xDecBytes},
				[]int{outBytes},
			)
			if err != nil && errors.Is(err, syscall.ENOSPC) && e.prefillLoaded {
				_ = e.unloadPrefillChains()
				e.phaseSwappedPrefill = true
				pc, err = prepareAndCheckChain(
					tr,
					manifest.ResolvePath(ref.Chain),
					prepOpts,
					label,
					[]int{xDecBytes},
					[]int{outBytes},
				)
			}
			if err != nil {
				if errors.Is(err, syscall.ENOSPC) && ci > 0 {
					e.streamLMHead = true
					e.maxResidentLMHead = ci
				} else {
					return nil, err
				}
			}
		}
		e.lmHeadChunks = append(e.lmHeadChunks, lmHeadChunkRuntime{
			ref:    ref,
			chain:  pc,
			inputs: make([][]byte, 1),
			outBuf: outBuf,
			outs:   [][]byte{outBuf},
		})
	}
	if !e.streamLMHead {
		e.maxResidentLMHead = len(e.lmHeadChunks)
	}

	if e.phaseSwappedPrefill {
		// Ensure persistent KV caches live on the Go heap so unloading decode_chunks
		// during prefill never invalidates kCache/vCache slices.
		e.detachDecodeKVCaches(kvCacheBytes)
	}

	ok = true
	return e, nil
}

func (e *Engine) detachDecodeKVCaches(kvCacheBytes int) {
	for i := range e.kCache {
		if e.kCache[i] != nil {
			buf := make([]byte, kvCacheBytes)
			copy(buf, e.kCache[i])
			e.kCache[i] = buf
		}
		if e.vCache[i] != nil {
			buf := make([]byte, kvCacheBytes)
			copy(buf, e.vCache[i])
			e.vCache[i] = buf
		}
	}
	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		for k := 0; k < dc.ref.LayerCount; k++ {
			layer := dc.ref.LayerStart + k
			dc.inputs[4+2*k] = e.kCache[layer]
			dc.inputs[5+2*k] = e.vCache[layer]
		}
	}
}

// loadPrefillChains prepares all prefill_chunks atomically; on any error it rolls back
// all already-opened prefill chains so zero handles remain open.
func (e *Engine) loadPrefillChains() error {
	loaded := false
	defer func() {
		if !loaded {
			_ = e.unloadPrefillChains()
		}
	}()

	manifest := e.manifest
	D := manifest.HiddenSize
	Hkv := manifest.NumKVHeads
	hd := manifest.HeadDim
	halfHD := hd / 2
	ctxLen := manifest.CtxLen
	Wp := manifest.PrefillLen
	Ppre := ctxLen - Wp
	xPreBytes := SurfSpan(D, 1, Wp)
	ropePreBytes := SurfSpan(halfHD, 1, Wp)
	maskPreBytes := SurfSpan(1, Wp, ctxLen)
	kvPreCacheBytes := SurfSpan(Hkv, Ppre, hd)
	kvPreNewBytes := SurfSpan(Hkv, Wp, hd)

	e.prefillChunks = make([]prefillChunkRuntime, 0, len(manifest.PrefillChunks))
	for ci, ref := range manifest.PrefillChunks {
		L := ref.LayerCount
		wantIn := make([]int, 4+2*L)
		wantIn[0] = xPreBytes
		wantIn[1] = ropePreBytes
		wantIn[2] = ropePreBytes
		wantIn[3] = maskPreBytes
		for k := 0; k < L; k++ {
			wantIn[4+2*k] = kvPreCacheBytes
			wantIn[5+2*k] = kvPreCacheBytes
		}
		wantOut := make([]int, 1+2*L)
		wantOut[0] = xPreBytes
		for k := 0; k < L; k++ {
			wantOut[1+2*k] = kvPreNewBytes
			wantOut[2+2*k] = kvPreNewBytes
		}
		label := fmt.Sprintf("prefill_chunks[%d]", ci)
		pc, err := prepareAndCheckChain(e.tr, manifest.ResolvePath(ref.Chain), e.prepOpts, label, wantIn, wantOut)
		if err != nil {
			return err
		}

		prc := prefillChunkRuntime{
			ref:     ref,
			chain:   pc,
			inputs:  make([][]byte, 4+2*L),
			outputs: make([][]byte, 1+2*L),
			kCache:  make([][]byte, L),
			vCache:  make([][]byte, L),
			kNew:    make([][]byte, L),
			vNew:    make([][]byte, L),
		}
		prc.inputs[1] = e.cosPre
		prc.inputs[2] = e.sinPre
		prc.inputs[3] = e.maskPre
		for k := 0; k < L; k++ {
			if sl, ok := pc.InputSlice(4 + 2*k); ok && len(sl) == kvPreCacheBytes {
				clear(sl)
				prc.kCache[k] = sl
			} else {
				prc.kCache[k] = make([]byte, kvPreCacheBytes)
			}
			if sl, ok := pc.InputSlice(5 + 2*k); ok && len(sl) == kvPreCacheBytes {
				clear(sl)
				prc.vCache[k] = sl
			} else {
				prc.vCache[k] = make([]byte, kvPreCacheBytes)
			}
			prc.inputs[4+2*k] = prc.kCache[k]
			prc.inputs[5+2*k] = prc.vCache[k]

			prc.kNew[k] = make([]byte, kvPreNewBytes)
			prc.vNew[k] = make([]byte, kvPreNewBytes)
			prc.outputs[1+2*k] = prc.kNew[k]
			prc.outputs[2+2*k] = prc.vNew[k]
		}
		e.prefillChunks = append(e.prefillChunks, prc)
	}
	e.prefillLoaded = true
	loaded = true
	return nil
}

func (e *Engine) unloadPrefillChains() error {
	var firstErr error
	for i := len(e.prefillChunks) - 1; i >= 0; i-- {
		if e.prefillChunks[i].chain != nil {
			if err := e.prefillChunks[i].chain.Close(); err != nil && firstErr == nil {
				firstErr = err
			}
			e.prefillChunks[i].chain = nil
		}
	}
	e.prefillChunks = nil
	e.prefillLoaded = false
	return firstErr
}

func (e *Engine) unloadDecodeChains() error {
	var firstErr error
	recordErr := func(err error) {
		if err != nil && firstErr == nil {
			firstErr = err
		}
	}
	for i := len(e.lmHeadChunks) - 1; i >= 0; i-- {
		if e.lmHeadChunks[i].chain != nil {
			recordErr(e.lmHeadChunks[i].chain.Close())
			e.lmHeadChunks[i].chain = nil
		}
	}
	if e.finalNormChain != nil {
		recordErr(e.finalNormChain.Close())
		e.finalNormChain = nil
	}
	for i := len(e.decodeChunks) - 1; i >= 0; i-- {
		if e.decodeChunks[i].chain != nil {
			recordErr(e.decodeChunks[i].chain.Close())
			e.decodeChunks[i].chain = nil
		}
	}
	e.decodeLoaded = false
	return firstErr
}

// loadDecodeChains prepares decode_chunks, optional final_norm_chain, and (when not
// streaming) lm_head_chunks atomically; on any error it rolls back all already-opened
// chains in this phase so zero handles remain open.
func (e *Engine) loadDecodeChains() error {
	loaded := false
	defer func() {
		if !loaded {
			_ = e.unloadDecodeChains()
		}
	}()

	manifest := e.manifest
	D := manifest.HiddenSize
	Hkv := manifest.NumKVHeads
	hd := manifest.HeadDim
	halfHD := hd / 2
	ctxLen := manifest.CtxLen
	P := ctxLen - 1
	xDecBytes := SurfSpan(D, 1, 1)
	ropeDecBytes := SurfSpan(halfHD, 1, 1)
	maskDecBytes := SurfRow(ctxLen)
	kvCacheBytes := SurfSpan(Hkv, P, hd)
	kvNewDecBytes := SurfSpan(Hkv, 1, hd)

	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		L := dc.ref.LayerCount
		wantIn := make([]int, 4+2*L)
		wantIn[0] = xDecBytes
		wantIn[1] = ropeDecBytes
		wantIn[2] = ropeDecBytes
		wantIn[3] = maskDecBytes
		for k := 0; k < L; k++ {
			wantIn[4+2*k] = kvCacheBytes
			wantIn[5+2*k] = kvCacheBytes
		}
		wantOut := make([]int, 1+2*L)
		wantOut[0] = xDecBytes
		for k := 0; k < L; k++ {
			wantOut[1+2*k] = kvNewDecBytes
			wantOut[2+2*k] = kvNewDecBytes
		}
		label := fmt.Sprintf("decode_chunks[%d]", ci)
		pc, err := prepareAndCheckChain(e.tr, manifest.ResolvePath(dc.ref.Chain), e.prepOpts, label, wantIn, wantOut)
		if err != nil {
			return err
		}
		dc.chain = pc
	}
	if manifest.FinalNormChain != "" {
		pc, err := prepareAndCheckChain(
			e.tr,
			manifest.ResolvePath(manifest.FinalNormChain),
			e.prepOpts,
			"final_norm_chain",
			[]int{xDecBytes},
			[]int{xDecBytes},
		)
		if err != nil {
			return err
		}
		e.finalNormChain = pc
	}
	if !e.streamLMHead {
		for ci := range e.lmHeadChunks {
			ch := &e.lmHeadChunks[ci]
			outBytes := SurfSpan(ch.ref.VocabCount, 1, 1)
			label := fmt.Sprintf("lm_head_chunks[%d]", ci)
			pc, err := prepareAndCheckChain(e.tr, manifest.ResolvePath(ch.ref.Chain), e.prepOpts, label, []int{xDecBytes}, []int{outBytes})
			if err != nil {
				return err
			}
			ch.chain = pc
		}
	}
	e.decodeLoaded = true
	loaded = true
	return nil
}

func (e *Engine) ensurePrefillPhase() error {
	if e.prefillLoaded {
		return nil
	}
	t0 := time.Now()
	if e.decodeLoaded {
		if err := e.unloadDecodeChains(); err != nil {
			return fmt.Errorf("unload decode phase for prefill: %w", err)
		}
	}
	if err := e.loadPrefillChains(); err != nil {
		return fmt.Errorf("load prefill phase: %w", err)
	}
	e.phaseSwapDur += time.Since(t0)
	return nil
}

func (e *Engine) ensureDecodePhase() error {
	if e.decodeLoaded {
		return nil
	}
	t0 := time.Now()
	if e.prefillLoaded {
		if err := e.unloadPrefillChains(); err != nil {
			return fmt.Errorf("unload prefill phase for decode: %w", err)
		}
	}
	if err := e.loadDecodeChains(); err != nil {
		return fmt.Errorf("load decode phase: %w", err)
	}
	e.phaseSwapDur += time.Since(t0)
	return nil
}

func (e *Engine) ensureLMHeadChunkLoaded(ci int) error {
	ch := &e.lmHeadChunks[ci]
	if ch.chain != nil {
		return nil
	}
	t0 := time.Now()
	xDecBytes := SurfSpan(e.manifest.HiddenSize, 1, 1)
	outBytes := SurfSpan(ch.ref.VocabCount, 1, 1)
	label := fmt.Sprintf("lm_head_chunks[%d]", ci)

	evictOne := func() (bool, error) {
		// Evict the resident lm_head chunk furthest from ci so ping-pong sweeps keep neighbors warm.
		bestIdx := -1
		bestDist := -1
		for j := range e.lmHeadChunks {
			if j == ci || e.lmHeadChunks[j].chain == nil {
				continue
			}
			d := j - ci
			if d < 0 {
				d = -d
			}
			if d > bestDist {
				bestDist = d
				bestIdx = j
			}
		}
		if bestIdx < 0 {
			return false, nil
		}
		err := e.lmHeadChunks[bestIdx].chain.Close()
		e.lmHeadChunks[bestIdx].chain = nil
		return true, err
	}

	openCount := 0
	for j := range e.lmHeadChunks {
		if e.lmHeadChunks[j].chain != nil {
			openCount++
		}
	}
	for openCount >= e.maxResidentLMHead && openCount > 0 {
		evicted, err := evictOne()
		if err != nil {
			return fmt.Errorf("evict lm_head chunk for %s: %w", label, err)
		}
		if !evicted {
			break
		}
		openCount--
	}

	for {
		pc, err := prepareAndCheckChain(e.tr, e.manifest.ResolvePath(ch.ref.Chain), e.prepOpts, label, []int{xDecBytes}, []int{outBytes})
		if err == nil {
			ch.chain = pc
			e.lmHeadSwapDur += time.Since(t0)
			return nil
		}
		if errors.Is(err, syscall.ENOSPC) {
			evicted, evErr := evictOne()
			if evErr != nil {
				return fmt.Errorf("evict lm_head chunk after ENOSPC for %s: %w", label, evErr)
			}
			if evicted {
				if e.maxResidentLMHead > 1 {
					e.maxResidentLMHead--
				}
				continue
			}
		}
		return err
	}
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
	e.pos = 0
}

// Close releases all PreparedChains and mapped surface references. Close is idempotent.
func (e *Engine) Close() error {
	if e == nil || e.closed {
		return nil
	}
	e.closed = true
	var firstErr error
	recordErr := func(err error) {
		if err != nil && firstErr == nil {
			firstErr = err
		}
	}
	for i := len(e.lmHeadChunks) - 1; i >= 0; i-- {
		if e.lmHeadChunks[i].chain != nil {
			recordErr(e.lmHeadChunks[i].chain.Close())
		}
	}
	if e.finalNormChain != nil {
		recordErr(e.finalNormChain.Close())
		e.finalNormChain = nil
	}
	for i := len(e.prefillChunks) - 1; i >= 0; i-- {
		if e.prefillChunks[i].chain != nil {
			recordErr(e.prefillChunks[i].chain.Close())
		}
	}
	for i := len(e.decodeChunks) - 1; i >= 0; i-- {
		if e.decodeChunks[i].chain != nil {
			recordErr(e.decodeChunks[i].chain.Close())
		}
	}
	e.lmHeadChunks = nil
	e.prefillChunks = nil
	e.decodeChunks = nil
	e.kCache = nil
	e.vCache = nil
	return firstErr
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
		for k := 0; k < L; k++ {
			layer := ch.ref.LayerStart + k
			CopyKVCacheToPrefill(ch.kCache[k], e.kCache[layer], e.manifest.NumKVHeads, P, Ppre, e.manifest.HeadDim)
			CopyKVCacheToPrefill(ch.vCache[k], e.vCache[layer], e.manifest.NumKVHeads, P, Ppre, e.manifest.HeadDim)
		}
		ch.inputs[0] = curIn
		ch.outputs[0] = curOut
		if _, err := ch.chain.StepInto(ch.inputs, ch.outputs); err != nil {
			return nil, fmt.Errorf("prefill_chunks[%d] step at pos=%d: %w", ci, p0, err)
		}
		for k := 0; k < L; k++ {
			layer := ch.ref.LayerStart + k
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
		ch := &e.decodeChunks[ci]
		ch.inputs[0] = curIn
		ch.outputs[0] = curOut
		if _, err := ch.chain.StepInto(ch.inputs, ch.outputs); err != nil {
			return nil, fmt.Errorf("decode_chunks[%d] step at pos=%d: %w", ci, pos, err)
		}
		if pos < P {
			for k := 0; k < ch.ref.LayerCount; k++ {
				layer := ch.ref.LayerStart + k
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
	if err := e.ensureDecodePhase(); err != nil {
		return nil, err
	}
	normed := xHidden
	if e.finalNormChain != nil {
		tFN := time.Now()
		// Pick the ping-pong buffer not aliasing xHidden.
		dst := e.xBufB
		if len(xHidden) > 0 && &xHidden[0] == &e.xBufB[0] {
			dst = e.xBufA
		}
		e.finalNormIn[0] = xHidden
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
		if err := e.ensureLMHeadChunkLoaded(ci); err != nil {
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

	var lastDecOut []byte
	for idx < len(promptTokens) {
		out, err := e.DecodeLayersStep(promptTokens[idx])
		if err != nil {
			return nil, err
		}
		lastDecOut = out
		idx++
	}
	return e.ComputeLogits(lastDecOut)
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
	e.phaseSwapDur = 0

	tPrefill := time.Now()
	logits, err := e.PrefillPrompt(promptTokens)
	if err != nil {
		return res, err
	}
	res.PrefillMS = float64(time.Since(tPrefill).Nanoseconds()) / 1e6
	res.PrefillExecMS = float64(e.prefillExecDur.Nanoseconds()) / 1e6
	res.PhaseSwapMS = float64(e.phaseSwapDur.Nanoseconds()) / 1e6

	if cfg.MaxTokens == 0 {
		res.StopReason = "max_tokens"
		return res, nil
	}

	// Reset decode-phase accumulators so component breakdown measures decodeSteps cleanly.
	e.decodeLayersDur = 0
	e.finalNormDur = 0
	e.lmHeadExecDur = 0
	e.lmHeadSwapDur = 0

	rng := rand.New(rand.NewSource(cfg.Seed))
	sd := e.tok.NewStreamDecoder(true)
	var textBuf strings.Builder
	var decodeDur time.Duration
	decodeSteps := 0

	for len(res.GeneratedTokens) < cfg.MaxTokens {
		nextID, err := SampleToken(logits, cfg.Sample, rng)
		if err != nil {
			return res, fmt.Errorf("sample token[%d]: %w", len(res.GeneratedTokens), err)
		}
		res.GeneratedTokens = append(res.GeneratedTokens, nextID)

		if e.manifest.IsEOS(nextID) {
			if tail := sd.Flush(); tail != "" {
				textBuf.WriteString(tail)
				if onToken != nil {
					onToken(nextID, tail)
				}
			}
			res.StopReason = "eos"
			break
		}

		chunk := sd.Push(nextID)
		if chunk != "" {
			textBuf.WriteString(chunk)
		}
		if onToken != nil && chunk != "" {
			onToken(nextID, chunk)
		}

		if len(res.GeneratedTokens) >= cfg.MaxTokens {
			if tail := sd.Flush(); tail != "" {
				textBuf.WriteString(tail)
				if onToken != nil {
					onToken(nextID, tail)
				}
			}
			res.StopReason = "max_tokens"
			break
		}

		if e.pos >= e.manifest.CtxLen {
			if tail := sd.Flush(); tail != "" {
				textBuf.WriteString(tail)
				if onToken != nil {
					onToken(nextID, tail)
				}
			}
			res.StopReason = "ctx_len"
			break
		}

		tStep := time.Now()
		hidden, err := e.DecodeLayersStep(nextID)
		if err != nil {
			return res, err
		}
		logits, err = e.ComputeLogits(hidden)
		if err != nil {
			return res, err
		}
		decodeDur += time.Since(tStep)
		decodeSteps++
	}

	res.Text = textBuf.String()
	res.DecodeTokens = len(res.GeneratedTokens)
	res.DecodeSteps = decodeSteps
	res.DecodeMS = float64(decodeDur.Nanoseconds()) / 1e6
	res.DecodeLayersMS = float64(e.decodeLayersDur.Nanoseconds()) / 1e6
	res.FinalNormMS = float64(e.finalNormDur.Nanoseconds()) / 1e6
	res.LMHeadExecMS = float64(e.lmHeadExecDur.Nanoseconds()) / 1e6
	res.LMHeadSwapMS = float64(e.lmHeadSwapDur.Nanoseconds()) / 1e6
	if decodeSteps > 0 && res.DecodeMS > 0 {
		res.DecodeMSPerTok = res.DecodeMS / float64(decodeSteps)
		res.DecodeTokS = 1000.0 / res.DecodeMSPerTok
	}
	return res, nil
}
