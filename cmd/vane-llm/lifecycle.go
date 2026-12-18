package main

import (
	"errors"
	"fmt"
	"syscall"
	"time"

	"github.com/aurora-silicon/vane/internal/ane"
)

// layerChunkGeom holds the ANE surface byte sizes for a decode (W=1) or prefill (W=PrefillLen)
// decoder layer chunk.
type layerChunkGeom struct {
	xBytes       int
	ropeBytes    int
	maskBytes    int
	kvCacheBytes int
	kvNewBytes   int
}

func (e *Engine) decodeGeom() layerChunkGeom {
	m := e.manifest
	return layerChunkGeom{
		xBytes:       SurfSpan(m.HiddenSize, 1, 1),
		ropeBytes:    SurfSpan(m.HeadDim/2, 1, 1),
		maskBytes:    SurfRow(m.CtxLen),
		kvCacheBytes: SurfSpan(m.NumKVHeads, m.CtxLen-1, m.HeadDim),
		kvNewBytes:   SurfSpan(m.NumKVHeads, 1, m.HeadDim),
	}
}

func (e *Engine) prefillGeom() layerChunkGeom {
	m := e.manifest
	wp := m.PrefillLen
	return layerChunkGeom{
		xBytes:       SurfSpan(m.HiddenSize, 1, wp),
		ropeBytes:    SurfSpan(m.HeadDim/2, 1, wp),
		maskBytes:    SurfSpan(1, wp, m.CtxLen),
		kvCacheBytes: SurfSpan(m.NumKVHeads, m.CtxLen-wp, m.HeadDim),
		kvNewBytes:   SurfSpan(m.NumKVHeads, wp, m.HeadDim),
	}
}

// ioSizes returns the expected input (4 + 2*L) and output (1 + 2*L) surface byte sizes
// for a decoder chunk spanning layerCount layers.
func (g layerChunkGeom) ioSizes(layerCount int) (wantIn, wantOut []int) {
	wantIn = make([]int, 4+2*layerCount)
	wantIn[0] = g.xBytes
	wantIn[1] = g.ropeBytes
	wantIn[2] = g.ropeBytes
	wantIn[3] = g.maskBytes
	for k := 0; k < layerCount; k++ {
		wantIn[4+2*k] = g.kvCacheBytes
		wantIn[5+2*k] = g.kvCacheBytes
	}
	wantOut = make([]int, 1+2*layerCount)
	wantOut[0] = g.xBytes
	for k := 0; k < layerCount; k++ {
		wantOut[1+2*k] = g.kvNewBytes
		wantOut[2+2*k] = g.kvNewBytes
	}
	return wantIn, wantOut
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

// bindOrAllocInputSurface returns pc's zeroed mapped input slice when it matches wantBytes,
// falling back to a Go-heap buffer otherwise.
func bindOrAllocInputSurface(pc *ane.PreparedChain, idx, wantBytes int) []byte {
	if sl, ok := pc.InputSlice(idx); ok && len(sl) == wantBytes {
		clear(sl)
		return sl
	}
	return make([]byte, wantBytes)
}

func closeChain(pc **ane.PreparedChain, firstErr *error) {
	if *pc == nil {
		return
	}
	if err := (*pc).Close(); err != nil && *firstErr == nil {
		*firstErr = err
	}
	*pc = nil
}

// isLoadPressure reports whether an error returned by prepareAndCheckChain wraps ENOSPC or
// ENOMEM. prepareAndCheckChain wraps every step of ane.PrepareChain, so this matches the
// errno from opening the accel device (Open), from DRM_IOCTL_ANE_H16_LOAD (LoadProgram) and
// from mapping in-place surfaces (Mmap). LoadProgram returns ENOSPC when the loaded-program
// aperture is full and ENOMEM when the kernel cannot allocate memory for the program, which
// shows up on 16 GB machines under host RAM pressure. Unloading other chains can free room in
// each case, so callers drop eager prefill and retry. Only ENOSPC switches lm_head to
// on-demand streaming.
func isLoadPressure(err error) bool {
	return errors.Is(err, syscall.ENOSPC) || errors.Is(err, syscall.ENOMEM)
}

// prepareChainDroppingPrefill prepares one chain and, if LOAD hits ENOSPC or ENOMEM while
// eager prefill chains are resident, unloads prefill into phase-swapped mode and retries once.
func (e *Engine) prepareChainDroppingPrefill(
	relPath string,
	label string,
	wantIn []int,
	wantOut []int,
) (*ane.PreparedChain, error) {
	path := e.manifest.ResolvePath(relPath)
	pc, err := prepareAndCheckChain(e.tr, path, e.prepOpts, label, wantIn, wantOut)
	if err != nil && isLoadPressure(err) && e.prefillLoaded {
		_ = e.unloadPrefillChains()
		e.phaseSwappedPrefill = true
		pc, err = prepareAndCheckChain(e.tr, path, e.prepOpts, label, wantIn, wantOut)
	}
	return pc, err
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

	geom := e.prefillGeom()
	e.prefillChunks = make([]prefillChunkRuntime, 0, len(e.manifest.PrefillChunks))
	for ci, ref := range e.manifest.PrefillChunks {
		L := ref.LayerCount
		wantIn, wantOut := geom.ioSizes(L)
		label := fmt.Sprintf("prefill_chunks[%d]", ci)
		pc, err := prepareAndCheckChain(e.tr, e.manifest.ResolvePath(ref.Chain), e.prepOpts, label, wantIn, wantOut)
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
			prc.kCache[k] = bindOrAllocInputSurface(pc, 4+2*k, geom.kvCacheBytes)
			prc.vCache[k] = bindOrAllocInputSurface(pc, 5+2*k, geom.kvCacheBytes)
			prc.inputs[4+2*k] = prc.kCache[k]
			prc.inputs[5+2*k] = prc.vCache[k]

			prc.kNew[k] = make([]byte, geom.kvNewBytes)
			prc.vNew[k] = make([]byte, geom.kvNewBytes)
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
		closeChain(&e.prefillChunks[i].chain, &firstErr)
	}
	e.prefillChunks = nil
	e.prefillLoaded = false
	return firstErr
}

func (e *Engine) unloadDecodeChains() error {
	var firstErr error
	for i := len(e.lmHeadChunks) - 1; i >= 0; i-- {
		closeChain(&e.lmHeadChunks[i].chain, &firstErr)
	}
	closeChain(&e.finalNormChain, &firstErr)
	for i := len(e.decodeChunks) - 1; i >= 0; i-- {
		closeChain(&e.decodeChunks[i].chain, &firstErr)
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
	geom := e.decodeGeom()
	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		wantIn, wantOut := geom.ioSizes(dc.ref.LayerCount)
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
			[]int{geom.xBytes},
			[]int{geom.xBytes},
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
			pc, err := prepareAndCheckChain(
				e.tr,
				manifest.ResolvePath(ch.ref.Chain),
				e.prepOpts,
				label,
				[]int{geom.xBytes},
				[]int{outBytes},
			)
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

// evictFurthestLMHeadChunk closes the resident lm_head chunk furthest from targetIdx
// so ping-pong sweeps keep adjacent chunks warm.
func (e *Engine) evictFurthestLMHeadChunk(targetIdx int) (bool, error) {
	bestIdx := -1
	bestDist := -1
	for j := range e.lmHeadChunks {
		if j == targetIdx || e.lmHeadChunks[j].chain == nil {
			continue
		}
		d := j - targetIdx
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

func (e *Engine) ensureLMHeadChunkLoaded(ci int) error {
	ch := &e.lmHeadChunks[ci]
	if ch.chain != nil {
		return nil
	}
	t0 := time.Now()
	xDecBytes := SurfSpan(e.manifest.HiddenSize, 1, 1)
	outBytes := SurfSpan(ch.ref.VocabCount, 1, 1)
	label := fmt.Sprintf("lm_head_chunks[%d]", ci)

	openCount := 0
	for j := range e.lmHeadChunks {
		if e.lmHeadChunks[j].chain != nil {
			openCount++
		}
	}
	for openCount >= e.maxResidentLMHead && openCount > 0 {
		evicted, err := e.evictFurthestLMHeadChunk(ci)
		if err != nil {
			return fmt.Errorf("evict lm_head chunk for %s: %w", label, err)
		}
		if !evicted {
			break
		}
		openCount--
	}

	path := e.manifest.ResolvePath(ch.ref.Chain)
	for {
		pc, err := prepareAndCheckChain(e.tr, path, e.prepOpts, label, []int{xDecBytes}, []int{outBytes})
		if err == nil {
			ch.chain = pc
			e.lmHeadSwapDur += time.Since(t0)
			return nil
		}
		if errors.Is(err, syscall.ENOSPC) {
			evicted, evErr := e.evictFurthestLMHeadChunk(ci)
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

// Close releases all PreparedChains and mapped surface references. Close is idempotent.
func (e *Engine) Close() error {
	if e == nil || e.closed {
		return nil
	}
	e.closed = true
	firstErr := e.unloadDecodeChains()
	if err := e.unloadPrefillChains(); err != nil && firstErr == nil {
		firstErr = err
	}
	e.lmHeadChunks = nil
	e.decodeChunks = nil
	e.kCache = nil
	e.vCache = nil
	return firstErr
}
