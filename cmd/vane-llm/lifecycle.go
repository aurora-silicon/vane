package main

import (
	"errors"
	"fmt"
	"syscall"
	"time"

	"github.com/aurora-silicon/vane/internal/ane"
)

// loadCapacityError tags ENOSPC / ENOMEM errors returned specifically by H16Load,
// H16LoadExternal, or H16SurfaceCreate so fallback handlers can distinguish program
// aperture / DMA-buffer capacity exhaustion from fatal Mmap ENOMEM errors.
type loadCapacityError struct {
	err error
}

func (e *loadCapacityError) Error() string { return e.err.Error() }
func (e *loadCapacityError) Unwrap() error { return e.err }

func wrapLoadCapacityErr(err error) error {
	if err == nil {
		return nil
	}
	if errors.Is(err, syscall.ENOSPC) || errors.Is(err, syscall.ENOMEM) {
		return &loadCapacityError{err: err}
	}
	return err
}

func isLoadCapacityErr(err error) bool {
	var target *loadCapacityError
	return errors.As(err, &target)
}

func isLoadENOMEM(err error) bool {
	return isLoadCapacityErr(err) && errors.Is(err, syscall.ENOMEM)
}

// isFatalExternalDecodeErr reports whether an error from loadDecodePhaseExternal
// should abort immediately instead of falling back to standard PrepareChain.
// Missing ANE devices and unwrapped Mmap ENOMEM remain strictly fatal; capacity
// errors and driver/ioctl compatibility errors (EOPNOTSUPP, EINVAL, etc.) fall back.
func isFatalExternalDecodeErr(err error) bool {
	return errors.Is(err, ane.ErrNoMatchingDevice) || (!isLoadCapacityErr(err) && errors.Is(err, syscall.ENOMEM))
}

// loadErrTagTransport wraps ane.Transport so H16Load capacity errors (ENOSPC/ENOMEM)
// are tagged with loadCapacityError while Mmap errors remain unwrapped and strictly fatal.
// It deliberately does NOT implement ane.ExternalSurfaceTransport; transports that
// support external surfaces are wrapped by loadErrTagExtTransport instead.
type loadErrTagTransport struct {
	ane.Transport
}

func (t loadErrTagTransport) H16Load(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}) (ane.H16LoadArgs, error) {
	args, err := t.Transport.H16Load(fd, hwx, sections)
	if err != nil {
		return args, wrapLoadCapacityErr(err)
	}
	return args, nil
}

// loadErrTagExtTransport wraps an ane.Transport that also implements
// ane.ExternalSurfaceTransport, tagging ENOSPC/ENOMEM from H16Load, H16LoadExternal,
// and H16SurfaceCreate while leaving Mmap errors unwrapped.
type loadErrTagExtTransport struct {
	loadErrTagTransport
	ext ane.ExternalSurfaceTransport
}

func (t loadErrTagExtTransport) GetCapsExt(fd int) (ane.GetCapsExtArgs, error) {
	return t.ext.GetCapsExt(fd)
}

func (t loadErrTagExtTransport) H16SurfaceCreate(fd int, size uint64, flags uint32) (int32, uint64, error) {
	dmabufFD, actualSize, err := t.ext.H16SurfaceCreate(fd, size, flags)
	if err != nil {
		return dmabufFD, actualSize, wrapLoadCapacityErr(err)
	}
	return dmabufFD, actualSize, nil
}

func (t loadErrTagExtTransport) H16LoadExternal(fd int, hwx []byte, sections [4]struct {
	Kind uint32
	Data []byte
}, externalSurfaceFDs []int32) (ane.H16LoadExtArgs, error) {
	args, err := t.ext.H16LoadExternal(fd, hwx, sections, externalSurfaceFDs)
	if err != nil {
		return args, wrapLoadCapacityErr(err)
	}
	return args, nil
}

func (t loadErrTagExtTransport) H16ExecSync(fd int, surfaceCount int, inFenceFD int32, outFence bool) (int32, error) {
	return t.ext.H16ExecSync(fd, surfaceCount, inFenceFD, outFence)
}

func (t loadErrTagExtTransport) WaitFence(fenceFD int32) error {
	return t.ext.WaitFence(fenceFD)
}

var (
	_ ane.Transport                = loadErrTagTransport{}
	_ ane.ExternalSurfaceTransport = loadErrTagExtTransport{}
)

func wrapTransportForLoadErrors(tr ane.Transport) ane.Transport {
	base := loadErrTagTransport{Transport: tr}
	if ext, ok := tr.(ane.ExternalSurfaceTransport); ok {
		return loadErrTagExtTransport{loadErrTagTransport: base, ext: ext}
	}
	return base
}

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

func (e *Engine) canFallbackToStreamDecode(err error) bool {
	if !isLoadCapacityErr(err) {
		return false
	}
	return isLoadENOMEM(err) || e.allowStreamDecode
}

func (e *Engine) detachDecodeKVCaches(kvCacheBytes int) {
	if e.kvDetached {
		for ci := range e.decodeChunks {
			dc := &e.decodeChunks[ci]
			for k := 0; k < dc.ref.LayerCount; k++ {
				layer := dc.ref.LayerStart + k
				if e.kCache[layer] == nil {
					e.kCache[layer] = make([]byte, kvCacheBytes)
				}
				if e.vCache[layer] == nil {
					e.vCache[layer] = make([]byte, kvCacheBytes)
				}
				dc.inputs[4+2*k] = e.kCache[layer]
				dc.inputs[5+2*k] = e.vCache[layer]
			}
		}
		return
	}
	for i := range e.kCache {
		buf := make([]byte, kvCacheBytes)
		if e.kCache[i] != nil {
			copy(buf, e.kCache[i])
		}
		e.kCache[i] = buf
	}
	for i := range e.vCache {
		buf := make([]byte, kvCacheBytes)
		if e.vCache[i] != nil {
			copy(buf, e.vCache[i])
		}
		e.vCache[i] = buf
	}
	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		for k := 0; k < dc.ref.LayerCount; k++ {
			layer := dc.ref.LayerStart + k
			dc.inputs[4+2*k] = e.kCache[layer]
			dc.inputs[5+2*k] = e.vCache[layer]
		}
	}
	e.kvDetached = true
}

// bindDecodeKVCachesFromDirectSlices copies any existing heap KV cache contents into
// newly-mapped decode chunk KV surfaces and aliases e.kCache/e.vCache directly to them.
func (e *Engine) bindDecodeKVCachesFromDirectSlices() {
	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		for k := 0; k < dc.ref.LayerCount; k++ {
			layer := dc.ref.LayerStart + k
			kDst := dc.kInSlices[k]
			vDst := dc.vInSlices[k]
			needCheckNonNaN := dc.reqNonNaN && !e.kvLayerReqNonNaN[layer]
			needCheckNeNorm := dc.reqNeNorm && !e.kvLayerReqNeNorm[layer]
			if (needCheckNonNaN || needCheckNeNorm) && e.kvInvalidErr[layer] == nil {
				if e.kCache[layer] != nil && len(kDst) > 0 && &e.kCache[layer][0] != &kDst[0] {
					e.fp16Buf1[0] = e.kCache[layer]
					if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], dc.reqNonNaN, dc.reqNeNorm, e.kvKLabels[layer]); err != nil {
						e.kvInvalidErr[layer] = err
					}
				}
				if e.kvInvalidErr[layer] == nil && e.vCache[layer] != nil && len(vDst) > 0 && &e.vCache[layer][0] != &vDst[0] {
					e.fp16Buf1[0] = e.vCache[layer]
					if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], dc.reqNonNaN, dc.reqNeNorm, e.kvVLabels[layer]); err != nil {
						e.kvInvalidErr[layer] = err
					}
				}
			}
			e.kvLayerReqNonNaN[layer] = dc.reqNonNaN
			e.kvLayerReqNeNorm[layer] = dc.reqNeNorm
			if e.kCache[layer] != nil && len(kDst) > 0 && &e.kCache[layer][0] != &kDst[0] {
				copy(kDst, e.kCache[layer])
			}
			if e.vCache[layer] != nil && len(vDst) > 0 && &e.vCache[layer][0] != &vDst[0] {
				copy(vDst, e.vCache[layer])
			}
			e.kCache[layer] = kDst
			e.vCache[layer] = vDst
			dc.inputs[4+2*k] = kDst
			dc.inputs[5+2*k] = vDst
		}
	}
	e.kvDetached = false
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

// unloadDecodeChains closes all decode-phase PreparedChains in reverse order and then
// closes all decode-phase ExternalSurfaces (strict LIFO order).
func (e *Engine) unloadDecodeChains() error {
	var firstErr error
	for i := len(e.lmHeadChunks) - 1; i >= 0; i-- {
		closeChain(&e.lmHeadChunks[i].chain, &firstErr)
	}
	closeChain(&e.finalNormChain, &firstErr)
	for i := len(e.decodeChunks) - 1; i >= 0; i-- {
		closeChain(&e.decodeChunks[i].chain, &firstErr)
	}
	e.closeDecodeExternalSurfaces(&firstErr)
	e.decodeLoaded = false
	return firstErr
}

// loadDecodePhaseExternal attempts to prepare all decode_chunks, optional final_norm,
// and (when not streaming) lm_head_chunks with external surface bindings. On any error
// it rolls back all decode chains and external surfaces in strict LIFO order.
// Returns (usedExternal, err). When usedExternal is false and err is nil, no external
// surface bindings were eligible and the caller should proceed with standard PrepareChain.
func (e *Engine) loadDecodePhaseExternal() (bool, error) {
	if !e.extSupported || e.streamDecode {
		return false, nil
	}
	plans := e.inspectDecodeExternalPlans()
	if !plans.anyPlannedExt {
		return false, nil
	}

	loaded := false
	defer func() {
		if !loaded {
			_ = e.unloadDecodeChains()
		}
	}()

	manifest := e.manifest
	decGeom := e.decodeGeom()
	nDec := len(e.decodeChunks)

	anyExtSurf := false
	if plans.allDecOK {
		for ci := 0; ci < nDec; ci++ {
			dc := &e.decodeChunks[ci]
			var prevOut *ane.ExternalSurface
			if ci > 0 && plans.decChainNext[ci-1] {
				prevOut = e.decodeChunks[ci-1].extOut
			}
			needExtOut := (ci+1 < nDec && plans.decChainNext[ci]) ||
				(ci == nDec-1 && (plans.decChainFN || plans.decChainLM))
			if err := e.loadDecodeChunkExternal(ci, dc, plans.decInfos[ci], prevOut, needExtOut, plans.decOutAllocNeed[ci], decGeom); err != nil {
				return true, err
			}
			if dc.extOut != nil || len(dc.extPackedSurfs) > 0 || dc.usesSharedRope || dc.extXChainedIn {
				anyExtSurf = true
			}
		}
		e.extDecodeActive = true
	} else {
		// Decode chunks not 1-stage eligible; load them via standard PrepareChain while
		// still enabling Win 1 (final_norm -> lm_head via extNormedX).
		for ci := range e.decodeChunks {
			dc := &e.decodeChunks[ci]
			wantIn, wantOut := decGeom.ioSizes(dc.ref.LayerCount)
			label := fmt.Sprintf("decode_chunks[%d]", ci)
			pc, err := prepareAndCheckChain(e.tr, manifest.ResolvePath(dc.ref.Chain), e.prepOpts, label, wantIn, wantOut)
			if err != nil {
				return true, err
			}
			dc.chain = pc
		}
	}

	if manifest.FinalNormChain != "" {
		if plans.fnOK && (plans.decChainFN || plans.fnBindExtOut || e.extDecodeActive) {
			var decOut *ane.ExternalSurface
			if plans.decChainFN && nDec > 0 {
				decOut = e.decodeChunks[nDec-1].extOut
			}
			if err := e.loadFinalNormExternal(plans.fnInfo, decOut, plans.fnBindExtOut, plans.lmMaxInAlloc, decGeom); err != nil {
				return true, err
			}
			if e.extNormedX != nil || e.extFinalNormInExt {
				anyExtSurf = true
			}
		} else {
			pc, err := prepareAndCheckChain(
				e.tr,
				manifest.ResolvePath(manifest.FinalNormChain),
				e.prepOpts,
				"final_norm_chain",
				[]int{decGeom.xBytes},
				[]int{decGeom.xBytes},
			)
			if err != nil {
				return true, err
			}
			e.finalNormChain = pc
		}
	} else if plans.decChainLM && nDec > 0 {
		e.extLMHeadIn = e.decodeChunks[nDec-1].extOut
		e.extDecChainLM = true
	}

	if plans.standaloneLMIn && e.extLMHeadIn == nil {
		allocBytes := max(plans.lmMaxInAlloc, decGeom.xBytes)
		s, err := ane.AllocateExternalSurface(e.tr, e.extDevPath, e.extChip, allocBytes, true, true)
		if err != nil {
			return true, fmt.Errorf("lm_head alloc shared extLMHeadIn surface: %w", err)
		}
		clear(s.Bytes())
		e.extNormedX = s
		e.extLMHeadIn = s
		anyExtSurf = true
	}

	e.extFNChainLM = plans.fnChainLM && e.extFinalNorm && e.extNormedX != nil

	useExtLM := plans.allLMOK && e.extLMHeadIn != nil
	if useExtLM {
		e.extLMHeadActive = true
		e.lmAnyReqNonNaN = plans.lmReqNonNaN
		e.lmAnyReqNeNorm = plans.lmReqNeNorm
		e.lmHeadFP16Label = ""
		for ci, info := range plans.lmInfos {
			if info != nil && info.reqNeNorm {
				e.lmHeadFP16Label = e.lmHeadChunks[ci].fp16InputLabel
				break
			}
		}
		if e.lmHeadFP16Label == "" {
			for ci, info := range plans.lmInfos {
				if info != nil && info.reqNonNaN {
					e.lmHeadFP16Label = e.lmHeadChunks[ci].fp16InputLabel
					break
				}
			}
		}
		anyExtSurf = true
	}

	if !e.streamLMHead {
		for ci := range e.lmHeadChunks {
			ch := &e.lmHeadChunks[ci]
			if useExtLM {
				pc, outSl, reqNonNaN, reqNeNorm, err := e.prepareLMHeadChunkExternal(ci, plans.lmInfos[ci])
				if err != nil {
					if isLoadCapacityErr(err) && ci > 0 {
						e.streamLMHead = true
						e.maxResidentLMHead = ci
						if manifest.HasPrefill() {
							e.phaseSwappedPrefill = true
						}
						break
					}
					return true, err
				}
				ch.chain = pc
				ch.extBoundIn = true
				ch.outSlice = outSl
				ch.reqNonNaN = reqNonNaN
				ch.reqNeNorm = reqNeNorm
				if reqNonNaN {
					e.lmAnyReqNonNaN = true
					if e.lmHeadFP16Label == "" {
						e.lmHeadFP16Label = ch.fp16InputLabel
					}
				}
				if reqNeNorm {
					e.lmAnyReqNeNorm = true
					e.lmHeadFP16Label = ch.fp16InputLabel
				}
			} else {
				outBytes := SurfSpan(ch.ref.VocabCount, 1, 1)
				label := fmt.Sprintf("lm_head_chunks[%d]", ci)
				pc, err := prepareAndCheckChain(
					e.tr,
					manifest.ResolvePath(ch.ref.Chain),
					e.prepOpts,
					label,
					[]int{decGeom.xBytes},
					[]int{outBytes},
				)
				if err != nil {
					if isLoadCapacityErr(err) && ci > 0 {
						e.streamLMHead = true
						e.maxResidentLMHead = ci
						if manifest.HasPrefill() {
							e.phaseSwappedPrefill = true
						}
						break
					}
					return true, err
				}
				ch.chain = pc
				ch.extBoundIn = false
				ch.outSlice = nil
				ch.reqNonNaN = false
				ch.reqNeNorm = false
			}
		}
	}

	if !e.streamLMHead {
		e.maxResidentLMHead = len(e.lmHeadChunks)
	}
	e.extEnabled = anyExtSurf
	if e.extDecodeActive {
		e.bindDecodeKVCachesFromDirectSlices()
	} else {
		// Decode chunks loaded via standard PrepareChain (e.g. multi-stage decode +
		// Win 1 final_norm -> lm_head): preserve heap KV caches when kvDetached on
		// phase-swap reload, or bind InputSlice/heap buffers on fresh open.
		for ci := range e.decodeChunks {
			dc := &e.decodeChunks[ci]
			for k := 0; k < dc.ref.LayerCount; k++ {
				layer := dc.ref.LayerStart + k
				if e.kvDetached {
					if e.kCache[layer] == nil {
						e.kCache[layer] = make([]byte, decGeom.kvCacheBytes)
					}
					if e.vCache[layer] == nil {
						e.vCache[layer] = make([]byte, decGeom.kvCacheBytes)
					}
				} else {
					e.kCache[layer] = bindOrAllocInputSurface(dc.chain, 4+2*k, decGeom.kvCacheBytes)
					e.vCache[layer] = bindOrAllocInputSurface(dc.chain, 5+2*k, decGeom.kvCacheBytes)
				}
				dc.inputs[4+2*k] = e.kCache[layer]
				dc.inputs[5+2*k] = e.vCache[layer]
			}
		}
		if e.phaseSwappedPrefill {
			e.detachDecodeKVCaches(decGeom.kvCacheBytes)
		}
	}
	e.decodeLoaded = true
	loaded = true
	return true, nil
}

// loadDecodeChains prepares decode_chunks, optional final_norm_chain, and (when not
// streaming) lm_head_chunks atomically; on any error it rolls back all already-opened
// chains in this phase so zero handles remain open.
func (e *Engine) loadDecodeChains() error {
	if e.streamDecode {
		e.decodeLoaded = true
		return nil
	}

	if e.extSupported {
		usedExt, err := e.loadDecodePhaseExternal()
		if err == nil && usedExt {
			return nil
		}
		if err != nil && isFatalExternalDecodeErr(err) {
			return err
		}
		// Disable external surfaces after fallback so subsequent phase swaps go
		// directly to standard PrepareChain without repeated external retry+rollback.
		e.extSupported = false
	}

	// Entering non-external decode fallback: subsequent standard DecodeLayersStep writes
	// are not incrementally tracked against external-surface FP16 preconditions, so clear
	// per-layer tracking flags to force cached-heap KV validation if external decode reloads.
	clear(e.kvLayerReqNonNaN)
	clear(e.kvLayerReqNeNorm)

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
			if e.canFallbackToStreamDecode(err) {
				e.detachDecodeKVCaches(geom.kvCacheBytes)
				_ = e.unloadDecodeChains()
				e.streamDecode = true
				e.maxResidentDecode = max(1, ci)
				e.decodeLoaded = true
				loaded = true
				return nil
			}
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
			if e.canFallbackToStreamDecode(err) {
				e.detachDecodeKVCaches(geom.kvCacheBytes)
				_ = e.unloadDecodeChains()
				e.streamDecode = true
				e.maxResidentDecode = max(1, len(e.decodeChunks)-1)
				e.decodeLoaded = true
				loaded = true
				return nil
			}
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
				if isLoadCapacityErr(err) && ci > 0 {
					e.streamLMHead = true
					e.maxResidentLMHead = ci
					break
				}
				if ci == 0 && e.canFallbackToStreamDecode(err) {
					e.detachDecodeKVCaches(geom.kvCacheBytes)
					_ = e.unloadDecodeChains()
					e.streamDecode = true
					e.maxResidentDecode = max(1, len(e.decodeChunks)-1)
					e.streamLMHead = true
					e.maxResidentLMHead = 1
					e.decodeLoaded = true
					loaded = true
					return nil
				}
				return err
			}
			ch.chain = pc
			ch.extBoundIn = false
			ch.outSlice = nil
			ch.reqNonNaN = false
			ch.reqNeNorm = false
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
	if e.phaseSwappedPrefill {
		if e.decodeLoaded {
			e.detachDecodeKVCaches(e.decodeGeom().kvCacheBytes)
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

	// Lazy prefill: first try keeping decode chains resident (zero swap penalty when
	// both phases fit in RAM and hardware aperture).
	err := e.loadPrefillChains()
	if err == nil {
		return nil
	}
	if !e.decodeLoaded || (!isLoadCapacityErr(err) && !errors.Is(err, syscall.ENOSPC) && !errors.Is(err, syscall.ENOMEM)) {
		return fmt.Errorf("load prefill phase: %w", err)
	}

	// Capacity/memory limit hit while decode chains are resident (including Mmap ENOMEM
	// caused by resident decode mappings): detach KV caches to heap, unload decode chains
	// (and external surfaces), mark phaseSwappedPrefill, and retry once. Any error on the
	// retry (including Mmap ENOMEM) remains fatal.
	e.phaseSwappedPrefill = true
	if e.decodeLoaded {
		e.detachDecodeKVCaches(e.decodeGeom().kvCacheBytes)
		if uErr := e.unloadDecodeChains(); uErr != nil {
			return fmt.Errorf("unload decode phase for prefill: %w", uErr)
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

// evictFurthestDecodeChunk closes the resident decode chunk furthest from targetIdx
// (breaking ties by least-recently-used timestamp). Passing targetIdx < 0 considers
// all resident decode chunks.
func (e *Engine) evictFurthestDecodeChunk(targetIdx int) (bool, error) {
	bestIdx := -1
	bestDist := -1
	var bestUse uint64
	for j := range e.decodeChunks {
		if j == targetIdx || e.decodeChunks[j].chain == nil {
			continue
		}
		var d int
		if targetIdx < 0 {
			d = j
		} else {
			d = j - targetIdx
			if d < 0 {
				d = -d
			}
		}
		if bestIdx < 0 || d > bestDist || (d == bestDist && e.decodeChunks[j].lastUse < bestUse) {
			bestDist = d
			bestIdx = j
			bestUse = e.decodeChunks[j].lastUse
		}
	}
	if bestIdx < 0 {
		return false, nil
	}
	err := e.decodeChunks[bestIdx].chain.Close()
	e.decodeChunks[bestIdx].chain = nil
	return true, err
}

// evictFurthestLMHeadChunk closes the resident lm_head chunk furthest from targetIdx
// so ping-pong sweeps keep adjacent chunks warm. Passing targetIdx < 0 considers all
// resident lm_head chunks.
func (e *Engine) evictFurthestLMHeadChunk(targetIdx int) (bool, error) {
	bestIdx := -1
	bestDist := -1
	for j := range e.lmHeadChunks {
		if j == targetIdx || e.lmHeadChunks[j].chain == nil {
			continue
		}
		var d int
		if targetIdx < 0 {
			d = j
		} else {
			d = j - targetIdx
			if d < 0 {
				d = -d
			}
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
	e.lmHeadChunks[bestIdx].extBoundIn = false
	e.lmHeadChunks[bestIdx].outSlice = nil
	return true, err
}

// enterStreamDecodeFromRuntime switches an active engine into heap-backed streamDecode
// mode, preserving any live KV caches and any active hidden-state slice backed by
// decode/final_norm OutputSlices or ExternalSurfaces BEFORE tearing down chains.
func (e *Engine) enterStreamDecodeFromRuntime(decGeom layerChunkGeom, activeHidden *[]byte) {
	e.detachDecodeKVCaches(decGeom.kvCacheBytes)
	if e.extEnabled || e.extDecodeActive || e.extLMHeadActive || e.extFinalNorm {
		if activeHidden != nil && len(*activeHidden) > 0 {
			if len(e.extFallbackX) != len(*activeHidden) {
				e.extFallbackX = make([]byte, len(*activeHidden))
			}
			copy(e.extFallbackX, *activeHidden)
			*activeHidden = e.extFallbackX
		} else if e.extLMHeadIn != nil && e.extLMHeadIn.Bytes() != nil && len(e.extLMHeadIn.Bytes()) >= decGeom.xBytes {
			if len(e.extFallbackX) != decGeom.xBytes {
				e.extFallbackX = make([]byte, decGeom.xBytes)
			}
			copy(e.extFallbackX, e.extLMHeadIn.Bytes()[:decGeom.xBytes])
		}
		_ = e.unloadDecodeChains()
		e.decodeLoaded = true
	}
	e.streamDecode = true
	if e.manifest.HasPrefill() {
		e.phaseSwappedPrefill = true
	}
	if e.maxResidentDecode < 1 {
		openDec := 0
		for j := range e.decodeChunks {
			if e.decodeChunks[j].chain != nil {
				openDec++
			}
		}
		e.maxResidentDecode = max(1, openDec)
	}
}

func (e *Engine) ensureDecodeChunkLoaded(ci int) error {
	dc := &e.decodeChunks[ci]
	e.decodeLRUClock++
	dc.lastUse = e.decodeLRUClock
	if dc.chain != nil {
		return nil
	}
	t0 := time.Now()
	decGeom := e.decodeGeom()
	wantIn, wantOut := decGeom.ioSizes(dc.ref.LayerCount)
	label := fmt.Sprintf("decode_chunks[%d]", ci)

	openCount := 0
	for j := range e.decodeChunks {
		if e.decodeChunks[j].chain != nil {
			openCount++
		}
	}
	for openCount >= e.maxResidentDecode && openCount > 0 {
		evicted, err := e.evictFurthestDecodeChunk(ci)
		if err != nil {
			return fmt.Errorf("evict decode chunk for %s: %w", label, err)
		}
		if !evicted {
			break
		}
		openCount--
	}

	path := e.manifest.ResolvePath(dc.ref.Chain)
	for {
		pc, err := prepareAndCheckChain(e.tr, path, e.prepOpts, label, wantIn, wantOut)
		if err == nil {
			dc.chain = pc
			e.decodeSwapDur += time.Since(t0)
			return nil
		}
		if isLoadCapacityErr(err) {
			evicted, evErr := e.evictFurthestLMHeadChunk(-1)
			if evErr != nil {
				return fmt.Errorf("evict lm_head chunk for %s: %w", label, evErr)
			}
			if evicted {
				e.streamLMHead = true
				if e.maxResidentLMHead < 1 {
					e.maxResidentLMHead = 1
				}
				continue
			}
			if e.finalNormChain != nil {
				var closeErr error
				closeChain(&e.finalNormChain, &closeErr)
				if closeErr != nil {
					return fmt.Errorf("evict final_norm for %s: %w", label, closeErr)
				}
				e.streamFinalNorm = true
				continue
			}
			evicted, evErr = e.evictFurthestDecodeChunk(ci)
			if evErr != nil {
				return fmt.Errorf("evict decode chunk after capacity error for %s: %w", label, evErr)
			}
			if evicted {
				if e.maxResidentDecode > 1 {
					e.maxResidentDecode--
				}
				continue
			}
		}
		return err
	}
}

func (e *Engine) ensureFinalNormLoaded(activeHidden *[]byte) error {
	if e.manifest.FinalNormChain == "" || e.finalNormChain != nil {
		return nil
	}
	t0 := time.Now()
	decGeom := e.decodeGeom()
	path := e.manifest.ResolvePath(e.manifest.FinalNormChain)
	for {
		pc, err := prepareAndCheckChain(e.tr, path, e.prepOpts, "final_norm_chain", []int{decGeom.xBytes}, []int{decGeom.xBytes})
		if err == nil {
			e.finalNormChain = pc
			e.decodeSwapDur += time.Since(t0)
			return nil
		}
		if isLoadCapacityErr(err) && (e.streamDecode || e.canFallbackToStreamDecode(err)) {
			if !e.streamDecode {
				e.enterStreamDecodeFromRuntime(decGeom, activeHidden)
				continue
			}
			evicted, evErr := e.evictFurthestLMHeadChunk(-1)
			if evErr != nil {
				return fmt.Errorf("evict lm_head chunk for final_norm_chain: %w", evErr)
			}
			if evicted {
				e.streamLMHead = true
				if e.maxResidentLMHead < 1 {
					e.maxResidentLMHead = 1
				}
				continue
			}
			evicted, evErr = e.evictFurthestDecodeChunk(-1)
			if evErr != nil {
				return fmt.Errorf("evict decode chunk for final_norm_chain: %w", evErr)
			}
			if evicted {
				if e.maxResidentDecode > 1 {
					e.maxResidentDecode--
				}
				continue
			}
		}
		return err
	}
}

func (e *Engine) ensureLMHeadChunkLoaded(ci int, activeHidden *[]byte) error {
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
		var pc *ane.PreparedChain
		var outSl []byte
		var reqNonNaN, reqNeNorm bool
		var err error
		useExt := e.extLMHeadActive && e.extLMHeadIn != nil
		if useExt {
			pc, outSl, reqNonNaN, reqNeNorm, err = e.prepareLMHeadChunkExternal(ci, nil)
		} else {
			pc, err = prepareAndCheckChain(e.tr, path, e.prepOpts, label, []int{xDecBytes}, []int{outBytes})
		}
		if err == nil {
			ch.chain = pc
			ch.extBoundIn = useExt
			ch.outSlice = outSl
			ch.reqNonNaN = reqNonNaN
			ch.reqNeNorm = reqNeNorm
			e.lmHeadSwapDur += time.Since(t0)
			return nil
		}
		if isLoadCapacityErr(err) {
			evicted, evErr := e.evictFurthestLMHeadChunk(ci)
			if evErr != nil {
				return fmt.Errorf("evict lm_head chunk after capacity error for %s: %w", label, evErr)
			}
			if evicted {
				e.streamLMHead = true
				if e.maxResidentLMHead > 1 {
					e.maxResidentLMHead--
				}
				continue
			}
			if e.streamDecode || e.canFallbackToStreamDecode(err) {
				if !e.streamDecode {
					e.enterStreamDecodeFromRuntime(e.decodeGeom(), activeHidden)
					continue
				}
				if e.finalNormChain != nil {
					var closeErr error
					closeChain(&e.finalNormChain, &closeErr)
					if closeErr != nil {
						return fmt.Errorf("evict final_norm for %s: %w", label, closeErr)
					}
					e.streamFinalNorm = true
					continue
				}
				evicted, evErr = e.evictFurthestDecodeChunk(-1)
				if evErr != nil {
					return fmt.Errorf("evict decode chunk for %s: %w", label, evErr)
				}
				if evicted {
					if e.maxResidentDecode > 1 {
						e.maxResidentDecode--
					}
					continue
				}
			}
		}
		return err
	}
}

// Close releases all PreparedChains, ExternalSurfaces, and mapped surface references
// in strict LIFO order. Close is idempotent.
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
	e.kvInvalidErr = nil
	e.lmHeadReadScratch = nil
	return firstErr
}
