package parakeet

import (
	"fmt"
	"time"

	"github.com/aurora-silicon/vane/internal/ane"
)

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
		_ = pc.Close()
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

func (e *ParakeetEngine) encoderChunkOutputBytes(ref EncoderChunkRef) int {
	if ref.IncludesJointEnc {
		return e.encProjBytes
	}
	return e.encBytes
}

// loadEncodeChains prepares enc_stem and all encoder_chunks atomically (LIFO rollback on error).
func (e *ParakeetEngine) loadEncodeChains() error {
	loaded := false
	defer func() {
		if !loaded {
			_ = e.unloadEncodeChains()
		}
	}()

	m := e.manifest
	stemPC, err := prepareAndCheckChain(
		e.tr,
		m.ResolvePath(m.EncStem.Chain),
		e.prepOpts,
		"enc_stem",
		[]int{e.melBytes},
		[]int{e.encBytes},
	)
	if err != nil {
		return err
	}
	e.encStem = stemPC
	e.melSurf = bindOrAllocInputSurface(stemPC, 0, e.melBytes)
	e.encStemIn = [][]byte{e.melSurf}
	e.encStemOut = [][]byte{e.encBufA}

	e.encoderChunks = make([]encoderChunkRuntime, 0, len(m.EncoderChunks))
	for ci, ref := range m.EncoderChunks {
		label := fmt.Sprintf("encoder_chunks[%d]", ci)
		outBytes := e.encoderChunkOutputBytes(ref)
		pc, err := prepareAndCheckChain(
			e.tr,
			m.ResolvePath(ref.Chain),
			e.prepOpts,
			label,
			[]int{e.encBytes, e.encMaskBytes, e.convMaskBytes},
			[]int{outBytes},
		)
		if err != nil {
			return err
		}
		e.encoderChunks = append(e.encoderChunks, encoderChunkRuntime{
			ref:     ref,
			chain:   pc,
			inputs:  make([][]byte, 3),
			outputs: make([][]byte, 1),
		})
	}

	e.encodeLoaded = true
	loaded = true
	return nil
}

func (e *ParakeetEngine) unloadEncodeChains() error {
	var firstErr error
	for i := len(e.encoderChunks) - 1; i >= 0; i-- {
		closeChain(&e.encoderChunks[i].chain, &firstErr)
	}
	closeChain(&e.encStem, &firstErr)
	e.encoderChunks = nil
	e.melSurf = nil
	e.encStemIn = nil
	e.encStemOut = nil
	e.encodeLoaded = false
	return firstErr
}

// loadDecodeChains prepares the 2-stage TDT decoder (pred_step + joint_step) atomically
// with zero-copy InputSlice bindings and full LIFO rollback on error.
func (e *ParakeetEngine) loadDecodeChains() error {
	loaded := false
	defer func() {
		if !loaded {
			_ = e.unloadDecodeChains()
		}
	}()

	m := e.manifest
	predPC, err := prepareAndCheckChain(
		e.tr,
		m.ResolvePath(m.PredStep.Chain),
		e.prepOpts,
		"pred_step",
		[]int{e.stateBytes, e.stateBytes, e.stateBytes, e.stateBytes, e.stateBytes},
		[]int{e.predBytes, e.stateBytes, e.stateBytes, e.stateBytes, e.stateBytes},
	)
	if err != nil {
		return err
	}
	e.predStep = predPC

	jointPC, err := prepareAndCheckChain(
		e.tr,
		m.ResolvePath(m.JointStep.Chain),
		e.prepOpts,
		"joint_step",
		[]int{e.predBytes, e.predBytes},
		[]int{e.logitsBytes},
	)
	if err != nil {
		return err
	}
	e.jointStep = jointPC

	// Bind zero-copy InputSlices only after both chains succeed so a partial failure
	// never leaves dangling mmap references.
	e.predX = bindOrAllocInputSurface(predPC, 0, e.stateBytes)
	e.predH0In = bindOrAllocInputSurface(predPC, 1, e.stateBytes)
	e.predC0In = bindOrAllocInputSurface(predPC, 2, e.stateBytes)
	e.predH1In = bindOrAllocInputSurface(predPC, 3, e.stateBytes)
	e.predC1In = bindOrAllocInputSurface(predPC, 4, e.stateBytes)

	e.jointEncT = bindOrAllocInputSurface(jointPC, 0, e.predBytes)
	e.jointPredU = bindOrAllocInputSurface(jointPC, 1, e.predBytes)

	e.predIn = [][]byte{e.predX, e.predH0In, e.predC0In, e.predH1In, e.predC1In}
	// pred_step writes pred_u directly into joint_step's input[1] surface (zero copy).
	e.predOut = [][]byte{e.jointPredU, e.predH0Out, e.predC0Out, e.predH1Out, e.predC1Out}
	e.jointIn = [][]byte{e.jointEncT, e.jointPredU}
	e.jointOut = [][]byte{e.jointLogitsBuf}

	e.decodeLoaded = true
	loaded = true
	return nil
}

func (e *ParakeetEngine) unloadDecodeChains() error {
	var firstErr error
	closeChain(&e.jointStep, &firstErr)
	closeChain(&e.predStep, &firstErr)
	e.predX = nil
	e.predH0In = nil
	e.predC0In = nil
	e.predH1In = nil
	e.predC1In = nil
	e.jointEncT = nil
	e.jointPredU = nil
	e.predIn = nil
	e.predOut = nil
	e.jointIn = nil
	e.jointOut = nil
	e.decodeLoaded = false
	return firstErr
}

func (e *ParakeetEngine) ensureDecodePhase() error {
	if e.decodeLoaded {
		return nil
	}
	t0 := time.Now()
	if e.encodeLoaded {
		if err := e.unloadEncodeChains(); err != nil {
			return fmt.Errorf("unload encode phase for decode: %w", err)
		}
	}
	if err := e.loadDecodeChains(); err != nil {
		return fmt.Errorf("load decode phase: %w", err)
	}
	e.phaseSwapDur += time.Since(t0)
	return nil
}

// encodeMelStreaming executes enc_stem and each encoder chunk one chain at a time
// (prepare -> StepInto -> Close), allowing 24-layer FastConformer encoders (25 stages)
// to stream cleanly across H17's 13-program simultaneous slot limit without ENOSPC.
func (e *ParakeetEngine) encodeMelStreaming(mel []float32) error {
	e.encStemDur = 0
	e.encChunksDur = 0
	m := e.manifest

	// 1. enc_stem
	tSwap := time.Now()
	stemPC, err := prepareAndCheckChain(
		e.tr,
		m.ResolvePath(m.EncStem.Chain),
		e.prepOpts,
		"enc_stem",
		[]int{e.melBytes},
		[]int{e.encBytes},
	)
	if err != nil {
		return err
	}
	e.phaseSwapDur += time.Since(tSwap)

	melSurf := bindOrAllocInputSurface(stemPC, 0, e.melBytes)
	if err := PackMelSurface(melSurf, mel, m.TMel, m.Mel.NumMelBins); err != nil {
		_ = stemPC.Close()
		return err
	}
	tStem := time.Now()
	_, stepErr := stemPC.StepInto([][]byte{melSurf}, [][]byte{e.encBufA})
	e.encStemDur = time.Since(tStem)
	tSwap = time.Now()
	closeErr := stemPC.Close()
	e.phaseSwapDur += time.Since(tSwap)
	if stepErr != nil {
		return fmt.Errorf("enc_stem step: %w", stepErr)
	}
	if closeErr != nil {
		return fmt.Errorf("close enc_stem: %w", closeErr)
	}
	canonicalizeFP16Bytes(e.encBufA)

	// 2. encoder_chunks (one chain resident at a time)
	curIn, curOut := e.encBufA, e.encBufB
	for ci, ref := range m.EncoderChunks {
		label := fmt.Sprintf("encoder_chunks[%d]", ci)
		outBytes := e.encoderChunkOutputBytes(ref)
		outBuf := curOut
		if ref.IncludesJointEnc {
			outBuf = e.encProjBuf
		}

		tSwap = time.Now()
		pc, err := prepareAndCheckChain(
			e.tr,
			m.ResolvePath(ref.Chain),
			e.prepOpts,
			label,
			[]int{e.encBytes, e.encMaskBytes, e.convMaskBytes},
			[]int{outBytes},
		)
		if err != nil {
			return err
		}
		e.phaseSwapDur += time.Since(tSwap)

		tEnc := time.Now()
		_, stepErr = pc.StepInto([][]byte{curIn, e.encMask, e.convMask}, [][]byte{outBuf})
		e.encChunksDur += time.Since(tEnc)
		tSwap = time.Now()
		closeErr = pc.Close()
		e.phaseSwapDur += time.Since(tSwap)
		if stepErr != nil {
			return fmt.Errorf("%s step: %w", label, stepErr)
		}
		if closeErr != nil {
			return fmt.Errorf("close %s: %w", label, closeErr)
		}
		canonicalizeFP16Bytes(outBuf)
		if !ref.IncludesJointEnc {
			curIn, curOut = curOut, curIn
		}
	}
	return nil
}

// Close releases all PreparedChains in strict LIFO order. Close is idempotent.
func (e *ParakeetEngine) Close() error {
	if e == nil || e.closed {
		return nil
	}
	e.closed = true
	firstErr := e.unloadDecodeChains()
	if err := e.unloadEncodeChains(); err != nil && firstErr == nil {
		firstErr = err
	}
	return firstErr
}
