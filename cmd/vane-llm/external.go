package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"time"

	"github.com/aurora-silicon/vane/internal/ane"
)

// hwxSurfaceSpec describes one physical HWX surface in Mach-O __FVMLIB order.
// Real Vane/Hwx.lean binaries place the 16 KiB-aligned backing allocation size in
// segment vmsize (+0x20) and the exact logical surface byte size in the section
// header size (soff+0x28) and tensor descriptor (n * batchStride).
type hwxSurfaceSpec struct {
	dir         uint32 // 1 = input, 2 = output
	logicalSize int    // exact logical byte span validated against manifest geometry
	allocSize   int    // physical backing allocation size (16 KiB-aligned, >= logicalSize)
}

// packedInputPlan describes one packed physical input surface of a 1-stage DAG chain.
type packedInputPlan struct {
	physIdx     int
	logicalSize int
	allocSize   int
	slots       []ane.ChainPackedInputSlot
}

// packedSurfLayout uniquely identifies a packed [cos, sin, attn_mask] surface layout
// so identical decode chunks can share one CPU-mapped ExternalSurface.
type packedSurfLayout struct {
	logicalSize int
	allocSize   int
	slots       []ane.ChainPackedInputSlot
}

func (a packedSurfLayout) equal(b packedSurfLayout) bool {
	if a.logicalSize != b.logicalSize || a.allocSize != b.allocSize || len(a.slots) != len(b.slots) {
		return false
	}
	for i := range a.slots {
		if a.slots[i] != b.slots[i] {
			return false
		}
	}
	return true
}

func (p packedInputPlan) isRopeMaskOnly() bool {
	if len(p.slots) == 0 {
		return false
	}
	seen := [4]bool{}
	for _, sl := range p.slots {
		if sl.From != "input" || sl.Index < 1 || sl.Index > 3 {
			return false
		}
		if seen[sl.Index] {
			return false
		}
		seen[sl.Index] = true
	}
	return true
}

// singleStageChainInfo summarizes static surface metadata for a 1-stage DAG chain
// inspected before H16LoadExternal.
type singleStageChainInfo struct {
	manifest        *ane.ChainManifest
	chip            uint32
	inSurfSizes     []int
	inAllocSizes    []int
	outSurfSize     int
	outAllocSize    int
	dedicatedPhysIn map[int][]int // logical input idx -> physical input slot(s)
	packedIns       []packedInputPlan
	outOffsets      []int
	outBytes        []int
	reqNonNaN       bool
	reqNeNorm       bool
}

func resolveChainRelPath(baseDir, p string) string {
	if p == "" || filepath.IsAbs(p) || baseDir == "" {
		return p
	}
	return filepath.Join(baseDir, p)
}

func readFixedASCIIZero(buf []byte, off, width int) (string, error) {
	if off+width > len(buf) {
		return "", fmt.Errorf("fixed ASCII at 0x%x exceeds HWX size", off)
	}
	raw := buf[off : off+width]
	nul := bytes.IndexByte(raw, 0)
	if nul < 0 {
		return "", fmt.Errorf("missing NUL terminator in fixed ASCII at 0x%x", off)
	}
	return string(raw[:nul]), nil
}

func alignUpU64(n, align uint64) (uint64, bool) {
	if align == 0 {
		return n, true
	}
	rem := n % align
	if rem == 0 {
		return n, true
	}
	add := align - rem
	if n > ^uint64(0)-add {
		return 0, false
	}
	return n + add, true
}

// parseHWXSurfaceSpecs extracts physical surface directions (1=input, 2=output),
// exact logical byte sizes (from tensor descriptors / section headers), and
// 16 KiB-aligned allocation sizes (from __FVMLIB segment vmsize) in HWX order.
func parseHWXSurfaceSpecs(hwx []byte) ([]hwxSurfaceSpec, error) {
	if len(hwx) < 32 {
		return nil, errors.New("HWX too small (< 32 bytes)")
	}
	ncmds := binary.LittleEndian.Uint32(hwx[0x10:])
	sizeofcmds := binary.LittleEndian.Uint32(hwx[0x14:])
	if uint64(sizeofcmds) > uint64(len(hwx)-32) {
		return nil, errors.New("HWX load commands exceed file length")
	}
	cmdEnd := 32 + int(sizeofcmds)

	// Pass 1: collect exact tensor descriptor spans (n * batchStride) keyed by shortName
	// and LC_BUF_REF (cmd=0x40) address/order -> shortName mappings, matching Vane/Hwx.lean
	// and internal/ane/external.go.
	tensorSpans := map[string]uint64{}
	bufRefByAddr := map[uint64]string{}
	var bufRefs []string
	cursor := 32
	for ci := uint32(0); ci < ncmds; ci++ {
		if cursor+8 > cmdEnd {
			return nil, fmt.Errorf("truncated HWX load command %d", ci)
		}
		cmd := binary.LittleEndian.Uint32(hwx[cursor:])
		cmdsizeU := binary.LittleEndian.Uint32(hwx[cursor+4:])
		if cmdsizeU < 8 || uint64(cmdsizeU) > uint64(cmdEnd-cursor) {
			return nil, fmt.Errorf("invalid HWX cmdsize %d at 0x%x", cmdsizeU, cursor)
		}
		cmdsize := int(cmdsizeU)
		switch {
		case cmd == 0x40 && cmdsize >= 32:
			addr := binary.LittleEndian.Uint64(hwx[cursor+0x10:])
			if name, err := readFixedASCIIZero(hwx, cursor+0x18, 8); err == nil && name != "" {
				if addr != 0 {
					bufRefByAddr[addr] = name
				}
				bufRefs = append(bufRefs, name)
			}
		case cmd == 4 && cmdsize >= 0x80:
			subtype := binary.LittleEndian.Uint32(hwx[cursor+8:])
			if subtype == 3 {
				n := uint64(binary.LittleEndian.Uint32(hwx[cursor+0x28:]))
				batchStride := binary.LittleEndian.Uint64(hwx[cursor+0x50:])
				shortOff := int(binary.LittleEndian.Uint32(hwx[cursor+0x7c:]))
				if shortOff >= 0 && shortOff < cmdsize {
					rest := hwx[cursor+shortOff : cursor+cmdsize]
					if nul := bytes.IndexByte(rest, 0); nul > 0 && n > 0 && batchStride > 0 && batchStride <= math.MaxUint64/n {
						tensorSpans[string(rest[:nul])] = n * batchStride
					}
				}
			}
		}
		cursor += cmdsize
	}

	// Pass 2: collect __FVMLIB surfaces in HWX section order. Real Vane/Hwx.lean binaries
	// name __FVMLIB sections "__const" / "__data" and on H16 align both vmsize and
	// sectSize to 16 KiB, so resolve each surface's shortName via LC_BUF_REF address
	// (falling back to command order, then section name) before looking up tensorSpans.
	var specs []hwxSurfaceSpec
	cursor = 32
	for ci := uint32(0); ci < ncmds; ci++ {
		cmd := binary.LittleEndian.Uint32(hwx[cursor:])
		cmdsize := int(binary.LittleEndian.Uint32(hwx[cursor+4:]))
		if cmd == 0x19 && cmdsize >= 72 {
			segname, err := readFixedASCIIZero(hwx, cursor+8, 16)
			if err != nil {
				return nil, err
			}
			if segname == "__FVMLIB" {
				vmsize := binary.LittleEndian.Uint64(hwx[cursor+0x20:])
				initprot := binary.LittleEndian.Uint32(hwx[cursor+0x3c:])
				nsectsU := binary.LittleEndian.Uint32(hwx[cursor+0x40:])
				if uint64(nsectsU) > uint64(cmdsize-72)/80 {
					return nil, fmt.Errorf("__FVMLIB segment cmdsize %d too small for %d sections", cmdsize, nsectsU)
				}
				nsects := int(nsectsU)
				for si := 0; si < nsects; si++ {
					soff := cursor + 72 + si*80
					sectName, err := readFixedASCIIZero(hwx, soff, 16)
					if err != nil {
						return nil, err
					}
					if initprot != 1 && initprot != 2 {
						return nil, fmt.Errorf("HWX surface %d has invalid direction %d", len(specs), initprot)
					}
					saddr := binary.LittleEndian.Uint64(hwx[soff+0x20:])
					sectSize := binary.LittleEndian.Uint64(hwx[soff+0x28:])

					surfIdx := len(specs)
					shortName := bufRefByAddr[saddr]
					if shortName == "" && surfIdx < len(bufRefs) {
						shortName = bufRefs[surfIdx]
					}
					if shortName == "" {
						shortName = sectName
					}

					logical := sectSize
					if span, ok := tensorSpans[shortName]; ok && span > 0 {
						logical = span
					}
					if logical == 0 {
						logical = vmsize
					}
					if logical == 0 || logical > uint64(math.MaxInt) {
						return nil, fmt.Errorf("HWX surface %d has invalid logical size %d", surfIdx, logical)
					}
					alloc := vmsize
					if logical > alloc {
						alloc = logical
					}
					allocAligned, okAlign := alignUpU64(alloc, ane.PageSize16K)
					if !okAlign || allocAligned == 0 || allocAligned > uint64(math.MaxInt) {
						return nil, fmt.Errorf("HWX surface %d alloc size %d overflows int", surfIdx, alloc)
					}
					specs = append(specs, hwxSurfaceSpec{
						dir:         initprot,
						logicalSize: int(logical),
						allocSize:   int(allocAligned),
					})
				}
			}
		}
		cursor += cmdsize
	}
	if len(specs) < 2 || len(specs) > ane.MaxSurfaces {
		return nil, fmt.Errorf("HWX surface count %d out of range [2, %d]", len(specs), ane.MaxSurfaces)
	}
	return specs, nil
}

// inspectSingleStageChain loads a chain manifest and inspects stage 0's HWX surfaces,
// input layout, logical output offsets, and FP16 soundness preconditions.
// Returns (nil, nil) if the chain is not a single-stage DAG chain eligible for
// external surface binding.
func inspectSingleStageChain(path string, wantIn, wantOut []int) (*singleStageChainInfo, error) {
	cm, err := ane.LoadChainManifest(path)
	if err != nil {
		return nil, err
	}
	if cm.EffectiveKind() != ane.ChainKindDAG || len(cm.Stages) != 1 {
		return nil, nil
	}
	st := cm.Stages[0]
	hwxPath := resolveChainRelPath(cm.BaseDir, st.HWX)
	hwxBytes, err := os.ReadFile(hwxPath)
	if err != nil {
		return nil, fmt.Errorf("read HWX %q: %w", hwxPath, err)
	}
	chip, err := ane.ExpectedChipFromHWX(hwxBytes)
	if err != nil {
		return nil, nil
	}
	specs, err := parseHWXSurfaceSpecs(hwxBytes)
	if err != nil {
		return nil, nil
	}

	var inSizes, inAllocSizes []int
	outSize := -1
	outAllocSize := -1
	outCount := 0
	for _, sp := range specs {
		switch sp.dir {
		case 1:
			inSizes = append(inSizes, sp.logicalSize)
			inAllocSizes = append(inAllocSizes, sp.allocSize)
		case 2:
			outSize = sp.logicalSize
			outAllocSize = sp.allocSize
			outCount++
		}
	}
	if outCount != 1 || outSize <= 0 || len(inSizes) != len(st.Inputs) {
		return nil, nil
	}

	effReqNonNaN := cm.RequiresNonNaNInputs
	effReqNeNorm := cm.RequiresNeNormInputs
	var logicalOuts []ane.StageLogicalOutput
	if st.Manifest != "" {
		manPath := resolveChainRelPath(cm.BaseDir, st.Manifest)
		meta, err := ane.LoadStageManifestMeta(manPath)
		if err != nil {
			return nil, nil
		}
		effReqNonNaN = effReqNonNaN || meta.RequiresNonNaNInputs
		effReqNeNorm = effReqNeNorm || meta.RequiresNeNormInputs
		logicalOuts = meta.Outputs
	}
	if len(logicalOuts) == 0 {
		logicalOuts = []ane.StageLogicalOutput{{
			Offset: 0,
			Bytes:  outSize,
			End:    outSize,
		}}
	}

	if len(cm.Outputs) != len(wantOut) {
		return nil, nil
	}
	outOffsets := make([]int, len(cm.Outputs))
	outBytes := make([]int, len(cm.Outputs))
	for oi, ospec := range cm.Outputs {
		if ospec.Output < 0 || ospec.Output >= len(logicalOuts) {
			return nil, nil
		}
		lo := logicalOuts[ospec.Output]
		if lo.Bytes != wantOut[oi] || lo.Offset < 0 || lo.Offset+lo.Bytes > outSize {
			return nil, nil
		}
		outOffsets[oi] = lo.Offset
		outBytes[oi] = lo.Bytes
	}

	dedicated := make(map[int][]int)
	inPacked := make(map[int]bool)
	var packed []packedInputPlan
	covered := make([]bool, len(wantIn))

	for k, src := range st.Inputs {
		switch src.From {
		case "input":
			if src.Index < 0 || src.Index >= len(wantIn) || inSizes[k] != wantIn[src.Index] {
				return nil, nil
			}
			dedicated[src.Index] = append(dedicated[src.Index], k)
			covered[src.Index] = true
		case "packed":
			for _, sl := range src.Slots {
				if sl.From != "input" || sl.Index < 0 || sl.Index >= len(wantIn) {
					return nil, nil
				}
				if sl.Bytes != wantIn[sl.Index] || sl.DstOffset < 0 || sl.DstOffset > inSizes[k]-sl.Bytes {
					return nil, nil
				}
				if inPacked[sl.Index] {
					return nil, nil
				}
				inPacked[sl.Index] = true
				covered[sl.Index] = true
			}
			packed = append(packed, packedInputPlan{
				physIdx:     k,
				logicalSize: inSizes[k],
				allocSize:   inAllocSizes[k],
				slots:       src.Slots,
			})
		case "const":
			// Handled statically by PrepareChainExternal; never bound externally.
		default:
			return nil, nil
		}
	}

	// Fail closed if any logical input is missing, fanned out across multiple dedicated
	// physical slots (where pc.InputSlice returns false), or bound to both a dedicated
	// slot and a packed slot.
	for g, ok := range covered {
		if !ok && wantIn[g] > 0 {
			return nil, nil
		}
	}
	for g, slots := range dedicated {
		if len(slots) != 1 || inPacked[g] {
			return nil, nil
		}
	}

	return &singleStageChainInfo{
		manifest:        cm,
		chip:            chip,
		inSurfSizes:     inSizes,
		inAllocSizes:    inAllocSizes,
		outSurfSize:     outSize,
		outAllocSize:    outAllocSize,
		dedicatedPhysIn: dedicated,
		packedIns:       packed,
		outOffsets:      outOffsets,
		outBytes:        outBytes,
		reqNonNaN:       effReqNonNaN,
		reqNeNorm:       effReqNeNorm,
	}, nil
}

// hasUniqueDedicatedInput reports whether logical input idx maps to exactly one
// dedicated (non-packed) physical input surface slot.
func (info *singleStageChainInfo) hasUniqueDedicatedInput(idx int) (int, bool) {
	if info == nil {
		return -1, false
	}
	slots := info.dedicatedPhysIn[idx]
	if len(slots) != 1 {
		return -1, false
	}
	for _, p := range info.packedIns {
		for _, sl := range p.slots {
			if sl.Index == idx {
				return -1, false
			}
		}
	}
	return slots[0], true
}

func (info *singleStageChainInfo) requiresFP16Validation() bool {
	return info != nil && (info.reqNonNaN || info.reqNeNorm)
}

// validateNoIntraProgramAliasing enforces the kernel no-intra-program-aliasing rule:
// no two slots of a single H16LoadExternal call may bind the same external surface fd.
func validateNoIntraProgramAliasing(ext *ane.ExternalSurfaceBindings) error {
	if ext == nil {
		return nil
	}
	seen := make(map[int32]string, len(ext.Stage0Inputs)+1)
	for slot, fd := range ext.Stage0Inputs {
		if fd < 0 {
			continue
		}
		if prev, dup := seen[fd]; dup {
			return fmt.Errorf("intra-program external surface fd %d aliased between %s and input[%d]", fd, prev, slot)
		}
		seen[fd] = fmt.Sprintf("input[%d]", slot)
	}
	if ext.Stage0Output != nil && *ext.Stage0Output >= 0 {
		fd := *ext.Stage0Output
		if prev, dup := seen[fd]; dup {
			return fmt.Errorf("intra-program external surface fd %d aliased between %s and output", fd, prev)
		}
	}
	return nil
}

func prepareAndCheckChainExternal(
	tr ane.Transport,
	cm *ane.ChainManifest,
	path string,
	opts ane.ChainPrepareOptions,
	ext *ane.ExternalSurfaceBindings,
	label string,
	wantInputs []int,
	wantOutputs []int,
) (*ane.PreparedChain, error) {
	if err := validateNoIntraProgramAliasing(ext); err != nil {
		return nil, fmt.Errorf("%s: %w", label, err)
	}
	var pc *ane.PreparedChain
	var err error
	if ext != nil && (len(ext.Stage0Inputs) > 0 || (ext.Stage0Output != nil && *ext.Stage0Output >= 0)) {
		pc, err = ane.PrepareChainExternal(tr, cm, opts, ext)
	} else {
		pc, err = ane.PrepareChain(tr, cm, opts)
	}
	if err != nil {
		return nil, fmt.Errorf("%s prepare chain %q: %w", label, path, err)
	}
	if err := validateChainGeometry(pc, label, wantInputs, wantOutputs); err != nil {
		_ = pc.Close()
		return nil, err
	}
	return pc, nil
}

// probeExternalSupport probes DRM_ANE_CAP_H16_EXTERNAL_SURFACES on the target chip
// when InPlace execution is requested. Returns gracefully with supported=false when
// unavailable or unsupported.
func probeExternalSupport(tr ane.Transport, manifest *ModelManifest, opts EngineOptions) (supported bool, devPath string, chip uint32, err error) {
	if !opts.InPlace || opts.DisableExternalSurfaces || len(manifest.DecodeChunks) == 0 {
		return false, "", 0, nil
	}
	if _, ok := tr.(ane.ExternalSurfaceTransport); !ok {
		return false, "", 0, nil
	}
	if tr.PageSize() != ane.PageSize16K {
		return false, "", 0, nil
	}

	// Derive expected chip family from decode_chunks[0]'s first stage HWX when available.
	var expectedChip uint32
	if cm, cmErr := ane.LoadChainManifest(manifest.ResolvePath(manifest.DecodeChunks[0].Chain)); cmErr == nil && len(cm.Stages) > 0 {
		hwxPath := resolveChainRelPath(cm.BaseDir, cm.Stages[0].HWX)
		if hwxBytes, rErr := os.ReadFile(hwxPath); rErr == nil {
			if c, cErr := ane.ExpectedChipFromHWX(hwxBytes); cErr == nil {
				expectedChip = c
			}
		}
	}

	ok, path, probeErr := ane.ProbeExternalSurfaces(tr, opts.Device, expectedChip)
	if probeErr != nil {
		if errors.Is(probeErr, ane.ErrNoMatchingDevice) {
			return false, "", expectedChip, probeErr
		}
		return false, "", expectedChip, nil
	}
	return ok, path, expectedChip, nil
}

func closeExternalSurface(s **ane.ExternalSurface, firstErr *error) {
	if *s == nil {
		return
	}
	if err := (*s).Close(); err != nil && *firstErr == nil {
		*firstErr = err
	}
	*s = nil
}

// closeDecodeExternalSurfaces closes all decode-phase external surfaces in strict
// LIFO order. Callers MUST close all PreparedChains referencing these surfaces first.
func (e *Engine) closeDecodeExternalSurfaces(firstErr *error) {
	closeExternalSurface(&e.extNormedX, firstErr)
	e.extLMHeadIn = nil
	e.extFinalNorm = false
	e.extFinalNormInExt = false
	e.extDecChainLM = false
	e.extFNChainLM = false
	e.extLMHeadActive = false
	e.lmAnyReqNonNaN = false
	e.lmAnyReqNeNorm = false
	e.lmHeadFP16Label = ""
	e.finalNormInSlice = nil
	e.finalNormOutSlice = nil
	e.finalNormReqNonNaN = false
	e.finalNormReqNeNorm = false

	for i := len(e.lmHeadChunks) - 1; i >= 0; i-- {
		e.lmHeadChunks[i].extBoundIn = false
		e.lmHeadChunks[i].outSlice = nil
		e.lmHeadChunks[i].reqNonNaN = false
		e.lmHeadChunks[i].reqNeNorm = false
	}

	for i := len(e.decodeChunks) - 1; i >= 0; i-- {
		dc := &e.decodeChunks[i]
		closeExternalSurface(&dc.extOut, firstErr)
		for p := len(dc.extPackedSurfs) - 1; p >= 0; p-- {
			closeExternalSurface(&dc.extPackedSurfs[p], firstErr)
		}
		dc.extPackedSurfs = nil
		dc.extExec = false
		dc.extXChainedIn = false
		dc.usesSharedRope = false
		dc.xInSlices = nil
		dc.cosInSlices = nil
		dc.sinInSlices = nil
		dc.maskInSlices = nil
		dc.kInSlices = nil
		dc.vInSlices = nil
		dc.xOutSlice = nil
		dc.kNewSlices = nil
		dc.vNewSlices = nil
		dc.reqNonNaN = false
		dc.reqNeNorm = false
	}

	closeExternalSurface(&e.extRopeMask, firstErr)
	e.extRopeMaskLayout = packedSurfLayout{}
	e.extRopeCosSlice = nil
	e.extRopeSinSlice = nil
	e.extRopeMaskSlice = nil

	e.extDecodeActive = false
	e.extEnabled = false
}

// decodeExternalPlans summarizes all eligible external surface bindings across
// decode chunks, optional final_norm, and lm_head chunks.
type decodeExternalPlans struct {
	decInfos        []*singleStageChainInfo
	allDecOK        bool
	fnInfo          *singleStageChainInfo
	fnOK            bool
	lmInfos         []*singleStageChainInfo
	allLMOK         bool
	lmReqNonNaN     bool   // true iff any lm_head chunk requires non-NaN inputs
	lmReqNeNorm     bool   // true iff any lm_head chunk requires non-(-0.0) inputs
	decChainNext    []bool // decChainNext[ci] = true iff dec[ci] output binds zero-copy to dec[ci+1] input x
	decOutAllocNeed []int  // minimum backing allocation size required by consumer of dec[ci] output
	decChainFN      bool   // dec[N-1] output binds zero-copy + fence-chains to final_norm input x
	decChainLM      bool   // dec[N-1] output binds zero-copy + fence-chains directly to lm_head input x (no final_norm)
	fnChainLM       bool   // final_norm output binds zero-copy + fence-chains directly to lm_head input x via extNormedX
	fnBindExtOut    bool   // final_norm output binds shared extNormedX (= extLMHeadIn); safe even when fnChainLM is false due to lm FP16 guard
	standaloneLMIn  bool   // allocate standalone shared extNormedX as extLMHeadIn when neither final_norm nor dec[N-1] binds it
	lmMaxInAlloc    int    // max backing allocation size for input[0] across all lm_head chunks
	anyPlannedExt   bool   // true iff at least one ExternalSurface will actually be bound
}

func (e *Engine) inspectDecodeExternalPlans() decodeExternalPlans {
	m := e.manifest
	decGeom := e.decodeGeom()
	nDec := len(m.DecodeChunks)

	plans := decodeExternalPlans{
		decInfos:        make([]*singleStageChainInfo, nDec),
		decChainNext:    make([]bool, nDec),
		decOutAllocNeed: make([]int, nDec),
		lmInfos:         make([]*singleStageChainInfo, len(m.LMHeadChunks)),
		allDecOK:        nDec > 0,
		allLMOK:         len(m.LMHeadChunks) > 0,
	}

	for ci, ref := range m.DecodeChunks {
		wantIn, wantOut := decGeom.ioSizes(ref.LayerCount)
		info, err := inspectSingleStageChain(m.ResolvePath(ref.Chain), wantIn, wantOut)
		if err != nil || info == nil {
			plans.allDecOK = false
			break
		}
		plans.decInfos[ci] = info
	}

	if m.FinalNormChain != "" {
		info, err := inspectSingleStageChain(m.ResolvePath(m.FinalNormChain), []int{decGeom.xBytes}, []int{decGeom.xBytes})
		if err == nil && info != nil {
			if _, ok := info.hasUniqueDedicatedInput(0); ok && len(info.outOffsets) == 1 && info.outOffsets[0] == 0 {
				plans.fnInfo = info
				plans.fnOK = true
			}
		}
	}

	for ci, ref := range m.LMHeadChunks {
		outBytes := SurfSpan(ref.VocabCount, 1, 1)
		info, err := inspectSingleStageChain(m.ResolvePath(ref.Chain), []int{decGeom.xBytes}, []int{outBytes})
		if err != nil || info == nil {
			plans.allLMOK = false
			break
		}
		xPhys, ok := info.hasUniqueDedicatedInput(0)
		if !ok {
			plans.allLMOK = false
			break
		}
		if info.inAllocSizes[xPhys] > plans.lmMaxInAlloc {
			plans.lmMaxInAlloc = info.inAllocSizes[xPhys]
		}
		if info.reqNonNaN {
			plans.lmReqNonNaN = true
		}
		if info.reqNeNorm {
			plans.lmReqNeNorm = true
		}
		plans.lmInfos[ci] = info
	}
	anyLMReqFP16 := plans.lmReqNonNaN || plans.lmReqNeNorm

	// Never allow uninspected ANE-to-ANE zero-copy fence chaining into a downstream stage
	// that requires FP16 NaN / -0.0 input preconditions (soundness guard).
	if plans.allDecOK {
		for ci := 0; ci < nDec; ci++ {
			cur := plans.decInfos[ci]
			xOutAtZero := len(cur.outOffsets) > 0 && cur.outOffsets[0] == 0
			if !xOutAtZero {
				continue
			}
			if ci+1 < nDec {
				next := plans.decInfos[ci+1]
				if xPhys, ok := next.hasUniqueDedicatedInput(0); ok && !next.requiresFP16Validation() {
					plans.decChainNext[ci] = true
					plans.decOutAllocNeed[ci] = next.inAllocSizes[xPhys]
				}
			} else {
				if m.FinalNormChain != "" && plans.fnOK && !plans.fnInfo.requiresFP16Validation() {
					if xPhys, ok := plans.fnInfo.hasUniqueDedicatedInput(0); ok {
						plans.decChainFN = true
						plans.decOutAllocNeed[ci] = plans.fnInfo.inAllocSizes[xPhys]
					}
				} else if m.FinalNormChain == "" && plans.allLMOK && !anyLMReqFP16 {
					plans.decChainLM = true
					plans.decOutAllocNeed[ci] = plans.lmMaxInAlloc
				}
			}
		}
	}

	if m.FinalNormChain != "" && plans.fnOK && plans.allLMOK {
		// final_norm may still write its output into shared extNormedX (= extLMHeadIn)
		// when lm_head enforces FP16 preconditions: fnChainLM stays false so final_norm
		// completes synchronously and CPU validates cached xBufB ONCE before launching
		// all N lm_head chunks in one unbroken H16_EXEC_SYNC fence chain.
		plans.fnBindExtOut = true
		if !anyLMReqFP16 {
			plans.fnChainLM = true
		}
	}

	// Even when neither final_norm nor decode_chunks[N-1] binds extLMHeadIn directly
	// (e.g. no final_norm with guarded lm_head, or multi-stage final_norm with 1-stage
	// lm_head), all lm_head chunks read the exact same hidden vector, so allocate one
	// shared extLMHeadIn surface to run all N chunks in a single fence chain.
	if plans.allLMOK && !plans.fnBindExtOut && !plans.decChainLM {
		plans.standaloneLMIn = true
	}

	if plans.fnBindExtOut || plans.standaloneLMIn || plans.decChainFN || plans.decChainLM {
		plans.anyPlannedExt = true
	}
	if !plans.anyPlannedExt && plans.allDecOK {
		for ci := 0; ci < nDec; ci++ {
			if plans.decChainNext[ci] || len(plans.decInfos[ci].packedIns) > 0 {
				plans.anyPlannedExt = true
				break
			}
		}
	}

	return plans
}

// loadDecodeChunkExternal prepares decode_chunks[ci] using external surface bindings
// for inter-chunk x chaining and/or packed input surfaces (e.g., packed KV caches or
// packed [cos, sin, mask]).
func (e *Engine) loadDecodeChunkExternal(
	ci int,
	dc *decodeChunkRuntime,
	info *singleStageChainInfo,
	prevOut *ane.ExternalSurface,
	needExtOut bool,
	consumerOutAlloc int,
	decGeom layerChunkGeom,
) error {
	L := dc.ref.LayerCount
	wantIn, wantOut := decGeom.ioSizes(L)
	label := fmt.Sprintf("decode_chunks[%d]", ci)

	bindings := &ane.ExternalSurfaceBindings{
		Stage0Inputs: make(map[int]int32),
	}

	var chunkPackedSurfs []*ane.ExternalSurface
	var outSurf *ane.ExternalSurface
	cleanupNew := func() {
		var ignored error
		closeExternalSurface(&outSurf, &ignored)
		for p := len(chunkPackedSurfs) - 1; p >= 0; p-- {
			closeExternalSurface(&chunkPackedSurfs[p], &ignored)
		}
	}

	ok := false
	defer func() {
		if !ok {
			cleanupNew()
		}
	}()

	// 1. Bind x input to previous chunk's external output when directly chained.
	xChainedIn := false
	if prevOut != nil {
		if xPhys, hasDedX := info.hasUniqueDedicatedInput(0); hasDedX {
			bindings.Stage0Inputs[xPhys] = prevOut.FD
			xChainedIn = true
		}
	}

	// 2. Bind CPU-mapped ExternalSurfaces to every packed physical input slot so
	// ExecSync can run without StepInto copies (including direct packed KV caches!).
	usesSharedRope := false
	sharedHasCos := false
	sharedHasSin := false
	sharedHasMask := false
	type boundPacked struct {
		plan packedInputPlan
		surf *ane.ExternalSurface
	}
	var boundPackeds []boundPacked

	for _, p := range info.packedIns {
		allocBytes := max(p.logicalSize, p.allocSize)
		if p.isRopeMaskOnly() {
			layout := packedSurfLayout{logicalSize: p.logicalSize, allocSize: p.allocSize, slots: p.slots}
			if e.extRopeMask == nil {
				s, err := ane.AllocateExternalSurface(e.tr, e.extDevPath, e.extChip, allocBytes, true, true)
				if err != nil {
					return fmt.Errorf("%s alloc shared rope/mask surface: %w", label, err)
				}
				clear(s.Bytes())
				e.extRopeMask = s
				e.extRopeMaskLayout = layout
				for _, sl := range p.slots {
					slBuf := s.Bytes()[sl.DstOffset : sl.DstOffset+sl.Bytes : sl.DstOffset+sl.Bytes]
					switch sl.Index {
					case 1:
						e.extRopeCosSlice = slBuf
					case 2:
						e.extRopeSinSlice = slBuf
					case 3:
						e.extRopeMaskSlice = slBuf
					}
				}
			}
			if e.extRopeMaskLayout.equal(layout) && !usesSharedRope {
				bindings.Stage0Inputs[p.physIdx] = e.extRopeMask.FD
				usesSharedRope = true
				for _, sl := range p.slots {
					switch sl.Index {
					case 1:
						sharedHasCos = true
					case 2:
						sharedHasSin = true
					case 3:
						sharedHasMask = true
					}
				}
				continue
			}
		}

		s, err := ane.AllocateExternalSurface(e.tr, e.extDevPath, e.extChip, allocBytes, true, true)
		if err != nil {
			return fmt.Errorf("%s alloc packed input[%d] surface: %w", label, p.physIdx, err)
		}
		clear(s.Bytes())
		chunkPackedSurfs = append(chunkPackedSurfs, s)
		bindings.Stage0Inputs[p.physIdx] = s.FD
		boundPackeds = append(boundPackeds, boundPacked{plan: p, surf: s})
	}

	// 3. Allocate per-chunk external output surface when consumed zero-copy downstream.
	if needExtOut {
		allocBytes := max(info.outAllocSize, info.outSurfSize, consumerOutAlloc, decGeom.xBytes)
		s, err := ane.AllocateExternalSurface(e.tr, e.extDevPath, e.extChip, allocBytes, true, true)
		if err != nil {
			return fmt.Errorf("%s alloc external output surface: %w", label, err)
		}
		clear(s.Bytes())
		outSurf = s
		outFD := s.FD
		bindings.Stage0Output = &outFD
	}

	// 4. Prepare chain with external bindings.
	path := e.manifest.ResolvePath(dc.ref.Chain)
	pc, err := prepareAndCheckChainExternal(e.tr, info.manifest, path, e.prepOpts, bindings, label, wantIn, wantOut)
	if err != nil {
		return err
	}

	// 5. Wire all direct input/output slices so ExecSync needs zero intermediate copies.
	var xInSlices, cosInSlices, sinInSlices, maskInSlices [][]byte
	kInSlices := make([][]byte, L)
	vInSlices := make([][]byte, L)

	// Dedicated non-external inputs use pc.InputSlice(g).
	for g := 0; g < len(wantIn); g++ {
		if g == 0 && xChainedIn {
			continue
		}
		if _, isDed := info.hasUniqueDedicatedInput(g); !isDed {
			continue
		}
		sl, hasSl := pc.InputSlice(g)
		if !hasSl || len(sl) != wantIn[g] {
			_ = pc.Close()
			return fmt.Errorf("%s missing InputSlice(%d) for external execution", label, g)
		}
		switch g {
		case 0:
			xInSlices = append(xInSlices, sl)
		case 1:
			cosInSlices = append(cosInSlices, sl)
		case 2:
			sinInSlices = append(sinInSlices, sl)
		case 3:
			maskInSlices = append(maskInSlices, sl)
		default:
			k := (g - 4) / 2
			if (g-4)%2 == 0 {
				clear(sl)
				kInSlices[k] = sl
			} else {
				clear(sl)
				vInSlices[k] = sl
			}
		}
	}

	// Packed inputs use sub-slices of their CPU-mapped ExternalSurfaces.
	for _, bp := range boundPackeds {
		raw := bp.surf.Bytes()
		for _, sl := range bp.plan.slots {
			sub := raw[sl.DstOffset : sl.DstOffset+sl.Bytes : sl.DstOffset+sl.Bytes]
			switch sl.Index {
			case 0:
				xInSlices = append(xInSlices, sub)
			case 1:
				cosInSlices = append(cosInSlices, sub)
			case 2:
				sinInSlices = append(sinInSlices, sub)
			case 3:
				maskInSlices = append(maskInSlices, sub)
			default:
				k := (sl.Index - 4) / 2
				if (sl.Index-4)%2 == 0 {
					kInSlices[k] = sub
				} else {
					vInSlices[k] = sub
				}
			}
		}
	}

	// Fail closed if any required logical input slice was not wired.
	if (!xChainedIn && len(xInSlices) == 0) ||
		(!sharedHasCos && len(cosInSlices) == 0) ||
		(!sharedHasSin && len(sinInSlices) == 0) ||
		(!sharedHasMask && len(maskInSlices) == 0) {
		_ = pc.Close()
		return fmt.Errorf("%s incomplete direct input bindings for external execution", label)
	}
	for k := 0; k < L; k++ {
		if kInSlices[k] == nil || vInSlices[k] == nil {
			_ = pc.Close()
			return fmt.Errorf("%s missing direct KV slice for layer offset %d", label, k)
		}
	}

	// Wire direct output slices (from extOut or pc.OutputSlice).
	var xOutSlice []byte
	kNewSlices := make([][]byte, L)
	vNewSlices := make([][]byte, L)
	if outSurf != nil {
		raw := outSurf.Bytes()
		xOutSlice = raw[info.outOffsets[0] : info.outOffsets[0]+info.outBytes[0] : info.outOffsets[0]+info.outBytes[0]]
		for k := 0; k < L; k++ {
			kOff := info.outOffsets[1+2*k]
			kLen := info.outBytes[1+2*k]
			vOff := info.outOffsets[2+2*k]
			vLen := info.outBytes[2+2*k]
			kNewSlices[k] = raw[kOff : kOff+kLen : kOff+kLen]
			vNewSlices[k] = raw[vOff : vOff+vLen : vOff+vLen]
		}
	} else {
		var hasOut bool
		xOutSlice, hasOut = pc.OutputSlice(0)
		if !hasOut || len(xOutSlice) != decGeom.xBytes {
			_ = pc.Close()
			return fmt.Errorf("%s missing OutputSlice(0)", label)
		}
		for k := 0; k < L; k++ {
			kSl, okK := pc.OutputSlice(1 + 2*k)
			vSl, okV := pc.OutputSlice(2 + 2*k)
			if !okK || !okV || len(kSl) != decGeom.kvNewBytes || len(vSl) != decGeom.kvNewBytes {
				_ = pc.Close()
				return fmt.Errorf("%s missing OutputSlice for layer offset %d KV", label, k)
			}
			kNewSlices[k] = kSl
			vNewSlices[k] = vSl
		}
	}

	dc.chain = pc
	dc.extExec = true
	dc.extXChainedIn = xChainedIn
	dc.extPackedSurfs = chunkPackedSurfs
	dc.extOut = outSurf
	dc.usesSharedRope = usesSharedRope
	dc.xInSlices = xInSlices
	dc.cosInSlices = cosInSlices
	dc.sinInSlices = sinInSlices
	dc.maskInSlices = maskInSlices
	dc.kInSlices = kInSlices
	dc.vInSlices = vInSlices
	dc.xOutSlice = xOutSlice
	dc.kNewSlices = kNewSlices
	dc.vNewSlices = vNewSlices
	dc.reqNonNaN = info.reqNonNaN
	dc.reqNeNorm = info.reqNeNorm || pc.RequiresNeNormInputs()
	ok = true
	return nil
}

// loadFinalNormExternal prepares final_norm_chain with optional external input
// (from decode_chunks[N-1].extOut) and external output (extNormedX for lm_head).
func (e *Engine) loadFinalNormExternal(
	info *singleStageChainInfo,
	decOut *ane.ExternalSurface,
	needExtNormedX bool,
	lmMaxInAlloc int,
	decGeom layerChunkGeom,
) error {
	bindings := &ane.ExternalSurfaceBindings{
		Stage0Inputs: make(map[int]int32),
	}
	inExt := false
	if decOut != nil {
		if xPhys, ok := info.hasUniqueDedicatedInput(0); ok {
			bindings.Stage0Inputs[xPhys] = decOut.FD
			inExt = true
		}
	}

	var normedSurf *ane.ExternalSurface
	if needExtNormedX {
		allocBytes := max(info.outAllocSize, info.outSurfSize, lmMaxInAlloc, decGeom.xBytes)
		s, err := ane.AllocateExternalSurface(e.tr, e.extDevPath, e.extChip, allocBytes, true, true)
		if err != nil {
			return fmt.Errorf("final_norm_chain alloc extNormedX surface: %w", err)
		}
		clear(s.Bytes())
		normedSurf = s
		outFD := s.FD
		bindings.Stage0Output = &outFD
	}

	path := e.manifest.ResolvePath(e.manifest.FinalNormChain)
	pc, err := prepareAndCheckChainExternal(
		e.tr, info.manifest, path, e.prepOpts, bindings,
		"final_norm_chain", []int{decGeom.xBytes}, []int{decGeom.xBytes},
	)
	if err != nil {
		var ignored error
		closeExternalSurface(&normedSurf, &ignored)
		return err
	}

	var inSlice []byte
	if inExt {
		inSlice = decOut.Bytes()[:decGeom.xBytes:decGeom.xBytes]
	} else {
		sl, ok := pc.InputSlice(0)
		if !ok || len(sl) != decGeom.xBytes {
			_ = pc.Close()
			var ignored error
			closeExternalSurface(&normedSurf, &ignored)
			return errors.New("final_norm_chain missing InputSlice(0)")
		}
		inSlice = sl
	}

	var outSlice []byte
	if normedSurf != nil {
		outSlice = normedSurf.Bytes()[:decGeom.xBytes:decGeom.xBytes]
	} else {
		sl, ok := pc.OutputSlice(0)
		if !ok || len(sl) != decGeom.xBytes {
			_ = pc.Close()
			return errors.New("final_norm_chain missing OutputSlice(0)")
		}
		outSlice = sl
	}

	e.finalNormChain = pc
	e.extNormedX = normedSurf
	e.extFinalNorm = true
	e.extFinalNormInExt = inExt
	e.finalNormInSlice = inSlice
	e.finalNormOutSlice = outSlice
	e.finalNormReqNonNaN = info.reqNonNaN
	e.finalNormReqNeNorm = info.reqNeNorm || pc.RequiresNeNormInputs()
	if normedSurf != nil {
		e.extLMHeadIn = normedSurf
	}
	return nil
}

// prepareLMHeadChunkExternal prepares lm_head_chunks[ci] binding input[0] to e.extLMHeadIn
// and obtaining direct OutputSlice(0) for zero-copy logit unpacking.
func (e *Engine) prepareLMHeadChunkExternal(ci int, info *singleStageChainInfo) (*ane.PreparedChain, []byte, bool, bool, error) {
	ch := &e.lmHeadChunks[ci]
	xBytes := SurfSpan(e.manifest.HiddenSize, 1, 1)
	outBytes := SurfSpan(ch.ref.VocabCount, 1, 1)
	label := fmt.Sprintf("lm_head_chunks[%d]", ci)

	if info == nil {
		var err error
		info, err = inspectSingleStageChain(e.manifest.ResolvePath(ch.ref.Chain), []int{xBytes}, []int{outBytes})
		if err != nil {
			return nil, nil, false, false, err
		}
		if info == nil {
			return nil, nil, false, false, fmt.Errorf("%s not eligible for external surface binding", label)
		}
	}
	xPhys, ok := info.hasUniqueDedicatedInput(0)
	if !ok {
		return nil, nil, false, false, fmt.Errorf("%s input[0] is not a unique dedicated surface", label)
	}

	bindings := &ane.ExternalSurfaceBindings{
		Stage0Inputs: map[int]int32{xPhys: e.extLMHeadIn.FD},
	}
	path := e.manifest.ResolvePath(ch.ref.Chain)
	pc, err := prepareAndCheckChainExternal(
		e.tr, info.manifest, path, e.prepOpts, bindings,
		label, []int{xBytes}, []int{outBytes},
	)
	if err != nil {
		return nil, nil, false, false, err
	}
	outSlice, hasOut := pc.OutputSlice(0)
	if !hasOut || len(outSlice) != outBytes {
		_ = pc.Close()
		return nil, nil, false, false, fmt.Errorf("%s missing OutputSlice(0)", label)
	}
	return pc, outSlice, info.reqNonNaN, info.reqNeNorm || pc.RequiresNeNormInputs(), nil
}

// closeFence closes an open sync_file fence fd if non-negative and resets it to -1.
func (e *Engine) closeFence(fd *int32) {
	if *fd >= 0 {
		_ = e.tr.Close(int(*fd))
		*fd = -1
	}
}

// drainAndCloseFence waits for an open sync_file fence to signal before closing it
// and resetting *fence to -1, ensuring any in-flight async ANE stages have finished
// writing surfaces before the caller reuses or unmaps them.
func (e *Engine) drainAndCloseFence(fence *int32) error {
	if *fence < 0 {
		return nil
	}
	var waitErr error
	extTr := e.extTr
	if extTr == nil {
		extTr, _ = e.tr.(ane.ExternalSurfaceTransport)
	}
	if extTr != nil {
		waitErr = extTr.WaitFence(*fence)
	}
	e.closeFence(fence)
	return waitErr
}

func sameBacking(a, b []byte) bool {
	return len(a) > 0 && len(b) > 0 && &a[0] == &b[0]
}

func (e *Engine) isDeviceOutputSlice(buf []byte) bool {
	if len(buf) == 0 {
		return false
	}
	if sameBacking(buf, e.finalNormOutSlice) {
		return true
	}
	if e.extNormedX != nil && sameBacking(buf, e.extNormedX.Bytes()) {
		return true
	}
	if e.extLMHeadIn != nil && sameBacking(buf, e.extLMHeadIn.Bytes()) {
		return true
	}
	if n := len(e.decodeChunks); n > 0 && sameBacking(buf, e.decodeChunks[n-1].xOutSlice) {
		return true
	}
	return false
}

func (e *Engine) cachedCopyForValidation(buf []byte) []byte {
	if !e.isDeviceOutputSlice(buf) {
		return buf
	}
	copy(e.xBufB, buf)
	return e.xBufB
}

// copyKVDecodeRowCompact reads the active 2*headDim FP16 bytes per KV head from a
// decode k_new/v_new surface [1, H_kv, 1, headDim] once into compact cached scratch
// [H_kv * 2 * headDim] (avoiding uncopied row-padding bytes and repeated WC reads).
func copyKVDecodeRowCompact(dst, src []byte, numKVHeads, headDim int) {
	rowStride := SurfRow(headDim)
	copyBytes := 2 * headDim
	if rowStride == copyBytes {
		copy(dst, src[:numKVHeads*copyBytes])
		return
	}
	for h := 0; h < numKVHeads; h++ {
		srcOff := h * rowStride
		dstOff := h * copyBytes
		copy(dst[dstOff:dstOff+copyBytes], src[srcOff:srcOff+copyBytes])
	}
}

// writeKVDecodeSlotCompact writes a compact [H_kv * 2 * headDim] cached KV row into
// slot pos of the persistent KV cache [1, H_kv, cacheSlots, headDim].
func writeKVDecodeSlotCompact(cache, compactRow []byte, pos, numKVHeads, cacheSlots, headDim int) {
	if pos < 0 || pos >= cacheSlots {
		return
	}
	rowStride := SurfRow(headDim)
	cachePlane := SurfPlane(cacheSlots, headDim)
	copyBytes := 2 * headDim
	for h := 0; h < numKVHeads; h++ {
		srcOff := h * copyBytes
		dstOff := h*cachePlane + pos*rowStride
		copy(cache[dstOff:dstOff+copyBytes], compactRow[srcOff:srcOff+copyBytes])
	}
}

func (e *Engine) validatePrefillKVBuffer(prefillNew []byte, rowsToWrite, prefillLen, numKVHeads, headDim int, reqNonNaN, reqNeNorm bool, label string) error {
	if (!reqNonNaN && !reqNeNorm) || rowsToWrite <= 0 {
		return nil
	}
	rowStride := SurfRow(headDim)
	srcPlane := SurfPlane(prefillLen, headDim)
	copyBytes := 2 * headDim
	if rowStride == copyBytes && rowsToWrite == prefillLen {
		e.fp16Buf1[0] = prefillNew[:numKVHeads*srcPlane]
		return ane.ValidateFP16Inputs(e.fp16Buf1[:], reqNonNaN, reqNeNorm, label)
	}
	for h := 0; h < numKVHeads; h++ {
		planeBase := h * srcPlane
		if rowStride == copyBytes {
			e.fp16Buf1[0] = prefillNew[planeBase : planeBase+rowsToWrite*rowStride]
			if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], reqNonNaN, reqNeNorm, label); err != nil {
				return err
			}
			continue
		}
		for r := 0; r < rowsToWrite; r++ {
			off := planeBase + r*rowStride
			e.fp16Buf1[0] = prefillNew[off : off+copyBytes]
			if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], reqNonNaN, reqNeNorm, label); err != nil {
				return err
			}
		}
	}
	return nil
}

// validatePrefillKVForDecode validates newly computed prefill K/V rows in cached Go
// heap memory BEFORE scattering them into e.kCache/e.vCache whenever the decode chunk
// owning layer enforces FP16 preconditions, preserving the inductive KV validity
// invariant across prefill -> decode with zero WC dma-buf readback.
func (e *Engine) validatePrefillKVForDecode(layer int, kNew, vNew []byte, p0, prefillLen, persistSlots int) {
	if p0 < 0 || p0 >= persistSlots {
		return
	}
	reqNonNaN := e.kvLayerReqNonNaN[layer]
	reqNeNorm := e.kvLayerReqNeNorm[layer]
	if (!reqNonNaN && !reqNeNorm) || e.kvInvalidErr[layer] != nil {
		return
	}
	rowsToWrite := prefillLen
	if p0+rowsToWrite > persistSlots {
		rowsToWrite = persistSlots - p0
	}
	if err := e.validatePrefillKVBuffer(kNew, rowsToWrite, prefillLen, e.manifest.NumKVHeads, e.manifest.HeadDim, reqNonNaN, reqNeNorm, e.kvKLabels[layer]); err != nil {
		e.kvInvalidErr[layer] = err
		return
	}
	if err := e.validatePrefillKVBuffer(vNew, rowsToWrite, prefillLen, e.manifest.NumKVHeads, e.manifest.HeadDim, reqNonNaN, reqNeNorm, e.kvVLabels[layer]); err != nil {
		e.kvInvalidErr[layer] = err
	}
}

// validateDecodeChunkFP16Inputs enforces requires_non_nan_inputs / requires_ne_norm_inputs
// on all logical inputs of dc before ExecSync (preserving parity with PreparedChain.StepInto)
// without reading back WC dma-bufs:
//   - KV caches are validated incrementally as rows are written (in writeDecodeNewKVFromSlices
//     and validatePrefillKVForDecode); any poisoned layer is rejected via e.kvInvalidErr[layer].
//   - x is validated from cached Go heap (xCached: e.xBufA for chunk 0, e.xBufB for unchained ci > 0).
//   - RoPE cos/sin and causal mask are validated from cached e.cosStep/e.sinStep/e.maskStep once per step.
func (e *Engine) validateDecodeChunkFP16Inputs(dc *decodeChunkRuntime, xCached []byte, ropeCheckedNonNaN, ropeCheckedNeNorm *bool) error {
	if !dc.reqNonNaN && !dc.reqNeNorm {
		return nil
	}
	for k := 0; k < dc.ref.LayerCount; k++ {
		layer := dc.ref.LayerStart + k
		if err := e.kvInvalidErr[layer]; err != nil {
			return err
		}
	}
	if len(xCached) > 0 {
		e.fp16Buf1[0] = xCached
		if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], dc.reqNonNaN, dc.reqNeNorm, dc.fp16InputLabel); err != nil {
			return err
		}
	}
	if (dc.reqNonNaN && !*ropeCheckedNonNaN) || (dc.reqNeNorm && !*ropeCheckedNeNorm) {
		e.fp16Buf3[0] = e.cosStep
		e.fp16Buf3[1] = e.sinStep
		e.fp16Buf3[2] = e.maskStep
		if err := ane.ValidateFP16Inputs(e.fp16Buf3[:], dc.reqNonNaN, dc.reqNeNorm, dc.fp16InputLabel); err != nil {
			return err
		}
		if dc.reqNonNaN || dc.reqNeNorm {
			*ropeCheckedNonNaN = true
		}
		if dc.reqNeNorm {
			*ropeCheckedNeNorm = true
		}
	}
	return nil
}

// packDecodeStepInputsDirect packs embed, RoPE cos/sin, and causal mask directly into
// the ANE-mapped / external-surface input buffers of decode chunks before ExecSync.
func (e *Engine) packDecodeStepInputsDirect(tokenID int32, pos int) error {
	if err := PackEmbedDecode(e.xBufA, e.embed, tokenID, e.manifest.HiddenSize); err != nil {
		return err
	}
	PackRoPEDecode(e.cosStep, e.sinStep, e.cosTable, e.sinTable, pos, e.manifest.HeadDim)
	FillDecodeMask(e.maskStep, pos, e.manifest.CtxLen, e.maskFP16)

	if e.extRopeMask != nil {
		if e.extRopeCosSlice != nil {
			copy(e.extRopeCosSlice, e.cosStep)
		}
		if e.extRopeSinSlice != nil {
			copy(e.extRopeSinSlice, e.sinStep)
		}
		if e.extRopeMaskSlice != nil {
			copy(e.extRopeMaskSlice, e.maskStep)
		}
	}

	// Write chunk 0's x input directly, and always write every non-shared cos/sin/mask
	// slice (including chunks that share only a subset such as [cos, sin] with dedicated mask).
	dc0 := &e.decodeChunks[0]
	for _, sl := range dc0.xInSlices {
		copy(sl, e.xBufA)
	}
	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		for _, sl := range dc.cosInSlices {
			copy(sl, e.cosStep)
		}
		for _, sl := range dc.sinInSlices {
			copy(sl, e.sinStep)
		}
		for _, sl := range dc.maskInSlices {
			copy(sl, e.maskStep)
		}
	}
	return nil
}

// writeDecodeNewKVFromSlices copies newly computed K/V rows from each decode chunk's
// direct output slices into the persistent KV cache at slot pos. When a chunk enforces
// FP16 input preconditions, each new row is read ONCE into cached Go-heap scratch,
// validated, and written unconditionally into e.kCache/e.vCache (preserving exact byte
// parity with non-external decode for any subsequent PrefillStep or standard fallback);
// poisoned rows also record the first error in e.kvInvalidErr[layer], blocking
// subsequent external ExecSync calls until Reset().
func (e *Engine) writeDecodeNewKVFromSlices(pos int) {
	P := e.manifest.CtxLen - 1
	if pos >= P {
		return
	}
	numKVHeads := e.manifest.NumKVHeads
	headDim := e.manifest.HeadDim
	for ci := range e.decodeChunks {
		dc := &e.decodeChunks[ci]
		validate := dc.reqNonNaN || dc.reqNeNorm
		for k := 0; k < dc.ref.LayerCount; k++ {
			layer := dc.ref.LayerStart + k
			if !validate {
				WriteKVDecodeSlot(e.kCache[layer], dc.kNewSlices[k], pos, numKVHeads, P, headDim)
				WriteKVDecodeSlot(e.vCache[layer], dc.vNewSlices[k], pos, numKVHeads, P, headDim)
				continue
			}

			copyKVDecodeRowCompact(e.kvRowScratch, dc.kNewSlices[k], numKVHeads, headDim)
			e.fp16Buf1[0] = e.kvRowScratch
			if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], dc.reqNonNaN, dc.reqNeNorm, e.kvKLabels[layer]); err != nil {
				if e.kvInvalidErr[layer] == nil {
					e.kvInvalidErr[layer] = err
				}
			}
			writeKVDecodeSlotCompact(e.kCache[layer], e.kvRowScratch, pos, numKVHeads, P, headDim)

			copyKVDecodeRowCompact(e.kvRowScratch, dc.vNewSlices[k], numKVHeads, headDim)
			e.fp16Buf1[0] = e.kvRowScratch
			if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], dc.reqNonNaN, dc.reqNeNorm, e.kvVLabels[layer]); err != nil {
				if e.kvInvalidErr[layer] == nil {
					e.kvInvalidErr[layer] = err
				}
			}
			writeKVDecodeSlotCompact(e.vCache[layer], e.kvRowScratch, pos, numKVHeads, P, headDim)
		}
	}
}

// execSyncStep submits one single-stage PreparedChain via H16_EXEC_SYNC chained onto
// *fence. On success it closes the consumed *fence and updates *fence to the returned
// out-fence (when wantOutFence is true) or closes any stray returned fence and resets
// *fence to -1 (when wantOutFence is false). On any error (including a missing
// out_fence_fd when wantOutFence is true), it closes any stray out-fence and drains
// *fence via WaitFence before closing it so earlier async stages complete before
// returning, joining any wait error via errors.Join.
func (e *Engine) execSyncStep(pc *ane.PreparedChain, fence *int32, wantOutFence bool) error {
	nextFence, err := pc.ExecSync(*fence, wantOutFence)
	if err == nil && wantOutFence && nextFence < 0 {
		err = fmt.Errorf("kernel returned invalid out_fence_fd %d", nextFence)
	}
	if err != nil {
		e.closeFence(&nextFence)
		if werr := e.drainAndCloseFence(fence); werr != nil {
			err = errors.Join(err, fmt.Errorf("wait for in-flight stages: %w", werr))
		}
		return err
	}
	e.closeFence(fence)
	if wantOutFence {
		*fence = nextFence
	} else {
		e.closeFence(&nextFence)
	}
	return nil
}

// execDecodeLayersSync runs all decode chunks via H16_EXEC_SYNC, chaining contiguous
// external-bound chunks with sync_file fences. If chainToNext is true and the final
// decode chunk feeds final_norm / lm_head zero-copy, returns the live outFenceFD
// (caller must close it); otherwise blocks until completion and returns -1.
func (e *Engine) execDecodeLayersSync(tokenID int32, chainToNext bool) (outFence int32, err error) {
	pos := e.pos
	if packErr := e.packDecodeStepInputsDirect(tokenID, pos); packErr != nil {
		return -1, packErr
	}

	fence := int32(-1)
	defer func() {
		if err != nil && fence >= 0 {
			if werr := e.drainAndCloseFence(&fence); werr != nil {
				err = errors.Join(err, fmt.Errorf("wait for in-flight stages: %w", werr))
			}
		}
	}()

	var ropeCheckedNonNaN, ropeCheckedNeNorm bool
	curXCached := e.xBufA
	nDec := len(e.decodeChunks)
	for ci := 0; ci < nDec; ci++ {
		dc := &e.decodeChunks[ci]
		if valErr := e.validateDecodeChunkFP16Inputs(dc, curXCached, &ropeCheckedNonNaN, &ropeCheckedNeNorm); valErr != nil {
			return -1, fmt.Errorf("decode_chunks[%d] at pos=%d: %w", ci, pos, valErr)
		}
		if ci > 0 && !dc.extXChainedIn && curXCached != nil {
			for _, dst := range dc.xInSlices {
				copy(dst, curXCached)
			}
		}

		var wantOutFence bool
		if ci+1 < nDec {
			wantOutFence = e.decodeChunks[ci+1].extXChainedIn
		} else {
			wantOutFence = chainToNext
		}

		if execErr := e.execSyncStep(dc.chain, &fence, wantOutFence); execErr != nil {
			return -1, fmt.Errorf("decode_chunks[%d] exec_sync at pos=%d: %w", ci, pos, execErr)
		}

		if ci+1 < nDec && !e.decodeChunks[ci+1].extXChainedIn {
			// Next chunk either packs x or enforces FP16 input validation; fence was waited synchronously above.
			next := &e.decodeChunks[ci+1]
			if next.reqNonNaN || next.reqNeNorm || len(next.xInSlices) > 1 {
				copy(e.xBufB, dc.xOutSlice)
				curXCached = e.xBufB
			} else {
				for _, dst := range next.xInSlices {
					copy(dst, dc.xOutSlice)
				}
				curXCached = nil
			}
		} else {
			curXCached = nil
		}
	}
	return fence, nil
}

// decodeLayersStepExternal executes one decode token through all decode_chunks via
// H16_EXEC_SYNC, writes k_new/v_new to KV caches, and advances e.pos.
func (e *Engine) decodeLayersStepExternal(tokenID int32) ([]byte, error) {
	tLayers := time.Now()
	pos := e.pos
	if _, err := e.execDecodeLayersSync(tokenID, false); err != nil {
		return nil, err
	}
	e.writeDecodeNewKVFromSlices(pos)
	e.decodeLayersDur += time.Since(tLayers)
	e.pos++
	return e.decodeChunks[len(e.decodeChunks)-1].xOutSlice, nil
}

// execLogitsWithFence executes optional final_norm and all lm_head_chunks starting
// from an optional incoming sync_file fence (ownership transferred: always drained
// on error and closed before returning). Uses one unbroken H16_EXEC_SYNC chain across
// final_norm and all resident lm_head chunks when extLMHeadActive && !streamLMHead.
// When onDecodeSynced is non-nil, it is invoked once the incoming decode fence has
// completed (after final_norm when streaming lm_head, or after the final resident
// lm_head chunk) and before any streaming lm_head reload could evict decode surfaces.
func (e *Engine) execLogitsWithFence(inFence int32, xHidden []byte, inputAlreadyInPlace bool, onDecodeSynced func()) (logits []float32, err error) {
	fence := inFence
	defer func() {
		if fence >= 0 {
			if werr := e.drainAndCloseFence(&fence); werr != nil {
				waitErr := fmt.Errorf("wait for in-flight stages: %w", werr)
				if err != nil {
					err = errors.Join(err, waitErr)
				} else {
					logits = nil
					err = waitErr
				}
			}
		}
	}()

	syncedCalled := false
	notifySynced := func() {
		if !syncedCalled && onDecodeSynced != nil {
			syncedCalled = true
			onDecodeSynced()
		}
	}

	nLM := len(e.lmHeadChunks)
	allLMResident := !e.streamLMHead && e.extLMHeadActive

	if e.manifest.FinalNormChain != "" {
		tFN := time.Now()
		if e.extFinalNorm {
			needCopy := !inputAlreadyInPlace && len(xHidden) > 0 && !sameBacking(xHidden, e.finalNormInSlice)
			if e.finalNormReqNonNaN || e.finalNormReqNeNorm {
				var checkBuf []byte
				if !inputAlreadyInPlace {
					checkBuf = e.cachedCopyForValidation(xHidden)
				} else {
					copy(e.xBufB, e.finalNormInSlice)
					checkBuf = e.xBufB
				}
				e.fp16Buf1[0] = checkBuf
				if valErr := ane.ValidateFP16Inputs(e.fp16Buf1[:], e.finalNormReqNonNaN, e.finalNormReqNeNorm, "final_norm_chain input"); valErr != nil {
					return nil, valErr
				}
				if needCopy {
					copy(e.finalNormInSlice, checkBuf)
				}
			} else if needCopy {
				copy(e.finalNormInSlice, xHidden)
			}
			wantOutFence := allLMResident && nLM > 0 && e.extFNChainLM
			if execErr := e.execSyncStep(e.finalNormChain, &fence, wantOutFence); execErr != nil {
				return nil, fmt.Errorf("final_norm_chain exec_sync: %w", execErr)
			}
			e.finalNormDur += time.Since(tFN)
			if !wantOutFence {
				notifySynced()
			}
			xHidden = e.finalNormOutSlice
			inputAlreadyInPlace = e.extLMHeadActive && e.extLMHeadIn != nil && sameBacking(e.finalNormOutSlice, e.extLMHeadIn.Bytes())
		} else {
			if fence >= 0 {
				if werr := e.drainAndCloseFence(&fence); werr != nil {
					return nil, fmt.Errorf("wait for in-flight stages: %w", werr)
				}
			}
			notifySynced()
			if loadErr := e.ensureFinalNormLoaded(&xHidden); loadErr != nil {
				return nil, loadErr
			}
			if e.isDeviceOutputSlice(xHidden) {
				copy(e.xBufA, xHidden)
				xHidden = e.xBufA
			}
			dst := e.xBufB
			if len(xHidden) > 0 && &xHidden[0] == &e.xBufB[0] {
				dst = e.xBufA
			}
			e.finalNormIn[0] = xHidden
			e.finalNormOut[0] = dst
			if _, stepErr := e.finalNormChain.StepInto(e.finalNormIn, e.finalNormOut); stepErr != nil {
				return nil, fmt.Errorf("final_norm_chain step: %w", stepErr)
			}
			e.finalNormDur += time.Since(tFN)
			xHidden = dst
			inputAlreadyInPlace = false
		}
	}

	// Validate the single shared lm_head hidden input ONCE against the union of FP16
	// preconditions across all lm_head_chunks (in cached Go heap — zero WC
	// element-by-element readback) BEFORE copying into extLMHeadIn or submitting any
	// lm_head ExecSync.
	var lmCachedX []byte
	if !inputAlreadyInPlace && len(xHidden) > 0 && !e.isDeviceOutputSlice(xHidden) {
		lmCachedX = xHidden
	}
	var lmValidatedNonNaN, lmValidatedNeNorm bool
	ensureLMCachedX := func() []byte {
		if lmCachedX != nil {
			return lmCachedX
		}
		if !inputAlreadyInPlace && len(xHidden) > 0 {
			copy(e.xBufB, xHidden)
			lmCachedX = e.xBufB
			return lmCachedX
		}
		if e.extLMHeadIn != nil {
			xBytes := SurfSpan(e.manifest.HiddenSize, 1, 1)
			copy(e.xBufB, e.extLMHeadIn.Bytes()[:xBytes])
			lmCachedX = e.xBufB
			return lmCachedX
		}
		return nil
	}
	validateLMHeadInputUnion := func() error {
		reqNonNaN := e.lmAnyReqNonNaN
		reqNeNorm := e.lmAnyReqNeNorm
		label := e.lmHeadFP16Label
		for ci := 0; ci < nLM; ci++ {
			ch := &e.lmHeadChunks[ci]
			if ch.reqNonNaN {
				reqNonNaN = true
				if label == "" {
					label = ch.fp16InputLabel
				}
			}
			if ch.reqNeNorm {
				reqNeNorm = true
				label = ch.fp16InputLabel
			}
		}
		if !reqNonNaN && !reqNeNorm {
			return nil
		}
		buf := ensureLMCachedX()
		if len(buf) == 0 {
			return nil
		}
		e.fp16Buf1[0] = buf
		if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], reqNonNaN, reqNeNorm, label); err != nil {
			return err
		}
		if reqNonNaN || reqNeNorm {
			lmValidatedNonNaN = true
		}
		if reqNeNorm {
			lmValidatedNeNorm = true
		}
		return nil
	}
	validateLMHeadChunkIfNeeded := func(ch *lmHeadChunkRuntime) error {
		needNonNaN := ch.reqNonNaN && !lmValidatedNonNaN
		needNeNorm := ch.reqNeNorm && !lmValidatedNeNorm
		if !needNonNaN && !needNeNorm {
			return nil
		}
		buf := ensureLMCachedX()
		if len(buf) == 0 {
			return nil
		}
		e.fp16Buf1[0] = buf
		if err := ane.ValidateFP16Inputs(e.fp16Buf1[:], ch.reqNonNaN, ch.reqNeNorm, ch.fp16InputLabel); err != nil {
			return err
		}
		if ch.reqNonNaN || ch.reqNeNorm {
			lmValidatedNonNaN = true
		}
		if ch.reqNeNorm {
			lmValidatedNeNorm = true
		}
		return nil
	}

	if allLMResident {
		if valErr := validateLMHeadInputUnion(); valErr != nil {
			return nil, valErr
		}
		if !inputAlreadyInPlace && e.extLMHeadIn != nil {
			if fence >= 0 {
				if werr := e.drainAndCloseFence(&fence); werr != nil {
					return nil, fmt.Errorf("wait for in-flight stages: %w", werr)
				}
				notifySynced()
			}
			src := xHidden
			if lmCachedX != nil {
				src = lmCachedX
			}
			inBuf := e.extLMHeadIn.Bytes()[:len(src)]
			if len(src) > 0 && !sameBacking(src, inBuf) {
				copy(inBuf, src)
			}
		}
		tExec := time.Now()
		for ci := 0; ci < nLM; ci++ {
			ch := &e.lmHeadChunks[ci]
			wantOutFence := ci+1 < nLM
			if execErr := e.execSyncStep(ch.chain, &fence, wantOutFence); execErr != nil {
				return nil, fmt.Errorf("lm_head_chunks[%d] exec_sync: %w", ci, execErr)
			}
		}
		e.lmHeadExecDur += time.Since(tExec)
		notifySynced()
		for ci := 0; ci < nLM; ci++ {
			ch := &e.lmHeadChunks[ci]
			e.unpackLMHeadChunkFromDevice(ch.outSlice, ch.ref.VocabStart, ch.ref.VocabCount)
		}
		return e.logits, nil
	}

	// Streaming lm_head (still uses extLMHeadIn + OutputSlice(0) when extLMHeadActive!)
	// or non-external lm_head path.
	if e.extLMHeadActive && e.extLMHeadIn != nil {
		if fence >= 0 {
			if werr := e.drainAndCloseFence(&fence); werr != nil {
				return nil, fmt.Errorf("wait for in-flight stages: %w", werr)
			}
			notifySynced()
		}
		if valErr := validateLMHeadInputUnion(); valErr != nil {
			return nil, valErr
		}
		if !inputAlreadyInPlace {
			src := xHidden
			if lmCachedX != nil {
				src = lmCachedX
			}
			inBuf := e.extLMHeadIn.Bytes()[:len(src)]
			if len(src) > 0 && !sameBacking(src, inBuf) {
				copy(inBuf, src)
			}
		}
	} else if e.isDeviceOutputSlice(xHidden) {
		if fence >= 0 {
			if werr := e.drainAndCloseFence(&fence); werr != nil {
				return nil, fmt.Errorf("wait for in-flight stages: %w", werr)
			}
			notifySynced()
		}
		copy(e.xBufB, xHidden)
		xHidden = e.xBufB
	}
	reverse := e.streamLMHead && e.lmHeadReverse
	for step := 0; step < nLM; step++ {
		ci := step
		if reverse {
			ci = nLM - 1 - step
		}
		if e.lmHeadChunks[ci].chain == nil && fence >= 0 {
			if werr := e.drainAndCloseFence(&fence); werr != nil {
				return nil, fmt.Errorf("wait for in-flight stages: %w", werr)
			}
			notifySynced()
		}
		// Pass &xHidden so enterStreamDecodeFromRuntime snapshots xHidden BEFORE
		// unloadDecodeChains unmaps any decode/final_norm surface backing it.
		if loadErr := e.ensureLMHeadChunkLoaded(ci, &xHidden); loadErr != nil {
			return nil, loadErr
		}
		ch := &e.lmHeadChunks[ci]
		tExec := time.Now()
		if ch.extBoundIn {
			if valErr := validateLMHeadChunkIfNeeded(ch); valErr != nil {
				return nil, valErr
			}
			if execErr := e.execSyncStep(ch.chain, &fence, false); execErr != nil {
				return nil, fmt.Errorf("lm_head_chunks[%d] exec_sync: %w", ci, execErr)
			}
			e.lmHeadExecDur += time.Since(tExec)
			notifySynced()
			e.unpackLMHeadChunkFromDevice(ch.outSlice, ch.ref.VocabStart, ch.ref.VocabCount)
		} else {
			if fence >= 0 {
				if werr := e.drainAndCloseFence(&fence); werr != nil {
					return nil, fmt.Errorf("wait for in-flight stages: %w", werr)
				}
				notifySynced()
			}
			ch.inputs[0] = xHidden
			if _, stepErr := ch.chain.StepInto(ch.inputs, ch.outs); stepErr != nil {
				return nil, fmt.Errorf("lm_head_chunks[%d] step: %w", ci, stepErr)
			}
			e.lmHeadExecDur += time.Since(tExec)
			notifySynced()
			UnpackLMHeadChunk(e.logits, ch.outBuf, ch.ref.VocabStart, ch.ref.VocabCount)
		}
	}
	if e.streamLMHead && nLM > 1 {
		e.lmHeadReverse = !e.lmHeadReverse
	}
	return e.logits, nil
}

// decodeTokenToLogits executes one full decode token (decode_chunks -> final_norm -> lm_head).
// When external surfaces connect decode_chunks to final_norm / lm_head, the entire
// forward pass runs in a single unbroken H16_EXEC_SYNC fence chain with one final wait
// before writing k_new/v_new to KV caches and unpacking logits.
func (e *Engine) decodeTokenToLogits(tokenID int32) ([]float32, error) {
	if e == nil || e.closed {
		return nil, errors.New("engine is closed")
	}
	if e.pos >= e.manifest.CtxLen {
		return nil, fmt.Errorf("decode step at pos=%d exceeds ctx_len=%d", e.pos, e.manifest.CtxLen)
	}
	if err := e.ensureDecodePhase(); err != nil {
		return nil, err
	}

	if !e.extDecodeActive {
		hidden, err := e.DecodeLayersStep(tokenID)
		if err != nil {
			return nil, err
		}
		return e.ComputeLogits(hidden)
	}

	// Can decode_chunks[N-1] chain directly via fence into final_norm or resident lm_head?
	canChainToLogits := (e.manifest.FinalNormChain != "" && e.extFinalNormInExt) ||
		(e.manifest.FinalNormChain == "" && e.extDecChainLM && !e.streamLMHead)

	tLayers := time.Now()
	pos := e.pos
	fence, err := e.execDecodeLayersSync(tokenID, canChainToLogits)
	if err != nil {
		return nil, err
	}
	e.decodeLayersDur += time.Since(tLayers)

	var onDecodeSynced func()
	if canChainToLogits {
		onDecodeSynced = func() {
			e.writeDecodeNewKVFromSlices(pos)
		}
	} else {
		e.writeDecodeNewKVFromSlices(pos)
	}

	lastX := e.decodeChunks[len(e.decodeChunks)-1].xOutSlice
	logits, err := e.execLogitsWithFence(fence, lastX, canChainToLogits, onDecodeSynced)
	if err != nil {
		return nil, err
	}
	e.pos++
	return logits, nil
}
