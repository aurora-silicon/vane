module

public import Vane.Frontend.Lower
public import Vane.Elf.SpatialServerEmit

import Vane.Proofs.Elf.SpatialServerRequest
import Vane.Proofs.Elf.SpatialServerStartup
import Vane.Proofs.Elf.ServerTarget
import Vane.Proofs.Elf.ServerResp
import Vane.Proofs.Elf.ServerExecBridge
import Vane.Proofs.Elf.OutputSize
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.VerifyTile
import all Vane.Proofs.E2E
import all Vane.Proofs.VerifyTileView
import all Vane.Proofs.Elf.SpatialServerLayout
import all Vane.Proofs.Elf.SpatialServerSurface
import all Vane.UnifiedChain

public section

/-!
# Spatially Tiled `VaneServer` End-to-End Soundness Assembly (`Vane.Proofs.Elf.SpatialServerE2E`)

Assembles the `.spatialTile vt` branch of `S_compileOnnxToServerElf_e2e_sound` (`compileSpatialTiled_server_e2e_sound`):
1. `compileOnnxBytes_spatial_desc_inputs` & `compileOnnxBytes_spatial_input_bridge`: extracts
   `P.fullDesc` and typed `xs : P.fullDesc.Inputs` for any `ValidOnnxInputs rawOnnx opts frame`.
2. `spBuildFrameExecWitness`: constructs `SpatialFrameExecWitness P frame outSurfs`,
   `evalOnnxBytes rawOnnx opts frame = .ok outSurfs`, and exact input/output byte counts via
   `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`, `validateSpatialTiledWithViews_extract`,
   `validateCompiledTileProgram_sound`, `OutputSize.runProgram_singleton_output_size`, and
   `runTiledConcurrent_canonicalPadding`.
3. `compileSpatialTiled_server_e2e_sound`: assembles `Elf16KPageSafe`, non-vacuity, `srvInitValid`
   inhabitation, and all 6 clauses of `S_vaneServer_e2e_sound`.
-/

namespace Vane.Proofs.Elf.SpatialServerE2E

open AsmCore
open AsmCore.Process
open Arm64
open Vane.IR
open Vane.Pe
open Vane.Ane
open Vane.Hwx
open Vane.Verify
open Vane.Backend.SpatialTile
open Vane.VerifyTileView
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs
open Vane.Proofs.E2E
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.OutputSize
open Vane.Proofs.Elf.ServerTarget
open Vane.Proofs.Elf.ServerResp
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerExecBridge
open Vane.Proofs.Elf.SpatialServerPlan
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerStartup
open Vane.Proofs.Elf.SpatialServerStep
open Vane.Proofs.Elf.SpatialServerRequest

-- ============================================================================
-- 1. ONNX Input Bridge for `.spatialTile vt`
-- ============================================================================

private theorem compileOnnxBytes_spatial_desc_inputs
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vt : VerifiedTiledWithViews}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .spatialTile vt) :
    ∃ (model : Vane.Frontend.Onnx.OnnxModel) (inSpecs : Array OnnxInputSpec)
      (fullDesc : MultiDagAneDesc),
      Vane.Frontend.Onnx.parseOnnx rawOnnx = .ok model ∧
      extractOnnxInputSpecs model.graph = .ok inSpecs ∧
      extractMultiDagAne? vt.prog = some fullDesc ∧
      ∃ hRtInSz : fullDesc.runtimeInputs.size = inSpecs.size,
        ∀ i (hi : i < fullDesc.runtimeInputs.size),
          (fullDesc.runtimeInputs[i]'hi).dims = (inSpecs[i]'(hRtInSz ▸ hi)).dims := by
  unfold compileOnnxBytes at hComp
  obtain ⟨model, hParse, hModel⟩ := ProofHelpers.except_bind_ok hComp
  unfold compileOnnxModel at hModel
  obtain ⟨⟨⟩, _, h1⟩ := ProofHelpers.except_bind_ok hModel
  obtain ⟨g0, hLowerOnnx, h3⟩ := ProofHelpers.except_bind_ok h1
  obtain ⟨aneProg, hLowerAne, h4⟩ := ProofHelpers.except_bind_ok h3
  have hLowerUnf := hLowerOnnx
  unfold lowerOnnxToCore at hLowerUnf
  obtain ⟨_, _, hL00⟩ := ProofHelpers.except_bind_ok hLowerUnf
  obtain ⟨⟨initSpecs, _, _, _⟩, _, hL0⟩ := ProofHelpers.except_bind_ok hL00
  obtain ⟨inSpecs, hInSpecs, hL1⟩ := ProofHelpers.except_bind_ok hL0
  obtain ⟨_, hL2⟩ := ProofHelpers.except_ite_throw_ok hL1
  obtain ⟨⟨_, coreNodes⟩, _, hL3⟩ := ProofHelpers.except_bind_ok hL2
  obtain ⟨coreOutputs, _, hL4⟩ := ProofHelpers.except_bind_ok hL3
  obtain ⟨⟨⟩, hValG0, hPureG0⟩ := ProofHelpers.except_bind_ok hL4
  cases hPureG0
  let resIn := registerOnnxInputs inSpecs.toList 0 [] []
  let g0Def : SSAGraph CoreOp := {
    target := opts.target
    inputs := resIn.2.2.toArray
    nodes := coreNodes.toArray
    outputs := coreOutputs.toArray
  }
  have hwf0 : WellFormed g0Def := validateGraph_ok_implies_wellFormed g0Def hValG0
  let gLift : SSAGraph CoreOp := layoutLiftCore g0Def
  have hwfLift : WellFormed gLift := Vane.Proofs.wellFormed_layoutLiftCore g0Def hwf0
  generalize hg1Eq : (fuseConvActBitExactCore gLift).1 = g1 at hLowerAne
  have hwf1 : WellFormed g1 := by rw [← hg1Eq]; exact wellFormed_fuseConvActBitExactCore gLift hwfLift
  have hwfDce : WellFormed (dce g1) := Vane.Proofs.wellFormed_dce g1 hwf1
  let g2 : SSAGraph CoreOp := viewSimplify (dce g1) (compileOnnxViewFuelFor (dce g1))
  have hwf2 : WellFormed g2 :=
    (Vane.Proofs.evalGraph_viewSimplify coreFp16QuantSem coreFp16QuantSem_viewLaw (compileOnnxViewFuelFor (dce g1))).1 (dce g1) hwfDce
  let g3 : SSAGraph CoreOp := (fuseMatmulTransposeBitExactLoop (g2.nodes.size + 1) g2 0).1
  have hG3In : g3.inputs = g0Def.inputs :=
    (Vane.Proofs.fuseMatmulTransposeBitExactLoop_inputs (g2.nodes.size + 1) g2 0 hwf2).trans
      ((viewSimplify_inputs (dce g1) (compileOnnxViewFuelFor (dce g1))).trans
        ((show g1.inputs = gLift.inputs from by rw [← hg1Eq]; exact fuseConvActBitExactCore_inputs gLift).trans
          (Vane.Proofs.layoutLiftCore_inputs g0Def)))
  have hCore : MultiCoreDagGraph g3 := lowerCoreToAne_strict_multiCoreDag g3 _ aneProg hLowerAne
  have hG0InList : g0Def.inputs.toList =
      inSpecs.toList.zipIdx.map fun p =>
        (0 + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType)) := by
    simp only [g0Def, resIn]
    simpa using registerOnnxInputs_inputs_list inSpecs.toList 0 [] []
  obtain ⟨hDag, _, _, _, _⟩ := lowerCoreToAne_multi_sound g3 _ aneProg hCore hLowerAne
  have hVtProg : vt.prog = aneProg := by
    by_cases hSp : (opts.spatialTileMode != .off) = true
    · simp only [hSp, ↓reduceIte] at h4
      obtain ⟨_, _, hSealSp⟩ := ProofHelpers.except_bind_ok h4
      obtain ⟨vt', hK, _, hP, _⟩ := sealUnifiedSpatialTiled_kind hSealSp
      rw [hK] at hKind; cases hKind; exact hP
    · have hSpF : (opts.spatialTileMode != .off) = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hPt : (opts.partitionMode == .off) = true
      · simp only [hPt, ↓reduceIte] at h4
        obtain ⟨_, _, hSealS⟩ := compileSingle_sealed h4
        obtain ⟨_, _, hK, _, _⟩ := sealUnifiedSingle_kind hSealS
        rw [hK] at hKind; cases hKind
      · have hPtF : (opts.partitionMode == .off) = false := Bool.eq_false_iff.mpr hPt
        simp only [hPtF, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨_, _, hSealP⟩ := ProofHelpers.except_bind_ok h4
        obtain ⟨_, hK, _, _⟩ := sealUnifiedPartitioned_kind hSealP
        rw [hK] at hKind; cases hKind
  let fullDesc : MultiDagAneDesc := multiDagAneDesc aneProg hDag
  have hFullExt : extractMultiDagAne? vt.prog = some fullDesc := by
    rw [hVtProg]; exact extractMultiDagAne_eq_some_desc hDag
  have hCoreExt := extractMultiCoreDag_eq_some_desc hCore
  have hDescIn : (multiCoreDagDesc g3 hCore).inputs.toList =
      inSpecs.toList.zipIdx.map (fun p => ({ id := 0 + p.2, dims := p.1.dims } : DagAneInput)) := by
    unfold extractMultiCoreDag? at hCoreExt
    split at hCoreExt
    · cases hCoreExt
    · rw [hG3In, hG0InList, extractDagInputsLogical_of_specs inSpecs.toList 0] at hCoreExt
      cases hSpecsList : inSpecs.toList with
      | nil => simp [hSpecsList] at hCoreExt
      | cons sp0 spRest =>
        simp only [hSpecsList, List.zipIdx_cons, List.map_cons] at hCoreExt
        cases hNds : extractCoreDagNodes true _ [] [] _ _ g3.nodes.toList with
        | none => rw [hNds] at hCoreExt; cases hCoreExt
        | some rNds =>
          rw [hNds] at hCoreExt; dsimp only at hCoreExt
          split at hCoreExt
          · cases hCoreExt
          · cases hOuts : resolveCoreOutputs _ _ _ _ _ g3.outputs.toList with
            | none => rw [hOuts] at hCoreExt; cases hCoreExt
            | some rOuts =>
              rw [hOuts] at hCoreExt
              have hDescEq := Option.some.inj hCoreExt
              rw [← hDescEq]; simp
  have hValCore := lowerCoreToAne_validated g3 _ aneProg hLowerAne
  have hMatchRt : ∃ relRt,
      Vane.Backend.ValidateCoreToAne.matchInputs fullDesc.runtimeInputs.toList
        (multiCoreDagDesc g3 hCore).inputs.toList = .ok relRt := by
    unfold Vane.Backend.ValidateCoreToAne.validateCoreToAne at hValCore
    rw [hCoreExt, extractMultiDagAne_eq_some_desc hDag] at hValCore
    dsimp only at hValCore
    split at hValCore
    · cases hValCore
    · split at hValCore
      · cases hValCore
      · obtain ⟨relRt, hM, _⟩ := ProofHelpers.except_bind_ok hValCore
        exact ⟨relRt, hM⟩
  obtain ⟨relRt, hMatchRt⟩ := hMatchRt
  obtain ⟨hMatchLen, hMatchDims⟩ := matchInputs_dims_eq hMatchRt
  have hRtInSz : fullDesc.runtimeInputs.size = inSpecs.size := by
    have h1 := hMatchLen; rw [hDescIn] at h1
    simpa [Array.length_toList] using h1
  refine ⟨model, inSpecs, fullDesc, hParse, hInSpecs, hFullExt, hRtInSz, fun i hi => ?_⟩
  have h1 : (fullDesc.runtimeInputs[i]'hi).dims =
      ((multiCoreDagDesc g3 hCore).inputs.toList[i]'(hMatchLen ▸ (by simpa using hi))).dims := by
    rw [← Array.getElem_toList]; exact hMatchDims i (by simpa using hi)
  have h2 : ((multiCoreDagDesc g3 hCore).inputs.toList[i]'(hMatchLen ▸ (by simpa using hi))).dims =
      (inSpecs[i]'(hRtInSz ▸ hi)).dims := by
    have hcongr : ∀ {l1 l2 : List DagAneInput} (he : l1 = l2) (j : Nat) (hj1 : j < l1.length) (hj2 : j < l2.length),
        l1[j]'hj1 = l2[j]'hj2 := by intro l1 l2 he; subst he; intros; rfl
    have hiSp : i < inSpecs.size := hRtInSz ▸ hi
    rw [hcongr hDescIn i (hMatchLen ▸ (by simpa using hi)) (by simp [hiSp])]; simp
  exact h1.trans h2

private theorem surfSpan_even_sp (d : TensorDims) : surfSpan d % 2 = 0 := by
  unfold surfSpan surfPlane surfRow Vane.Binary.alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hRow : (let rem := 2 * d.w % 64
      if (rem == 0) = true then 2 * d.w else 2 * d.w + (64 - rem)) % 2 = 0 := by
    dsimp only; split <;> omega
  rw [Nat.mul_mod, Nat.mul_mod d.h, hRow]; simp

private theorem compileOnnxBytes_spatial_input_bridge
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vt : VerifiedTiledWithViews} {buf : ByteArray} {srv : CompiledOnnxServer}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .spatialTile vt)
    (P : SpatialServerPlan chain vt buf srv)
    {frame : Array (Machine.Surface UInt16)}
    (hValid : ValidOnnxInputs rawOnnx opts frame) :
    ∃ (xs : P.fullDesc.Inputs) (inTen : Tensor UInt16 P.L.fullInD),
      frame = P.fullDesc.inputSurfaces xs ∧
      ∃ (hSz : frame.size = 1),
        frame[0]'(by omega) = surfaceOf P.L.fullInD inTen ∧
        (surfacesToBytes frame).length = P.L.totalInputBytes ∧
        (InputsNonNaN frame →
          ∀ (ii : Fin P.fullDesc.runtimeInputs.size) (ch : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
            (r : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
            isF16NaN (xs ii ch r col) = false) ∧
        (InputsNeNorm frame →
          ∀ (ii : Fin P.fullDesc.runtimeInputs.size) (ch : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
            (r : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) := by
  obtain ⟨model, inSpecs, fullDesc, hParse, hInSpecs, hFullExt, hRtInSz, hRtInDims⟩ :=
    compileOnnxBytes_spatial_desc_inputs hComp hKind
  have hDescEq : fullDesc = P.fullDesc := Option.some.inj (hFullExt.symm.trans P.fullDesc_eq)
  subst hDescEq
  rcases hValid with ⟨model', inSpecs', hParse', hInSpecs', hInSz, hSurfAt⟩
  rw [hParse] at hParse'; cases hParse'
  rw [hInSpecs] at hInSpecs'; cases hInSpecs'
  have hRtEqIn : P.fullDesc.runtimeInputs = P.fullDesc.inputs :=
    runtimeDagInputs_eq_of_static_empty (by change P.fullDesc.staticInputs.isEmpty = true; rw [P.staticInputs_empty]; rfl)
  have hRtSz1 : P.fullDesc.runtimeInputs.size = 1 := by rw [hRtEqIn]; exact P.inputs_size
  have hFrameSz1 : frame.size = 1 := hInSz.trans (hRtInSz.symm.trans hRtSz1)
  have hRt0Dims : (P.fullDesc.runtimeInputs[0]'(by omega)).dims = P.L.fullInD := by
    have hcongr : ∀ {a b : Array DagAneInput} (he : a = b) (h1 : 0 < a.size) (h2 : 0 < b.size),
        a[0]'h1 = b[0]'h2 := by intro a b he; subst he; intros; rfl
    rw [hcongr hRtEqIn (by omega) (by rw [P.inputs_size]; omega)]
    exact P.fullIn_dims
  let xs : P.fullDesc.Inputs := fun ii ch r col =>
    let t := Classical.choose (hSurfAt ⟨ii.val, hRtInSz ▸ ii.isLt⟩)
    t ⟨ch.val, (hRtInDims ii.val ii.isLt) ▸ ch.isLt⟩
      ⟨r.val, (hRtInDims ii.val ii.isLt) ▸ r.isLt⟩
      ⟨col.val, (hRtInDims ii.val ii.isLt) ▸ col.isLt⟩
  have hFrameEq : frame = P.fullDesc.inputSurfaces xs := by
    apply Array.ext
    · simp [MultiDagAneDesc.inputSurfaces, hInSz, hRtInSz]
    · intro i hi1 hi2
      have hiRt : i < P.fullDesc.runtimeInputs.size := by simpa [MultiDagAneDesc.inputSurfaces] using hi2
      have hiSp : i < inSpecs.size := hRtInSz ▸ hiRt
      have hSurfI : frame[i]'hi1 = surfaceOf (inSpecs[i]'hiSp).dims (Classical.choose (hSurfAt ⟨i, hiSp⟩)) :=
        Classical.choose_spec (hSurfAt ⟨i, hiSp⟩)
      rw [hSurfI]; simp only [MultiDagAneDesc.inputSurfaces, Array.getElem_ofFn]
      have hCastSurf : ∀ (d1 d2 : TensorDims) (hd : d1 = d2) (t : Tensor UInt16 d2),
          surfaceOf d2 t = surfaceOf d1 (fun ch r col =>
            t ⟨ch.val, hd ▸ ch.isLt⟩ ⟨r.val, hd ▸ r.isLt⟩ ⟨col.val, hd ▸ col.isLt⟩) := by
        intro d1 d2 hd t; subst hd; rfl
      exact hCastSurf (P.fullDesc.runtimeInputs[i]'hiRt).dims (inSpecs[i]'hiSp).dims
        (hRtInDims i hiRt) (Classical.choose (hSurfAt ⟨i, hiSp⟩))
  let inTen : Tensor UInt16 P.L.fullInD := fun ch r col =>
    xs ⟨0, by omega⟩
      ⟨ch.val, show ch.val < (P.fullDesc.runtimeInputs[0]'(by omega)).dims.c by rw [hRt0Dims]; exact ch.isLt⟩
      ⟨r.val, show r.val < (P.fullDesc.runtimeInputs[0]'(by omega)).dims.h by rw [hRt0Dims]; exact r.isLt⟩
      ⟨col.val, show col.val < (P.fullDesc.runtimeInputs[0]'(by omega)).dims.w by rw [hRt0Dims]; exact col.isLt⟩
  have hFrame0 : frame[0]'(by omega) = surfaceOf P.L.fullInD inTen := by
    have hcongr : ∀ {a b : Array (Machine.Surface UInt16)} (he : a = b) (h1 : 0 < a.size) (h2 : 0 < b.size),
        a[0]'h1 = b[0]'h2 := by intro a b he; subst he; intros; rfl
    have h0 := hcongr hFrameEq (by omega) (by simp [MultiDagAneDesc.inputSurfaces, hRtSz1])
    simp only [MultiDagAneDesc.inputSurfaces, Array.getElem_ofFn] at h0
    rw [h0]
    have hCastSurf : ∀ (d1 d2 : TensorDims) (hd : d1 = d2) (t : Tensor UInt16 d1),
        surfaceOf d1 t = surfaceOf d2 (fun ch r col =>
          t ⟨ch.val, hd.symm ▸ ch.isLt⟩ ⟨r.val, hd.symm ▸ r.isLt⟩ ⟨col.val, hd.symm ▸ col.isLt⟩) := by
      intro d1 d2 hd t; subst hd; rfl
    exact hCastSurf (P.fullDesc.runtimeInputs[0]'(by omega)).dims P.L.fullInD hRt0Dims (xs ⟨0, by omega⟩)
  have hBytesLen : (surfacesToBytes frame).length = P.L.totalInputBytes := by
    have hF1 : frame.toList = [frame[0]'(by omega)] := by
      have hlen : frame.toList.length = 1 := by rw [Array.length_toList]; exact hFrameSz1
      match hl : frame.toList with
      | [x] =>
        have hx : frame[0]'(by omega) = x := by rw [← Array.getElem_toList]; simp [hl]
        rw [hx]
      | [] | _ :: _ :: _ => simp [hl] at hlen
    unfold surfacesToBytes; rw [hF1]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hFrame0, surfaceToBytes_length, P.totalInputBytes_eq]
    simp only [surfaceOf, Array.size_ofFn]
    have hEv := surfSpan_even_sp P.L.fullInD; omega
  have hPropLift : ∀ (Q : UInt16 → Prop),
      (∀ (i : Fin frame.size) (j : Fin (frame[i.val]'i.isLt).size) (u : UInt16),
        (frame[i.val]'i.isLt)[j.val]'j.isLt = some u → Q u) →
      ∀ (ii : Fin P.fullDesc.runtimeInputs.size) (ch : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        Q (xs ii ch r col) := by
    intro Q hQ ii ch r col
    have hSurfAtIi : frame[ii.val]'(by omega) = surfaceOf (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims (xs ii) := by
      have hcongr : ∀ {a b : Array (Machine.Surface UInt16)} (he : a = b) (k : Nat) (h1 : k < a.size) (h2 : k < b.size),
          a[k]'h1 = b[k]'h2 := by intro a b he; subst he; intros; rfl
      have h := hcongr hFrameEq ii.val (by omega) (by simp [MultiDagAneDesc.inputSurfaces])
      simpa [MultiDagAneDesc.inputSurfaces] using h
    refine surfaceOf_getElem_some_prop Q (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims (xs ii) ?_ ch r col
    intro j u hju
    have hJLt : j.val < (frame[ii.val]'(by omega)).size := by rw [hSurfAtIi]; exact j.isLt
    exact hQ ⟨ii.val, by omega⟩ ⟨j.val, hJLt⟩ u (by simpa [hSurfAtIi] using hju)
  exact ⟨xs, inTen, hFrameEq, hFrameSz1, hFrame0, hBytesLen,
    hPropLift (fun u => isF16NaN u = false), hPropLift (fun u => neNorm u = u)⟩

-- ============================================================================
-- 2. Per-Frame Execution Witness & Pure-Data Output Byte Length
-- ============================================================================

private theorem outSurface_filter_singleton {info : HwxInfo} {s0 s1 : ValidatedSurface}
    (hSz2 : info.surfaces.size = 2)
    (hs0 : info.surfaces[0]? = some s0) (hs1 : info.surfaces[1]? = some s1)
    {outBytes : Nat}
    (hDirs :
      (s0.direction = .input ∧ s1.direction = .output ∧ s1.span.toNat = outBytes) ∨
      (s0.direction = .output ∧ s1.direction = .input ∧ s0.span.toNat = outBytes)) :
    ∃ out0, info.surfaces.filter (·.direction == .output) = #[out0] ∧ out0.span.toNat = outBytes := by
  have hList : info.surfaces.toList = [s0, s1] := by
    have hlen : info.surfaces.toList.length = 2 := by rw [Array.length_toList]; exact hSz2
    match hl : info.surfaces.toList with
    | [a, b] =>
      have ha : info.surfaces[0]? = some a := by rw [Array.getElem?_eq_getElem (by omega), ← Array.getElem_toList]; simp [hl]
      have hb : info.surfaces[1]? = some b := by rw [Array.getElem?_eq_getElem (by omega), ← Array.getElem_toList]; simp [hl]
      rw [hs0] at ha; rw [hs1] at hb; cases ha; cases hb; rfl
    | [] | [_] | _ :: _ :: _ :: _ => simp [hl] at hlen
  rcases hDirs with ⟨hd0, hd1, hsp⟩ | ⟨hd0, hd1, hsp⟩
  · refine ⟨s1, ?_, hsp⟩
    apply Array.ext'; rw [Array.toList_filter, hList]; simp only [List.filter, hd0, hd1]; rfl
  · refine ⟨s0, ?_, hsp⟩
    apply Array.ext'; rw [Array.toList_filter, hList]; simp only [List.filter, hd0, hd1]; rfl

private theorem surfacesToBytes_length_eq_totalOut {outputs : Array DagAneOutput}
    {outSurfs : Array (Machine.Surface UInt16)} {totalOutC fullOutH fullOutW : Nat}
    (hCSum : totalOutC = (outputs.toList.map (fun o => o.dims.c)).sum)
    (hDims : ∀ o ∈ outputs.toList, 0 < o.dims.c ∧ o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hSz : outSurfs.size = outputs.size)
    (hEachSz : ∀ oi (hoi : oi < outputs.size),
      (outSurfs[oi]'(hSz.symm ▸ hoi)).size = surfSpan (outputs[oi]'hoi).dims / 2) :
    (surfacesToBytes outSurfs).length = surfSpan { c := totalOutC, h := fullOutH, w := fullOutW } := by
  have hAux : ∀ (k : Nat) (hk : k ≤ outputs.size),
      ((outSurfs.toList.drop k).flatMap surfaceToBytes).length =
        ((outputs.toList.drop k).map (fun o => o.dims.c)).sum *
          surfPlane { c := totalOutC, h := fullOutH, w := fullOutW } := by
    intro k
    induction hrem : outputs.size - k generalizing k with
    | zero =>
      intro hk
      have hDropO : outputs.toList.drop k = [] := by simp [List.drop_eq_nil_iff, show outputs.size ≤ k by omega]
      have hDropS : outSurfs.toList.drop k = [] := by simp [List.drop_eq_nil_iff, show outSurfs.size ≤ k by omega]
      rw [hDropO, hDropS]; simp
    | succ r ih =>
      intro hk
      have hkLt : k < outputs.size := by omega
      have hDropO : outputs.toList.drop k = (outputs[k]'hkLt) :: outputs.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hkLt]), Array.getElem_toList]
      have hDropS : outSurfs.toList.drop k = (outSurfs[k]'(hSz.symm ▸ hkLt)) :: outSurfs.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hSz, hkLt]), Array.getElem_toList]
      rw [hDropO, hDropS, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.add_mul]
      rw [ih (k + 1) (by omega) (by omega)]
      congr 1
      rw [surfaceToBytes_length, hEachSz k hkLt]
      have hEv := surfSpan_even_sp (outputs[k]'hkLt).dims
      rcases hDims _ (Array.getElem_mem_toList hkLt) with ⟨_, hOh, hOw⟩
      have hPl : surfPlane (outputs[k]'hkLt).dims = surfPlane { c := totalOutC, h := fullOutH, w := fullOutW } := by
        unfold surfPlane surfRow; rw [hOh, hOw]
      unfold surfSpan at hEv ⊢; rw [← hPl]; omega
  simpa [surfacesToBytes, hCSum, surfSpan] using hAux 0 (Nat.zero_le _)

private def spAccAtAux {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (tileHp : ∀ ti : Fin vt.tiled.tiles.size, (vt.tiled.tiles[ti.val]'ti.isLt).programIdx < P.L.numSlots)
    (tileYHwx : Fin vt.tiled.tiles.size → Machine.Surface UInt16) :
    (k : Nat) → k ≤ vt.tiled.tiles.size → Array (Machine.Surface UInt16)
  | 0, _ => Array.ofFn (n := P.fullDesc.outputs.size) fun oi =>
      Array.replicate (surfSpan (P.fullDesc.outputs[oi]'oi.isLt).dims / 2) none
  | k + 1, hk =>
      let prev := spAccAtAux P tileHp tileYHwx k (Nat.le_of_succ_le hk)
      let ti : Fin vt.tiled.tiles.size := ⟨k, hk⟩
      let t := vt.tiled.tiles[k]'hk
      let p := vt.tiled.programs[t.programIdx]'(P.programs_size.symm ▸ tileHp ti)
      let tileOuts := P.fullDesc.outputs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }
      Array.ofFn (n := P.fullDesc.outputs.size) fun oi =>
        scatterTileOutput (P.fullDesc.outputs[oi]'oi.isLt).dims
          (tileOuts[oi.val]'(by simp [tileOuts])).dims (packedOutOffset tileOuts oi.val)
          t (tileYHwx ti) (prev.getD oi.val #[])

private theorem sp_out_cells_populated
    {chain : VerifiedUnifiedChain} {vt : VerifiedTiledWithViews} {buf : ByteArray} {srv : CompiledOnnxServer}
    (P : SpatialServerPlan chain vt buf srv)
    {frame outSurfs : Array (Machine.Surface UInt16)}
    (hFrameSz : frame.size = 1)
    {xs : P.fullDesc.Inputs}
    {progFps : Fin P.L.numSlots → Array VerifiedTaskFootprint}
    (hProgVer : ∀ pi : Fin P.L.numSlots,
      let p := vt.tiled.programs[pi.val]'(P.programs_size.symm ▸ pi.isLt)
      ∃ summary, verifyHwxTasksWithFootprints p.compiled.hwx p.compiled.info true = .ok (summary, progFps pi))
    (hFullInSz : P.fullDesc.runtimeInputs.size = 1)
    (hRt0Dims : (P.fullDesc.runtimeInputs[0]'(by omega)).dims = P.L.fullInD)
    (hFrame0Rt : frame[0]'(by omega) =
      surfaceOf (P.fullDesc.runtimeInputs[0]'(by omega)).dims (xs ⟨0, by omega⟩))
    (hNormFull : P.fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin P.fullDesc.runtimeInputs.size) (ch : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col)
    (hWStripNN : (∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin P.fullDesc.runtimeInputs.size) (ch : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        isF16NaN (xs ii ch r col) = false)
    (tileTraces : Fin vt.tiled.tiles.size → List MicroOp)
    (hTileTr : ∀ ti : Fin vt.tiled.tiles.size,
      ∃ (hp : (vt.tiled.tiles[ti.val]'ti.isLt).programIdx < P.L.numSlots) (stEnd : ConcState),
        ConcTrace (progFps ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩) initConcState (tileTraces ti) stEnd ∧
        allDone (progFps ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩).size stEnd)
    (hRunTiled : runTiledConcurrent P.L.fullInD P.fullDesc.outputs vt.tiled (frame[0]'(by omega)) tileTraces = .ok outSurfs)
    (hOutSz : outSurfs.size = P.fullDesc.outputs.size) :
    ∀ (oi : Fin P.fullDesc.outputs.size)
      (ch : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.c)
      (y : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.h)
      (x : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.w),
      ∃ u, elem (P.fullDesc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch y x = some u := by
  obtain ⟨hDagV, hInSzV, tileFpsV, hProgFpsV, hSemV⟩ := validateSpatialTiledWithViews_e2e_concurrent_sound vt.valid
  have hDescVEq : multiDagAneDesc vt.prog hDagV = P.fullDesc := by
    have h1 := extractMultiDagAne_eq_some_desc hDagV
    exact Option.some.inj (h1.symm.trans P.fullDesc_eq)
  have hFpsVMatch : ∀ pi : Fin P.L.numSlots,
      tileFpsV ⟨pi.val, P.programs_size.symm ▸ pi.isLt⟩ = progFps pi := fun pi => by
    obtain ⟨_, _, _, hV1⟩ := hProgFpsV ⟨pi.val, P.programs_size.symm ▸ pi.isLt⟩
    obtain ⟨_, hV2⟩ := hProgVer pi
    exact congrArg Prod.snd (Except.ok.inj (hV1.symm.trans hV2))
  have hTransport : ∀ (d : MultiDagAneDesc) (hD : d = P.fullDesc) (hISz : d.runtimeInputs.size = 1)
      (dXs : d.Inputs)
      (hSem : (d.needsInputNeNorm = true →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (dXs ii ch r col) = dXs ii ch r col) →
        ((∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (dXs ii ch r col) = false) →
        ∀ (tTr : Fin vt.tiled.tiles.size → List MicroOp),
          (∀ ti : Fin vt.tiled.tiles.size,
            ∃ (hIdx : (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFpsV ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tTr ti) stEnd ∧
              allDone (tileFpsV ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          ∃ (os : Array (Machine.Surface UInt16)) (hOSz : os.size = d.outputs.size),
            runTiledConcurrent (d.runtimeInputs[0]'(by omega)).dims d.outputs vt.tiled
              (surfaceOf (d.runtimeInputs[0]'(by omega)).dims (dXs ⟨0, by omega⟩)) tTr = .ok os ∧
            ∀ (oi : Fin d.outputs.size) (ch : Fin (d.outputs[oi]'oi.isLt).dims.c)
              (r : Fin (d.outputs[oi]'oi.isLt).dims.h) (col : Fin (d.outputs[oi]'oi.isLt).dims.w),
              ∃ u, elem (d.outputs[oi]'oi.isLt).dims (os[oi.val]'(hOSz.symm ▸ oi.isLt)) ch r col = some u),
      dXs = hD.symm ▸ xs →
      ∀ (oi : Fin P.fullDesc.outputs.size) (ch : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.c)
        (y : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.h) (x : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.w),
        ∃ u, elem (P.fullDesc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch y x = some u := by
    rintro _ rfl _ _ hSem rfl
    obtain ⟨os, hOSz, hRunOs, hPopOs⟩ := hSem hNormFull hWStripNN tileTraces (fun ti => by
      obtain ⟨hp, stEnd, hTr, hDone⟩ := hTileTr ti
      refine ⟨P.programs_size.symm ▸ hp, stEnd, ?_, ?_⟩
      · exact (hFpsVMatch ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩).symm ▸ hTr
      · exact (hFpsVMatch ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩).symm ▸ hDone)
    rw [← hFrame0Rt, hRt0Dims] at hRunOs
    have hosEq : os = outSurfs := Except.ok.inj (hRunOs.symm.trans hRunTiled)
    subst hosEq; exact hPopOs
  exact hTransport (multiDagAneDesc vt.prog hDagV) hDescVEq hInSzV (hDescVEq.symm ▸ xs)
    (fun hN hNN tTr hTr => by
      obtain ⟨os, hOSz, hRunOs, hEvalOs⟩ := hSemV (hDescVEq.symm ▸ xs) hN hNN tTr hTr
      exact ⟨os, hOSz, hRunOs, fun oi ch r col => ⟨_, hEvalOs oi ch r col⟩⟩) rfl

private theorem spBuildFrameExecWitness
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vt : VerifiedTiledWithViews} {buf : ByteArray} {srv : CompiledOnnxServer}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .spatialTile vt)
    (P : SpatialServerPlan chain vt buf srv)
    {frame : Array (Machine.Surface UInt16)}
    (hValid : ValidOnnxInputs rawOnnx opts frame)
    (hPre : FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame) :
    ∃ outSurfs,
      evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
      Nonempty (SpatialFrameExecWitness P frame outSurfs) ∧
      (surfacesToBytes frame).length = P.L.totalInputBytes ∧
      (surfacesToBytes outSurfs).length = P.L.totalOutputBytes := by
  obtain ⟨xs, inTen, hFrameEq, hFrameSz, hFrame0, hInBytesLen, hLiftNN, hLiftNorm⟩ :=
    compileOnnxBytes_spatial_input_bridge hComp hKind P hValid
  obtain ⟨fullDescV, tileDescsList, hExtV, hFullNoSt, hFullInSz, hFullOutsHW, _hDisj, _hCover, hDescsLen, hEachProg, _hEachTile⟩ :=
    validateSpatialTiledWithViews_extract vt.valid
  have hDescEq : fullDescV = P.fullDesc := Option.some.inj (hExtV.symm.trans P.fullDesc_eq)
  subst hDescEq
  have hPre' : FramePreconditionsOk (unifiedChainRequiresNonNaNInputs chain)
      (unifiedChainRequiresNeNormInputs chain) frame := P.reqNonNaN_eq ▸ P.reqNeNorm_eq ▸ hPre
  have hNormFull : P.fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin P.fullDesc.runtimeInputs.size) (ch : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col := fun hnn =>
    hLiftNorm (hPre'.2 (by unfold unifiedChainRequiresNeNormInputs; rw [hKind]; dsimp only; rw [P.fullDesc_eq]; exact hnn))
  have hWStripNN : (∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin P.fullDesc.runtimeInputs.size) (ch : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (P.fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        isF16NaN (xs ii ch r col) = false := fun ⟨p, hpMem, hAx, hCnt⟩ =>
    hLiftNN (hPre'.1 (by
      unfold unifiedChainRequiresNonNaNInputs; rw [hKind]
      have hAny : (vt.tiled.programs.any fun q => q.aneProgram.stripAxis == 3 && q.aneProgram.stripCount > 1) = true := by
        rw [Array.any_eq_true]
        obtain ⟨idx, hIdx, hEqP⟩ := List.getElem_of_mem hpMem
        have hIdxA : idx < vt.tiled.programs.size := by simpa using hIdx
        have hEqA : vt.tiled.programs[idx]'hIdxA = p := by rw [← Array.getElem_toList]; exact hEqP
        refine ⟨idx, hIdxA, ?_⟩
        rw [hEqA, hAx]; simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact hCnt
      simp [hAny]))
  have hProgData : ∀ pi : Fin P.L.numSlots,
      let p := vt.tiled.programs[pi.val]'(P.programs_size.symm ▸ pi.isLt)
      let td := tileDescsList[pi.val]'(hDescsLen.symm ▸ P.programs_size.symm ▸ pi.isLt)
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
        (hTdInSz : td.runtimeInputs.size = 1),
        (td.runtimeInputs[0]'(by omega)).dims = { c := (P.fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW } ∧
        td.needsInputNeNorm = P.fullDesc.needsInputNeNorm ∧
        validateHwx p.compiled.hwx = .ok p.compiled.info ∧
        verifyHwxTasksWithFootprints p.compiled.hwx p.compiled.info true = .ok (summary, fps) ∧
        ∀ (tileXs : td.Inputs),
          (td.needsInputNeNorm = true →
            ∀ (ii : Fin td.runtimeInputs.size) (ch : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.c)
              (r : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.w),
              neNorm (tileXs ii ch r col) = tileXs ii ch r col) →
          (p.aneProgram.stripAxis = 3 → p.aneProgram.stripCount > 1 →
            ∀ (ii : Fin td.runtimeInputs.size) (ch : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.c)
              (r : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.w),
              isF16NaN (tileXs ii ch r col) = false) →
          ∃ y,
            Machine.runProgram p.compiled.hwx p.compiled.info (td.inputSurfaces tileXs) = .ok #[y] ∧
            ∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd → allDone fps.size stEnd →
              runProgramConcurrent p.compiled.hwx p.compiled.info (td.inputSurfaces tileXs) tr = .ok #[y] := by
    intro pi
    obtain ⟨_, _, _, _, _, _, _, _, hTdInSz, _, hTdInDims, _, hTdNorm,
            parsedInfo, summary, fps, hParsed, hInfoEq, _, hVer, hExec⟩ :=
      validateCompiledTileProgram_sound hFullNoSt hFullInSz (hEachProg pi.val (P.programs_size.symm ▸ pi.isLt))
    subst hInfoEq
    exact ⟨summary, fps, hTdInSz, hTdInDims, hTdNorm, hParsed, hVer, fun tileXs hN hNN => by
      obtain ⟨y, hSeq, hConc, _⟩ := hExec tileXs hN hNN
      exact ⟨y, hSeq, hConc⟩⟩
  let progFps : Fin P.L.numSlots → Array VerifiedTaskFootprint := fun pi =>
    (Classical.choose_spec (hProgData pi)).choose
  have hProgSpec : ∀ pi : Fin P.L.numSlots,
      let p := vt.tiled.programs[pi.val]'(P.programs_size.symm ▸ pi.isLt)
      let td := tileDescsList[pi.val]'(hDescsLen.symm ▸ P.programs_size.symm ▸ pi.isLt)
      ∃ (summary : TaskVerifySummary) (hTdInSz : td.runtimeInputs.size = 1),
        (td.runtimeInputs[0]'(by omega)).dims = { c := (P.fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW } ∧
        td.needsInputNeNorm = P.fullDesc.needsInputNeNorm ∧
        validateHwx p.compiled.hwx = .ok p.compiled.info ∧
        verifyHwxTasksWithFootprints p.compiled.hwx p.compiled.info true = .ok (summary, progFps pi) ∧
        ∀ (tileXs : td.Inputs),
          (td.needsInputNeNorm = true →
            ∀ (ii : Fin td.runtimeInputs.size) (ch : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.c)
              (r : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.w),
              neNorm (tileXs ii ch r col) = tileXs ii ch r col) →
          (p.aneProgram.stripAxis = 3 → p.aneProgram.stripCount > 1 →
            ∀ (ii : Fin td.runtimeInputs.size) (ch : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.c)
              (r : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (td.runtimeInputs[ii.val]'ii.isLt).dims.w),
              isF16NaN (tileXs ii ch r col) = false) →
          ∃ y,
            Machine.runProgram p.compiled.hwx p.compiled.info (td.inputSurfaces tileXs) = .ok #[y] ∧
            ∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace (progFps pi) initConcState tr stEnd → allDone (progFps pi).size stEnd →
              runProgramConcurrent p.compiled.hwx p.compiled.info (td.inputSurfaces tileXs) tr = .ok #[y] := fun pi =>
    ⟨Classical.choose (hProgData pi), (Classical.choose_spec (hProgData pi)).choose_spec⟩
  have hRtEqIn : P.fullDesc.runtimeInputs = P.fullDesc.inputs :=
    runtimeDagInputs_eq_of_static_empty hFullNoSt
  have hRt0Dims : (P.fullDesc.runtimeInputs[0]'(by omega)).dims = P.L.fullInD := by
    have hcongr : ∀ {a b : Array DagAneInput} (he : a = b) (h1 : 0 < a.size) (h2 : 0 < b.size),
        a[0]'h1 = b[0]'h2 := by intro a b he; subst he; intros; rfl
    rw [hcongr hRtEqIn (by omega) (by rw [P.inputs_size]; omega)]; exact P.fullIn_dims
  have hFrame0Rt : frame[0]'(by omega) =
      surfaceOf (P.fullDesc.runtimeInputs[0]'(by omega)).dims (xs ⟨0, by omega⟩) := by
    have hcongr : ∀ {a b : Array (Machine.Surface UInt16)} (he : a = b) (h1 : 0 < a.size) (h2 : 0 < b.size),
        a[0]'h1 = b[0]'h2 := by intro a b he; subst he; intros; rfl
    have h0 := hcongr hFrameEq (by omega) (by simp [MultiDagAneDesc.inputSurfaces, hFullInSz])
    simpa [MultiDagAneDesc.inputSurfaces] using h0
  have hTileData : ∀ ti : Fin vt.tiled.tiles.size,
      let t := vt.tiled.tiles[ti.val]'ti.isLt
      ∃ (hp : t.programIdx < P.L.numSlots) (y : Machine.Surface UInt16),
        let p := vt.tiled.programs[t.programIdx]'(P.programs_size.symm ▸ hp)
        let tileIn := extractTileInputSurface P.L.fullInD (frame[0]'(by omega)) t.inY0 t.inX0 p.inH p.inW
        y.size = surfSpan { c := P.L.totalOutC, h := p.outH, w := p.outW } / 2 ∧
        ∀ microTr stEnd,
          ConcTrace (progFps ⟨t.programIdx, hp⟩) initConcState microTr stEnd →
          allDone (progFps ⟨t.programIdx, hp⟩).size stEnd →
          runProgramConcurrent p.compiled.hwx p.compiled.info #[tileIn] microTr = .ok #[y] := by
    intro ti
    rcases P.tile_valid ti.val ti.isLt with ⟨hp', _, _, _, _, _, _, _⟩
    have hp : (vt.tiled.tiles[ti.val]'ti.isLt).programIdx < P.L.numSlots := P.programs_size ▸ hp'
    let pi : Fin P.L.numSlots := ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩
    let p := vt.tiled.programs[pi.val]'(P.programs_size.symm ▸ pi.isLt)
    let td := tileDescsList[pi.val]'(hDescsLen.symm ▸ P.programs_size.symm ▸ pi.isLt)
    let t := vt.tiled.tiles[ti.val]'ti.isLt
    obtain ⟨_, hTdInSz, hTdInDims, hTdNorm, hParsed, _, hExec⟩ := hProgSpec pi
    let tileInTen : Tensor UInt16 (td.runtimeInputs[0]'(hTdInSz.symm ▸ Nat.zero_lt_one)).dims :=
      hTdInDims.symm ▸ extractTileInputTensor (P.fullDesc.runtimeInputs[0]'(by omega)).dims (xs ⟨0, by omega⟩) t.inY0 t.inX0 p.inH p.inW
    let tileXs : td.Inputs := fun ii =>
      have h0 : ii = ⟨0, hTdInSz.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (hTdInSz ▸ ii.isLt))
      h0 ▸ tileInTen
    obtain ⟨_, hSurfEq, hLiftP⟩ := tileInput_cast_props hFullInSz hTdInSz hTdInDims xs
    obtain ⟨y, hRunSeq, hRunConc⟩ := hExec tileXs
      (fun hTN => hLiftP (fun x => neNorm x = x) rfl (hNormFull (hTdNorm ▸ hTN)))
      (fun hAx hCnt => hLiftP (fun x => isF16NaN x = false) rfl
        (hWStripNN ⟨p, Array.getElem_mem_toList (P.programs_size.symm ▸ hp), hAx, hCnt⟩))
    have hSurfEq' : td.inputSurfaces tileXs =
        #[extractTileInputSurface P.L.fullInD (frame[0]'(by omega)) t.inY0 t.inX0 p.inH p.inW] := by
      rw [hSurfEq, ← hFrame0Rt, hRt0Dims]
    rw [hSurfEq'] at hRunSeq hRunConc
    -- Output size via `OutputSize.runProgram_singleton_output_size`
    rcases P.prog_valid pi.val pi.isLt with
      ⟨⟨_, _, _, _, _, _, _, hSurfSz2, _, _, _, _, _, _, _, _, _, hSpOutEq, _, _, _, _, _, _, s0, s1, hs0, hs1, hDirs⟩, _, _⟩
    have hVhHwxEq : (chain.stageHwx[pi.val]'(P.L.numSlots_eq ▸ pi.isLt)).hwx = p.compiled.hwx := by
      have hEqSlot := chain.stageHwxEq pi.val (P.L.numSlots_eq ▸ pi.isLt)
      rw [hKind] at hEqSlot; dsimp only [unifiedChainKindSlotHwx?] at hEqSlot
      rw [Array.getElem?_eq_getElem (P.programs_size.symm ▸ pi.isLt), Option.map_some] at hEqSlot
      exact (Option.some.inj hEqSlot).symm
    have hVhInfoEq : (chain.stageHwx[pi.val]'(P.L.numSlots_eq ▸ pi.isLt)).info = p.compiled.info := by
      have h1 := (sealHwxWithTarget_parts (chain.stageHwxSealed pi.val (P.L.numSlots_eq ▸ pi.isLt))).1
      rw [hVhHwxEq] at h1; exact Except.ok.inj (h1.symm.trans hParsed)
    rw [hVhInfoEq] at hSurfSz2 hs0 hs1
    have hDirs' : (s0.direction = .input ∧ s1.direction = .output ∧ s1.span.toNat = surfSpan { c := P.L.totalOutC, h := p.outH, w := p.outW }) ∨
        (s0.direction = .output ∧ s1.direction = .input ∧ s0.span.toNat = surfSpan { c := P.L.totalOutC, h := p.outH, w := p.outW }) := by
      rcases hDirs with ⟨_, hd0, hd1, _, hs1s⟩ | ⟨_, hd0, hd1, hs0s, _⟩
      · exact Or.inl ⟨hd0, hd1, hs1s.trans hSpOutEq⟩
      · exact Or.inr ⟨hd0, hd1, hs0s.trans hSpOutEq⟩
    obtain ⟨out0, hFiltOut, hOutSpan⟩ := outSurface_filter_singleton hSurfSz2 hs0 hs1 hDirs'
    have hYSz : y.size = surfSpan { c := P.L.totalOutC, h := p.outH, w := p.outW } / 2 := by
      rw [← hOutSpan]; exact runProgram_singleton_output_size hFiltOut hRunSeq
    exact ⟨hp, y, hYSz, hRunConc⟩
  let tileYHwx : Fin vt.tiled.tiles.size → Machine.Surface UInt16 := fun ti =>
    (Classical.choose_spec (hTileData ti)).choose
  have hTileSpec : ∀ ti : Fin vt.tiled.tiles.size,
      let t := vt.tiled.tiles[ti.val]'ti.isLt
      ∃ (hp : t.programIdx < P.L.numSlots),
        let p := vt.tiled.programs[t.programIdx]'(P.programs_size.symm ▸ hp)
        let tileIn := extractTileInputSurface P.L.fullInD (frame[0]'(by omega)) t.inY0 t.inX0 p.inH p.inW
        (tileYHwx ti).size = surfSpan { c := P.L.totalOutC, h := p.outH, w := p.outW } / 2 ∧
        ∀ microTr stEnd,
          ConcTrace (progFps ⟨t.programIdx, hp⟩) initConcState microTr stEnd →
          allDone (progFps ⟨t.programIdx, hp⟩).size stEnd →
          runProgramConcurrent p.compiled.hwx p.compiled.info #[tileIn] microTr = .ok #[tileYHwx ti] := fun ti =>
    ⟨Classical.choose (hTileData ti), (Classical.choose_spec (hTileData ti)).choose_spec⟩
  let tileHp : ∀ ti : Fin vt.tiled.tiles.size, (vt.tiled.tiles[ti.val]'ti.isLt).programIdx < P.L.numSlots :=
    fun ti => (hTileSpec ti).choose
  let accAt : Fin (vt.tiled.tiles.size + 1) → Array (Machine.Surface UInt16) :=
    fun i => spAccAtAux P tileHp tileYHwx i.val (Nat.le_of_lt_succ i.isLt)
  have hExSched : ∀ ti : Fin vt.tiled.tiles.size,
      ∃ (tr : List MicroOp) (stEnd : ConcState),
        let hp := tileHp ti
        ConcTrace (progFps ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩) initConcState tr stEnd ∧
        allDone (progFps ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩).size stEnd := by
    intro ti
    let hp := tileHp ti
    obtain ⟨_, _, _, _, _, hVer, _⟩ := hProgSpec ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩
    exact exists_complete_concTrace (verifyHwxTasksWithFootprints_props _ _ _ _ hVer).2.1
  let stepTraces : Array (List MicroOp) := Array.ofFn fun ti => Classical.choose (hExSched ti)
  have hStepCnt : unifiedChainStepCount chain = vt.tiled.tiles.size := by
    unfold unifiedChainStepCount; rw [hKind]
  have hValidSched : ValidCompleteSchedule chain stepTraces := by
    refine ⟨by simp [stepTraces, hStepCnt], fun s => ?_⟩
    have hs : s.val < vt.tiled.tiles.size := hStepCnt ▸ s.isLt
    let ti : Fin vt.tiled.tiles.size := ⟨s.val, hs⟩
    let hp := tileHp ti
    let p := vt.tiled.programs[(vt.tiled.tiles[ti.val]'ti.isLt).programIdx]'(P.programs_size.symm ▸ hp)
    obtain ⟨summary, _, _, _, hParsed, hVer, _⟩ := hProgSpec ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩
    obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched ti)
    refine ⟨p.compiled.hwx, p.compiled.info, summary, progFps ⟨(vt.tiled.tiles[ti.val]'ti.isLt).programIdx, hp⟩, stEnd,
      ?_, hParsed, hVer, ?_, hDone⟩
    · unfold unifiedChainStepHwx?; rw [hKind]; dsimp only []
      rw [Array.getElem?_eq_getElem hs, Option.bind_some,
          Array.getElem?_eq_getElem (P.programs_size.symm ▸ hp), Option.map_some]
    · simpa [stepTraces, ti] using hTr
  obtain ⟨outSurfs, hRunUc, hEvalOk⟩ :=
    (compileOnnxBytes_e2e_sound rawOnnx opts chain hComp).2 frame stepTraces hValid
      (P.reqNonNaN_eq ▸ hPre.1) (P.reqNeNorm_eq ▸ hPre.2) hValidSched
  have hUcProg : unifiedChainProg chain = vt.prog := by unfold unifiedChainProg; rw [hKind]
  let tileTraces : Fin vt.tiled.tiles.size → List MicroOp := fun ti => Classical.choose (hExSched ti)
  have hRunTiled : runTiledConcurrent P.L.fullInD P.fullDesc.outputs vt.tiled (frame[0]'(by omega)) tileTraces = .ok outSurfs := by
    unfold runUnifiedChainConcurrentOnnx at hRunUc
    rw [hUcProg, P.fullDesc_eq] at hRunUc
    unfold runUnifiedChainConcurrent at hRunUc
    simp only [hKind, P.inputs_size, show stepTraces.size = vt.tiled.tiles.size by simp [stepTraces],
      ↓reduceDIte, Array.getElem?_eq_getElem (by omega : 0 < frame.size)] at hRunUc
    simpa [P.fullIn_dims, stepTraces, tileTraces] using hRunUc
  have hStepRun : ∀ (k : Nat) (hk : k ≤ vt.tiled.tiles.size),
      runTiledConcurrentStep P.L.fullInD P.fullDesc.outputs vt.tiled (frame[0]'(by omega)) tileTraces k (spAccAtAux P tileHp tileYHwx k hk) =
        .ok (spAccAtAux P tileHp tileYHwx vt.tiled.tiles.size (Nat.le_refl _)) := by
    intro k
    induction hrem : vt.tiled.tiles.size - k generalizing k with
    | zero =>
      intro hk
      have hkEq : k = vt.tiled.tiles.size := by omega
      subst hkEq
      rw [runTiledConcurrentStep.eq_def]; simp [Nat.lt_irrefl]
    | succ r ih =>
      intro hk
      have hkLt : k < vt.tiled.tiles.size := by omega
      let ti : Fin vt.tiled.tiles.size := ⟨k, hkLt⟩
      let hp := tileHp ti
      let p := vt.tiled.programs[(vt.tiled.tiles[k]'hkLt).programIdx]'(P.programs_size.symm ▸ hp)
      obtain ⟨_, _, _, _, hParsed, _, _⟩ := hProgSpec ⟨(vt.tiled.tiles[k]'hkLt).programIdx, hp⟩
      obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched ti)
      have hConc := (hTileSpec ti).choose_spec.2 (tileTraces ti) stEnd hTr hDone
      rw [runTiledConcurrentStep.eq_def]
      simp only [hkLt, ↓reduceDIte]
      rw [Array.getElem?_eq_getElem (P.programs_size.symm ▸ hp)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hParsed]; dsimp only [bind, Except.bind]
      rw [hConc]; dsimp only [bind, Except.bind]
      rw [Array.getElem?_eq_getElem (by simp : 0 < #[tileYHwx ti].size)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      exact ih (k + 1) (by omega) (by omega)
  have hAccFinalEq : accAt ⟨vt.tiled.tiles.size, Nat.lt_succ_self _⟩ = outSurfs := by
    have h1 : runTiledConcurrent P.L.fullInD P.fullDesc.outputs vt.tiled (frame[0]'(by omega)) tileTraces =
        .ok (accAt ⟨vt.tiled.tiles.size, Nat.lt_succ_self _⟩) := by
      unfold runTiledConcurrent; exact hStepRun 0 (Nat.zero_le _)
    exact Except.ok.inj (h1.symm.trans hRunTiled)
  obtain ⟨hOutSz, hOutCanon⟩ := runTiledConcurrent_canonicalPadding _ _ _ _ _ outSurfs hRunTiled
  have hOutPop := sp_out_cells_populated P hFrameSz
    (fun pi => let ⟨summary, _, _, _, _, hVer, _⟩ := hProgSpec pi; ⟨summary, hVer⟩)
    hFullInSz hRt0Dims hFrame0Rt hNormFull hWStripNN tileTraces
    (fun ti => let ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched ti); ⟨tileHp ti, stEnd, hTr, hDone⟩)
    hRunTiled hOutSz
  have hOutBytesLen : (surfacesToBytes outSurfs).length = P.L.totalOutputBytes := by
    rw [P.totalOutputBytes_eq]
    exact surfacesToBytes_length_eq_totalOut P.outputs_c_sum P.outputs_dims hOutSz
      (fun oi hoi => (hOutCanon ⟨oi, hoi⟩).1)
  have hW : SpatialFrameExecWitness P frame outSurfs := {
    frameSz := hFrameSz
    inTen := inTen
    frame0Eq := hFrame0
    progFps := progFps
    progOk := fun pi => by
      obtain ⟨summary, _, _, _, hParsed, hVer, _⟩ := hProgSpec pi
      exact ⟨summary, hParsed, hVer⟩
    tileYHwx := tileYHwx
    tileOk := hTileSpec
    accAt := accAt
    accInit := rfl
    accStep := fun ti => ⟨tileHp ti, rfl⟩
    accFinal := hAccFinalEq
    outSz := hOutSz
    outCanon := hOutCanon
    outPop := hOutPop
  }
  exact ⟨outSurfs, hEvalOk, ⟨hW⟩, hInBytesLen, hOutBytesLen⟩

-- ============================================================================
-- 3. Non-Vacuity Concrete All-Zero Frame & `.spatialTile vt` Top-Level Theorem
-- ============================================================================

private theorem surfaceOf_zero_nonNaN_neNorm_sp (d : TensorDims) :
    let sf := surfaceOf d (fun _ _ _ => (0 : UInt16))
    (∀ j (hj : j < sf.size) u, sf[j]'hj = some u → isF16NaN u = false) ∧
    (∀ j (hj : j < sf.size) u, sf[j]'hj = some u → neNorm u = u) := by
  dsimp only; constructor <;> (
    intro j hj u hju
    unfold surfaceOf at hju
    simp only [Array.getElem_ofFn] at hju
    split at hju
    · cases hju; decide
    · cases hju)

/-- Whole-process ONNX → persistent `VaneServer` ELF64 soundness theorem for `.spatialTile vt` chains. -/
theorem compileSpatialTiled_server_e2e_sound
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vt : VerifiedTiledWithViews}
    {buf : ByteArray} {srv : CompiledOnnxServer}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .spatialTile vt)
    (hRaw : compileSpatialTiledToServerElfRaw chain vt = .ok (buf, srv)) :
    Vane.Spec.shmSlotLayoutWellFormed srv.shmSlotLayout ∧
    (∀ frame,
      Vane.Spec.ValidOnnxInputs rawOnnx opts frame →
      Vane.Spec.FramePreconditionsOk srv.reqNonNaN srv.reqNeNorm frame →
      ∃ outSurfs,
        Vane.Spec.evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
        (Vane.Spec.VaneMachine.surfacesToBytes frame).length = srv.shmSlotLayout.inBytes ∧
        (Vane.Spec.VaneMachine.surfacesToBytes outSurfs).length = srv.shmSlotLayout.outBytes) ∧
    ∃ (numProgs stepsPerFrame : Nat),
      0 < numProgs ∧ 0 < stepsPerFrame ∧
      Vane.Spec.S_vaneServer_e2e_sound
        (target := opts.target)
        (initSpecState := ())
        (numProgs := numProgs)
        (validReq := Vane.Spec.validOnnxServerReq rawOnnx opts srv.shmSlotLayout)
        (reqIdOf := Vane.Spec.OnnxServerReq.reqId)
        (encodeReq := Vane.Spec.encodeOnnxServerReq)
        (encodeResp := Vane.Spec.encodeVaneResponse)
        (specStep := Vane.Spec.onnxServerSpecStep srv.reqNonNaN srv.reqNeNorm stepsPerFrame)
        (shmPre := Vane.Spec.onnxServerShmPre srv.shmSlotLayout)
        (shmPost := Vane.Spec.onnxServerShmPost rawOnnx opts srv.shmSlotLayout)
        (hostMutate := fun _ s s' => ∃ off data, Vane.Spec.hostWriteShmRegion s off data = some s')
        (srvInitValid := fun srvInit =>
          srvInit.weights = none ∧
          ∃ shm, srvInit.shm = some shm ∧ Vane.Spec.shmSlotMatchesLayout shm srv.shmSlotLayout)
        srv.elfBytes := by
  have P : SpatialServerPlan chain vt buf srv := Classical.choice (compileSpatialTiledToServerElfRaw_plan hRaw)
  have hTarget := (compileOnnxBytes_spatialTile_target hComp hKind).2
  have hShmF := spShmLayout_fields P
  have hReqNN : srv.reqNonNaN = P.L.reqNonNaN := P.L.reqNonNaN_srv
  have hReqNE : srv.reqNeNorm = P.L.reqNeNorm := P.L.reqNeNorm_srv
  have hShmEq : srv.shmSlotLayout = P.L.shmLayout := P.L.shmLayout_eq
  have hWitnessFull : ∀ frame,
      ValidOnnxInputs rawOnnx opts frame →
      FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame →
      ∃ outSurfs,
        evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
        Nonempty (SpatialFrameExecWitness P frame outSurfs) ∧
        (surfacesToBytes frame).length = P.L.totalInputBytes ∧
        (surfacesToBytes outSurfs).length = P.L.totalOutputBytes :=
    fun frame hV hP => spBuildFrameExecWitness hComp hKind P hV hP
  have hWitness : ∀ frame,
      ValidOnnxInputs rawOnnx opts frame →
      FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame →
      ∃ outSurfs,
        evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
        Nonempty (SpatialFrameExecWitness P frame outSurfs) := fun frame hV hP => by
    obtain ⟨outSurfs, hEv, hW, _, _⟩ := hWitnessFull frame hV hP
    exact ⟨outSurfs, hEv, hW⟩
  refine ⟨hShmEq ▸ P.L.shmLayout_wf, ?_, P.L.numSlots, P.L.tileSteps.length, P.L.numSlots_pos, P.L.tileSteps_pos, ?_⟩
  · intro frame hV hP
    obtain ⟨outSurfs, hEv, _, hInL, hOutL⟩ := hWitnessFull frame hV (hReqNN ▸ hReqNE ▸ hP)
    exact ⟨outSurfs, hEv, by rw [hShmEq, hShmF.2.2.1]; exact hInL, by rw [hShmEq, hShmF.2.2.2]; exact hOutL⟩
  · refine ⟨compileSpatialTiledToServerElfRaw_elf16KPageSafe hRaw, ?_, ?_, SpatialServerInv P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- Non-vacuity: concrete all-zero valid frame `frame0` accepted on slot 0
    · obtain ⟨model, inSpecs, _, hParse, hInSpecs, _, _, _⟩ := compileOnnxBytes_spatial_desc_inputs hComp hKind
      let frame0 : Array (Surface UInt16) :=
        Array.ofFn fun (i : Fin inSpecs.size) => surfaceOf (inSpecs[i.val]'i.isLt).dims (fun _ _ _ => (0 : UInt16))
      have hVal0 : ValidOnnxInputs rawOnnx opts frame0 :=
        ⟨model, inSpecs, hParse, hInSpecs, by simp [frame0], fun i => ⟨fun _ _ _ => 0, by simp [frame0]⟩⟩
      obtain ⟨_, _, _, _, _, hLen0, _, _⟩ := compileOnnxBytes_spatial_input_bridge hComp hKind P hVal0
      have hLen0' : (surfacesToBytes frame0).length = srv.shmSlotLayout.inBytes := by
        rw [hShmEq, hShmF.2.2.1]; exact hLen0
      have hNN0 : inputsNonNaNBool frame0 = true := (inputsNonNaNBool_iff_inputsNonNaN frame0).mpr fun i j u hju => by
        have hAt : frame0[i.val]'i.isLt = surfaceOf (inSpecs[i.val]'(by simpa [frame0] using i.isLt)).dims (fun _ _ _ => 0) := by
          simp [frame0]
        exact (surfaceOf_zero_nonNaN_neNorm_sp _).1 j.val (by rw [← hAt]; exact j.isLt) u (by simpa [hAt] using hju)
      have hNE0 : inputsNeNormBool frame0 = true := (inputsNeNormBool_iff_inputsNeNorm frame0).mpr fun i j u hju => by
        have hAt : frame0[i.val]'i.isLt = surfaceOf (inSpecs[i.val]'(by simpa [frame0] using i.isLt)).dims (fun _ _ _ => 0) := by
          simp [frame0]
        exact (surfaceOf_zero_nonNaN_neNorm_sp _).2 j.val (by rw [← hAt]; exact j.isLt) u (by simpa [hAt] using hju)
      refine ⟨.runSlot 0 0 frame0, (), .slotDone 0 0, P.L.tileSteps.length, ?_, ?_⟩
      · refine ⟨by rw [hShmEq, hShmF.1]; decide, hVal0, hLen0'⟩
      · simp [onnxServerSpecStep, hNN0, hNE0]
    -- `srvInitValid` inhabitation
    · let shm0 : ShmSlotState := {
        fd := 3#64
        totalSize := srv.shmSlotLayout.totalSize
        numSlots := srv.shmSlotLayout.numSlots
        slotStride := srv.shmSlotLayout.slotStride
        mappedBase := none
        mappedLen := 0
        bytes := List.replicate srv.shmSlotLayout.totalSize 0#8
      }
      exact ⟨{ weights := none, shm := some shm0, deviceFault := none, eintrBudget := 0 },
        ⟨rfl, shm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_replicate⟩, rfl⟩
    -- Clause (0a): `hostAppendStdin`
    · exact fun σ s tr extra hInv => spatialServerInv_hostAppendStdin extra hInv
    -- Clause (0b): `hostSetEintrBudget`
    · exact fun σ s tr budget hInv => spatialServerInv_hostSetEintrBudget budget hInv
    -- Clause (0c): `hostWriteShmRegion`
    · exact fun σ s tr s' hInv ⟨off, data, hWr⟩ => spatialServerInv_hostWriteShmRegion hInv hWr
    -- Clause (1): load-once healthy startup
    · intro img inputs srvInit hParse hVal ⟨hWt, shm, hShm, hShmMatch⟩ hHealthy
      exact sp_startup_ok P hTarget hParse hVal hWt hShm hShmMatch hHealthy
    -- Clause (2): fail-closed startup on `deviceFault`
    · intro img inputs srvInit hParse hVal ⟨hWt, shm, hShm, hShmMatch⟩ hFault
      exact sp_startup_fault P hParse hVal hWt hShm hShmMatch hFault
    -- Clause (3): per-request `Responsive`
    · intro σ s tr
      rintro ⟨req, trailing⟩ hReady
      rw [hReqNN, hReqNE, hShmEq]
      rw [hShmEq] at hReady
      have hR := sp_responsive (target := opts.target) P hKind hWitness σ s tr (req, trailing) hReady
      dsimp only at hR ⊢
      cases hSt : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ req <;>
        · rw [hSt] at hR; exact hR
    -- Clause (4): clean EOF shutdown
    · intro σ s tr hInv hRun hEof
      exact sp_shutdown_eof P hInv hRun hEof
    -- Clause (5): truncated framing shutdown
    · intro σ s tr hInv hRun hTrunc
      rw [hShmEq] at hTrunc
      exact sp_shutdown_trunc P hInv hRun hTrunc

end Vane.Proofs.Elf.SpatialServerE2E
