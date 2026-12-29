module

public import Vane.Proofs.E2E.SimHelpers.Step
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

public section

/-!
# ONNX → CoreIR Simulation Helpers — `LookupConcat` (`Vane.Proofs.E2E.SimHelpers.LookupConcat`)

Shared step-composition helpers, pool simulation, multi-input tensor lookup, and concat lifting; fifth submodule of `Vane.Proofs.E2E.SimHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Shared Step Composition Helpers
-- ============================================================================

theorem alignToLogical_self_of_logicalToDims {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) :
    alignToLogical? sh sh = some d ∧ bcastCompatible d d d = true := by
  have hBcast : bcastCompatible d d d = true := by
    unfold bcastCompatible; simp
  refine ⟨?_, hBcast⟩
  unfold logicalToDims? at h
  split at h
  · split at h
    · rename_i hPos
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPos
      unfold alignToLogical?
      simp [hPos.1.1, hPos.1.2, hPos.2]
    · cases h
  · split at h
    · rename_i hPos
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPos
      unfold alignToLogical?
      simp [hPos.1.1, hPos.1.2, hPos.2]
    · cases h
  · split at h
    · rename_i hPos
      cases h
      unfold alignToLogical?
      simp [hPos]
    · cases h
  · cases h

theorem resolveOnnxPool_props {opName : String} {kind : PoolKind}
    {attrs : OnnxPoolAttrs} {c hin win : Nat} {rp : ResolvedOnnxPool}
    (h : resolveOnnxPool opName kind attrs [1, c, hin, win] = .ok rp) :
    0 < c ∧ 0 < hin ∧ 0 < win ∧
    ∃ (backend : PoolBackend) (gh gw : PoolAxisGeom),
      resolvePoolBackend {
        target := .h16, op := kind, dims := { c := c, h := hin, w := win },
        kh := rp.kh, kw := rp.kw, sh := rp.sh, sw := rp.sw,
        pad := rp.pad, excludePad := rp.excludePad
      } = .ok (backend, gh, gw) ∧
      rp.outShape = [1, c, gh.out, gw.out] ∧
      0 < gh.out ∧ 0 < gw.out ∧
      (logicalToDims? rp.outShape).isSome = true := by
  unfold resolveOnnxPool at h
  dsimp only at h
  obtain ⟨hPosF, h1⟩ := except_ite_throw_ok h
  have hPos : 0 < c ∧ 0 < hin ∧ 0 < win := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPosF
    exact ⟨Nat.pos_of_ne_zero hPosF.1.1, Nat.pos_of_ne_zero hPosF.1.2, Nat.pos_of_ne_zero hPosF.2⟩
  cases hK : attrs.kernelShape? with
  | none => simp [hK] at h1
  | some kwPair =>
    rcases kwPair with ⟨kh, kw⟩
    simp only [hK] at h1
    obtain ⟨_, h2⟩ := except_ite_throw_ok h1
    obtain ⟨_, h3⟩ := except_ite_throw_ok h2
    have hInD : logicalToDims? [1, c, hin, win] = some { c := c, h := hin, w := win } := by
      simp [logicalToDims?, hPos.1, hPos.2.1, hPos.2.2]
    have hDone : ∀ (excl : Bool) (pad : PoolPad) (backend : PoolBackend) (gh gw : PoolAxisGeom) (outD : TensorDims),
        resolvePoolBackend {
          target := .h16, op := kind, dims := { c := c, h := hin, w := win },
          kh := kh, kw := kw,
          sh := (attrs.strides?.getD (1, 1)).1, sw := (attrs.strides?.getD (1, 1)).2,
          pad := pad, excludePad := excl
        } = .ok (backend, gh, gw) →
        ResolvedOnnxPool.mk kh kw
          (attrs.strides?.getD (1, 1)).1 (attrs.strides?.getD (1, 1)).2
          pad excl [1, c, gh.out, gw.out] = rp →
        logicalToDims? [1, c, gh.out, gw.out] = some outD →
        0 < c ∧ 0 < hin ∧ 0 < win ∧
        ∃ backend gh gw,
          resolvePoolBackend {
            target := .h16, op := kind, dims := { c := c, h := hin, w := win },
            kh := rp.kh, kw := rp.kw, sh := rp.sh, sw := rp.sw, pad := rp.pad, excludePad := rp.excludePad
          } = .ok (backend, gh, gw) ∧
          rp.outShape = [1, c, gh.out, gw.out] ∧
          0 < gh.out ∧ 0 < gw.out ∧
          (logicalToDims? rp.outShape).isSome = true := by
      intro excl pad backend gh gw outD hRes hRpEq hOutD
      rw [← hRpEq]
      have hOutPos : 0 < gh.out ∧ 0 < gw.out := by
        unfold logicalToDims? at hOutD
        by_cases hOk : (c > 0 && gh.out > 0 && gw.out > 0) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
          exact ⟨hOk.1.2, hOk.2⟩
        · have hF : (c > 0 && gh.out > 0 && gw.out > 0) = false := Bool.eq_false_iff.mpr hOk
          simp [hF] at hOutD
      exact ⟨hPos.1, hPos.2.1, hPos.2.2, backend, gh, gw, hRes, rfl, hOutPos.1, hOutPos.2, by simp [hOutD]⟩
    split at h3
    · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
      simp only [hInD] at h4
      obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
      cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
      | none => simp [hOutD] at h5
      | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
    · split at h3
      · cases h3
      · split at h3
        · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
          simp only [hInD] at h4
          obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
          cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
          | none => simp [hOutD] at h5
          | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
        · split at h3
          · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
            simp only [hInD] at h4
            obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
            cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
            | none => simp [hOutD] at h5
            | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
          · split at h3
            · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
              simp only [hInD] at h4
              obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
              cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
              | none => simp [hOutD] at h5
              | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
            · cases h3

theorem evalCorePoolVal_exists
    (kind : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excl : Bool)
    (tv : TensorVal UInt16) (c hin win : Nat)
    (backend : PoolBackend) (gh gw : PoolAxisGeom)
    (hSh : tv.shape = [1, c, hin, win])
    (hPos : 0 < c ∧ 0 < hin ∧ 0 < win)
    (hOutPos : 0 < gh.out ∧ 0 < gw.out)
    (hRes : resolvePoolBackend {
        target := .h16, op := kind, dims := { c := c, h := hin, w := win },
        kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
      } = .ok (backend, gh, gw))
    (hGuard : poolBackendGuardOk kind { c := c, h := hin, w := win } kh kw excl backend gh gw = true) :
    ∃ y : TensorVal UInt16,
      evalCorePoolVal kind kh kw sh sw pad excl tv
        { shape := #[1, c, gh.out, gw.out], dtype := .fp16 } = some [y] ∧
      y.shape = [1, c, gh.out, gw.out] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hParseIn : parseDims4DList? tv.shape = some { c := c, h := hin, w := win } := by
    rw [hSh]; simp [parseDims4DList?, hPos.1, hPos.2.1, hPos.2.2]
  have hParseOut : parseDims4D? #[1, c, gh.out, gw.out] = some { c := c, h := gh.out, w := gw.out } := by
    simp [parseDims4D?, hPos.1, hOutPos.1, hOutPos.2]
  unfold evalCorePoolVal
  have hDtF : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hDtF, Bool.false_eq_true, ↓reduceIte, hParseIn, hParseOut]
  simp only [hSh, ↓reduceDIte, hRes]
  have hDimsMatch : (c == c && gh.out == gh.out && gw.out == gw.out) = true := by simp
  simp only [hDimsMatch, ↓reduceIte]
  unfold poolBackendGuardOk at hGuard
  cases backend with
  | pePool =>
    dsimp only at hGuard ⊢
    simp only [hGuard, ↓reduceIte]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorVal]
    exact isF16NaN_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _
  | nePool =>
    cases kind <;> (
      dsimp only at hGuard ⊢
      simp only [hGuard, ↓reduceIte]
      refine ⟨_, rfl, rfl, fun idx => ?_⟩
      dsimp only [tensorToTensorVal]
      exact isF16NaN_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)
  | peReduceGlobal =>
    dsimp only at hGuard ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hGuard
    have hCond : (decide (c ≤ 65535) && decide (hin ≤ 65535) && decide (win ≤ 65535) &&
        c == c && gh.out == 1 && gw.out == 1) = true := by
      simp [hGuard.1.1.1.1, hGuard.1.1.1.2, hGuard.1.1.2, hGuard.1.2, hGuard.2]
    simp only [hCond, ↓reduceIte]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorVal, peReduceEvalTensor]
    exact isF16NaN_evalPeReduceCell _ _ _ _ _

/-- Unified single-node simulation result for any ONNX op leaving `int64Inits` and
    `deqMp` / `deqEnv` unchanged (supporting both single-output and multi-output ops such as
    `Split`). -/
abbrev LowerOnnxNodeResult (opset : Int) (inits : List OnnxInitSpec)
    (quantInits : OnnxQuantInitMap) (int64Inits : OnnxInt64InitMap) (nd : OnnxNode)
    (nextVid nv1 : Nat) (mp mp1 : OnnxLowerMap) (coreNds : List (IRNode CoreOp))
    (deqEnv : OnnxDeqWeightMap) (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (envOnnx1 : OnnxValEnv) (envCore1 : Env CoreQuantScalar),
    nextVid ≤ nv1 ∧
    (∀ v, v < nextVid → envCore1 v = envCore v) ∧
    (InitEnvMatch inits envOnnx → InitEnvMatch inits envOnnx1) ∧
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (envOnnx1, int64Inits, deqEnv) ∧
    evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
    LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
    (AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
      AllNonNaN mp1 envOnnx1)

/-- Unified simulation conclusion for `lowerOnnxNodes_sim` across all supported ONNX ops. -/
abbrev LowerNodesQuantSimResult (opset : Int) (inits : List OnnxInitSpec)
    (int64Inits int64Inits' : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap) (nodes : List OnnxNode)
    (nextVid' : Nat) (mp mp' : OnnxLowerMap) (deqMp' : OnnxDeqLowerMap)
    (acc coreNodes : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (envOnnx' : OnnxValEnv) (deqEnv' : OnnxDeqWeightMap)
    (envCore' : Env CoreQuantScalar) (newNodes : List (IRNode CoreOp)),
    coreNodes = acc.reverse ++ newNodes ∧
    evalOnnxNodes opset inits quantInits int64Inits deqEnv envOnnx nodes =
      .ok (envOnnx', int64Inits', deqEnv') ∧
    evalNodes onnxCoreQuantSem envCore newNodes = some envCore' ∧
    LowerEnvRel nextVid' mp' envOnnx' envCore' ∧
    DeqEnvRel nextVid' deqMp' deqEnv' envCore' ∧
    (AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore newNodes = some envCore' ∧
      AllNonNaN mp' envOnnx')

/-- Build a `LowerOnnxNodeResult` for a single-output ONNX node evaluated under `evalOnnxNode`. -/
theorem lowerOnnxNodeResult_single
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nvMid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore envMid : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hNvLe : nextVid ≤ nvMid)
    (hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v)
    (hMidPresHi : ∀ v, nvMid ≤ v → envMid v = envCore v)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore emitted =
      some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hStepNN : AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore emitted =
        some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid (nvMid + 1) mp
      ((outName, nvMid, outShape, false) :: mp) emitted deqEnv envOnnx envCore := by
  refine ⟨(outName, yOnnx) :: envOnnx,
    Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    Nat.le_succ_of_le hNvLe, ?_, fun hInit => initEnvMatch_cons hInit hNotDupOnnx,
    hEvalNd, hEvalOnnxStep,
    lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
      hRel hNvLe hMidPresLo hMidPresHi hYSh (fun _ => hOutDims),
    fun hNN => ⟨(hStepNN hNN).1, allNonNaN_step false hNN (fun _ => (hStepNN hNN).2)⟩⟩
  intro v hv
  simp only [Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNvLe)),
    Bool.false_eq_true, ↓reduceIte]
  exact hMidPresLo v hv

-- ============================================================================
-- Multi-Input Tensor Lookup & Concat Simulation Helpers
-- ============================================================================

theorem lookupAnyTensor_ok {opName : String} {mp : OnnxLowerMap} {name : String}
    {vid : ValueId} {sh : List Nat} {isC : Bool}
    (h : lookupAnyTensor opName mp name = .ok (vid, sh, isC)) :
    lookupLowerMap mp name = some (vid, sh, isC) := by
  unfold lookupAnyTensor at h
  cases hLu : lookupLowerMap mp name with
  | none => simp [hLu] at h
  | some triple =>
    simp only [hLu, pure, Except.pure, Except.ok.injEq] at h
    rw [h]

theorem lookupAnyTensors_sim {opName : String} {nextVid : Nat} {mp : OnnxLowerMap}
    {inits : List OnnxInitSpec}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {names : List String} {inInfos : List (ValueId × List Nat × Bool)}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hLu : lookupAnyTensors opName mp names = .ok inInfos) :
    ∃ tsO : List (TensorVal UInt16),
      lookupOnnxInputs opName envOnnx names = .ok tsO ∧
      tsO.length = names.length ∧
      inInfos.length = names.length ∧
      lookupAll envCore (inInfos.map Prod.fst) =
        some ((tsO.zip inInfos).map fun p =>
          liftFp16Tensor (if p.2.2.2 then p.1 else liftOnnxToCoreTensorVal p.1)) ∧
      tsO.map (·.shape) = inInfos.map (·.2.1) ∧
      (∀ (i : Nat) (h1 : i < names.length) (h2 : i < tsO.length) (h3 : i < inInfos.length),
        lookupLowerMap mp names[i] = some inInfos[i] ∧
        onnxValEnvLookup envOnnx names[i] = some tsO[i] ∧
        envCore inInfos[i].1 =
          some (liftFp16Tensor (if inInfos[i].2.2 then tsO[i] else liftOnnxToCoreTensorVal tsO[i])) ∧
        tsO[i].shape = inInfos[i].2.1 ∧
        inInfos[i].1 < nextVid) ∧
      (AllNonNaN mp envOnnx →
        InitEnvMatch inits envOnnx →
        checkConcatConstsNonNaN inits
          ((names.zip inInfos).map fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2)) = .ok () →
        ∀ t ∈ tsO, ∀ idx, isF16NaN (t.data idx) = false) := by
  induction names generalizing inInfos with
  | nil =>
    unfold lookupAnyTensors at hLu
    cases hLu
    refine ⟨[], rfl, rfl, rfl, rfl, rfl, (fun i hi _ _ => by cases hi), (fun _ _ _ _ hm => by cases hm)⟩
  | cons name rest ih =>
    unfold lookupAnyTensors at hLu
    obtain ⟨⟨vid, sh, isC⟩, hAny, h1⟩ := except_bind_ok hLu
    obtain ⟨tail, hTail, h2⟩ := except_bind_ok h1
    cases h2
    have hMap := lookupAnyTensor_ok hAny
    obtain ⟨hVidLt, tvO, hOnnx, hCore, hShO, _⟩ := hRel.2.1 name vid sh isC hMap
    obtain ⟨tsO, hOnnxT, hLenTs, hLenInf, hCoreT, hShOT, hIdxT, hNNT⟩ := ih hTail
    refine ⟨tvO :: tsO, ?_, by simp [hLenTs], by simp [hLenInf], ?_, ?_, ?_, ?_⟩
    · unfold lookupOnnxInputs
      simp only [hOnnx, bind, Except.bind, hOnnxT, pure, Except.pure]
    · simp only [List.map_cons, List.zip_cons_cons, lookupAll, hCore, hCoreT]
    · simp only [List.map_cons, hShO, hShOT]
    · intro i h1 h2 h3
      cases i with
      | zero => exact ⟨hMap, hOnnx, hCore, hShO, hVidLt⟩
      | succ j => exact hIdxT j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h3)
    · intro hNN hInit hChk t ht
      simp only [List.zip_cons_cons, List.map_cons, checkConcatConstsNonNaN] at hChk
      have hChkRest :
          checkConcatConstsNonNaN inits
            ((rest.zip tail).map fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2)) = .ok () := by
        cases isC
        · simpa using hChk
        · simp only [↓reduceIte] at hChk
          cases hSp : lookupOnnxInitSpec inits name with
          | none => simp [hSp, throw, bind, Except.bind] at hChk
          | some spec =>
            simp only [hSp] at hChk
            cases hB : (!(f16BytesToWords spec.fp16Bytes).all fun w => !isF16NaN w)
            · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hChk
              exact hChk
            · simp [hB, throw, bind, Except.bind] at hChk
      rcases List.mem_cons.mp ht with rfl | hMem
      · cases hC : isC with
        | false =>
          rw [hC] at hMap
          exact allNonNaN_val hNN hMap hOnnx
        | true =>
          rw [hC] at hChk
          simp only [↓reduceIte] at hChk
          cases hSp : lookupOnnxInitSpec inits name with
          | none => simp [hSp, throw, bind, Except.bind] at hChk
          | some spec =>
            simp only [hSp] at hChk
            have hAllNN : (f16BytesToWords spec.fp16Bytes).all (fun w => !isF16NaN w) = true := by
              cases hB : (f16BytesToWords spec.fp16Bytes).all (fun w => !isF16NaN w)
              · simp [hB, throw, bind, Except.bind] at hChk
              · rfl
            have hSpecOnnx := hInit name spec hSp
            have hTvEq : t = { shape := spec.shape, data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 } :=
              Option.some.inj (hOnnx.symm.trans hSpecOnnx)
            subst hTvEq
            intro idx
            have hSzWords : (f16BytesToWords spec.fp16Bytes).size = shapeProd spec.shape := by
              simp [f16BytesToWords, spec.bytesSize]
            have hLt : idx.val < (f16BytesToWords spec.fp16Bytes).size := hSzWords.symm ▸ idx.isLt
            have hGetD : (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 =
                (f16BytesToWords spec.fp16Bytes)[idx.val]'hLt := by
              simp [Array.getD, hLt]
            change isF16NaN ((f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000) = false
            rw [hGetD]
            have hEl := (Array.all_eq_true.mp hAllNN) idx.val hLt
            simpa using hEl
      · exact hNNT hNN hInit hChkRest t hMem

theorem concatLookup_mem {α : Type} {axis coord : Nat} {ts : List (TensorVal α)}
    {srcT : TensorVal α} {localAx : Nat}
    (h : concatLookup axis ts coord = some (srcT, localAx)) :
    srcT ∈ ts := by
  induction ts generalizing coord with
  | nil => cases h
  | cons t rest ih =>
    unfold concatLookup at h
    dsimp only at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem concatLookup_map_liftFp16Tensor (axis coord : Nat) (ts : List (TensorVal UInt16)) :
    concatLookup axis (ts.map liftFp16Tensor) coord =
      (concatLookup axis ts coord).map (fun p => (liftFp16Tensor p.1, p.2)) := by
  induction ts generalizing coord with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, concatLookup, liftFp16Tensor]
    split
    · rfl
    · exact ih _

private theorem tensorVal_mk_eq {α : Type} {sh1 sh2 : List Nat}
    {d1 : Fin (shapeProd sh1) → α} {d2 : Fin (shapeProd sh2) → α}
    (hSh : sh1 = sh2)
    (hData : ∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2),
      d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) :
    TensorVal.mk sh1 d1 = TensorVal.mk sh2 d2 := by
  subst hSh; congr 1; funext ⟨i, hi⟩; exact hData i hi hi

theorem evalConcat_liftFp16Tensor {ax : Nat} {ts : List (TensorVal UInt16)} {y : TensorVal UInt16}
    (h : evalConcat ax ts = some y) :
    evalConcat ax (ts.map liftFp16Tensor) = some (liftFp16Tensor y) := by
  cases ts with
  | nil => unfold evalConcat at h; cases h
  | cons t0 rest =>
    unfold evalConcat at h ⊢
    simp only [List.map_cons]
    dsimp only at h ⊢
    have hSh0 : (liftFp16Tensor t0).shape = t0.shape := rfl
    have hCompatEq : (liftFp16Tensor t0 :: rest.map liftFp16Tensor).all (fun t =>
        t.shape.length == (liftFp16Tensor t0).shape.length &&
        t.shape.all (· > 0) &&
        (List.range (liftFp16Tensor t0).shape.length).all fun i =>
          i == ax || t.shape.getD i 0 == (liftFp16Tensor t0).shape.getD i 0) =
      (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length &&
        t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i =>
          i == ax || t.shape.getD i 0 == t0.shape.getD i 0) := by
      change ((t0 :: rest).map liftFp16Tensor).all _ = _
      rw [List.all_map]
      rfl
    have hSumEq : (liftFp16Tensor t0 :: rest.map liftFp16Tensor).foldl
        (fun acc t => acc + t.shape.getD ax 0) 0 =
      (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 := by
      change ((t0 :: rest).map liftFp16Tensor).foldl _ 0 = _
      rw [List.foldl_map]
      rfl
    split at h
    · cases h
    · rename_i hCond1
      have hCond1' : (ax ≥ (liftFp16Tensor t0).shape.length || !(liftFp16Tensor t0).shape.all (· > 0)) = false := by
        simpa [hSh0] using Bool.eq_false_iff.mpr hCond1
      simp only [hCond1', Bool.false_eq_true, ↓reduceIte]
      split at h
      · cases h
      · rename_i hCond2
        have hCond2' : (!(liftFp16Tensor t0 :: rest.map liftFp16Tensor).all fun t =>
            t.shape.length == (liftFp16Tensor t0).shape.length &&
            t.shape.all (· > 0) &&
            (List.range (liftFp16Tensor t0).shape.length).all fun i =>
              i == ax || t.shape.getD i 0 == (liftFp16Tensor t0).shape.getD i 0) = false := by
          rw [hCompatEq]; exact Bool.eq_false_iff.mpr hCond2
        simp only [hCond2', Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hn0
          have hn0' : 0 < shapeProd (liftFp16Tensor t0).shape := by simpa [hSh0] using hn0
          rw [dite_eq_left hn0']
          cases h
          congr 1
          have hOutShEq :
              (List.range (liftFp16Tensor t0).shape.length).map (fun i =>
                if i == ax then (liftFp16Tensor t0 :: rest.map liftFp16Tensor).foldl
                  (fun acc t => acc + t.shape.getD ax 0) 0
                else (liftFp16Tensor t0).shape.getD i 0) =
              (List.range t0.shape.length).map (fun i =>
                if i == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
                else t0.shape.getD i 0) := by
            simp only [hSh0, hSumEq]
          apply tensorVal_mk_eq hOutShEq
          intro i _ _
          dsimp only
          simp only [hSumEq, hSh0]
          have hLu := concatLookup_map_liftFp16Tensor ax
            ((unflatten ((List.range t0.shape.length).map fun k =>
              if k == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
              else t0.shape.getD k 0) i).getD ax 0)
            (t0 :: rest)
          simp only [List.map_cons] at hLu
          rw [hLu]
          cases concatLookup ax (t0 :: rest)
              ((unflatten ((List.range t0.shape.length).map fun k =>
                if k == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
                else t0.shape.getD k 0) i).getD ax 0) with
          | none => rfl
          | some p =>
            rcases p with ⟨srcT, localAx⟩
            simp only [Option.map_some]
            dsimp only [liftFp16Tensor]
            split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
        · cases h

end Vane.Proofs.E2E
