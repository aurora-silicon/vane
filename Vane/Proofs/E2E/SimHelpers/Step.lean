module

import Vane.Proofs.E2E.SimHelpers.ConcatReshape
public import Vane.Proofs.E2E.SimHelpers.EnvRel
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.E2E.Surface

public section

/-!
# ONNX → CoreIR Simulation Helpers — `Step` (`Vane.Proofs.E2E.SimHelpers.Step`)

Shared single-step environment & simulation helpers: freshness, non-NaN stepping, input/initializer registration, and `InitEnvMatch`; fourth submodule of `Vane.Proofs.E2E.SimHelpers`.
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
-- Shared Single-Step Environment & Simulation Helpers
-- ============================================================================

theorem outNe_of_notDup {mp : OnnxLowerMap} {outName nm : String}
    {vid : ValueId} {sh : List Nat} {isC : Bool}
    (hNotDup : (lookupLowerMap mp outName).isSome = false)
    (hM : lookupLowerMap mp nm = some (vid, sh, isC)) :
    (outName == nm) = false := by
  cases hEq : (outName == nm) with
  | false => rfl
  | true =>
    have hNmEq : outName = nm := beq_iff_eq.mp hEq
    rw [hNmEq, hM] at hNotDup; simp at hNotDup

theorem liftFp16Tensor_inj {a b : TensorVal UInt16}
    (h : liftFp16Tensor a = liftFp16Tensor b) : a = b := by
  have hUn := congrArg unliftFp16Tensor? h
  rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
  exact Option.some.inj hUn

theorem allNonNaN_val {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {nm : String} {vid : ValueId} {sh : List Nat} {tv : TensorVal UInt16}
    (hNN : AllNonNaN mp envOnnx)
    (hLu : lookupLowerMap mp nm = some (vid, sh, false))
    (hO : onnxValEnvLookup envOnnx nm = some tv) :
    ∀ idx, isF16NaN (tv.data idx) = false := by
  obtain ⟨tvEq, hOEq, hNNFn⟩ := hNN nm vid sh false hLu rfl
  have h1 : tv = tvEq := Option.some.inj (hO.symm.trans hOEq)
  subst h1
  exact hNNFn

theorem lowerEnvRel_step_mid {nextVid nvMid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {envCore envMid : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} (isC : Bool) {yOnnx : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hNvLe : nextVid ≤ nvMid)
    (hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v)
    (hMidPresHi : ∀ v, nvMid ≤ v → envMid v = envCore v)
    (hYOnnxSh : yOnnx.shape = outShape)
    (hOutDims : isC = false → (onnxShapeToDims? outShape).isSome = true) :
    LowerEnvRel (nvMid + 1) ((outName, nvMid, outShape, isC) :: mp)
      ((outName, yOnnx) :: envOnnx)
      (Env.set envMid nvMid (liftFp16Tensor (if isC then yOnnx else liftOnnxToCoreTensorVal yOnnx))) := by
  refine ⟨fun nm => ?_, fun nm vid sh isC' hLu1 => ?_, fun v hv => ?_⟩
  · unfold lookupLowerMap onnxValEnvLookup
    by_cases hEq : (outName == nm) = true
    · simp [hEq]
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      simp [hF, hRel.1 nm]
  · unfold lookupLowerMap at hLu1
    by_cases hEq : (outName == nm) = true
    · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
      rcases hLu1 with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, yOnnx, ?_, ?_, hYOnnxSh, hOutDims⟩
      · unfold onnxValEnvLookup; simp [hEq]
      · simp [Env.set]
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
      obtain ⟨hLt, tv, hO, hC, hS, hD⟩ := hRel.2.1 nm vid sh isC' hLu1
      refine ⟨Nat.lt_of_lt_of_le hLt (Nat.le_succ_of_le hNvLe), tv, ?_, ?_, hS, hD⟩
      · unfold onnxValEnvLookup; simp [hF, hO]
      · simp only [Env.set]
        have hNe : (vid == nvMid) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hLt hNvLe))
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        rw [hMidPresLo vid hLt]; exact hC
  · simp only [Env.set]
    have hNe : (v == nvMid) = false := beq_false_of_ne (by omega)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    rw [hMidPresHi v (by omega)]
    exact hRel.2.2 v (by omega)

theorem allNonNaN_step {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {outName : String} {nvMid : Nat} {outShape : List Nat} (isC : Bool) {yOnnx : TensorVal UInt16}
    (hNN : AllNonNaN mp envOnnx)
    (hYNN : isC = false → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    AllNonNaN ((outName, nvMid, outShape, isC) :: mp) ((outName, yOnnx) :: envOnnx) := by
  intro nm vid sh isC' hLu1 hIsCF
  unfold lookupLowerMap at hLu1
  by_cases hEq : (outName == nm) = true
  · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
    rcases hLu1 with ⟨rfl, rfl, rfl⟩
    refine ⟨yOnnx, ?_, hYNN hIsCF⟩
    unfold onnxValEnvLookup; simp [hEq]
  · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
    rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
    obtain ⟨tv, hO, hN⟩ := hNN nm vid sh isC' hLu1 hIsCF
    refine ⟨tv, ?_, hN⟩
    unfold onnxValEnvLookup; simp [hF, hO]

theorem registerOnnxInputs_rel
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16))
    (nextVid : Nat) (mp : OnnxLowerMap) (accIn : List (ValueId × String × TensorType))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hLen : surfs.length = specs.length)
    (hSurfs : ∀ (i : Fin specs.length),
      ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
        surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    let res := registerOnnxInputs specs nextVid mp accIn
    ∃ (envOnnx' : OnnxValEnv) (envCore' : Env CoreQuantScalar),
      buildOnnxInputEnv specs surfs envOnnx = .ok envOnnx' ∧
      LowerEnvRel res.1 res.2.1 envOnnx' envCore' ∧
      ((AllNonNaN mp envOnnx ∧
        ∀ (i : Fin specs.length) (t : Tensor UInt16 (specs[i]'i.isLt).dims),
          surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t →
          ∀ ch r col, isF16NaN (t ch r col) = false) →
       AllNonNaN res.2.1 envOnnx') ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ (i : Fin specs.length),
        ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
          surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t ∧
          envCore' (nextVid + i.val) =
            some (liftFp16Tensor (tensorToTensorValLogical (onnxShapeToCoreShape (specs[i]'i.isLt).shape)
              (specs[i]'i.isLt).dims
              ((onnxShapeToDims?_eq_logicalToDims?_core (specs[i]'i.isLt).shape).symm.trans (specs[i]'i.isLt).shapeValid)
              t))) := by
  induction specs generalizing surfs nextVid mp accIn envOnnx envCore with
  | nil =>
    cases surfs with
    | cons _ _ => simp at hLen
    | nil =>
      refine ⟨envOnnx, envCore, rfl, hRel, fun h => h.1, fun _ _ => rfl, fun i => by cases i.isLt⟩
  | cons spec rest ih =>
    cases surfs with
    | nil => simp at hLen
    | cons surf srest =>
      have hCore0 : logicalToDims? (onnxShapeToCoreShape spec.shape) = some spec.dims :=
        (onnxShapeToDims?_eq_logicalToDims?_core spec.shape).symm.trans spec.shapeValid
      obtain ⟨t0, hSurf0⟩ := hSurfs ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at hSurf0
      have hPresent : surfaceAllActivePresent spec.dims surf = true := by
        rw [hSurf0]; exact surfaceAllActivePresent_surfaceOf spec.dims t0
      have hRead : surfaceReadTensor spec.dims surf = t0 := by
        rw [hSurf0]; exact surfaceReadTensor_surfaceOf spec.dims t0
      let tvCore0 : TensorVal UInt16 := tensorToTensorValLogical (onnxShapeToCoreShape spec.shape) spec.dims hCore0 t0
      let tvOnnx0 : TensorVal UInt16 :=
        if hlog : logicalToDims? spec.shape = some spec.dims then
          tensorToTensorValLogical spec.shape spec.dims hlog t0
        else
          { shape := spec.shape
            data := fun idx =>
              tvCore0.data ⟨idx.val,
                Nat.lt_of_lt_of_eq idx.isLt (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ }
      have hTvOnnx0Sh : tvOnnx0.shape = spec.shape := by
        dsimp only [tvOnnx0]; split <;> rfl
      have hLift0 : tvCore0 = liftOnnxToCoreTensorVal tvOnnx0 := by
        dsimp only [tvOnnx0]
        split
        · rename_i hlog
          rw [liftOnnxToCoreTensorVal_of_logicalToDims (by simpa [tensorToTensorValLogical] using hlog)]
          have hSame : onnxShapeToCoreShape spec.shape = spec.shape :=
            onnxShapeToCoreShape_of_logicalToDims? hlog
          exact tensorVal_mk_eq_lift hSame _ _ (fun _ => rfl)
        · dsimp only [liftOnnxToCoreTensorVal, tvCore0]
          rfl
      let envOnnx1 : OnnxValEnv := (spec.name, tvOnnx0) :: envOnnx
      let envCore1 : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor tvCore0)
      let mp1 : OnnxLowerMap := (spec.name, nextVid, spec.shape, false) :: mp
      have hRel1 : LowerEnvRel (nextVid + 1) mp1 envOnnx1 envCore1 := by
        have hR := lowerEnvRel_step_mid (envMid := envCore) (outName := spec.name) (yOnnx := tvOnnx0)
          false hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
          hTvOnnx0Sh (fun _ => by rw [spec.shapeValid]; rfl)
        simpa [mp1, envOnnx1, envCore1, hLift0] using hR
      have hLen' : srest.length = rest.length := by simpa using hLen
      have hSurfs' : ∀ (i : Fin rest.length),
          ∃ t : Tensor UInt16 (rest[i]'i.isLt).dims,
            srest[i.val]'(hLen'.symm ▸ i.isLt) = surfaceOf (rest[i]'i.isLt).dims t :=
        fun i => hSurfs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      obtain ⟨envOnnx', envCore', hBuildRest, hRel', hNNRest, hPres', hAtRest⟩ :=
        ih srest (nextVid + 1) mp1
          ((nextVid, spec.name, { shape := (onnxShapeToCoreShape spec.shape).toArray, dtype := .fp16 }) :: accIn)
          envOnnx1 envCore1 hLen' hSurfs' hRel1
      refine ⟨envOnnx', envCore', ?_, hRel', fun hNN => ?_, fun v hv => ?_, fun i => ?_⟩
      · unfold buildOnnxInputEnv
        simp only [hPresent, ↓reduceIte]
        have hTvEq : (if hlog : logicalToDims? spec.shape = some spec.dims then
            tensorToTensorValLogical spec.shape spec.dims hlog (surfaceReadTensor spec.dims surf)
          else
            { shape := spec.shape
              data := fun idx =>
                (tensorToTensorValLogical (onnxShapeToCoreShape spec.shape) spec.dims
                  ((onnxShapeToDims?_eq_logicalToDims?_core spec.shape).symm.trans spec.shapeValid)
                  (surfaceReadTensor spec.dims surf)).data
                  ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ }) =
          tvOnnx0 := by
          rw [hRead]
        rw [hTvEq]
        exact hBuildRest
      · exact hNNRest
          ⟨allNonNaN_step false hNN.1
             (fun _ idx => by
               by_cases hlog : logicalToDims? spec.shape = some spec.dims
               · have hData : tvOnnx0 = tensorToTensorValLogical spec.shape spec.dims hlog t0 := by
                   simp [tvOnnx0, hlog]
                 rcases idx with ⟨k, hk⟩
                 have hEqVal : tvOnnx0.data ⟨k, hk⟩ =
                     (tensorToTensorValLogical spec.shape spec.dims hlog t0).data ⟨k, hData ▸ hk⟩ := by
                   generalize hTv : tvOnnx0 = tv at hData hk ⊢; subst hData; rfl
                 rw [hEqVal]
                 exact hNN.2 ⟨0, Nat.zero_lt_succ _⟩ t0 hSurf0 _ _ _
               · have hData : tvOnnx0 = { shape := spec.shape, data := fun i => tvCore0.data ⟨i.val,
                     Nat.lt_of_lt_of_eq i.isLt (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ } := by
                   simp [tvOnnx0, hlog]
                 rcases idx with ⟨k, hk⟩
                 have hk' : k < shapeProd spec.shape := hTvOnnx0Sh ▸ hk
                 have hEqVal : tvOnnx0.data ⟨k, hk⟩ =
                     tvCore0.data ⟨k, Nat.lt_of_lt_of_eq hk' (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ := by
                   generalize hTv : tvOnnx0 = tv at hData hk ⊢; subst hData; rfl
                 rw [hEqVal]
                 exact hNN.2 ⟨0, Nat.zero_lt_succ _⟩ t0 hSurf0 _ _ _),
           fun i t hSt => hNN.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ t hSt⟩
      · rw [hPres' v (Nat.lt_succ_of_lt hv)]
        simp only [envCore1, Env.set]
        have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
        simp [hNe]
      · cases i with
        | mk k hk =>
          cases k with
          | zero =>
            refine ⟨t0, hSurf0, ?_⟩
            rw [Nat.add_zero, hPres' nextVid (Nat.lt_succ_self _)]
            simp only [envCore1, Env.set, beq_self_eq_true, ↓reduceIte]
            rfl
          | succ k' =>
            obtain ⟨tk, hSk, hCk⟩ := hAtRest ⟨k', Nat.lt_of_succ_lt_succ hk⟩
            refine ⟨tk, hSk, ?_⟩
            have hIdxEq : nextVid + (k' + 1) = (nextVid + 1) + k' := by omega
            rw [hIdxEq]
            exact hCk

theorem registerOnnxInitializers_sim
    (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    let res := registerOnnxInitializers inits nextVid mp acc
    res.1 = nextVid + inits.length ∧
    ∃ (initNodes : List (IRNode CoreOp)) (envCore' : Env CoreQuantScalar),
      res.2.2.reverse = acc.reverse ++ initNodes ∧
      (∀ nd ∈ initNodes, ∃ bytes, nd.op = .const (.fp16 bytes)) ∧
      evalNodes onnxCoreQuantSem envCore initNodes = some envCore' ∧
      evalNodes coreFp16QuantSem envCore initNodes = some envCore' ∧
      LowerEnvRel res.1 res.2.1 (buildOnnxInitEnv inits envOnnx) envCore' ∧
      (AllNonNaN mp envOnnx →
        AllNonNaN res.2.1 (buildOnnxInitEnv inits envOnnx)) := by
  induction inits generalizing nextVid mp acc envOnnx envCore with
  | nil =>
    refine ⟨by simp [registerOnnxInitializers], [], envCore,
      by simp [registerOnnxInitializers], (fun _ hm => by cases hm), rfl, rfl, hRel, id⟩
  | cons spec rest ih =>
    let words := f16BytesToWords spec.fp16Bytes
    let tv0 : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => words.getD idx.val 0x0000
    }
    let coreNd : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := spec.shape.toArray, dtype := .fp16 })]
    }
    let mp1 : OnnxLowerMap := (spec.name, nextVid, spec.shape, true) :: mp
    let envOnnx1 : OnnxValEnv := (spec.name, tv0) :: envOnnx
    let envCore1 : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor tv0)
    have hEval0Onnx : evalNode onnxCoreQuantSem envCore coreNd = some envCore1 :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNd [] nextVid _ tv0 rfl rfl
        (by simp [coreNd, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
              coreFp16QuantEvalCompute, unliftFp16Tensors?, evalCoreConstVal_initSpec spec, words, tv0])
        rfl
    have hEval0Core : evalNode coreFp16QuantSem envCore coreNd = some envCore1 := by
      rw [evalNode_onnx_eq_core_of_ne_lut envCore coreNd (fun _ h => by cases h)]
      exact hEval0Onnx
    have hRel1 : LowerEnvRel (nextVid + 1) mp1 envOnnx1 envCore1 :=
      lowerEnvRel_step_mid true hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
        rfl (fun hF => by cases hF)
    obtain ⟨hNxtRest, restNodes, envCore', hRevEq, hNoSubRest, hEvalOnnxRest, hEvalCoreRest, hRel', hNNRest⟩ :=
      ih (nextVid + 1) mp1 (coreNd :: acc) envOnnx1 envCore1 hRel1
    refine ⟨by unfold registerOnnxInitializers; rw [hNxtRest]; simp; omega,
      coreNd :: restNodes, envCore', ?_, ?_, ?_, ?_, hRel', ?_⟩
    · simpa [registerOnnxInitializers, List.reverse_cons, List.append_assoc] using hRevEq
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hM
      · exact ⟨spec.fp16Bytes, rfl⟩
      · exact hNoSubRest x hM
    · unfold evalNodes; rw [hEval0Onnx]; exact hEvalOnnxRest
    · unfold evalNodes; rw [hEval0Core]; exact hEvalCoreRest
    · intro hNN
      exact hNNRest (allNonNaN_step true hNN (fun hF => by cases hF))

@[expose] def InitEnvMatch (inits : List OnnxInitSpec) (envOnnx : OnnxValEnv) : Prop :=
  ∀ name spec, lookupOnnxInitSpec inits name = some spec →
    onnxValEnvLookup envOnnx name = some {
      shape := spec.shape
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }

theorem initEnvMatch_cons {inits : List OnnxInitSpec} {envOnnx : OnnxValEnv}
    {outName : String} {y : TensorVal UInt16}
    (hInit : InitEnvMatch inits envOnnx)
    (hFresh : (onnxValEnvLookup envOnnx outName).isSome = false) :
    InitEnvMatch inits ((outName, y) :: envOnnx) := by
  intro nm spec hLu
  have hOld := hInit nm spec hLu
  unfold onnxValEnvLookup
  by_cases hEq : (outName == nm) = true
  · have hNm : outName = nm := beq_iff_eq.mp hEq
    rw [hNm, hOld] at hFresh; simp at hFresh
  · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
    simp [hF, hOld]

theorem onnxValEnvLookup_buildOnnxInitEnv_pres
    (inits : List OnnxInitSpec) (acc : OnnxValEnv) (nm : String)
    (hNotIn : nm ∉ inits.map (·.name)) :
    onnxValEnvLookup (buildOnnxInitEnv inits acc) nm = onnxValEnvLookup acc nm := by
  induction inits generalizing acc with
  | nil => rfl
  | cons spec rest ih =>
    have hNe : spec.name ≠ nm := fun heq => hNotIn (by simp [heq])
    have hNotRest : nm ∉ rest.map (·.name) := fun hm => hNotIn (List.mem_cons_of_mem _ hm)
    unfold buildOnnxInitEnv
    rw [ih _ hNotRest]
    have hF : (spec.name == nm) = false := beq_false_of_ne hNe
    simp only [onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]

theorem buildOnnxInitEnv_initEnvMatch
    (inits : List OnnxInitSpec) (acc : OnnxValEnv)
    (hNodup : (inits.map (·.name)).Nodup) :
    InitEnvMatch inits (buildOnnxInitEnv inits acc) := by
  induction inits generalizing acc with
  | nil => intro _ _ h; cases h
  | cons spec rest ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    intro nm sp hLu
    unfold lookupOnnxInitSpec at hLu
    by_cases hEq : (spec.name == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq] at hLu
      subst hLu
      have hNmEq : spec.name = nm := beq_iff_eq.mp hEq
      unfold buildOnnxInitEnv
      rw [onnxValEnvLookup_buildOnnxInitEnv_pres rest _ nm (hNmEq ▸ hNodup.1)]
      unfold onnxValEnvLookup
      simp [hEq]
    · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      unfold buildOnnxInitEnv
      exact ih _ hNodup.2 nm sp hLu

theorem extractOnnxAllInitSpecsWithQuantAux_not_in_seen
    {ts : List OnnxTensor} {seen : List String}
    {fp16s : List OnnxInitSpec} {i64s : OnnxInt64InitMap} {qs : OnnxQuantInitMap}
    (h : extractOnnxAllInitSpecsWithQuantAux ts seen = .ok (fp16s, i64s, qs)) :
    ∀ s ∈ fp16s, ¬ (s.name ∈ seen) := by
  induction ts generalizing seen fp16s i64s qs with
  | nil => unfold extractOnnxAllInitSpecsWithQuantAux at h; cases h; intro _ hm; cases hm
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithQuantAux at h
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at h
      obtain ⟨spec, _, h1⟩ := except_bind_ok h
      obtain ⟨hNotSeen, h2⟩ := except_ite_throw_ok h1
      obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
      cases hPure
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hMemTail
      · simpa [List.contains_eq_mem] using hNotSeen
      · exact fun hm => ih hTail s hMemTail (List.mem_cons_of_mem _ hm)
    · have h16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr h16
      simp only [h16F, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h64 : (t.dataType == onnxInt64) = true
      · simp only [h64, ↓reduceIte] at h
        obtain ⟨spec, _, h1⟩ := except_bind_ok h
        obtain ⟨_, h2⟩ := except_ite_throw_ok h1
        obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
        cases hPure
        intro s hs hm
        exact ih hTail s hs (List.mem_cons_of_mem _ hm)
      · have h64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr h64
        simp only [h64F, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at h
          obtain ⟨spec, _, h1⟩ := except_bind_ok h
          obtain ⟨_, h2⟩ := except_ite_throw_ok h1
          obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
          cases hPure
          intro s hs hm
          exact ih hTail s hs (List.mem_cons_of_mem _ hm)
        · have hQF : isOnnxQuantDataType t.dataType = false := Bool.eq_false_iff.mpr hQ
          simp [hQF] at h

theorem extractOnnxAllInitSpecsWithQuantAux_nodup
    {ts : List OnnxTensor} {seen : List String}
    {fp16s : List OnnxInitSpec} {i64s : OnnxInt64InitMap} {qs : OnnxQuantInitMap}
    (h : extractOnnxAllInitSpecsWithQuantAux ts seen = .ok (fp16s, i64s, qs)) :
    (fp16s.map (·.name)).Nodup := by
  induction ts generalizing seen fp16s i64s qs with
  | nil => unfold extractOnnxAllInitSpecsWithQuantAux at h; cases h; exact List.nodup_nil
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithQuantAux at h
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at h
      obtain ⟨spec, _, h1⟩ := except_bind_ok h
      obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
      cases hPure
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hTail⟩
      intro hIn
      rw [List.mem_map] at hIn
      rcases hIn with ⟨s, hsMem, hsEq⟩
      exact extractOnnxAllInitSpecsWithQuantAux_not_in_seen hTail s hsMem
        (by rw [hsEq]; exact List.mem_cons_self)
    · have h16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr h16
      simp only [h16F, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h64 : (t.dataType == onnxInt64) = true
      · simp only [h64, ↓reduceIte] at h
        obtain ⟨spec, _, h1⟩ := except_bind_ok h
        obtain ⟨_, h2⟩ := except_ite_throw_ok h1
        obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
        cases hPure
        exact ih hTail
      · have h64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr h64
        simp only [h64F, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at h
          obtain ⟨spec, _, h1⟩ := except_bind_ok h
          obtain ⟨_, h2⟩ := except_ite_throw_ok h1
          obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
          cases hPure
          exact ih hTail
        · have hQF : isOnnxQuantDataType t.dataType = false := Bool.eq_false_iff.mpr hQ
          simp [hQF] at h

theorem extractOnnxAllInitSpecsWithQuant_nodup
    {g : OnnxGraph} {fp16s : Array OnnxInitSpec} {i64s : OnnxInt64InitMap} {qs : OnnxQuantInitMap}
    (h : extractOnnxAllInitSpecsWithQuant g = .ok (fp16s, i64s, qs)) :
    (fp16s.toList.map (·.name)).Nodup := by
  unfold extractOnnxAllInitSpecsWithQuant at h
  obtain ⟨⟨fp16List, i64Map, qMap⟩, hAux, hPure⟩ := except_bind_ok h
  cases hPure
  simpa using extractOnnxAllInitSpecsWithQuantAux_nodup hAux

end Vane.Proofs.E2E
