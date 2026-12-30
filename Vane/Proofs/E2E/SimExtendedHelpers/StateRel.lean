module

public import Vane.Proofs.E2E.SimExtendedBase.Lift
public import Vane.Proofs.E2E.SimHelpers.Step
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# Extended ONNX → CoreIR Simulation Helpers — `StateRel` (`Vane.Proofs.E2E.SimExtendedHelpers.StateRel`)

Rank-5 symbolic view invariant `SymViewValid`, extended state relation `LowerStateRel`, and extended non-NaN closure `AllNonNaNExt`; first submodule of `Vane.Proofs.E2E.SimExtendedHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

theorem _root_.Vane.IR.Env.set_eq {α : Type} (env : Env α) (v : ValueId) (t : TensorVal α) :
    Env.set env v t v = some t := by
  simp [Env.set]

theorem _root_.Vane.IR.Env.set_ne {α : Type} (env : Env α) (v : Nat) (t : TensorVal α)
    (u : Nat) (hne : u ≠ v) :
    Env.set env v t u = env u := by
  simp [Env.set, beq_false_of_ne hne]

private theorem unliftFp16Tensors_map_liftFp16Tensor_aux :
    ∀ (ys : List (TensorVal UInt16)),
      unliftFp16Tensors? (ys.map liftFp16Tensor) = some ys
  | [] => rfl
  | y :: rest => by
    simp [unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
      unliftFp16Tensors_map_liftFp16Tensor_aux rest]

-- ============================================================================
-- 1. Rank-5 Symbolic View Invariant (`SymViewValid`)
-- ============================================================================

/-- Exact semantic relation between a deferred rank-5 symbolic view `sv`, its ONNX spec tensor
    value `tv` in `evalSt.env`, and the underlying CoreIR SSA tensor in `envCore`. -/
@[expose] def SymViewValid (sv : OnnxSymView) (tv : TensorVal UInt16)
    (nextVid : Nat) (envCore : Env CoreQuantScalar) : Prop :=
  tv.shape = sv.shape ∧
  match sv with
  | .packedReshape baseVid baseSh s k h dh =>
    0 < s ∧ 0 < k ∧ 0 < h ∧ 0 < dh ∧
    (baseSh = [1, s, k * h * dh] ∨ baseSh = [1, 1, s, k * h * dh]) ∧
    baseVid < nextVid ∧
    (onnxShapeToDims? baseSh).isSome = true ∧
    ∃ baseTv : TensorVal UInt16,
      envCore baseVid = some (liftFp16Tensor baseTv) ∧
      baseTv.shape = onnxShapeToCoreShape baseSh ∧
      ∀ (i : Nat) (h1 : i < shapeProd tv.shape) (h2 : i < shapeProd baseTv.shape),
        tv.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩
  | .packedPermuted baseVid baseSh s k h dh _batchFirst swapSH =>
    0 < s ∧ 0 < k ∧ 0 < h ∧ 0 < dh ∧
    (baseSh = [1, s, k * h * dh] ∨ baseSh = [1, 1, s, k * h * dh]) ∧
    baseVid < nextVid ∧
    (onnxShapeToDims? baseSh).isSome = true ∧
    ∃ baseTv : TensorVal UInt16,
      envCore baseVid = some (liftFp16Tensor baseTv) ∧
      baseTv.shape = onnxShapeToCoreShape baseSh ∧
      ∀ (ki si hi di : Nat), ki < k → si < s → hi < h → di < dh →
        let outFlat := if swapSH then ((ki * h + hi) * s + si) * dh + di
                       else ((ki * s + si) * h + hi) * dh + di
        let inFlat := ((si * k + ki) * h + hi) * dh + di
        ∀ (h1 : outFlat < shapeProd tv.shape) (h2 : inFlat < shapeProd baseTv.shape),
          tv.data ⟨outFlat, h1⟩ = baseTv.data ⟨inFlat, h2⟩
  | .packedSliced baseVid baseSh s k h dh idx swapSH =>
    0 < s ∧ 0 < k ∧ 0 < h ∧ 0 < dh ∧ idx < k ∧
    (baseSh = [1, s, k * h * dh] ∨ baseSh = [1, 1, s, k * h * dh]) ∧
    baseVid < nextVid ∧
    (onnxShapeToDims? baseSh).isSome = true ∧
    ∃ baseTv : TensorVal UInt16,
      envCore baseVid = some (liftFp16Tensor baseTv) ∧
      baseTv.shape = onnxShapeToCoreShape baseSh ∧
      ∀ (si hi di : Nat), si < s → hi < h → di < dh →
        let outFlat := if swapSH then (hi * s + si) * dh + di
                       else (si * h + hi) * dh + di
        let inFlat := ((si * k + idx) * h + hi) * dh + di
        ∀ (h1 : outFlat < shapeProd tv.shape) (h2 : inFlat < shapeProd baseTv.shape),
          tv.data ⟨outFlat, h1⟩ = baseTv.data ⟨inFlat, h2⟩
  | .flatView baseVid baseSh symSh =>
    shapeProd symSh = shapeProd baseSh ∧
    symSh.all (· > 0) = true ∧
    baseVid < nextVid ∧
    (onnxShapeToDims? baseSh).isSome = true ∧
    ∃ baseTv : TensorVal UInt16,
      envCore baseVid = some (liftFp16Tensor baseTv) ∧
      baseTv.shape = onnxShapeToCoreShape baseSh ∧
      ∀ (i : Nat) (h1 : i < shapeProd tv.shape) (h2 : i < shapeProd baseTv.shape),
        tv.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩

theorem SymViewValid.mono {sv : OnnxSymView} {tv : TensorVal UInt16}
    {nextVid nextVid' : Nat} {envCore envCore' : Env CoreQuantScalar}
    (hV : SymViewValid sv tv nextVid envCore)
    (hLe : nextVid ≤ nextVid')
    (hPres : ∀ v, v < nextVid → envCore' v = envCore v) :
    SymViewValid sv tv nextVid' envCore' := by
  rcases hV with ⟨hSh, hBody⟩
  refine ⟨hSh, ?_⟩
  cases sv with
  | packedReshape baseVid baseSh s k h dh =>
    rcases hBody with ⟨hs, hk, hh, hdh, hBSh, hLt, hDims, baseTv, hC, hBTSh, hData⟩
    exact ⟨hs, hk, hh, hdh, hBSh, Nat.lt_of_lt_of_le hLt hLe, hDims, baseTv,
      (hPres baseVid hLt).trans hC, hBTSh, hData⟩
  | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
    rcases hBody with ⟨hs, hk, hh, hdh, hBSh, hLt, hDims, baseTv, hC, hBTSh, hData⟩
    exact ⟨hs, hk, hh, hdh, hBSh, Nat.lt_of_lt_of_le hLt hLe, hDims, baseTv,
      (hPres baseVid hLt).trans hC, hBTSh, hData⟩
  | packedSliced baseVid baseSh s k h dh idx swapSH =>
    rcases hBody with ⟨hs, hk, hh, hdh, hIdx, hBSh, hLt, hDims, baseTv, hC, hBTSh, hData⟩
    exact ⟨hs, hk, hh, hdh, hIdx, hBSh, Nat.lt_of_lt_of_le hLt hLe, hDims, baseTv,
      (hPres baseVid hLt).trans hC, hBTSh, hData⟩
  | flatView baseVid baseSh symSh =>
    rcases hBody with ⟨hProd, hPos, hLt, hDims, baseTv, hC, hBTSh, hData⟩
    exact ⟨hProd, hPos, Nat.lt_of_lt_of_le hLt hLe, hDims, baseTv,
      (hPres baseVid hLt).trans hC, hBTSh, hData⟩

-- ============================================================================
-- 2. Extended State Relation (`LowerStateRel`) & `AllNonNaNExt`
-- ============================================================================

/-- Exact simulation relation between `LowerState`, `OnnxEvalState`, and `envCore`. -/
structure LowerStateRel (st : LowerState) (evalSt : OnnxEvalState)
    (envCore : Env CoreQuantScalar) : Prop where
  fp16InitsEq : st.fp16Inits = evalSt.fp16Inits
  quantInitsEq : st.quantInits = evalSt.quantInits
  int64InitsEq : st.int64Inits = evalSt.int64Inits
  f32InitsEq : st.f32Inits = evalSt.f32Inits
  deqRel : DeqEnvRel st.nextVid st.deqMp evalSt.deqEnv envCore
  envDom : ∀ name,
    ((lookupLowerMap st.mp name).isSome ||
     (lookupStaticFp16 st.staticFp16 name).isSome ||
     (lookupSymView st.symViews name).isSome) =
    (onnxValEnvLookup evalSt.env name).isSome
  mpValid : ∀ name vid sh isC, lookupLowerMap st.mp name = some (vid, sh, isC) →
    vid < st.nextVid ∧
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup evalSt.env name = some tv ∧
      envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
      tv.shape = sh ∧
      (isC = false → (onnxShapeToDims? sh).isSome = true)
  freshCore : ∀ v, st.nextVid ≤ v → envCore v = none
  staticValid : ∀ name e, lookupStaticFp16 st.staticFp16 name = some e →
    onnxValEnvLookup evalSt.env name = some e.toTensorVal
  symValid : ∀ name sv, lookupSymView st.symViews name = some sv →
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup evalSt.env name = some tv ∧
      SymViewValid sv tv st.nextVid envCore ∧
      onnxFp16InitLookup st.fp16Inits name = none
  fp16InitsMatch : InitEnvMatch st.fp16Inits evalSt.env
  constSpecsMatch : InitEnvMatch st.constSpecs evalSt.env

/-- Extended non-NaN closure across all non-const activations in `st.mp` and all deferred
    symbolic views in `st.symViews`. -/
@[expose] def AllNonNaNExt (st : LowerState) (evalSt : OnnxEvalState) : Prop :=
  (∀ name vid sh, lookupLowerMap st.mp name = some (vid, sh, false) →
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup evalSt.env name = some tv ∧
      ∀ idx, isF16NaN (tv.data idx) = false) ∧
  (∀ name sv, lookupSymView st.symViews name = some sv →
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup evalSt.env name = some tv ∧
      ∀ idx, isF16NaN (tv.data idx) = false)

theorem LowerStateRel.isNameBound_eq {st : LowerState} {evalSt : OnnxEvalState}
    {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore) (name : String) :
    isNameBoundInLowerState st name = isNameBoundInState evalSt name := by
  unfold isNameBoundInLowerState isNameBoundInState
  rw [hRel.envDom name, hRel.int64InitsEq, hRel.quantInitsEq, hRel.f32InitsEq, hRel.deqRel.1 name]

theorem LowerStateRel.checkOutputsFresh_eq {st : LowerState} {evalSt : OnnxEvalState}
    {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    (seen outs : List String)
    (hFresh : checkOutputsFreshInLowerState st seen outs = .ok ()) :
    checkOutputsFreshInState evalSt seen outs = .ok () ∧
    ∀ nm ∈ outs, nm.isEmpty = false ∧ isNameBoundInState evalSt nm = false := by
  induction outs generalizing seen with
  | nil =>
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons nm rest ih =>
    unfold checkOutputsFreshInLowerState at hFresh
    by_cases hEmpty : nm.isEmpty = true
    · simp only [hEmpty, ↓reduceIte] at hFresh; cases hFresh
    · have hEmptyF : nm.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
      simp only [hEmptyF, Bool.false_eq_true, ↓reduceIte] at hFresh
      by_cases hDup : (seen.contains nm || isNameBoundInLowerState st nm) = true
      · simp only [hDup, ↓reduceIte] at hFresh; cases hFresh
      · have hDupF : (seen.contains nm || isNameBoundInLowerState st nm) = false :=
          Bool.eq_false_iff.mpr hDup
        simp only [hDupF, Bool.false_eq_true, ↓reduceIte] at hFresh
        have hDupState : (seen.contains nm || isNameBoundInState evalSt nm) = false := by
          rw [← hRel.isNameBound_eq nm]; exact hDupF
        have hNotBound : isNameBoundInState evalSt nm = false := by
          simp only [Bool.or_eq_false_iff] at hDupState; exact hDupState.2
        obtain ⟨hTailOk, hTailProp⟩ := ih (nm :: seen) hFresh
        refine ⟨?_, fun x hx => ?_⟩
        · unfold checkOutputsFreshInState
          simp only [hEmptyF, hDupState, Bool.false_eq_true, ↓reduceIte, hTailOk]
        · rcases List.mem_cons.mp hx with rfl | hMem
          · exact ⟨hEmptyF, hNotBound⟩
          · exact hTailProp x hMem

theorem checkOutputsFresh_nodup {st : LowerState} (seen outs : List String)
    (hFresh : checkOutputsFreshInLowerState st seen outs = .ok ()) :
    outs.Nodup ∧ ∀ x ∈ outs, seen.contains x = false := by
  induction outs generalizing seen with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons nm rest ih =>
    unfold checkOutputsFreshInLowerState at hFresh
    by_cases hEmpty : nm.isEmpty = true
    · simp only [hEmpty, ↓reduceIte] at hFresh; cases hFresh
    · have hEmptyF : nm.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
      simp only [hEmptyF, Bool.false_eq_true, ↓reduceIte] at hFresh
      by_cases hDup : (seen.contains nm || isNameBoundInLowerState st nm) = true
      · simp only [hDup, ↓reduceIte] at hFresh; cases hFresh
      · have hDupF : (seen.contains nm || isNameBoundInLowerState st nm) = false :=
          Bool.eq_false_iff.mpr hDup
        simp only [hDupF, Bool.false_eq_true, ↓reduceIte] at hFresh
        have hNotSeen : seen.contains nm = false := by
          simp only [Bool.or_eq_false_iff] at hDupF; exact hDupF.1
        obtain ⟨hNd, hRestNotSeen⟩ := ih (nm :: seen) hFresh
        refine ⟨List.nodup_cons.mpr ⟨?_, hNd⟩, fun x hx => ?_⟩
        · intro hMem
          have hC := hRestNotSeen nm hMem
          simp at hC
        · rcases List.mem_cons.mp hx with rfl | hMem
          · exact hNotSeen
          · have hC := hRestNotSeen x hMem
            simp only [List.contains_cons, Bool.or_eq_false_iff] at hC
            exact hC.2

theorem isNameBoundInState_false_parts {evalSt : OnnxEvalState} {nm : String}
    (h : isNameBoundInState evalSt nm = false) :
    onnxValEnvLookup evalSt.env nm = none ∧
    onnxInt64EnvLookup evalSt.int64Inits nm = none ∧
    onnxQuantInitLookup evalSt.quantInits nm = none ∧
    onnxF32EnvLookup evalSt.f32Inits nm = none ∧
    onnxDeqWeightLookup evalSt.deqEnv nm = none := by
  unfold isNameBoundInState at h
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem LowerStateRel.lookupShape_eq {st : LowerState} {evalSt : OnnxEvalState}
    {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore) (name : String) :
    lookupShapeInLowerState st name = lookupShapeInState evalSt name := by
  unfold lookupShapeInLowerState lookupShapeInState
  cases hMp : lookupLowerMap st.mp name with
  | some p =>
    rcases p with ⟨vid, sh, isC⟩
    obtain ⟨_, tv, hOnnx, _, hTvSh, _⟩ := hRel.mpValid name vid sh isC hMp
    simp only [hOnnx, hTvSh]
  | none =>
    cases hSt : lookupStaticFp16 st.staticFp16 name with
    | some e =>
      have hOnnx := hRel.staticValid name e hSt
      simp only [hOnnx, OnnxStaticFp16Entry.toTensorVal]
    | none =>
      cases hSv : lookupSymView st.symViews name with
      | some sv =>
        obtain ⟨tv, hOnnx, hValid, _⟩ := hRel.symValid name sv hSv
        simp only [hOnnx, hValid.1]
      | none =>
        have hEnvNone : onnxValEnvLookup evalSt.env name = none := by
          have hDom := hRel.envDom name
          simp only [hMp, hSt, hSv, Option.isSome_none, Bool.or_false] at hDom
          exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hDom.symm)
        rw [hEnvNone, hRel.int64InitsEq, hRel.quantInitsEq, hRel.f32InitsEq]
        cases onnxInt64EnvLookup evalSt.int64Inits name with
        | some _ => rfl
        | none =>
          cases onnxQuantInitLookup evalSt.quantInits name with
          | some _ => rfl
          | none =>
            cases onnxF32EnvLookup evalSt.f32Inits name with
            | some _ => rfl
            | none =>
              cases hD : lookupDeqLowerMap st.deqMp name with
              | some d =>
                obtain ⟨_, hDeqOnnx, _⟩ := hRel.deqRel.2 name d hD
                simp [hDeqOnnx]
              | none =>
                have hDeqNone : onnxDeqWeightLookup evalSt.deqEnv name = none := by
                  have hDom := hRel.deqRel.1 name
                  simp only [hD, Option.isSome_none] at hDom
                  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hDom.symm)
                simp [hDeqNone]

theorem initEnvMatch_append {l1 l2 : List OnnxInitSpec} {env : OnnxValEnv}
    (h1 : InitEnvMatch l1 env) (h2 : InitEnvMatch l2 env) :
    InitEnvMatch (l1 ++ l2) env := by
  intro name spec hLu
  rw [lookupOnnxInitSpec_append] at hLu
  cases hA : lookupOnnxInitSpec l1 name with
  | some s1 =>
    rw [hA] at hLu; cases hLu
    exact h1 name spec hA
  | none =>
    rw [hA] at hLu
    exact h2 name spec hLu

theorem LowerStateRel.lookupStaticFp16TensorVal_eq {st : LowerState} {evalSt : OnnxEvalState}
    {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore) {name : String} {tv : TensorVal UInt16}
    (hLu : lookupStaticFp16TensorVal? st name = some tv) :
    onnxValEnvLookup evalSt.env name = some tv := by
  unfold lookupStaticFp16TensorVal? at hLu
  cases hSt : lookupStaticFp16 st.staticFp16 name with
  | some e =>
    rw [hSt] at hLu; cases hLu
    exact hRel.staticValid name e hSt
  | none =>
    rw [hSt] at hLu
    cases hMp : lookupLowerMap st.mp name with
    | none => rw [hMp] at hLu; cases hLu
    | some p =>
      rcases p with ⟨vid, sh, isC⟩
      rw [hMp] at hLu
      cases isC with
      | false => cases hLu
      | true =>
        dsimp only at hLu
        cases hSp : lookupOnnxInitSpec (st.constSpecs ++ st.fp16Inits) name with
        | none => rw [hSp] at hLu; cases hLu
        | some spec =>
          rw [hSp] at hLu; cases hLu
          exact initEnvMatch_append hRel.constSpecsMatch hRel.fp16InitsMatch name spec hSp

theorem LowerStateRel.to_lowerEnvRel_restricted {st : LowerState} {evalSt : OnnxEvalState}
    {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore) :
    LowerEnvRel st.nextVid st.mp (restrictOnnxValEnv st.mp evalSt.env) envCore := by
  refine ⟨fun name => ?_, fun name vid sh isC hLu => ?_, hRel.freshCore⟩
  · cases hMp : lookupLowerMap st.mp name with
    | none =>
      rw [onnxValEnvLookup_restrictOnnxValEnv]; simp [hMp]
    | some p =>
      rcases p with ⟨vid, sh, isC⟩
      obtain ⟨_, tv, hOnnx, _, _, _⟩ := hRel.mpValid name vid sh isC hMp
      rw [onnxValEnvLookup_restrictOnnxValEnv]; simp [hMp, hOnnx]
  · obtain ⟨hLt, tv, hOnnx, hCore, hSh, hDims⟩ := hRel.mpValid name vid sh isC hLu
    refine ⟨hLt, tv, ?_, hCore, hSh, hDims⟩
    rw [onnxValEnvLookup_restrictOnnxValEnv]; simp [hLu, hOnnx]

theorem initEnvMatch_filter_restricted {mp : OnnxLowerMap} {inits : List OnnxInitSpec}
    {env : OnnxValEnv}
    (hInit : InitEnvMatch inits env) :
    InitEnvMatch (filterInitSpecsInMp mp inits) (restrictOnnxValEnv mp env) := by
  intro name spec hLu
  unfold filterInitSpecsInMp at hLu
  rw [lookupOnnxInitSpec_filter_name inits (fun nm => (lookupLowerMap mp nm).isSome) name] at hLu
  cases hInMp : (lookupLowerMap mp name).isSome with
  | false => simp [hInMp] at hLu
  | true =>
    simp only [hInMp, ↓reduceIte] at hLu
    rw [onnxValEnvLookup_restrictOnnxValEnv, hInMp]; simp [hInit name spec hLu]

theorem AllNonNaNExt.to_restricted {st : LowerState} {evalSt : OnnxEvalState}
    (hNN : AllNonNaNExt st evalSt) :
    AllNonNaN st.mp (restrictOnnxValEnv st.mp evalSt.env) := by
  intro name vid sh isC hLu hNotC
  subst hNotC
  obtain ⟨tv, hOnnx, hTvNN⟩ := hNN.1 name vid sh hLu
  refine ⟨tv, ?_, hTvNN⟩
  rw [onnxValEnvLookup_restrictOnnxValEnv]; simp [hLu, hOnnx]

theorem initEnvMatch_cons_fresh {inits : List OnnxInitSpec} {env : OnnxValEnv}
    {outName : String} {tv : TensorVal UInt16}
    (hInit : InitEnvMatch inits env)
    (hFresh : onnxValEnvLookup env outName = none) :
    InitEnvMatch inits ((outName, tv) :: env) := by
  intro nm sp hLu
  have hOld := hInit nm sp hLu
  have hNe : (outName == nm) = false := by
    by_cases hEq : outName = nm
    · subst hEq; rw [hFresh] at hOld; cases hOld
    · exact beq_false_of_ne hEq
  simpa [onnxValEnvLookup, hNe] using hOld

theorem initEnvMatch_maybeRegisterFp16Init {outName : String} {sh : List Nat}
    {words : Array UInt16} {inits : List OnnxInitSpec} {env : OnnxValEnv}
    {tv : TensorVal UInt16}
    (hInit : InitEnvMatch inits env)
    (hFresh : onnxValEnvLookup env outName = none)
    (hTvSh : tv.shape = sh)
    (hTvData : ∀ (idx : Fin (shapeProd tv.shape)),
      tv.data idx = words.getD idx.val 0x0000) :
    InitEnvMatch (maybeRegisterFp16Init outName sh words inits) ((outName, tv) :: env) := by
  unfold maybeRegisterFp16Init
  split
  · split
    · dsimp only; split
      · intro nm sp hLu
        unfold lookupOnnxInitSpec at hLu
        by_cases hEq : outName = nm
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
          subst hLu
          simp only [onnxValEnvLookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
          apply tensorVal_ext_u16 hTvSh
          intro i h1 h2
          rw [hTvData ⟨i, h1⟩, f16BytesToWords_f16WordsToBytes]
        · have hNe : (outName == nm) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
          exact initEnvMatch_cons_fresh hInit hFresh nm sp hLu
      · exact initEnvMatch_cons_fresh hInit hFresh
    · exact initEnvMatch_cons_fresh hInit hFresh
  · exact initEnvMatch_cons_fresh hInit hFresh

theorem onnxFp16InitLookup_maybeRegister_ne {outName nm : String} {sh : List Nat}
    {words : Array UInt16} {inits : List OnnxInitSpec}
    (hNe : outName ≠ nm) :
    onnxFp16InitLookup (maybeRegisterFp16Init outName sh words inits) nm =
      onnxFp16InitLookup inits nm := by
  unfold maybeRegisterFp16Init
  split
  · split
    · dsimp only; split
      · simp [onnxFp16InitLookup, beq_false_of_ne hNe]
      · rfl
    · rfl
  · rfl

end Vane.Proofs.E2E
