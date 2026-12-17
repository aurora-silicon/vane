module

public import Vane.Proofs.E2E.SimExtendedBase
public import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface

public section

/-!
# Extended ONNX → CoreIR Simulation Helpers (`Vane.Proofs.E2E.SimExtendedHelpers`)

Defines the extended simulation invariant `LowerStateRel`, rank-5 symbolic view invariant
`SymViewValid`, extended non-NaN closure `AllNonNaNExt`, lazy static-constant materialization
simulation (`materializeStaticToMp_sim`, `materializeStaticListToMp_sim`), and emitter
simulation lemmas (`emitExpand4D_sim`, `emitGatherAxis4D_sim`, `emitPackedRank5Collapse4D_sim`,
`emitPatchifyPackStages_sim`).
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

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

-- ============================================================================
-- 3. Lazy Static-Constant Materialization Simulation
-- ============================================================================

theorem materializeStaticToMp_sim
    {st st' : LowerState} {nds : List (IRNode CoreOp)}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar} {name : String}
    (hMat : materializeStaticToMp st name = (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    ∃ envCore' : Env CoreQuantScalar,
      st.nextVid ≤ st'.nextVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      (∀ v, v < st.nextVid → envCore' v = envCore v) ∧
      LowerStateRel st' evalSt envCore' ∧
      (AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt) := by
  have hNoop : st' = st ∧ nds = [] →
      ∃ envCore' : Env CoreQuantScalar,
        st.nextVid ≤ st'.nextVid ∧
        (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
        (∀ v, v < st.nextVid → envCore' v = envCore v) ∧
        LowerStateRel st' evalSt envCore' ∧
        (AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt) := by
    rintro ⟨rfl, rfl⟩
    exact ⟨envCore, Nat.le_refl _, (fun _ h => by cases h), rfl, (fun _ _ => rfl), hRel, id⟩
  unfold materializeStaticToMp at hMat
  cases hMp : lookupLowerMap st.mp name with
  | some _ => rw [hMp] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
  | none =>
    rw [hMp] at hMat
    cases hSt : lookupStaticFp16 st.staticFp16 name with
    | none => rw [hSt] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
    | some e =>
      rw [hSt] at hMat
      by_cases hRk : e.shape.length ≤ 4
      · simp only [hRk, ↓reduceIte] at hMat
        by_cases hPos : e.shape.all (· > 0) = true
        · simp only [hPos, ↓reduceDIte] at hMat
          by_cases hSz : (f16WordsToBytes e.words).size = 2 * shapeProd e.shape
          · simp only [hSz, ↓reduceDIte] at hMat
            cases hMat
            let bytes := f16WordsToBytes e.words
            let tv : TensorVal UInt16 := {
              shape := e.shape
              data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
            }
            have hTvEq : tv = e.toTensorVal := by
              apply tensorVal_ext_u16 (show tv.shape = e.toTensorVal.shape from rfl)
              intro i h1 h2
              dsimp only [tv, bytes, OnnxStaticFp16Entry.toTensorVal]
              rw [f16BytesToWords_f16WordsToBytes]
            have hOnnx : onnxValEnvLookup evalSt.env name = some e.toTensorVal :=
              hRel.staticValid name e hSt
            have hEvalNd := evalCoreConstNode_sim envCore s!"init_{name}" bytes e.shape st.nextVid hPos hSz
            refine ⟨Env.set envCore st.nextVid (liftFp16Tensor tv), Nat.le_succ _, ?_, ?_, ?_, ?_, ?_⟩
            · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
            · unfold evalNodes; dsimp only [bytes] at hEvalNd; rw [hEvalNd]; rfl
            · intro v hv; exact Env.set_ne envCore _ _ v (Nat.ne_of_lt hv)
            · refine {
                fp16InitsEq := hRel.fp16InitsEq
                quantInitsEq := hRel.quantInitsEq
                int64InitsEq := hRel.int64InitsEq
                f32InitsEq := hRel.f32InitsEq
                deqRel := hRel.deqRel.mono (Nat.le_succ _) (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                envDom := fun nm => by
                  by_cases hEq : name = nm
                  · subst hEq
                    simp only [lookupLowerMap, beq_self_eq_true, ↓reduceIte, Option.isSome_some,
                      Bool.true_or, hOnnx]
                  · have hNe : (name == nm) = false := beq_false_of_ne hEq
                    simpa [lookupLowerMap, hNe] using hRel.envDom nm
                mpValid := fun nm vid sh isC hLu => by
                  unfold lookupLowerMap at hLu
                  by_cases hEq : name = nm
                  · subst hEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
                    rcases hLu with ⟨rfl, rfl, rfl⟩
                    refine ⟨Nat.lt_succ_self _, e.toTensorVal, hOnnx, ?_, rfl, fun h => by cases h⟩
                    simp only [↓reduceIte, Env.set_eq, hTvEq]
                  · have hNe : (name == nm) = false := beq_false_of_ne hEq
                    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
                    obtain ⟨hLt, tv0, hO0, hC0, hSh0, hD0⟩ := hRel.mpValid nm vid sh isC hLu
                    exact ⟨Nat.lt_succ_of_lt hLt, tv0, hO0,
                      (Env.set_ne _ _ _ vid (Nat.ne_of_lt hLt)).trans hC0, hSh0, hD0⟩
                freshCore := fun v hv => by
                  dsimp only at hv
                  rw [Env.set_ne envCore st.nextVid _ v (by omega)]
                  exact hRel.freshCore v (by omega)
                staticValid := hRel.staticValid
                symValid := fun nm sv hSv => by
                  obtain ⟨tv0, hO0, hV0, hNoInit⟩ := hRel.symValid nm sv hSv
                  exact ⟨tv0, hO0, hV0.mono (Nat.le_succ _) (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv)), hNoInit⟩
                fp16InitsMatch := hRel.fp16InitsMatch
                constSpecsMatch := fun nm sp hSp => by
                  unfold lookupOnnxInitSpec at hSp
                  by_cases hEq : name = nm
                  · subst hEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSp
                    subst hSp
                    rw [hOnnx]; congr 1
                    exact hTvEq.symm
                  · have hNe : (name == nm) = false := beq_false_of_ne hEq
                    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSp
                    exact hRel.constSpecsMatch nm sp hSp
              }
            · intro hNN
              refine ⟨fun nm vid sh hLu => ?_, hNN.2⟩
              unfold lookupLowerMap at hLu
              by_cases hEq : name = nm
              · subst hEq; simp at hLu
              · have hNe : (name == nm) = false := beq_false_of_ne hEq
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
                exact hNN.1 nm vid sh hLu
          · simp only [hSz, ↓reduceDIte] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
        · simp only [hPos] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
      · simp only [hRk, ↓reduceIte] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩

theorem materializeStaticListToMp_sim
    {st st' : LowerState} {nds : List (IRNode CoreOp)}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar} {names : List String}
    (hMat : materializeStaticListToMp st names = (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    ∃ envCore' : Env CoreQuantScalar,
      st.nextVid ≤ st'.nextVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      (∀ v, v < st.nextVid → envCore' v = envCore v) ∧
      LowerStateRel st' evalSt envCore' ∧
      (AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt) := by
  induction names generalizing st st' nds envCore with
  | nil =>
    cases hMat
    exact ⟨envCore, Nat.le_refl _, (fun _ h => by cases h), rfl, (fun _ _ => rfl), hRel, id⟩
  | cons nm rest ih =>
    unfold materializeStaticListToMp at hMat
    cases h1 : materializeStaticToMp st nm with
    | mk st1 nds1 =>
      cases h2 : materializeStaticListToMp st1 rest with
      | mk st2 nds2 =>
        simp only [h1, h2] at hMat; cases hMat
        obtain ⟨env1, hLe1, hNoL1, hEv1, hPr1, hRel1, hNN1⟩ := materializeStaticToMp_sim h1 hRel
        obtain ⟨env2, hLe2, hNoL2, hEv2, hPr2, hRel2, hNN2⟩ := ih h2 hRel1
        refine ⟨env2, Nat.le_trans hLe1 hLe2, ?_, ?_, ?_, hRel2, fun hNN => hNN2 (hNN1 hNN)⟩
        · intro nd hMem a
          rcases List.mem_append.mp hMem with hm1 | hm2
          · exact hNoL1 nd hm1 a
          · exact hNoL2 nd hm2 a
        · rw [evalNodes_append, hEv1, Option.bind_some, hEv2]
        · intro v hv
          rw [hPr2 v (Nat.lt_of_lt_of_le hv hLe1), hPr1 v hv]

-- ============================================================================
-- 4. 4D Coordinate Arithmetic Helpers for Expand / Gather / Rank-5 Collapse
-- ============================================================================

private theorem flatIndex_4d_eq' (c a b ci ai bi : Nat) :
    flatIndex [1, c, a, b] [0, ci, ai, bi] = ci * (a * b) + ai * b + bi := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  omega

private theorem flatIndex_4d_lt' {c a b ci ai bi : Nat}
    (hc : ci < c) (ha : ai < a) (hb : bi < b) :
    flatIndex [1, c, a, b] [0, ci, ai, bi] < shapeProd [1, c, a, b] := by
  rw [flatIndex_4d_eq']
  simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  have h1 : ai * b + bi < a * b := by
    have hMul : (ai + 1) * b ≤ a * b := Nat.mul_le_mul_right b ha
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have h2 : (ci + 1) * (a * b) ≤ c * (a * b) := Nat.mul_le_mul_right (a * b) hc
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem unflatten_4d_coords' {c a b i : Nat}
    (_hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hi : i < shapeProd [1, c, a, b]) :
    let ci := i / (a * b)
    let ai := (i % (a * b)) / b
    let bi := i % b
    ci < c ∧ ai < a ∧ bi < b ∧
    unflatten [1, c, a, b] i = [0, ci, ai, bi] ∧
    flatIndex [1, c, a, b] [0, ci, ai, bi] = i := by
  intro ci ai bi
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hi' : i < c * (a * b) := by simpa [shapeProd] using hi
  have hCi : ci < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hModAb : i % (a * b) < a * b := Nat.mod_lt i hab
  have hAi : ai < a := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hModAb (Nat.mul_comm a b))
  have hBi : bi < b := Nat.mod_lt i hb
  have hModB : (i % (a * b)) % b = i % b := Nat.mod_mul_left_mod i a b
  have hUnf : unflatten [1, c, a, b] i = [0, ci, ai, bi] := by
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
      Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', hModB, ci, ai, bi]
  have hFlat : flatIndex [1, c, a, b] [0, ci, ai, bi] = i := by
    rw [flatIndex_4d_eq']
    have hDm1 := Nat.div_add_mod i (a * b)
    have hDm2 := Nat.div_add_mod (i % (a * b)) b
    rw [hModB] at hDm2
    have hC1 := Nat.mul_comm ci (a * b)
    have hC2 := Nat.mul_comm ai b
    dsimp only [ci, ai, bi] at hC1 hC2 ⊢
    omega
  exact ⟨hCi, hAi, hBi, hUnf, hFlat⟩

private theorem unflatten_flatIndex_4d' {c a b ci ai bi : Nat}
    (hc : ci < c) (ha : ai < a) (hb : bi < b) :
    unflatten [1, c, a, b] (flatIndex [1, c, a, b] [0, ci, ai, bi]) = [0, ci, ai, bi] := by
  have hLt := flatIndex_4d_lt' hc ha hb
  obtain ⟨_, _, _, hUnf, _⟩ :=
    unflatten_4d_coords' (by omega) (by omega) (by omega) hLt
  rw [hUnf]
  have hFl := flatIndex_4d_eq' c a b ci ai bi
  have hab : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have hSub : ai * b + bi < a * b := by
    have hMul : (ai + 1) * b ≤ a * b := Nat.mul_le_mul_right b ha
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have hDiv1 : (ci * (a * b) + ai * b + bi) / (a * b) = ci := by
    rw [Nat.add_assoc, Nat.mul_comm ci (a * b), Nat.mul_add_div hab, Nat.div_eq_of_lt hSub, Nat.add_zero]
  have hMod1 : (ci * (a * b) + ai * b + bi) % (a * b) = ai * b + bi := by
    rw [Nat.add_assoc, Nat.mul_comm ci (a * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hSub]
  have hDiv2 : (ai * b + bi) / b = ai := by
    rw [Nat.mul_comm ai b, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hb, Nat.add_zero]
  have hMod2 : (ci * (a * b) + ai * b + bi) % b = bi := by
    have hMulB : ci * (a * b) + ai * b + bi = b * (ci * a + ai) + bi := by
      have h1 : ci * (a * b) = (ci * a) * b := (Nat.mul_assoc ci a b).symm
      rw [h1, ← Nat.add_mul, Nat.mul_comm]
    rw [hMulB, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  rw [hFl, hDiv1, hMod1, hDiv2, hMod2]

private theorem lookupAll_replicate {Val : Type} (env : Env Val) (vid : ValueId) (v : TensorVal Val)
    (hEv : env vid = some v) (n : Nat) :
    lookupAll env (List.replicate n vid) = some (List.replicate n v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, lookupAll, hEv, ih]

private theorem concatLookup_replicate_unit (ax : Nat) (t : TensorVal UInt16)
    (hDim1 : t.shape.getD ax 0 = 1) :
    ∀ (n coord : Nat), coord < n →
      concatLookup ax (List.replicate n t) coord = some (t, 0)
  | 0, _, h => by cases h
  | k + 1, 0, _ => by
    simp only [List.replicate_succ, concatLookup, hDim1, Nat.zero_lt_one, ↓reduceIte]
  | k + 1, c + 1, h => by
    simp only [List.replicate_succ, concatLookup, hDim1]
    have hNotLt : ¬ (c + 1 < 1) := by omega
    simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
    exact concatLookup_replicate_unit ax t hDim1 k c (by omega)

private theorem foldl_add_const {α : Type} (c : Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc _ => acc + c) init = init + l.length * c
  | [], init => by simp
  | _ :: rest, init => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_add_const c rest (init + c)]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem evalConcat_replicate_4d_axis2 {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, 1, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 2 (List.replicate h t) = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h2⟩ := by
  have hRepCons : List.replicate h t = t :: List.replicate (h - 1) t := by
    cases h with | zero => omega | succ k => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hw]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hw]
  have hCompat : (List.replicate h t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 2 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 = h := by
    have hEq : (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 =
        (List.replicate h t).foldl (fun acc _ => acc + 1) 0 := by
      clear hRepCons hT0Pos hN0Pos hCompat
      suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 2 0) init =
          (List.replicate n t).foldl (fun acc _ => acc + 1) init from this h 0
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh]; exact ih _
    rw [hEq, foldl_add_const]; simp
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) = [1, c, h, w] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 2 0 = 1 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]
  dsimp only
  have hNotGe : decide (2 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 4 := by rw [hSh]; rfl
  rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
  rw [hUnf]
  have hGet2 : ([0, ci, hi, wi] : List Nat).getD 2 0 = hi := rfl
  rw [hGet2, concatLookup_replicate_unit 2 t hDim1 h hi hHi]
  dsimp only
  have hInCoords : ((List.range t.shape.length).map fun i =>
      if i == 2 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, ci, 0, wi] := by
    rw [hRkEq]; rfl
  rw [hInCoords]
  have hIdxEq : flatIndex t.shape [0, ci, 0, wi] = flatIndex [1, c, 1, w] [0, ci, 0, wi] := by rw [hSh]
  simp only [hIdxEq, h2, ↓reduceDIte]

private theorem evalConcat_replicate_4d_axis1 {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, 1, h, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 1 (List.replicate c t) = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, 1, h, w] [0, 0, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, 1, h, w] [0, 0, hi, wi], h2⟩ := by
  have hRepCons : List.replicate c t = t :: List.replicate (c - 1) t := by
    cases c with | zero => omega | succ k => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hh, hw]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hh, hw]
  have hCompat : (List.replicate c t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 1 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0 = c := by
    have hEq : (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0 =
        (List.replicate c t).foldl (fun acc _ => acc + 1) 0 := by
      clear hRepCons hT0Pos hN0Pos hCompat
      suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 1 0) init =
          (List.replicate n t).foldl (fun acc _ => acc + 1) init from this c 0
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh]; exact ih _
    rw [hEq, foldl_add_const]; simp
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) = [1, c, h, w] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 1 0 = 1 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]
  dsimp only
  have hNotGe : decide (1 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 4 := by rw [hSh]; rfl
  rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
  rw [hUnf]
  have hGet1 : ([0, ci, hi, wi] : List Nat).getD 1 0 = ci := rfl
  rw [hGet1, concatLookup_replicate_unit 1 t hDim1 c ci hCi]
  dsimp only
  have hInCoords : ((List.range t.shape.length).map fun i =>
      if i == 1 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, 0, hi, wi] := by
    rw [hRkEq]; rfl
  rw [hInCoords]
  have hIdxEq : flatIndex t.shape [0, 0, hi, wi] = flatIndex [1, 1, h, w] [0, 0, hi, wi] := by rw [hSh]
  simp only [hIdxEq, h2, ↓reduceDIte]

private theorem evalNode_concat_replicate_4d
    (envCore : Env CoreQuantScalar) (nm : String) (ax n : Nat) (inVid outVid : ValueId)
    (outSh : List Nat) (t y : TensorVal UInt16)
    (hCore : envCore inVid = some (liftFp16Tensor t))
    (hCat : evalConcat ax (List.replicate n t) = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCore {
      name := nm, op := .concat ax, inputs := Array.replicate n inVid,
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCore outVid (liftFp16Tensor y)) := by
  apply evalSingleOutputNode_sem onnxCoreQuantSem envCore _
    (List.replicate n (liftFp16Tensor t)) outVid _ y rfl
  · simp only [Array.toList_replicate]; exact lookupAll_replicate envCore inVid _ hCore n
  · simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
    rw [← List.map_replicate, evalConcat_liftFp16Tensor hCat]
    rfl
  · simpa using hYSh

-- ============================================================================
-- 5. `emitExpand4D_sim`
-- ============================================================================

private theorem evalTranspose_0132_4d_h {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, w, h] ∧
      ∀ (ci wi hi : Nat), ci < c → wi < w → hi < h →
        ∀ (h1 : flatIndex [1, c, w, h] [0, ci, wi, hi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, w, h] [0, ci, wi, hi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by
    rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 1, 3, 2] = [1, c, w, h] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun ci wi hi hCi hWi hHi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 1, 3, 2]) (flatIndex [1, c, w, h] [0, ci, wi, hi])).getD
          ((invPerm #[0, 1, 3, 2]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hCi hWi hHi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem emitExpand4D_sim
    {baseName : String} {inVid outVid nextVid nv1 c0 h0 w0 c1 h1 w1 : Nat}
    {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitExpand4D baseName inVid c0 h0 w0 c1 h1 w1 nextVid = (nv1, outVid, nds))
    (hc0 : 0 < c0) (hh0 : 0 < h0) (hw0 : 0 < w0)
    (hc1 : 0 < c1) (hh1 : 0 < h1) (hw1 : 0 < w1)
    (hBcastC : c0 = c1 ∨ c0 = 1) (hBcastH : h0 = h1 ∨ h0 = 1) (hBcastW : w0 = w1 ∨ w0 = 1)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c0, h0, w0]) :
    ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      envCore' outVid = some (liftFp16Tensor y) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      y.shape = [1, c1, h1, w1] ∧
      ∀ (ci hi wi : Nat), ci < c1 → hi < h1 → wi < w1 →
        let ci0 := if c0 = 1 then 0 else ci
        let hi0 := if h0 = 1 then 0 else hi
        let wi0 := if w0 = 1 then 0 else wi
        ∀ (h1' : flatIndex [1, c1, h1, w1] [0, ci, hi, wi] < shapeProd y.shape)
          (h2' : flatIndex [1, c0, h0, w0] [0, ci0, hi0, wi0] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c1, h1, w1] [0, ci, hi, wi], h1'⟩ =
            tv.data ⟨flatIndex [1, c0, h0, w0] [0, ci0, hi0, wi0], h2'⟩ := by
  unfold emitExpand4D at hEmit
  -- Step 1: expand W
  have hStep1 :
      ∃ (nv1' v1 : Nat) (nds1 : List (IRNode CoreOp)) (t1 : TensorVal UInt16) (env1 : Env CoreQuantScalar),
        (if w0 == w1 then (nextVid, inVid, [])
         else if h0 == 1 then
           let catVid := nextVid
           let catNd : IRNode CoreOp := {
             name := s!"{baseName}_ewcat", op := .concat 2,
             inputs := Array.replicate w1 inVid,
             outputs := #[(catVid, { shape := #[1, c0, w1, 1], dtype := .fp16 })]
           }
           let (nvT, vT, trNds) := emitChunkedTransposeHW s!"{baseName}_ewtr" catVid c0 w1 1 (nextVid + 1)
           (nvT, vT, catNd :: trNds)
         else
           let (nvT1, vT1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_ewt1" inVid c0 h0 1 nextVid
           let catVid := nvT1
           let catNd : IRNode CoreOp := {
             name := s!"{baseName}_ewcat", op := .concat 2,
             inputs := Array.replicate w1 vT1,
             outputs := #[(catVid, { shape := #[1, c0, w1, h0], dtype := .fp16 })]
           }
           let (nvT2, vT2, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_ewt2" catVid c0 w1 h0 (nvT1 + 1)
           (nvT2, vT2, tr1Nds ++ [catNd] ++ tr2Nds)) = (nv1', v1, nds1) ∧
        nextVid ≤ nv1' ∧ v1 < nv1' ∧
        (∀ nd ∈ nds1, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds1 = some env1 ∧
        env1 v1 = some (liftFp16Tensor t1) ∧
        (∀ v, v < nextVid → env1 v = envCore v) ∧
        (∀ v, nv1' ≤ v → env1 v = envCore v) ∧
        t1.shape = [1, c0, h0, w1] ∧
        ∀ (ci hi wi : Nat), ci < c0 → hi < h0 → wi < w1 →
          let wi0 := if w0 = 1 then 0 else wi
          ∀ (hA : flatIndex [1, c0, h0, w1] [0, ci, hi, wi] < shapeProd t1.shape)
            (hB : flatIndex [1, c0, h0, w0] [0, ci, hi, wi0] < shapeProd tv.shape),
            t1.data ⟨flatIndex [1, c0, h0, w1] [0, ci, hi, wi], hA⟩ =
              tv.data ⟨flatIndex [1, c0, h0, w0] [0, ci, hi, wi0], hB⟩ := by
    by_cases hWeq : w0 = w1
    · subst hWeq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨nextVid, inVid, [], tv, envCore, rfl, Nat.le_refl _, hVidLt,
        (fun _ h => by cases h), rfl, hCore, (fun _ _ => rfl), (fun _ _ => rfl), hTvSh, ?_⟩
      intro ci hi wi _ _ hWi hA hB
      by_cases hw1 : w0 = 1
      · subst hw1; have hWi0 : wi = 0 := by omega
        subst hWi0; simp
      · simp [hw1]
    · have hW01 : w0 = 1 := hBcastW.resolve_left hWeq
      subst hW01
      have hWne : (1 == w1) = false := beq_false_of_ne hWeq
      simp only [hWne, Bool.false_eq_true, ↓reduceIte]
      by_cases hH1 : h0 = 1
      · subst hH1
        simp only [beq_self_eq_true, ↓reduceIte]
        obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis2 hc0 hw1 Nat.zero_lt_one tv hTvSh
        obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0132_4d_h hc0 hw1 Nat.zero_lt_one tCat hCatSh
        cases hEmT : emitChunkedTransposeHW s!"{baseName}_ewtr" nextVid c0 w1 1 (nextVid + 1) with
        | mk nvT pT =>
          rcases pT with ⟨vT, trNds⟩
          have hCatNd := evalNode_concat_replicate_4d envCore s!"{baseName}_ewcat" 2 w1 inVid nextVid
            [1, c0, w1, 1] tv tCat hCore hCatEv hCatSh
          obtain ⟨envMid, rfl, hGe, hNoLT, hEvT, hLoT, hHiT⟩ :=
            emitChunkedTransposeHW_sim hEmT hc0 hw1 Nat.zero_lt_one (Nat.lt_succ_self nextVid)
              (Env.set_eq envCore nextVid _) hCatSh hTrEv
          refine ⟨vT + 1, vT, _, tTr, Env.set envMid vT (liftFp16Tensor tTr), rfl, by omega, Nat.lt_succ_self _, ?_, ?_, ?_, ?_, ?_, hTrSh, ?_⟩
          · intro nd hMem a
            rcases List.mem_cons.mp hMem with rfl | hm
            · intro h; cases h
            · exact hNoLT nd hm a
          · simp only [evalNodes, hCatNd, hEvT]
          · exact Env.set_eq _ _ _
          · intro v hv
            rw [Env.set_ne envMid vT _ v (by omega), hLoT v (by omega), Env.set_ne envCore nextVid _ v (by omega)]
          · intro v hv
            rw [Env.set_ne envMid vT _ v (by omega), hHiT v (by omega), Env.set_ne envCore nextVid _ v (by omega)]
          · intro ci hi wi hCi hHi hWi hA hB
            have hHi0 : hi = 0 := by omega
            subst hHi0
            have hCatLt : flatIndex [1, c0, w1, 1] [0, ci, wi, 0] < shapeProd tCat.shape :=
              hCatSh ▸ flatIndex_4d_lt' hCi hWi Nat.zero_lt_one
            rw [hTrData ci 0 wi hCi Nat.zero_lt_one hWi hA hCatLt,
                hCatData ci wi 0 hCi hWi Nat.zero_lt_one hCatLt hB]
      · have hHne : (h0 == 1) = false := beq_false_of_ne hH1
        simp only [hHne, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨tT1, hT1Ev, hT1Sh, hT1Data⟩ := evalTranspose_0132_4d_h hc0 hh0 Nat.zero_lt_one tv hTvSh
        obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis2 hc0 hw1 hh0 tT1 hT1Sh
        obtain ⟨tT2, hT2Ev, hT2Sh, hT2Data⟩ := evalTranspose_0132_4d_h hc0 hw1 hh0 tCat hCatSh
        cases hEm1 : emitChunkedTransposeHW s!"{baseName}_ewt1" inVid c0 h0 1 nextVid with
        | mk nvT1 p1 =>
          rcases p1 with ⟨vT1, tr1Nds⟩
          cases hEm2 : emitChunkedTransposeHW s!"{baseName}_ewt2" nvT1 c0 w1 h0 (nvT1 + 1) with
          | mk nvT2 p2 =>
            rcases p2 with ⟨vT2, tr2Nds⟩
            obtain ⟨envMid1, rfl, hGe1, hNoL1, hEv1, hLo1, hHi1⟩ :=
              emitChunkedTransposeHW_sim hEm1 hc0 hh0 Nat.zero_lt_one hVidLt hCore hTvSh hT1Ev
            let envAfter1 := Env.set envMid1 vT1 (liftFp16Tensor tT1)
            have hCatNd := evalNode_concat_replicate_4d envAfter1 s!"{baseName}_ewcat" 2 w1 vT1 (vT1 + 1)
              [1, c0, w1, h0] tT1 tCat (Env.set_eq _ _ _) hCatEv hCatSh
            let envAfterCat := Env.set envAfter1 (vT1 + 1) (liftFp16Tensor tCat)
            obtain ⟨envMid2, rfl, hGe2, hNoL2, hEv2, hLo2, hHi2⟩ :=
              emitChunkedTransposeHW_sim hEm2 hc0 hw1 hh0 (Nat.lt_succ_self (vT1 + 1))
                (Env.set_eq envAfter1 (vT1 + 1) _) hCatSh hT2Ev
            refine ⟨vT2 + 1, vT2, _, tT2, Env.set envMid2 vT2 (liftFp16Tensor tT2), rfl, by omega, Nat.lt_succ_self _, ?_, ?_, ?_, ?_, ?_, hT2Sh, ?_⟩
            · intro nd hMem a
              rcases List.mem_append.mp hMem with hm12 | hm3
              · rcases List.mem_append.mp hm12 with hm1 | hm2
                · exact hNoL1 nd hm1 a
                · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
              · exact hNoL2 nd hm3 a
            · rw [List.append_assoc, evalNodes_append, hEv1, Option.bind_some]
              simp only [List.singleton_append, evalNodes]
              dsimp only [envAfter1] at hCatNd; rw [hCatNd]; exact hEv2
            · exact Env.set_eq _ _ _
            · intro v hv
              rw [Env.set_ne envMid2 vT2 _ v (by omega), hLo2 v (by omega),
                  Env.set_ne envAfter1 (vT1 + 1) _ v (by omega)]
              dsimp only [envAfter1]
              rw [Env.set_ne envMid1 vT1 _ v (by omega), hLo1 v hv]
            · intro v hv
              rw [Env.set_ne envMid2 vT2 _ v (by omega), hHi2 v (by omega),
                  Env.set_ne envAfter1 (vT1 + 1) _ v (by omega)]
              dsimp only [envAfter1]
              rw [Env.set_ne envMid1 vT1 _ v (by omega), hHi1 v (by omega)]
            · intro ci hi wi hCi hHi hWi hA hB
              have hCatLt : flatIndex [1, c0, w1, h0] [0, ci, wi, hi] < shapeProd tCat.shape :=
                hCatSh ▸ flatIndex_4d_lt' hCi hWi hHi
              have hT1Lt : flatIndex [1, c0, 1, h0] [0, ci, 0, hi] < shapeProd tT1.shape :=
                hT1Sh ▸ flatIndex_4d_lt' hCi Nat.zero_lt_one hHi
              rw [hT2Data ci hi wi hCi hHi hWi hA hCatLt,
                  hCatData ci wi hi hCi hWi hHi hCatLt hT1Lt,
                  hT1Data ci 0 hi hCi Nat.zero_lt_one hHi hT1Lt hB]
  obtain ⟨nv1', v1, nds1, t1, env1, hS1Eq, hLe1, hV1Lt, hNoL1, hEv1, hCore1, hLo1, hHi1, hT1Sh, hT1Data⟩ := hStep1
  rw [hS1Eq] at hEmit; dsimp only at hEmit
  -- Step 2: expand H
  have hStep2 :
      ∃ (nv2' v2 : Nat) (nds2 : List (IRNode CoreOp)) (t2 : TensorVal UInt16) (env2 : Env CoreQuantScalar),
        (if h0 == h1 then (nv1', v1, [])
         else
           let catVid := nv1'
           let catNd : IRNode CoreOp := {
             name := s!"{baseName}_ehcat", op := .concat 2,
             inputs := Array.replicate h1 v1,
             outputs := #[(catVid, { shape := #[1, c0, h1, w1], dtype := .fp16 })]
           }
           (nv1' + 1, catVid, [catNd])) = (nv2', v2, nds2) ∧
        nv1' ≤ nv2' ∧ v2 < nv2' ∧
        (∀ nd ∈ nds2, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem env1 nds2 = some env2 ∧
        env2 v2 = some (liftFp16Tensor t2) ∧
        (∀ v, v < nv1' → env2 v = env1 v) ∧
        (∀ v, nv2' ≤ v → env2 v = env1 v) ∧
        t2.shape = [1, c0, h1, w1] ∧
        ∀ (ci hi wi : Nat), ci < c0 → hi < h1 → wi < w1 →
          let hi0 := if h0 = 1 then 0 else hi
          let wi0 := if w0 = 1 then 0 else wi
          ∀ (hA : flatIndex [1, c0, h1, w1] [0, ci, hi, wi] < shapeProd t2.shape)
            (hB : flatIndex [1, c0, h0, w0] [0, ci, hi0, wi0] < shapeProd tv.shape),
            t2.data ⟨flatIndex [1, c0, h1, w1] [0, ci, hi, wi], hA⟩ =
              tv.data ⟨flatIndex [1, c0, h0, w0] [0, ci, hi0, wi0], hB⟩ := by
    by_cases hHeq : h0 = h1
    · subst hHeq
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨nv1', v1, [], t1, env1, rfl, Nat.le_refl _, hV1Lt,
        (fun _ h => by cases h), rfl, hCore1, (fun _ _ => rfl), (fun _ _ => rfl), hT1Sh, ?_⟩
      intro ci hi wi hCi hHi hWi hA hB
      by_cases hh1 : h0 = 1
      · subst hh1
        have hHi0 : hi = 0 := by omega
        subst hHi0
        exact hT1Data ci 0 wi hCi Nat.zero_lt_one hWi hA hB
      · simp only [hh1, ↓reduceIte] at hB ⊢
        exact hT1Data ci hi wi hCi hHi hWi hA hB
    · have hH01 : h0 = 1 := hBcastH.resolve_left hHeq
      subst hH01
      have hHne : (1 == h1) = false := beq_false_of_ne hHeq
      simp only [hHne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis2 hc0 hh1 hw1 t1 hT1Sh
      have hCatNd := evalNode_concat_replicate_4d env1 s!"{baseName}_ehcat" 2 h1 v1 nv1'
        [1, c0, h1, w1] t1 tCat hCore1 hCatEv hCatSh
      refine ⟨nv1' + 1, nv1', _, tCat, Env.set env1 nv1' (liftFp16Tensor tCat), rfl,
        Nat.le_succ _, Nat.lt_succ_self _, ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hCatSh, ?_⟩
      · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
      · simp only [evalNodes, hCatNd]
      · intro v hv; exact Env.set_ne env1 nv1' _ v (Nat.ne_of_lt hv)
      · intro v hv; exact Env.set_ne env1 nv1' _ v (by omega)
      · intro ci hi wi hCi hHi hWi hA hB
        have hT1Lt : flatIndex [1, c0, 1, w1] [0, ci, 0, wi] < shapeProd t1.shape :=
          hT1Sh ▸ flatIndex_4d_lt' hCi Nat.zero_lt_one hWi
        rw [hCatData ci hi wi hCi hHi hWi hA hT1Lt, hT1Data ci 0 wi hCi Nat.zero_lt_one hWi hT1Lt hB]
  obtain ⟨nv2', v2, nds2, t2, env2, hS2Eq, hLe2, hV2Lt, hNoL2, hEv2, hCore2, hLo2, hHi2, hT2Sh, hT2Data⟩ := hStep2
  rw [hS2Eq] at hEmit; dsimp only at hEmit
  -- Step 3: expand C
  by_cases hCeq : c0 = c1
  · subst hCeq
    simp only [beq_self_eq_true, ↓reduceIte, List.append_nil] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    refine ⟨t2, env2, Nat.le_trans hLe1 hLe2, hV2Lt, ?_, ?_, hCore2, ?_, ?_, hT2Sh, ?_⟩
    · intro nd hMem a; rcases List.mem_append.mp hMem with hm1 | hm2
      · exact hNoL1 nd hm1 a
      · exact hNoL2 nd hm2 a
    · rw [evalNodes_append, hEv1, Option.bind_some, hEv2]
    · intro v hv; rw [hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv]
    · intro v hv; rw [hHi2 v hv, hHi1 v (Nat.le_trans hLe2 hv)]
    · intro ci hi wi hCi hHi hWi ci0 hi0 wi0 hA hB
      dsimp only [ci0, hi0, wi0] at hB ⊢
      by_cases hc1' : c0 = 1
      · subst hc1'
        have hCi0 : ci = 0 := by omega
        subst hCi0
        exact hT2Data 0 hi wi Nat.zero_lt_one hHi hWi hA hB
      · simp only [hc1', ↓reduceIte] at hB ⊢
        exact hT2Data ci hi wi hCi hHi hWi hA hB
  · have hC01 : c0 = 1 := hBcastC.resolve_left hCeq
    subst hC01
    have hCne : (1 == c1) = false := beq_false_of_ne hCeq
    simp only [hCne, Bool.false_eq_true, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ := evalConcat_replicate_4d_axis1 hc1 hh1 hw1 t2 hT2Sh
    have hCatNd := evalNode_concat_replicate_4d env2 s!"{baseName}_eccat" 1 c1 v2 nv2'
      [1, c1, h1, w1] t2 tCat hCore2 hCatEv hCatSh
    refine ⟨tCat, Env.set env2 nv2' (liftFp16Tensor tCat), by omega, Nat.lt_succ_self _,
      ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hCatSh, ?_⟩
    · intro nd hMem a
      rcases List.mem_append.mp hMem with hm12 | hm3
      · rcases List.mem_append.mp hm12 with hm1 | hm2
        · exact hNoL1 nd hm1 a
        · exact hNoL2 nd hm2 a
      · rcases List.mem_singleton.mp hm3 with rfl; intro h; cases h
    · rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2, Option.bind_some]
      simp only [evalNodes, hCatNd]
    · intro v hv
      rw [Env.set_ne env2 nv2' _ v (by omega), hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv]
    · intro v hv
      rw [Env.set_ne env2 nv2' _ v (by omega), hHi2 v (by omega), hHi1 v (by omega)]
    · intro ci hi wi hCi hHi hWi ci0 hi0 wi0 hA hB
      dsimp only [ci0, hi0, wi0] at hB ⊢
      simp only [↓reduceIte] at hB ⊢
      have hT2Lt : flatIndex [1, 1, h1, w1] [0, 0, hi, wi] < shapeProd t2.shape :=
        hT2Sh ▸ flatIndex_4d_lt' Nat.zero_lt_one hHi hWi
      rw [hCatData ci hi wi hCi hHi hWi hA hT2Lt, hT2Data 0 hi wi Nat.zero_lt_one hHi hWi hT2Lt hB]

-- ============================================================================
-- 6. `emitGatherSlices4D_sim` & `emitGatherAxis4D_sim`
-- ============================================================================

theorem contiguousRun?_props :
    ∀ (idxs : List Nat) (s len : Nat),
      contiguousRun? idxs = some (s, len) →
      len = idxs.length ∧ 0 < len ∧ ∀ (j : Nat), j < idxs.length → idxs.getD j 0 = s + j := by
  have hAux : ∀ (exp : Nat) (l : List Nat),
      isContiguousRunAux exp l = true →
      ∀ j, j < l.length → l.getD j 0 = exp + j := by
    intro exp l; induction l generalizing exp with
    | nil => intro _ _ hj; cases hj
    | cons x rest ih =>
      intro h j hj
      unfold isContiguousRunAux at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hRest⟩
      cases j with
      | zero => simp
      | succ j' =>
        have h' := ih (x + 1) hRest j' (by simpa using hj)
        rw [List.getD_cons_succ, h']; omega
  intro idxs s len h
  cases idxs with
  | nil => simp [contiguousRun?] at h
  | cons x rest =>
    unfold contiguousRun? at h
    cases hOk : isContiguousRunAux (x + 1) rest with
    | false => simp [hOk] at h
    | true =>
      simp only [hOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, Nat.zero_lt_succ _, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        have h' := hAux (x + 1) rest hOk j' (by simpa using hj)
        rw [List.getD_cons_succ, h']; omega

private theorem evalSlice_4d_axis {c h w ax s len : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax = 1 ∨ ax = 2 ∨ ax = 3)
    (hLen : 0 < len)
    (hLe : s + len ≤ ([1, c, h, w] : List Nat).getD ax 0)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    let beg := (Array.replicate 4 0).set! ax s
    let en := ([1, c, h, w] : List Nat).toArray.set! ax (s + len)
    let outSh := ([1, c, h, w] : List Nat).set ax len
    ∃ y : TensorVal UInt16,
      evalSlice beg en #[1, 1, 1, 1] t = some y ∧
      y.shape = outSh ∧
      ∀ (ci hi wi : Nat),
        ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
        let ciIn := if ax = 1 then s + ci else ci
        let hiIn := if ax = 2 then s + hi else hi
        let wiIn := if ax = 3 then s + wi else wi
        ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] < shapeProd t.shape),
          y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn], h2⟩ := by
  have hDimEq : sliceAxisDim s (s + len) 1 = len := by
    unfold sliceAxisDim
    have hF : (1 == 0 || decide (s + len ≤ s)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hDimFull : ∀ d, 0 < d → sliceAxisDim 0 d 1 = d := by
    intro d hd; unfold sliceAxisDim
    have hF : (1 == 0 || decide (d ≤ 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  rcases hAx with rfl | rfl | rfl
  · -- ax = 1
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hLe
    have hBegEq : (Array.replicate 4 0).set! 1 s = #[0, s, 0, 0] := rfl
    have hEnEq : ([1, c, h, w] : List Nat).toArray.set! 1 (s + len) = #[1, s + len, h, w] := rfl
    have hOShEq : ([1, c, h, w] : List Nat).set 1 len = [1, len, h, w] := rfl
    rw [hBegEq, hEnEq, hOShEq]
    have hVal : validSliceParams t.shape #[0, s, 0, 0] #[1, s + len, h, w] #[1, 1, 1, 1] = true := by
      rw [hSh]; unfold validSliceParams
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero, List.getD_cons_succ,
        true_and, and_true,
        show (#[0, s, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 1 0 = s from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 1 0 = s + len from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩,
        ⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    have hSlSh : sliceShape t.shape #[0, s, 0, 0] #[1, s + len, h, w] #[1, 1, 1, 1] = [1, len, h, w] := by
      rw [hSh]; unfold sliceShape
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, s, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 1 0 = s from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, s, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 1 0 = s + len from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, s + len, h, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
        hDimEq, hDimFull 1 Nat.zero_lt_one, hDimFull h hh, hDimFull w hw]
    dsimp only; unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
    refine ⟨_, rfl, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi
    simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3)] at h2 ⊢
    dsimp only at h1 h2 ⊢
    have hInIdx : flatIndex t.shape ((List.range t.shape.length).map fun i =>
        #[0, s, 0, 0].getD i 0 +
          (unflatten (sliceShape t.shape #[0, s, 0, 0] #[1, s + len, h, w] #[1, 1, 1, 1])
            (flatIndex [1, len, h, w] [0, ci, hi, wi])).getD i 0 * #[1, 1, 1, 1].getD i 0) =
        flatIndex [1, c, h, w] [0, s + ci, hi, wi] := by
      rw [hSlSh, unflatten_flatIndex_4d' hCi hHi hWi, hSh]
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp
    simp only [hInIdx, h2, ↓reduceDIte]
  · -- ax = 2
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hLe
    have hBegEq : (Array.replicate 4 0).set! 2 s = #[0, 0, s, 0] := rfl
    have hEnEq : ([1, c, h, w] : List Nat).toArray.set! 2 (s + len) = #[1, c, s + len, w] := rfl
    have hOShEq : ([1, c, h, w] : List Nat).set 2 len = [1, c, len, w] := rfl
    rw [hBegEq, hEnEq, hOShEq]
    have hVal : validSliceParams t.shape #[0, 0, s, 0] #[1, c, s + len, w] #[1, 1, 1, 1] = true := by
      rw [hSh]; unfold validSliceParams
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero, List.getD_cons_succ,
        true_and, and_true,
        show (#[0, 0, s, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 2 0 = s from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 2 0 = s + len from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩,
        ⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    have hSlSh : sliceShape t.shape #[0, 0, s, 0] #[1, c, s + len, w] #[1, 1, 1, 1] = [1, c, len, w] := by
      rw [hSh]; unfold sliceShape
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 0, s, 0] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 2 0 = s from rfl,
        show (#[0, 0, s, 0] : Array Nat).getD 3 0 = 0 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 2 0 = s + len from rfl,
        show (#[1, c, s + len, w] : Array Nat).getD 3 0 = w from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
        hDimEq, hDimFull 1 Nat.zero_lt_one, hDimFull c hc, hDimFull w hw]
    dsimp only; unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
    refine ⟨_, rfl, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi
    simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3)] at h2 ⊢
    dsimp only at h1 h2 ⊢
    have hInIdx : flatIndex t.shape ((List.range t.shape.length).map fun i =>
        #[0, 0, s, 0].getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, s, 0] #[1, c, s + len, w] #[1, 1, 1, 1])
            (flatIndex [1, c, len, w] [0, ci, hi, wi])).getD i 0 * #[1, 1, 1, 1].getD i 0) =
        flatIndex [1, c, h, w] [0, ci, s + hi, wi] := by
      rw [hSlSh, unflatten_flatIndex_4d' hCi hHi hWi, hSh]
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp
    simp only [hInIdx, h2, ↓reduceDIte]
  · -- ax = 3
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hLe
    have hBegEq : (Array.replicate 4 0).set! 3 s = #[0, 0, 0, s] := rfl
    have hEnEq : ([1, c, h, w] : List Nat).toArray.set! 3 (s + len) = #[1, c, h, s + len] := rfl
    have hOShEq : ([1, c, h, w] : List Nat).set 3 len = [1, c, h, len] := rfl
    rw [hBegEq, hEnEq, hOShEq]
    have hVal : validSliceParams t.shape #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1] = true := by
      rw [hSh]; unfold validSliceParams
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero, List.getD_cons_succ,
        true_and, and_true,
        show (#[0, 0, 0, s] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 3 0 = s from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 3 0 = s + len from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩,
        ⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩
    have hSlSh : sliceShape t.shape #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1] = [1, c, h, len] := by
      rw [hSh]; unfold sliceShape
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil,
        show (#[0, 0, 0, s] : Array Nat).getD 0 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 1 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 2 0 = 0 from rfl,
        show (#[0, 0, 0, s] : Array Nat).getD 3 0 = s from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 1 0 = c from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 2 0 = h from rfl,
        show (#[1, c, h, s + len] : Array Nat).getD 3 0 = s + len from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
        show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
        hDimEq, hDimFull 1 Nat.zero_lt_one, hDimFull c hc, hDimFull h hh]
    dsimp only; unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
    refine ⟨_, rfl, hSlSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi
    simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1), ite_eq_right (by decide : (3 : Nat) ≠ 2)] at h2 ⊢
    dsimp only at h1 h2 ⊢
    have hInIdx : flatIndex t.shape ((List.range t.shape.length).map fun i =>
        #[0, 0, 0, s].getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1])
            (flatIndex [1, c, h, len] [0, ci, hi, wi])).getD i 0 * #[1, 1, 1, 1].getD i 0) =
        flatIndex [1, c, h, w] [0, ci, hi, s + wi] := by
      rw [hSlSh, unflatten_flatIndex_4d' hCi hHi hWi, hSh]
      rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
      simp
    simp only [hInIdx, h2, ↓reduceDIte]

private theorem evalNode_slice_4d
    (envCore : Env CoreQuantScalar) (nm : String) (beg en : Array Nat)
    (inVid outVid : ValueId) (outSh : List Nat) (t y : TensorVal UInt16)
    (hCore : envCore inVid = some (liftFp16Tensor t))
    (hSl : evalSlice beg en #[1, 1, 1, 1] t = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCore {
      name := nm, op := .slice beg en #[1, 1, 1, 1], inputs := #[inVid],
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCore outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor t] outVid _ y rfl
    (by simp [lookupAll, hCore])
    (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
          evalSlice_liftFp16Tensor beg en #[1, 1, 1, 1] t y hSl])
    (by simpa using hYSh)

private theorem concatLookup_unit_list {ax : Nat} :
    ∀ (ts : List (TensorVal UInt16)) (j : Nat),
      (∀ t ∈ ts, t.shape.getD ax 0 = 1) →
      j < ts.length →
      ∃ t, ts[j]? = some t ∧ concatLookup ax ts j = some (t, 0)
  | [], _, _, hj => by cases hj
  | t :: rest, 0, hAll, _ => by
    exact ⟨t, rfl, by simp only [concatLookup, hAll t List.mem_cons_self, Nat.zero_lt_one, ↓reduceIte]⟩
  | t :: rest, j + 1, hAll, hj => by
    obtain ⟨t', hGet, hLu⟩ :=
      concatLookup_unit_list rest j (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) (by simpa using hj)
    refine ⟨t', hGet, ?_⟩
    simp only [concatLookup, hAll t List.mem_cons_self]
    have hNotLt : ¬ (j + 1 < 1) := by omega
    simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
    exact hLu

private theorem foldl_add_unit_list (ax : Nat) :
    ∀ (ts : List (TensorVal UInt16)) (init : Nat),
      (∀ t ∈ ts, t.shape.getD ax 0 = 1) →
      ts.foldl (fun acc t => acc + t.shape.getD ax 0) init = init + ts.length
  | [], init, _ => by simp
  | t :: rest, init, hAll => by
    simp only [List.foldl_cons, List.length_cons, hAll t List.mem_cons_self]
    rw [foldl_add_unit_list ax rest (init + 1) (fun x hx => hAll x (List.mem_cons_of_mem _ hx))]
    omega

private theorem emitGatherSlices4D_sim
    {baseName : String} {inVid nextVid nv1 c h w ax : Nat}
    {idxs : List Nat} {slVids : List ValueId} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitGatherSlices4D baseName inVid [1, c, h, w] ax idxs nextVid = (nv1, slVids, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax = 1 ∨ ax = 2)
    (hBounds : ∀ sel ∈ idxs, sel < ([1, c, h, w] : List Nat).getD ax 0)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (ts : List (TensorVal UInt16)) (envCore' : Env CoreQuantScalar) (hTLen : ts.length = idxs.length),
      nv1 = nextVid + idxs.length ∧
      slVids.length = idxs.length ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      lookupAll envCore' slVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      ∀ (j : Nat) (hj : j < idxs.length),
        let t := ts[j]'(hTLen ▸ hj)
        let sel := idxs[j]'hj
        t.shape = ([1, c, h, w] : List Nat).set ax 1 ∧
        ∀ (ci hi wi : Nat),
          ci < t.shape.getD 1 0 → hi < t.shape.getD 2 0 → wi < t.shape.getD 3 0 →
          let ciIn := if ax = 1 then sel else ci
          let hiIn := if ax = 2 then sel else hi
          ∀ (h1 : flatIndex t.shape [0, ci, hi, wi] < shapeProd t.shape)
            (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wi] < shapeProd tv.shape),
            t.data ⟨flatIndex t.shape [0, ci, hi, wi], h1⟩ =
              tv.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wi], h2⟩ := by
  induction idxs generalizing nextVid nv1 slVids nds envCore with
  | nil =>
    cases hEmit
    exact ⟨[], envCore, rfl, by simp, rfl, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun _ hj => by cases hj)⟩
  | cons sel rest ih =>
    unfold emitGatherSlices4D at hEmit
    cases hRec : emitGatherSlices4D baseName inVid [1, c, h, w] ax rest (nextVid + 1) with
    | mk nvR pR =>
      rcases pR with ⟨vidsR, ndsR⟩
      rw [hRec] at hEmit; cases hEmit
      have hSelLt : sel < ([1, c, h, w] : List Nat).getD ax 0 := hBounds sel List.mem_cons_self
      have hAx3 : ax = 1 ∨ ax = 2 ∨ ax = 3 := hAx.elim Or.inl (fun h => Or.inr (Or.inl h))
      obtain ⟨t0, hSl0, hT0Sh, hT0Data⟩ :=
        evalSlice_4d_axis hc hh hw hAx3 Nat.zero_lt_one (Nat.succ_le_of_lt hSelLt) tv hTvSh
      have hNd0 := evalNode_slice_4d envCore s!"{baseName}_gsl_{nextVid}"
        ((Array.replicate 4 0).set! ax sel) (([1, c, h, w] : List Nat).toArray.set! ax (sel + 1))
        inVid nextVid (([1, c, h, w] : List Nat).set ax 1) tv t0 hCore hSl0 hT0Sh
      let env1 := Env.set envCore nextVid (liftFp16Tensor t0)
      have hCore1 : env1 inVid = some (liftFp16Tensor tv) := by
        dsimp only [env1]; rw [Env.set_ne envCore nextVid _ inVid (Nat.ne_of_lt hVidLt)]; exact hCore
      obtain ⟨tsR, env2, hTLen, hNvR, hVLen, hNoLR, hEvR, hLuR, hLoR, hHiR, hAtR⟩ :=
        ih hRec (fun s hs => hBounds s (List.mem_cons_of_mem _ hs)) (Nat.lt_succ_of_lt hVidLt) hCore1
      refine ⟨t0 :: tsR, env2, by simp [hTLen], by simp [hNvR]; omega, by simp [hVLen],
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro nd hMem a; rcases List.mem_cons.mp hMem with rfl | hm
        · intro h; cases h
        · exact hNoLR nd hm a
      · unfold evalNodes; rw [hNd0]; exact hEvR
      · simp only [lookupAll, List.map_cons, hLoR nextVid (Nat.lt_succ_self _), env1, Env.set_eq, hLuR]
      · intro v hv
        rw [hLoR v (Nat.lt_succ_of_lt hv)]; dsimp only [env1]
        rw [Env.set_ne envCore nextVid _ v (Nat.ne_of_lt hv)]
      · intro v hv
        rw [hHiR v (by omega)]; dsimp only [env1]
        rw [Env.set_ne envCore nextVid _ v (by omega)]
      · intro j hj
        cases j with
        | zero =>
          refine ⟨hT0Sh, fun ci hi wi hCi hHi hWi => ?_⟩
          intro ciIn hiIn h1 h2
          dsimp only [ciIn, hiIn] at h2 ⊢
          simp only [List.getElem_cons_zero] at hCi hHi hWi h1 h2 ⊢
          have hCi' : ci < ([1, c, h, w].set ax 1).getD 1 0 := by rw [← hT0Sh]; exact hCi
          have hHi' : hi < ([1, c, h, w].set ax 1).getD 2 0 := by rw [← hT0Sh]; exact hHi
          have hWi' : wi < ([1, c, h, w].set ax 1).getD 3 0 := by rw [← hT0Sh]; exact hWi
          have h1' : flatIndex ([1, c, h, w].set ax 1) [0, ci, hi, wi] < shapeProd t0.shape := by
            rw [← hT0Sh]; exact h1
          have hEqIdx : (⟨flatIndex t0.shape [0, ci, hi, wi], h1⟩ : Fin (shapeProd t0.shape)) =
              ⟨flatIndex ([1, c, h, w].set ax 1) [0, ci, hi, wi], h1'⟩ := by
            apply Fin.ext; dsimp only; rw [hT0Sh]
          rw [hEqIdx]
          have hStep := hT0Data ci hi wi hCi' hHi' hWi' h1'
          rcases hAx with rfl | rfl
          · have hCi0 : ci = 0 := by simp at hCi'; omega
            subst hCi0; exact hStep h2
          · have hHi0 : hi = 0 := by simp at hHi'; omega
            subst hHi0; exact hStep h2
        | succ j' =>
          exact hAtR j' (by simpa using hj)

private theorem evalConcat_4d_unit_slices {c h w ax : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax = 1 ∨ ax = 2)
    {ts : List (TensorVal UInt16)} (hNe : ts ≠ [])
    (hShAll : ∀ t ∈ ts, t.shape = ([1, c, h, w] : List Nat).set ax 1) :
    let outSh := ([1, c, h, w] : List Nat).set ax ts.length
    ∃ y : TensorVal UInt16,
      evalConcat ax ts = some y ∧
      y.shape = outSh ∧
      ∀ (ci hi wi : Nat),
        ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
        let j := if ax = 1 then ci else hi
        ∀ (hj : j < ts.length),
          let t := ts[j]'hj
          let ciIn := if ax = 1 then 0 else ci
          let hiIn := if ax = 2 then 0 else hi
          ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape [0, ciIn, hiIn, wi] < shapeProd t.shape),
            y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape [0, ciIn, hiIn, wi], h2⟩ := by
  cases hTs : ts with
  | nil => exact absurd hTs hNe
  | cons t0 rest =>
    subst hTs
    have hT0Sh := hShAll t0 List.mem_cons_self
    have hDim1 : ∀ t ∈ (t0 :: rest), t.shape.getD ax 0 = 1 := by
      intro t ht; rw [hShAll t ht]; rcases hAx with rfl | rfl <;> rfl
    have hT0Pos : t0.shape.all (· > 0) = true := by
      rw [hT0Sh]; rcases hAx with rfl | rfl <;> simp [hc, hh, hw]
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; rcases hAx with rfl | rfl <;> simp [shapeProd, hc, hh, hw]
    have hCompat : (t0 :: rest).all (fun x =>
        x.shape.length == t0.shape.length &&
        x.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == ax || x.shape.getD i 0 == t0.shape.getD i 0) = true := by
      simp only [List.all_eq_true]
      intro t ht; rw [hShAll t ht, hT0Sh]
      have hTPos : (([1, c, h, w] : List Nat).set ax 1).all (· > 0) = true := by
        rcases hAx with rfl | rfl <;> simp [hc, hh, hw]
      simp only [beq_self_eq_true, hTPos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
    have hSum : (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 = (t0 :: rest).length := by
      simpa using foldl_add_unit_list ax (t0 :: rest) 0 hDim1
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
        else t0.shape.getD i 0) = ([1, c, h, w] : List Nat).set ax (t0 :: rest).length := by
      rw [hSum, hT0Sh]; rcases hAx with rfl | rfl <;> rfl
    have hNotGe : decide (ax ≥ t0.shape.length) = false := by
      rw [hT0Sh]; rcases hAx with rfl | rfl <;> rfl
    have hRkEq : t0.shape.length = 4 := by rw [hT0Sh]; rcases hAx with rfl | rfl <;> rfl
    unfold evalConcat
    simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi hj h1 h2 => ?_⟩
    rcases hAx with rfl | rfl
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
      simp only [↓reduceIte, ite_eq_right (by decide : (1 : Nat) ≠ 2)] at hj h2 ⊢
      have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
          if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
          else t0.shape.getD i 0) (flatIndex ([1, c, h, w].set 1 (t0 :: rest).length) [0, ci, hi, wi]) = [0, ci, hi, wi] := by
        rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
      rw [hUnf]
      obtain ⟨src, hSrcGet, hCLu⟩ := concatLookup_unit_list (t0 :: rest) ci hDim1 hj
      have hSrcEq : src = (t0 :: rest)[ci]'hj := Option.some.inj (hSrcGet.symm.trans (List.getElem?_eq_getElem hj))
      subst hSrcEq
      rw [show ([0, ci, hi, wi] : List Nat).getD 1 0 = ci from rfl, hCLu]
      dsimp only
      have hInC : ((List.range t0.shape.length).map fun i =>
          if i == 1 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, 0, hi, wi] := by
        rw [hRkEq]; rfl
      simp only [hInC, h2, ↓reduceDIte]; rfl
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
      simp only [↓reduceIte, ite_eq_right (by decide : (2 : Nat) ≠ 1)] at hj h2 ⊢
      have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
          if i == 2 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
          else t0.shape.getD i 0) (flatIndex ([1, c, h, w].set 2 (t0 :: rest).length) [0, ci, hi, wi]) = [0, ci, hi, wi] := by
        rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
      rw [hUnf]
      obtain ⟨src, hSrcGet, hCLu⟩ := concatLookup_unit_list (t0 :: rest) hi hDim1 hj
      have hSrcEq : src = (t0 :: rest)[hi]'hj := Option.some.inj (hSrcGet.symm.trans (List.getElem?_eq_getElem hj))
      subst hSrcEq
      rw [show ([0, ci, hi, wi] : List Nat).getD 2 0 = hi from rfl, hCLu]
      dsimp only
      have hInC : ((List.range t0.shape.length).map fun i =>
          if i == 2 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, ci, 0, wi] := by
        rw [hRkEq]; rfl
      simp only [hInC, h2, ↓reduceDIte]; rfl

theorem emitGatherAxis4D_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w ax4 : Nat}
    {idxs : List Nat} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitGatherAxis4D baseName inVid c h w ax4 idxs nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hAx : ax4 < 4)
    (hNe : idxs ≠ [])
    (hAx0Len : ax4 = 0 → idxs.length = 1)
    (hBounds : ∀ sel ∈ idxs, sel < ([1, c, h, w] : List Nat).getD ax4 0)
    (hVidLt : inVid < nextVid)
    (hCore : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    let outSh := ([1, c, h, w] : List Nat).set ax4 idxs.length
    ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      envCore' outVid = some (liftFp16Tensor y) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      y.shape = outSh ∧
      ∀ (ci hi wi : Nat),
        ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
        let ciIn := if ax4 = 1 then idxs.getD ci 0 else ci
        let hiIn := if ax4 = 2 then idxs.getD hi 0 else hi
        let wiIn := if ax4 = 3 then idxs.getD wi 0 else wi
        ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] < shapeProd tv.shape),
          y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn], h2⟩ := by
  have hKPos : 0 < idxs.length := by
    cases idxs with
    | nil => exact absurd rfl hNe
    | cons _ _ => exact Nat.zero_lt_succ _
  unfold emitGatherAxis4D at hEmit
  by_cases hAx0 : ax4 = 0
  · subst hAx0
    simp only [beq_self_eq_true, ↓reduceIte] at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hL1 := hAx0Len rfl
    refine ⟨tv, envCore, Nat.le_refl _, hVidLt, (fun _ h => by cases h), rfl, hCore,
      (fun _ _ => rfl), (fun _ _ => rfl), (by rw [hTvSh, hL1]; rfl), ?_⟩
    intro ci hi wi _ _ _ ciIn hiIn wiIn h1 h2
    dsimp only [ciIn, hiIn, wiIn] at h2 ⊢
    simp only [hL1]; rfl
  · have hAx0F : (ax4 == 0) = false := beq_false_of_ne hAx0
    simp only [hAx0F, Bool.false_eq_true, ↓reduceIte] at hEmit
    by_cases hAx3 : ax4 = 3
    · subst hAx3
      simp only [beq_self_eq_true, ↓reduceIte] at hEmit
      cases hRun : contiguousRun? idxs with
      | some p =>
        rcases p with ⟨s, len⟩
        rw [hRun] at hEmit
        obtain ⟨rfl, hLenPos, hRunAt⟩ := contiguousRun?_props idxs s len hRun
        have hEndLe : s + idxs.length ≤ w := by
          have hLast : idxs.getD (idxs.length - 1) 0 = s + (idxs.length - 1) := hRunAt (idxs.length - 1) (by omega)
          have hMem : idxs[idxs.length - 1]'(by omega) ∈ idxs := List.getElem_mem _
          have hLtW : idxs[idxs.length - 1]'(by omega) < w := by
            simpa using hBounds _ hMem
          have hEq : idxs.getD (idxs.length - 1) 0 = idxs[idxs.length - 1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idxs.length - 1 < idxs.length)]
          omega
        by_cases hAl : s % 32 = 0
        · simp only [hAl, beq_self_eq_true, ↓reduceIte] at hEmit
          rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
          obtain ⟨y, hSl, hYSh, hYData⟩ :=
            evalSlice_4d_axis hc hh hw (Or.inr (Or.inr rfl)) hLenPos hEndLe tv hTvSh
          have hNd := evalNode_slice_4d envCore s!"{baseName}_gwsl" #[0, 0, 0, s] #[1, c, h, s + idxs.length]
            inVid nextVid [1, c, h, idxs.length] tv y hCore hSl hYSh
          refine ⟨y, Env.set envCore nextVid (liftFp16Tensor y), Nat.le_succ _, Nat.lt_succ_self _,
            ?_, by simp [evalNodes, hNd], Env.set_eq _ _ _,
            (fun v hv => Env.set_ne envCore nextVid _ v (Nat.ne_of_lt hv)),
            (fun v hv => Env.set_ne envCore nextVid _ v (by omega)), hYSh, ?_⟩
          · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
          · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
            dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
            simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1), ite_eq_right (by decide : (3 : Nat) ≠ 2), ↓reduceIte] at h2 ⊢
            have hAt := hRunAt wi hWi
            have h2' : flatIndex [1, c, h, w] [0, ci, hi, s + wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
            have hEqIn : (⟨flatIndex [1, c, h, w] [0, ci, hi, idxs.getD wi 0], h2⟩ : Fin (shapeProd tv.shape)) =
                ⟨flatIndex [1, c, h, w] [0, ci, hi, s + wi], h2'⟩ := by
              apply Fin.ext; dsimp only; rw [hAt]
            rw [hEqIn]
            exact hYData ci hi wi hCi hHi hWi h1 h2'
        · have hAlF : (s % 32 == 0) = false := beq_false_of_ne hAl
          simp only [hAlF, Bool.false_eq_true, ↓reduceIte] at hEmit
          cases hEm1 : emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid with
          | mk nv1' p1 =>
            rcases p1 with ⟨vTr, tr1Nds⟩
            cases hEm2 : emitChunkedTransposeHW s!"{baseName}_gwt2" nv1' c idxs.length h (nv1' + 1) with
            | mk nv2' p2 =>
              rcases p2 with ⟨outV, tr2Nds⟩
              rw [hEm1, hEm2] at hEmit; cases hEmit
              obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0132_4d_h hc hh hw tv hTvSh
              obtain ⟨tSl, hSlEv, hSlSh, hSlData⟩ :=
                evalSlice_4d_axis hc hw hh (Or.inr (Or.inl rfl)) hLenPos hEndLe tTr hTrSh
              obtain ⟨tOut, hOutEv, hOutSh, hOutData⟩ := evalTranspose_0132_4d_h hc hLenPos hh tSl hSlSh
              obtain ⟨envMid1, rfl, hGe1, hNoL1, hEv1, hLo1, hHi1⟩ :=
                emitChunkedTransposeHW_sim hEm1 hc hh hw hVidLt hCore hTvSh hTrEv
              let envAfter1 := Env.set envMid1 vTr (liftFp16Tensor tTr)
              have hSlNd := evalNode_slice_4d envAfter1 s!"{baseName}_gwsl" #[0, 0, s, 0] #[1, c, s + idxs.length, h]
                vTr (vTr + 1) [1, c, idxs.length, h] tTr tSl (Env.set_eq _ _ _) hSlEv hSlSh
              let envAfterSl := Env.set envAfter1 (vTr + 1) (liftFp16Tensor tSl)
              obtain ⟨envMid2, rfl, hGe2, hNoL2, hEv2, hLo2, hHi2⟩ :=
                emitChunkedTransposeHW_sim hEm2 hc hLenPos hh (Nat.lt_succ_self (vTr + 1))
                  (Env.set_eq envAfter1 (vTr + 1) _) hSlSh hOutEv
              refine ⟨tOut, Env.set envMid2 outV (liftFp16Tensor tOut), by omega, Nat.lt_succ_self _,
                ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hOutSh, ?_⟩
              · intro nd hMem a
                rcases List.mem_append.mp hMem with hm12 | hm3
                · rcases List.mem_append.mp hm12 with hm1 | hm2
                  · exact hNoL1 nd hm1 a
                  · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
                · exact hNoL2 nd hm3 a
              · rw [List.append_assoc, evalNodes_append, hEv1, Option.bind_some]
                simp only [List.singleton_append, evalNodes]
                dsimp only [envAfter1] at hSlNd; rw [hSlNd]; exact hEv2
              · intro v hv
                rw [Env.set_ne envMid2 outV _ v (by omega), hLo2 v (by omega),
                    Env.set_ne envAfter1 (vTr + 1) _ v (by omega)]
                dsimp only [envAfter1]
                rw [Env.set_ne envMid1 vTr _ v (by omega), hLo1 v hv]
              · intro v hv
                rw [Env.set_ne envMid2 outV _ v (by omega), hHi2 v (by omega),
                    Env.set_ne envAfter1 (vTr + 1) _ v (by omega)]
                dsimp only [envAfter1]
                rw [Env.set_ne envMid1 vTr _ v (by omega), hHi1 v (by omega)]
              · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1), ite_eq_right (by decide : (3 : Nat) ≠ 2), ↓reduceIte] at h2 ⊢
                have hAt := hRunAt wi hWi
                have h2' : flatIndex [1, c, h, w] [0, ci, hi, s + wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
                have hEqIn : (⟨flatIndex [1, c, h, w] [0, ci, hi, idxs.getD wi 0], h2⟩ : Fin (shapeProd tv.shape)) =
                    ⟨flatIndex [1, c, h, w] [0, ci, hi, s + wi], h2'⟩ := by
                  apply Fin.ext; dsimp only; rw [hAt]
                rw [hEqIn]
                have hSlLt : flatIndex [1, c, idxs.length, h] [0, ci, wi, hi] < shapeProd tSl.shape :=
                  hSlSh ▸ flatIndex_4d_lt' hCi hWi hHi
                have hTrLt : flatIndex [1, c, w, h] [0, ci, s + wi, hi] < shapeProd tTr.shape :=
                  hTrSh ▸ flatIndex_4d_lt' hCi (by omega) hHi
                change tOut.data ⟨flatIndex [1, c, h, idxs.length] [0, ci, hi, wi], h1⟩ = _
                rw [hOutData ci hi wi hCi hHi hWi h1 hSlLt]
                have hSlStep := hSlData ci wi hi hCi hWi hHi hSlLt hTrLt
                simp only [List.set, ite_eq_right (by decide : (2 : Nat) ≠ 1),
                  ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at hSlStep
                rw [hSlStep, hTrData ci (s + wi) hi hCi (by omega) hHi hTrLt h2']
      | none =>
        rw [hRun] at hEmit
        cases hEm1 : emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid with
        | mk nv1' p1 =>
          rcases p1 with ⟨vTr, tr1Nds⟩
          cases hEmSl : emitGatherSlices4D baseName vTr [1, c, w, h] 2 idxs nv1' with
          | mk nv2' pSl =>
            rcases pSl with ⟨slVids, slNds⟩
            rw [hEm1, hEmSl] at hEmit; dsimp only at hEmit
            obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0132_4d_h hc hh hw tv hTvSh
            obtain ⟨envMid1, rfl, hGe1, hNoL1, hEv1, hLo1, hHi1⟩ :=
              emitChunkedTransposeHW_sim hEm1 hc hh hw hVidLt hCore hTvSh hTrEv
            let envAfter1 := Env.set envMid1 vTr (liftFp16Tensor tTr)
            obtain ⟨ts, envAfterSl, hTLen, hNv2, hVLen, hNoLSl, hEvSl, hLuSl, hLoSl, hHiSl, hAtSl⟩ :=
              emitGatherSlices4D_sim hEmSl hc hw hh (Or.inr rfl) hBounds (Nat.lt_succ_self vTr)
                (Env.set_eq envMid1 vTr _) hTrSh
            -- Combine single-slice vs multi-slice concat into uniform postcondition for `vSel`
            have hTail : ∀ (nv3 vSel : Nat) (catNds : List (IRNode CoreOp))
                (tSel : TensorVal UInt16) (envAfterCat : Env CoreQuantScalar),
                (let (nv4, outV, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_gwt2" vSel c idxs.length h nv3
                 (nv4, outV, tr1Nds ++ slNds ++ catNds ++ tr2Nds)) = (nv1, outVid, nds) →
                nv2' ≤ nv3 → vSel < nv3 →
                (∀ nd ∈ catNds, ∀ a, nd.op ≠ .lut a) →
                evalNodes onnxCoreQuantSem envAfterSl catNds = some envAfterCat →
                envAfterCat vSel = some (liftFp16Tensor tSel) →
                (∀ v, v < nv2' → envAfterCat v = envAfterSl v) →
                (∀ v, nv3 ≤ v → envAfterCat v = envAfterSl v) →
                tSel.shape = [1, c, idxs.length, h] →
                (∀ (ci wi hi : Nat), ci < c → wi < idxs.length → hi < h →
                  ∀ (hA : flatIndex [1, c, idxs.length, h] [0, ci, wi, hi] < shapeProd tSel.shape)
                    (hB : flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi] < shapeProd tTr.shape),
                    tSel.data ⟨flatIndex [1, c, idxs.length, h] [0, ci, wi, hi], hA⟩ =
                      tTr.data ⟨flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi], hB⟩) →
                let outSh := ([1, c, h, w] : List Nat).set 3 idxs.length
                ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
                  nextVid ≤ nv1 ∧ outVid < nv1 ∧
                  (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
                  evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
                  envCore' outVid = some (liftFp16Tensor y) ∧
                  (∀ v, v < nextVid → envCore' v = envCore v) ∧
                  (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
                  y.shape = outSh ∧
                  ∀ (ci hi wi : Nat),
                    ci < outSh.getD 1 0 → hi < outSh.getD 2 0 → wi < outSh.getD 3 0 →
                    let ciIn := if 3 = 1 then idxs.getD ci 0 else ci
                    let hiIn := if 3 = 2 then idxs.getD hi 0 else hi
                    let wiIn := if 3 = 3 then idxs.getD wi 0 else wi
                    ∀ (h1 : flatIndex outSh [0, ci, hi, wi] < shapeProd y.shape)
                      (h2 : flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] < shapeProd tv.shape),
                      y.data ⟨flatIndex outSh [0, ci, hi, wi], h1⟩ =
                        tv.data ⟨flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn], h2⟩ := by
              intro nv3 vSel catNds tSel envAfterCat hEmFinal hLe3 hVSelLt hNoLCat hEvCat
                hCoreSel hLoCat hHiCat hSelSh hSelData
              cases hEm2 : emitChunkedTransposeHW s!"{baseName}_gwt2" vSel c idxs.length h nv3 with
              | mk nv4 p4 =>
                rcases p4 with ⟨outV, tr2Nds⟩
                rw [hEm2] at hEmFinal
                rcases Prod.mk.inj hEmFinal with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
                obtain ⟨tOut, hOutEv, hOutSh, hOutData⟩ := evalTranspose_0132_4d_h hc hKPos hh tSel hSelSh
                obtain ⟨envMid2, rfl, hGe2, hNoL2, hEv2, hLo2, hHi2⟩ :=
                  emitChunkedTransposeHW_sim hEm2 hc hKPos hh hVSelLt hCoreSel hSelSh hOutEv
                refine ⟨tOut, Env.set envMid2 outV (liftFp16Tensor tOut), by omega, Nat.lt_succ_self _,
                  ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hOutSh, ?_⟩
                · intro nd hMem a
                  rcases List.mem_append.mp hMem with hm123 | hm4
                  · rcases List.mem_append.mp hm123 with hm12 | hm3
                    · rcases List.mem_append.mp hm12 with hm1 | hm2
                      · exact hNoL1 nd hm1 a
                      · exact hNoLSl nd hm2 a
                    · exact hNoLCat nd hm3 a
                  · exact hNoL2 nd hm4 a
                · rw [evalNodes_append, evalNodes_append, evalNodes_append, hEv1, Option.bind_some,
                      hEvSl, Option.bind_some, hEvCat, Option.bind_some, hEv2]
                · intro v hv
                  rw [Env.set_ne envMid2 outV _ v (by omega), hLo2 v (by omega), hLoCat v (by omega),
                      hLoSl v (by omega), Env.set_ne envMid1 vTr _ v (by omega), hLo1 v hv]
                · intro v hv
                  rw [Env.set_ne envMid2 outV _ v (by omega), hHi2 v (by omega), hHiCat v (by omega),
                      hHiSl v (by omega), Env.set_ne envMid1 vTr _ v (by omega), hHi1 v (by omega)]
                · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                  dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                  simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                  simp only [ite_eq_right (by decide : (3 : Nat) ≠ 1),
                    ite_eq_right (by decide : (3 : Nat) ≠ 2), ↓reduceIte] at h2 ⊢
                  have hSelLt : flatIndex [1, c, idxs.length, h] [0, ci, wi, hi] < shapeProd tSel.shape :=
                    hSelSh ▸ flatIndex_4d_lt' hCi hWi hHi
                  have hLtW : idxs.getD wi 0 < w := by
                    have hEq : idxs.getD wi 0 = idxs[wi]'hWi := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hWi]
                    rw [hEq]; simpa using hBounds _ (List.getElem_mem _)
                  have hTrLt : flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi] < shapeProd tTr.shape :=
                    hTrSh ▸ flatIndex_4d_lt' hCi hLtW hHi
                  change tOut.data ⟨flatIndex [1, c, h, idxs.length] [0, ci, hi, wi], h1⟩ = _
                  rw [hOutData ci hi wi hCi hHi hWi h1 hSelLt,
                      hSelData ci wi hi hCi hWi hHi hSelLt hTrLt]
                  exact hTrData ci (idxs.getD wi 0) hi hCi hLtW hHi hTrLt h2
            cases hVids : slVids with
            | nil => simp [hVids] at hVLen; omega
            | cons sv0 svRest =>
              cases svRest with
              | nil =>
                rw [hVids] at hEmit; dsimp only at hEmit
                have hLen1 : idxs.length = 1 := by simp [hVids] at hVLen; omega
                cases hTs : ts with
                | nil => simp [hTs] at hTLen; omega
                | cons t0 tRest =>
                  cases tRest with
                  | cons _ _ => simp [hTs] at hTLen; omega
                  | nil =>
                    have hEv0 : envAfterSl sv0 = some (liftFp16Tensor t0) := by
                      rw [hVids, hTs] at hLuSl
                      unfold lookupAll at hLuSl
                      cases hG : envAfterSl sv0 with
                      | none => rw [hG] at hLuSl; cases hLuSl
                      | some v0 =>
                        rw [hG] at hLuSl; simp [lookupAll] at hLuSl; rw [hLuSl]
                    have hSv0Lt : sv0 < nv2' := by
                      cases idxs with
                      | nil => cases hNe rfl
                      | cons _ r =>
                        cases r with
                        | cons _ _ => simp at hLen1
                        | nil =>
                          simp only [emitGatherSlices4D] at hEmSl
                          rcases Prod.mk.inj hEmSl with ⟨rfl, hEm'⟩
                          rcases Prod.mk.inj hEm' with ⟨hVEq, _⟩
                          rw [hVids] at hVEq
                          have hEq := (List.cons.inj hVEq).1
                          subst hEq; exact Nat.lt_succ_self _
                    obtain ⟨hT0Sh, hT0Data⟩ := hAtSl 0 (by omega)
                    subst hTs
                    simp only [List.getElem_cons_zero, ↓reduceIte,
                      ite_eq_right (by decide : (2 : Nat) ≠ 1)] at hT0Sh hT0Data
                    apply hTail nv2' sv0 [] t0 envAfterSl hEmit (Nat.le_refl _) hSv0Lt
                      (fun _ h => by cases h) rfl hEv0 (fun _ _ => rfl) (fun _ _ => rfl)
                      (by rw [hT0Sh, hLen1]; rfl)
                    intro ci wi hi hCi hWi hHi hA hB
                    have hWi0 : wi = 0 := by omega
                    subst hWi0
                    have hGet0 : idxs.getD 0 0 = idxs[0]'(by omega) := by
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < idxs.length)]
                    have hB' : flatIndex [1, c, w, h] [0, ci, idxs[0]'(by omega), hi] < shapeProd tTr.shape := by
                      rw [← hGet0]; exact hB
                    have hEqB : (⟨flatIndex [1, c, w, h] [0, ci, idxs.getD 0 0, hi], hB⟩ : Fin (shapeProd tTr.shape)) =
                        ⟨flatIndex [1, c, w, h] [0, ci, idxs[0]'(by omega), hi], hB'⟩ := by
                      apply Fin.ext; dsimp only; rw [hGet0]
                    rw [hEqB]
                    have hShEq : t0.shape = [1, c, idxs.length, h] := by rw [hT0Sh, hLen1]; rfl
                    have hA' : flatIndex t0.shape [0, ci, 0, hi] < shapeProd t0.shape := by
                      have hIdx : flatIndex t0.shape [0, ci, 0, hi] =
                          flatIndex [1, c, idxs.length, h] [0, ci, 0, hi] := by rw [hShEq]
                      rw [hIdx]; exact hA
                    have hEqIdx : (⟨flatIndex [1, c, idxs.length, h] [0, ci, 0, hi], hA⟩ : Fin (shapeProd t0.shape)) =
                        ⟨flatIndex t0.shape [0, ci, 0, hi], hA'⟩ := by
                      apply Fin.ext; dsimp only; rw [hT0Sh, hLen1]; rfl
                    rw [hEqIdx]
                    exact hT0Data ci 0 hi (by rw [hT0Sh]; exact hCi) (by rw [hT0Sh]; exact Nat.zero_lt_one)
                      (by rw [hT0Sh]; exact hHi) hA' hB'
              | cons sv1 svRest2 =>
                rw [hVids] at hEmit; dsimp only at hEmit
                have hTsNe : ts ≠ [] := by intro h; subst h; simp at hTLen; omega
                have hShAll : ∀ t ∈ ts, t.shape = ([1, c, w, h] : List Nat).set 2 1 := by
                  intro t ht
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                  exact (hAtSl j (by omega)).1
                obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ :=
                  evalConcat_4d_unit_slices hc hw hh (Or.inr rfl) hTsNe hShAll
                have hCatSh' : tCat.shape = [1, c, idxs.length, h] := by rw [hCatSh, hTLen]; rfl
                have hCatNd : evalNode onnxCoreQuantSem envAfterSl {
                    name := s!"{baseName}_gwcat", op := .concat 2,
                    inputs := (sv0 :: sv1 :: svRest2).toArray,
                    outputs := #[(nv2', { shape := #[1, c, idxs.length, h], dtype := .fp16 })]
                  } = some (Env.set envAfterSl nv2' (liftFp16Tensor tCat)) := by
                  apply evalSingleOutputNode_sem onnxCoreQuantSem envAfterSl _ (ts.map liftFp16Tensor) nv2' _ tCat rfl
                  · simpa [hVids] using hLuSl
                  · simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                      evalConcat_liftFp16Tensor hCatEv]
                  · simpa using hCatSh'
                apply hTail (nv2' + 1) nv2' _ tCat (Env.set envAfterSl nv2' (liftFp16Tensor tCat)) hEmit
                  (Nat.le_succ _) (Nat.lt_succ_self _)
                  (fun nd hMem a => by rcases List.mem_singleton.mp hMem with rfl; intro h; cases h)
                  (by unfold evalNodes; rw [hCatNd]; rfl)
                  (Env.set_eq _ _ _)
                  (fun v hv => Env.set_ne envAfterSl nv2' _ v (Nat.ne_of_lt hv))
                  (fun v hv => Env.set_ne envAfterSl nv2' _ v (by omega))
                  hCatSh'
                intro ci wi hi hCi hWi hHi hA hB
                have hWiTs : wi < ts.length := by omega
                have hTwiSh := (hAtSl wi hWi).1
                have hTwiData := (hAtSl wi hWi).2
                have hTwiLt : flatIndex (ts[wi]'hWiTs).shape [0, ci, 0, hi] < shapeProd (ts[wi]'hWiTs).shape := by
                  rw [hTwiSh]; exact flatIndex_4d_lt' hCi Nat.zero_lt_one hHi
                have hA' : flatIndex ([1, c, w, h].set 2 ts.length) [0, ci, wi, hi] < shapeProd tCat.shape := by
                  rw [hTLen]; exact hA
                have hEqIdx : (⟨flatIndex [1, c, idxs.length, h] [0, ci, wi, hi], hA⟩ : Fin (shapeProd tCat.shape)) =
                    ⟨flatIndex ([1, c, w, h].set 2 ts.length) [0, ci, wi, hi], hA'⟩ := by
                  apply Fin.ext; dsimp only; rw [hTLen]; rfl
                rw [hEqIdx]
                have hC := hCatData ci wi hi hCi hWiTs hHi hWiTs hA' hTwiLt
                rw [hC]
                have hGetWi : idxs.getD wi 0 = idxs[wi]'hWi := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hWi]
                have hB' : flatIndex [1, c, w, h] [0, ci, idxs[wi]'hWi, hi] < shapeProd tTr.shape := by
                  rw [← hGetWi]; exact hB
                have hEqB : (⟨flatIndex [1, c, w, h] [0, ci, idxs.getD wi 0, hi], hB⟩ : Fin (shapeProd tTr.shape)) =
                    ⟨flatIndex [1, c, w, h] [0, ci, idxs[wi]'hWi, hi], hB'⟩ := by
                  apply Fin.ext; dsimp only; rw [hGetWi]
                rw [hEqB]
                exact hTwiData ci 0 hi (by rw [hTwiSh]; exact hCi)
                  (by rw [hTwiSh]; exact Nat.zero_lt_one) (by rw [hTwiSh]; exact hHi) hTwiLt hB'
    · -- ax4 = 1 or ax4 = 2
      have hAx3F : (ax4 == 3) = false := beq_false_of_ne hAx3
      simp only [hAx3F, Bool.false_eq_true, ↓reduceIte] at hEmit
      have hAx12 : ax4 = 1 ∨ ax4 = 2 := by omega
      cases hRun : contiguousRun? idxs with
      | some p =>
        rcases p with ⟨s, len⟩
        rw [hRun] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨rfl, hLenPos, hRunAt⟩ := contiguousRun?_props idxs s len hRun
        have hEndLe : s + idxs.length ≤ ([1, c, h, w] : List Nat).getD ax4 0 := by
          have hLast := hRunAt (idxs.length - 1) (by omega)
          have hMem : idxs[idxs.length - 1]'(by omega) ∈ idxs := List.getElem_mem _
          have hLt := hBounds _ hMem
          have hEq : idxs.getD (idxs.length - 1) 0 = idxs[idxs.length - 1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idxs.length - 1 < idxs.length)]
          omega
        have hAx3' : ax4 = 1 ∨ ax4 = 2 ∨ ax4 = 3 := hAx12.elim Or.inl (fun h => Or.inr (Or.inl h))
        obtain ⟨y, hSl, hYSh, hYData⟩ := evalSlice_4d_axis hc hh hw hAx3' hLenPos hEndLe tv hTvSh
        have hNd := evalNode_slice_4d envCore s!"{baseName}_gsl"
          ((Array.replicate 4 0).set! ax4 s) (([1, c, h, w] : List Nat).toArray.set! ax4 (s + idxs.length))
          inVid nextVid (([1, c, h, w] : List Nat).set ax4 idxs.length) tv y hCore hSl hYSh
        refine ⟨y, Env.set envCore nextVid (liftFp16Tensor y), Nat.le_succ _, Nat.lt_succ_self _,
          ?_, (by unfold evalNodes; rw [hNd]; rfl), Env.set_eq _ _ _,
          (fun v hv => Env.set_ne envCore nextVid _ v (Nat.ne_of_lt hv)),
          (fun v hv => Env.set_ne envCore nextVid _ v (by omega)), hYSh, ?_⟩
        · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
        · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
          dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
          rcases hAx12 with rfl | rfl
          · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
            simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
            have hAt := hRunAt ci hCi
            have h2' : flatIndex [1, c, h, w] [0, s + ci, hi, wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
            have hEqIn : (⟨flatIndex [1, c, h, w] [0, idxs.getD ci 0, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                ⟨flatIndex [1, c, h, w] [0, s + ci, hi, wi], h2'⟩ := by
              apply Fin.ext; dsimp only; rw [hAt]
            rw [hEqIn]
            exact hYData ci hi wi hCi hHi hWi h1 h2'
          · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
            simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
            have hAt := hRunAt hi hHi
            have h2' : flatIndex [1, c, h, w] [0, ci, s + hi, wi] < shapeProd tv.shape := by rw [← hAt]; exact h2
            have hEqIn : (⟨flatIndex [1, c, h, w] [0, ci, idxs.getD hi 0, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                ⟨flatIndex [1, c, h, w] [0, ci, s + hi, wi], h2'⟩ := by
              apply Fin.ext; dsimp only; rw [hAt]
            rw [hEqIn]
            exact hYData ci hi wi hCi hHi hWi h1 h2'
      | none =>
        rw [hRun] at hEmit
        cases hEmSl : emitGatherSlices4D baseName inVid [1, c, h, w] ax4 idxs nextVid with
        | mk nv1' pSl =>
          rcases pSl with ⟨slVids, slNds⟩
          rw [hEmSl] at hEmit; dsimp only at hEmit
          obtain ⟨ts, env1, hTLen, hNv1, hVLen, hNoLSl, hEvSl, hLuSl, hLoSl, hHiSl, hAtSl⟩ :=
            emitGatherSlices4D_sim hEmSl hc hh hw hAx12 hBounds hVidLt hCore hTvSh
          cases hVids : slVids with
          | nil => simp [hVids] at hVLen; omega
          | cons sv0 svRest =>
            cases svRest with
            | nil =>
              rw [hVids] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              have hLen1 : idxs.length = 1 := by simp [hVids] at hVLen; omega
              cases hTs : ts with
              | nil => simp [hTs] at hTLen; omega
              | cons t0 tRest =>
                cases tRest with
                | cons _ _ => simp [hTs] at hTLen; omega
                | nil =>
                  have hEv0 : env1 sv0 = some (liftFp16Tensor t0) := by
                    rw [hVids, hTs] at hLuSl; unfold lookupAll at hLuSl
                    cases hG : env1 sv0 with
                    | none => rw [hG] at hLuSl; cases hLuSl
                    | some v0 => rw [hG] at hLuSl; simp [lookupAll] at hLuSl; rw [hLuSl]
                  have hSv0Lt : sv0 < nv1' := by
                    cases idxs with
                    | nil => cases hNe rfl
                    | cons _ r =>
                      cases r with
                      | cons _ _ => simp at hLen1
                      | nil =>
                        simp only [emitGatherSlices4D] at hEmSl
                        rcases Prod.mk.inj hEmSl with ⟨rfl, hEm'⟩
                        rcases Prod.mk.inj hEm' with ⟨hVEq, _⟩
                        rw [hVids] at hVEq
                        have hEq := (List.cons.inj hVEq).1
                        subst hEq; exact Nat.lt_succ_self _
                  obtain ⟨hT0Sh, hT0Data⟩ := hAtSl 0 (by omega)
                  subst hTs
                  simp only [List.getElem_cons_zero] at hT0Sh hT0Data
                  refine ⟨t0, env1, by omega, hSv0Lt, hNoLSl, hEvSl, hEv0, hLoSl, hHiSl,
                    (by rw [hT0Sh, hLen1]), ?_⟩
                  intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                  dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                  have hGet0 : idxs.getD 0 0 = idxs[0]'(by omega) := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < idxs.length)]
                  rcases hAx12 with rfl | rfl
                  · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                    simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                    have hCi0 : ci = 0 := by omega
                    subst hCi0
                    have h2' : flatIndex [1, c, h, w] [0, idxs[0]'(by omega), hi, wi] < shapeProd tv.shape := by
                      rw [← hGet0]; exact h2
                    have hEqB : (⟨flatIndex [1, c, h, w] [0, idxs.getD 0 0, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                        ⟨flatIndex [1, c, h, w] [0, idxs[0]'(by omega), hi, wi], h2'⟩ := by
                      apply Fin.ext; dsimp only; rw [hGet0]
                    rw [hEqB]
                    have hShEq1 : t0.shape = ([1, c, h, w] : List Nat).set 1 idxs.length := by rw [hT0Sh, hLen1]
                    have h1' : flatIndex t0.shape [0, 0, hi, wi] < shapeProd t0.shape := by
                      have hIdx : flatIndex t0.shape [0, 0, hi, wi] =
                          flatIndex ([1, c, h, w].set 1 idxs.length) [0, 0, hi, wi] := by rw [hShEq1]
                      rw [hIdx]; exact h1
                    have hEqIdx : (⟨flatIndex ([1, c, h, w].set 1 idxs.length) [0, 0, hi, wi], h1⟩ : Fin (shapeProd t0.shape)) =
                        ⟨flatIndex t0.shape [0, 0, hi, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hT0Sh, hLen1]
                    rw [hEqIdx]
                    have hStep := hT0Data 0 hi wi (by rw [hT0Sh]; exact Nat.zero_lt_one)
                      (by rw [hT0Sh]; exact hHi) (by rw [hT0Sh]; exact hWi) h1' h2'
                    simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ↓reduceIte] at hStep
                    exact hStep
                  · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                    simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                    have hHi0 : hi = 0 := by omega
                    subst hHi0
                    have h2' : flatIndex [1, c, h, w] [0, ci, idxs[0]'(by omega), wi] < shapeProd tv.shape := by
                      rw [← hGet0]; exact h2
                    have hEqB : (⟨flatIndex [1, c, h, w] [0, ci, idxs.getD 0 0, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                        ⟨flatIndex [1, c, h, w] [0, ci, idxs[0]'(by omega), wi], h2'⟩ := by
                      apply Fin.ext; dsimp only; rw [hGet0]
                    rw [hEqB]
                    have hShEq2 : t0.shape = ([1, c, h, w] : List Nat).set 2 idxs.length := by rw [hT0Sh, hLen1]
                    have h1' : flatIndex t0.shape [0, ci, 0, wi] < shapeProd t0.shape := by
                      have hIdx : flatIndex t0.shape [0, ci, 0, wi] =
                          flatIndex ([1, c, h, w].set 2 idxs.length) [0, ci, 0, wi] := by rw [hShEq2]
                      rw [hIdx]; exact h1
                    have hEqIdx : (⟨flatIndex ([1, c, h, w].set 2 idxs.length) [0, ci, 0, wi], h1⟩ : Fin (shapeProd t0.shape)) =
                        ⟨flatIndex t0.shape [0, ci, 0, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hT0Sh, hLen1]
                    rw [hEqIdx]
                    have hStep := hT0Data ci 0 wi (by rw [hT0Sh]; exact hCi)
                      (by rw [hT0Sh]; exact Nat.zero_lt_one) (by rw [hT0Sh]; exact hWi) h1' h2'
                    simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ↓reduceIte] at hStep
                    exact hStep
            | cons sv1 svRest2 =>
              rw [hVids] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              have hTsNe : ts ≠ [] := by intro h; subst h; simp at hTLen; omega
              have hShAll : ∀ t ∈ ts, t.shape = ([1, c, h, w] : List Nat).set ax4 1 := by
                intro t ht
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                exact (hAtSl j (by omega)).1
              obtain ⟨tCat, hCatEv, hCatSh, hCatData⟩ :=
                evalConcat_4d_unit_slices hc hh hw hAx12 hTsNe hShAll
              have hCatSh' : tCat.shape = ([1, c, h, w] : List Nat).set ax4 idxs.length := by
                rw [hCatSh, hTLen]
              have hCatNd : evalNode onnxCoreQuantSem env1 {
                  name := s!"{baseName}_gcat", op := .concat ax4,
                  inputs := (sv0 :: sv1 :: svRest2).toArray,
                  outputs := #[(nv1', { shape := (([1, c, h, w] : List Nat).set ax4 idxs.length).toArray, dtype := .fp16 })]
                } = some (Env.set env1 nv1' (liftFp16Tensor tCat)) := by
                apply evalSingleOutputNode_sem onnxCoreQuantSem env1 _ (ts.map liftFp16Tensor) nv1' _ tCat rfl
                · simpa [hVids] using hLuSl
                · simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                    evalConcat_liftFp16Tensor hCatEv]
                · simpa using hCatSh'
              refine ⟨tCat, Env.set env1 nv1' (liftFp16Tensor tCat), by omega, Nat.lt_succ_self _,
                ?_, by rw [evalNodes_append, hEvSl, Option.bind_some]; simp [evalNodes, hCatNd],
                Env.set_eq _ _ _,
                (fun v hv => by rw [Env.set_ne env1 nv1' _ v (by omega), hLoSl v hv]),
                (fun v hv => by rw [Env.set_ne env1 nv1' _ v (by omega), hHiSl v (by omega)]),
                hCatSh', ?_⟩
              · intro nd hMem a
                rcases List.mem_append.mp hMem with hm1 | hm2
                · exact hNoLSl nd hm1 a
                · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
              · intro ci hi wi hCi hHi hWi ciIn hiIn wiIn h1 h2
                dsimp only [ciIn, hiIn, wiIn] at hCi hHi hWi h1 h2 ⊢
                rcases hAx12 with rfl | rfl
                · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                  simp only [ite_eq_right (by decide : (1 : Nat) ≠ 2), ite_eq_right (by decide : (1 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                  have hCiTs : ci < ts.length := by omega
                  have hTSh := (hAtSl ci hCi).1
                  have hTData := (hAtSl ci hCi).2
                  have hTLt : flatIndex (ts[ci]'hCiTs).shape [0, 0, hi, wi] < shapeProd (ts[ci]'hCiTs).shape := by
                    rw [hTSh]; exact flatIndex_4d_lt' Nat.zero_lt_one hHi hWi
                  have h1' : flatIndex ([1, c, h, w].set 1 ts.length) [0, ci, hi, wi] < shapeProd tCat.shape := by
                    rw [hTLen]; exact h1
                  have hEqIdx : (⟨flatIndex ([1, c, h, w].set 1 idxs.length) [0, ci, hi, wi], h1⟩ : Fin (shapeProd tCat.shape)) =
                      ⟨flatIndex ([1, c, h, w].set 1 ts.length) [0, ci, hi, wi], h1'⟩ := by
                    apply Fin.ext; dsimp only; rw [hTLen]
                  rw [hEqIdx, hCatData ci hi wi hCiTs hHi hWi hCiTs h1' hTLt]
                  have hGetCi : idxs.getD ci 0 = idxs[ci]'hCi := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCi]
                  have h2' : flatIndex [1, c, h, w] [0, idxs[ci]'hCi, hi, wi] < shapeProd tv.shape := by
                    rw [← hGetCi]; exact h2
                  have hEqB : (⟨flatIndex [1, c, h, w] [0, idxs.getD ci 0, hi, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                      ⟨flatIndex [1, c, h, w] [0, idxs[ci]'hCi, hi, wi], h2'⟩ := by
                    apply Fin.ext; dsimp only; rw [hGetCi]
                  rw [hEqB]
                  exact hTData 0 hi wi (by rw [hTSh]; exact Nat.zero_lt_one)
                    (by rw [hTSh]; exact hHi) (by rw [hTSh]; exact hWi) hTLt h2'
                · simp only [List.getD_cons_zero, List.getD_cons_succ, List.set] at hCi hHi hWi
                  simp only [ite_eq_right (by decide : (2 : Nat) ≠ 1), ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte] at h2 ⊢
                  have hHiTs : hi < ts.length := by omega
                  have hTSh := (hAtSl hi hHi).1
                  have hTData := (hAtSl hi hHi).2
                  have hTLt : flatIndex (ts[hi]'hHiTs).shape [0, ci, 0, wi] < shapeProd (ts[hi]'hHiTs).shape := by
                    rw [hTSh]; exact flatIndex_4d_lt' hCi Nat.zero_lt_one hWi
                  have h1' : flatIndex ([1, c, h, w].set 2 ts.length) [0, ci, hi, wi] < shapeProd tCat.shape := by
                    rw [hTLen]; exact h1
                  have hEqIdx : (⟨flatIndex ([1, c, h, w].set 2 idxs.length) [0, ci, hi, wi], h1⟩ : Fin (shapeProd tCat.shape)) =
                      ⟨flatIndex ([1, c, h, w].set 2 ts.length) [0, ci, hi, wi], h1'⟩ := by
                    apply Fin.ext; dsimp only; rw [hTLen]
                  rw [hEqIdx, hCatData ci hi wi hCi hHiTs hWi hHiTs h1' hTLt]
                  have hGetHi : idxs.getD hi 0 = idxs[hi]'hHi := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hHi]
                  have h2' : flatIndex [1, c, h, w] [0, ci, idxs[hi]'hHi, wi] < shapeProd tv.shape := by
                    rw [← hGetHi]; exact h2
                  have hEqB : (⟨flatIndex [1, c, h, w] [0, ci, idxs.getD hi 0, wi], h2⟩ : Fin (shapeProd tv.shape)) =
                      ⟨flatIndex [1, c, h, w] [0, ci, idxs[hi]'hHi, wi], h2'⟩ := by
                    apply Fin.ext; dsimp only; rw [hGetHi]
                  rw [hEqB]
                  exact hTData ci 0 wi (by rw [hTSh]; exact hCi)
                    (by rw [hTSh]; exact Nat.zero_lt_one) (by rw [hTSh]; exact hWi) hTLt h2'

-- ============================================================================
-- 7. `emitPackedRank5Collapse4D_sim`
-- ============================================================================

private theorem evalTranspose_0213_4d {s h dh : Nat}
    (hs : 0 < s) (hh : 0 < h) (hdh : 0 < dh)
    (t : TensorVal UInt16) (hSh : t.shape = [1, s, h, dh]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 2, 1, 3] t = some y ∧
      y.shape = [1, h, s, dh] ∧
      ∀ (hi si di : Nat), hi < h → si < s → di < dh →
        ∀ (h1 : flatIndex [1, h, s, dh] [0, hi, si, di] < shapeProd y.shape)
          (h2 : flatIndex [1, s, h, dh] [0, si, hi, di] < shapeProd t.shape),
          y.data ⟨flatIndex [1, h, s, dh] [0, hi, si, di], h1⟩ =
            t.data ⟨flatIndex [1, s, h, dh] [0, si, hi, di], h2⟩ := by
  have hPerm : isValidPerm #[0, 2, 1, 3] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hs, hh, hdh]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hs, hh, hdh]
  have hCond : (isValidPerm #[0, 2, 1, 3] && (#[0, 2, 1, 3] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by
    rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 2, 1, 3] = [1, h, s, dh] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun hi si di hHi hSi hDi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 2, 1, 3]) (flatIndex [1, h, s, dh] [0, hi, si, di])).getD
          ((invPerm #[0, 2, 1, 3]).getD a 0) 0) =
      flatIndex [1, s, h, dh] [0, si, hi, di] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hHi hSi hDi, hSh]
    rw [show List.range ([1, s, h, dh] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 2, 1, 3] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 1 0 = 2 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[0, 2, 1, 3] : Array Nat).getD 3 0 = 3 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

theorem emitPackedRank5Collapse4D_sim
    {baseName : String} {baseVid outVid nextVid nv1 s k h dh idx : Nat}
    {swapSH : Bool} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar} {baseTv : TensorVal UInt16}
    (hEmit : emitPackedRank5Collapse4D baseName baseVid s k h dh idx swapSH nextVid = .ok (nv1, outVid, nds))
    (hs : 0 < s) (hk : 0 < k) (hh : 0 < h) (hdh : 0 < dh) (hIdx : idx < k)
    (hBaseSh : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh])
    (_hVidLt : baseVid < nextVid)
    (hCore : envCore baseVid = some (liftFp16Tensor baseTv)) :
    let outSh := if swapSH then [1, h, s, dh] else [1, s, h, dh]
    ∃ (y : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧ outVid < nv1 ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      envCore' outVid = some (liftFp16Tensor y) ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ v, nv1 ≤ v → envCore' v = envCore v) ∧
      y.shape = outSh ∧
      ∀ (si hi di : Nat), si < s → hi < h → di < dh →
        let outFlat := if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di
        let inFlat := ((si * k + idx) * h + hi) * dh + di
        ∀ (h1 : outFlat < shapeProd y.shape) (h2 : inFlat < shapeProd baseTv.shape),
          y.data ⟨outFlat, h1⟩ = baseTv.data ⟨inFlat, h2⟩ := by
  unfold emitPackedRank5Collapse4D at hEmit
  obtain ⟨_, h1⟩ := except_ite_throw_ok hEmit
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  have hProdBase : shapeProd baseTv.shape = s * (k * (h * dh)) := by
    rcases hBaseSh with hB | hB <;> rw [hB] <;> simp [shapeProd, Nat.mul_assoc]
  have hBasePos : baseTv.shape.all (· > 0) = true := by
    have hKhdh : 0 < k * h * dh := Nat.mul_pos (Nat.mul_pos hk hh) hdh
    rcases hBaseSh with hB | hB <;> rw [hB] <;> simp [hs, hKhdh]
  -- Stage 1: reshape baseTv -> [1, s, k, h * dh]
  have hR1Pos : (#[1, s, k, h * dh] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hk, Nat.mul_pos hh hdh]
  have hR1Prod : shapeProd (#[1, s, k, h * dh] : Array Nat).toList = shapeProd baseTv.shape := by
    rw [hProdBase]; simp [shapeProd]
  let tR1 : TensorVal UInt16 := {
    shape := [1, s, k, h * dh]
    data := fun i => baseTv.data ⟨i.val, hR1Prod ▸ i.isLt⟩
  }
  have hEvR1 : evalReshape #[1, s, k, h * dh] baseTv = some tR1 := by
    unfold evalReshape
    simp only [dite_eq_left hR1Prod, hR1Pos, ↓reduceIte]
    rfl
  have hR1Nd : evalNode onnxCoreQuantSem envCore {
      name := s!"{baseName}_r5_1", op := .reshape #[1, s, k, h * dh], inputs := #[baseVid],
      outputs := #[(nextVid, { shape := #[1, s, k, h * dh], dtype := .fp16 })]
    } = some (Env.set envCore nextVid (liftFp16Tensor tR1)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor baseTv] nextVid _ tR1 rfl
      (by simp [lookupAll, hCore])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            evalReshape_liftFp16Tensor #[1, s, k, h * dh] baseTv tR1 hEvR1])
      rfl
  let env1 := Env.set envCore nextVid (liftFp16Tensor tR1)
  -- Stage 2: slice axis 2 [idx, idx + 1) -> [1, s, 1, h * dh]
  obtain ⟨tSl, hSlEv, hSlSh, hSlData⟩ :=
    evalSlice_4d_axis hs hk (Nat.mul_pos hh hdh) (Or.inr (Or.inl rfl)) Nat.zero_lt_one
      (by show idx + 1 ≤ k; omega) tR1 rfl
  have hSlNd := evalNode_slice_4d env1 s!"{baseName}_r5_sl" #[0, 0, idx, 0] #[1, s, idx + 1, h * dh]
    nextVid (nextVid + 1) [1, s, 1, h * dh] tR1 tSl (Env.set_eq _ _ _) hSlEv hSlSh
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tSl)
  -- Stage 3: reshape [1, s, 1, h * dh] -> [1, s, h, dh]
  have hR2Pos : (#[1, s, h, dh] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hh, hdh]
  have hR2Prod : shapeProd (#[1, s, h, dh] : Array Nat).toList = shapeProd tSl.shape := by
    rw [hSlSh]; simp [shapeProd]
  let tR2 : TensorVal UInt16 := {
    shape := [1, s, h, dh]
    data := fun i => tSl.data ⟨i.val, hR2Prod ▸ i.isLt⟩
  }
  have hEvR2 : evalReshape #[1, s, h, dh] tSl = some tR2 := by
    unfold evalReshape
    simp only [dite_eq_left hR2Prod, hR2Pos, ↓reduceIte]
    rfl
  have hR2Nd : ∀ nm, evalNode onnxCoreQuantSem env2 {
      name := nm, op := .reshape #[1, s, h, dh], inputs := #[nextVid + 1],
      outputs := #[(nextVid + 2, { shape := #[1, s, h, dh], dtype := .fp16 })]
    } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor tR2)) := fun nm =>
    evalSingleOutputNode_sem onnxCoreQuantSem env2 _ [liftFp16Tensor tSl] (nextVid + 2) _ tR2 rfl
      (by simp [lookupAll, env2, Env.set_eq])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            evalReshape_liftFp16Tensor #[1, s, h, dh] tSl tR2 hEvR2])
      rfl
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor tR2)
  -- Core data lemma for tR2:
  have hR2Data : ∀ (si hi di : Nat), si < s → hi < h → di < dh →
      ∀ (hA : (si * h + hi) * dh + di < shapeProd tR2.shape)
        (hB : ((si * k + idx) * h + hi) * dh + di < shapeProd baseTv.shape),
        tR2.data ⟨(si * h + hi) * dh + di, hA⟩ =
          baseTv.data ⟨((si * k + idx) * h + hi) * dh + di, hB⟩ := by
    intro si hi di hSi hHi hDi hA hB
    have hHdLt : hi * dh + di < h * dh := by
      have hMul : (hi + 1) * dh ≤ h * dh := Nat.mul_le_mul_right dh hHi
      rw [Nat.add_mul, Nat.one_mul] at hMul; omega
    have hFlatSl : flatIndex [1, s, 1, h * dh] [0, si, 0, hi * dh + di] = (si * h + hi) * dh + di := by
      rw [flatIndex_4d_eq']; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]; omega
    have hFlatR1 : flatIndex [1, s, k, h * dh] [0, si, idx, hi * dh + di] = ((si * k + idx) * h + hi) * dh + di := by
      rw [flatIndex_4d_eq']
      have h1 : si * (k * (h * dh)) = ((si * k) * h) * dh := by simp [Nat.mul_assoc]
      have h2 : idx * (h * dh) = (idx * h) * dh := (Nat.mul_assoc idx h dh).symm
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, h1, h2]; omega
    have hSlLt : flatIndex [1, s, 1, h * dh] [0, si, 0, hi * dh + di] < shapeProd tSl.shape :=
      hSlSh ▸ flatIndex_4d_lt' hSi Nat.zero_lt_one hHdLt
    have hR1Lt : flatIndex [1, s, k, h * dh] [0, si, idx, hi * dh + di] < shapeProd tR1.shape :=
      flatIndex_4d_lt' hSi hIdx hHdLt
    dsimp only [tR2]
    have hEqSl : (⟨(si * h + hi) * dh + di, hR2Prod ▸ hA⟩ : Fin (shapeProd tSl.shape)) =
        ⟨flatIndex [1, s, 1, h * dh] [0, si, 0, hi * dh + di], hSlLt⟩ := by
      apply Fin.ext; exact hFlatSl.symm
    have hSlStep := hSlData si 0 (hi * dh + di) hSi Nat.zero_lt_one hHdLt hSlLt hR1Lt
    simp only [List.set, ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_right (by decide : (2 : Nat) ≠ 3), ↓reduceIte, Nat.add_zero] at hSlStep
    rw [hEqSl, hSlStep]
    dsimp only [tR1]
    congr 1; apply Fin.ext; exact hFlatR1
  -- Stage 4: optional transpose [0, 2, 1, 3]
  cases swapSH with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    refine ⟨tR2, env3, by omega, by omega, ?_, ?_, Env.set_eq _ _ _, ?_, ?_, rfl, ?_⟩
    · intro nd hMem a
      rcases List.mem_cons.mp hMem with rfl | hm1
      · intro h; cases h
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · intro h; cases h
        · rcases List.mem_singleton.mp hm2 with rfl; intro h; cases h
    · unfold evalNodes; rw [hR1Nd]; dsimp only
      unfold evalNodes; dsimp only [env1] at hSlNd; rw [hSlNd]; dsimp only
      unfold evalNodes; have hR2' := hR2Nd baseName; dsimp only [env2, env1] at hR2'; rw [hR2']; rfl
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 2) _ v (by omega), Env.set_ne _ (nextVid + 1) _ v (by omega),
          Env.set_ne _ nextVid _ v (by omega)]
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 2) _ v (by omega), Env.set_ne _ (nextVid + 1) _ v (by omega),
          Env.set_ne _ nextVid _ v (by omega)]
    · intro si hi di hSi hHi hDi outFlat inFlat hA hB
      dsimp only [outFlat, inFlat] at hA hB ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hA ⊢
      exact hR2Data si hi di hSi hHi hDi hA hB
  | true =>
    simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    obtain ⟨tTr, hTrEv, hTrSh, hTrData⟩ := evalTranspose_0213_4d hs hh hdh tR2 rfl
    have hTrNd : evalNode onnxCoreQuantSem env3 {
        name := baseName, op := .transpose #[0, 2, 1, 3], inputs := #[nextVid + 2],
        outputs := #[(nextVid + 3, { shape := #[1, h, s, dh], dtype := .fp16 })]
      } = some (Env.set env3 (nextVid + 3) (liftFp16Tensor tTr)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env3 _ [liftFp16Tensor tR2] (nextVid + 3) _ tTr rfl
        (by simp [lookupAll, env3, Env.set_eq])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
              evalTranspose_liftFp16Tensor #[0, 2, 1, 3] tR2 tTr hTrEv])
        (by simpa using hTrSh)
    refine ⟨tTr, Env.set env3 (nextVid + 3) (liftFp16Tensor tTr), by omega, by omega,
      ?_, ?_, Env.set_eq _ _ _, ?_, ?_, hTrSh, ?_⟩
    · intro nd hMem a
      rcases List.mem_cons.mp hMem with rfl | hm1
      · intro h; cases h
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · intro h; cases h
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · intro h; cases h
          · rcases List.mem_singleton.mp hm3 with rfl; intro h; cases h
    · unfold evalNodes; rw [hR1Nd]; dsimp only
      unfold evalNodes; dsimp only [env1] at hSlNd; rw [hSlNd]; dsimp only
      unfold evalNodes; have hR2' := hR2Nd s!"{baseName}_r5_2"; dsimp only [env2, env1] at hR2'; rw [hR2']; dsimp only
      unfold evalNodes; dsimp only [env3, env2, env1] at hTrNd; rw [hTrNd]; rfl
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 3) _ v (by omega), Env.set_ne _ (nextVid + 2) _ v (by omega),
          Env.set_ne _ (nextVid + 1) _ v (by omega), Env.set_ne _ nextVid _ v (by omega)]
    · intro v hv
      dsimp only [env3, env2, env1]
      rw [Env.set_ne _ (nextVid + 3) _ v (by omega), Env.set_ne _ (nextVid + 2) _ v (by omega),
          Env.set_ne _ (nextVid + 1) _ v (by omega), Env.set_ne _ nextVid _ v (by omega)]
    · intro si hi di hSi hHi hDi outFlat inFlat hA hB
      dsimp only [outFlat, inFlat] at hA hB ⊢
      simp only [↓reduceIte] at hA ⊢
      have hFlatOut : flatIndex [1, h, s, dh] [0, hi, si, di] = (hi * s + si) * dh + di := by
        rw [flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
      have hFlatIn : flatIndex [1, s, h, dh] [0, si, hi, di] = (si * h + hi) * dh + di := by
        rw [flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
      have hOutLt : flatIndex [1, h, s, dh] [0, hi, si, di] < shapeProd tTr.shape := by
        rw [hFlatOut]; exact hA
      have hInLt : flatIndex [1, s, h, dh] [0, si, hi, di] < shapeProd tR2.shape :=
        flatIndex_4d_lt' hSi hHi hDi
      have hEqOut : (⟨(hi * s + si) * dh + di, hA⟩ : Fin (shapeProd tTr.shape)) =
          ⟨flatIndex [1, h, s, dh] [0, hi, si, di], hOutLt⟩ := by
        apply Fin.ext; exact hFlatOut.symm
      rw [hEqOut, hTrData hi si di hHi hSi hDi hOutLt hInLt]
      have hEqIn : (⟨flatIndex [1, s, h, dh] [0, si, hi, di], hInLt⟩ : Fin (shapeProd tR2.shape)) =
          ⟨(si * h + hi) * dh + di, hFlatIn ▸ hInLt⟩ := by
        apply Fin.ext; exact hFlatIn
      rw [hEqIn]
      exact hR2Data si hi di hSi hHi hDi (hFlatIn ▸ hInLt) hB

-- ============================================================================
-- 8. `emitPatchifyPackStages_sim` & Patchify `evalCoreConvVal` Helper
-- ============================================================================

theorem evalCoreConvVal_patchify_2x2_exists
    {c cout h w : Nat} {x wTv : TensorVal UInt16} {b? : Option (TensorVal UInt16)}
    (hc : 0 < c) (hcout : 0 < cout)
    (hh : 2 ≤ h ∧ h % 2 = 0)
    (hw : 2 ≤ w ∧ w % 2 = 0)
    (hxSh : x.shape = [1, c, h, w])
    (hwSh : wTv.shape = [cout, c, 2, 2])
    (hbSh : ∀ b, b? = some b → b.shape = [cout]) :
    ∃ y : TensorVal UInt16,
      evalCoreConvVal 2 2 2 2 #[0, 0, 0, 0] 1 .none x wTv b?
        { shape := #[1, cout, h / 2, w / 2], dtype := .fp16 } = some [y] ∧
      y.shape = [1, cout, h / 2, w / 2] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hInD : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?
    simp; omega
  have hOutD : logicalToDims? [1, cout, h / 2, w / 2] = some { c := cout, h := h / 2, w := w / 2 } := by
    unfold logicalToDims?
    simp; omega
  have hGeom : checkCoreConvGeom? { c := c, h := h, w := w } { c := cout, h := h / 2, w := w / 2 }
      2 2 2 2 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
    unfold checkCoreConvGeom?
    have hPads : (#[0, 0, 0, 0] : Array Nat).toList = [0, 0, 0, 0] := rfl
    rw [hPads]; dsimp only
    have hNotDw : ((!(2 == 1 && 2 == 1 && 2 == 1 && 2 == 1) && 1 == c && cout == c && c > 1) : Bool) = false := by
      by_cases hc1 : c = 1
      · subst hc1; simp
      · have h1c : (1 == c) = false := beq_false_of_ne (Ne.symm hc1)
        simp [h1c]
    have hOk : h ≥ 2 ∧ w ≥ 2 ∧
        h / 2 = (h - 2) / 2 + 1 ∧ w / 2 = (w - 2) / 2 + 1 ∧
        (h / 2 - 1) * 2 + 2 ≤ h ∧ (w / 2 - 1) * 2 + 2 ≤ w := by omega
    simp only [hNotDw, Nat.add_zero]
    simp [hOk]; omega
  have hWB : coreConvWBShapeOk wTv b? c cout 2 2 false = true := by
    unfold coreConvWBShapeOk
    simp only [Bool.false_eq_true, ↓reduceIte, hwSh, beq_self_eq_true, Bool.true_and]
    cases b? with
    | none => rfl
    | some b => simp [hbSh b rfl]
  have hPair : convShapePairOk x.shape [1, cout, h / 2, w / 2] 2 2 2 2 #[0, 0, 0, 0] 1 = true := by
    rw [hxSh]; rfl
  unfold evalCoreConvVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD outD actDesc hI hO hA
    have hEq1 : inD = { c := c, h := h, w := w } := Option.some.inj (hI.symm.trans hInD)
    have hEq2 : outD = { c := cout, h := h / 2, w := w / 2 } := Option.some.inj (hO.symm.trans hOutD)
    have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
    subst hEq1; subst hEq2; subst hEq3
    rw [hGeom]; dsimp only; rw [hWB]
    simp only [↓reduceIte, effectiveConvBias?]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorValLogical, ConvActDesc.eval]
    exact isF16NaN_q15ToFp16 _
  · rename_i hContra
    exact False.elim (hContra _ _ _ hInD hOutD rfl)

theorem emitPatchifyPackStages_sim
    {baseName : String} :
    ∀ (remStages : Nat) {curVid endVid nextVid nvEnd c h w cEnd hEnd wEnd : Nat}
      {nds : List (IRNode CoreOp)}
      {envCore : Env CoreQuantScalar} {curTv : TensorVal UInt16},
      emitPatchifyPackStages baseName remStages curVid c h w nextVid =
        .ok (nvEnd, endVid, cEnd, hEnd, wEnd, nds) →
      0 < c → 0 < h → 0 < w →
      curVid < nextVid →
      envCore curVid = some (liftFp16Tensor curTv) →
      curTv.shape = [1, c, h, w] →
      ∃ (endTv : TensorVal UInt16) (envCore' : Env CoreQuantScalar),
        runPatchifyPackStages remStages curTv = .ok endTv ∧
        endTv.shape = [1, cEnd, hEnd, wEnd] ∧
        cEnd = c * (4 ^ remStages) ∧
        hEnd = h / (2 ^ remStages) ∧
        wEnd = w / (2 ^ remStages) ∧
        (remStages > 0 → ∀ idx, isF16NaN (endTv.data idx) = false) ∧
        nextVid ≤ nvEnd ∧ endVid < nvEnd ∧
        (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
        envCore' endVid = some (liftFp16Tensor endTv) ∧
        (∀ v, v < nextVid → envCore' v = envCore v) ∧
        (∀ v, nvEnd ≤ v → envCore' v = envCore v) := by
  intro remStages
  induction remStages with
  | zero =>
    intro curVid endVid nextVid nvEnd c h w cEnd hEnd wEnd nds envCore curTv
      hEmit _ _ _ hVidLt hCore hSh
    cases hEmit
    exact ⟨curTv, envCore, rfl, hSh, by simp, by simp, by simp,
      (fun h => by omega), Nat.le_refl _, hVidLt, (fun _ h => by cases h), rfl, hCore,
      (fun _ _ => rfl), (fun _ _ => rfl)⟩
  | succ s ih =>
    intro curVid endVid nextVid nvEnd c h w cEnd hEnd wEnd nds envCore curTv
      hEmit hc hh hw hVidLt hCore hSh
    unfold emitPatchifyPackStages at hEmit
    obtain ⟨hValid, h1⟩ := except_ite_throw_ok hEmit
    dsimp only at h1
    have hCMax : ¬ (4 * c > 65535) := by
      intro hGt
      simp only [hGt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
    simp only [hCMax, ↓reduceIte] at h1
    obtain ⟨⟨nvR, vEnd, cE, hE, wE, ndsR⟩, hRec, hPure⟩ := except_bind_ok h1
    cases hPure
    have hBounds : c ≠ 0 ∧ h ≥ 2 ∧ w ≥ 2 ∧ h % 2 = 0 ∧ w % 2 = 0 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
        decide_eq_false_iff_not] at hValid
      omega
    have h4cLe : 4 * c ≤ 65535 := by omega
    let pW := mkPatchifyPackWeight c
    let pWords := Array.ofFn (n := shapeProd pW.shape) fun idx => pW.data idx
    let pBytes := f16WordsToBytes pWords
    have hPwPos : ([4 * c, c, 2, 2] : List Nat).all (· > 0) = true := by simp [hc]
    have hPwSz : pBytes.size = 2 * shapeProd [4 * c, c, 2, 2] := by
      simp only [pBytes, f16WordsToBytes_size, pWords, Array.size_ofFn]; rfl
    have hPwEq : TensorVal.mk [4 * c, c, 2, 2]
        (fun idx => (f16BytesToWords pBytes).getD idx.val 0x0000) = pW := by
      apply tensorVal_ext_u16 (show [4 * c, c, 2, 2] = pW.shape from rfl)
      intro i h1' h2'
      dsimp only [pBytes, pWords]
      rw [f16BytesToWords_f16WordsToBytes]
      have hILt : i < (Array.ofFn (n := shapeProd pW.shape) fun idx => pW.data idx).size := by
        simpa [Array.size_ofFn] using h2'
      change (if h : i < _ then _ else _) = pW.data ⟨i, h2'⟩
      rw [dite_eq_left hILt]; simp
    have hWNd := evalCoreConstNode_sim envCore s!"{baseName}_pw_{s}" pBytes [4 * c, c, 2, 2] nextVid hPwPos hPwSz
    rw [hPwEq] at hWNd
    obtain ⟨nextTv, hConvEv, hNextSh, hNextNN⟩ :=
      evalCoreConvVal_patchify_2x2_exists (wTv := pW) (b? := none) hc (by omega)
        ⟨hBounds.2.1, hBounds.2.2.2.1⟩ ⟨hBounds.2.2.1, hBounds.2.2.2.2⟩
        hSh rfl (fun _ h => by cases h)
    let env1 := Env.set envCore nextVid (liftFp16Tensor pW)
    have hCNd : evalNode onnxCoreQuantSem env1 {
        name := s!"{baseName}_pack_{s}", op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 false .none,
        inputs := #[curVid, nextVid],
        outputs := #[(nextVid + 1, { shape := #[1, 4 * c, h / 2, w / 2], dtype := .fp16 })]
      } = some (Env.set env1 (nextVid + 1) (liftFp16Tensor nextTv)) := by
      apply evalSingleOutputNode_sem onnxCoreQuantSem env1 _
        [liftFp16Tensor curTv, liftFp16Tensor pW] (nextVid + 1) _ nextTv rfl
      · simp only [lookupAll, env1, Env.set_ne envCore nextVid _ curVid (Nat.ne_of_lt hVidLt),
          hCore, Env.set_eq]
      · simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
          unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hConvEv]
        rfl
      · simpa using hNextSh
    let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor nextTv)
    obtain ⟨endTv, env3, hRunR, hEndSh, hCEq, hHEq, hWEq, hNNR, hLeR, hEndLt, hNoLR, hEvR, hCoreR, hLoR, hHiR⟩ :=
      ih hRec (by omega) (by omega) (by omega)
        (Nat.lt_succ_self (nextVid + 1)) (Env.set_eq env1 (nextVid + 1) _) hNextSh
    have hRunFull : runPatchifyPackStages (s + 1) curTv = .ok endTv := by
      unfold runPatchifyPackStages
      rw [hSh]; dsimp only
      simp only [hValid, hCMax, Bool.false_eq_true, ↓reduceIte]
      change (match evalCoreConvVal 2 2 2 2 #[0, 0, 0, 0] 1 .none curTv pW none
          { shape := #[1, 4 * c, h / 2, w / 2], dtype := .fp16 } with
        | some [next] => runPatchifyPackStages s next | _ => _) = .ok endTv
      rw [hConvEv]; exact hRunR
    refine ⟨endTv, env3, hRunFull, hEndSh, ?_, ?_, ?_, ?_, by omega, hEndLt, ?_, ?_, hCoreR, ?_, ?_⟩
    · rw [hCEq, Nat.pow_succ]; rw [Nat.mul_comm 4 c, Nat.mul_assoc]; simp [Nat.mul_comm]
    · rw [hHEq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · rw [hWEq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · intro _
      cases s with
      | zero =>
        simp [runPatchifyPackStages] at hRunR; subst hRunR; exact hNextNN
      | succ s' => exact hNNR (Nat.zero_lt_succ s')
    · intro nd hMem a
      rcases List.mem_cons.mp hMem with rfl | hm1
      · intro h; cases h
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · intro h; cases h
        · exact hNoLR nd hm2 a
    · unfold evalNodes; rw [hWNd]; dsimp only
      unfold evalNodes; dsimp only [env1] at hCNd; rw [hCNd]; exact hEvR
    · intro v hv
      rw [hLoR v (by omega), Env.set_ne env1 (nextVid + 1) _ v (by omega)]
      dsimp only [env1]; exact Env.set_ne envCore nextVid _ v (by omega)
    · intro v hv
      rw [hHiR v hv, Env.set_ne env1 (nextVid + 1) _ v (by omega)]
      dsimp only [env1]; exact Env.set_ne envCore nextVid _ v (by omega)

end Vane.Proofs.E2E
