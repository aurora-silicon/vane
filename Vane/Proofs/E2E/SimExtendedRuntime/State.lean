module

import all Vane.Frontend.Lower
public import Vane.Proofs.E2E.SimExtendedHelpers.StateRel

public section

/-!
# SimExtendedRuntime.State (`Vane.Proofs.E2E.SimExtendedRuntime.State`)

Shared state-update helpers for new activations and symbolic views, split from `SimExtendedRuntime`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

theorem shapeProd_pos_of_all_pos : ∀ (sh : List Nat), sh.all (· > 0) = true → 0 < shapeProd sh
  | [], _ => Nat.zero_lt_one
  | a :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [shapeProd]; exact Nat.mul_pos h.1 (shapeProd_pos_of_all_pos r h.2)

theorem expand_match4_split {α : Type} {paddedIn outShape : List Nat}
    {k : ((Nat × Nat × Nat) × (Nat × Nat × Nat)) → Except String α} {msg : String} {v : α}
    (h : (match paddedIn, outShape with
          | [1, c0, h0, w0], [1, c1, h1, w1] => pure ((c0, h0, w0), (c1, h1, w1)) >>= k
          | [c0, h0, w0], [c1, h1, w1] => pure ((c0, h0, w0), (c1, h1, w1)) >>= k
          | [1, c0], [1, c1] => pure ((c0, 1, 1), (c1, 1, 1)) >>= k
          | [h0, w0], [h1, w1] => pure ((1, h0, w0), (1, h1, w1)) >>= k
          | _, _ => throw msg >>= k) = Except.ok v) :
    ∃ c0 h0 w0 c1 h1 w1,
      ((paddedIn = [1, c0, h0, w0] ∧ outShape = [1, c1, h1, w1]) ∨
       (paddedIn = [c0, h0, w0] ∧ outShape = [c1, h1, w1]) ∨
       (h0 = 1 ∧ w0 = 1 ∧ h1 = 1 ∧ w1 = 1 ∧ paddedIn = [1, c0] ∧ outShape = [1, c1]) ∨
       (c0 = 1 ∧ c1 = 1 ∧ paddedIn = [h0, w0] ∧ outShape = [h1, w1])) ∧
      k ((c0, h0, w0), (c1, h1, w1)) = Except.ok v := by
  split at h
  · exact ⟨_, _, _, _, _, _, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, _, _, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
  · exact ⟨_, _, _, _, _, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)), h⟩
  · exact ⟨_, _, _, _, _, _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)), h⟩
  · cases h

-- ============================================================================
-- 1. Shared State-Update Helpers for New Activations & Symbolic Views
-- ============================================================================

theorem lowerStateRel_add_mp_act
    {st : LowerState} {evalSt : OnnxEvalState} {envCore envCore' : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {outVid nv1 : ValueId} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hLe : st.nextVid ≤ nv1)
    (hOutLt : outVid < nv1)
    (hYSh : yOnnx.shape = outShape)
    (hDims : (onnxShapeToDims? outShape).isSome = true)
    (hOutCore : envCore' outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))
    (hPresLo : ∀ v, v < st.nextVid → envCore' v = envCore v)
    (hFreshHi : ∀ v, nv1 ≤ v → envCore' v = none) :
    LowerStateRel
      { st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }
      { evalSt with env := (outName, yOnnx) :: evalSt.env }
      envCore' := by
  have hNeMp : ∀ nm vid sh isC, lookupLowerMap st.mp nm = some (vid, sh, isC) → outName ≠ nm := by
    intro nm vid sh isC hLu hEq; subst hEq
    obtain ⟨_, tv, hO, _, _, _⟩ := hRel.mpValid outName vid sh isC hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSt : ∀ nm e, lookupStaticFp16 st.staticFp16 nm = some e → outName ≠ nm := by
    intro nm e hLu hEq; subst hEq
    have hO := hRel.staticValid outName e hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSv : ∀ nm sv, lookupSymView st.symViews nm = some sv → outName ≠ nm := by
    intro nm sv hLu hEq; subst hEq
    obtain ⟨_, hO, _, _⟩ := hRel.symValid outName sv hLu
    rw [hFreshEnv] at hO; cases hO
  refine {
    fp16InitsEq := hRel.fp16InitsEq
    quantInitsEq := hRel.quantInitsEq
    int64InitsEq := hRel.int64InitsEq
    f32InitsEq := hRel.f32InitsEq
    deqRel := hRel.deqRel.mono hLe hPresLo
    envDom := fun nm => by
      by_cases hEq : outName = nm
      · subst hEq; simp [lookupLowerMap, onnxValEnvLookup]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simpa [lookupLowerMap, onnxValEnvLookup, hNe] using hRel.envDom nm
    mpValid := fun nm vid sh isC hLu => by
      unfold lookupLowerMap at hLu
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        exact ⟨hOutLt, yOnnx, by simp [onnxValEnvLookup], by simpa using hOutCore, hYSh, fun _ => hDims⟩
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
        obtain ⟨hLt, tv0, hO0, hC0, hSh0, hD0⟩ := hRel.mpValid nm vid sh isC hLu
        exact ⟨Nat.lt_of_lt_of_le hLt hLe, tv0, by simpa [onnxValEnvLookup, hNe] using hO0,
          (hPresLo vid hLt).trans hC0, hSh0, hD0⟩
    freshCore := hFreshHi
    staticValid := fun nm e hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSt nm e hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e hLu
    symValid := fun nm sv hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv hLu)
      obtain ⟨tv0, hO0, hV0, hNoI0⟩ := hRel.symValid nm sv hLu
      exact ⟨tv0, by simpa [onnxValEnvLookup, hNe] using hO0, hV0.mono hLe hPresLo, hNoI0⟩
    fp16InitsMatch := initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv
    constSpecsMatch := initEnvMatch_cons_fresh hRel.constSpecsMatch hFreshEnv
  }

theorem allNonNaNExt_add_mp_act
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {outVid nv1 : ValueId} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hNN : AllNonNaNExt st evalSt)
    (hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    AllNonNaNExt
      { st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }
      { evalSt with env := (outName, yOnnx) :: evalSt.env } := by
  refine ⟨fun nm vid sh hLu => ?_, fun nm sv hSv => ?_⟩
  · unfold lookupLowerMap at hLu
    by_cases hEq : outName = nm
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      exact ⟨yOnnx, by simp [onnxValEnvLookup], hYNN⟩
    · have hNe : (outName == nm) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
      simpa [onnxValEnvLookup, hNe] using hNN.1 nm vid sh hLu
  · obtain ⟨_, hO0, _, _⟩ := hRel.symValid nm sv hSv
    have hNe : outName ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hO0; cases hO0
    simpa [onnxValEnvLookup, beq_false_of_ne hNe] using hNN.2 nm sv hSv

theorem lowerStateRel_add_symView
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {sv : OnnxSymView} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hSvValid : SymViewValid sv yOnnx st.nextVid envCore) :
    LowerStateRel
      { st with symViews := (outName, sv) :: st.symViews }
      { evalSt with env := (outName, yOnnx) :: evalSt.env }
      envCore := by
  have hNeMp : ∀ nm vid sh isC, lookupLowerMap st.mp nm = some (vid, sh, isC) → outName ≠ nm := by
    intro nm vid sh isC hLu hEq; subst hEq
    obtain ⟨_, tv, hO, _, _, _⟩ := hRel.mpValid outName vid sh isC hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSt : ∀ nm e, lookupStaticFp16 st.staticFp16 nm = some e → outName ≠ nm := by
    intro nm e hLu hEq; subst hEq
    have hO := hRel.staticValid outName e hLu
    rw [hFreshEnv] at hO; cases hO
  have hNoIOut : onnxFp16InitLookup st.fp16Inits outName = none := by
    cases hX : onnxFp16InitLookup st.fp16Inits outName with
    | none => rfl
    | some sp =>
      have hEqLu : ∀ l nm, onnxFp16InitLookup l nm = lookupOnnxInitSpec l nm := by
        intro l nm; induction l with | nil => rfl | cons a r ih => simp [onnxFp16InitLookup, lookupOnnxInitSpec, ih]
      have hO := hRel.fp16InitsMatch outName sp (by rw [← hEqLu]; exact hX)
      rw [hFreshEnv] at hO; cases hO
  refine {
    fp16InitsEq := hRel.fp16InitsEq
    quantInitsEq := hRel.quantInitsEq
    int64InitsEq := hRel.int64InitsEq
    f32InitsEq := hRel.f32InitsEq
    deqRel := hRel.deqRel
    envDom := fun nm => by
      by_cases hEq : outName = nm
      · subst hEq; simp [lookupSymView, onnxValEnvLookup]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simpa [lookupSymView, onnxValEnvLookup, hNe] using hRel.envDom nm
    mpValid := fun nm vid sh isC hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm vid sh isC hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.mpValid nm vid sh isC hLu
    freshCore := hRel.freshCore
    staticValid := fun nm e hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSt nm e hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e hLu
    symValid := fun nm sv0 hSv0 => by
      unfold lookupSymView at hSv0
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSv0
        subst hSv0
        exact ⟨yOnnx, by simp [onnxValEnvLookup], hSvValid, hNoIOut⟩
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSv0
        obtain ⟨tv0, hO0, hV0, hNoI0⟩ := hRel.symValid nm sv0 hSv0
        exact ⟨tv0, by simpa [onnxValEnvLookup, hNe] using hO0, hV0, hNoI0⟩
    fp16InitsMatch := initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv
    constSpecsMatch := initEnvMatch_cons_fresh hRel.constSpecsMatch hFreshEnv
  }

theorem allNonNaNExt_add_symView
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {sv : OnnxSymView} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hNN : AllNonNaNExt st evalSt)
    (hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    AllNonNaNExt
      { st with symViews := (outName, sv) :: st.symViews }
      { evalSt with env := (outName, yOnnx) :: evalSt.env } := by
  refine ⟨fun nm vid sh hLu => ?_, fun nm sv0 hSv0 => ?_⟩
  · obtain ⟨_, _, hO0, _, _, _⟩ := hRel.mpValid nm vid sh false hLu
    have hNe : outName ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hO0; cases hO0
    simpa [onnxValEnvLookup, beq_false_of_ne hNe] using hNN.1 nm vid sh hLu
  · unfold lookupSymView at hSv0
    by_cases hEq : outName = nm
    · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSv0
      exact ⟨yOnnx, by simp [onnxValEnvLookup], hYNN⟩
    · have hNe : (outName == nm) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSv0
      simpa [onnxValEnvLookup, hNe] using hNN.2 nm sv0 hSv0

end Vane.Proofs.E2E
