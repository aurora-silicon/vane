module

import all Vane.Frontend.Lower
import all Vane.Frontend.Onnx
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
public import Vane.Proofs.E2E.SimExtendedOps.Core

public section

/-!
# Extended Ops Alias / Identity / Cast (`Vane.Proofs.E2E.SimExtendedOps.Alias`)

FP16 alias helpers and `Identity`, `Cast`, and `ConstantOfShape` simulation. Split from `Vane.Proofs.E2E.SimExtendedOps`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


private theorem aliasFp16Metadata_rel
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {inName outName : String} {tv : TensorVal UInt16}
    (hInEnv : onnxValEnvLookup evalSt.env inName = some tv)
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none) :
    let (fp16', cSpecs', sFp16') := aliasFp16Metadata st inName outName
    fp16' = (match onnxFp16InitLookup evalSt.fp16Inits inName with
      | some sp => { sp with name := outName } :: evalSt.fp16Inits
      | none => evalSt.fp16Inits) ∧
    InitEnvMatch fp16' ((outName, tv) :: evalSt.env) ∧
    InitEnvMatch cSpecs' ((outName, tv) :: evalSt.env) ∧
    (∀ nm e, lookupStaticFp16 sFp16' nm = some e →
      onnxValEnvLookup ((outName, tv) :: evalSt.env) nm = some e.toTensorVal) ∧
    (∀ nm, (lookupStaticFp16 sFp16' nm).isSome =
      (if nm == outName then (lookupStaticFp16 st.staticFp16 inName).isSome
       else (lookupStaticFp16 st.staticFp16 nm).isSome)) ∧
    (∀ nm sv, lookupSymView st.symViews nm = some sv →
      onnxFp16InitLookup fp16' nm = none) := by
  dsimp only [aliasFp16Metadata]
  have hFpEq : (match onnxFp16InitLookup st.fp16Inits inName with
      | some sp => { sp with name := outName } :: st.fp16Inits
      | none => st.fp16Inits) =
      (match onnxFp16InitLookup evalSt.fp16Inits inName with
      | some sp => { sp with name := outName } :: evalSt.fp16Inits
      | none => evalSt.fp16Inits) := by rw [hRel.fp16InitsEq]
  have hInitHelper : ∀ (inits : List OnnxInitSpec), InitEnvMatch inits evalSt.env →
      InitEnvMatch (match lookupOnnxInitSpec inits inName with
        | some sp => { sp with name := outName } :: inits
        | none => inits) ((outName, tv) :: evalSt.env) := by
    intro inits hI
    cases hLu : lookupOnnxInitSpec inits inName with
    | none => exact initEnvMatch_cons_fresh hI hFreshEnv
    | some sp =>
      have hSpTv : tv = { shape := sp.shape, data := fun idx => (f16BytesToWords sp.fp16Bytes).getD idx.val 0x0000 } :=
        Option.some.inj (hInEnv.symm.trans (hI inName sp hLu))
      intro nm s hS
      unfold lookupOnnxInitSpec at hS
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hS
        subst hS
        simp only [onnxValEnvLookup, beq_self_eq_true, ↓reduceIte, hSpTv]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hS
        exact initEnvMatch_cons_fresh hI hFreshEnv nm s hS
  have hOnnxFpEq : ∀ inits nm, onnxFp16InitLookup inits nm = lookupOnnxInitSpec inits nm := by
    intro inits nm; induction inits with
    | nil => rfl
    | cons a r ih => simp [onnxFp16InitLookup, lookupOnnxInitSpec, ih]
  refine ⟨hFpEq, by rw [hOnnxFpEq]; exact hInitHelper st.fp16Inits hRel.fp16InitsMatch,
    hInitHelper st.constSpecs hRel.constSpecsMatch, ?_, ?_, ?_⟩
  · intro nm e hE
    cases hStIn : lookupStaticFp16 st.staticFp16 inName with
    | none =>
      rw [hStIn] at hE
      have hOld := hRel.staticValid nm e hE
      have hNe : outName ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hOld; cases hOld
      simpa [onnxValEnvLookup, beq_false_of_ne hNe] using hOld
    | some eIn =>
      rw [hStIn] at hE
      have hTvEq : tv = eIn.toTensorVal :=
        Option.some.inj (hInEnv.symm.trans (hRel.staticValid inName eIn hStIn))
      unfold lookupStaticFp16 at hE
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hE
        subst hE
        simp only [onnxValEnvLookup, beq_self_eq_true, ↓reduceIte, hTvEq]; rfl
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hE
        simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e hE
  · intro nm
    cases hStIn : lookupStaticFp16 st.staticFp16 inName with
    | none =>
      by_cases hEq : nm = outName
      · subst hEq
        have hNone : lookupStaticFp16 st.staticFp16 nm = none := by
          cases hX : lookupStaticFp16 st.staticFp16 nm with
          | none => rfl
          | some e => have := hRel.staticValid nm e hX; rw [hFreshEnv] at this; cases this
        simp [hNone]
      · simp [beq_false_of_ne hEq]
    | some eIn =>
      by_cases hEq : nm = outName
      · subst hEq; simp [lookupStaticFp16]
      · simp [lookupStaticFp16, beq_false_of_ne hEq, beq_false_of_ne (Ne.symm hEq)]
  · intro nm sv hSv
    obtain ⟨_, hO, _, hNoI⟩ := hRel.symValid nm sv hSv
    have hNe : outName ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hO; cases hO
    cases onnxFp16InitLookup st.fp16Inits inName with
    | none => exact hNoI
    | some sp => simpa [onnxFp16InitLookup, beq_false_of_ne hNe] using hNoI


private theorem lowerAliasFp16_rel
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {inName outName : String} {st' : LowerState}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hBranch :
      (∃ vid sh isC, lookupLowerMap st.mp inName = some (vid, sh, isC) ∧
        (match aliasFp16Metadata st inName outName with
        | (fp16', cSpecs', sFp16') =>
          st' = { st with fp16Inits := fp16', constSpecs := cSpecs', staticFp16 := sFp16',
                          mp := (outName, vid, sh, isC) :: st.mp })) ∨
      (∃ e, lookupLowerMap st.mp inName = none ∧ lookupStaticFp16 st.staticFp16 inName = some e ∧
        (match aliasFp16Metadata st inName outName with
        | (fp16', cSpecs', _) =>
          st' = { st with fp16Inits := fp16', constSpecs := cSpecs',
                          staticFp16 := (outName, { e with name := outName }) :: st.staticFp16 })) ∨
      (∃ sv, lookupLowerMap st.mp inName = none ∧ lookupStaticFp16 st.staticFp16 inName = none ∧
        lookupSymView st.symViews inName = some sv ∧
        st' = { st with symViews := (outName, sv) :: st.symViews })) :
    ∃ (tv : TensorVal UInt16),
      onnxValEnvLookup evalSt.env inName = some tv ∧
      let fp16' := match onnxFp16InitLookup evalSt.fp16Inits inName with
        | some sp => { sp with name := outName } :: evalSt.fp16Inits
        | none => evalSt.fp16Inits
      let evalSt' := { evalSt with env := (outName, tv) :: evalSt.env, fp16Inits := fp16' }
      LowerStateRel st' evalSt' envCore ∧
      (AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt') := by
  have hNeMp : ∀ nm vid sh isC, lookupLowerMap st.mp nm = some (vid, sh, isC) → outName ≠ nm := by
    intro nm vid sh isC hLu hEq; subst hEq
    obtain ⟨_, tv, hO, _, _, _⟩ := hRel.mpValid outName vid sh isC hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSv : ∀ nm sv, lookupSymView st.symViews nm = some sv → outName ≠ nm := by
    intro nm sv hLu hEq; subst hEq
    obtain ⟨_, hO, _, _⟩ := hRel.symValid outName sv hLu
    rw [hFreshEnv] at hO; cases hO
  rcases hBranch with ⟨vid, sh, isC, hMp, rfl⟩ | ⟨e, _, hSt, rfl⟩ | ⟨sv, _, _, hSv, rfl⟩
  · obtain ⟨hLt, tv, hOIn, hCoreIn, hShIn, hDimsIn⟩ := hRel.mpValid inName vid sh isC hMp
    obtain ⟨hFpEq, hFpM, hCsM, hStV, hStDom, hSymNoI⟩ := aliasFp16Metadata_rel hRel hOIn hFreshEnv
    refine ⟨tv, hOIn, ?_, ?_⟩
    · refine {
        fp16InitsEq := hFpEq
        quantInitsEq := hRel.quantInitsEq
        int64InitsEq := hRel.int64InitsEq
        f32InitsEq := hRel.f32InitsEq
        deqRel := hRel.deqRel
        envDom := fun nm => by
          by_cases hEq : outName = nm
          · subst hEq; simp [lookupLowerMap, onnxValEnvLookup]
          · have hNe : (outName == nm) = false := beq_false_of_ne hEq
            have hNe' : (nm == outName) = false := beq_false_of_ne (Ne.symm hEq)
            simpa [lookupLowerMap, onnxValEnvLookup, hNe, hStDom nm, hNe'] using hRel.envDom nm
        mpValid := fun nm v s ic hLu => by
          unfold lookupLowerMap at hLu
          by_cases hEq : outName = nm
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
            rcases hLu with ⟨rfl, rfl, rfl⟩
            exact ⟨hLt, tv, by simp [onnxValEnvLookup], hCoreIn, hShIn, hDimsIn⟩
          · have hNe : (outName == nm) = false := beq_false_of_ne hEq
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
            simpa [onnxValEnvLookup, hNe] using hRel.mpValid nm v s ic hLu
        freshCore := hRel.freshCore
        staticValid := hStV
        symValid := fun nm sv0 hSv0 => by
          have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv0 hSv0)
          obtain ⟨tv0, hO0, hV0, _⟩ := hRel.symValid nm sv0 hSv0
          exact ⟨tv0, by simpa [onnxValEnvLookup, hNe] using hO0, hV0, hSymNoI nm sv0 hSv0⟩
        fp16InitsMatch := hFpM
        constSpecsMatch := hCsM
      }
    · intro hNN
      refine ⟨fun nm v s hLu => ?_, fun nm sv0 hSv0 => ?_⟩
      · unfold lookupLowerMap at hLu
        by_cases hEq : outName = nm
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 inName vid sh hMp
          have hEqTv : tv0 = tv := Option.some.inj (hO0.symm.trans hOIn)
          subst hEqTv
          exact ⟨tv0, by simp [onnxValEnvLookup], hNN0⟩
        · have hNe : (outName == nm) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
          simpa [onnxValEnvLookup, hNe] using hNN.1 nm v s hLu
      · have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv0 hSv0)
        simpa [onnxValEnvLookup, hNe] using hNN.2 nm sv0 hSv0
  · have hOIn := hRel.staticValid inName e hSt
    obtain ⟨hFpEq, hFpM, hCsM, _, _, hSymNoI⟩ := aliasFp16Metadata_rel hRel hOIn hFreshEnv
    let e' : OnnxStaticFp16Entry := { e with name := outName }
    have hE'Tv : e'.toTensorVal = e.toTensorVal := rfl
    refine ⟨e.toTensorVal, hOIn, ?_, ?_⟩
    · refine {
        fp16InitsEq := hFpEq
        quantInitsEq := hRel.quantInitsEq
        int64InitsEq := hRel.int64InitsEq
        f32InitsEq := hRel.f32InitsEq
        deqRel := hRel.deqRel
        envDom := fun nm => by
          by_cases hEq : outName = nm
          · subst hEq; simp [lookupStaticFp16, onnxValEnvLookup]
          · have hNe : (outName == nm) = false := beq_false_of_ne hEq
            simpa [lookupStaticFp16, onnxValEnvLookup, hNe] using hRel.envDom nm
        mpValid := fun nm v s ic hLu => by
          have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm v s ic hLu)
          simpa [onnxValEnvLookup, hNe] using hRel.mpValid nm v s ic hLu
        freshCore := hRel.freshCore
        staticValid := fun nm e0 hLu => by
          unfold lookupStaticFp16 at hLu
          by_cases hEq : outName = nm
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
            subst hLu
            simp only [onnxValEnvLookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
            exact hE'Tv.symm
          · have hNe : (outName == nm) = false := beq_false_of_ne hEq
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
            simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e0 hLu
        symValid := fun nm sv0 hSv0 => by
          have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv0 hSv0)
          obtain ⟨tv0, hO0, hV0, _⟩ := hRel.symValid nm sv0 hSv0
          exact ⟨tv0, by simpa [onnxValEnvLookup, hNe] using hO0, hV0, hSymNoI nm sv0 hSv0⟩
        fp16InitsMatch := hFpM
        constSpecsMatch := hCsM
      }
    · intro hNN
      refine ⟨fun nm v s hLu => by
          have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm v s false hLu)
          simpa [onnxValEnvLookup, hNe] using hNN.1 nm v s hLu,
        fun nm sv0 hSv0 => by
          have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv0 hSv0)
          simpa [onnxValEnvLookup, hNe] using hNN.2 nm sv0 hSv0⟩
  · obtain ⟨tv, hOIn, hVIn, hNoIIn⟩ := hRel.symValid inName sv hSv
    have hNoIInEval : onnxFp16InitLookup evalSt.fp16Inits inName = none := by
      rw [← hRel.fp16InitsEq]; exact hNoIIn
    have hNoIOut : onnxFp16InitLookup st.fp16Inits outName = none := by
      cases hX : onnxFp16InitLookup st.fp16Inits outName with
      | none => rfl
      | some sp =>
        have hO := hRel.fp16InitsMatch outName sp (by
          have : ∀ l nm, onnxFp16InitLookup l nm = lookupOnnxInitSpec l nm := by
            intro l nm; induction l with | nil => rfl | cons a r ih => simp [onnxFp16InitLookup, lookupOnnxInitSpec, ih]
          rw [← this]; exact hX)
        rw [hFreshEnv] at hO; cases hO
    refine ⟨tv, hOIn, ?_, ?_⟩
    · simp only [hNoIInEval]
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
        mpValid := fun nm v s ic hLu => by
          have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm v s ic hLu)
          simpa [onnxValEnvLookup, hNe] using hRel.mpValid nm v s ic hLu
        freshCore := hRel.freshCore
        staticValid := fun nm e0 hLu => by
          have hOld := hRel.staticValid nm e0 hLu
          have hNe : outName ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hOld; cases hOld
          simpa [onnxValEnvLookup, beq_false_of_ne hNe] using hOld
        symValid := fun nm sv0 hSv0 => by
          unfold lookupSymView at hSv0
          by_cases hEq : outName = nm
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSv0
            subst hSv0
            exact ⟨tv, by simp [onnxValEnvLookup], hVIn, hNoIOut⟩
          · have hNe : (outName == nm) = false := beq_false_of_ne hEq
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSv0
            obtain ⟨tv0, hO0, hV0, hNo0⟩ := hRel.symValid nm sv0 hSv0
            exact ⟨tv0, by simpa [onnxValEnvLookup, hNe] using hO0, hV0, hNo0⟩
        fp16InitsMatch := initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv
        constSpecsMatch := initEnvMatch_cons_fresh hRel.constSpecsMatch hFreshEnv
      }
    · intro hNN
      refine ⟨fun nm v s hLu => by
          have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm v s false hLu)
          simpa [onnxValEnvLookup, hNe] using hNN.1 nm v s hLu,
        fun nm sv0 hSv0 => by
          unfold lookupSymView at hSv0
          by_cases hEq : outName = nm
          · subst hEq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSv0
            subst hSv0
            obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 inName sv hSv
            have hEqTv : tv0 = tv := Option.some.inj (hO0.symm.trans hOIn)
            subst hEqTv
            exact ⟨tv0, by simp [onnxValEnvLookup], hNN0⟩
          · have hNe : (outName == nm) = false := beq_false_of_ne hEq
            simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSv0
            simpa [onnxValEnvLookup, hNe] using hNN.2 nm sv0 hSv0⟩


theorem lowerIdentity_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Identity")
    (hStep : lowerIdentity st nd = .ok st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerIdentity at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  obtain ⟨hAt, h2⟩ := except_ite_throw_any h1
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  cases hMp : lookupLowerMap st.mp nd.inputs[0]! with
  | some p =>
    rcases p with ⟨vid, sh, isC⟩
    simp only [hMp] at h2; cases h2
    obtain ⟨tv, hOIn, hRel', hNN'⟩ := lowerAliasFp16_rel hRel hFreshEnv (Or.inl ⟨vid, sh, isC, hMp, rfl⟩)
    exact lowerOnnxNodeExtResult_zero_nodes (by
      unfold evalOnnxNodeExtended evalOnnxIdentity
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hIO, hAt, hOIn]; rfl) hRel' hNN'
  | none =>
    simp only [hMp] at h2
    cases hSt : lookupStaticFp16 st.staticFp16 nd.inputs[0]! with
    | some e =>
      simp only [hSt] at h2; cases h2
      obtain ⟨tv, hOIn, hRel', hNN'⟩ := lowerAliasFp16_rel hRel hFreshEnv (Or.inr (Or.inl ⟨e, hMp, hSt, rfl⟩))
      exact lowerOnnxNodeExtResult_zero_nodes (by
        unfold evalOnnxNodeExtended evalOnnxIdentity
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hIO, hAt, hOIn]; rfl) hRel' hNN'
    | none =>
      simp only [hSt] at h2
      cases hSv : lookupSymView st.symViews nd.inputs[0]! with
      | some sv =>
        simp only [hSv] at h2; cases h2
        obtain ⟨tv, hOIn, hRel', hNN'⟩ := lowerAliasFp16_rel hRel hFreshEnv (Or.inr (Or.inr ⟨sv, hMp, hSt, hSv, rfl⟩))
        exact lowerOnnxNodeExtResult_zero_nodes (by
          unfold evalOnnxNodeExtended evalOnnxIdentity
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hIO, hAt, hOIn]; rfl) hRel' hNN'
      | none =>
        simp only [hSv] at h2
        have hEnvNone : onnxValEnvLookup evalSt.env nd.inputs[0]! = none := by
          have hDom0 := hRel.envDom nd.inputs[0]!
          simp only [hMp, hSt, hSv, Option.isSome_none, Bool.or_false] at hDom0
          exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hDom0.symm)
        cases hI64 : onnxInt64EnvLookup st.int64Inits nd.inputs[0]! with
        | some s =>
          simp only [hI64] at h2; cases h2
          have hI64E : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = some s := by
            rw [← hRel.int64InitsEq]; exact hI64
          have hEval : evalOnnxNodeExtended opset evalSt nd =
              .ok { evalSt with int64Inits := (nd.outputs[0]!, { s with name := nd.outputs[0]! }) :: evalSt.int64Inits } := by
            unfold evalOnnxNodeExtended evalOnnxIdentity
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hIO, hAt, hEnvNone, hI64E]
          rw [← hRel.int64InitsEq] at hEval
          exact lowerOnnxNodeExtResult_zero_nodes hEval
            (lowerStateRel_update_static_tables hRel _ st.f32Inits st.quantInits |>
              fun h => by simpa [hRel.f32InitsEq, hRel.quantInitsEq] using h) id
        | none =>
          simp only [hI64] at h2
          have hI64E : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = none := by
            rw [← hRel.int64InitsEq]; exact hI64
          cases hQ : onnxQuantInitLookup st.quantInits nd.inputs[0]! with
          | some q =>
            simp only [hQ] at h2; cases h2
            have hQE : onnxQuantInitLookup evalSt.quantInits nd.inputs[0]! = some q := by
              rw [← hRel.quantInitsEq]; exact hQ
            have hEval : evalOnnxNodeExtended opset evalSt nd =
                .ok { evalSt with quantInits := (nd.outputs[0]!, { q with name := nd.outputs[0]! }) :: evalSt.quantInits } := by
              unfold evalOnnxNodeExtended evalOnnxIdentity
              simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hOp, hIO, hAt, hEnvNone, hI64E, hQE]
            rw [← hRel.quantInitsEq] at hEval
            exact lowerOnnxNodeExtResult_zero_nodes hEval
              (lowerStateRel_update_static_tables hRel st.int64Inits st.f32Inits _ |>
                fun h => by simpa [hRel.int64InitsEq, hRel.f32InitsEq] using h) id
          | none =>
            simp only [hQ] at h2
            have hQE : onnxQuantInitLookup evalSt.quantInits nd.inputs[0]! = none := by
              rw [← hRel.quantInitsEq]; exact hQ
            cases hF32 : onnxF32EnvLookup st.f32Inits nd.inputs[0]! with
            | some f =>
              simp only [hF32] at h2; cases h2
              have hF32E : onnxF32EnvLookup evalSt.f32Inits nd.inputs[0]! = some f := by
                rw [← hRel.f32InitsEq]; exact hF32
              have hEval : evalOnnxNodeExtended opset evalSt nd =
                  .ok { evalSt with f32Inits := (nd.outputs[0]!, { f with name := nd.outputs[0]! }) :: evalSt.f32Inits } := by
                unfold evalOnnxNodeExtended evalOnnxIdentity
                simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                  hFreshEval, hOp, hIO, hAt, hEnvNone, hI64E, hQE, hF32E]
              rw [← hRel.f32InitsEq] at hEval
              exact lowerOnnxNodeExtResult_zero_nodes hEval
                (lowerStateRel_update_static_tables hRel st.int64Inits _ st.quantInits |>
                  fun h => by simpa [hRel.int64InitsEq, hRel.quantInitsEq] using h) id
            | none =>
              simp only [hF32] at h2
              have hF32E : onnxF32EnvLookup evalSt.f32Inits nd.inputs[0]! = none := by
                rw [← hRel.f32InitsEq]; exact hF32
              cases hD : lookupDeqLowerMap st.deqMp nd.inputs[0]! with
              | none => simp [hD] at h2
              | some d =>
                simp only [hD] at h2; cases h2
                obtain ⟨hDLt, hDE, cout, cin, kh, kw, wDeq, hRest⟩ := hRel.deqRel.2 nd.inputs[0]! d hD
                let dEntry : OnnxDeqWeightEntry := { shape := d.shape, qSpec := d.qSpec, qWeights := d.qWeights }
                have hEval : evalOnnxNodeExtended opset evalSt nd =
                    .ok { evalSt with deqEnv := (nd.outputs[0]!, dEntry) :: evalSt.deqEnv } := by
                  unfold evalOnnxNodeExtended evalOnnxIdentity
                  simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                    hFreshEval, hOp, hIO, hAt, hEnvNone, hI64E, hQE, hF32E, hDE]
                  rfl
                have hDeqRel' : DeqEnvRel st.nextVid ((nd.outputs[0]!, d) :: st.deqMp)
                    ((nd.outputs[0]!, dEntry) :: evalSt.deqEnv) envCore := by
                  refine ⟨fun nm => ?_, fun nm e hLu => ?_⟩
                  · by_cases hEq : nd.outputs[0]! = nm
                    · subst hEq; simp [lookupDeqLowerMap, onnxDeqWeightLookup]
                    · simpa [lookupDeqLowerMap, onnxDeqWeightLookup, beq_false_of_ne hEq] using hRel.deqRel.1 nm
                  · unfold lookupDeqLowerMap at hLu
                    by_cases hEq : nd.outputs[0]! = nm
                    · subst hEq
                      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
                      subst hLu
                      exact ⟨hDLt, by simp [onnxDeqWeightLookup, dEntry], cout, cin, kh, kw, wDeq, hRest⟩
                    · have hNe : (nd.outputs[0]! == nm) = false := beq_false_of_ne hEq
                      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
                      obtain ⟨a, b, c⟩ := hRel.deqRel.2 nm e hLu
                      exact ⟨a, by simpa [onnxDeqWeightLookup, hNe] using b, c⟩
                exact lowerOnnxNodeExtResult_zero_nodes hEval
                  { hRel with deqRel := hDeqRel' } id


theorem lowerCastExtended_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Cast")
    (hStep : lowerCastExtended opset st nd = .ok st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerCastExtended at hStep
  obtain ⟨hOp6, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨toType, hTo, h3⟩ := except_bind_ok h2
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)
  have hFreshParts := isNameBoundInState_false_parts hOutProp.2
  by_cases hToI64 : (toType == (onnxInt64 : Int)) = true
  · simp only [hToI64, ↓reduceIte] at h3
    by_cases hQIn : (onnxQuantInitLookup st.quantInits nd.inputs[0]!).isSome = true
    · simp only [hQIn, ↓reduceIte] at h3
      obtain ⟨⟨_, _, i64', _, _⟩, hCastQ, hPure⟩ := except_bind_ok h3
      cases hPure
      unfold lowerCastQuantToInt64 at hCastQ
      obtain ⟨_, hC1⟩ := except_ite_throw_any hCastQ
      obtain ⟨⟨⟩, hCAttrs, hC2⟩ := except_bind_ok hC1
      obtain ⟨⟨⟩, _, hC3⟩ := except_bind_ok hC2
      obtain ⟨_, hC4⟩ := except_ite_throw_any hC3
      cases hQ : onnxQuantInitLookup st.quantInits nd.inputs[0]! with
      | none => simp [hQ] at hC4
      | some qInit =>
        simp only [hQ] at hC4
        obtain ⟨hFmt, hC5⟩ := except_ite_throw_any hC4
        obtain ⟨hU4, hC6⟩ := except_ite_throw_any hC5
        cases hC6
        have hQE : onnxQuantInitLookup evalSt.quantInits nd.inputs[0]! = some qInit := by
          rw [← hRel.quantInitsEq]; exact hQ
        let vals : Array Int :=
          Array.ofFn (n := shapeProd qInit.shape) fun i => ((qInit.codes.data.getD i.val 0).toNat : Int)
        let i64Spec : OnnxInt64InitSpec := {
          name := nd.outputs[0]!, shape := qInit.shape, values := vals, valuesSize := Array.size_ofFn
        }
        have hEvalQ : evalOnnxCastQuantToInt64 opset evalSt.int64Inits evalSt.quantInits evalSt.env evalSt.deqEnv nd =
            .ok ((nd.outputs[0]!, i64Spec) :: evalSt.int64Inits) := by
          unfold evalOnnxCastQuantToInt64
          simp only [bind, Except.bind, pure, Except.pure, hIO, hCAttrs, hOutProp.1,
            hFreshParts.1, hFreshParts.2.1, hFreshParts.2.2.1, hFreshParts.2.2.2.2,
            Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hQE, hFmt, hU4]
          rfl
        have hEval : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with int64Inits := (nd.outputs[0]!, i64Spec) :: evalSt.int64Inits } := by
          unfold evalOnnxNodeExtended evalOnnxCastExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp6, hIO, hTo, hToI64, hQE, Option.isSome_some, hEvalQ]
        rw [← hRel.int64InitsEq] at hEval
        have hRel' := lowerStateRel_update_static_tables hRel ((nd.outputs[0]!, i64Spec) :: st.int64Inits) st.f32Inits st.quantInits
        conv at hRel' => arg 2; rw [hRel.f32InitsEq, hRel.quantInitsEq]
        exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' id
    · have hQInF : (onnxQuantInitLookup st.quantInits nd.inputs[0]!).isSome = false :=
        Bool.eq_false_iff.mpr hQIn
      simp only [hQInF, Bool.false_eq_true, ↓reduceIte] at h3
      cases hI64 : onnxInt64EnvLookup st.int64Inits nd.inputs[0]! with
      | none => simp [hI64] at h3
      | some s =>
        simp only [hI64] at h3; cases h3
        have hQInEF : (onnxQuantInitLookup evalSt.quantInits nd.inputs[0]!).isSome = false := by
          rw [← hRel.quantInitsEq]; exact hQInF
        have hI64E : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = some s := by
          rw [← hRel.int64InitsEq]; exact hI64
        have hEval : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with int64Inits := (nd.outputs[0]!, { s with name := nd.outputs[0]! }) :: evalSt.int64Inits } := by
          unfold evalOnnxNodeExtended evalOnnxCastExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp6, hIO, hTo, hToI64, hQInEF, hI64E]
        rw [← hRel.int64InitsEq] at hEval
        exact lowerOnnxNodeExtResult_zero_nodes hEval
          (lowerStateRel_update_static_tables hRel _ st.f32Inits st.quantInits |>
            fun h => by simpa [hRel.f32InitsEq, hRel.quantInitsEq] using h) id
  · have hToI64F : (toType == (onnxInt64 : Int)) = false := Bool.eq_false_iff.mpr hToI64
    simp only [hToI64F, Bool.false_eq_true, ↓reduceIte] at h3
    by_cases hToF16 : (toType == (onnxFloat16 : Int)) = true
    · simp only [hToF16, ↓reduceIte] at h3
      cases hMp : lookupLowerMap st.mp nd.inputs[0]! with
      | some p =>
        rcases p with ⟨vid, sh, isC⟩
        simp only [hMp] at h3; cases h3
        obtain ⟨tv, hOIn, hRel', hNN'⟩ := lowerAliasFp16_rel hRel hFreshParts.1 (Or.inl ⟨vid, sh, isC, hMp, rfl⟩)
        exact lowerOnnxNodeExtResult_zero_nodes (by
          unfold evalOnnxNodeExtended evalOnnxCastExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp6, hIO, hTo, hToI64F, hToF16, hOIn]; rfl) hRel' hNN'
      | none =>
        simp only [hMp] at h3
        cases hSt : lookupStaticFp16 st.staticFp16 nd.inputs[0]! with
        | some e =>
          simp only [hSt] at h3; cases h3
          obtain ⟨tv, hOIn, hRel', hNN'⟩ := lowerAliasFp16_rel hRel hFreshParts.1 (Or.inr (Or.inl ⟨e, hMp, hSt, rfl⟩))
          exact lowerOnnxNodeExtResult_zero_nodes (by
            unfold evalOnnxNodeExtended evalOnnxCastExtended
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hOp6, hIO, hTo, hToI64F, hToF16, hOIn]; rfl) hRel' hNN'
        | none =>
          simp only [hSt] at h3
          cases hSv : lookupSymView st.symViews nd.inputs[0]! with
          | some sv =>
            simp only [hSv] at h3; cases h3
            obtain ⟨tv, hOIn, hRel', hNN'⟩ := lowerAliasFp16_rel hRel hFreshParts.1 (Or.inr (Or.inr ⟨sv, hMp, hSt, hSv, rfl⟩))
            exact lowerOnnxNodeExtResult_zero_nodes (by
              unfold evalOnnxNodeExtended evalOnnxCastExtended
              simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hOp, hOp6, hIO, hTo, hToI64F, hToF16, hOIn]; rfl) hRel' hNN'
          | none =>
            simp only [hSv] at h3
            have hEnvNone : onnxValEnvLookup evalSt.env nd.inputs[0]! = none := by
              have hDom0 := hRel.envDom nd.inputs[0]!
              simp only [hMp, hSt, hSv, Option.isSome_none, Bool.or_false] at hDom0
              exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hDom0.symm)
            cases hF32 : onnxF32EnvLookup st.f32Inits nd.inputs[0]! with
            | none => simp [hF32] at h3
            | some fSpec =>
              simp only [hF32] at h3
              obtain ⟨hPos, h4⟩ := except_ite_throw_any h3
              cases h4
              have hF32E : onnxF32EnvLookup evalSt.f32Inits nd.inputs[0]! = some fSpec := by
                rw [← hRel.f32InitsEq]; exact hF32
              let words := fSpec.bits.map f32BitsToF16
              let entry : OnnxStaticFp16Entry := {
                name := nd.outputs[0]!, shape := fSpec.shape, words := words,
                wordsSize := by simp [words, fSpec.bitsSize]
              }
              have hEval : evalOnnxNodeExtended opset evalSt nd =
                  .ok { evalSt with
                    env := (nd.outputs[0]!, entry.toTensorVal) :: evalSt.env
                    fp16Inits := maybeRegisterFp16Init nd.outputs[0]! fSpec.shape words evalSt.fp16Inits } := by
                unfold evalOnnxNodeExtended evalOnnxCastExtended
                simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                  hFreshEval, hOp, hOp6, hIO, hTo, hToI64F, hToF16, hEnvNone, hF32E, hPos]
                rfl
              have hFp16Match' : InitEnvMatch (maybeRegisterFp16Init nd.outputs[0]! fSpec.shape words st.fp16Inits)
                  ((nd.outputs[0]!, entry.toTensorVal) :: evalSt.env) :=
                initEnvMatch_maybeRegisterFp16Init hRel.fp16InitsMatch hFreshParts.1 rfl (fun _ => rfl)
              have hSymNoI : ∀ nm sv, lookupSymView st.symViews nm = some sv →
                  onnxFp16InitLookup (maybeRegisterFp16Init nd.outputs[0]! fSpec.shape words st.fp16Inits) nm = none := by
                intro nm sv hSv0
                obtain ⟨_, hO0, _, hNoI0⟩ := hRel.symValid nm sv hSv0
                have hNe : nd.outputs[0]! ≠ nm := fun hEq => by subst hEq; rw [hFreshParts.1] at hO0; cases hO0
                rw [onnxFp16InitLookup_maybeRegister_ne hNe]; exact hNoI0
              obtain ⟨hRel', hNN'⟩ := lowerStateRel_add_staticFp16 hRel hFreshParts.1 hFp16Match' hSymNoI
              rw [← hRel.fp16InitsEq] at hEval
              exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' hNN'
    · have hToF16F : (toType == (onnxFloat16 : Int)) = false := Bool.eq_false_iff.mpr hToF16
      simp only [hToF16F, Bool.false_eq_true, ↓reduceIte] at h3; cases h3


theorem lowerConstantOfShape_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "ConstantOfShape")
    (hStep : lowerConstantOfShape opset st nd = .ok st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerConstantOfShape at hStep
  obtain ⟨hOp9, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨valAttr?, hValAttr, h3⟩ := except_bind_ok h2
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  cases hShSp : onnxInt64EnvLookup st.int64Inits nd.inputs[0]! with
  | none => simp [hShSp] at h3
  | some shapeSpec =>
    simp only [hShSp] at h3
    obtain ⟨h1D, h4⟩ := except_ite_throw_any h3
    cases hOutSh : parseNonNegInitDims shapeSpec.values.toList with | error e => simp [hOutSh, bind, Except.bind] at h4 | ok outShape =>
    simp only [hOutSh] at h4
    obtain ⟨outShape', hEqSh, h4'⟩ := except_bind_ok h4
    cases hEqSh
    have hShSpE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = some shapeSpec := by
      rw [← hRel.int64InitsEq]; exact hShSp
    cases valAttr? with
    | none =>
      dsimp only at h4'
      obtain ⟨stE, hEvC, hPure⟩ := except_bind_ok h4'; cases hPure
      unfold evalOnnxConstantOfShape at hEvC
      simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte, hValAttr, except_bind_ok_eq,
        LowerState.toEvalState, hShSp, h1D, hOutSh] at hEvC
      obtain ⟨_, hEqO, hEvC⟩ := except_bind_ok hEvC; cases hEqO
      obtain ⟨hPos, hE1⟩ := except_ite_throw_any hEvC
      obtain ⟨hMax, hE2⟩ := except_ite_prop_throw_any hE1
      cases hE2
      let f32Spec : OnnxF32InitSpec := {
        name := nd.outputs[0]!, shape := outShape,
        bits := Array.replicate (shapeProd outShape) (0 : UInt32),
        bitsSize := by simp
      }
      have hEval : evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with f32Inits := (nd.outputs[0]!, f32Spec) :: evalSt.f32Inits } := by
        unfold evalOnnxNodeExtended evalOnnxConstantOfShape
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hOp9, hIO, hValAttr, hShSpE, h1D, hOutSh, hPos, hMax]
        rfl
      rw [← hRel.f32InitsEq] at hEval
      have hRel' := lowerStateRel_update_static_tables hRel st.int64Inits ((nd.outputs[0]!, f32Spec) :: st.f32Inits) st.quantInits
      conv at hRel' => arg 2; rw [hRel.int64InitsEq, hRel.quantInitsEq]
      exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' id
    | some t =>
      dsimp only at h4'
      by_cases hF16 : (t.dataType == onnxFloat16) = true
      · simp only [hF16, ↓reduceIte] at h4'
        obtain ⟨hPos, h5⟩ := except_ite_throw_any h4'
        obtain ⟨hMax, h6⟩ := except_ite_prop_throw_any h5
        obtain ⟨vSpec, hVSpec, h7⟩ := except_bind_ok h6
        obtain ⟨hProd1, h8⟩ := except_ite_throw_any h7
        cases h8
        let fillWord := (f16BytesToWords vSpec.fp16Bytes).getD 0 0x0000
        let words := Array.replicate (shapeProd outShape) fillWord
        let entry : OnnxStaticFp16Entry := {
          name := nd.outputs[0]!, shape := outShape, words := words,
          wordsSize := by simp [words]
        }
        have hTvEq : entry.toTensorVal = mkConstFp16TensorVal outShape fillWord := by
          apply tensorVal_ext_u16 (show entry.toTensorVal.shape = (mkConstFp16TensorVal outShape fillWord).shape from rfl)
          intro i h1' _
          dsimp only [entry, OnnxStaticFp16Entry.toTensorVal, mkConstFp16TensorVal, words]
          change (if h : i < (Array.replicate (shapeProd outShape) fillWord).size then _ else _) = fillWord
          have hi : i < (Array.replicate (shapeProd outShape) fillWord).size := by
            rw [Array.size_replicate]; exact h1'
          rw [dite_eq_left hi]; simp
        have hMaxLe : decide (shapeProd outShape ≤ maxStaticMaterializedElems) = true :=
          decide_eq_true (Nat.le_of_not_lt hMax)
        have hFp16Eq : (if outShape.length ≤ 4 then maybeRegisterFp16Init nd.outputs[0]! outShape words st.fp16Inits else st.fp16Inits) =
            (if (decide (outShape.length ≤ 4) && decide (shapeProd outShape ≤ maxStaticMaterializedElems)) = true then
              maybeRegisterFp16Init nd.outputs[0]! outShape words evalSt.fp16Inits else evalSt.fp16Inits) := by
          rw [hMaxLe, Bool.and_true, hRel.fp16InitsEq]
          by_cases hRk : outShape.length ≤ 4 <;> simp [hRk]
        have hEval : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with
              env := (nd.outputs[0]!, entry.toTensorVal) :: evalSt.env
              fp16Inits := if outShape.length ≤ 4 then maybeRegisterFp16Init nd.outputs[0]! outShape words st.fp16Inits else st.fp16Inits } := by
          unfold evalOnnxNodeExtended evalOnnxConstantOfShape
          have hNotI64 : (t.dataType == onnxInt64) = false := by
            have hEq := beq_iff_eq.mp hF16; rw [hEq]; show (10 == 7) = false; rfl
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp9, hIO, hValAttr, hShSpE, h1D, hOutSh, hNotI64, hF16, hPos, hVSpec, hProd1]
          rw [hTvEq, hFp16Eq]
        have hFp16Match' : InitEnvMatch
            (if outShape.length ≤ 4 then maybeRegisterFp16Init nd.outputs[0]! outShape words st.fp16Inits else st.fp16Inits)
            ((nd.outputs[0]!, entry.toTensorVal) :: evalSt.env) := by
          by_cases hRk : outShape.length ≤ 4
          · simp only [hRk, ↓reduceIte]
            exact initEnvMatch_maybeRegisterFp16Init hRel.fp16InitsMatch hFreshEnv rfl (fun _ => rfl)
          · simp only [hRk, ↓reduceIte]
            exact initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv
        have hSymNoI : ∀ nm sv, lookupSymView st.symViews nm = some sv →
            onnxFp16InitLookup (if outShape.length ≤ 4 then maybeRegisterFp16Init nd.outputs[0]! outShape words st.fp16Inits else st.fp16Inits) nm = none := by
          intro nm sv hSv0
          obtain ⟨_, hO0, _, hNoI0⟩ := hRel.symValid nm sv hSv0
          have hNe : nd.outputs[0]! ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hO0; cases hO0
          by_cases hRk : outShape.length ≤ 4
          · simp only [hRk, ↓reduceIte]; rw [onnxFp16InitLookup_maybeRegister_ne hNe]; exact hNoI0
          · simp only [hRk, ↓reduceIte]; exact hNoI0
        obtain ⟨hRel', hNN'⟩ := lowerStateRel_add_staticFp16 hRel hFreshEnv hFp16Match' hSymNoI
        exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' hNN'
      · have hF16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr hF16
        simp only [hF16F, Bool.false_eq_true, ↓reduceIte] at h4'
        obtain ⟨stE, hEvC, hPure⟩ := except_bind_ok h4'; cases hPure
        unfold evalOnnxConstantOfShape at hEvC
        simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte, hValAttr, except_bind_ok_eq,
          LowerState.toEvalState, hShSp, h1D, hOutSh] at hEvC
        obtain ⟨_, hEqO, hEvC⟩ := except_bind_ok hEvC; cases hEqO
        have hLift : evalOnnxConstantOfShape opset evalSt nd =
            .ok { evalSt with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits } := by
          unfold evalOnnxConstantOfShape
          simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte, hValAttr, except_bind_ok_eq,
            hShSpE, h1D, hOutSh]
          have hPB : ∀ {α β : Type} (a : α) (f : α → Except String β),
              (pure a >>= f) = f a := fun _ _ => rfl
          rw [hPB]
          by_cases hI64 : (t.dataType == onnxInt64) = true
          · simp only [hI64, ↓reduceIte] at hEvC ⊢
            obtain ⟨⟨vSh, vals⟩, hP, hE1⟩ := except_bind_ok hEvC
            obtain ⟨hV1, hE2⟩ := except_ite_throw_any hE1
            obtain ⟨hMx, hE3⟩ := except_ite_prop_throw_any hE2
            cases hE3
            rw [hP]; simp only [except_bind_ok_eq, hV1, hMx, Bool.false_eq_true, ↓reduceIte,
              hRel.int64InitsEq, hRel.f32InitsEq]; rfl
          · have hI64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr hI64
            simp only [hI64F, hF16F, Bool.false_eq_true, ↓reduceIte] at hEvC ⊢
            by_cases hF32 : (t.dataType == onnxFloat32) = true
            · simp only [hF32, ↓reduceIte] at hEvC ⊢
              obtain ⟨hPos, hE1⟩ := except_ite_throw_any hEvC
              obtain ⟨⟨vSh, bits⟩, hP, hE2⟩ := except_bind_ok hE1
              obtain ⟨hV1, hE3⟩ := except_ite_throw_any hE2
              obtain ⟨hMx, hE4⟩ := except_ite_prop_throw_any hE3
              cases hE4
              simp only [hPos, Bool.false_eq_true, ↓reduceIte]
              rw [hP]; simp only [except_bind_ok_eq, hV1, hMx, Bool.false_eq_true, ↓reduceIte,
                hRel.int64InitsEq, hRel.f32InitsEq]; rfl
            · have hF32F : (t.dataType == onnxFloat32) = false := Bool.eq_false_iff.mpr hF32
              simp only [hF32F, Bool.false_eq_true, ↓reduceIte] at hEvC; cases hEvC
        have hEval : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits } := by
          unfold evalOnnxNodeExtended
          simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hLift]
        exact lowerOnnxNodeExtResult_zero_nodes hEval
          (lowerStateRel_update_static_tables hRel stE.int64Inits stE.f32Inits st.quantInits |>
            fun h => by simpa [hRel.quantInitsEq] using h) id

end Vane.Proofs.E2E
