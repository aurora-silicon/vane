module

public import Vane.Proofs.E2E.SimExtendedHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower
import all Vane.Frontend.Onnx
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX Compile-Time & Constant-Folding Simulation (`Vane.Proofs.E2E.SimExtendedOps`)

Defines `LowerOnnxNodeExtResult` and proves exact 0-CoreIR-node simulation for:
1. `Constant`, `Shape`, `Identity`, extended `Cast`, `ConstantOfShape`
2. All 11 static `INT64` shape-graph ops (`Gather`, `Slice`, `Unsqueeze`, `Squeeze`,
   `Reshape`, `Concat`, `Add`, `Sub`, `Mul`, `Div`, `Expand`)
3. Zero-`Float` compile-time FP16 constant folding (`tryFoldFp16Const_sim`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem except_ite_throw_any_ops {ε β : Type} {c : Bool} {e : ε}
    {k1 : Unit → Except ε β} {k2 : Except ε β} {r : β}
    (h : (if c = true then (throw e >>= k1) else k2) = .ok r) :
    c = false ∧ k2 = .ok r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem except_ite_prop_throw_any_ops {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k1 : Unit → Except ε β} {k2 : Except ε β} {r : β}
    (h : (if p then (throw e >>= k1) else k2) = .ok r) :
    ¬ p ∧ k2 = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

@[simp] private theorem except_bind_ok_ops {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem array_toList_singleton {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    a.toList = [a[0]!] := by
  cases a with
  | mk l =>
    cases l with
    | nil => cases h
    | cons x r =>
      cases r with
      | nil => rfl
      | cons _ _ => cases h

-- ============================================================================
-- 1. Uniform Extended Node Simulation Result
-- ============================================================================

/-- Exact simulation postcondition for one `lowerOnnxNodeExtended` step. -/
@[expose] def LowerOnnxNodeExtResult (opset : Int) (st st' : LowerState)
    (nd : OnnxNode) (coreNds : List (IRNode CoreOp))
    (evalSt : OnnxEvalState) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (evalSt' : OnnxEvalState) (envCore' : Env CoreQuantScalar),
    evalOnnxNodeExtended opset evalSt nd = .ok evalSt' ∧
    evalNodes onnxCoreQuantSem envCore coreNds = some envCore' ∧
    LowerStateRel st' evalSt' envCore' ∧
    (AllNonNaNExt st evalSt →
      evalNodes coreFp16QuantSem envCore coreNds = some envCore' ∧
      AllNonNaNExt st' evalSt')

/-- Helper constructing a 0-CoreIR-node `LowerOnnxNodeExtResult` when only static tables change. -/
theorem lowerOnnxNodeExtResult_zero_nodes
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt evalSt' : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hEval : evalOnnxNodeExtended opset evalSt nd = .ok evalSt')
    (hRel' : LowerStateRel st' evalSt' envCore)
    (hNN : AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt') :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore :=
  ⟨evalSt', envCore, hEval, rfl, hRel', fun h => ⟨rfl, hNN h⟩⟩

/-- Helper updating only `int64Inits` / `f32Inits` / `quantInits` (zero CoreIR nodes). -/
theorem lowerStateRel_update_static_tables
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    (i64' : OnnxInt64InitMap) (f32' : OnnxF32InitMap) (q' : OnnxQuantInitMap) :
    LowerStateRel
      { st with int64Inits := i64', f32Inits := f32', quantInits := q' }
      { evalSt with int64Inits := i64', f32Inits := f32', quantInits := q' }
      envCore :=
  { fp16InitsEq := hRel.fp16InitsEq
    quantInitsEq := rfl
    int64InitsEq := rfl
    f32InitsEq := rfl
    deqRel := hRel.deqRel
    envDom := hRel.envDom
    mpValid := hRel.mpValid
    freshCore := hRel.freshCore
    staticValid := hRel.staticValid
    symValid := hRel.symValid
    fp16InitsMatch := hRel.fp16InitsMatch
    constSpecsMatch := hRel.constSpecsMatch }

/-- Helper adding a fresh static FP16 constant entry (with optional `fp16Inits` update) to `st` and `evalSt`. -/
theorem lowerStateRel_add_staticFp16
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {entry : OnnxStaticFp16Entry} {fp16Inits' : List OnnxInitSpec}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hFp16Match' : InitEnvMatch fp16Inits' ((outName, entry.toTensorVal) :: evalSt.env))
    (hFp16SymNe : ∀ nm sv, lookupSymView st.symViews nm = some sv →
      onnxFp16InitLookup fp16Inits' nm = none) :
    LowerStateRel
      { st with fp16Inits := fp16Inits', staticFp16 := (outName, entry) :: st.staticFp16 }
      { evalSt with fp16Inits := fp16Inits', env := (outName, entry.toTensorVal) :: evalSt.env }
      envCore ∧
    (AllNonNaNExt st evalSt →
      AllNonNaNExt
        { st with fp16Inits := fp16Inits', staticFp16 := (outName, entry) :: st.staticFp16 }
        { evalSt with fp16Inits := fp16Inits', env := (outName, entry.toTensorVal) :: evalSt.env }) := by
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
    obtain ⟨tv, hO, _, _⟩ := hRel.symValid outName sv hLu
    rw [hFreshEnv] at hO; cases hO
  refine ⟨{
    fp16InitsEq := rfl
    quantInitsEq := hRel.quantInitsEq
    int64InitsEq := hRel.int64InitsEq
    f32InitsEq := hRel.f32InitsEq
    deqRel := hRel.deqRel
    envDom := fun nm => by
      by_cases hEq : outName = nm
      · subst hEq
        simp only [lookupStaticFp16, onnxValEnvLookup, beq_self_eq_true, ↓reduceIte,
          Option.isSome_some, Bool.or_true, Bool.true_or]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simpa [lookupStaticFp16, onnxValEnvLookup, hNe] using hRel.envDom nm
    mpValid := fun nm vid sh isC hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm vid sh isC hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.mpValid nm vid sh isC hLu
    freshCore := hRel.freshCore
    staticValid := fun nm e hLu => by
      unfold lookupStaticFp16 at hLu
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
        subst hLu; simp [onnxValEnvLookup]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
        simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e hLu
    symValid := fun nm sv hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv hLu)
      obtain ⟨tv, hO, hV, _⟩ := hRel.symValid nm sv hLu
      exact ⟨tv, by simpa [onnxValEnvLookup, hNe] using hO, hV, hFp16SymNe nm sv hLu⟩
    fp16InitsMatch := hFp16Match'
    constSpecsMatch := initEnvMatch_cons_fresh hRel.constSpecsMatch hFreshEnv
  }, fun hNN => ⟨fun nm vid sh hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm vid sh false hLu)
      simpa [onnxValEnvLookup, hNe] using hNN.1 nm vid sh hLu,
    fun nm sv hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv hLu)
      simpa [onnxValEnvLookup, hNe] using hNN.2 nm sv hLu⟩⟩

-- ============================================================================
-- 2. Compile-Time Ops: `Constant`, `Shape`, `Identity`, `Cast`, `ConstantOfShape`
-- ============================================================================

theorem lowerConstant_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Constant")
    (hStep : lowerConstant opset st nd = .ok st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerConstant at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_ops hStep
  obtain ⟨hAttrSz, h2⟩ := except_ite_throw_any_ops h1
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutMem : nd.outputs[0]! ∈ nd.outputs.toList := by
    rw [array_toList_singleton hOut1]; simp
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! hOutMem).2).1
  dsimp only at h2
  have hScalarArm : ∀ (hNm : nd.attributes[0]!.name = "value_int" ∨
        nd.attributes[0]!.name = "value_ints" ∨
        nd.attributes[0]!.name = "value_float" ∨
        nd.attributes[0]!.name = "value_floats"),
      (do
        let stE ← evalOnnxConstant opset st.toEvalState nd
        pure { st with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits }) = .ok st' →
      LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
    intro hNm hArm
    obtain ⟨stE, hEvC, hPure⟩ := except_bind_ok hArm
    cases hPure
    unfold evalOnnxConstant at hEvC
    simp only [hIO, hAttrSz, Bool.false_eq_true, ↓reduceIte] at hEvC
    have hLift : evalOnnxConstant opset evalSt nd =
        .ok { evalSt with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits } := by
      unfold evalOnnxConstant
      simp only [hIO, hAttrSz, Bool.false_eq_true, ↓reduceIte]
      rcases hNm with hNm | hNm | hNm | hNm
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any_ops hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any_ops hE1
        cases hE2
        simp only [h12, hAT, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any_ops hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any_ops hE1
        cases hE2
        simp only [h12, hAT, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any_ops hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any_ops hE1
        cases hE2
        simp only [h12, hAT, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any_ops hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any_ops hE1
        obtain ⟨hNE, hE3⟩ := except_ite_throw_any_ops hE2
        cases hE3
        simp only [h12, hAT, hNE, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits } := by
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hLift]
    exact lowerOnnxNodeExtResult_zero_nodes hEval
      (lowerStateRel_update_static_tables hRel stE.int64Inits stE.f32Inits st.quantInits |>
        fun h => by simpa [hRel.quantInitsEq] using h) id
  split at h2
  · -- "value"
    rename_i hValName
    obtain ⟨hOp9, h3⟩ := except_ite_prop_throw_any_ops h2
    obtain ⟨hATy, h4⟩ := except_ite_throw_any_ops h3
    cases hT : nd.attributes[0]!.t with
    | none => simp [hT] at h4
    | some t =>
      simp only [hT] at h4
      by_cases hF16 : (t.dataType == onnxFloat16) = true
      · simp only [hF16, ↓reduceIte] at h4
        obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4
        split at h5
        · rename_i hWSz
          cases h5
          let words := f16BytesToWords spec.fp16Bytes
          let entry : OnnxStaticFp16Entry := {
            name := nd.outputs[0]!, shape := spec.shape, words := words, wordsSize := hWSz
          }
          have hSpecName : spec.name = nd.outputs[0]! := by
            unfold parseOnnxInitSpec at hSpec
            obtain ⟨_, hP1⟩ := except_ite_throw_any_ops hSpec
            obtain ⟨_, hP2⟩ := except_ite_throw_any_ops hP1
            obtain ⟨_, hP3⟩ := except_ite_throw_any_ops hP2
            obtain ⟨_, hP4⟩ := except_ite_throw_any_ops hP3
            obtain ⟨_, hP5⟩ := except_ite_prop_throw_any_ops hP4
            dsimp only at hP5
            split at hP5
            · cases hP5
            · split at hP5
              · split at hP5
                · cases hP5
                · simp only [bind, Except.bind, pure, Except.pure] at hP5
                  split at hP5 <;> (cases hP5; try rfl)
              · split at hP5
                · split at hP5
                  · cases hP5
                  · obtain ⟨_, _, hP6⟩ := except_bind_ok hP5
                    split at hP6 <;> (cases hP6; try rfl)
                · cases hP5
          have hEval : evalOnnxNodeExtended opset evalSt nd =
              .ok { evalSt with
                env := (nd.outputs[0]!, entry.toTensorVal) :: evalSt.env
                fp16Inits := spec :: evalSt.fp16Inits } := by
            unfold evalOnnxNodeExtended evalOnnxConstant
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16, hSpec]
            rfl
          have hFp16Match' : InitEnvMatch (spec :: st.fp16Inits)
              ((nd.outputs[0]!, entry.toTensorVal) :: evalSt.env) := by
            intro nm sp hLu
            unfold lookupOnnxInitSpec at hLu
            by_cases hEq : spec.name = nm
            · subst hEq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
              subst hLu
              simp only [onnxValEnvLookup, hSpecName, beq_self_eq_true, ↓reduceIte]
              rfl
            · have hNe : (spec.name == nm) = false := beq_false_of_ne hEq
              simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
              exact initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv nm sp hLu
          have hSymNoInit : ∀ nm sv, lookupSymView st.symViews nm = some sv →
              onnxFp16InitLookup (spec :: st.fp16Inits) nm = none := by
            intro nm sv hSv
            obtain ⟨_, hO, _, hNoI⟩ := hRel.symValid nm sv hSv
            have hNe : spec.name ≠ nm := by
              intro hEq; rw [hSpecName] at hEq; subst hEq; rw [hFreshEnv] at hO; cases hO
            simpa [onnxFp16InitLookup, beq_false_of_ne hNe] using hNoI
          obtain ⟨hRel', hNN'⟩ :=
            lowerStateRel_add_staticFp16 hRel hFreshEnv hFp16Match' hSymNoInit
          rw [← hRel.fp16InitsEq] at hEval
          exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' hNN'
        · cases h5
      · have hF16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr hF16
        simp only [hF16F, Bool.false_eq_true, ↓reduceIte] at h4
        by_cases hI64 : (t.dataType == onnxInt64) = true
        · simp only [hI64, ↓reduceIte] at h4
          obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4; cases h5
          have hEval : evalOnnxNodeExtended opset evalSt nd =
              .ok { evalSt with int64Inits := (nd.outputs[0]!, spec) :: evalSt.int64Inits } := by
            unfold evalOnnxNodeExtended evalOnnxConstant
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16F, hI64, hSpec]
          rw [← hRel.int64InitsEq] at hEval
          exact lowerOnnxNodeExtResult_zero_nodes hEval
            (lowerStateRel_update_static_tables hRel ((nd.outputs[0]!, spec) :: st.int64Inits) st.f32Inits st.quantInits |>
              fun h => by simpa [hRel.f32InitsEq, hRel.quantInitsEq] using h) id
        · have hI64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr hI64
          simp only [hI64F, Bool.false_eq_true, ↓reduceIte] at h4
          by_cases hF32 : (t.dataType == onnxFloat32) = true
          · simp only [hF32, ↓reduceIte] at h4
            obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4; cases h5
            have hEval : evalOnnxNodeExtended opset evalSt nd =
                .ok { evalSt with f32Inits := (nd.outputs[0]!, spec) :: evalSt.f32Inits } := by
              unfold evalOnnxNodeExtended evalOnnxConstant
              simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16F, hI64F, hF32, hSpec]
            rw [← hRel.f32InitsEq] at hEval
            exact lowerOnnxNodeExtResult_zero_nodes hEval
              (lowerStateRel_update_static_tables hRel st.int64Inits ((nd.outputs[0]!, spec) :: st.f32Inits) st.quantInits |>
                fun h => by simpa [hRel.int64InitsEq, hRel.quantInitsEq] using h) id
          · have hF32F : (t.dataType == onnxFloat32) = false := Bool.eq_false_iff.mpr hF32
            simp only [hF32F, Bool.false_eq_true, ↓reduceIte] at h4
            by_cases hQ : isOnnxQuantDataType t.dataType = true
            · simp only [hQ, ↓reduceIte] at h4
              obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4; cases h5
              have hEval : evalOnnxNodeExtended opset evalSt nd =
                  .ok { evalSt with quantInits := (nd.outputs[0]!, spec) :: evalSt.quantInits } := by
                unfold evalOnnxNodeExtended evalOnnxConstant
                simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                  hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16F, hI64F, hF32F, hQ, hSpec]
              rw [← hRel.quantInitsEq] at hEval
              exact lowerOnnxNodeExtResult_zero_nodes hEval
                (lowerStateRel_update_static_tables hRel st.int64Inits st.f32Inits ((nd.outputs[0]!, spec) :: st.quantInits) |>
                  fun h => by simpa [hRel.int64InitsEq, hRel.f32InitsEq] using h) id
            · have hQF : isOnnxQuantDataType t.dataType = false := Bool.eq_false_iff.mpr hQ
              simp only [hQF, Bool.false_eq_true, ↓reduceIte] at h4; cases h4
  · rename_i hNm; exact hScalarArm (Or.inl hNm) h2
  · rename_i hNm; exact hScalarArm (Or.inr (Or.inl hNm)) h2
  · rename_i hNm; exact hScalarArm (Or.inr (Or.inr (Or.inl hNm))) h2
  · rename_i hNm; exact hScalarArm (Or.inr (Or.inr (Or.inr hNm))) h2
  · cases h2

theorem lowerShape_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Shape")
    (hStep : lowerShape opset st nd = .ok st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerShape at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_ops hStep
  obtain ⟨attrs, hAttrs, h2⟩ := except_bind_ok h1
  cases hSh : lookupShapeInLowerState st nd.inputs[0]! with
  | none => simp [hSh] at h2
  | some inShape =>
    simp only [hSh] at h2; cases h2
    have hShEval : lookupShapeInState evalSt nd.inputs[0]! = some inShape := by
      rw [← hRel.lookupShape_eq]; exact hSh
    let r : Int := (inShape.length : Int)
    let sRaw := attrs.start?.getD 0
    let sNorm := if sRaw < 0 then sRaw + r else sRaw
    let startIdx := (clampSliceBound sNorm r).toNat
    let eRaw := attrs.end?.getD r
    let eNorm := if eRaw < 0 then eRaw + r else eRaw
    let endIdx := (clampSliceBound eNorm r).toNat
    let sliced : List Nat :=
      if endIdx <= startIdx then []
      else (inShape.drop startIdx).take (endIdx - startIdx)
    let vals : Array Int := (sliced.map Int.ofNat).toArray
    let spec : OnnxInt64InitSpec := {
      name := nd.outputs[0]!, shape := [vals.size], values := vals,
      valuesSize := by simp [shapeProd]
    }
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with int64Inits := (nd.outputs[0]!, spec) :: evalSt.int64Inits } := by
      unfold evalOnnxNodeExtended evalOnnxShape
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hIO, hAttrs, hShEval]
      rfl
    rw [← hRel.int64InitsEq] at hEval
    have hRel' := lowerStateRel_update_static_tables hRel ((nd.outputs[0]!, spec) :: st.int64Inits) st.f32Inits st.quantInits
    conv at hRel' => arg 2; rw [hRel.f32InitsEq, hRel.quantInitsEq]
    exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' id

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
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_ops hStep
  obtain ⟨hAt, h2⟩ := except_ite_throw_any_ops h1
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
  obtain ⟨hOp6, h1⟩ := except_ite_prop_throw_any_ops hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_ops h1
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
      obtain ⟨_, hC1⟩ := except_ite_throw_any_ops hCastQ
      obtain ⟨⟨⟩, hCAttrs, hC2⟩ := except_bind_ok hC1
      obtain ⟨⟨⟩, _, hC3⟩ := except_bind_ok hC2
      obtain ⟨_, hC4⟩ := except_ite_throw_any_ops hC3
      cases hQ : onnxQuantInitLookup st.quantInits nd.inputs[0]! with
      | none => simp [hQ] at hC4
      | some qInit =>
        simp only [hQ] at hC4
        obtain ⟨hFmt, hC5⟩ := except_ite_throw_any_ops hC4
        obtain ⟨hU4, hC6⟩ := except_ite_throw_any_ops hC5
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
              obtain ⟨hPos, h4⟩ := except_ite_throw_any_ops h3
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
  obtain ⟨hOp9, h1⟩ := except_ite_prop_throw_any_ops hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_ops h1
  obtain ⟨valAttr?, hValAttr, h3⟩ := except_bind_ok h2
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  cases hShSp : onnxInt64EnvLookup st.int64Inits nd.inputs[0]! with
  | none => simp [hShSp] at h3
  | some shapeSpec =>
    simp only [hShSp] at h3
    obtain ⟨h1D, h4⟩ := except_ite_throw_any_ops h3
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
      simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte, hValAttr, except_bind_ok_ops,
        LowerState.toEvalState, hShSp, h1D, hOutSh] at hEvC
      obtain ⟨_, hEqO, hEvC⟩ := except_bind_ok hEvC; cases hEqO
      obtain ⟨hPos, hE1⟩ := except_ite_throw_any_ops hEvC
      obtain ⟨hMax, hE2⟩ := except_ite_prop_throw_any_ops hE1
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
        obtain ⟨hPos, h5⟩ := except_ite_throw_any_ops h4'
        obtain ⟨hMax, h6⟩ := except_ite_prop_throw_any_ops h5
        obtain ⟨vSpec, hVSpec, h7⟩ := except_bind_ok h6
        obtain ⟨hProd1, h8⟩ := except_ite_throw_any_ops h7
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
        simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte, hValAttr, except_bind_ok_ops,
          LowerState.toEvalState, hShSp, h1D, hOutSh] at hEvC
        obtain ⟨_, hEqO, hEvC⟩ := except_bind_ok hEvC; cases hEqO
        have hLift : evalOnnxConstantOfShape opset evalSt nd =
            .ok { evalSt with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits } := by
          unfold evalOnnxConstantOfShape
          simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte, hValAttr, except_bind_ok_ops,
            hShSpE, h1D, hOutSh]
          have hPB : ∀ {α β : Type} (a : α) (f : α → Except String β),
              (pure a >>= f) = f a := fun _ _ => rfl
          rw [hPB]
          by_cases hI64 : (t.dataType == onnxInt64) = true
          · simp only [hI64, ↓reduceIte] at hEvC ⊢
            obtain ⟨⟨vSh, vals⟩, hP, hE1⟩ := except_bind_ok hEvC
            obtain ⟨hV1, hE2⟩ := except_ite_throw_any_ops hE1
            obtain ⟨hMx, hE3⟩ := except_ite_prop_throw_any_ops hE2
            cases hE3
            rw [hP]; simp only [except_bind_ok_ops, hV1, hMx, Bool.false_eq_true, ↓reduceIte,
              hRel.int64InitsEq, hRel.f32InitsEq]; rfl
          · have hI64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr hI64
            simp only [hI64F, hF16F, Bool.false_eq_true, ↓reduceIte] at hEvC ⊢
            by_cases hF32 : (t.dataType == onnxFloat32) = true
            · simp only [hF32, ↓reduceIte] at hEvC ⊢
              obtain ⟨hPos, hE1⟩ := except_ite_throw_any_ops hEvC
              obtain ⟨⟨vSh, bits⟩, hP, hE2⟩ := except_bind_ok hE1
              obtain ⟨hV1, hE3⟩ := except_ite_throw_any_ops hE2
              obtain ⟨hMx, hE4⟩ := except_ite_prop_throw_any_ops hE3
              cases hE4
              simp only [hPos, Bool.false_eq_true, ↓reduceIte]
              rw [hP]; simp only [except_bind_ok_ops, hV1, hMx, Bool.false_eq_true, ↓reduceIte,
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

-- ============================================================================
-- 3. Static `INT64` Shape-Graph Ops (11 ops, 0 CoreIR nodes)
-- ============================================================================

private theorem evalOnnxInt64Gather_lift {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Gather st1 nd = .ok st1') :
    evalOnnxInt64Gather st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Gather at h ⊢
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_ops h
  obtain ⟨ax, hAx, h2⟩ := except_bind_ok h1
  rw [hI64] at h2
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h2 | some d =>
  simp only [hD] at h2
  cases hI : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hI] at h2 | some idx =>
  simp only [hI] at h2
  obtain ⟨hRk, h3⟩ := except_ite_throw_any_ops h2
  obtain ⟨hBnd, h4⟩ := except_ite_throw_any_ops h3
  obtain ⟨nIdx, hNIdx, h5⟩ := except_bind_ok h4
  cases h5
  simp only [hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAx]; simp only [except_bind_ok_ops, hD, hI, hRk, hBnd, Bool.false_eq_true, ↓reduceIte]
  rw [hNIdx]; simp only [except_bind_ok_ops]; rfl

private theorem evalOnnxInt64Slice_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Slice opset st1 nd = .ok st1') :
    evalOnnxInt64Slice opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Slice at h ⊢
  obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any_ops h
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_ops h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any_ops h2
  rw [hI64] at h3
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h3 | some d =>
  simp only [hD] at h3
  obtain ⟨stA, hStA, h4⟩ := except_bind_ok h3
  obtain ⟨enA, hEnA, h5⟩ := except_bind_ok h4
  obtain ⟨hSz, h6⟩ := except_ite_throw_any_ops h5
  obtain ⟨hM, h7⟩ := except_ite_prop_throw_any_ops h6
  simp only [hOp, hIO, hAt, Bool.false_eq_true, ↓reduceIte, hD]
  rw [hStA]; simp only [except_bind_ok_ops]
  rw [hEnA]; simp only [except_bind_ok_ops, hSz, hM, Bool.false_eq_true, ↓reduceIte]
  have hAfterSteps : ∀ (axes steps : Array Int),
      (applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
          d.shape.toArray [] axes.toList stA.toList enA.toList steps.toList >>= fun p =>
        pure { st1 with int64Inits := (nd.outputs[0]!, {
          name := nd.outputs[0]!, shape := p.2.2.toList,
          values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
            let outCoords := unflatten p.2.2.toList outIdx.val
            let inCoords := (List.range d.shape.length).map fun i =>
              (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
            d.values.getD (flatIndex d.shape inCoords) 0,
          valuesSize := Array.size_ofFn }) :: st2.int64Inits }) = .ok st1' →
      (applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
          d.shape.toArray [] axes.toList stA.toList enA.toList steps.toList >>= fun p =>
        pure { st2 with int64Inits := (nd.outputs[0]!, {
          name := nd.outputs[0]!, shape := p.2.2.toList,
          values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
            let outCoords := unflatten p.2.2.toList outIdx.val
            let inCoords := (List.range d.shape.length).map fun i =>
              (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
            d.values.getD (flatIndex d.shape inCoords) 0,
          valuesSize := Array.size_ofFn }) :: st2.int64Inits }) =
      .ok { st2 with int64Inits := st1'.int64Inits } := by
    intro axes steps hT
    obtain ⟨p, hP, hT2⟩ := except_bind_ok hT
    cases hT2
    rw [hP]; rfl
  have hAfterAxes : ∀ (axes : Array Int),
      (if (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true then do
          let s ← lookupOnnxSliceInt64Param "steps" st2.int64Inits nd.inputs[4]!
          if s.size != stA.size then throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {stA.size}"
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList s.toList >>= fun p =>
          pure { st1 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }
        else
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList (Array.replicate stA.size (1 : Int)).toList >>= fun p =>
          pure { st1 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }) = .ok st1' →
      (if (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true then do
          let s ← lookupOnnxSliceInt64Param "steps" st2.int64Inits nd.inputs[4]!
          if s.size != stA.size then throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {stA.size}"
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList s.toList >>= fun p =>
          pure { st2 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }
        else
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList (Array.replicate stA.size (1 : Int)).toList >>= fun p =>
          pure { st2 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }) =
      .ok { st2 with int64Inits := st1'.int64Inits } := by
    intro axes hT
    by_cases h5 : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true
    · simp only [h5, ↓reduceIte] at hT ⊢
      obtain ⟨s, hS, hT1⟩ := except_bind_ok hT
      obtain ⟨hSSz, hT2⟩ := except_ite_throw_any_ops hT1
      rw [hS]; simp only [except_bind_ok_ops, hSSz, Bool.false_eq_true, ↓reduceIte]
      exact hAfterSteps axes s hT2
    · have h5F := Bool.eq_false_iff.mpr h5
      simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      exact hAfterSteps axes (Array.replicate stA.size (1 : Int)) hT
  by_cases h4c : (decide (nd.inputs.size ≥ 4) && !nd.inputs[3]!.isEmpty) = true
  · simp only [h4c, ↓reduceIte] at h7 ⊢
    obtain ⟨a, hA, h8⟩ := except_bind_ok h7
    obtain ⟨hASz, h9⟩ := except_ite_throw_any_ops h8
    rw [hA]; simp only [except_bind_ok_ops, hASz, Bool.false_eq_true, ↓reduceIte]
    exact hAfterAxes a h9
  · have h4cF := Bool.eq_false_iff.mpr h4c
    simp only [h4cF, Bool.false_eq_true, ↓reduceIte] at h7 ⊢
    exact hAfterAxes ((List.range stA.size).map Int.ofNat).toArray h7

private theorem evalOnnxInt64Unsqueeze_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Unsqueeze opset st1 nd = .ok st1') :
    evalOnnxInt64Unsqueeze opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Unsqueeze at h ⊢
  rw [hI64] at h
  obtain ⟨ax, hAx, h1⟩ := except_bind_ok h
  obtain ⟨hNe, h2⟩ := except_ite_throw_any_ops h1
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h2 | some d =>
  simp only [hD] at h2
  obtain ⟨sa, hSa, h3⟩ := except_bind_ok h2
  split at h3
  · rename_i hSz; cases h3
    rw [hAx]; simp only [except_bind_ok_ops, hNe, Bool.false_eq_true, ↓reduceIte, hD]
    rw [hSa]; simp only [except_bind_ok_ops, hSz, ↓reduceDIte]; rfl
  · cases h3

private theorem evalOnnxInt64Squeeze_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Squeeze opset st1 nd = .ok st1') :
    evalOnnxInt64Squeeze opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Squeeze at h ⊢
  rw [hI64] at h
  obtain ⟨ax?, hAx, h1⟩ := except_bind_ok h
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h1 | some d =>
  simp only [hD] at h1
  rw [hAx]; simp only [except_bind_ok_ops, hD]
  cases ax? with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure] at h1 ⊢
    split at h1
    · rename_i hSz; cases h1; simp only [hSz, ↓reduceDIte]
    · cases h1
  | some axesVals =>
    dsimp only at h1 ⊢
    obtain ⟨hEmp, h2⟩ := except_ite_throw_any_ops h1
    obtain ⟨sa, hSa, h3⟩ := except_bind_ok h2
    obtain ⟨hUnit, h4⟩ := except_ite_throw_any_ops h3
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
    rw [hSa]; simp only [except_bind_ok_ops, hUnit, Bool.false_eq_true, ↓reduceIte]
    simp only [bind, Except.bind, pure, Except.pure] at h4 ⊢
    split at h4
    · rename_i hSz; cases h4; simp only [hSz, ↓reduceDIte]
    · cases h4

private theorem evalOnnxInt64Reshape_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Reshape opset st1 nd = .ok st1') :
    evalOnnxInt64Reshape opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Reshape at h ⊢
  obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any_ops h
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_ops h1
  obtain ⟨az, hAz, h3⟩ := except_bind_ok h2
  rw [hI64] at h3
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h3 | some d =>
  simp only [hD] at h3
  cases hS : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hS] at h3 | some sp =>
  simp only [hS] at h3
  obtain ⟨h1D, h4⟩ := except_ite_throw_any_ops h3
  obtain ⟨p, hP, h5⟩ := except_bind_ok h4
  simp only [hOp, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAz]; simp only [except_bind_ok_ops, hD, hS, h1D, Bool.false_eq_true, ↓reduceIte]
  rw [hP]; simp only [except_bind_ok_ops]
  cases hNeg : p.2.1 with
  | none =>
    simp only [hNeg, bind, Except.bind, pure, Except.pure] at h5 ⊢
    split at h5
    · rename_i hSz; cases h5; simp only [hSz, ↓reduceDIte]
    · cases h5
  | some negIdx =>
    simp only [hNeg] at h5 ⊢
    obtain ⟨hK0, h6⟩ := except_ite_throw_any_ops h5
    simp only [hK0, Bool.false_eq_true, ↓reduceIte]
    simp only [bind, Except.bind, pure, Except.pure] at h6 ⊢
    split at h6
    · rename_i hSz; cases h6; simp only [hSz, ↓reduceDIte]
    · cases h6

private theorem evalOnnxInt64Concat_lift {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Concat st1 nd = .ok st1') :
    evalOnnxInt64Concat st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Concat at h ⊢
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_ops h
  obtain ⟨ax, hAx, h2⟩ := except_bind_ok h1
  rw [hI64] at h2
  obtain ⟨ts, hTs, h3⟩ := except_bind_ok h2
  cases ts with
  | nil => cases h3
  | cons t0 rest =>
    dsimp only at h3
    obtain ⟨hRk, h4⟩ := except_ite_throw_any_ops h3
    obtain ⟨hBnd, h5⟩ := except_ite_throw_any_ops h4
    obtain ⟨hComp, h6⟩ := except_ite_throw_any_ops h5
    cases h6
    simp only [hIO, Bool.false_eq_true, ↓reduceIte]
    rw [hAx]; simp only [except_bind_ok_ops]
    rw [hTs]; simp only [except_bind_ok_ops, hRk, hBnd, hComp, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem evalOnnxInt64Binary_lift {opName : String} {op : OnnxInt64BinOp}
    {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Binary opName op st1 nd = .ok st1') :
    evalOnnxInt64Binary opName op st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Binary at h ⊢
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_ops h
  obtain ⟨hAt, h2⟩ := except_ite_throw_any_ops h1
  rw [hI64] at h2
  cases hL : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hL] at h2 | some lhs =>
  simp only [hL] at h2
  cases hR : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hR] at h2 | some rhs =>
  simp only [hR] at h2
  cases hBc : onnxBroadcastShapeNonNeg? lhs.shape rhs.shape with | none => simp [hBc] at h2 | some outSh =>
  simp only [hBc] at h2
  obtain ⟨hMax, h3⟩ := except_ite_prop_throw_any_ops h2
  simp only [hIO, hAt, Bool.false_eq_true, ↓reduceIte, hL, hR, hBc, hMax]
  split at h3
  · rename_i hDiv
    simp only [hDiv, ↓reduceIte]
    obtain ⟨hZ, h4⟩ := except_ite_throw_any_ops h3
    cases h4; simp only [hZ, Bool.false_eq_true, ↓reduceIte]; rfl
  · rename_i hDiv
    simp only [hDiv]
    cases h3; rfl

private theorem evalOnnxExpand_int64_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (hHas : (onnxInt64EnvLookup st2.int64Inits nd.inputs[0]!).isSome = true)
    (h : evalOnnxExpand opset st1 nd = .ok st1') :
    evalOnnxExpand opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxExpand at h ⊢
  obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any_ops h
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_ops h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any_ops h2
  rw [hI64] at h3
  cases hSp : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hSp] at h3 | some sp =>
  simp only [hSp] at h3
  obtain ⟨h1D, h4⟩ := except_ite_throw_any_ops h3
  obtain ⟨dSpec, hD⟩ := Option.isSome_iff_exists.mp hHas
  simp only [hD] at h4
  cases hTgt : parseNonNegInitDims sp.values.toList with | error e => simp [hTgt, bind, Except.bind] at h4 | ok tgt =>
  simp only [hTgt, bind, Except.bind, pure, Except.pure] at h4
  cases hBc : onnxBroadcastShapeNonNeg? dSpec.shape tgt with | none => simp [hBc] at h4 | some outSh =>
  simp only [hBc] at h4
  by_cases hMax : shapeProd outSh > maxStaticMaterializedElems
  · simp only [hMax, ↓reduceIte] at h4; cases h4
  · simp only [hMax, ↓reduceIte] at h4
    cases h4
    simp only [hOp, hIO, hAt, Bool.false_eq_true, ↓reduceIte, hSp, h1D, hD, hTgt, bind, Except.bind, pure, Except.pure, hBc, hMax]

theorem lowerInt64Op_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hIsI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = true)
    (_hNotMeta : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
      nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape")
    (hStep : ((match nd.opType with
      | "Gather" => evalOnnxInt64Gather (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Slice" => evalOnnxInt64Slice opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Unsqueeze" => evalOnnxInt64Unsqueeze opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Squeeze" => evalOnnxInt64Squeeze opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Reshape" => evalOnnxInt64Reshape opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Concat" => evalOnnxInt64Concat (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Add" => evalOnnxInt64Binary "Add" .add (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Sub" => evalOnnxInt64Binary "Sub" .sub (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Mul" => evalOnnxInt64Binary "Mul" .mul (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Div" => evalOnnxInt64Binary "Div" .div (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Expand" => evalOnnxExpand opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | other => throw s!"lowerOnnxToCore: unsupported INT64 op '{other}'") :
        Except String (LowerState × List (IRNode CoreOp))) = .ok (st', []))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hIsI64E : (nd.inputs.size >= 1 && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = true := by
    rw [← hRel.int64InitsEq]; exact hIsI64
  have hHas0 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = true := by
    simp only [Bool.and_eq_true] at hIsI64E; exact hIsI64E.2
  have finish : ∀ (stE : OnnxEvalState),
      st' = { st with int64Inits := stE.int64Inits } →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with int64Inits := stE.int64Inits } →
      LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := fun stE hSt' hEv => by
    subst hSt'
    exact lowerOnnxNodeExtResult_zero_nodes hEv
      (lowerStateRel_update_static_tables hRel stE.int64Inits st.f32Inits st.quantInits |>
        fun h => by simpa [hRel.f32InitsEq, hRel.quantInitsEq] using h) id
  cases hOp : nd.opType with
  | ofByteArray _ =>
    split at hStep
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Gather_lift hRel.int64InitsEq hE
      have hIO : (nd.inputs.size != 2 || nd.outputs.size != 1) = false := by
        unfold evalOnnxInt64Gather at hLift; exact (except_ite_throw_any_ops hLift).1
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended evalOnnxGatherExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIO, hHas0, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Slice_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Unsqueeze_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Squeeze_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Reshape_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Concat_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxExpand_int64_lift hRel.int64InitsEq hHas0 hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hLift])
    · cases hStep

-- ============================================================================
-- 4. Compile-Time FP16 Constant Folding (`tryFoldFp16Const_sim`)
-- ============================================================================

private theorem collectStaticFp16Env_sub
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore) :
    ∀ (names : List String) (localEnv : OnnxValEnv),
      collectStaticFp16Env st names = some localEnv →
      ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup evalSt.env nm = some tv
  | [], localEnv, h, nm, tv, hLu => by
    cases h; cases hLu
  | x :: rest, localEnv, h, nm, tv, hLu => by
    unfold collectStaticFp16Env at h
    cases h1 : lookupStaticFp16TensorVal? st x with
    | none => rw [h1] at h; cases h
    | some tvX =>
      cases h2 : collectStaticFp16Env st rest with
      | none => rw [h1, h2] at h; cases h
      | some tail =>
        rw [h1, h2] at h; cases h
        unfold onnxValEnvLookup at hLu
        by_cases hEq : x = nm
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
          subst hLu
          exact hRel.lookupStaticFp16TensorVal_eq h1
        · have hNe : (x == nm) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
          exact collectStaticFp16Env_sub hRel rest tail h2 nm tv hLu

private theorem evalOnnxNodeExtended_foldable_lift
    {opset : Int} {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {nd : OnnxNode} {fp16Ins : List String} {localEnv : OnnxValEnv} {stLocal' : OnnxEvalState}
    (hRel : LowerStateRel st evalSt envCore)
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hFoldable : foldableFp16InputNames? st nd = some fp16Ins)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hEvalLocal : evalOnnxNodeExtended opset (st.toEvalState localEnv) nd = .ok stLocal') :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hOut1 : nd.outputs.size = 1 := by
    unfold foldableFp16InputNames? at hFoldable
    split at hFoldable
    · cases hFoldable
    · rename_i hNe; simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hNe
  have hOutProp := hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)
  have hFreshParts := isNameBoundInState_false_parts hOutProp.2
  have hNotI64E : (nd.inputs.size >= 1 && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  unfold evalOnnxNodeExtended at hEvalLocal
  obtain ⟨_, hEL1⟩ := except_ite_throw_any_ops hEvalLocal
  obtain ⟨⟨⟩, _, hEL2⟩ := except_bind_ok hEL1
  unfold foldableFp16InputNames? at hFoldable
  have hOut1F : (nd.outputs.size != 1) = false := by simp [hOut1]
  simp only [hOut1F, Bool.false_eq_true, ↓reduceIte] at hFoldable
  -- Helper for standard legacy ops that delegate to `evalOnnxNode` without reading `deqEnv`
  have hDisjOk : checkOutputsDisjointFromInt64 evalSt.int64Inits nd.outputs.toList = .ok () ∧
      checkOutputsDisjointFromQuant evalSt.quantInits nd.outputs.toList = .ok () ∧
      checkOutputsDisjointFromDeq evalSt.deqEnv nd.outputs.toList = .ok () := by
    have hD1 : ∀ l, (∀ nm ∈ l, onnxInt64EnvLookup evalSt.int64Inits nm = none) →
        checkOutputsDisjointFromInt64 evalSt.int64Inits l = .ok () := by
      intro l; induction l with | nil => intro _; rfl | cons a r ih =>
      intro ha; unfold checkOutputsDisjointFromInt64
      simp [ha a List.mem_cons_self, ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
    have hD2 : ∀ l, (∀ nm ∈ l, onnxQuantInitLookup evalSt.quantInits nm = none) →
        checkOutputsDisjointFromQuant evalSt.quantInits l = .ok () := by
      intro l; induction l with | nil => intro _; rfl | cons a r ih =>
      intro ha; unfold checkOutputsDisjointFromQuant
      simp [ha a List.mem_cons_self, ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
    have hD3 : ∀ l, (∀ nm ∈ l, onnxDeqWeightLookup evalSt.deqEnv nm = none) →
        checkOutputsDisjointFromDeq evalSt.deqEnv l = .ok () := by
      intro l; induction l with | nil => intro _; rfl | cons a r ih =>
      intro ha; unfold checkOutputsDisjointFromDeq
      simp [ha a List.mem_cons_self, ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
    exact ⟨hD1 _ (fun nm hm => (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1),
           hD2 _ (fun nm hm => (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1),
           hD3 _ (fun nm hm => (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2)⟩
  -- Helper for `evalOnnxPeBinary` lift
  have hPeBinLift : ∀ opName bop env1,
      evalOnnxPeBinary opName bop localEnv nd = .ok env1 →
      ∃ y, env1 = (nd.outputs[0]!, y) :: localEnv ∧
        evalOnnxPeBinary opName bop evalSt.env nd = .ok ((nd.outputs[0]!, y) :: evalSt.env) := by
    intro opName bop env1 hB
    unfold evalOnnxPeBinary at hB ⊢
    obtain ⟨hIO, hB1⟩ := except_ite_throw_any_ops hB
    obtain ⟨hAt, hB2⟩ := except_ite_throw_any_ops hB1
    obtain ⟨hNe, hB3⟩ := except_ite_throw_any_ops hB2
    obtain ⟨_, hB4⟩ := except_ite_throw_any_ops hB3
    cases hL : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hL] at hB4 | some lhs =>
    simp only [hL] at hB4
    cases hR : onnxValEnvLookup localEnv nd.inputs[1]! with | none => simp [hR] at hB4 | some rhs =>
    simp only [hR] at hB4
    cases hBc : onnxBroadcastShape? lhs.shape rhs.shape with | none => simp [hBc] at hB4 | some outSh =>
    simp only [hBc] at hB4
    cases hE1 : evalCoreBinaryVal bop lhs rhs { shape := outSh.toArray } with
    | some ys =>
      cases ys with
      | nil =>
        simp only [hE1] at hB4
        cases hFb : evalOnnxPeBinary2DFallback bop lhs rhs outSh with | none => simp [hFb] at hB4 | some y =>
        simp only [hFb] at hB4; cases hB4
        exact ⟨y, rfl, by
          simp only [hIO, hAt, hNe, hFreshParts.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            hSub _ _ hL, hSub _ _ hR, hBc, hE1, hFb]; rfl⟩
      | cons y rest =>
        cases rest with
        | nil =>
          simp only [hE1] at hB4; cases hB4
          exact ⟨y, rfl, by
            simp only [hIO, hAt, hNe, hFreshParts.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hSub _ _ hL, hSub _ _ hR, hBc, hE1]; rfl⟩
        | cons _ _ =>
          simp only [hE1] at hB4
          cases hFb : evalOnnxPeBinary2DFallback bop lhs rhs outSh with | none => simp [hFb] at hB4 | some y =>
          simp only [hFb] at hB4; cases hB4
          exact ⟨y, rfl, by
            simp only [hIO, hAt, hNe, hFreshParts.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hSub _ _ hL, hSub _ _ hR, hBc, hE1, hFb]; rfl⟩
    | none =>
      simp only [hE1] at hB4
      cases hFb : evalOnnxPeBinary2DFallback bop lhs rhs outSh with | none => simp [hFb] at hB4 | some y =>
      simp only [hFb] at hB4; cases hB4
      exact ⟨y, rfl, by
        simp only [hIO, hAt, hNe, hFreshParts.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hSub _ _ hL, hSub _ _ hR, hBc, hE1, hFb]; rfl⟩
  -- Dispatch on `nd.opType`
  cases hOp : nd.opType with
  | ofByteArray _ =>
    split at hFoldable
    · -- Transpose
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨e2, hTr, hP2⟩ := except_bind_ok hL4; cases hP2
      unfold evalOnnxTranspose at hTr
      obtain ⟨hIO, hT1⟩ := except_ite_throw_any_ops hTr
      obtain ⟨pm?, hPm?, hT2⟩ := except_bind_ok hT1
      obtain ⟨hNe, hT3⟩ := except_ite_throw_any_ops hT2
      obtain ⟨_, hT4⟩ := except_ite_throw_any_ops hT3
      dsimp only [LowerState.toEvalState] at hT4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hT4 | some x =>
      simp only [hX] at hT4
      obtain ⟨pm, hPm, hT5⟩ := except_bind_ok hT4
      cases hEv : evalTranspose pm x with | none => simp [hEv] at hT5 | some y =>
      simp only [hEv] at hT5; cases hT5
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxNode evalOnnxTranspose
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hIO, hPm?, hNe,
        hFreshParts.1, Option.isSome_none, hSub _ _ hX, hPm, hEv]; rfl
    · -- Sqrt
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨e2, hS, hP2⟩ := except_bind_ok hL4; cases hP2
      unfold evalOnnxSqrt at hS
      obtain ⟨hIO, hS1⟩ := except_ite_throw_any_ops hS
      obtain ⟨hAt, hS2⟩ := except_ite_throw_any_ops hS1
      obtain ⟨hNe, hS3⟩ := except_ite_throw_any_ops hS2
      obtain ⟨_, hS4⟩ := except_ite_throw_any_ops hS3
      dsimp only [LowerState.toEvalState] at hS4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS4 | some x =>
      simp only [hX] at hS4
      obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxNode evalOnnxSqrt
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hIO, hAt, hNe,
        hFreshParts.1, Option.isSome_none, hSub _ _ hX, hEv]; rfl
    · -- Reciprocal
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨e2, hS, hP2⟩ := except_bind_ok hL4; cases hP2
      unfold evalOnnxReciprocal at hS
      obtain ⟨hIO, hS1⟩ := except_ite_throw_any_ops hS
      obtain ⟨hAt, hS2⟩ := except_ite_throw_any_ops hS1
      obtain ⟨hNe, hS3⟩ := except_ite_throw_any_ops hS2
      obtain ⟨_, hS4⟩ := except_ite_throw_any_ops hS3
      dsimp only [LowerState.toEvalState] at hS4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS4 | some x =>
      simp only [hX] at hS4
      obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxNode evalOnnxReciprocal
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hIO, hAt, hNe,
        hFreshParts.1, Option.isSome_none, hSub _ _ hX, hEv]; rfl
    · -- Neg
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨e2, hS, hP2⟩ := except_bind_ok hL4; cases hP2
      unfold evalOnnxNeg at hS
      obtain ⟨hOp6, hS0⟩ := except_ite_prop_throw_any_ops hS
      obtain ⟨hIO, hS1⟩ := except_ite_throw_any_ops hS0
      obtain ⟨hAt, hS2⟩ := except_ite_throw_any_ops hS1
      obtain ⟨hNe, hS3⟩ := except_ite_throw_any_ops hS2
      obtain ⟨_, hS4⟩ := except_ite_throw_any_ops hS3
      dsimp only [LowerState.toEvalState] at hS4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS4 | some x =>
      simp only [hX] at hS4
      obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxNode evalOnnxNeg
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hOp6, hIO, hAt, hNe,
        hFreshParts.1, Option.isSome_none, hSub _ _ hX, hEv]; rfl
    · -- Relu
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨hIO, hS1⟩ := except_ite_throw_any_ops hL4
      obtain ⟨hAt, hS2⟩ := except_ite_throw_any_ops hS1
      obtain ⟨hNe, hS3⟩ := except_ite_throw_any_ops hS2
      obtain ⟨_, hS4⟩ := except_ite_throw_any_ops hS3
      dsimp only [LowerState.toEvalState] at hS4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS4 | some x =>
      simp only [hX] at hS4; cases hS4
      refine ⟨{ shape := x.shape, data := fun idx => onnxFp16Relu (x.data idx) }, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxNode
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hIO, hAt, hNe,
        hFreshParts.1, Option.isSome_none, hSub _ _ hX]; rfl
    · -- Sigmoid
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨e2, hS, hP2⟩ := except_bind_ok hL4; cases hP2
      unfold evalOnnxSigmoid at hS
      obtain ⟨hIO, hS1⟩ := except_ite_throw_any_ops hS
      obtain ⟨hAt, hS2⟩ := except_ite_throw_any_ops hS1
      obtain ⟨hNe, hS3⟩ := except_ite_throw_any_ops hS2
      obtain ⟨_, hS4⟩ := except_ite_throw_any_ops hS3
      dsimp only [LowerState.toEvalState] at hS4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS4 | some x =>
      simp only [hX] at hS4
      obtain ⟨validAct, hVA, hS5⟩ := except_bind_ok hS4
      cases hVA
      cases hRk : validateOnnxActShape "Sigmoid" x.shape with
      | ok u =>
        simp only [hRk] at hS5
        cases hEv : evalCoreLutVal (.lut .sigmoid) x { shape := x.shape.toArray } with
        | none => simp [hEv] at hS5
        | some ys =>
          cases ys with
          | nil => simp [hEv] at hS5
          | cons y rest =>
            cases rest with
            | cons _ _ => simp [hEv] at hS5
            | nil =>
              simp only [hEv] at hS5; cases hS5
              refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
              unfold evalOnnxNodeExtended evalOnnxNode evalOnnxSigmoid
              simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hIO, hAt, hNe,
                hFreshParts.1, Option.isSome_none, hSub _ _ hX, hRk, hEv]; rfl
      | error e =>
        simp only [hRk] at hS5
        obtain ⟨y, hEv, hP3⟩ := except_bind_ok hS5; cases hP3
        refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
        unfold evalOnnxNodeExtended evalOnnxNode evalOnnxSigmoid
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hIO, hAt, hNe,
          hFreshParts.1, Option.isSome_none, hSub _ _ hX, hRk, hEv]; rfl
    · -- Tanh
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨e2, hS, hP2⟩ := except_bind_ok hL4; cases hP2
      unfold evalOnnxTanh at hS
      obtain ⟨hOp6, hS0⟩ := except_ite_prop_throw_any_ops hS
      obtain ⟨hIO, hS1⟩ := except_ite_throw_any_ops hS0
      obtain ⟨hAt, hS2⟩ := except_ite_throw_any_ops hS1
      obtain ⟨hNe, hS3⟩ := except_ite_throw_any_ops hS2
      obtain ⟨_, hS4⟩ := except_ite_throw_any_ops hS3
      dsimp only [LowerState.toEvalState] at hS4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS4 | some x =>
      simp only [hX] at hS4
      obtain ⟨y, hEv, hP3⟩ := except_bind_ok hS4; cases hP3
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxNode evalOnnxTanh
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hOp6, hIO, hAt, hNe,
        hFreshParts.1, Option.isSome_none, hSub _ _ hX, hEv]; rfl
    · -- Gelu
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨e2, hS, hP2⟩ := except_bind_ok hL4; cases hP2
      unfold evalOnnxGelu at hS
      obtain ⟨hOp20, hS0⟩ := except_ite_prop_throw_any_ops hS
      obtain ⟨hIO, hS1⟩ := except_ite_throw_any_ops hS0
      obtain ⟨_, hAt, hS2⟩ := except_bind_ok hS1
      obtain ⟨hNe, hS3⟩ := except_ite_throw_any_ops hS2
      obtain ⟨_, hS4⟩ := except_ite_throw_any_ops hS3
      dsimp only [LowerState.toEvalState] at hS4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS4 | some x =>
      simp only [hX] at hS4
      obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxNode evalOnnxGelu
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hOp20, hIO, hAt, hNe,
        hFreshParts.1, Option.isSome_none, hSub _ _ hX, hEv]; rfl
    · -- Erf
      rename_i hEq
      simp only [hEq] at hEL2
      unfold evalOnnxErf at hEL2
      obtain ⟨hOp9, hE1⟩ := except_ite_prop_throw_any_ops hEL2
      obtain ⟨hIO, hE2⟩ := except_ite_throw_any_ops hE1
      obtain ⟨hAt, hE3⟩ := except_ite_throw_any_ops hE2
      dsimp only [LowerState.toEvalState] at hE3
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hE3 | some x =>
      simp only [hX] at hE3
      obtain ⟨y, hEv, hP⟩ := except_bind_ok hE3; cases hP
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxErf
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hOp9, hIO, hAt, hSub _ _ hX, hEv]
    · -- Reshape
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      obtain ⟨e1, hR, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxReshape at hR
      obtain ⟨hOp5, hR1⟩ := except_ite_prop_throw_any_ops hR
      obtain ⟨hIO, hR2⟩ := except_ite_throw_any_ops hR1
      obtain ⟨az, hAz, hR3⟩ := except_bind_ok hR2
      obtain ⟨hNe, hR4⟩ := except_ite_throw_any_ops hR3
      obtain ⟨_, hR5⟩ := except_ite_throw_any_ops hR4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hR5 | some x =>
      simp only [hX] at hR5
      cases hS : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with | none => simp [hS] at hR5 | some sp =>
      simp only [hS] at hR5
      obtain ⟨h1D, hR6⟩ := except_ite_throw_any_ops hR5
      obtain ⟨oSh, hOSh, hR7⟩ := except_bind_ok hR6
      cases hEv : evalReshape oSh.toArray x with | none => simp [hEv] at hR7 | some y =>
      simp only [hEv] at hR7; cases hR7
      have hSE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some sp := by
        rw [← hRel.int64InitsEq]; exact hS
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended evalOnnxReshape
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hNotI64E, hOp5, hIO, hAz, hNe, hFreshParts.1, hFreshParts.2.1,
        Option.isSome_none, Bool.or_false, hSub _ _ hX, hSE, h1D, hOSh, hEv]
    · -- Expand
      rename_i hEq
      simp only [hEq] at hEL2
      unfold evalOnnxExpand at hEL2
      obtain ⟨hOp8, hE1⟩ := except_ite_prop_throw_any_ops hEL2
      obtain ⟨hIO, hE2⟩ := except_ite_throw_any_ops hE1
      obtain ⟨hAt, hE3⟩ := except_ite_throw_any_ops hE2
      dsimp only [LowerState.toEvalState] at hE3
      cases hSp : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with | none => simp [hSp] at hE3 | some sp =>
      simp only [hSp] at hE3
      obtain ⟨h1D, hE4⟩ := except_ite_throw_any_ops hE3
      have hIn1 : nd.inputs.size ≥ 1 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
      have hNotI640 : onnxInt64EnvLookup st.int64Inits nd.inputs[0]! = none := by
        simp only [hIn1, decide_true, Bool.true_and, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hNotI64
        exact hNotI64
      simp only [hNotI640] at hE4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hE4 | some x =>
      simp only [hX] at hE4
      cases hTgt : parseStaticInitDims sp.values.toList with | error _ => simp [hTgt, bind, Except.bind] at hE4 | ok tgt =>
      simp only [hTgt] at hE4
      obtain ⟨_, hEqT, hE4⟩ := except_bind_ok hE4; cases hEqT
      cases hBc : onnxBroadcastShape? x.shape tgt with | none => simp [hBc] at hE4 | some outSh =>
      simp only [hBc] at hE4
      obtain ⟨hNeO, hE5⟩ := except_ite_throw_any_ops hE4
      split at hE5
      · rename_i hPos; cases hE5
        have hSpE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some sp := by
          rw [← hRel.int64InitsEq]; exact hSp
        have hNotI640E : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = none := by
          rw [← hRel.int64InitsEq]; exact hNotI640
        let y : TensorVal UInt16 := {
          shape := outSh
          data := fun outIdx =>
            let fIdx := flatIndex x.shape (broadcastInCoords x.shape outSh.length (unflatten outSh outIdx.val))
            if hlt : fIdx < shapeProd x.shape then x.data ⟨fIdx, hlt⟩ else x.data ⟨0, hPos⟩
        }
        refine ⟨y, by simp [onnxValEnvLookup]; rfl, ?_⟩
        unfold evalOnnxNodeExtended evalOnnxExpand
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hOp8, hIO, hAt, hSpE, h1D, hNotI640E, hSub _ _ hX, hTgt, hBc, hNeO, hPos, ↓reduceDIte]
        rfl
      · cases hE5
    · -- Unsqueeze
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      unfold evalOnnxUnsqueezeExtended at hEL2
      obtain ⟨ax, hAx, hU1⟩ := except_bind_ok hEL2
      obtain ⟨hNe, hU2⟩ := except_ite_throw_any_ops hU1
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hU2 | some x =>
      simp only [hX] at hU2
      obtain ⟨sa, hSa, hU3⟩ := except_bind_ok hU2
      cases hEv : evalReshape (insertUnitAxesAux 0 sa (x.shape.length + ax.size) x.shape).toArray x with
      | none => simp [hEv] at hU3
      | some y =>
        simp only [hEv] at hU3; cases hU3
        have hAxE : extractOnnxUnsqueezeAxes opset evalSt.int64Inits nd = .ok ax := by
          rw [← hRel.int64InitsEq]; exact hAx
        refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
        unfold evalOnnxNodeExtended evalOnnxUnsqueezeExtended
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hNotI64E, hAxE, hNe, hSub _ _ hX, hSa, hEv]
    · -- Squeeze
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      unfold evalOnnxSqueezeExtended at hEL2
      obtain ⟨ax?, hAx, hS1⟩ := except_bind_ok hEL2
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hS1 | some x =>
      simp only [hX] at hS1
      have hAxE : extractOnnxSqueezeAxes opset evalSt.int64Inits nd = .ok ax? := by
        rw [← hRel.int64InitsEq]; exact hAx
      cases ax? with
      | none =>
        simp only [bind, Except.bind, pure, Except.pure] at hS1
        cases hEv : evalReshape (x.shape.filter (· != 1)).toArray x with | none => simp [hEv] at hS1 | some y =>
        simp only [hEv] at hS1; cases hS1
        refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
        unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hNotI64E, hAxE, hSub _ _ hX, hEv]
      | some axesVals =>
        dsimp only at hS1
        obtain ⟨hEmp, hS2⟩ := except_ite_throw_any_ops hS1
        obtain ⟨sa, hSa, hS3⟩ := except_bind_ok hS2
        obtain ⟨hUnit, hS4⟩ := except_ite_throw_any_ops hS3
        simp only [bind, Except.bind, pure, Except.pure] at hS4
        cases hEv : evalReshape (dropAxesFromShapeAux 0 sa x.shape).toArray x with | none => simp [hEv] at hS4 | some y =>
        simp only [hEv] at hS4; cases hS4
        refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
        unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hNotI64E, hAxE, hSub _ _ hX, hEmp, hSa, hUnit, hEv]
    · -- Slice
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      obtain ⟨e1, hSl, hP⟩ := except_bind_ok hEL2; cases hP
      rw [hRel.int64InitsEq] at hSl
      have hSlLift : ∃ y, e1 = (nd.outputs[0]!, y) :: localEnv ∧
          evalOnnxSlice opset evalSt.int64Inits evalSt.env nd = .ok ((nd.outputs[0]!, y) :: evalSt.env) := by
        unfold evalOnnxSlice at hSl ⊢
        obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any_ops hSl
        obtain ⟨hIO, h2⟩ := except_ite_throw_any_ops h1
        obtain ⟨hAt, h3⟩ := except_ite_throw_any_ops h2
        obtain ⟨hNe, h4⟩ := except_ite_throw_any_ops h3
        obtain ⟨_, h5⟩ := except_ite_throw_any_ops h4
        cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
        simp only [hX] at h5
        obtain ⟨stA, hStA, h6⟩ := except_bind_ok h5
        obtain ⟨enA, hEnA, h7⟩ := except_bind_ok h6
        obtain ⟨hSz, h8⟩ := except_ite_throw_any_ops h7
        obtain ⟨hM, h9⟩ := except_ite_prop_throw_any_ops h8
        have hPB : ∀ {α β : Type} (a : α) (f : α → Except String β),
            (pure a >>= f) = f a := fun _ _ => rfl
        have hFinish : ∀ (axes steps : Array Int),
            (applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
              (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList >>= fun p =>
            match evalSlice p.1 p.2.1 p.2.2 x with
            | some y => pure ((nd.outputs[0]!, y) :: localEnv)
            | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}") = .ok e1 →
            ∃ y, e1 = (nd.outputs[0]!, y) :: localEnv ∧
              (applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
                (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList >>= fun p =>
              match evalSlice p.1 p.2.1 p.2.2 x with
              | some y => pure ((nd.outputs[0]!, y) :: evalSt.env)
              | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}") =
                .ok ((nd.outputs[0]!, y) :: evalSt.env) := by
          intro axes steps hT
          obtain ⟨p, hP, hT1⟩ := except_bind_ok hT
          cases hEv : evalSlice p.1 p.2.1 p.2.2 x with | none => simp [hEv] at hT1 | some y =>
          simp only [hEv] at hT1; cases hT1
          exact ⟨y, rfl, by rw [hP]; simp only [except_bind_ok_ops, hEv]; rfl⟩
        have hStep5 : ∀ (axes : Array Int)
            (hT : (if (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true then do
              let s ← lookupOnnxSliceInt64Param "steps" evalSt.int64Inits nd.inputs[4]!
              if s.size != stA.size then throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {stA.size}"
              let steps ← pure s
              let (st', en', sp') ← applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
                (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList
              match evalSlice st' en' sp' x with
              | some y => pure ((nd.outputs[0]!, y) :: localEnv)
              | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}"
            else do
              let steps ← pure (Array.replicate stA.size (1 : Int))
              let (st', en', sp') ← applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
                (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList
              match evalSlice st' en' sp' x with
              | some y => pure ((nd.outputs[0]!, y) :: localEnv)
              | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}") = .ok e1),
            ∃ y, e1 = (nd.outputs[0]!, y) :: localEnv ∧
              (if (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true then do
                let s ← lookupOnnxSliceInt64Param "steps" evalSt.int64Inits nd.inputs[4]!
                if s.size != stA.size then throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {stA.size}"
                let steps ← pure s
                let (st', en', sp') ← applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
                  (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList
                match evalSlice st' en' sp' x with
                | some y => pure ((nd.outputs[0]!, y) :: evalSt.env)
                | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}"
              else do
                let steps ← pure (Array.replicate stA.size (1 : Int))
                let (st', en', sp') ← applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
                  (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList
                match evalSlice st' en' sp' x with
                | some y => pure ((nd.outputs[0]!, y) :: evalSt.env)
                | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}") =
                .ok ((nd.outputs[0]!, y) :: evalSt.env) := by
          intro axes hT
          by_cases h5c : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true
          · simp only [h5c, ↓reduceIte] at hT
            obtain ⟨s, hS, hT1⟩ := except_bind_ok hT
            obtain ⟨hSSz, hT2⟩ := except_ite_throw_any_ops hT1
            rw [hPB] at hT2
            obtain ⟨y, hy, hF⟩ := hFinish axes s hT2
            refine ⟨y, hy, ?_⟩
            simp only [h5c, ↓reduceIte]; rw [hS]
            simp only [except_bind_ok_ops, hSSz, Bool.false_eq_true, ↓reduceIte]
            rw [hPB]; exact hF
          · have h5cF := Bool.eq_false_iff.mpr h5c
            simp only [h5cF, Bool.false_eq_true, ↓reduceIte] at hT
            rw [hPB] at hT
            obtain ⟨y, hy, hF⟩ := hFinish axes (Array.replicate stA.size (1 : Int)) hT
            refine ⟨y, hy, ?_⟩
            simp only [h5cF, Bool.false_eq_true, ↓reduceIte]
            rw [hPB]; exact hF
        by_cases h4c : (decide (nd.inputs.size ≥ 4) && !nd.inputs[3]!.isEmpty) = true
        · simp only [h4c, ↓reduceIte] at h9
          obtain ⟨a, hA, h10⟩ := except_bind_ok h9
          obtain ⟨hASz, h11⟩ := except_ite_throw_any_ops h10
          rw [hPB] at h11
          obtain ⟨y, hy, hF⟩ := hStep5 a h11
          refine ⟨y, hy, ?_⟩
          simp only [hOp, hIO, hAt, hNe, hFreshParts.1, hFreshParts.2.1, Option.isSome_none, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, hSub _ _ hX]
          rw [hStA]; simp only [except_bind_ok_ops]
          rw [hEnA]; simp only [except_bind_ok_ops, hSz, hM, Bool.false_eq_true, ↓reduceIte, h4c]
          rw [hA]; simp only [except_bind_ok_ops, hASz, Bool.false_eq_true, ↓reduceIte]
          rw [hPB]; exact hF
        · have h4cF := Bool.eq_false_iff.mpr h4c
          simp only [h4cF, Bool.false_eq_true, ↓reduceIte] at h9
          rw [hPB] at h9
          obtain ⟨y, hy, hF⟩ := hStep5 ((List.range stA.size).map Int.ofNat).toArray h9
          refine ⟨y, hy, ?_⟩
          simp only [hOp, hIO, hAt, hNe, hFreshParts.1, hFreshParts.2.1, Option.isSome_none, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, hSub _ _ hX]
          rw [hStA]; simp only [except_bind_ok_ops]
          rw [hEnA]; simp only [except_bind_ok_ops, hSz, hM, Bool.false_eq_true, ↓reduceIte, h4cF]
          rw [hPB]; exact hF
      obtain ⟨y, rfl, hSlFull⟩ := hSlLift
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hNotI64E, hSlFull]
    · -- Gather (activation)
      rename_i hEq
      by_cases hIn2 : nd.inputs.size = 2
      · simp only [hIn2, beq_self_eq_true, ↓reduceIte] at hFoldable
        cases hIdx : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
        | none => simp [hIdx] at hFoldable
        | some idxSpec =>
          simp only [hIdx] at hFoldable
          by_cases hLe1 : idxSpec.shape.length ≤ 1
          · simp only [hLe1, ↓reduceIte] at hFoldable
            have hNotI640 : (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome = false := by
              have hG1 : nd.inputs.size ≥ 1 := by omega
              simpa [hG1] using hNotI64
            have hNotI640E : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false := by
              rw [← hRel.int64InitsEq]; exact hNotI640
            have hIdxE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some idxSpec := by
              rw [← hRel.int64InitsEq]; exact hIdx
            simp only [hEq] at hEL2
            unfold evalOnnxGatherExtended at hEL2
            dsimp only [LowerState.toEvalState] at hEL2
            simp only [hIn2, hOut1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hNotI640, hIdx, hLe1] at hEL2
            unfold evalOnnxGatherAct at hEL2
            dsimp only [LowerState.toEvalState] at hEL2
            obtain ⟨hIO, hG1⟩ := except_ite_throw_any_ops hEL2
            obtain ⟨ax, hAx, hG2⟩ := except_bind_ok hG1
            cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hG2 | some x =>
            simp only [hX, hIdx] at hG2
            obtain ⟨hL1, hG3⟩ := except_ite_prop_throw_any_ops hG2
            obtain ⟨hRk, hG4⟩ := except_ite_throw_any_ops hG3
            obtain ⟨hBnd, hG5⟩ := except_ite_throw_any_ops hG4
            obtain ⟨nIdx, hNIdx, hG6⟩ := except_bind_ok hG5
            obtain ⟨hPosO, hG7⟩ := except_ite_throw_any_ops hG6
            split at hG7
            · rename_i hPosIn; cases hG7
              refine ⟨_, by simp only [onnxValEnvLookup, beq_self_eq_true, ↓reduceIte]; rfl, ?_⟩
              unfold evalOnnxNodeExtended evalOnnxGatherExtended evalOnnxGatherAct
              simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hEq, hIO, hNotI640E, hIdxE, hLe1, hAx, hSub _ _ hX, hL1, hRk, hBnd,
                hNIdx, hPosO, hPosIn, ↓reduceDIte]
            · cases hG7
          · simp only [hLe1, ↓reduceIte] at hFoldable; cases hFoldable
      · have hIn2F : (nd.inputs.size == 2) = false := beq_false_of_ne hIn2
        simp only [hIn2F, Bool.false_eq_true, ↓reduceIte] at hFoldable; cases hFoldable
    · -- Add
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      obtain ⟨e1, hB, hP⟩ := except_bind_ok hEL2; cases hP
      obtain ⟨y, rfl, hBF⟩ := hPeBinLift "Add" .add e1 hB
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hNotI64E, hBF]
    · -- Sub
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      obtain ⟨e1, hB, hP⟩ := except_bind_ok hEL2; cases hP
      obtain ⟨y, rfl, hBF⟩ := hPeBinLift "Sub" .sub e1 hB
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hNotI64E, hBF]
    · -- Mul
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      obtain ⟨e1, hB, hP⟩ := except_bind_ok hEL2; cases hP
      obtain ⟨y, rfl, hBF⟩ := hPeBinLift "Mul" .mul e1 hB
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hNotI64E, hBF]
    · -- Div
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      obtain ⟨e1, hB, hP⟩ := except_bind_ok hEL2; cases hP
      obtain ⟨y, rfl, hBF⟩ := hPeBinLift "Div" .div e1 hB
      refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hEq, hNotI64E, hBF]
    · -- Pow
      rename_i hEq
      simp only [hEq] at hEL2
      unfold evalOnnxPow at hEL2
      dsimp only [LowerState.toEvalState] at hEL2
      obtain ⟨hOp7, hP1⟩ := except_ite_prop_throw_any_ops hEL2
      obtain ⟨hIO, hP2⟩ := except_ite_throw_any_ops hP1
      obtain ⟨hAt, hP3⟩ := except_ite_throw_any_ops hP2
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hP3 | some x =>
      simp only [hX] at hP3
      cases hY : onnxValEnvLookup localEnv nd.inputs[1]! with | none => simp [hY] at hP3 | some expTv =>
      simp only [hY] at hP3
      split at hP3
      · rename_i hProd1
        obtain ⟨hBc, hP4⟩ := except_ite_throw_any_ops hP3
        have hPowArm : ∀ (z : TensorVal UInt16),
            stLocal' = { st.toEvalState localEnv with env := (nd.outputs[0]!, z) :: localEnv } →
            (if expTv.data ⟨0, by omega⟩ == 0x4000 then evalOnnxCoreUnaryTensor "Pow" .square x
             else if expTv.data ⟨0, by omega⟩ == 0x3c00 then pure x
             else if expTv.data ⟨0, by omega⟩ == 0x3800 then evalOnnxCoreLutTensor "Pow" (.lut .sqrt) x
             else if expTv.data ⟨0, by omega⟩ == 0xb800 then evalOnnxCoreLutTensor "Pow" (.lut .rsqrt) x
             else if expTv.data ⟨0, by omega⟩ == 0xbc00 then evalOnnxCoreLutTensor "Pow" (.lut .inverse) x
             else if expTv.data ⟨0, by omega⟩ == 0x4200 then do
               let sq ← evalOnnxCoreUnaryTensor "Pow" .square x
               evalOnnxCoreBinaryTensor "Pow" .mul sq x
             else throw s!"evalOnnxNode: Pow unsupported FP16 exponent word {expTv.data ⟨0, by omega⟩}") = .ok z →
            ∃ y, onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
              evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
          intro z hStEq hZ
          subst hStEq
          refine ⟨z, by simp [onnxValEnvLookup], ?_⟩
          unfold evalOnnxNodeExtended evalOnnxPow
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hEq, hOp7, hIO, hAt, hSub _ _ hX, hSub _ _ hY, hProd1, ↓reduceDIte, hBc]
          by_cases h1 : (expTv.data ⟨0, by omega⟩ == 0x4000) = true
          · simp only [h1, ↓reduceIte] at hZ ⊢; rw [hZ]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hZ ⊢
            by_cases h2 : (expTv.data ⟨0, by omega⟩ == 0x3c00) = true
            · simp only [h2, ↓reduceIte] at hZ ⊢; cases hZ; rfl
            · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hZ ⊢
              by_cases h3 : (expTv.data ⟨0, by omega⟩ == 0x3800) = true
              · simp only [h3, ↓reduceIte] at hZ ⊢; rw [hZ]
              · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hZ ⊢
                by_cases h4 : (expTv.data ⟨0, by omega⟩ == 0xb800) = true
                · simp only [h4, ↓reduceIte] at hZ ⊢; rw [hZ]
                · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hZ ⊢
                  by_cases h5 : (expTv.data ⟨0, by omega⟩ == 0xbc00) = true
                  · simp only [h5, ↓reduceIte] at hZ ⊢; rw [hZ]
                  · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hZ ⊢
                    by_cases h6 : (expTv.data ⟨0, by omega⟩ == 0x4200) = true
                    · simp only [h6, ↓reduceIte] at hZ ⊢
                      obtain ⟨sq, hSq, hMul⟩ := except_bind_ok hZ
                      rw [hSq]; simp only [hMul]
                    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hZ; cases hZ
        by_cases h1 : (expTv.data ⟨0, by omega⟩ == 0x4000) = true
        · simp only [h1, ↓reduceIte] at hP4; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
          exact hPowArm z rfl (by simp only [h1, ↓reduceIte, hZ])
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hP4
          by_cases h2 : (expTv.data ⟨0, by omega⟩ == 0x3c00) = true
          · simp only [h2, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP4; cases hP4
            exact hPowArm x rfl (by simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hP4
            by_cases h3 : (expTv.data ⟨0, by omega⟩ == 0x3800) = true
            · simp only [h3, ↓reduceIte] at hP4; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
              exact hPowArm z rfl (by simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hZ])
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hP4
              by_cases h4 : (expTv.data ⟨0, by omega⟩ == 0xb800) = true
              · simp only [h4, ↓reduceIte] at hP4; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
                exact hPowArm z rfl (by simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, hZ])
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hP4
                by_cases h5 : (expTv.data ⟨0, by omega⟩ == 0xbc00) = true
                · simp only [h5, ↓reduceIte] at hP4; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
                  exact hPowArm z rfl (by simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, hZ])
                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hP4
                  by_cases h6 : (expTv.data ⟨0, by omega⟩ == 0x4200) = true
                  · simp only [h6, ↓reduceIte] at hP4
                    obtain ⟨sq, hSq, hP5⟩ := except_bind_ok hP4
                    obtain ⟨z, hMul, hP6⟩ := except_bind_ok hP5; cases hP6
                    exact hPowArm z rfl (by simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hSq, hMul])
                  · simp only [h6, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hP4; cases hP4
      · cases hP3
    · -- Clip
      rename_i hEq
      simp only [hEq] at hEL2
      obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxNode at hLeg
      obtain ⟨_, hL1⟩ := except_ite_throw_any_ops hLeg
      obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
      obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
      simp only [hEq] at hL4
      obtain ⟨hIO, hC1⟩ := except_ite_throw_any_ops hL4
      obtain ⟨hAt, hC2⟩ := except_ite_throw_any_ops hC1
      obtain ⟨hNe, hC3⟩ := except_ite_throw_any_ops hC2
      obtain ⟨_, hC4⟩ := except_ite_throw_any_ops hC3
      dsimp only [LowerState.toEvalState] at hC4
      cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp [hX] at hC4 | some x =>
      simp only [hX] at hC4
      cases hMn : onnxValEnvLookup localEnv nd.inputs[1]! with | none => simp [hMn] at hC4 | some mn =>
      simp only [hMn] at hC4
      cases hMx : onnxValEnvLookup localEnv nd.inputs[2]! with | none => simp [hMx] at hC4 | some mx =>
      simp only [hMx] at hC4
      rcases mn with ⟨mnSh, mnD⟩; rcases mx with ⟨mxSh, mxD⟩; dsimp only at hC4
      split at hC4
      · obtain ⟨⟨actSpec, lo, hi⟩, hRes, hP2⟩ := except_bind_ok hC4; cases hP2
        refine ⟨{ shape := x.shape, data := fun idx => onnxFp16Clip lo hi (x.data idx) }, by simp [onnxValEnvLookup], ?_⟩
        unfold evalOnnxNodeExtended evalOnnxNode
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hDisjOk.1, hDisjOk.2.1, hDisjOk.2.2, hIO, hAt, hNe,
          hFreshParts.1, Option.isSome_none, hSub _ _ hX, hSub _ _ hMn, hSub _ _ hMx, hRes]; rfl
      · cases hC4
    · -- Concat
      rename_i hEq
      simp only [hEq, LowerState.toEvalState, hNotI64, Bool.false_eq_true, ↓reduceIte] at hEL2
      obtain ⟨e1, hC, hP⟩ := except_bind_ok hEL2; cases hP
      unfold evalOnnxConcat at hC
      obtain ⟨hIO, hC1⟩ := except_ite_throw_any_ops hC
      obtain ⟨ax, hAx, hC2⟩ := except_bind_ok hC1
      obtain ⟨hNe, hC3⟩ := except_ite_throw_any_ops hC2
      obtain ⟨_, hC4⟩ := except_ite_throw_any_ops hC3
      obtain ⟨ts, hTs, hC5⟩ := except_bind_ok hC4
      cases ts with
      | nil => cases hC5
      | cons t0 rest =>
        dsimp only at hC5
        obtain ⟨hRk, hC6⟩ := except_ite_throw_any_ops hC5
        obtain ⟨hBnd, hC7⟩ := except_ite_throw_any_ops hC6
        cases hEv : evalConcat (if ax < 0 then ax + (t0.shape.length : Int) else ax).toNat (t0 :: rest) with | none => simp [hEv] at hC7 | some y =>
        simp only [hEv] at hC7; cases hC7
        have hTsFull : lookupOnnxInputs "Concat" evalSt.env nd.inputs.toList = .ok (t0 :: rest) := by
          suffices ∀ (l : List String) (rs : List (TensorVal UInt16)),
              lookupOnnxInputs "Concat" localEnv l = .ok rs →
              lookupOnnxInputs "Concat" evalSt.env l = .ok rs from this _ _ hTs
          intro l; induction l with
          | nil => intro rs h; exact h
          | cons a r ih =>
            intro rs h; unfold lookupOnnxInputs at h ⊢
            cases hA : onnxValEnvLookup localEnv a with | none => simp [hA] at h | some v =>
            simp only [hA] at h; obtain ⟨tl, hTl, hP⟩ := except_bind_ok h; cases hP
            simp only [hSub _ _ hA, ih tl hTl, except_bind_ok_ops]; rfl
        refine ⟨y, by simp [onnxValEnvLookup], ?_⟩
        unfold evalOnnxNodeExtended evalOnnxConcat
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hNotI64E, hIO, hAx, hNe, hFreshParts.1, Option.isSome_none,
          hTsFull, hRk, hBnd, hEv]
    · cases hFoldable

theorem tryFoldFp16Const_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hFold : tryFoldFp16Const opset st nd = some st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨_, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold tryFoldFp16Const at hFold
  cases hIns : foldableFp16InputNames? st nd with
  | none => simp only [hIns] at hFold; cases hFold
  | some fp16Ins =>
    simp only [hIns] at hFold
    cases hCol : collectStaticFp16Env st fp16Ins with
    | none => simp only [hCol] at hFold; cases hFold
    | some localEnv =>
      simp only [hCol] at hFold
      cases hEvL : evalOnnxNodeExtended opset (st.toEvalState localEnv) nd with
      | error _ => simp only [hEvL] at hFold; cases hFold
      | ok stLocal' =>
        simp only [hEvL] at hFold
        cases hLuY : onnxValEnvLookup stLocal'.env nd.outputs[0]! with
        | none => simp only [hLuY] at hFold; cases hFold
        | some y =>
          simp only [hLuY] at hFold
          split at hFold
          · rename_i hLeMax
            cases hFold
            have hOut1 : nd.outputs.size = 1 := by
              unfold foldableFp16InputNames? at hIns
              split at hIns
              · cases hIns
              · rename_i hNe; simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hNe
            have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
              (isNameBoundInState_false_parts (hOutProps _ (by rw [array_toList_singleton hOut1]; simp)).2).1
            have hSub := collectStaticFp16Env_sub hRel fp16Ins localEnv hCol
            obtain ⟨y', hLuY', hEvalFull⟩ :=
              evalOnnxNodeExtended_foldable_lift hRel hDom hFresh hNotI64 hIns hSub hEvL
            have hYEq : y' = y := Option.some.inj (hLuY'.symm.trans hLuY)
            subst hYEq
            let words : Array UInt16 := Array.ofFn (n := shapeProd y'.shape) fun idx => y'.data idx
            let entry : OnnxStaticFp16Entry := {
              name := nd.outputs[0]!, shape := y'.shape, words := words, wordsSize := Array.size_ofFn
            }
            have hEntryTv : entry.toTensorVal = y' := by
              apply tensorVal_ext_u16 (show entry.toTensorVal.shape = y'.shape from rfl)
              intro i h1 h2
              dsimp only [entry, OnnxStaticFp16Entry.toTensorVal, words]
              have hLt : i < (Array.ofFn (n := shapeProd y'.shape) fun idx => y'.data idx).size := by
                simpa [Array.size_ofFn] using h2
              change (if h : i < _ then _ else _) = y'.data ⟨i, h2⟩
              rw [dite_eq_left hLt]; simp
            rw [← hEntryTv] at hEvalFull
            have hFp16Match' : InitEnvMatch st.fp16Inits ((nd.outputs[0]!, entry.toTensorVal) :: evalSt.env) :=
              initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv
            have hSymNoI : ∀ nm sv, lookupSymView st.symViews nm = some sv →
                onnxFp16InitLookup st.fp16Inits nm = none := fun nm sv hSv => by
              obtain ⟨_, _, _, hNoI⟩ := hRel.symValid nm sv hSv
              exact hNoI
            obtain ⟨hRel', hNN'⟩ := lowerStateRel_add_staticFp16 hRel hFreshEnv hFp16Match' hSymNoI
            have hEvalFull' : evalOnnxNodeExtended opset evalSt nd =
                .ok { evalSt with fp16Inits := st.fp16Inits, env := (nd.outputs[0]!, entry.toTensorVal) :: evalSt.env } := by
              simpa [hRel.fp16InitsEq] using hEvalFull
            exact lowerOnnxNodeExtResult_zero_nodes hEvalFull' hRel' hNN'
          · cases hFold

end Vane.Proofs.E2E
