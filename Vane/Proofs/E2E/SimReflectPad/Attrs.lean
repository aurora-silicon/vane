module

import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
public import Vane.Spec.OnnxGraphSem

public section

/-!
# Reflect-Pad Attribute Disjointness (`Vane.Proofs.E2E.SimReflectPad.Attrs`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- 3. Mutual Exclusion vs Constant-Mode `evalOnnxNode` & `lowerPadReflect_sim`
-- ============================================================================

private theorem parseOnnxPadReflectAttrs_disjoint_const (attrs : List OnnxAttribute) {r : OnnxPadAttrs}
    (hRef : parseOnnxPadReflectAttrs attrs = .ok r) :
    ∃ err, parseOnnxPadAttrs attrs = .error err := by
  unfold parseOnnxPadReflectAttrs at hRef
  unfold parseOnnxPadAttrs
  cases attrs with
  | nil => simp [parseOnnxPadReflectAttrsAux] at hRef
  | cons a rest =>
    unfold parseOnnxPadReflectAttrsAux at hRef
    unfold parseOnnxPadAttrsAux
    cases hNm : a.name == "mode" with
    | false =>
      have hNe : a.name ≠ "mode" := beq_eq_false_iff_ne.mp hNm
      split at hRef
      · rename_i hEq; exact absurd hEq hNe
      · cases hRef
    | true =>
      have hEq : a.name = "mode" := beq_iff_eq.mp hNm
      rw [hEq] at hRef ⊢
      dsimp only at hRef ⊢
      by_cases hTy : (a.attrType != 0 && a.attrType != 3) = true
      · simp only [hTy, ↓reduceIte] at hRef; cases hRef
      · have hTyF := Bool.eq_false_iff.mpr hTy
        simp only [hTyF, Bool.false_eq_true, ↓reduceIte] at hRef ⊢
        cases hUtf : String.fromUTF8? a.s with
        | none => simp [hUtf] at hRef
        | some s =>
          simp only [hUtf] at hRef ⊢
          by_cases hIsRef : (s != "reflect") = true
          · simp only [hIsRef, ↓reduceIte] at hRef; cases hRef
          · have hEqRef : s = "reflect" := by
              have hF := Bool.eq_false_iff.mpr hIsRef
              exact bne_eq_false_iff_eq.mp hF
            subst hEqRef
            exact ⟨_, rfl⟩

theorem evalOnnxNode_pad_error_of_reflect
    {opset : Int} {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 : OnnxInt64InitMap} {deq : OnnxDeqWeightMap} {env : OnnxValEnv}
    {nd : OnnxNode} {r : OnnxPadAttrs}
    (hOp : nd.opType = "Pad")
    (hRef : parseOnnxPadReflectAttrs nd.attributes.toList = .ok r) :
    ∃ err, evalOnnxNode opset fp16 q i64 deq env nd = .error err := by
  obtain ⟨errP, hPadErr⟩ := parseOnnxPadReflectAttrs_disjoint_const nd.attributes.toList hRef
  cases hEv : evalOnnxNode opset fp16 q i64 deq env nd with
  | error e => exact ⟨e, rfl⟩
  | ok res =>
    exfalso
    unfold evalOnnxNode at hEv
    obtain ⟨_, h1⟩ := except_ite_throw_any hEv
    obtain ⟨_, _, h2⟩ := except_bind_ok h1
    obtain ⟨_, _, h3⟩ := except_bind_ok h2
    obtain ⟨_, _, h4⟩ := except_bind_ok h3
    rw [hOp] at h4
    dsimp only at h4
    obtain ⟨env', hPad, _⟩ := except_bind_ok h4
    unfold evalOnnxPad at hPad
    obtain ⟨_, h5⟩ := except_ite_prop_throw_any hPad
    obtain ⟨_, h6⟩ := except_ite_throw_any h5
    obtain ⟨_, hParse, _⟩ := except_bind_ok h6
    rw [hPadErr] at hParse; cases hParse


end Vane.Proofs.E2E
