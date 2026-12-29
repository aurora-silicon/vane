module

import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimHelpers.EnvRel

public section

/-!
# Dilated 1D Conv Basic Helpers (`Vane.Proofs.E2E.SimDilatedConv1D.Basic`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Const Step, Tap Slots, Signed Bounds & Mutual Exclusion
-- ============================================================================

theorem evalNode_const_fp16_init
    {nodeName : String} {outVid : ValueId} {outSh : List Nat}
    {envCur : Env CoreQuantScalar} (spec : OnnxInitSpec)
    (hPos : outSh.all (· > 0) = true)
    (hProd : shapeProd outSh = shapeProd spec.shape) :
    let tv : TensorVal UInt16 := {
      shape := outSh
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }
    evalNode onnxCoreQuantSem envCur {
      name := nodeName
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor tv)) := by
  intro tv
  have hBytes : spec.fp16Bytes.size = 2 * shapeProd outSh := hProd ▸ spec.bytesSize
  have hPosArr : ({ shape := outSh.toArray, dtype := .fp16 } : TensorType).hasPositiveDims = true := by
    unfold TensorType.hasPositiveDims; rw [← Array.all_toList]; simpa using hPos
  exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [] outVid _ tv rfl (by simp [lookupAll])
    (by
      simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
        coreFp16QuantEvalCompute, unliftFp16Tensors?, coreFp16EvalCompute,
        constPayloadToF16Words?, List.toList_toArray, hPosArr, hBytes,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        Option.map_some, List.map_cons, List.map_nil]
      rfl)
    (by simp [tv])

theorem convPhaseTapSlots_1_k (k : Nat) :
    (Machine.convPhaseTapSlots 1 k 1 1).toList = (List.range k).map some := by
  unfold Machine.convPhaseTapSlots Machine.convCeilDiv
  simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (1 + 1 - 1) / 1 = 1 from rfl, show (k + 1 - 1) / 1 = k from by omega,
    show List.range 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Nat.mul_one, Nat.zero_add, Nat.add_zero, Nat.zero_mul]
  apply List.map_congr_left
  intro c hc
  have hLt : c < k := List.mem_range.mp hc
  simp [hLt]

theorem convPhaseTapSlots_k_1 (k : Nat) :
    (Machine.convPhaseTapSlots k 1 1 1).toList = (List.range k).map some := by
  unfold Machine.convPhaseTapSlots Machine.convCeilDiv
  simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (1 + 1 - 1) / 1 = 1 from rfl, show (k + 1 - 1) / 1 = k from by omega,
    show List.range 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, Nat.mul_one, Nat.add_zero]
  have hGo : ∀ (l : List Nat), (∀ r ∈ l, r < k) →
      (l.flatMap fun r => [if decide (r < k) = true && decide (0 < 1) = true then some r else none]) =
      l.map some := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a rest ih =>
      have ha : a < k := hl a (List.mem_cons_self ..)
      simp only [List.flatMap_cons, List.map_cons, ha, decide_true, show decide (0 < 1) = true from rfl,
        Bool.and_self, ↓reduceIte, List.singleton_append]
      congr 1
      exact ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
  exact hGo (List.range k) (fun r hr => List.mem_range.mp hr)

theorem array_foldl_toList_eq {α β : Type} (arr : Array α) (f : β → α → β) (init : β) :
    arr.foldl f init = arr.toList.foldl f init := by
  rw [← Array.foldl_toList]

theorem foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ a ∈ l, ∀ acc, f acc a = g acc a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, h a (List.mem_cons_self ..) init]
    exact ih (g init a) (fun x hx acc => h x (List.mem_cons_of_mem _ hx) acc)

theorem dilated_signed_bounds_iff {q d r j kx pLSub : Nat}
    (hd : 0 < d) (hr : r < d) :
    let ixSub : Int := (j + kx : Nat) - (pLSub : Int)
    let ixDil : Int := ((j * d + r) * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
    (0 ≤ ixSub ∧ ixSub < (q : Int)) ↔ (0 ≤ ixDil ∧ ixDil < ((q * d : Nat) : Int)) := by
  intro ixSub ixDil
  have hRel : ixDil = ixSub * (d : Int) + (r : Int) := by
    dsimp only [ixSub, ixDil]
    push_cast
    have h1 : ((j * d + r) * 1 + kx * d : Int) = ((j : Int) + (kx : Int)) * (d : Int) + (r : Int) := by
      simp only [Int.mul_one, Int.add_mul]; omega
    rw [h1, Int.sub_mul]; omega
  rw [hRel]
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hrLo : (0 : Int) ≤ (r : Int) := Int.natCast_nonneg r
  have hrHi : (r : Int) < (d : Int) := Int.ofNat_lt.mpr hr
  constructor
  · intro ⟨hLo, hHi⟩
    refine ⟨?_, ?_⟩
    · have := Int.mul_nonneg hLo (Int.le_of_lt hdI); omega
    · have hMul := Int.mul_le_mul_of_nonneg_right (show ixSub + 1 ≤ (q : Int) by omega) (Int.le_of_lt hdI)
      rw [Int.add_mul, Int.one_mul] at hMul
      have hCast : ((q * d : Nat) : Int) = (q : Int) * (d : Int) := Int.natCast_mul q d
      omega
  · intro ⟨hLo, hHi⟩
    have hCast : ((q * d : Nat) : Int) = (q : Int) * (d : Int) := Int.natCast_mul q d
    rw [hCast] at hHi
    constructor
    · by_cases hNeg : ixSub < 0
      · have := Int.mul_le_mul_of_nonneg_right (show ixSub ≤ -1 by omega) (Int.le_of_lt hdI); omega
      · omega
    · by_cases hGeQ : (q : Int) ≤ ixSub
      · have := Int.mul_le_mul_of_nonneg_right hGeQ (Int.le_of_lt hdI); omega
      · omega

theorem dilated_signed_toNat {d r j kx pLSub : Nat}
    (hNonNeg : (0 : Int) ≤ ((j + kx : Nat) : Int) - (pLSub : Int)) :
    (((j * d + r) * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)).toNat =
      (((j + kx : Nat) : Int) - (pLSub : Int)).toNat * d + r := by
  have hLe : pLSub ≤ j + kx := by omega
  have h1 : (((j + kx : Nat) : Int) - (pLSub : Int)) = ((j + kx - pLSub : Nat) : Int) := by omega
  have h2 : (((j * d + r) * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)) =
      (((j + kx - pLSub) * d + r : Nat) : Int) := by
    have hNat : (j + kx - pLSub) * d + pLSub * d = (j + kx) * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hLe]
    have hNat2 : (j * d + r) * 1 + kx * d = (j + kx) * d + r := by
      rw [Nat.mul_one, Nat.add_mul]; omega
    omega
  rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]

private theorem except_ite_err {α : Type} {P : Prop} [Decidable P] {msg : String} {k : Except String α} {r : α}
    (h : (if P then Except.error msg else k) = .ok r) :
    ¬P ∧ k = .ok r := by
  by_cases hP : P
  · simp [hP] at h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

private theorem parseOnnxConv1DAttrsAux_ne_dilated (attrs : List OnnxAttribute)
    (acc r1 r2 : OnnxConv1DAttrs)
    (h1 : parseOnnxConv1DDilatedAttrsAux attrs acc = .ok r1)
    (h2 : parseOnnxConv1DAttrsAux attrs acc = .ok r2) :
    r1 = r2 ∧ (acc.dilation?.getD 1 ≤ 1 → r2.dilation?.getD 1 ≤ 1) := by
  induction attrs generalizing acc with
  | nil => cases h1; cases h2; exact ⟨rfl, id⟩
  | cons a rest ih =>
    unfold parseOnnxConv1DDilatedAttrsAux at h1; unfold parseOnnxConv1DAttrsAux at h2
    cases hNm : a.name == "auto_pad" with
    | true =>
      have hEq : a.name = "auto_pad" := beq_iff_eq.mp hNm; simp only [hEq] at h1 h2
      obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h1⟩ := except_ite_err h1
      obtain ⟨_, h2⟩ := except_ite_err h2; obtain ⟨_, h2⟩ := except_ite_err h2
      cases hU : String.fromUTF8? a.s with
      | none => simp [hU] at h1
      | some s =>
        simp only [hU] at h1 h2; obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h2⟩ := except_ite_err h2
        exact ih { acc with autoPad := s, hasAutoPad := true } h1 h2
    | false =>
      have hNe1 : a.name ≠ "auto_pad" := beq_eq_false_iff_ne.mp hNm
      cases hNm2 : a.name == "kernel_shape" with
      | true =>
        have hEq : a.name = "kernel_shape" := beq_iff_eq.mp hNm2; simp only [hEq] at h1 h2
        obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h1⟩ := except_ite_err h1
        obtain ⟨_, h2⟩ := except_ite_err h2; obtain ⟨_, h2⟩ := except_ite_err h2
        cases hL : a.ints.toList with
        | nil => simp [hL] at h1
        | cons k tl =>
          cases tl with
          | cons _ _ => simp [hL] at h1
          | nil =>
            simp only [hL] at h1 h2; obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h2⟩ := except_ite_err h2
            exact ih { acc with kernelShape? := some k.toNat } h1 h2
      | false =>
        have hNe2 : a.name ≠ "kernel_shape" := beq_eq_false_iff_ne.mp hNm2
        cases hNm3 : a.name == "strides" with
        | true =>
          have hEq : a.name = "strides" := beq_iff_eq.mp hNm3; simp only [hEq] at h1 h2
          obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h1⟩ := except_ite_err h1
          obtain ⟨_, h2⟩ := except_ite_err h2; obtain ⟨_, h2⟩ := except_ite_err h2
          cases hL : a.ints.toList with
          | nil => simp [hL] at h1
          | cons s tl =>
            cases tl with
            | cons _ _ => simp [hL] at h1
            | nil =>
              simp only [hL] at h1 h2; obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h2⟩ := except_ite_err h2
              exact ih { acc with stride? := some s.toNat } h1 h2
        | false =>
          have hNe3 : a.name ≠ "strides" := beq_eq_false_iff_ne.mp hNm3
          cases hNm4 : a.name == "pads" with
          | true =>
            have hEq : a.name = "pads" := beq_iff_eq.mp hNm4; simp only [hEq] at h1 h2
            obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h1⟩ := except_ite_err h1
            obtain ⟨_, h2⟩ := except_ite_err h2; obtain ⟨_, h2⟩ := except_ite_err h2
            cases hL : a.ints.toList with
            | nil => simp [hL] at h1
            | cons pl tl1 =>
              cases tl1 with
              | nil => simp [hL] at h1
              | cons pr tl2 =>
                cases tl2 with
                | cons _ _ => simp [hL] at h1
                | nil =>
                  simp only [hL] at h1 h2; obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h2⟩ := except_ite_err h2
                  exact ih { acc with pads? := some (pl.toNat, pr.toNat) } h1 h2
          | false =>
            have hNe4 : a.name ≠ "pads" := beq_eq_false_iff_ne.mp hNm4
            cases hNm5 : a.name == "dilations" with
            | true =>
              have hEq : a.name = "dilations" := beq_iff_eq.mp hNm5; simp only [hEq] at h1 h2
              obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h1⟩ := except_ite_err h1
              obtain ⟨_, h2⟩ := except_ite_err h2; obtain ⟨_, h2⟩ := except_ite_err h2
              cases hL : a.ints.toList with
              | nil => simp [hL] at h1
              | cons d tl =>
                cases tl with
                | cons _ _ => simp [hL] at h1
                | nil =>
                  simp only [hL] at h1 h2; obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨hD1N, h2⟩ := except_ite_err h2
                  have hD1 : d = 1 := Decidable.byContradiction fun hE => hD1N (bne_iff_ne.mpr hE)
                  subst hD1; have ⟨hEqR, hLe⟩ := ih { acc with dilation? := some 1 } h1 h2
                  exact ⟨hEqR, fun _ => hLe (by simp)⟩
            | false =>
              have hNe5 : a.name ≠ "dilations" := beq_eq_false_iff_ne.mp hNm5
              cases hNm6 : a.name == "group" with
              | true =>
                have hEq : a.name = "group" := beq_iff_eq.mp hNm6; simp only [hEq] at h1 h2
                obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h1⟩ := except_ite_err h1; obtain ⟨_, h1⟩ := except_ite_err h1
                obtain ⟨_, h2⟩ := except_ite_err h2; obtain ⟨_, h2⟩ := except_ite_err h2; obtain ⟨_, h2⟩ := except_ite_err h2
                exact ih { acc with group? := some a.i.toNat } h1 h2
              | false =>
                have hNe6 : a.name ≠ "group" := beq_eq_false_iff_ne.mp hNm6
                split at h1 <;> first | exact absurd (by assumption) hNe1 | exact absurd (by assumption) hNe2 |
                  exact absurd (by assumption) hNe3 | exact absurd (by assumption) hNe4 |
                  exact absurd (by assumption) hNe5 | exact absurd (by assumption) hNe6 | cases h1

theorem evalOnnxNode_conv_error_of_dilated
    {opset : Int} {fp16Inits : List OnnxInitSpec} {qInits : OnnxQuantInitMap}
    {i64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {env : OnnxValEnv}
    {nd : OnnxNode} {attrs : OnnxConv1DAttrs} {x : TensorVal UInt16}
    (hOp : nd.opType = "Conv")
    (hInGe1 : nd.inputs.size ≥ 1)
    (hXLu : onnxValEnvLookup env nd.inputs[0]! = some x)
    (hXLen : x.shape.length = 3)
    (hNotQ : (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hDil : parseOnnxConv1DDilatedAttrs nd.attributes.toList = .ok attrs)
    (hDGe2 : 2 ≤ attrs.dilation?.getD 1) :
    ∃ err, evalOnnxNode opset fp16Inits qInits i64Inits deqEnv env nd = .error err := by
  cases hEv : evalOnnxNode opset fp16Inits qInits i64Inits deqEnv env nd with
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
    simp only [hInGe1, hXLu, hXLen, beq_self_eq_true, hNotQ, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨_, hC1D, _⟩ := except_bind_ok h4
    unfold evalOnnxConv1D at hC1D
    obtain ⟨_, h1'⟩ := except_ite_throw_any hC1D
    obtain ⟨_, h2'⟩ := except_ite_throw_any h1'
    obtain ⟨_, h3'⟩ := except_ite_throw_any h2'
    cases hLuX : onnxValEnvLookup env nd.inputs[0]! with
    | none => simp [hLuX] at h3'
    | some x =>
      simp only [hLuX] at h3'
      obtain ⟨_, h4'⟩ := except_ite_throw_any h3'
      cases hLuW : onnxValEnvLookup env nd.inputs[1]! with
      | none => simp [hLuW] at h4'
      | some w =>
        simp only [hLuW] at h4'
        cases hBn : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
        | none =>
          simp only [hBn, pure, Except.pure, bind, Except.bind] at h4'
          obtain ⟨attrs2, hParse1D, _⟩ := except_bind_ok h4'
          have ⟨hEq, hLe1⟩ := parseOnnxConv1DAttrsAux_ne_dilated nd.attributes.toList {} attrs attrs2 hDil hParse1D
          have hLe : attrs.dilation?.getD 1 ≤ 1 := hEq ▸ hLe1 (by simp)
          omega
        | some bn =>
          simp only [hBn] at h4'
          by_cases hIsN : (onnxFp16InitLookup fp16Inits bn).isNone = true
          · simp only [hIsN, ↓reduceIte] at h4'; cases h4'
          · simp only [Bool.eq_false_iff.mpr hIsN, Bool.false_eq_true, ↓reduceIte] at h4'
            cases hLuB : onnxValEnvLookup env bn with
            | none => simp only [hLuB] at h4'; cases h4'
            | some b =>
              simp only [hLuB, pure, Except.pure, bind, Except.bind] at h4'
              obtain ⟨attrs2, hParse1D, _⟩ := except_bind_ok h4'
              have ⟨hEq, hLe1⟩ := parseOnnxConv1DAttrsAux_ne_dilated nd.attributes.toList {} attrs attrs2 hDil hParse1D
              have hLe : attrs.dilation?.getD 1 ≤ 1 := hEq ▸ hLe1 (by simp)
              omega
end Vane.Proofs.E2E
