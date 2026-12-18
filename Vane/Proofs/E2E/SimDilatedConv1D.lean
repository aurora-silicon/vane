module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimViewHelpers
import Vane.Proofs.E2E.SimCasW1D
import Vane.Proofs.E2E.SimDeinterleave1D
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX Dilated 1D Conv Simulation (`Vane.Proofs.E2E.SimDilatedConv1D`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for dilated 3D ONNX 1D `Conv`
(`dilations = [d]`, `d ≥ 2`, `stride = 1`, `1 ≤ K ≤ 16`, `group ∈ {1, Cin}`,
`win % d == 0`, `pL % d == 0`, `pR % d == 0`) via `emitDeinterleave1D`, single native
`d = 1` `CoreOp.conv` (`1×K` when `K ≤ 8`, `K×1` when `9 ≤ K ≤ 16`), and
`emitFlattenHWScalable`.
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

private theorem evalNode_const_fp16_init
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

private theorem convPhaseTapSlots_1_k (k : Nat) :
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

private theorem convPhaseTapSlots_k_1 (k : Nat) :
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

private theorem array_foldl_toList_eq {α β : Type} (arr : Array α) (f : β → α → β) (init : β) :
    arr.foldl f init = arr.toList.foldl f init := by
  rw [← Array.foldl_toList]

private theorem foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ a ∈ l, ∀ acc, f acc a = g acc a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, h a (List.mem_cons_self ..) init]
    exact ih (g init a) (fun x hx acc => h x (List.mem_cons_of_mem _ hx) acc)

private theorem dilated_signed_bounds_iff {q d r j kx pLSub : Nat}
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

private theorem dilated_signed_toNat {d r j kx pLSub : Nat}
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

private theorem evalOnnxNode_conv_error_of_dilated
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

-- ============================================================================
-- 2. Core-Conv Pixel Equivalence (`evalCoreConvVal_dilated_eq_spec`)
-- ============================================================================

private theorem evalCoreConvVal_dilated_eq_spec
    {cin cout cinW k q d pLSub pRSub qOut groups : Nat}
    (hc : 0 < cin) (hcout : 0 < cout) (hq : 0 < q) (hd : 0 < d)
    (hkPos : 0 < k) (hkLe : k ≤ 16)
    (hCinLe : cin ≤ 65535) (_hCoutLe : cout ≤ 65535) (hWinLe : q * d ≤ 65535) (hWoutLe : qOut * d ≤ 65535)
    (hGrp : groups = 1 ∨ (groups = cin ∧ cout = cin ∧ 1 < cin))
    (hCinW : cinW = cin / groups)
    (hPLLt : pLSub < k) (hPRLt : pRSub < k)
    (hPadGe : q + pLSub + pRSub ≥ k)
    (hQOut : qOut = q + pLSub + pRSub - k + 1)
    (hK1Grp : ¬(k = 1 ∧ groups ≠ 1))
    (hK2Edge : ¬(k = 2 ∧ pLSub = 0 ∧ (qOut - 1) + 2 > q))
    {x xDeint : TensorVal UInt16} {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    (hXSh : x.shape = [1, cin, q * d])
    (hXDeintSh : xDeint.shape = [1, cin, d, q])
    (hXDeintAt : ∀ (ci r ji : Nat), ci < cin → r < d → ji < q →
      ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, r, ji] < shapeProd xDeint.shape)
        (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + r] < shapeProd x.shape),
        xDeint.data ⟨flatIndex [1, cin, d, q] [0, ci, r, ji], h1⟩ =
          x.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + r], h2⟩)
    (hWSpecSh : wSpec.shape = [cout, cinW, k])
    (hBSpecSh : ∀ bs, bSpec? = some bs → bs.shape = [cout]) :
    let wOnnx : TensorVal UInt16 := {
      shape := wSpec.shape
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs => {
      shape := bs.shape
      data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000
    }
    let isDw : Bool := groups == cin && cout == cin && cin > 1
    let ySpec : TensorVal UInt16 := {
      shape := [1, cout, qOut * d]
      data := fun idx =>
        let oc := idx.val / (qOut * d)
        let ox := idx.val % (qOut * d)
        let acc0 := Machine.biasToQ15 (match bOnnx? with
          | none => 0x0000
          | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
        let acc := (List.range cinW).foldl (fun accCi ci =>
          let inCh := if isDw then oc else ci
          (List.range k).foldl (fun accKx kx =>
            let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
            let xv : UInt16 :=
              if 0 ≤ ixSigned ∧ ixSigned < ((q * d : Nat) : Int) then
                let flat := inCh * (q * d) + ixSigned.toNat
                if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
              else 0x0000
            let wFlat := (oc * cinW + ci) * k + kx
            let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
            Machine.macAdd accKx (Machine.macProd xv wv)
          ) accCi
        ) acc0
        Machine.q15ToFp16 acc
    }
    ∃ y4Tr : TensorVal UInt16,
      y4Tr.shape = [1, cout, qOut, d] ∧
      (∀ idx, isF16NaN (y4Tr.data idx) = false) ∧
      evalReshape #[1, cout, qOut * d] y4Tr = some ySpec ∧
      (if k ≤ 8 then
        let w4 : TensorVal UInt16 := {
          shape := [cout, cinW, 1, k]
          data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
        }
        ∃ yc : TensorVal UInt16,
          evalCoreConvVal 1 k 1 1 #[0, pLSub, 0, pRSub] groups .none xDeint w4 bOnnx?
            { shape := #[1, cout, d, qOut], dtype := .fp16 } = some [yc] ∧
          yc.shape = [1, cout, d, qOut] ∧
          evalTranspose #[0, 1, 3, 2] yc = some y4Tr
      else
        let w4 : TensorVal UInt16 := {
          shape := [cout, cinW, k, 1]
          data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
        }
        ∃ xT : TensorVal UInt16,
          evalTranspose #[0, 1, 3, 2] xDeint = some xT ∧
          xT.shape = [1, cin, q, d] ∧
          evalCoreConvVal k 1 1 1 #[pLSub, 0, pRSub, 0] groups .none xT w4 bOnnx?
            { shape := #[1, cout, qOut, d], dtype := .fp16 } = some [y4Tr]) := by
  intro wOnnx bOnnx? isDw ySpec
  have hQOutPos : 0 < qOut := by omega
  have hQLe : q ≤ 65535 := by have := Nat.le_mul_of_pos_right q hd; omega
  have hDLe : d ≤ 65535 := by have := Nat.le_mul_of_pos_left d hQOutPos; omega
  have hQOutLe : qOut ≤ 65535 := by have := Nat.le_mul_of_pos_right qOut hd; omega
  have hIsDwEq : isDw = (!(1 == 1 && k == 1 && 1 == 1 && 1 == 1) && groups == cin && cout == cin && cin > 1) := by
    dsimp only [isDw]
    cases hK1 : (k == 1)
    · simp
    · have hk1 : k = 1 := beq_iff_eq.mp hK1
      have hg1 : groups = 1 := by
        by_cases hG : groups = 1
        · exact hG
        · exact False.elim (hK1Grp ⟨hk1, hG⟩)
      subst hg1
      by_cases hC1 : cin = 1
      · subst hC1; simp
      · have hNe : (1 == cin) = false := beq_false_of_ne (Ne.symm hC1)
        simp [hNe]
  have hCinWEq : cinW = if isDw then 1 else cin := by
    dsimp only [isDw]
    rcases hGrp with rfl | ⟨rfl, rfl, hCinGt1⟩
    · by_cases hC1 : cin = 1
      · subst hC1; simp [hCinW]
      · have hNe : (1 == cin) = false := beq_false_of_ne (Ne.symm hC1)
        simp [hNe, hCinW]
    · simp [hCinGt1, hCinW, Nat.div_self hc]
  have hBiasMatch : ∀ oc, oc < cout →
      (match bOnnx?.map (fun b => Array.ofFn (n := cout) fun i =>
          if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) with
        | none => 0x0000
        | some arr => arr.getD oc 0x0000) =
      (match bOnnx? with
        | none => 0x0000
        | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000) := by
    intro oc hOc
    dsimp only [bOnnx?]
    cases hBS : bSpec? with
    | none => rfl
    | some bs => simp [hOc]
  have hProdY : shapeProd [1, cout, qOut * d] = shapeProd [1, cout, qOut, d] := by
    simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  have hPosY3 : ([1, cout, qOut * d] : List Nat).all (· > 0) = true := by
    simp [hcout, Nat.mul_pos hQOutPos hd]
  have hInChLtFn : ∀ (oc ci : Nat), oc < cout → ci < cinW → (if isDw = true then oc else ci) < cin := by
    intro oc ci hOc hCiLt
    by_cases hDw : isDw = true
    · simp only [hDw, ↓reduceIte]
      dsimp only [isDw] at hDw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDw
      rcases hDw with ⟨⟨_, hEqC⟩, _⟩; omega
    · simp only [Bool.eq_false_iff.mpr hDw, Bool.false_eq_true, ↓reduceIte]
      have : cinW ≤ cin := by rw [hCinW]; exact Nat.div_le_self cin groups
      omega
  by_cases hK8 : k ≤ 8
  · simp only [hK8, ↓reduceIte]
    let w4 : TensorVal UInt16 := {
      shape := [cout, cinW, 1, k]
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    let inD : TensorDims := { c := cin, h := d, w := q }
    let outD : TensorDims := { c := cout, h := d, w := qOut }
    have hInD : logicalToDims? xDeint.shape = some inD := by
      rw [hXDeintSh]; unfold logicalToDims?; simp [hc, hd, hq, inD]
    have hOutD : logicalToDims? [1, cout, d, qOut] = some outD := by
      unfold logicalToDims?; simp [hcout, hd, hQOutPos, outD]
    have hGeom : checkCoreConvGeom? inD outD 1 k 1 1 #[0, pLSub, 0, pRSub] groups = some (0, pLSub, isDw) := by
      unfold checkCoreConvGeom?
      dsimp only [inD, outD]
      have hIs1 : (1 == 1 && k == 1 && 1 == 1 && 1 == 1) = (k == 1) := by simp
      have hGrpOk : (if (1 == 1 && k == 1 && 1 == 1 && 1 == 1) = true then
          groups == 1 && 0 == 0 && pLSub == 0 && 0 == 0 && pRSub == 0
        else groups == 1 || (groups == cin && cout == cin)) = true := by
        rw [hIs1]
        by_cases hk1 : k = 1
        · subst hk1
          have hg1 : groups = 1 := by
            by_cases hG : groups = 1
            · exact hG
            · exact False.elim (hK1Grp ⟨rfl, hG⟩)
          subst hg1; simp [show pLSub = 0 by omega, show pRSub = 0 by omega]
        · simp only [beq_false_of_ne hk1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rcases hGrp with rfl | ⟨rfl, rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
      have hK2Bool : (!(k == 2 && pLSub == 0 && decide ((qOut - 1) * 1 + 2 > q))) = true := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        by_cases h1 : k = 2
        · by_cases h2 : pLSub = 0
          · right; intro hGt; exact hK2Edge ⟨h1, h2, by omega⟩
          · left; right; exact h2
        · left; left; exact h1
      have hD1No2 : (!(1 == 2 && 0 == 0 && decide ((d - 1) * 1 + 2 > d))) = true := by simp
      rw [hGrpOk, hK2Bool, hD1No2, ← hIsDwEq]
      simp only [show (1 ≤ 1) from Nat.le_refl 1, show (1 ≤ 16) from by decide,
        show (1 ≤ k) from hkPos, hK8, hPLLt, hPRLt, hPadGe, show d + 0 + 0 ≥ 1 from by omega,
        show (d + 0 + 0 - 1) / 1 + 1 = d from by omega, show (q + pLSub + pRSub - k) / 1 + 1 = qOut from by omega,
        decide_true, Bool.true_and, Bool.and_true, Bool.true_or, beq_self_eq_true]
      rfl
    have hWB : coreConvWBShapeOk w4 bOnnx? inD.c outD.c 1 k isDw = true := by
      unfold coreConvWBShapeOk; dsimp only [inD, outD, w4, bOnnx?]; rw [← hCinWEq]
      cases hBS : bSpec? with
      | none => simp
      | some bs => simp [hBSpecSh bs hBS]
    obtain ⟨yc, hEvC, hYCSh, hYCNN⟩ :=
      evalCoreConvVal_exists_none (by rw [hXDeintSh]; rfl) hInD hOutD hGeom hWB
    obtain ⟨y4Tr, hEvTr, hY4TrSh, hY4TrAt⟩ := evalTranspose_0132_4d_ext hcout hd hQOutPos yc hYCSh
    have hY4TrNN : ∀ idx, isF16NaN (y4Tr.data idx) = false := by
      intro idx
      have hProd4 : shapeProd y4Tr.shape = cout * (qOut * d) := by rw [hY4TrSh]; simp [shapeProd]
      have hi : idx.val < cout * (qOut * d) := hProd4 ▸ idx.isLt
      have hQDPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
      let ci := idx.val / (qOut * d); let rem := idx.val % (qOut * d)
      let ji := rem / d; let ri := rem % d
      have hCi : ci < cout := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      have hRem : rem < qOut * d := Nat.mod_lt _ hQDPos
      have hJi : ji < qOut := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hRem)
      have hRi : ri < d := Nat.mod_lt _ hd
      have hFlat : flatIndex [1, cout, qOut, d] [0, ci, ji, ri] = idx.val := by
        simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
        have h1 : ji * d + ri = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem d
        have h2 : ci * (qOut * d) + rem = idx.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val (qOut * d)
        have h3 : (ci * qOut + ji) * d + ri = ci * (qOut * d) + (ji * d + ri) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        omega
      have h1 : flatIndex [1, cout, qOut, d] [0, ci, ji, ri] < shapeProd y4Tr.shape := hFlat.symm ▸ idx.isLt
      have h2 : flatIndex [1, cout, d, qOut] [0, ci, ri, ji] < shapeProd yc.shape := by
        rw [hYCSh]; exact flatIndex_4d_lt hCi hRi hJi
      rw [show idx = ⟨flatIndex [1, cout, qOut, d] [0, ci, ji, ri], h1⟩ from Fin.ext hFlat.symm,
        hY4TrAt ci ji ri hCi hJi hRi h1 h2]
      exact hYCNN _
    have hY4EqSpec : evalReshape #[1, cout, qOut * d] y4Tr = some ySpec := by
      have hProd' : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by rw [hY4TrSh]; exact hProdY
      rw [evalReshape_exact hPosY3 hProd']
      congr 1
      apply tensorVal_ext_u16 (by rfl)
      intro idx h1 h2
      have hProd3 : shapeProd [1, cout, qOut * d] = cout * (qOut * d) := by simp [shapeProd]
      have hQDPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
      have hi : idx < cout * (qOut * d) := hProd3 ▸ h1
      obtain ⟨oc, hOcEq⟩ : ∃ oc, oc = idx / (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ox, hOxEq⟩ : ∃ ox, ox = idx % (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ji, hJiEq⟩ : ∃ ji, ji = ox / d := ⟨_, rfl⟩
      obtain ⟨ri, hRiEq⟩ : ∃ ri, ri = ox % d := ⟨_, rfl⟩
      have hOc : oc < cout := by rw [hOcEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      have hOx : ox < qOut * d := by rw [hOxEq]; exact Nat.mod_lt _ hQDPos
      have hJi : ji < qOut := by rw [hJiEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hOx)
      have hRi : ri < d := by rw [hRiEq]; exact Nat.mod_lt _ hd
      have hOxDecomp : ji * d + ri = ox := by rw [hJiEq, hRiEq, Nat.mul_comm]; exact Nat.div_add_mod ox d
      have hFlat4 : flatIndex [1, cout, qOut, d] [0, oc, ji, ri] = idx := by
        simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
        have h2' : oc * (qOut * d) + ox = idx := by rw [hOcEq, hOxEq, Nat.mul_comm]; exact Nat.div_add_mod idx (qOut * d)
        have h3 : (oc * qOut + ji) * d + ri = oc * (qOut * d) + (ji * d + ri) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        omega
      have hLt4 : flatIndex [1, cout, qOut, d] [0, oc, ji, ri] < shapeProd y4Tr.shape := hFlat4.symm ▸ (hProd' ▸ h1)
      have hLtC : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] < shapeProd yc.shape := by
        rw [hYCSh]; exact flatIndex_4d_lt hOc hRi hJi
      have hFin4 : (⟨idx, hProd' ▸ h1⟩ : Fin (shapeProd y4Tr.shape)) =
          ⟨flatIndex [1, cout, qOut, d] [0, oc, ji, ri], hLt4⟩ := Fin.ext hFlat4.symm
      dsimp only
      rw [hFin4, hY4TrAt oc ji ri hOc hJi hRi hLt4 hLtC]
      have hYCEq : yc = tensorToTensorValLogical [1, cout, d, qOut] outD hOutD (fun ch r col =>
          ConvActDesc.none.eval (Machine.evalNeConvPixel inD.h inD.w (if isDw then 1 else inD.c) 1 k 1 1 0 pLSub isDw
            (fun ch y x => if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tensorValToTensorLogical inD xDeint hInD ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            (fun oc ci tp => let idx := (oc * (if isDw then 1 else inD.c) + ci) * (1 * k) + tp; if hi : idx < shapeProd w4.shape then w4.data ⟨idx, hi⟩ else 0x0000)
            (fun oc => match bOnnx?.map (fun b => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) with | none => 0x0000 | some b => b.getD oc 0x0000)
            ch.val r.val col.val)) := by
        have hEvCUnf := hEvC
        unfold evalCoreConvVal at hEvCUnf
        have hPairC : convShapePairOk xDeint.shape [1, cout, d, qOut] 1 k 1 1 #[0, pLSub, 0, pRSub] groups = true := by
          rw [hXDeintSh]; rfl
        simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray, hPairC,
          Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hEvCUnf
        split at hEvCUnf
        · rename_i inD' outD' actDesc hI hO hA
          have hEq1 : inD' = inD := Option.some.inj (hI.symm.trans hInD)
          have hEq2 : outD' = outD := Option.some.inj (hO.symm.trans hOutD)
          have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
          subst hEq1; subst hEq2; subst hEq3
          rw [hGeom] at hEvCUnf; dsimp only at hEvCUnf; rw [hWB] at hEvCUnf
          simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?, Option.some.injEq, List.cons.injEq, and_true] at hEvCUnf
          exact hEvCUnf.symm
        · rename_i hContra
          exact False.elim (hContra _ _ _ hInD hOutD rfl)
      subst hYCEq
      dsimp only [tensorToTensorValLogical, ConvActDesc.eval, ySpec]
      have hFlatCVal : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] = oc * (d * qOut) + (ri * qOut + ji) := by
        simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]; omega
      have hRemLt : ri * qOut + ji < d * qOut := by
        have h1' : (ri + 1) * qOut ≤ d * qOut := Nat.mul_le_mul_right qOut (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1'; omega
      have hIdxDiv1 : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] / (d * qOut) = oc := by
        rw [hFlatCVal, Nat.mul_comm oc (d * qOut),
          Nat.mul_add_div (Nat.mul_pos hd hQOutPos), Nat.div_eq_of_lt hRemLt, Nat.add_zero]
      have hIdxRem1 : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] % (d * qOut) = ri * qOut + ji := by
        rw [hFlatCVal, Nat.mul_comm oc (d * qOut), Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
      have hIdxDiv2 : (ri * qOut + ji) / qOut = ri := by
        rw [Nat.mul_comm ri qOut, Nat.mul_add_div hQOutPos, Nat.div_eq_of_lt hJi, Nat.add_zero]
      have hIdxRem2 : (ri * qOut + ji) % qOut = ji := by
        rw [Nat.mul_comm ri qOut, Nat.mul_add_mod, Nat.mod_eq_of_lt hJi]
      dsimp only [inD, outD]
      simp only [hIdxDiv1, hIdxRem1, hIdxDiv2, hIdxRem2, ← hOcEq, ← hOxEq]
      unfold Machine.evalNeConvPixel
      simp only [array_foldl_toList_eq, convPhaseTapSlots_1_k]
      congr 1
      rw [← hCinWEq, show Machine.biasToQ15 _ = Machine.biasToQ15 _ from congrArg Machine.biasToQ15 (hBiasMatch oc hOc)]
      apply foldl_congr_mem
      intro ci hCiMem accCi
      have hCiLt : ci < cinW := List.mem_range.mp hCiMem
      rw [List.foldl_map]; dsimp only
      apply foldl_congr_mem
      intro kx hKxMem accKx
      have hKxLt : kx < k := List.mem_range.mp hKxMem
      simp only [Nat.div_eq_of_lt hKxLt, Nat.mod_eq_of_lt hKxLt, Nat.mul_one, Nat.add_zero,
        Int.ofNat_zero, Int.sub_zero, Bool.false_eq_true, ↓reduceIte]
      have hInChLt := hInChLtFn oc ci hOc hCiLt
      have hWValEq : (if hi : (oc * cinW + ci) * (1 * k) + kx < shapeProd w4.shape then
            w4.data ⟨(oc * cinW + ci) * (1 * k) + kx, hi⟩ else 0x0000) =
          (if hW : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape then
            wOnnx.data ⟨(oc * cinW + ci) * k + kx, hW⟩ else 0x0000) := by
        have hWProdEq : shapeProd w4.shape = shapeProd wOnnx.shape := by
          dsimp only [w4, wOnnx]; rw [hWSpecSh]; simp [shapeProd]
        simp only [Nat.one_mul, hWProdEq]
        by_cases hIn : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape <;> simp [hIn, w4, wOnnx]
      rw [hWValEq]; congr 2
      have hRI : (0 : Int) ≤ (ri : Int) ∧ (ri : Int) < (d : Int) := ⟨Int.natCast_nonneg ri, Int.ofNat_lt.mpr hRi⟩
      have hIff := dilated_signed_bounds_iff (q := q) (d := d) (r := ri) (j := ji) (kx := kx) (pLSub := pLSub) hd hRi
      dsimp only at hIff
      have hCondIff : (0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) ∧
          0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)) ↔
          (0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
           ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) := by
        have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
        rw [hMul1, ← hIff]
        exact ⟨fun ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ => ⟨hRI.1, hRI.2, h3, h4⟩⟩
      by_cases hSub : 0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)
      · have hL : 0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) ∧
            0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) :=
          ⟨hRI.1, hRI.2, hSub.1, hSub.2⟩
        have hR := hCondIff.mp hL
        have hIxSubLt : (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q := by omega
        have hInBounds : (if isDw = true then oc else ci) < cin ∧ ri < d ∧
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q := ⟨hInChLt, hRi, hIxSubLt⟩
        have hToNat : (((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int)).toNat =
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri := by
          have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
          rw [hMul1]; exact dilated_signed_toNat hSub.1
        simp only [hL, hR, and_self, ↓reduceIte, Int.toNat_natCast, hInBounds, ↓reduceDIte, hToNat]
        dsimp only [tensorValToTensorLogical, flatIdx4D]
        have hDeintIdxEq : (if isDw = true then oc else ci) * (d * q) + ri * q +
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat =
            flatIndex [1, cin, d, q] [0, if isDw = true then oc else ci, ri,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
        have hXIdxEq : (if isDw = true then oc else ci) * (q * d) +
            ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri) =
            flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have hXLt : flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] < shapeProd x.shape := by
          rw [hXSh]; simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
          have h1' : ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat + 1) * d ≤ q * d :=
            Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1'
          have h2' : ((if isDw = true then oc else ci) + 1) * (q * d) ≤ cin * (q * d) :=
            Nat.mul_le_mul_right (q * d) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2'; omega
        have hDeintLt : flatIndex [1, cin, d, q] [0, if isDw = true then oc else ci, ri,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat] < shapeProd xDeint.shape := by
          rw [hXDeintSh]; exact flatIndex_4d_lt hInChLt hRi hIxSubLt
        simp only [hDeintIdxEq, hXIdxEq, hXLt, ↓reduceDIte]
        exact hXDeintAt _ ri _ hInChLt hRi hIxSubLt hDeintLt hXLt
      · have hNotL : ¬(0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) ∧
            0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)) :=
          fun h => hSub ⟨h.2.2.1, h.2.2.2⟩
        have hNotR : ¬(0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
            ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) :=
          fun h => hNotL (hCondIff.mpr h)
        simp only [hNotL, hNotR, ↓reduceIte]
    exact ⟨y4Tr, hY4TrSh, hY4TrNN, hY4EqSpec, yc, hEvC, hYCSh, hEvTr⟩
  · -- Case 9 ≤ k ≤ 16: transpose xDeint [1, cin, d, q] → xT [1, cin, q, d], run K×1 conv!
    simp only [hK8, ↓reduceIte]
    let w4 : TensorVal UInt16 := {
      shape := [cout, cinW, k, 1]
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    obtain ⟨xT, hEvXT, hXTSh, hXTAt⟩ := evalTranspose_0132_4d_ext hc hd hq xDeint hXDeintSh
    let inD : TensorDims := { c := cin, h := q, w := d }
    let outD : TensorDims := { c := cout, h := qOut, w := d }
    have hInD : logicalToDims? xT.shape = some inD := by
      rw [hXTSh]; unfold logicalToDims?; simp [hc, hq, hd, inD]
    have hOutD : logicalToDims? [1, cout, qOut, d] = some outD := by
      unfold logicalToDims?; simp [hcout, hQOutPos, hd, outD]
    have hGeom : checkCoreConvGeom? inD outD k 1 1 1 #[pLSub, 0, pRSub, 0] groups = some (pLSub, 0, isDw) := by
      unfold checkCoreConvGeom?
      dsimp only [inD, outD]
      have hk1F : (k == 1) = false := beq_false_of_ne (by omega)
      have hk2F : (k == 2) = false := beq_false_of_ne (by omega)
      have hIs1F : (k == 1 && 1 == 1 && 1 == 1 && 1 == 1) = false := by simp [hk1F]
      have hGrpOk : (groups == 1 || (groups == cin && cout == cin)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases hGrp with rfl | ⟨rfl, rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      have hD1No2 : (!(1 == 2 && 0 == 0 && decide ((d - 1) * 1 + 2 > d))) = true := by simp
      rw [hIs1F, hGrpOk, hk2F, hD1No2]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_and,
        show (1 ≤ k) from hkPos, hkLe, show (1 ≤ 1) from Nat.le_refl 1, show (1 ≤ 8) from by decide,
        hPLLt, hPRLt, hPadGe, show (0 < 1) from by decide, show d + 0 + 0 ≥ 1 from by omega,
        show (d + 0 + 0 - 1) / 1 + 1 = d from by omega, show (q + pLSub + pRSub - k) / 1 + 1 = qOut from by omega,
        decide_true, Bool.and_true, beq_self_eq_true]
      rfl
    have hWB : coreConvWBShapeOk w4 bOnnx? inD.c outD.c k 1 isDw = true := by
      unfold coreConvWBShapeOk; dsimp only [inD, outD, w4, bOnnx?]; rw [← hCinWEq]
      cases hBS : bSpec? with
      | none => simp
      | some bs => simp [hBSpecSh bs hBS]
    obtain ⟨y4Tr, hEvC, hY4TrSh, hY4TrNN⟩ :=
      evalCoreConvVal_exists_none (by rw [hXTSh]; rfl) hInD hOutD hGeom hWB
    have hY4EqSpec : evalReshape #[1, cout, qOut * d] y4Tr = some ySpec := by
      have hProd' : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by rw [hY4TrSh]; exact hProdY
      rw [evalReshape_exact hPosY3 hProd']
      congr 1
      apply tensorVal_ext_u16 (by rfl)
      intro idx h1 h2
      have hProd3 : shapeProd [1, cout, qOut * d] = cout * (qOut * d) := by simp [shapeProd]
      have hQDPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
      have hi : idx < cout * (qOut * d) := hProd3 ▸ h1
      obtain ⟨oc, hOcEq⟩ : ∃ oc, oc = idx / (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ox, hOxEq⟩ : ∃ ox, ox = idx % (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ji, hJiEq⟩ : ∃ ji, ji = ox / d := ⟨_, rfl⟩
      obtain ⟨ri, hRiEq⟩ : ∃ ri, ri = ox % d := ⟨_, rfl⟩
      have hOc : oc < cout := by rw [hOcEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      have hOx : ox < qOut * d := by rw [hOxEq]; exact Nat.mod_lt _ hQDPos
      have hJi : ji < qOut := by rw [hJiEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hOx)
      have hRi : ri < d := by rw [hRiEq]; exact Nat.mod_lt _ hd
      have hOxDecomp : ji * d + ri = ox := by rw [hJiEq, hRiEq, Nat.mul_comm]; exact Nat.div_add_mod ox d
      have hY4Eq : y4Tr = tensorToTensorValLogical [1, cout, qOut, d] outD hOutD (fun ch r col =>
          ConvActDesc.none.eval (Machine.evalNeConvPixel inD.h inD.w (if isDw then 1 else inD.c) k 1 1 1 pLSub 0 isDw
            (fun ch y x => if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tensorValToTensorLogical inD xT hInD ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            (fun oc ci tp => let idx := (oc * (if isDw then 1 else inD.c) + ci) * (k * 1) + tp; if hi : idx < shapeProd w4.shape then w4.data ⟨idx, hi⟩ else 0x0000)
            (fun oc => match bOnnx?.map (fun b => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) with | none => 0x0000 | some b => b.getD oc 0x0000)
            ch.val r.val col.val)) := by
        have hEvCUnf := hEvC
        unfold evalCoreConvVal at hEvCUnf
        have hPairC : convShapePairOk xT.shape [1, cout, qOut, d] k 1 1 1 #[pLSub, 0, pRSub, 0] groups = true := by
          rw [hXTSh]; rfl
        simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray, hPairC,
          Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hEvCUnf
        split at hEvCUnf
        · rename_i inD' outD' actDesc hI hO hA
          have hEq1 : inD' = inD := Option.some.inj (hI.symm.trans hInD)
          have hEq2 : outD' = outD := Option.some.inj (hO.symm.trans hOutD)
          have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
          subst hEq1; subst hEq2; subst hEq3
          rw [hGeom] at hEvCUnf; dsimp only at hEvCUnf; rw [hWB] at hEvCUnf
          simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?, Option.some.injEq, List.cons.injEq, and_true] at hEvCUnf
          exact hEvCUnf.symm
        · rename_i hContra
          exact False.elim (hContra _ _ _ hInD hOutD rfl)
      subst hY4Eq
      dsimp only [tensorToTensorValLogical, ConvActDesc.eval, ySpec, inD, outD]
      simp only [← hOcEq, ← hOxEq, ← hJiEq, ← hRiEq]
      unfold Machine.evalNeConvPixel
      simp only [array_foldl_toList_eq, convPhaseTapSlots_k_1]
      congr 1
      rw [← hCinWEq, show Machine.biasToQ15 _ = Machine.biasToQ15 _ from congrArg Machine.biasToQ15 (hBiasMatch oc hOc)]
      apply foldl_congr_mem
      intro ci hCiMem accCi
      have hCiLt : ci < cinW := List.mem_range.mp hCiMem
      rw [List.foldl_map]; dsimp only
      apply foldl_congr_mem
      intro kx hKxMem accKx
      simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Int.ofNat_zero, Int.sub_zero,
        Bool.false_eq_true, ↓reduceIte]
      have hInChLt := hInChLtFn oc ci hOc hCiLt
      have hWValEq : (if hi : (oc * cinW + ci) * k + kx < shapeProd w4.shape then
            w4.data ⟨(oc * cinW + ci) * k + kx, hi⟩ else 0x0000) =
          (if hW : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape then
            wOnnx.data ⟨(oc * cinW + ci) * k + kx, hW⟩ else 0x0000) := by
        have hWProdEq : shapeProd w4.shape = shapeProd wOnnx.shape := by
          dsimp only [w4, wOnnx]; rw [hWSpecSh]; simp [shapeProd]
        simp only [hWProdEq]
        by_cases hIn : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape <;> simp [hIn, w4, wOnnx]
      rw [hWValEq]; congr 2
      have hRI : (0 : Int) ≤ (ri : Int) ∧ (ri : Int) < (d : Int) := ⟨Int.natCast_nonneg ri, Int.ofNat_lt.mpr hRi⟩
      have hIff := dilated_signed_bounds_iff (q := q) (d := d) (r := ri) (j := ji) (kx := kx) (pLSub := pLSub) hd hRi
      dsimp only at hIff
      have hCondIff : (0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) ∧
          0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int)) ↔
          (0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
           ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) := by
        have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
        rw [hMul1, ← hIff]
        exact ⟨fun ⟨h1, h2, _, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hRI.1, hRI.2⟩⟩
      by_cases hSub : 0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)
      · have hL : 0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) ∧
            0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) :=
          ⟨hSub.1, hSub.2, hRI.1, hRI.2⟩
        have hR := hCondIff.mp hL
        have hIxSubLt : (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q := by omega
        have hInBounds : (if isDw = true then oc else ci) < cin ∧
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q ∧ ri < d := ⟨hInChLt, hIxSubLt, hRi⟩
        have hToNat : (((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int)).toNat =
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri := by
          have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
          rw [hMul1]; exact dilated_signed_toNat hSub.1
        simp only [hL, hR, and_self, ↓reduceIte, Int.toNat_natCast, hInBounds, ↓reduceDIte, hToNat]
        dsimp only [tensorValToTensorLogical, flatIdx4D]
        have hXTIdxEq : (if isDw = true then oc else ci) * (q * d) +
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri =
            flatIndex [1, cin, q, d] [0, if isDw = true then oc else ci,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat, ri] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
        have hXIdxEq : (if isDw = true then oc else ci) * (q * d) +
            ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri) =
            flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have hXTLt : flatIndex [1, cin, q, d] [0, if isDw = true then oc else ci,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat, ri] < shapeProd xT.shape := by
          rw [hXTSh]; exact flatIndex_4d_lt hInChLt hIxSubLt hRi
        have hDeintLt : flatIndex [1, cin, d, q] [0, if isDw = true then oc else ci, ri,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat] < shapeProd xDeint.shape := by
          rw [hXDeintSh]; exact flatIndex_4d_lt hInChLt hRi hIxSubLt
        have hXLt : flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] < shapeProd x.shape := by
          rw [hXSh]; simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
          have h1' : ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat + 1) * d ≤ q * d :=
            Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1'
          have h2' : ((if isDw = true then oc else ci) + 1) * (q * d) ≤ cin * (q * d) :=
            Nat.mul_le_mul_right (q * d) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2'; omega
        simp only [hXTIdxEq, hXIdxEq, hXLt, ↓reduceDIte]
        exact (hXTAt _ _ ri hInChLt hIxSubLt hRi hXTLt hDeintLt).trans
          (hXDeintAt _ ri _ hInChLt hRi hIxSubLt hDeintLt hXLt)
      · have hNotL : ¬(0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) ∧
            0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int)) :=
          fun h => hSub ⟨h.1, h.2.1⟩
        have hNotR : ¬(0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
            ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) :=
          fun h => hNotL (hCondIff.mpr h)
        simp only [hNotL, hNotR, ↓reduceIte]
    exact ⟨y4Tr, hY4TrSh, hY4TrNN, hY4EqSpec, xT, hEvXT, hXTSh, hEvC⟩

-- ============================================================================
-- 3. Conv Stage & Master Dilated 1D Conv Simulation (`lowerConv1DDilated_sim`)
-- ============================================================================

private def dilatedConvStage (baseName : String) (xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 : Nat)
    (wSpec : OnnxInitSpec) (bSpec? : Option OnnxInitSpec) : Nat × ValueId × List (IRNode CoreOp) :=
  if k <= 8 then
    let wVid := nv1
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w", op := .const (.fp16 wSpec.fp16Bytes),
      inputs := #[], outputs := #[(wVid, { shape := #[cout, cinW, 1, k], dtype := .fp16 })]
    }
    let (nvW, cIns, wbNds) :=
      match bSpec? with
      | none => (nv1 + 1, #[xDeintVid, wVid], [wNd])
      | some bs =>
        let bVid := nv1 + 1
        let bNd : IRNode CoreOp := {
          name := s!"{baseName}_b", op := .const (.fp16 bs.fp16Bytes),
          inputs := #[], outputs := #[(bVid, { shape := #[cout], dtype := .fp16 })]
        }
        (nv1 + 2, #[xDeintVid, wVid, bVid], [wNd, bNd])
    let cVid := nvW
    let cNd : IRNode CoreOp := {
      name := s!"{baseName}_conv",
      op := .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none,
      inputs := cIns, outputs := #[(cVid, { shape := #[1, cout, d, qOut], dtype := .fp16 })]
    }
    let (nvTr, yTrVid, trNds) := emitChunkedTransposeHW s!"{baseName}_yt" cVid cout d qOut (nvW + 1)
    (nvTr, yTrVid, wbNds ++ [cNd] ++ trNds)
  else
    let (nvX, xTVid, xTNds) := emitChunkedTransposeHW s!"{baseName}_xt" xDeintVid cin d q nv1
    let wVid := nvX
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w", op := .const (.fp16 wSpec.fp16Bytes),
      inputs := #[], outputs := #[(wVid, { shape := #[cout, cinW, k, 1], dtype := .fp16 })]
    }
    let (nvW, cIns, wbNds) :=
      match bSpec? with
      | none => (nvX + 1, #[xTVid, wVid], xTNds ++ [wNd])
      | some bs =>
        let bVid := nvX + 1
        let bNd : IRNode CoreOp := {
          name := s!"{baseName}_b", op := .const (.fp16 bs.fp16Bytes),
          inputs := #[], outputs := #[(bVid, { shape := #[cout], dtype := .fp16 })]
        }
        (nvX + 2, #[xTVid, wVid, bVid], xTNds ++ [wNd, bNd])
    let cVid := nvW
    let cNd : IRNode CoreOp := {
      name := s!"{baseName}_conv",
      op := .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none,
      inputs := cIns, outputs := #[(cVid, { shape := #[1, cout, qOut, d], dtype := .fp16 })]
    }
    (nvW + 1, cVid, wbNds ++ [cNd])

private theorem dilatedConvStage_sim
    {baseName : String} {xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 : Nat}
    {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    {env1 : Env CoreQuantScalar} {xDeint y4Tr : TensorVal UInt16}
    (hc : 0 < cin) (hcout : 0 < cout) (hcinW : 0 < cinW) (hk : 0 < k)
    (hq : 0 < q) (hd : 0 < d) (hqOut : 0 < qOut)
    (hXDeintLt : xDeintVid < nv1)
    (hDeintEnv : env1 xDeintVid = some (liftFp16Tensor xDeint))
    (hDeintSh : xDeint.shape = [1, cin, d, q])
    (hY4TrSh : y4Tr.shape = [1, cout, qOut, d])
    (hW3 : wSpec.shape = [cout, cinW, k])
    (hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout])
    (hConvCase :
      let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
        { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      if k ≤ 8 then
        let w4 : TensorVal UInt16 := { shape := [cout, cinW, 1, k], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
        ∃ yc : TensorVal UInt16,
          evalCoreConvVal 1 k 1 1 #[0, pLSub, 0, pRSub] groups .none xDeint w4 bOnnx?
            { shape := #[1, cout, d, qOut], dtype := .fp16 } = some [yc] ∧
          yc.shape = [1, cout, d, qOut] ∧ evalTranspose #[0, 1, 3, 2] yc = some y4Tr
      else
        let w4 : TensorVal UInt16 := { shape := [cout, cinW, k, 1], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
        ∃ xT : TensorVal UInt16,
          evalTranspose #[0, 1, 3, 2] xDeint = some xT ∧ xT.shape = [1, cin, q, d] ∧
          evalCoreConvVal k 1 1 1 #[pLSub, 0, pRSub, 0] groups .none xT w4 bOnnx?
            { shape := #[1, cout, qOut, d], dtype := .fp16 } = some [y4Tr]) :
    let res := dilatedConvStage baseName xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 wSpec bSpec?
    ∃ env2 : Env CoreQuantScalar,
      res.1 = res.2.1 + 1 ∧
      nv1 ≤ res.2.1 ∧
      (∀ nd0 ∈ res.2.2, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem env1 res.2.2 = some env2 ∧
      env2 res.2.1 = some (liftFp16Tensor y4Tr) ∧
      (∀ v, v < nv1 → env2 v = env1 v) ∧
      (∀ v, res.1 ≤ v → env2 v = env1 v) := by
  dsimp only [dilatedConvStage]
  by_cases hK8 : k ≤ 8
  · simp only [hK8, ↓reduceIte] at hConvCase ⊢
    obtain ⟨yc, hEvC, hYCSh, hEvTr⟩ := hConvCase
    have hWPos : ([cout, cinW, 1, k] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hk]
    have hWProd : shapeProd [cout, cinW, 1, k] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
    have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nv1) (envCur := env1) wSpec hWPos hWProd
    let w4 : TensorVal UInt16 := { shape := [cout, cinW, 1, k], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
    let envW := Env.set env1 nv1 (liftFp16Tensor w4)
    have hXDeintW : envW xDeintVid = some (liftFp16Tensor xDeint) := (Env.set_ne _ _ _ xDeintVid (by omega)).trans hDeintEnv
    cases hBS : bSpec? with
    | none =>
      simp only [hBS, Option.isSome_none, Option.map_none] at hEvC ⊢
      have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xDeintVid) (wVid := nv1) (outVid := nv1 + 1)
        (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXDeintW (Env.set_eq env1 nv1 _) hEvC hYCSh
      let envC := Env.set envW (nv1 + 1) (liftFp16Tensor yc)
      cases hTr : emitChunkedTransposeHW s!"{baseName}_yt" (nv1 + 1) cout d qOut (nv1 + 2) with
      | mk nvTr pairTr =>
        cases pairTr with
        | mk yTrVid trNds =>
          obtain ⟨envTrMid, hNvTr, hLeTr, hNoLutTr, hEvTrNds, hPresTr, hHiTr⟩ :=
            emitChunkedTransposeHW_sim hTr hcout hd hqOut (Nat.lt_succ_self _) (Env.set_eq envW (nv1 + 1) _) hYCSh hEvTr
          have hLeTrN : nv1 ≤ yTrVid := Nat.le_trans (show nv1 ≤ nv1 + 2 by omega) hLeTr
          let env2 := Env.set envTrMid yTrVid (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_none] at hCNd
          refine ⟨env2, hNvTr, hLeTrN, ?_, ?_, Env.set_eq envTrMid yTrVid _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with (rfl | rfl) | hT <;> first | (intro h; cases h) | exact hNoLutTr nd0 hT a
          · rw [evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hWNd]; simp only [Option.bind_some]
            rw [hCNd]; simp only [Option.bind_some]; exact hEvTrNds
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2]; rw [Env.set_ne _ _ _ v (by omega), hPresTr v (by omega)]
            dsimp only [envC, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          · intro v hv; have hvN : nvTr ≤ (v : Nat) := hv
            dsimp only [env2]
            have hYTrLt : yTrVid < v := Nat.lt_of_lt_of_le (hNvTr ▸ Nat.lt_succ_self _) hvN
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hYTrLt), hHiTr v (Nat.le_of_lt hYTrLt)]
            dsimp only [envC, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
    | some bs =>
      simp only [hBS, Option.isSome_some, Option.map_some] at hEvC ⊢
      have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
      have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBiasOk bs hBS]
      have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nv1 + 1) (envCur := envW) bs hBPos hBProd
      let bTv : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      have hBTvEq : bTv = { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 } := by
        apply tensorVal_ext_u16 (hBiasOk bs hBS).symm; intro i _ _; rfl
      let envWB := Env.set envW (nv1 + 1) (liftFp16Tensor bTv)
      have hEvC' : evalCoreConvVal 1 k 1 1 #[0, pLSub, 0, pRSub] groups .none xDeint w4 (some bTv)
          { shape := #[1, cout, d, qOut], dtype := .fp16 } = some [yc] := by rw [hBTvEq]; exact hEvC
      have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xDeintVid) (wVid := nv1) (outVid := nv1 + 2)
        (b? := some bTv) (bVid? := some (nv1 + 1))
        (fun b hb => ⟨nv1 + 1, rfl, by cases hb; exact Env.set_eq envW (nv1 + 1) _⟩) (fun h => by cases h)
        ((Env.set_ne _ _ _ xDeintVid (by omega)).trans hXDeintW) ((Env.set_ne _ _ _ nv1 (by omega)).trans (Env.set_eq env1 nv1 _))
        hEvC' hYCSh
      let envC := Env.set envWB (nv1 + 2) (liftFp16Tensor yc)
      cases hTr : emitChunkedTransposeHW s!"{baseName}_yt" (nv1 + 2) cout d qOut (nv1 + 3) with
      | mk nvTr pairTr =>
        cases pairTr with
        | mk yTrVid trNds =>
          obtain ⟨envTrMid, hNvTr, hLeTr, hNoLutTr, hEvTrNds, hPresTr, hHiTr⟩ :=
            emitChunkedTransposeHW_sim hTr hcout hd hqOut (Nat.lt_succ_self _) (Env.set_eq envWB (nv1 + 2) _) hYCSh hEvTr
          have hLeTrN : nv1 ≤ yTrVid := Nat.le_trans (show nv1 ≤ nv1 + 3 by omega) hLeTr
          let env2 := Env.set envTrMid yTrVid (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_some] at hCNd
          refine ⟨env2, hNvTr, hLeTrN, ?_, ?_, Env.set_eq envTrMid yTrVid _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with ((rfl | rfl) | rfl) | hT <;> first | (intro h; cases h) | exact hNoLutTr nd0 hT a
          · rw [evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hWNd]; dsimp only; rw [hBNd]
            simp only [Option.bind_some]; rw [hCNd]; simp only [Option.bind_some]; exact hEvTrNds
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2]; rw [Env.set_ne _ _ _ v (by omega), hPresTr v (by omega)]
            dsimp only [envC, envWB, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          · intro v hv; have hvN : nvTr ≤ (v : Nat) := hv
            dsimp only [env2]
            have hYTrLt : yTrVid < v := Nat.lt_of_lt_of_le (hNvTr ▸ Nat.lt_succ_self _) hvN
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hYTrLt), hHiTr v (Nat.le_of_lt hYTrLt)]
            dsimp only [envC, envWB, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
  · simp only [hK8, ↓reduceIte] at hConvCase ⊢
    obtain ⟨xT, hEvXT, hXTSh, hEvC⟩ := hConvCase
    cases hXT : emitChunkedTransposeHW s!"{baseName}_xt" xDeintVid cin d q nv1 with
    | mk nvX pairX =>
      cases pairX with
      | mk xTVid xTNds =>
        obtain ⟨envXTMid, hNvX, hLeX, hNoLutX, hEvXTNds, hPresX, hHiX⟩ :=
          emitChunkedTransposeHW_sim hXT hc hd hq hXDeintLt hDeintEnv hDeintSh hEvXT
        let envXT := Env.set envXTMid xTVid (liftFp16Tensor xT)
        have hWPos : ([cout, cinW, k, 1] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hk]
        have hWProd : shapeProd [cout, cinW, k, 1] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
        have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nvX) (envCur := envXT) wSpec hWPos hWProd
        let w4 : TensorVal UInt16 := { shape := [cout, cinW, k, 1], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
        let envW := Env.set envXT nvX (liftFp16Tensor w4)
        have hXTW : envW xTVid = some (liftFp16Tensor xT) := (Env.set_ne _ _ _ xTVid (by omega)).trans (Env.set_eq envXTMid xTVid _)
        cases hBS : bSpec? with
        | none =>
          simp only [hBS, Option.isSome_none, Option.map_none] at hEvC ⊢
          have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xTVid) (wVid := nvX) (outVid := nvX + 1)
            (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXTW (Env.set_eq envXT nvX _) hEvC hY4TrSh
          let env2 := Env.set envW (nvX + 1) (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_none] at hCNd
          refine ⟨env2, trivial, by omega, ?_, ?_, Env.set_eq envW (nvX + 1) _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with (hX | rfl) | rfl <;> first | (intro h; cases h) | exact hNoLutX nd0 hX a
          · rw [evalNodes_append, evalNodes_append, hEvXTNds]; simp only [Option.bind_some]; dsimp only [evalNodes]
            rw [hWNd]; simp only [Option.bind_some]; rw [hCNd]
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2, envW, envXT]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), hPresX v hv]
          · intro v hv; have hvN : nvX + 1 + 1 ≤ (v : Nat) := hv
            dsimp only [env2, envW, envXT]
            have hXTLt : xTVid < v := Nat.lt_of_lt_of_le (show xTVid < nvX from hNvX ▸ Nat.lt_succ_self xTVid) (by omega)
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_gt hXTLt), hHiX v (Nat.le_of_lt hXTLt)]
        | some bs =>
          simp only [hBS, Option.isSome_some, Option.map_some] at hEvC ⊢
          have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
          have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBiasOk bs hBS]
          have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nvX + 1) (envCur := envW) bs hBPos hBProd
          let bTv : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
          have hBTvEq : bTv = { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 } := by
            apply tensorVal_ext_u16 (hBiasOk bs hBS).symm; intro i _ _; rfl
          let envWB := Env.set envW (nvX + 1) (liftFp16Tensor bTv)
          have hEvC' : evalCoreConvVal k 1 1 1 #[pLSub, 0, pRSub, 0] groups .none xT w4 (some bTv)
              { shape := #[1, cout, qOut, d], dtype := .fp16 } = some [y4Tr] := by rw [hBTvEq]; exact hEvC
          have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xTVid) (wVid := nvX) (outVid := nvX + 2)
            (b? := some bTv) (bVid? := some (nvX + 1))
            (fun b hb => ⟨nvX + 1, rfl, by cases hb; exact Env.set_eq envW (nvX + 1) _⟩) (fun h => by cases h)
            ((Env.set_ne _ _ _ xTVid (by omega)).trans hXTW) ((Env.set_ne _ _ _ nvX (by omega)).trans (Env.set_eq envXT nvX _))
            hEvC' hY4TrSh
          let env2 := Env.set envWB (nvX + 2) (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_some] at hCNd
          refine ⟨env2, trivial, by omega, ?_, ?_, Env.set_eq envWB (nvX + 2) _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with (hX | rfl | rfl) | rfl <;> first | (intro h; cases h) | exact hNoLutX nd0 hX a
          · rw [evalNodes_append, evalNodes_append, hEvXTNds]; simp only [Option.bind_some]; dsimp only [evalNodes]
            rw [hWNd]; dsimp only; rw [hBNd]; simp only [Option.bind_some]; rw [hCNd]
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2, envWB, envW, envXT]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega),
              Env.set_ne _ _ _ v (by omega), hPresX v hv]
          · intro v hv; have hvN : nvX + 2 + 1 ≤ (v : Nat) := hv
            dsimp only [env2, envWB, envW, envXT]
            have hXTLt : xTVid < v := Nat.lt_of_lt_of_le (show xTVid < nvX from hNvX ▸ Nat.lt_succ_self xTVid) (by omega)
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega),
              Env.set_ne _ _ _ v (Nat.ne_of_gt hXTLt), hHiX v (Nat.le_of_lt hXTLt)]

private def dilatedConv1DCasWWB (baseName : String) (xConvInVid cout cinW k nv1 : Nat)
    (wSpec : OnnxInitSpec) (bSpec? : Option OnnxInitSpec) : Nat × Array Nat × List (IRNode CoreOp) :=
  let wShape4 := if decide (k <= 8) then #[cout, cinW, 1, k] else #[cout, cinW, k, 1]
  let wNd : IRNode CoreOp := {
    name := s!"{baseName}_w"
    op := .const (.fp16 wSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(nv1, { shape := wShape4, dtype := .fp16 })]
  }
  match bSpec? with
  | none => (nv1 + 1, #[xConvInVid, nv1], [wNd])
  | some bs =>
    let bNd : IRNode CoreOp := {
      name := s!"{baseName}_b"
      op := .const (.fp16 bs.fp16Bytes)
      inputs := #[]
      outputs := #[(nv1 + 1, { shape := #[cout], dtype := .fp16 })]
    }
    (nv1 + 2, #[xConvInVid, nv1, nv1 + 1], [wNd, bNd])

private def dilatedConv1DCasWStage
    (baseName : String) (x4Vid cin win cout cinW k q d pLSub pRSub qOut wout groups nextVid : Nat)
    (wSpec : OnnxInitSpec) (bSpec? : Option OnnxInitSpec) : Nat × ValueId × List (IRNode CoreOp) :=
  let kLe8 := decide (k <= 8)
  let (nv1, xConvInVid, deintNds) :=
    emitDilatedConv1DCasWDeint baseName x4Vid cin win q d kLe8 nextVid
  let (nvW, cIns, wbNds) := dilatedConv1DCasWWB baseName xConvInVid cout cinW k nv1 wSpec bSpec?
  let cVid := nvW
  let cOp : CoreOp :=
    if kLe8 then .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none
    else .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none
  let cOutSh := if kLe8 then #[1, cout, d, qOut] else #[1, cout, qOut, d]
  let cNd : IRNode CoreOp := {
    name := s!"{baseName}_conv"
    op := cOp
    inputs := cIns
    outputs := #[(cVid, { shape := cOutSh, dtype := .fp16 })]
  }
  let (nv3, outVid, reintNds) :=
    emitDilatedConv1DCasWReint baseName cVid cout qOut d wout kLe8 (nvW + 1)
  (nv3, outVid, deintNds ++ wbNds ++ [cNd] ++ reintNds)

private theorem dilatedConv1DCasWStage_sim
    {baseName : String} {x4Vid cin win cout cinW k q d pLSub pRSub qOut wout groups nextVid nv3 outVid : Nat}
    {stgNds : List (IRNode CoreOp)}
    {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    {envX4 : Env CoreQuantScalar} {x x4 ySpec : TensorVal UInt16}
    (hStg : dilatedConv1DCasWStage baseName x4Vid cin win cout cinW k q d pLSub pRSub qOut wout groups nextVid wSpec bSpec? =
      (nv3, outVid, stgNds))
    (hc : 0 < cin) (hWin : 0 < win) (hcout : 0 < cout) (hcinW : 0 < cinW)
    (hkPos : 0 < k) (hkLe : k ≤ 16) (hq : 0 < q) (hd : 0 < d)
    (hWoutPos : 0 < wout) (hWinLe : win ≤ q * d) (hRLt : q * d - win < d)
    (hWoutLeQD : wout ≤ qOut * d)
    (hCinLe : cin ≤ 65535) (hCoutLe : cout ≤ 65535) (hWinPadLe : q * d ≤ 65535) (hWoutPadLe : qOut * d ≤ 65535)
    (hGrp : groups = 1 ∨ (groups = cin ∧ cout = cin ∧ 1 < cin))
    (hCinW : cinW = cin / groups)
    (hPLLt : pLSub < k) (hPRLt : pRSub < k)
    (hPadGe : q + pLSub + pRSub ≥ k) (hQOut : qOut = q + pLSub + pRSub - k + 1)
    (hK1Grp : ¬(k = 1 ∧ groups ≠ 1)) (hK2Edge : ¬(k = 2 ∧ pLSub = 0 ∧ (qOut - 1) + 2 > q))
    (hX4Lt : x4Vid < nextVid)
    (hXSh : x.shape = [1, cin, win])
    (hX4Sh : x4.shape = [1, cin, 1, win])
    (hX4At : ∀ (ci ix : Nat), ci < cin → ix < win →
      ∀ (h1 : flatIndex [1, cin, 1, win] [0, ci, 0, ix] < shapeProd x4.shape)
        (h2 : ci * win + ix < shapeProd x.shape),
        x4.data ⟨flatIndex [1, cin, 1, win] [0, ci, 0, ix], h1⟩ = x.data ⟨ci * win + ix, h2⟩)
    (hX4Env : envX4 x4Vid = some (liftFp16Tensor x4))
    (hW3 : wSpec.shape = [cout, cinW, k])
    (hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout])
    (hYSpecEq :
      let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
      let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
        { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      let isDw : Bool := groups == cin && cout == cin && cin > 1
      ySpec = {
        shape := [1, cout, wout]
        data := fun idx =>
          let oc := idx.val / wout; let ox := idx.val % wout
          let acc0 := Machine.biasToQ15 (match bOnnx? with
            | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
          let acc := (List.range cinW).foldl (fun accCi ci =>
            let inCh := if isDw then oc else ci
            (List.range k).foldl (fun accKx kx =>
              let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
              let xv : UInt16 :=
                if 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
                  let flat := inCh * win + ixSigned.toNat
                  if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
                else 0x0000
              let wFlat := (oc * cinW + ci) * k + kx
              let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
              Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
          Machine.q15ToFp16 acc
      }) :
    ∃ envOut : Env CoreQuantScalar,
      nv3 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ stgNds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envX4 stgNds = some envOut ∧
      envOut outVid = some (liftFp16Tensor ySpec) ∧
      (∀ idx, isF16NaN (ySpec.data idx) = false) ∧
      (∀ v, v < nextVid → envOut v = envX4 v) ∧
      (∀ v, nv3 ≤ v → envOut v = envX4 v) := by
  have hQOutPos : 0 < qOut := by omega
  have hqdPos : 0 < q * d := Nat.mul_pos hq hd
  have hFWPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
  let xPad := padDilatedInput3D cin win q d x
  let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
  let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
    { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
  let isDw : Bool := groups == cin && cout == cin && cin > 1
  let ySpecPad : TensorVal UInt16 := {
    shape := [1, cout, qOut * d]
    data := fun idx =>
      let oc := idx.val / (qOut * d); let ox := idx.val % (qOut * d)
      let acc0 := Machine.biasToQ15 (match bOnnx? with
        | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
      let acc := (List.range cinW).foldl (fun accCi ci =>
        let inCh := if isDw then oc else ci
        (List.range k).foldl (fun accKx kx =>
          let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
          let xv : UInt16 :=
            if 0 ≤ ixSigned ∧ ixSigned < ((q * d : Nat) : Int) then
              let flat := inCh * (q * d) + ixSigned.toNat
              if hFlat : flat < shapeProd xPad.shape then xPad.data ⟨flat, hFlat⟩ else 0x0000
            else 0x0000
          let wFlat := (oc * cinW + ci) * k + kx
          let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
          Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
      Machine.q15ToFp16 acc
  }
  have hYSpecSh : ySpec.shape = [1, cout, wout] := by rw [hYSpecEq]
  have hTrimEq : ∀ (oc ox : Nat), oc < cout → ox < wout →
      ∀ (h1 : flatIndex [1, cout, wout] [0, oc, ox] < shapeProd ySpec.shape)
        (h2 : flatIndex [1, cout, qOut * d] [0, oc, ox] < shapeProd ySpecPad.shape),
        ySpec.data ⟨flatIndex [1, cout, wout] [0, oc, ox], h1⟩ =
          ySpecPad.data ⟨flatIndex [1, cout, qOut * d] [0, oc, ox], h2⟩ := by
    intro oc ox hOc hOx h1 h2
    have hOxFW : ox < qOut * d := Nat.lt_of_lt_of_le hOx hWoutLeQD
    have hF1 : flatIndex [1, cout, wout] [0, oc, ox] = oc * wout + ox := by
      simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    have hF2 : flatIndex [1, cout, qOut * d] [0, oc, ox] = oc * (qOut * d) + ox := by
      simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    have hDiv1 : (oc * wout + ox) / wout = oc := by
      rw [Nat.mul_comm, Nat.mul_add_div hWoutPos, Nat.div_eq_of_lt hOx, Nat.add_zero]
    have hMod1 : (oc * wout + ox) % wout = ox := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hOx]
    have hDiv2 : (oc * (qOut * d) + ox) / (qOut * d) = oc := by
      rw [Nat.mul_comm, Nat.mul_add_div hFWPos, Nat.div_eq_of_lt hOxFW, Nat.add_zero]
    have hMod2 : (oc * (qOut * d) + ox) % (qOut * d) = ox := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hOxFW]
    subst hYSpecEq
    dsimp only [ySpecPad]
    simp only [hF1, hF2, hDiv1, hMod1, hDiv2, hMod2]
    congr 1
    apply foldl_congr_mem
    intro ci hCiMem accCi
    have hCiLt : ci < cinW := List.mem_range.mp hCiMem
    have hInChLt : (if isDw then oc else ci) < cin := by
      rcases hGrp with hG1 | ⟨hGC, hCC, hC1⟩
      · have hDwF : isDw = false := by
          dsimp only [isDw]; rw [hG1]
          cases h1 : (1 == cin) <;> simp_all [beq_iff_eq]
        rw [hDwF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hCinW, hG1, Nat.div_one] at hCiLt; exact hCiLt
      · have hDwT : isDw = true := by dsimp only [isDw]; simp [hGC, hCC, hC1]
        rw [hDwT]; simp only [↓reduceIte]; omega
    apply foldl_congr_mem
    intro kx _ accKx
    have hRd := padDilatedInput3D_read_eq hXSh hqdPos hWinLe (if isDw then oc else ci) hInChLt
      ((ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int))
    rw [hRd]
  -- De-interleave via C-as-W
  unfold dilatedConv1DCasWStage at hStg; dsimp only at hStg
  have hDeintSim := emitDilatedConv1DCasWDeint_sim (baseName := baseName) (kLe8 := decide (k <= 8))
    hc hWin hq hd hWinLe hRLt hX4Lt hXSh hX4Sh hX4At hX4Env
  cases hDeint : emitDilatedConv1DCasWDeint baseName x4Vid cin win q d (decide (k <= 8)) nextVid with
  | mk nv1 pair1 =>
    cases pair1 with
    | mk xConvInVid deintNds =>
      rw [hDeint] at hDeintSim hStg; dsimp only at hStg
      obtain ⟨xConvIn, env1, hNv1Eq, hLe1, hNoLut1, hEv1, hConvInEnv, hConvInSpec, hPres1, hHi1⟩ := hDeintSim
      dsimp only at hNv1Eq hLe1 hNoLut1 hEv1 hConvInEnv hConvInSpec hPres1 hHi1
      have hXConvInLt : xConvInVid < nv1 := hNv1Eq ▸ Nat.lt_succ_self _
      -- Construct logical xDeint : [1, cin, d, q] to invoke `evalCoreConvVal_dilated_eq_spec`
      have hDeintExists : ∃ xDeint : TensorVal UInt16,
          xDeint.shape = [1, cin, d, q] ∧
          (∀ (ci ph ji : Nat), ci < cin → ph < d → ji < q →
            ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, ph, ji] < shapeProd xDeint.shape)
              (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + ph] < shapeProd xPad.shape),
              xDeint.data ⟨flatIndex [1, cin, d, q] [0, ci, ph, ji], h1⟩ =
                xPad.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + ph], h2⟩) ∧
          (if k ≤ 8 then xConvIn = xDeint
           else evalTranspose #[0, 1, 3, 2] xDeint = some xConvIn) := by
        by_cases hK8 : k ≤ 8
        · simp only [decide_eq_true_eq.mpr hK8, ↓reduceIte] at hConvInSpec
          exact ⟨xConvIn, hConvInSpec.1, hConvInSpec.2, by simp [hK8]⟩
        · simp only [decide_eq_false hK8, Bool.false_eq_true, ↓reduceIte] at hConvInSpec
          obtain ⟨xD, hTrBack, hXDSh, hXDAt⟩ := evalTranspose_0132_4d_ext hc hq hd xConvIn hConvInSpec.1
          obtain ⟨xTCheck, hTrFwd, hXTCheckSh, hXTCheckAt⟩ := evalTranspose_0132_4d_ext hc hd hq xD hXDSh
          have hXTEq : xTCheck = xConvIn := by
            apply tensorVal_eq_of_4d_ext hXTCheckSh hConvInSpec.1
            intro ci ji ph hCi hJi hPh h1 h2
            have hIdxD : flatIndex [1, cin, d, q] [0, ci, ph, ji] < shapeProd xD.shape := by
              rw [hXDSh]; exact flatIndex_4d_lt hCi hPh hJi
            rw [hXTCheckAt ci ji ph hCi hJi hPh h1 hIdxD, hXDAt ci ph ji hCi hPh hJi hIdxD h2]
          rw [hXTEq] at hTrFwd
          refine ⟨xD, hXDSh, ?_, by simp [hK8, hTrFwd]⟩
          intro ci ph ji hCi hPh hJi h1 h2
          have hIdxCI : flatIndex [1, cin, q, d] [0, ci, ji, ph] < shapeProd xConvIn.shape := by
            rw [hConvInSpec.1]; exact flatIndex_4d_lt hCi hJi hPh
          rw [hXDAt ci ph ji hCi hPh hJi h1 hIdxCI, hConvInSpec.2 ci ji ph hCi hJi hPh hIdxCI h2]
      obtain ⟨xDeint, hDeintSh, hDeintAt, hConvInRel⟩ := hDeintExists
      obtain ⟨y4Tr, hY4TrSh, hY4TrNN, hY4RshSpec, hConvCase⟩ :=
        evalCoreConvVal_dilated_eq_spec
          hc hcout hq hd hkPos hkLe hCinLe hCoutLe hWinPadLe hWoutPadLe hGrp hCinW
          hPLLt hPRLt hPadGe hQOut hK1Grp hK2Edge
          (padDilatedInput3D_shape cin win q d x) hDeintSh hDeintAt hW3 hBiasOk
      have hYSpecNN : ∀ idx, isF16NaN (ySpec.data idx) = false := by
        have hProd3 : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by
          rw [hY4TrSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
        have hYPadEq : ySpecPad = { shape := [1, cout, qOut * d], data := fun idx => y4Tr.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ } :=
          Option.some.inj (hY4RshSpec.symm.trans (evalReshape_exact (by simp [hcout, hFWPos]) hProd3))
        intro ⟨i, hi⟩
        have hi' : i < cout * wout := by rw [hYSpecSh] at hi; simpa [shapeProd] using hi
        have hOc : i / wout < cout := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hOx : i % wout < wout := Nat.mod_lt i hWoutPos
        have hFlat1 : flatIndex [1, cout, wout] [0, i / wout, i % wout] = i := by
          simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
          have hDM := Nat.div_add_mod i wout; rw [Nat.mul_comm] at hDM; exact hDM
        have h1' : flatIndex [1, cout, wout] [0, i / wout, i % wout] < shapeProd ySpec.shape := by
          rw [hFlat1]; exact hi
        have h2' : flatIndex [1, cout, qOut * d] [0, i / wout, i % wout] < shapeProd ySpecPad.shape := by
          dsimp only [ySpecPad]
          have hOxFW : i % wout < qOut * d := Nat.lt_of_lt_of_le hOx hWoutLeQD
          simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
          have hMul : (i / wout + 1) * (qOut * d) ≤ cout * (qOut * d) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hMul; omega
        have hEq1 : ySpec.data ⟨i, hi⟩ = ySpecPad.data ⟨flatIndex [1, cout, qOut * d] [0, i / wout, i % wout], h2'⟩ := by
          have hFin : (⟨i, hi⟩ : Fin (shapeProd ySpec.shape)) =
              ⟨flatIndex [1, cout, wout] [0, i / wout, i % wout], h1'⟩ := Fin.ext hFlat1.symm
          rw [hFin]; exact hTrimEq (i / wout) (i % wout) hOc hOx h1' h2'
        have hNNPad : ∀ j, isF16NaN (ySpecPad.data j) = false := by
          rw [hYPadEq]; intro j; exact hY4TrNN _
        rw [hEq1]; exact hNNPad _
      -- Evaluate wNd, optional bNd, cNd
      let kLe8 := decide (k <= 8)
      let pW := dilatedConv1DCasWWB baseName xConvInVid cout cinW k nv1 wSpec bSpec?
      let cOp : CoreOp :=
        if kLe8 then .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none
        else .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none
      let cOutSh := if kLe8 then #[1, cout, d, qOut] else #[1, cout, qOut, d]
      let cNd : IRNode CoreOp := {
        name := s!"{baseName}_conv", op := cOp, inputs := pW.2.1,
        outputs := #[(pW.1, { shape := cOutSh, dtype := .fp16 })]
      }
      have hConvExec : ∃ (cVal : TensorVal UInt16) (envC : Env CoreQuantScalar),
          nv1 < pW.1 ∧
          (∀ nd0 ∈ pW.2.2 ++ [cNd], ∀ a, nd0.op ≠ .lut a) ∧
          evalNodes onnxCoreQuantSem env1 (pW.2.2 ++ [cNd]) = some envC ∧
          envC pW.1 = some (liftFp16Tensor cVal) ∧
          (if kLe8 then cVal.shape = [1, cout, d, qOut] ∧ evalTranspose #[0, 1, 3, 2] cVal = some y4Tr
           else cVal = y4Tr) ∧
          (∀ v, v < nv1 → envC v = env1 v) ∧
          (∀ v, pW.1 + 1 ≤ v → envC v = env1 v) := by
        by_cases hK8 : k ≤ 8
        · have hK8T : decide (k ≤ 8) = true := decide_eq_true_eq.mpr hK8
          simp only [hK8, ↓reduceIte] at hConvCase hConvInRel
          subst hConvInRel
          obtain ⟨yc, hEvC, hYCSh, hEvTrY⟩ := hConvCase
          have hWPos : ([cout, cinW, 1, k] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hkPos]
          have hWProd : shapeProd [cout, cinW, 1, k] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
          have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nv1) (envCur := env1) wSpec hWPos hWProd
          let w4 : TensorVal UInt16 := { shape := [cout, cinW, 1, k], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
          let envW := Env.set env1 nv1 (liftFp16Tensor w4)
          have hXInW : envW xConvInVid = some (liftFp16Tensor xConvIn) :=
            (Env.set_ne _ _ _ xConvInVid (Nat.ne_of_lt hXConvInLt)).trans hConvInEnv
          cases hBS : bSpec? with
          | none =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8T, hBS, ↓reduceIte, Option.isSome_none, Option.map_none] at hEvC ⊢
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 1)
              (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXInW (Env.set_eq env1 nv1 _) hEvC hYCSh
            refine ⟨yc, Env.set envW (nv1 + 1) (liftFp16Tensor yc), by omega, ?_, ?_, Env.set_eq _ _ _, ⟨hYCSh, hEvTrY⟩, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only
              dsimp only [envW, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          | some bs =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8T, hBS, ↓reduceIte, Option.isSome_some, Option.map_some] at hEvC ⊢
            have hBSh : bs.shape = [cout] := hBiasOk bs hBS
            rw [hBSh] at hEvC
            have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
            have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBSh]
            have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nv1 + 1) (envCur := envW) bs hBPos hBProd
            let b1 : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
            let envB := Env.set envW (nv1 + 1) (liftFp16Tensor b1)
            have hXInB : envB xConvInVid = some (liftFp16Tensor xConvIn) :=
              (Env.set_ne _ _ _ xConvInVid (by omega)).trans hXInW
            have hWInB : envB nv1 = some (liftFp16Tensor w4) :=
              (Env.set_ne _ _ _ nv1 (by omega)).trans (Env.set_eq env1 nv1 _)
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 2)
              (b? := some b1) (bVid? := some (nv1 + 1)) (fun _ hb => by cases hb; exact ⟨nv1 + 1, rfl, Env.set_eq envW (nv1 + 1) _⟩) (fun h => by cases h)
              hXInB hWInB hEvC hYCSh
            refine ⟨yc, Env.set envB (nv1 + 2) (liftFp16Tensor yc), by omega, ?_, ?_, Env.set_eq _ _ _, ⟨hYCSh, hEvTrY⟩, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only; rw [hBNd]; dsimp only
              dsimp only [envB, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
        · have hK8F : decide (k ≤ 8) = false := decide_eq_false hK8
          simp only [hK8, ↓reduceIte] at hConvCase hConvInRel
          obtain ⟨xT, hEvTrX, _, hEvC⟩ := hConvCase
          have hXTEq : xT = xConvIn := Option.some.inj (hEvTrX.symm.trans hConvInRel)
          rw [hXTEq] at hEvC
          have hWPos : ([cout, cinW, k, 1] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hkPos]
          have hWProd : shapeProd [cout, cinW, k, 1] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
          have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nv1) (envCur := env1) wSpec hWPos hWProd
          let w4 : TensorVal UInt16 := { shape := [cout, cinW, k, 1], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
          let envW := Env.set env1 nv1 (liftFp16Tensor w4)
          have hXInW : envW xConvInVid = some (liftFp16Tensor xConvIn) :=
            (Env.set_ne _ _ _ xConvInVid (Nat.ne_of_lt hXConvInLt)).trans hConvInEnv
          cases hBS : bSpec? with
          | none =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8F, Bool.false_eq_true, hBS, ↓reduceIte, Option.isSome_none, Option.map_none] at hEvC ⊢
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 1)
              (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXInW (Env.set_eq env1 nv1 _) hEvC hY4TrSh
            refine ⟨y4Tr, Env.set envW (nv1 + 1) (liftFp16Tensor y4Tr), by omega, ?_, ?_, Env.set_eq _ _ _, rfl, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only
              dsimp only [envW, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          | some bs =>
            dsimp only [pW, dilatedConv1DCasWWB, cNd, cOp, cOutSh, kLe8]
            simp only [hK8F, Bool.false_eq_true, hBS, ↓reduceIte, Option.isSome_some, Option.map_some] at hEvC ⊢
            have hBSh : bs.shape = [cout] := hBiasOk bs hBS
            rw [hBSh] at hEvC
            have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
            have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBSh]
            have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nv1 + 1) (envCur := envW) bs hBPos hBProd
            let b1 : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
            let envB := Env.set envW (nv1 + 1) (liftFp16Tensor b1)
            have hXInB : envB xConvInVid = some (liftFp16Tensor xConvIn) :=
              (Env.set_ne _ _ _ xConvInVid (by omega)).trans hXInW
            have hWInB : envB nv1 = some (liftFp16Tensor w4) :=
              (Env.set_ne _ _ _ nv1 (by omega)).trans (Env.set_eq env1 nv1 _)
            have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xConvInVid) (wVid := nv1) (outVid := nv1 + 2)
              (b? := some b1) (bVid? := some (nv1 + 1)) (fun _ hb => by cases hb; exact ⟨nv1 + 1, rfl, Env.set_eq envW (nv1 + 1) _⟩) (fun h => by cases h)
              hXInB hWInB hEvC hY4TrSh
            refine ⟨y4Tr, Env.set envB (nv1 + 2) (liftFp16Tensor y4Tr), by omega, ?_, ?_, Env.set_eq _ _ _, rfl, ?_, ?_⟩
            · intro nd0 hnd0 a; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
              rcases hnd0 with rfl | rfl | rfl <;> (intro h; cases h)
            · simp only [List.cons_append, List.nil_append, evalNodes]; rw [hWNd]; dsimp only; rw [hBNd]; dsimp only
              dsimp only [envB, Option.isSome] at hCNd; rw [hCNd]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
            · intro v hv; dsimp only [envB, envW]
              rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
      -- Combine conv + C-as-W re-interleave
      obtain ⟨cVal, envC, hNv1LtW, hNoLutC, hEvC, hCValEnv, hCValSpec, hPresC, hHiC⟩ := hConvExec
      have hReintSim := emitDilatedConv1DCasWReint_sim (baseName := baseName) (kLe8 := kLe8)
        hcout hQOutPos hd hWoutPos hWoutLeQD (Nat.lt_succ_self pW.1) hCValEnv hY4TrSh hY4RshSpec hCValSpec
        hYSpecSh hTrimEq
      cases hReint : emitDilatedConv1DCasWReint baseName pW.1 cout qOut d wout kLe8 (pW.1 + 1) with
      | mk nv3' pair3 =>
        cases pair3 with
        | mk outVid' reintNds =>
          rw [hReint] at hReintSim
          obtain ⟨envOut, hNv3Eq, hLe3, hNoLut3, hEv3, hOutEnv, hPres3, hHi3⟩ := hReintSim
          dsimp only at hNv3Eq hLe3 hNoLut3 hEv3 hOutEnv hPres3 hHi3
          have hStg' : (nv3', outVid', deintNds ++ pW.2.2 ++ [cNd] ++ reintNds) = (nv3, outVid, stgNds) := by
            have hR : emitDilatedConv1DCasWReint baseName pW.1 cout qOut d wout (decide (k ≤ 8)) (pW.1 + 1) = (nv3', outVid', reintNds) := hReint
            dsimp only [pW] at hR
            rw [hR] at hStg
            exact hStg
          simp only [Prod.mk.injEq] at hStg'
          rcases hStg' with ⟨rfl, rfl, rfl⟩
          refine ⟨envOut, hNv3Eq, by omega, ?_, ?_, hOutEnv, hYSpecNN, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append] at hnd0
            rcases hnd0 with ((h1' | h2') | h3') | h4'
            · exact hNoLut1 nd0 h1' a
            · exact hNoLutC nd0 (List.mem_append_left _ h2') a
            · exact hNoLutC nd0 (List.mem_append_right _ h3') a
            · exact hNoLut3 nd0 h4' a
          · rw [List.append_assoc deintNds pW.2.2, evalNodes_append, evalNodes_append, hEv1]
            simp only [Option.bind_some]; rw [hEvC]; simp only [Option.bind_some]; exact hEv3
          · intro v hv
            have hvN : (v : Nat) < nextVid := hv
            rw [hPres3 v (by omega), hPresC v (by omega)]; exact hPres1 v hvN
          · intro v hv
            have hvN : nv3' ≤ (v : Nat) := hv
            rw [hHi3 v hvN, hHiC v (by omega)]; exact hHi1 v (by omega)

private theorem except_jp_ite {α : Type} {P : Prop} [Decidable P] {msg : String} {jp : Unit → Except String α}
    {r : α} (h : (if P then (do let __r ← throw msg; jp __r) else jp ()) = .ok r) :
    ¬P ∧ jp () = .ok r := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at h; cases h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

private theorem evalOnnxConv1DDilated_of_lower
    {fp16Inits : List OnnxInitSpec} {env : OnnxValEnv} {nd : OnnxNode}
    {attrs : OnnxConv1DAttrs} {xTv ySpec : TensorVal UInt16}
    {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    {cin win cout cinW k pl pr : Nat}
    (hIO : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNotEmpty : nd.outputs[0]!.isEmpty = false)
    (hOutFreshEval : (onnxValEnvLookup env nd.outputs[0]!).isSome = false)
    (hXOnnx : onnxValEnvLookup env nd.inputs[0]! = some xTv)
    (hWSpecEval : onnxFp16InitLookup fp16Inits nd.inputs[1]! = some wSpec)
    (hWOnnx : onnxValEnvLookup env nd.inputs[1]! = some {
        shape := wSpec.shape
        data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
      })
    (hAttrs : parseOnnxConv1DDilatedAttrs nd.attributes.toList = .ok attrs)
    (hDGe2N : ¬(attrs.dilation?.getD 1 < 2))
    (hXSh3 : xTv.shape = [1, cin, win])
    (hW3 : wSpec.shape = [cout, cinW, k])
    (hPosB : (cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || decide (k > 16)) = false)
    (hLimB : (decide (cin > 65535) || decide (win > 65535) || decide (cout > 65535)) = false)
    (hKA : ∀ kA, attrs.kernelShape? = some kA → kA = k)
    (hGrpB : ((!(attrs.group?.getD 1 == 1 || (attrs.group?.getD 1 == cin && cout == cin && decide (cin > 1)))) ||
        cin % attrs.group?.getD 1 != 0 || cout % attrs.group?.getD 1 != 0 ||
        cinW != cin / attrs.group?.getD 1) = false)
    (hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout])
    (hBSpecNone : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = none →
        bSpec? = none)
    (hBSpecEval : ∀ bn, (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = some bn →
        ∃ bs, bSpec? = some bs ∧ onnxFp16InitLookup fp16Inits bn = some bs ∧
          onnxValEnvLookup env bn = some {
            shape := bs.shape
            data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000
          })
    (hS1 : attrs.stride?.getD 1 = 1)
    (hPads : computeDilatedConv1DPads attrs win ((k - 1) * attrs.dilation?.getD 1 + 1) = .ok (pl, pr))
    (hEffGeN : ¬(win + pl + pr < (k - 1) * attrs.dilation?.getD 1 + 1))
    (hWoutLimB : ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / attrs.stride?.getD 1 + 1 == 0 ||
        decide ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / attrs.stride?.getD 1 + 1 > 65535)) = false)
    (hPlEq : pl = pl / attrs.dilation?.getD 1 * attrs.dilation?.getD 1)
    (hYSpecEq :
      let d := attrs.dilation?.getD 1
      let groups := attrs.group?.getD 1
      let effK := (k - 1) * d + 1
      let wout := (win + pl + pr - effK) / 1 + 1
      let pLSub := pl / d
      let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
      let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
        { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      let isDw : Bool := groups == cin && cout == cin && cin > 1
      ySpec = {
        shape := [1, cout, wout]
        data := fun idx =>
          let oc := idx.val / wout; let ox := idx.val % wout
          let acc0 := Machine.biasToQ15 (match bOnnx? with
            | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
          let acc := (List.range cinW).foldl (fun accCi ci =>
            let inCh := if isDw then oc else ci
            (List.range k).foldl (fun accKx kx =>
              let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
              let xv : UInt16 :=
                if 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
                  let flat := inCh * win + ixSigned.toNat
                  if hFlat : flat < shapeProd xTv.shape then xTv.data ⟨flat, hFlat⟩ else 0x0000
                else 0x0000
              let wFlat := (oc * cinW + ci) * k + kx
              let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
              Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
          Machine.q15ToFp16 acc
      }) :
    evalOnnxConv1DDilated fp16Inits env nd = .ok ((nd.outputs[0]!, ySpec) :: env) := by
  have hS1' : (attrs.stride?.getD 1 == 0) = false := by rw [hS1]; rfl
  have hWoutLimB' : ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / 1 + 1 == 0 ||
      decide ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / 1 + 1 > 65535)) = false := by
    simpa only [hS1] using hWoutLimB
  let ow0 := (win + attrs.stride?.getD 1 - 1) / attrs.stride?.getD 1
  let needed0 := (ow0 - 1) * attrs.stride?.getD 1 + ((k - 1) * attrs.dilation?.getD 1 + 1)
  let padW0 := if needed0 > win then needed0 - win else 0
  have hAP :
      ((attrs.autoPad == "NOTSET") = true ∧ (attrs.pads?.getD (0, 0)).1 = pl ∧ (attrs.pads?.getD (0, 0)).2 = pr) ∨
      ((attrs.autoPad == "NOTSET") = false ∧ attrs.pads?.isSome = false ∧ (attrs.autoPad == "VALID") = true ∧ pl = 0 ∧ pr = 0) ∨
      ((attrs.autoPad == "NOTSET") = false ∧ attrs.pads?.isSome = false ∧ (attrs.autoPad == "VALID") = false ∧
        (attrs.autoPad == "SAME_UPPER") = true ∧ padW0 / 2 = pl ∧ padW0 - padW0 / 2 = pr) ∨
      ((attrs.autoPad == "NOTSET") = false ∧ attrs.pads?.isSome = false ∧ (attrs.autoPad == "VALID") = false ∧
        (attrs.autoPad == "SAME_UPPER") = false ∧ padW0 - padW0 / 2 = pl ∧ padW0 / 2 = pr) := by
    unfold computeDilatedConv1DPads at hPads
    by_cases h1' : (attrs.autoPad == "NOTSET") = true
    · simp only [h1', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPads
      exact Or.inl ⟨h1', by rw [hPads], by rw [hPads]⟩
    · have h1F := Bool.eq_false_iff.mpr h1'; simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hPads
      by_cases h2' : attrs.pads?.isSome = true
      · simp [h2'] at hPads
      · have h2F := Bool.eq_false_iff.mpr h2'; simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hPads
        by_cases h3' : (attrs.autoPad == "VALID") = true
        · simp only [h3', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPads
          exact Or.inr (Or.inl ⟨h1F, h2F, h3', hPads.1.symm, hPads.2.symm⟩)
        · have h3F := Bool.eq_false_iff.mpr h3'; simp only [h3F, Bool.false_eq_true, ↓reduceIte] at hPads
          by_cases h4' : (attrs.autoPad == "SAME_UPPER") = true
          · simp only [h4', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPads
            exact Or.inr (Or.inr (Or.inl ⟨h1F, h2F, h3F, h4', hPads.1, hPads.2⟩))
          · have h4F := Bool.eq_false_iff.mpr h4'
            simp only [h4F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPads
            exact Or.inr (Or.inr (Or.inr ⟨h1F, h2F, h3F, h4F, hPads.1, hPads.2⟩))
  subst hYSpecEq
  cases hBn : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    have hBS := hBSpecNone hBn
    cases hKOpt : attrs.kernelShape? <;>
    · unfold evalOnnxConv1DDilated
      simp only [hIO, hOutNotEmpty, hOutFreshEval, hXOnnx, hWSpecEval, Option.isNone_some, hWOnnx, hBn,
        hAttrs, hDGe2N, hXSh3, hW3, hPosB, hLimB, hKOpt, hGrpB, hS1',
        bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
      try (rename_i kA; simp only [hKA kA hKOpt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      rcases hAP with ⟨hA1, hP1, hP2⟩ | ⟨hA1, hA2, hA3, hV1, hV2⟩ | ⟨hA1, hA2, hA3, hA4, hU1, hU2⟩ | ⟨hA1, hA2, hA3, hA4, hL1, hL2⟩
      · simp only [hA1, ↓reduceIte, hP1, hP2, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hP1, hP2, hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_none, ← hPlEq]
      · simp only [hV1, hV2] at hEffGeN hWoutLimB' hPlEq
        simp only [hA1, hA2, hA3, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hS1, hV1, hV2])
        intro i _ _; dsimp only; simp only [hV1, hV2, hBS, Option.map_none, ← hPlEq]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hU1 hU2
        simp only [hU2]; simp only [hU1]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hU2]; simp only [hU1]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_none, ← hPlEq]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hL1 hL2
        simp only [hL1]; simp only [hL2]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hL1]; simp only [hL2]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_none, ← hPlEq]
  | some bn =>
    obtain ⟨bs, hBS, hBLuE, hBEnvE⟩ := hBSpecEval bn hBn
    cases hKOpt : attrs.kernelShape? <;>
    · unfold evalOnnxConv1DDilated
      simp only [hIO, hOutNotEmpty, hOutFreshEval, hXOnnx, hWSpecEval, Option.isNone_some, hWOnnx, hBn,
        hBLuE, hBEnvE, hAttrs, hDGe2N, hXSh3, hW3, hPosB, hLimB, hKOpt, hGrpB, hBiasOk bs hBS,
        bne_self_eq_false, hS1', bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
      try (rename_i kA; simp only [hKA kA hKOpt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      rcases hAP with ⟨hA1, hP1, hP2⟩ | ⟨hA1, hA2, hA3, hV1, hV2⟩ | ⟨hA1, hA2, hA3, hA4, hU1, hU2⟩ | ⟨hA1, hA2, hA3, hA4, hL1, hL2⟩
      · simp only [hA1, ↓reduceIte, hP1, hP2, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hP1, hP2, hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]
      · simp only [hV1, hV2] at hEffGeN hWoutLimB' hPlEq
        simp only [hA1, hA2, hA3, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hS1, hV1, hV2])
        intro i _ _; dsimp only; simp only [hV1, hV2, hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hU1 hU2
        simp only [hU2]; simp only [hU1]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hU2]; simp only [hU1]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hL1 hL2
        simp only [hL1]; simp only [hL2]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hL1]; simp only [hL2]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]

/-- Complete 0-ULP single-node simulation of `lowerConv1DDilated` against `evalOnnxNodeExtended`
    (for 3D FP16 dilated 1D `Conv` with `d ≥ 2`, `s = 1`, `1 ≤ K ≤ 16`, `group ∈ {1, Cin}`,
    `pL % d == 0`, `pR % d == 0`, including native `win % d ≠ 0` on the C-as-W fast path). -/
theorem lowerConv1DDilated_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hNotQ : (decide (nd.inputs.size ≥ 2) && (lookupDeqLowerMap st.deqMp nd.inputs[1]!).isSome) = false)
    (hStep : lowerConv1DDilated st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  unfold lowerConv1DDilated at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  have hIO' : (nd.inputs.size = 2 ∨ nd.inputs.size = 3) ∧ nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO
  obtain ⟨⟨xVid, xShape⟩, hLuX, h2⟩ := except_bind_ok h1
  have hXAct := lookupActivation_ok hLuX
  obtain ⟨hXLt, xTv, hXOnnx, hXEnv, hXTvSh, _⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hXAct
  cases hWSpec : onnxFp16InitLookup st.fp16Inits nd.inputs[1]! with
  | none => simp [hWSpec] at h2
  | some wSpec =>
    simp only [hWSpec] at h2
    have hWSpecEval : onnxFp16InitLookup evalSt.fp16Inits nd.inputs[1]! = some wSpec :=
      hRel.fp16InitsEq ▸ hWSpec
    have hWOnnx : onnxValEnvLookup evalSt.env nd.inputs[1]! = some {
        shape := wSpec.shape
        data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
      } := hRel.fp16InitsMatch nd.inputs[1]! wSpec (onnxFp16InitLookup_eq_lookupOnnxInitSpec _ _ ▸ hWSpec)
    obtain ⟨bSpec?, hBLu, h3⟩ := except_bind_ok h2
    have hBSpecNone : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = none →
        bSpec? = none := by
      intro hN; unfold lookupDilatedConv1DBias at hBLu; rw [hN] at hBLu
      simp only [pure, Except.pure, Except.ok.injEq] at hBLu; exact hBLu.symm
    have hBSpecEval : ∀ bn, (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = some bn →
        ∃ bs, bSpec? = some bs ∧ onnxFp16InitLookup evalSt.fp16Inits bn = some bs ∧
          onnxValEnvLookup evalSt.env bn = some {
            shape := bs.shape
            data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000
          } := by
      intro bn hBn; unfold lookupDilatedConv1DBias at hBLu; rw [hBn] at hBLu
      cases hLu : onnxFp16InitLookup st.fp16Inits bn with
      | none => simp [hLu] at hBLu
      | some bs =>
        simp only [hLu, pure, Except.pure, Except.ok.injEq] at hBLu
        exact ⟨bs, hBLu.symm, hRel.fp16InitsEq ▸ hLu,
          hRel.fp16InitsMatch bn bs (onnxFp16InitLookup_eq_lookupOnnxInitSpec _ _ ▸ hLu)⟩
    obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3
    obtain ⟨hDGe2N, h5⟩ := except_jp_ite h4
    have hDGe2 : 2 ≤ attrs.dilation?.getD 1 := by omega
    have hDPos : 0 < attrs.dilation?.getD 1 := by omega
    have ⟨cin, win, cout, cinW, k, hX3, hW3⟩ :
        ∃ cin win cout cinW k, xShape = [1, cin, win] ∧ wSpec.shape = [cout, cinW, k] := by
      split at h5
      · exact ⟨_, _, _, _, _, rfl, ‹_›⟩
      · simp only [throw, throwThe, MonadExceptOf.throw] at h5; cases h5
    simp only [hX3, hW3] at h5
    obtain ⟨hPosN, h6⟩ := except_jp_ite h5
    obtain ⟨hLimN, h7⟩ := except_jp_ite h6
    have hPosB : (cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || decide (k > 16)) = false := Bool.eq_false_iff.mpr hPosN
    have hLimB : (decide (cin > 65535) || decide (win > 65535) || decide (cout > 65535)) = false := Bool.eq_false_iff.mpr hLimN
    have hDimsPos : 0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 16 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hPosB; omega
    have hDimsLim : cin ≤ 65535 ∧ win ≤ 65535 ∧ cout ≤ 65535 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hLimB; omega
    obtain ⟨hKAN, h8⟩ := except_jp_ite h7
    have hKA : ∀ kA, attrs.kernelShape? = some kA → kA = k := by
      intro kA hk; rw [hk] at hKAN
      exact beq_iff_eq.mp (by simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hKAN)
    obtain ⟨hGrpN, h9⟩ := except_jp_ite h8
    have hGrpB := Bool.eq_false_iff.mpr hGrpN
    have hGrp : attrs.group?.getD 1 = 1 ∨ (attrs.group?.getD 1 = cin ∧ cout = cin ∧ 1 < cin) := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGrpB
      rcases hGrpB.1.1.1 with h | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    have hCinW : cinW = cin / attrs.group?.getD 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hGrpB; exact hGrpB.2
    obtain ⟨hBiasN, h10⟩ := except_jp_ite h9
    have hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout] := by
      intro bs hbs; rw [hbs] at hBiasN
      exact beq_iff_eq.mp (by simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hBiasN)
    obtain ⟨hS1N, h11⟩ := except_jp_ite h10
    have hS1B := Bool.eq_false_iff.mpr hS1N
    have hS1 : attrs.stride?.getD 1 = 1 := by simp only [bne_eq_false_iff_eq] at hS1B; exact hS1B
    obtain ⟨⟨pl, pr⟩, hPads, h12⟩ := except_bind_ok h11
    obtain ⟨hEffGeN, h13⟩ := except_jp_ite h12
    obtain ⟨hWoutLimN, h14⟩ := except_jp_ite h13
    obtain ⟨hPadDivN, h14b⟩ := except_jp_ite h14
    obtain ⟨hWinDivN, h15⟩ := except_jp_ite h14b
    obtain ⟨hSubPadN, h16⟩ := except_jp_ite h15
    obtain ⟨hK1N, h17⟩ := except_jp_ite h16
    obtain ⟨hK2N, h18⟩ := except_jp_ite h17
    have hWoutLimB := Bool.eq_false_iff.mpr hWoutLimN
    have hPadDivB := Bool.eq_false_iff.mpr hPadDivN
    have hWinDivB := Bool.eq_false_iff.mpr hWinDivN
    have hSubPadB := Bool.eq_false_iff.mpr hSubPadN
    have hK1B := Bool.eq_false_iff.mpr hK1N
    have hK2B := Bool.eq_false_iff.mpr hK2N
    let d := attrs.dilation?.getD 1
    let groups := attrs.group?.getD 1
    let effK := (k - 1) * d + 1
    let wout := (win + pl + pr - effK) / 1 + 1
    let r := (d - win % d) % d
    let winPad := win + r
    let q := winPad / d; let pLSub := pl / d; let pRSub := pr / d
    let qOut := q + pLSub + pRSub - k + 1
    let useCasW : Bool := cin % 32 == 0 && cout % 32 == 0 && cin <= 512 && cout <= 512 &&
      q * d <= 32000 && qOut * d <= 32000
    have hPadDiv : pl % d = 0 ∧ pr % d = 0 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hPadDivB; exact hPadDivB
    have hRLt : r < d := Nat.mod_lt _ hDPos
    have hWinPadMod : winPad % d = 0 := by
      dsimp only [winPad, r]
      have hModLt : win % d < d := Nat.mod_lt win hDPos
      by_cases hM0 : win % d = 0
      · simp [hM0]
      · have hSub : (d - win % d) % d = d - win % d := Nat.mod_eq_of_lt (by omega)
        rw [hSub]
        have hEq : win + (d - win % d) = (win / d + 1) * d := by
          have := Nat.div_add_mod win d
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (win / d) d]; omega
        rw [hEq, Nat.mul_mod_left]
    have hWinPadEq : win + r = q * d := by
      dsimp only [q, winPad]
      have := Nat.div_add_mod (win + r) d
      rw [hWinPadMod, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hWinLeQD : win ≤ q * d := by omega
    have hREqSub : q * d - win = r := by omega
    have hPlEq : pl = pLSub * d := by
      dsimp only [pLSub]; have := Nat.div_add_mod pl d; rw [hPadDiv.1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hPrEq : pr = pRSub * d := by
      dsimp only [pRSub]; have := Nat.div_add_mod pr d; rw [hPadDiv.2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hQPos : 0 < q := by
      have : 0 < q * d := by omega
      exact Nat.pos_of_ne_zero fun hZ => by rw [hZ, Nat.zero_mul] at this; omega
    have hPadGe : q + pLSub + pRSub ≥ k := by
      have h1' : (q + pLSub + pRSub) * d ≥ (k - 1) * d + 1 := by
        rw [Nat.add_mul, Nat.add_mul, ← hWinPadEq, ← hPlEq, ← hPrEq]; dsimp only [d]; omega
      by_cases hLt : q + pLSub + pRSub < k
      · have := Nat.mul_le_mul_right d (show q + pLSub + pRSub ≤ k - 1 by omega); omega
      · omega
    have hQOutMul : qOut * d = wout + r := by
      dsimp only [wout, qOut, effK]
      have h1' : win + r + pl + pr = (q + pLSub + pRSub) * d := by
        rw [Nat.add_mul, Nat.add_mul, ← hWinPadEq, ← hPlEq, ← hPrEq]
      have hSub : (k - 1) * d + 1 ≤ (q + pLSub + pRSub) * d := by
        have := Nat.mul_le_mul_right d (show k - 1 + 1 ≤ q + pLSub + pRSub from by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h2' : (q + pLSub + pRSub) * d - ((k - 1) * d + 1) + 1 = (q + pLSub + pRSub - (k - 1)) * d := by
        rw [Nat.sub_mul (q + pLSub + pRSub) (k - 1) d]; omega
      have h3' : win + pl + pr ≥ (k - 1) * d + 1 := by dsimp only [d]; omega
      rw [show q + pLSub + pRSub - k + 1 = q + pLSub + pRSub - (k - 1) by omega, ← h2', Nat.div_one]
      omega
    have hWoutLeQD : wout ≤ qOut * d := by omega
    have hWoutLim : 0 < wout ∧ wout ≤ 65535 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, hS1] at hWoutLimB
      dsimp only [wout, effK, d]; omega
    have hSubPad : pLSub < k ∧ pRSub < k := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hSubPadB
      dsimp only [pLSub, pRSub, d]; omega
    have hK1Grp : ¬(k = 1 ∧ groups ≠ 1) := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hK1B
      intro ⟨h1', h2'⟩; rcases hK1B with hA | hB; exact hA h1'; exact h2' hB
    have hK2Edge : ¬(k = 2 ∧ pLSub = 0 ∧ (qOut - 1) + 2 > q) := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hK2B
      intro ⟨h1', h2', h3'⟩
      dsimp only [qOut, q, winPad, r, pLSub, pRSub, d] at h2' h3'
      rcases hK2B with (hA | hB) | hC
      · exact hA h1'
      · exact hB h2'
      · exact hC h3'
    have hXSh3 : xTv.shape = [1, cin, win] := by rw [hXTvSh, hX3]
    have hLiftX : liftOnnxToCoreTensorVal xTv = xTv :=
      liftOnnxToCoreTensorVal_eq_self xTv (by rw [hXTvSh, hX3]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, hLiftX] at hXEnv
    have hPosX4 : ([1, cin, 1, win] : List Nat).all (· > 0) = true := by simp [hDimsPos.1, hDimsPos.2.1]
    have hProdX4 : shapeProd [1, cin, 1, win] = shapeProd xTv.shape := by rw [hXTvSh, hX3]; simp [shapeProd]
    let x4 : TensorVal UInt16 := { shape := [1, cin, 1, win], data := fun idx => xTv.data ⟨idx.val, hProdX4 ▸ idx.isLt⟩ }
    have hEvX4 : evalReshape #[1, cin, 1, win] xTv = some x4 := evalReshape_exact hPosX4 hProdX4
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    let x4Nd : IRNode CoreOp := {
      name := s!"{baseName}_x4", op := .reshape #[1, cin, 1, win],
      inputs := #[xVid], outputs := #[(st.nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
    }
    have hX4Nd := evalNode_reshape_step (nodeName := s!"{baseName}_x4")
      (inVid := xVid) (outVid := st.nextVid) hXEnv hEvX4 rfl
    let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
    let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
      { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
    let isDw : Bool := groups == cin && cout == cin && cin > 1
    let ySpec : TensorVal UInt16 := {
      shape := [1, cout, wout]
      data := fun idx =>
        let oc := idx.val / wout; let ox := idx.val % wout
        let acc0 := Machine.biasToQ15 (match bOnnx? with
          | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
        let acc := (List.range cinW).foldl (fun accCi ci =>
          let inCh := if isDw then oc else ci
          (List.range k).foldl (fun accKx kx =>
            let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
            let xv : UInt16 :=
              if 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
                let flat := inCh * win + ixSigned.toNat
                if hFlat : flat < shapeProd xTv.shape then xTv.data ⟨flat, hFlat⟩ else 0x0000
              else 0x0000
            let wFlat := (oc * cinW + ci) * k + kx
            let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
            Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
        Machine.q15ToFp16 acc
    }
    -- Execute either C-as-W path or fallback path, producing unified `(nv3, outVid, envOut)`
    have hExecBranch : ∃ (nv3 outVid : Nat) (envOut : Env CoreQuantScalar),
        st' = { st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp } ∧
        nv3 = outVid + 1 ∧
        st.nextVid < outVid ∧
        (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds = some envOut ∧
        envOut outVid = some (liftFp16Tensor ySpec) ∧
        (∀ idx, isF16NaN (ySpec.data idx) = false) ∧
        (∀ v, v < st.nextVid → envOut v = envCore v) ∧
        (∀ v, nv3 ≤ v → envOut v = envCore v) := by
      by_cases hCW : useCasW = true
      · have hCWLim : q * d ≤ 32000 ∧ qOut * d ≤ 32000 := by
          dsimp only [useCasW] at hCW
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCW
          exact ⟨hCW.1.2, hCW.2⟩
        have hX4At : ∀ (ci ix : Nat), ci < cin → ix < win →
            ∀ (h1 : flatIndex [1, cin, 1, win] [0, ci, 0, ix] < shapeProd x4.shape)
              (h2 : ci * win + ix < shapeProd xTv.shape),
              x4.data ⟨flatIndex [1, cin, 1, win] [0, ci, 0, ix], h1⟩ = xTv.data ⟨ci * win + ix, h2⟩ := by
          intro ci ix _ _ h1 h2
          dsimp only [x4]; congr 1; apply Fin.ext
          simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have hRLtSub : q * d - win < d := by rw [hREqSub]; exact hRLt
        have hWinPadLe65 : q * d ≤ 65535 := Nat.le_trans hCWLim.1 (by omega)
        have hWoutPadLe65 : qOut * d ≤ 65535 := Nat.le_trans hCWLim.2 (by omega)
        rcases hStg : dilatedConv1DCasWStage baseName st.nextVid cin win cout cinW k q d pLSub pRSub qOut wout groups (st.nextVid + 1) wSpec bSpec? with ⟨nv3, outVid, stgNds⟩
        obtain ⟨envOut, hNv3Eq, hLe3, hNoLut3, hEv3, hOutEnv, hYNN, hPres3, hHi3⟩ :=
          dilatedConv1DCasWStage_sim (baseName := baseName) hStg
            hDimsPos.1 hDimsPos.2.1 hDimsPos.2.2.1 hDimsPos.2.2.2.1
            hDimsPos.2.2.2.2.1 hDimsPos.2.2.2.2.2 hQPos hDPos hWoutLim.1 hWinLeQD hRLtSub hWoutLeQD
            hDimsLim.1 hDimsLim.2.2 hWinPadLe65 hWoutPadLe65 hGrp hCinW
            hSubPad.1 hSubPad.2 hPadGe rfl hK1Grp hK2Edge
            (Nat.lt_succ_self st.nextVid) hXSh3 rfl hX4At (Env.set_eq envCore st.nextVid _) hW3 hBiasOk rfl
        have h18Eq : st' = { st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp } ∧
            nds = x4Nd :: stgNds := by
          have hStg' := hStg; unfold dilatedConv1DCasWStage dilatedConv1DCasWWB at hStg'
          have hCW' : (cin % 32 == 0 && cout % 32 == 0 && decide (cin ≤ 512) && decide (cout ≤ 512) &&
              decide ((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 * attrs.dilation?.getD 1 ≤ 32000) &&
              decide (((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 + pl / attrs.dilation?.getD 1 + pr / attrs.dilation?.getD 1 - k + 1) *
                attrs.dilation?.getD 1 ≤ 32000)) = true := hCW
          simp only [hCW', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hS1, List.cons_append] at h18
          cases hBS : bSpec? <;>
            (simp only [hBS, Option.isSome_none, Option.isSome_some, Prod.mk.injEq] at hStg' h18
             rcases hStg' with ⟨rfl, rfl, rfl⟩
             exact ⟨h18.1.symm, h18.2.symm⟩)
        refine ⟨nv3, outVid, envOut, h18Eq.1, hNv3Eq, by omega, ?_, ?_, hOutEnv, hYNN, ?_, ?_⟩
        · rw [h18Eq.2]; intro nd0 hnd0 a
          rcases List.mem_cons.mp hnd0 with rfl | hMem
          · intro h; cases h
          · exact hNoLut3 nd0 hMem a
        · rw [h18Eq.2]; dsimp only [evalNodes]; rw [hX4Nd]; dsimp only; exact hEv3
        · intro v hv; rw [hPres3 v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hv)]
        · intro v hv; rw [hHi3 v hv, Env.set_ne _ _ _ v (by omega)]
      · have hCWF : useCasW = false := Bool.eq_false_iff.mpr hCW
        have hWinMod0 : win % d = 0 := by
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hWinDivB
          rcases hWinDivB with hM | hT
          · exact hM
          · exact absurd hT hCW
        have hR0 : r = 0 := by dsimp only [r]; simp [hWinMod0]
        have hWinEq : win = q * d := by omega
        have hWoutEq : wout = qOut * d := by omega
        have hXShQD : xTv.shape = [1, cin, q * d] := by rw [hXSh3, hWinEq]
        have hX4ShQD : x4.shape = [1, cin, 1, q * d] := by dsimp only [x4]; rw [hWinEq]
        have hDeintSim := emitDeinterleave1D_sim (baseName := s!"{baseName}_deint")
          hDimsPos.1 hQPos hDPos (Nat.lt_succ_self _) hX4ShQD (Env.set_eq envCore st.nextVid _)
        rcases hDeint : emitDeinterleave1D s!"{baseName}_deint" st.nextVid cin q d (st.nextVid + 1) with ⟨nv1, xDeintVid, deintNds⟩
        rw [hDeint] at hDeintSim
        obtain ⟨xDeint, env1, hNv1Eq, hLe1, hNoLut1, hEv1, hDeintEnv, hDeintSh, hDeintAt, hPres1, hHi1⟩ := hDeintSim
        have hDeintAtX : ∀ (ci ph ji : Nat), ci < cin → ph < d → ji < q →
            ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, ph, ji] < shapeProd xDeint.shape)
              (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + ph] < shapeProd xTv.shape),
              xDeint.data ⟨flatIndex [1, cin, d, q] [0, ci, ph, ji], h1⟩ =
                xTv.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + ph], h2⟩ := by
          intro ci ph ji hCi hPh hJi h1 h2
          have hWLt : ji * d + ph < q * d := by
            have h1' : (ji + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
          have hX4Lt : flatIndex [1, cin, 1, q * d] [0, ci, 0, ji * d + ph] < shapeProd x4.shape := by
            rw [hX4ShQD]; exact flatIndex_4d_lt hCi (by decide) hWLt
          rw [hDeintAt ci ph ji hCi hPh hJi h1 hX4Lt]; dsimp only [x4]; congr 1; apply Fin.ext
          simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]; rfl
        have hWinLeQDLim : q * d ≤ 65535 := hWinEq ▸ hDimsLim.2.1
        have hWoutLimQD : qOut * d ≤ 65535 := hWoutEq ▸ hWoutLim.2
        obtain ⟨y4Tr, hY4TrSh, hY4TrNN, hY4RshSpec0, hConvCase⟩ :=
          evalCoreConvVal_dilated_eq_spec
            hDimsPos.1 hDimsPos.2.2.1 hQPos hDPos hDimsPos.2.2.2.2.1 hDimsPos.2.2.2.2.2
            hDimsLim.1 hDimsLim.2.2 hWinLeQDLim hWoutLimQD hGrp hCinW
            hSubPad.1 hSubPad.2 hPadGe rfl hK1Grp hK2Edge
            hXShQD hDeintSh hDeintAtX hW3 hBiasOk
        have hY4RshSpec : evalReshape #[1, cout, qOut * d] y4Tr = some ySpec := by
          have hSpecEq : ({
            shape := [1, cout, qOut * d]
            data := fun idx =>
              let oc := idx.val / (qOut * d); let ox := idx.val % (qOut * d)
              let acc0 := Machine.biasToQ15 (match bOnnx? with
                | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
              let acc := (List.range cinW).foldl (fun accCi ci =>
                let inCh := if isDw then oc else ci
                (List.range k).foldl (fun accKx kx =>
                  let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
                  let xv : UInt16 :=
                    if 0 ≤ ixSigned ∧ ixSigned < ((q * d : Nat) : Int) then
                      let flat := inCh * (q * d) + ixSigned.toNat
                      if hFlat : flat < shapeProd xTv.shape then xTv.data ⟨flat, hFlat⟩ else 0x0000
                    else 0x0000
                  let wFlat := (oc * cinW + ci) * k + kx
                  let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
                  Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
              Machine.q15ToFp16 acc
          } : TensorVal UInt16) = ySpec := by
            dsimp only [ySpec]
            apply tensorVal_ext_u16 (by rw [hWoutEq])
            intro i _ _; simp only [hWoutEq, hWinEq]
          rw [← hSpecEq]; exact hY4RshSpec0
        have hConvSim := dilatedConvStage_sim (baseName := baseName)
          hDimsPos.1 hDimsPos.2.2.1 hDimsPos.2.2.2.1 hDimsPos.2.2.2.2.1
          hQPos hDPos (by omega : 0 < qOut) (show xDeintVid < nv1 from hNv1Eq ▸ Nat.lt_succ_self xDeintVid)
          hDeintEnv hDeintSh hY4TrSh hW3 hBiasOk hConvCase
        rcases hCS : dilatedConvStage baseName xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 wSpec bSpec? with ⟨nv2, y4TrVid, convStageNds⟩
        rw [hCS] at hConvSim
        obtain ⟨env2, hNv2Eq, hLe2, hNoLut2, hEv2, hY4Env, hPres2, hHi2⟩ := hConvSim
        dsimp only at hNv2Eq hLe2 hNoLut2 hEv2 hY4Env hPres2 hHi2
        have h18' : (let (nv3, outVid, flatNds) :=
              emitFlattenHWScalable baseName y4TrVid cout qOut d [1, cout, qOut * d] nv2
            (Except.ok ({ st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp },
              x4Nd :: deintNds ++ convStageNds ++ flatNds) : Except String (LowerState × List (IRNode CoreOp)))) = .ok (st', nds) := by
          have hCS' := hCS; unfold dilatedConvStage at hCS'
          dsimp only [useCasW, d, groups, q, winPad, r, pLSub, pRSub, qOut, wout, effK, baseName, x4Nd] at hCWF hCS' hDeint ⊢
          have hCWF' : (cin % 32 == 0 && cout % 32 == 0 && decide (cin ≤ 512) && decide (cout ≤ 512) &&
              decide ((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 * attrs.dilation?.getD 1 ≤ 32000) &&
              decide (((win + (attrs.dilation?.getD 1 - win % attrs.dilation?.getD 1) % attrs.dilation?.getD 1) /
                attrs.dilation?.getD 1 + pl / attrs.dilation?.getD 1 + pr / attrs.dilation?.getD 1 - k + 1) *
                attrs.dilation?.getD 1 ≤ 32000)) = false := hCWF
          simp only [hCWF', Bool.false_eq_true, ↓reduceIte, hDeint] at h18
          by_cases hK8 : k ≤ 8 <;> cases hBS : bSpec? <;>
            (simp only [hK8, hBS, ↓reduceIte, Option.isSome_none, Option.isSome_some, Prod.mk.injEq] at hCS' h18
             rcases hCS' with ⟨hC1, hC2, hC3⟩
             rw [← hC1, ← hC2, ← hC3]
             simpa only [pure, Except.pure, hS1] using h18)
        rcases hFlat : emitFlattenHWScalable baseName y4TrVid cout qOut d [1, cout, qOut * d] nv2 with ⟨nv3, outVid, flatNds⟩
        rw [hFlat] at h18'
        simp only [Except.ok.injEq, Prod.mk.injEq] at h18'
        rcases h18' with ⟨hStEq, hNdsEq⟩
        obtain ⟨envMid3, hNv3Eq, hLe3, hNoLut3, hEv3, hPres3, hHi3⟩ :=
          emitFlattenHWScalable_sim hFlat hDimsPos.2.2.1 (by omega : 0 < qOut) hDPos
            (Or.inl rfl) (show y4TrVid < nv2 from hNv2Eq ▸ Nat.lt_succ_self y4TrVid) hY4Env hY4TrSh hY4RshSpec
        let envOut := Env.set envMid3 outVid (liftFp16Tensor ySpec)
        have hYNN : ∀ idx, isF16NaN (ySpec.data idx) = false := by
          have hPos3 : ([1, cout, qOut * d] : List Nat).all (· > 0) = true := by simp [hDimsPos.2.2.1, hWoutEq ▸ hWoutLim.1]
          have hProd3 : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by rw [hY4TrSh]; simp [shapeProd]; rfl
          have hEq : ySpec = { shape := [1, cout, qOut * d], data := fun idx => y4Tr.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ } :=
            Option.some.inj (hY4RshSpec.symm.trans (evalReshape_exact hPos3 hProd3))
          rw [hEq]; intro idx; exact hY4TrNN _
        refine ⟨nv3, outVid, envOut, hStEq.symm, hNv3Eq, by omega, ?_, ?_, Env.set_eq _ _ _, hYNN, ?_, ?_⟩
        · rw [← hNdsEq]; intro nd0 hnd0 a
          simp only [List.mem_append, List.mem_cons] at hnd0
          rcases hnd0 with ((rfl | h1') | h2') | h3'
          · intro h; cases h
          · exact hNoLut1 nd0 h1' a
          · exact hNoLut2 nd0 h2' a
          · exact hNoLut3 nd0 h3' a
        · rw [← hNdsEq, evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hX4Nd]
          dsimp only; rw [hEv1]; simp only [Option.bind_some, hEv2]; exact hEv3
        · intro v hv; have hvN : (v : Nat) < st.nextVid := hv
          dsimp only [envOut]
          rw [Env.set_ne _ _ _ v (by omega), hPres3 v (by omega),
            hPres2 v (by omega), hPres1 v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
        · intro v hv; have hvN : nv3 ≤ (v : Nat) := hv
          dsimp only [envOut]
          have hOutLt : outVid < v := Nat.lt_of_lt_of_le (hNv3Eq ▸ Nat.lt_succ_self _) hvN
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hOutLt), hHi3 v (Nat.le_of_lt hOutLt),
            hHi2 v (by omega), hHi1 v (by omega), Env.set_ne _ _ _ v (by omega)]
    obtain ⟨nv3, outVid, envOut, hSt'Eq, hNv3Eq, hOutGtNext, hNoLutAll, hEvNds, hOutEnv, hYNN, hPresAll, hHiAll⟩ := hExecBranch
    clear hStep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h14b h15 h16 h17 h18
    subst hSt'Eq
    obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
    have hOutMem : nd.outputs[0]! ∈ nd.outputs.toList := by
      have h0 : 0 < nd.outputs.size := by rw [hIO'.2]; decide
      simp [getElem!_pos nd.outputs 0 h0]
    have hOutNotEmpty : nd.outputs[0]!.isEmpty = false := (hOutProps _ hOutMem).1
    have hOutFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
      (isNameBoundInState_false_parts (hOutProps _ hOutMem).2).1
    have hOutFreshEval : (onnxValEnvLookup evalSt.env nd.outputs[0]!).isSome = false := by
      rw [hOutFreshEnv]; rfl
    have hNotQE : (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup evalSt.deqEnv nd.inputs[1]!).isSome) = false := by
      rw [← hRel.deqRel.1]; exact hNotQ
    obtain ⟨_, hLegErr⟩ := evalOnnxNode_conv_error_of_dilated
      (opset := opset) (fp16Inits := evalSt.fp16Inits) (qInits := evalSt.quantInits) (i64Inits := evalSt.int64Inits)
      hOp (by rcases hIO'.1 with h | h <;> simp [h]) hXOnnx (by simp [hXSh3]) hNotQE hAttrs hDGe2
    have hEvDil : evalOnnxConv1DDilated evalSt.fp16Inits evalSt.env nd =
        .ok ((nd.outputs[0]!, ySpec) :: evalSt.env) :=
      evalOnnxConv1DDilated_of_lower hIO hOutNotEmpty hOutFreshEval hXOnnx hWSpecEval hWOnnx
        hAttrs hDGe2N hXSh3 hW3 hPosB hLimB hKA hGrpB hBiasOk hBSpecNone hBSpecEval hS1 hPads
        hEffGeN hWoutLimB hPlEq rfl
    have hEvExt : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
      have hGe1 : nd.inputs.size ≥ 1 := by rcases hIO'.1 with h | h <;> simp [h]
      unfold evalOnnxNodeExtended
      rw [hDom, hOp]
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hFreshEval,
        hGe1, hXOnnx, hXSh3, List.length_cons, List.length_nil, beq_self_eq_true,
        hNotQE, Bool.true_or, Bool.not_false, Bool.and_self, hLegErr, hEvDil]
    have hOutDims : (onnxShapeToDims? [1, cout, wout]).isSome = true := by
      unfold onnxShapeToDims? logicalToDims?
      simp [hDimsPos.2.2.1, hWoutLim.1]
    have hYSh : ySpec.shape = [1, cout, wout] := rfl
    have hLiftY : liftOnnxToCoreTensorVal ySpec = ySpec :=
      liftOnnxToCoreTensorVal_eq_self ySpec (by simp [ySpec]; rfl)
    have hNextLeNv3 : st.nextVid ≤ nv3 :=
      Nat.le_of_lt (Nat.lt_trans hOutGtNext (hNv3Eq ▸ Nat.lt_succ_self outVid))
    have hRel' : LowerStateRel
        { st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, [1, cout, wout], false) :: st.mp }
        { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } envOut :=
      lowerStateRel_add_mp_act hRel hOutFreshEnv hNextLeNv3
        (show outVid < nv3 from hNv3Eq ▸ Nat.lt_succ_self outVid) hYSh hOutDims
        (by rw [hLiftY]; exact hOutEnv) hPresAll
        (fun v hv => by rw [hHiAll v hv]; exact hRel.freshCore v (Nat.le_trans hNextLeNv3 hv))
    refine ⟨_, envOut, hEvExt, hEvNds, hRel', fun hNN => ⟨?_, ?_⟩⟩
    · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvNds
    · exact allNonNaNExt_add_mp_act hRel hOutFreshEnv hNN hYNN

end Vane.Proofs.E2E
