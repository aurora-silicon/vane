module

public import Vane.Proofs.E2E.SimExtendedOps.Core
public import Vane.Proofs.E2E.SimExtendedOps.Alias
public import Vane.Proofs.E2E.SimExtendedOps.Int64
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# Extended ONNX Compile-Time & Constant-Folding Simulation (`Vane.Proofs.E2E.SimExtendedOps`)

Defines `LowerOnnxNodeExtResult` (in `SimExtendedOps.Core`) and proves exact 0-CoreIR-node simulation for `Constant`, `Shape`, `Identity`, extended `Cast`, `ConstantOfShape`, all 11 static `INT64` shape-graph ops, and zero-`Float` compile-time FP16 constant folding (`tryFoldFp16Const_sim`, kept here with its foldable-lift helpers).
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 4. Compile-Time FP16 Constant Folding (`tryFoldFp16Const_sim`)
-- ============================================================================

private theorem onnxValEnvLookup_cons_self (nm : String) (y : TensorVal UInt16) (env : OnnxValEnv) :
    onnxValEnvLookup ((nm, y) :: env) nm = some y := by
  dsimp only [onnxValEnvLookup]; rw [beq_self_eq_true]; rfl

private theorem collectStaticFp16Env_sub
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore) :
    ∀ (names : List String) (localEnv : OnnxValEnv),
      collectStaticFp16Env st names = some localEnv →
      ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup evalSt.env nm = some tv
  | [], localEnv, h, nm, tv, hLu => by
    cases h; cases hLu
  | x :: rest, localEnv, h, nm, tv, hLu => by
    dsimp -zetaHave only [collectStaticFp16Env] at h
    cases h1 : lookupStaticFp16TensorVal? st x with
    | none => simp only [h1] at h; cases h
    | some tvX =>
      cases h2 : collectStaticFp16Env st rest with
      | none => simp only [h1, h2] at h; cases h
      | some tail =>
        rw [h1, h2] at h; cases h
        dsimp only [onnxValEnvLookup] at hLu
        by_cases hEq : x = nm
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
          subst hLu
          exact hRel.lookupStaticFp16TensorVal_eq h1
        · have hNe : (x == nm) = false := beq_false_of_ne hEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
          exact collectStaticFp16Env_sub hRel rest tail h2 nm tv hLu

private theorem checkOutputsDisjoint_of_outProps
    {evalSt : OnnxEvalState} {l : List String}
    (hOutProps : ∀ nm ∈ l, nm.isEmpty = false ∧ isNameBoundInState evalSt nm = false) :
    checkOutputsDisjointFromInt64 evalSt.int64Inits l = .ok () ∧
    checkOutputsDisjointFromQuant evalSt.quantInits l = .ok () ∧
    checkOutputsDisjointFromDeq evalSt.deqEnv l = .ok () := by
  have hD1 : ∀ xs, (∀ nm ∈ xs, onnxInt64EnvLookup evalSt.int64Inits nm = none) →
      checkOutputsDisjointFromInt64 evalSt.int64Inits xs = .ok () := by
    intro xs; induction xs with | nil => intro _; rfl | cons a r ih =>
    intro ha; dsimp only [checkOutputsDisjointFromInt64]
    rw [ha a List.mem_cons_self]
    simp only [Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
  have hD2 : ∀ xs, (∀ nm ∈ xs, onnxQuantInitLookup evalSt.quantInits nm = none) →
      checkOutputsDisjointFromQuant evalSt.quantInits xs = .ok () := by
    intro xs; induction xs with | nil => intro _; rfl | cons a r ih =>
    intro ha; dsimp only [checkOutputsDisjointFromQuant]
    rw [ha a List.mem_cons_self]
    simp only [Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
  have hD3 : ∀ xs, (∀ nm ∈ xs, onnxDeqWeightLookup evalSt.deqEnv nm = none) →
      checkOutputsDisjointFromDeq evalSt.deqEnv xs = .ok () := by
    intro xs; induction xs with | nil => intro _; rfl | cons a r ih =>
    intro ha; dsimp only [checkOutputsDisjointFromDeq]
    rw [ha a List.mem_cons_self]
    simp only [Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
  exact ⟨hD1 _ (fun nm hm => (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1),
         hD2 _ (fun nm hm => (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1),
         hD3 _ (fun nm hm => (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2)⟩

-- ============================================================================
-- 4a. Compact per-op specialization equations (keeps `evalOnnxNodeExtended` /
--     `evalOnnxNode` folded inside `split` motives!)
-- ============================================================================

private abbrev LegacyFoldableOp (opType : String) : Prop :=
  opType ≠ "Constant" ∧ opType ≠ "Shape" ∧ opType ≠ "Identity" ∧
  opType ≠ "Cast" ∧ opType ≠ "ConstantOfShape" ∧ opType ≠ "Expand" ∧
  opType ≠ "Erf" ∧ opType ≠ "Pow" ∧ opType ≠ "Gather" ∧
  opType ≠ "Add" ∧ opType ≠ "Sub" ∧ opType ≠ "Mul" ∧ opType ≠ "Div" ∧
  opType ≠ "Concat" ∧ opType ≠ "Reshape" ∧ opType ≠ "Slice" ∧
  opType ≠ "Unsqueeze" ∧ opType ≠ "Squeeze" ∧ opType ≠ "Split" ∧
  opType ≠ "Conv" ∧ opType ≠ "Pad" ∧
  opType ≠ "LeakyRelu" ∧ opType ≠ "Elu" ∧ opType ≠ "Swish" ∧
  opType ≠ "Abs" ∧ opType ≠ "Exp" ∧ opType ≠ "Sin" ∧ opType ≠ "Cos" ∧
  opType ≠ "PRelu" ∧ opType ≠ "InstanceNormalization" ∧ opType ≠ "Resize" ∧
  opType ≠ "ConvTranspose"

private theorem evalOnnxNodeExtended_eqs {opset st nd}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInState st [] nd.outputs.toList = .ok ()) :
    (LegacyFoldableOp nd.opType → evalOnnxNodeExtended opset st nd =
      (evalOnnxNode opset st.fp16Inits st.quantInits st.int64Inits st.deqEnv st.env nd >>=
        fun p => pure { st with env := p.1, int64Inits := p.2.1, deqEnv := p.2.2 })) ∧
    (nd.opType = "Erf" → evalOnnxNodeExtended opset st nd = evalOnnxErf opset st nd) ∧
    (nd.opType = "Expand" → evalOnnxNodeExtended opset st nd = evalOnnxExpand opset st nd) ∧
    (nd.opType = "Gather" → evalOnnxNodeExtended opset st nd = evalOnnxGatherExtended st nd) ∧
    (nd.opType = "Pow" → evalOnnxNodeExtended opset st nd = evalOnnxPow opset st nd) ∧
    ((nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false →
      (nd.opType = "Reshape" → evalOnnxNodeExtended opset st nd =
        (evalOnnxReshape opset st.int64Inits st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Unsqueeze" → evalOnnxNodeExtended opset st nd = evalOnnxUnsqueezeExtended opset st nd) ∧
      (nd.opType = "Squeeze" → evalOnnxNodeExtended opset st nd = evalOnnxSqueezeExtended opset st nd) ∧
      (nd.opType = "Slice" → evalOnnxNodeExtended opset st nd =
        (evalOnnxSlice opset st.int64Inits st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Concat" → evalOnnxNodeExtended opset st nd =
        (evalOnnxConcat st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Add" → evalOnnxNodeExtended opset st nd =
        (evalOnnxPeBinary "Add" .add st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Sub" → evalOnnxNodeExtended opset st nd =
        (evalOnnxPeBinary "Sub" .sub st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Mul" → evalOnnxNodeExtended opset st nd =
        (evalOnnxPeBinary "Mul" .mul st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Div" → evalOnnxNodeExtended opset st nd =
        (evalOnnxPeBinary "Div" .div st.env nd >>= fun env' => pure { st with env := env' }))) := by
  have hPeel : ∀ {α : Type} {c : Bool} {e : String} {m : Except String Unit} {k : Except String α}
      {P : Except String α → Prop},
      c = false → m = .ok () → P k →
      P (if c = true then (throw e : Except String Unit) >>= fun () => m >>= fun () => k
         else m >>= fun () => k) := by
    intro _ _ _ _ _ _ hc hm hk; rw [hc, hm]; exact hk
  refine hPeel (P := fun res =>
    (LegacyFoldableOp nd.opType → res =
      (evalOnnxNode opset st.fp16Inits st.quantInits st.int64Inits st.deqEnv st.env nd >>=
        fun p => pure { st with env := p.1, int64Inits := p.2.1, deqEnv := p.2.2 })) ∧
    (nd.opType = "Erf" → res = evalOnnxErf opset st nd) ∧
    (nd.opType = "Expand" → res = evalOnnxExpand opset st nd) ∧
    (nd.opType = "Gather" → res = evalOnnxGatherExtended st nd) ∧
    (nd.opType = "Pow" → res = evalOnnxPow opset st nd) ∧
    ((nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false →
      (nd.opType = "Reshape" → res =
        (evalOnnxReshape opset st.int64Inits st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Unsqueeze" → res = evalOnnxUnsqueezeExtended opset st nd) ∧
      (nd.opType = "Squeeze" → res = evalOnnxSqueezeExtended opset st nd) ∧
      (nd.opType = "Slice" → res =
        (evalOnnxSlice opset st.int64Inits st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Concat" → res =
        (evalOnnxConcat st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Add" → res =
        (evalOnnxPeBinary "Add" .add st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Sub" → res =
        (evalOnnxPeBinary "Sub" .sub st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Mul" → res =
        (evalOnnxPeBinary "Mul" .mul st.env nd >>= fun env' => pure { st with env := env' })) ∧
      (nd.opType = "Div" → res =
        (evalOnnxPeBinary "Div" .div st.env nd >>= fun env' => pure { st with env := env' })))) hDom hFresh ?_
  refine ⟨fun hLeg => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hNotI64 => ⟨
    fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_,
    fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_⟩⟩
  · rcases hLeg with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
    simp only
  all_goals (rcases nd with ⟨_, _, _, _, _, _⟩; subst hOp; simp only; try simp only [hNotI64, Bool.false_eq_true, ↓reduceIte])

private theorem evalOnnxNodeExtended_of_ok_fresh {opset st nd st'} (h : evalOnnxNodeExtended opset st nd = .ok st') :
    checkOutputsFreshInState st [] nd.outputs.toList = .ok () := by
  dsimp -zetaHave only [evalOnnxNodeExtended] at h
  obtain ⟨_, h1⟩ := except_ite_throw_any h; obtain ⟨⟨⟩, hFr, _⟩ := except_bind_ok h1; exact hFr

private theorem evalOnnxNode_disjoint_ok {opset fp16 q i64 deq env nd r}
    (h : evalOnnxNode opset fp16 q i64 deq env nd = .ok r) :
    checkOutputsDisjointFromInt64 i64 nd.outputs.toList = .ok () ∧
    checkOutputsDisjointFromQuant q nd.outputs.toList = .ok () ∧
    checkOutputsDisjointFromDeq deq nd.outputs.toList = .ok () := by
  dsimp -zetaHave only [evalOnnxNode] at h
  obtain ⟨_, h1⟩ := except_ite_throw_any h
  obtain ⟨⟨⟩, hD1, h2⟩ := except_bind_ok h1; obtain ⟨⟨⟩, hD2, h3⟩ := except_bind_ok h2
  obtain ⟨⟨⟩, hD3, _⟩ := except_bind_ok h3; exact ⟨hD1, hD2, hD3⟩

private abbrev OnnxDisjOk (q : OnnxQuantInitMap) (i64 : OnnxInt64InitMap) (deq : OnnxDeqWeightMap) (outs : List String) : Prop :=
  checkOutputsDisjointFromInt64 i64 outs = .ok () ∧ checkOutputsDisjointFromQuant q outs = .ok () ∧ checkOutputsDisjointFromDeq deq outs = .ok ()

private theorem evalOnnxNode_eqs {opset fp16 q i64 deq env nd}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hD : OnnxDisjOk q i64 deq nd.outputs.toList) :
    (nd.opType = "Transpose" → evalOnnxNode opset fp16 q i64 deq env nd = (evalOnnxTranspose env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Sqrt" → evalOnnxNode opset fp16 q i64 deq env nd = (evalOnnxSqrt env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Reciprocal" → evalOnnxNode opset fp16 q i64 deq env nd = (evalOnnxReciprocal env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Neg" → evalOnnxNode opset fp16 q i64 deq env nd = (evalOnnxNeg opset env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Sigmoid" → evalOnnxNode opset fp16 q i64 deq env nd = (evalOnnxSigmoid env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Tanh" → evalOnnxNode opset fp16 q i64 deq env nd = (evalOnnxTanh opset env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Gelu" → evalOnnxNode opset fp16 q i64 deq env nd = (evalOnnxGelu opset env nd >>= fun e => pure (e, i64, deq))) := by
  have hPeel : ∀ {α : Type} {c : Bool} {e : String} {m1 m2 m3 : Except String Unit} {k : Except String α}
      {P : Except String α → Prop},
      c = false → m1 = .ok () → m2 = .ok () → m3 = .ok () → P k →
      P (if c = true then (throw e : Except String Unit) >>= fun () => m1 >>= fun () => m2 >>= fun () => m3 >>= fun () => k
         else m1 >>= fun () => m2 >>= fun () => m3 >>= fun () => k) := by
    intro _ _ _ _ _ _ _ _ hc h1 h2 h3 hk; rw [hc, h1, h2, h3]; exact hk
  refine hPeel (P := fun res =>
    (nd.opType = "Transpose" → res = (evalOnnxTranspose env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Sqrt" → res = (evalOnnxSqrt env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Reciprocal" → res = (evalOnnxReciprocal env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Neg" → res = (evalOnnxNeg opset env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Sigmoid" → res = (evalOnnxSigmoid env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Tanh" → res = (evalOnnxTanh opset env nd >>= fun e => pure (e, i64, deq))) ∧
    (nd.opType = "Gelu" → res = (evalOnnxGelu opset env nd >>= fun e => pure (e, i64, deq))))
    hDom hD.1 hD.2.1 hD.2.2 ?_
  refine ⟨fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_, fun hOp => ?_⟩
  all_goals (rcases nd with ⟨_, _, _, _, _, _⟩; subst hOp; rfl)

private theorem evalOnnxNode_relu_foldable_lift
    {opset : Int} {fp16L : List OnnxInitSpec} {qL : OnnxQuantInitMap} {i64L : OnnxInt64InitMap}
    {evalSt : OnnxEvalState} {nd : OnnxNode} {localEnv e1 : OnnxValEnv}
    {i1 : OnnxInt64InitMap} {d1 : OnnxDeqWeightMap}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 evalSt.int64Inits nd.outputs.toList = .ok () ∧
             checkOutputsDisjointFromQuant evalSt.quantInits nd.outputs.toList = .ok () ∧
             checkOutputsDisjointFromDeq evalSt.deqEnv nd.outputs.toList = .ok ())
    (hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hOp : nd.opType = "Relu")
    (hLeg : evalOnnxNode opset fp16L qL i64L [] localEnv nd = .ok (e1, i1, d1)) :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup e1 nd.outputs[0]! = some y ∧
      evalOnnxNode opset evalSt.fp16Inits evalSt.quantInits evalSt.int64Inits evalSt.deqEnv evalSt.env nd =
        .ok ((nd.outputs[0]!, y) :: evalSt.env, evalSt.int64Inits, evalSt.deqEnv) := by
  rcases nd with ⟨ndIns, ndOuts, ndName, opType, ndDom, ndAttrs⟩; subst hOp
  dsimp -zetaHave only [evalOnnxNode] at hLeg ⊢
  obtain ⟨_, hL1⟩ := except_ite_throw_any hLeg
  obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
  obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
  obtain ⟨hIO, hS1⟩ := except_ite_throw_any hL4
  obtain ⟨hAt, hS2⟩ := except_ite_throw_any hS1
  obtain ⟨hNe, hS3⟩ := except_ite_throw_any hS2
  obtain ⟨_, hS4⟩ := except_ite_throw_any hS3
  cases hX : onnxValEnvLookup localEnv ndIns[0]! with | none => simp only [hX] at hS4; cases hS4 | some x =>
  rw [hX] at hS4; cases hS4
  refine ⟨{ shape := x.shape, data := fun idx => onnxFp16Relu (x.data idx) },
    onnxValEnvLookup_cons_self _ _ _, ?_⟩
  rw [hDom]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hDisj.1, hDisj.2.1, hDisj.2.2]
  simp only [bind, Except.bind, pure, Except.pure, hIO, hAt, hNe,
    hFreshEnv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX]

private theorem evalOnnxNode_clip_foldable_lift
    {opset : Int} {fp16L : List OnnxInitSpec} {qL : OnnxQuantInitMap} {i64L : OnnxInt64InitMap}
    {evalSt : OnnxEvalState} {nd : OnnxNode} {localEnv e1 : OnnxValEnv}
    {i1 : OnnxInt64InitMap} {d1 : OnnxDeqWeightMap}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 evalSt.int64Inits nd.outputs.toList = .ok () ∧
             checkOutputsDisjointFromQuant evalSt.quantInits nd.outputs.toList = .ok () ∧
             checkOutputsDisjointFromDeq evalSt.deqEnv nd.outputs.toList = .ok ())
    (hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hOp : nd.opType = "Clip")
    (hLeg : evalOnnxNode opset fp16L qL i64L [] localEnv nd = .ok (e1, i1, d1)) :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup e1 nd.outputs[0]! = some y ∧
      evalOnnxNode opset evalSt.fp16Inits evalSt.quantInits evalSt.int64Inits evalSt.deqEnv evalSt.env nd =
        .ok ((nd.outputs[0]!, y) :: evalSt.env, evalSt.int64Inits, evalSt.deqEnv) := by
  rcases nd with ⟨ndIns, ndOuts, ndName, opType, ndDom, ndAttrs⟩; subst hOp
  dsimp -zetaHave only [evalOnnxNode] at hLeg ⊢
  obtain ⟨_, hL1⟩ := except_ite_throw_any hLeg
  obtain ⟨_, _, hL2⟩ := except_bind_ok hL1; obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
  obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
  obtain ⟨hIO, hC1⟩ := except_ite_throw_any hL4
  obtain ⟨hAt, hC2⟩ := except_ite_throw_any hC1
  obtain ⟨hNe, hC3⟩ := except_ite_throw_any hC2
  obtain ⟨_, hC4⟩ := except_ite_throw_any hC3
  cases hX : onnxValEnvLookup localEnv ndIns[0]! with | none => simp only [hX] at hC4; cases hC4 | some x =>
  simp only [hX] at hC4
  cases hMn : onnxValEnvLookup localEnv ndIns[1]! with | none => simp only [hMn] at hC4; cases hC4 | some mn =>
  simp only [hMn] at hC4
  cases hMx : onnxValEnvLookup localEnv ndIns[2]! with | none => simp only [hMx] at hC4; cases hC4 | some mx =>
  simp only [hMx] at hC4
  rcases mn with ⟨mnSh, mnD⟩; rcases mx with ⟨mxSh, mxD⟩; dsimp -zetaHave only at hC4
  split at hC4
  · obtain ⟨⟨actSpec, lo, hi⟩, hRes, hP2⟩ := except_bind_ok hC4; cases hP2
    refine ⟨{ shape := x.shape, data := fun idx => onnxFp16Clip lo hi (x.data idx) },
      onnxValEnvLookup_cons_self _ _ _, ?_⟩
    rw [hDom]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hDisj.1, hDisj.2.1, hDisj.2.2]
    simp only [bind, Except.bind, pure, Except.pure, hIO, hAt, hNe,
      hFreshEnv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      hSub _ _ hX, hSub _ _ hMn, hSub _ _ hMx, hRes]
  · cases hC4

-- ============================================================================
-- 4b. Per-op foldable lift helpers
-- ============================================================================

private theorem evalOnnxPeBinary_foldable_lift
    {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (opName : String) (bop : ElemBinaryOp) (env1 : OnnxValEnv)
    (hB : evalOnnxPeBinary opName bop localEnv nd = .ok env1) :
    ∃ y, env1 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxPeBinary opName bop fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxPeBinary] at hB ⊢
  obtain ⟨hIO, hB1⟩ := except_ite_throw_any hB
  obtain ⟨hAt, hB2⟩ := except_ite_throw_any hB1
  obtain ⟨hNe, hB3⟩ := except_ite_throw_any hB2
  obtain ⟨_, hB4⟩ := except_ite_throw_any hB3
  cases hL : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hL] at hB4; cases hB4 | some lhs =>
  simp only [hL] at hB4
  cases hR : onnxValEnvLookup localEnv nd.inputs[1]! with | none => simp only [hR] at hB4; cases hB4 | some rhs =>
  simp only [hR] at hB4
  cases hBc : onnxBroadcastShape? lhs.shape rhs.shape with | none => simp only [hBc] at hB4; cases hB4 | some outSh =>
  simp only [hBc] at hB4
  have hFbFinish : ∀ {msg : String} (hFbB : ((match evalOnnxPeBinary2DFallback bop lhs rhs outSh with
      | some y => pure ((nd.outputs[0]!, y) :: localEnv)
      | none => throw msg) : Except String OnnxValEnv) = .ok env1),
      ∃ y, env1 = (nd.outputs[0]!, y) :: localEnv ∧
        ((match evalOnnxPeBinary2DFallback bop lhs rhs outSh with
        | some y => pure ((nd.outputs[0]!, y) :: fullEnv)
        | none => throw msg) : Except String OnnxValEnv) =
          .ok ((nd.outputs[0]!, y) :: fullEnv) := by
    intro msg hFbB
    cases hFb : evalOnnxPeBinary2DFallback bop lhs rhs outSh with
    | none => simp only [hFb] at hFbB; cases hFbB
    | some y => rw [hFb] at hFbB; cases hFbB; exact ⟨y, rfl, rfl⟩
  cases hE1 : evalCoreBinaryVal bop lhs rhs { shape := outSh.toArray } with
  | some ys =>
    cases ys with
    | nil =>
      simp only [hE1] at hB4
      obtain ⟨y, rfl, hFbG⟩ := hFbFinish hB4
      exact ⟨y, rfl, by
        simp only [hIO, hAt, hNe, hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hSub _ _ hL, hSub _ _ hR, hBc, hE1]; exact hFbG⟩
    | cons y rest =>
      cases rest with
      | nil =>
        rw [hE1] at hB4; cases hB4
        exact ⟨y, rfl, by
          simp only [hIO, hAt, hNe, hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            hSub _ _ hL, hSub _ _ hR, hBc, hE1]; rfl⟩
      | cons _ _ =>
        simp only [hE1] at hB4
        obtain ⟨y, rfl, hFbG⟩ := hFbFinish hB4
        exact ⟨y, rfl, by
          simp only [hIO, hAt, hNe, hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            hSub _ _ hL, hSub _ _ hR, hBc, hE1]; exact hFbG⟩
  | none =>
    simp only [hE1] at hB4
    obtain ⟨y, rfl, hFbG⟩ := hFbFinish hB4
    exact ⟨y, rfl, by
      simp only [hIO, hAt, hNe, hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hSub _ _ hL, hSub _ _ hR, hBc, hE1]; exact hFbG⟩

private theorem evalOnnxSlice_foldable_lift
    {opset : Int} {i64Env : OnnxInt64InitMap} {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e1 : OnnxValEnv}
    (hFreshEnv : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hFreshI64 : onnxInt64EnvLookup i64Env nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hSl : evalOnnxSlice opset i64Env localEnv nd = .ok e1) :
    ∃ y, e1 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxSlice opset i64Env fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxSlice] at hSl ⊢
  obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any hSl
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  obtain ⟨hNe, h4⟩ := except_ite_throw_any h3
  obtain ⟨_, h5⟩ := except_ite_throw_any h4
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at h5; cases h5 | some x =>
  simp only [hX] at h5
  obtain ⟨stA, hStA, h6⟩ := except_bind_ok h5
  obtain ⟨enA, hEnA, h7⟩ := except_bind_ok h6
  obtain ⟨hSz, h8⟩ := except_ite_throw_any h7
  obtain ⟨hM, h9⟩ := except_ite_prop_throw_any h8
  have hPB : ∀ {α β : Type} (a : α) (f : α → Except String β), (pure a >>= f) = f a := fun _ _ => rfl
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
        | some y => pure ((nd.outputs[0]!, y) :: fullEnv)
        | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}") =
          .ok ((nd.outputs[0]!, y) :: fullEnv) := by
    intro axes steps hT
    obtain ⟨p, hP, hT1⟩ := except_bind_ok hT
    cases hEv : evalSlice p.1 p.2.1 p.2.2 x with | none => simp only [hEv] at hT1; cases hT1 | some y =>
    rw [hEv] at hT1; cases hT1
    exact ⟨y, rfl, by rw [hP]; simp only [except_bind_ok_eq, hEv]; rfl⟩
  have hStep5 : ∀ (axes : Array Int)
      (hT : (if (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true then do
        let s ← lookupOnnxSliceInt64Param "steps" i64Env nd.inputs[4]!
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
          let s ← lookupOnnxSliceInt64Param "steps" i64Env nd.inputs[4]!
          if s.size != stA.size then throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {stA.size}"
          let steps ← pure s
          let (st', en', sp') ← applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
            (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList
          match evalSlice st' en' sp' x with
          | some y => pure ((nd.outputs[0]!, y) :: fullEnv)
          | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}"
        else do
          let steps ← pure (Array.replicate stA.size (1 : Int))
          let (st', en', sp') ← applyOnnxSliceSpecs x.shape (Array.replicate x.shape.length 0) x.shape.toArray
            (Array.replicate x.shape.length 1) [] axes.toList stA.toList enA.toList steps.toList
          match evalSlice st' en' sp' x with
          | some y => pure ((nd.outputs[0]!, y) :: fullEnv)
          | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}") =
          .ok ((nd.outputs[0]!, y) :: fullEnv) := by
    intro axes hT
    by_cases h5c : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true
    · simp only [h5c, ↓reduceIte] at hT
      obtain ⟨s, hS, hT1⟩ := except_bind_ok hT
      obtain ⟨hSSz, hT2⟩ := except_ite_throw_any hT1
      rw [hPB] at hT2
      obtain ⟨y, hy, hF⟩ := hFinish axes s hT2
      refine ⟨y, hy, ?_⟩
      simp only [h5c, ↓reduceIte]; rw [hS]
      simp only [except_bind_ok_eq, hSSz, Bool.false_eq_true, ↓reduceIte]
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
    obtain ⟨hASz, h11⟩ := except_ite_throw_any h10
    rw [hPB] at h11
    obtain ⟨y, hy, hF⟩ := hStep5 a h11
    refine ⟨y, hy, ?_⟩
    simp only [hOp, hIO, hAt, hNe, hFreshEnv, hFreshI64, Option.isSome_none, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hSub _ _ hX]
    rw [hStA]; simp only [except_bind_ok_eq]
    rw [hEnA]; simp only [except_bind_ok_eq, hSz, hM, Bool.false_eq_true, ↓reduceIte, h4c]
    rw [hA]; simp only [except_bind_ok_eq, hASz, Bool.false_eq_true, ↓reduceIte]
    rw [hPB]; exact hF
  · have h4cF := Bool.eq_false_iff.mpr h4c
    simp only [h4cF, Bool.false_eq_true, ↓reduceIte] at h9
    rw [hPB] at h9
    obtain ⟨y, hy, hF⟩ := hStep5 ((List.range stA.size).map Int.ofNat).toArray h9
    refine ⟨y, hy, ?_⟩
    simp only [hOp, hIO, hAt, hNe, hFreshEnv, hFreshI64, Option.isSome_none, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hSub _ _ hX]
    rw [hStA]; simp only [except_bind_ok_eq]
    rw [hEnA]; simp only [except_bind_ok_eq, hSz, hM, Bool.false_eq_true, ↓reduceIte, h4cF]
    rw [hPB]; exact hF

private theorem evalOnnxPow_foldable_lift
    {opset : Int} {stLocal evalSt stLocal' : OnnxEvalState} {nd : OnnxNode}
    (hSub : ∀ nm tv, onnxValEnvLookup stLocal.env nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hPow : evalOnnxPow opset stLocal nd = .ok stLocal') :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
      evalOnnxPow opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
  dsimp -zetaHave only [evalOnnxPow] at hPow
  obtain ⟨hOp7, hP1⟩ := except_ite_prop_throw_any hPow
  obtain ⟨hIO, hP2⟩ := except_ite_throw_any hP1
  obtain ⟨hAt, hP3⟩ := except_ite_throw_any hP2
  cases hX : onnxValEnvLookup stLocal.env nd.inputs[0]! with | none => simp only [hX] at hP3; cases hP3 | some x =>
  simp only [hX] at hP3
  cases hY : onnxValEnvLookup stLocal.env nd.inputs[1]! with | none => simp only [hY] at hP3; cases hP3 | some expTv =>
  simp only [hY] at hP3
  split at hP3
  · rename_i hProd1
    obtain ⟨hBc, hP4⟩ := except_ite_throw_any hP3
    have hGoal : ∀ z, stLocal' = { stLocal with env := (nd.outputs[0]!, z) :: stLocal.env } →
        (if (expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩ == 0x4000) = true then do
            let z ← evalOnnxCoreUnaryTensor "Pow" .square x
            pure { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env }
          else if (expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩ == 0x3c00) = true then
            pure { evalSt with env := (nd.outputs[0]!, x) :: evalSt.env }
          else if (expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩ == 0x3800) = true then do
            let z ← evalOnnxCoreLutTensor "Pow" (.lut .sqrt) x
            pure { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env }
          else if (expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩ == 0xb800) = true then do
            let z ← evalOnnxCoreLutTensor "Pow" (.lut .rsqrt) x
            pure { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env }
          else if (expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩ == 0xbc00) = true then do
            let z ← evalOnnxCoreLutTensor "Pow" (.lut .inverse) x
            pure { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env }
          else if (expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩ == 0x4200) = true then do
            let sq ← evalOnnxCoreUnaryTensor "Pow" .square x
            let z ← evalOnnxCoreBinaryTensor "Pow" .mul sq x
            pure { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env }
          else throw s!"evalOnnxNode: Pow unsupported FP16 exponent word {expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩}") =
        .ok { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env } →
        ∃ y : TensorVal UInt16,
          onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
          evalOnnxPow opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
      intro z hSt hG; subst hSt
      refine ⟨z, onnxValEnvLookup_cons_self _ _ _, ?_⟩
      dsimp -zetaHave only [evalOnnxPow]
      simp only [hOp7, hIO, hAt, hSub _ _ hX, hSub _ _ hY, hProd1, ↓reduceDIte, hBc,
        Bool.false_eq_true, ↓reduceIte]
      exact hG
    split at hP4
    · rename_i h1; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
      exact hGoal z rfl (by simp only [h1, ↓reduceIte, bind, Except.bind, hZ]; rfl)
    · rename_i h1; split at hP4
      · rename_i h2; cases hP4
        exact hGoal x rfl (by simp only [h1, h2, ↓reduceIte]; rfl)
      · rename_i h2; split at hP4
        · rename_i h3; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
          exact hGoal z rfl (by simp only [h1, h2, h3, ↓reduceIte, bind, Except.bind, hZ]; rfl)
        · rename_i h3; split at hP4
          · rename_i h4; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
            exact hGoal z rfl (by simp only [h1, h2, h3, h4, ↓reduceIte, bind, Except.bind, hZ]; rfl)
          · rename_i h4; split at hP4
            · rename_i h5; obtain ⟨z, hZ, hP⟩ := except_bind_ok hP4; cases hP
              exact hGoal z rfl (by simp only [h1, h2, h3, h4, h5, ↓reduceIte, bind, Except.bind, hZ]; rfl)
            · rename_i h5; split at hP4
              · rename_i h6
                obtain ⟨sq, hSq, hP5⟩ := except_bind_ok hP4
                obtain ⟨z, hMul, hP6⟩ := except_bind_ok hP5; cases hP6
                exact hGoal z rfl (by simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, bind, Except.bind, hSq, hMul]; rfl)
              · cases hP4
  · cases hP3

private theorem evalOnnxExpand_foldable_lift
    {opset : Int} {stLocal evalSt stLocal' : OnnxEvalState} {nd : OnnxNode}
    (hI64Eq : stLocal.int64Inits = evalSt.int64Inits)
    (hNotI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup stLocal.int64Inits nd.inputs[0]!).isSome) = false)
    (hSub : ∀ nm tv, onnxValEnvLookup stLocal.env nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hExp : evalOnnxExpand opset stLocal nd = .ok stLocal') :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
      evalOnnxExpand opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
  dsimp -zetaHave only [evalOnnxExpand] at hExp
  obtain ⟨hOp8, hE1⟩ := except_ite_prop_throw_any hExp
  obtain ⟨hIO, hE2⟩ := except_ite_throw_any hE1
  obtain ⟨hAt, hE3⟩ := except_ite_throw_any hE2
  cases hSp : onnxInt64EnvLookup stLocal.int64Inits nd.inputs[1]! with | none => simp only [hSp] at hE3; cases hE3 | some sp =>
  simp only [hSp] at hE3
  obtain ⟨h1D, hE4⟩ := except_ite_throw_any hE3
  have hIn1 : nd.inputs.size ≥ 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
  have hNotI640 : onnxInt64EnvLookup stLocal.int64Inits nd.inputs[0]! = none := by
    simp only [hIn1, decide_true, Bool.true_and, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hNotI64
    exact hNotI64
  simp only [hNotI640] at hE4
  cases hX : onnxValEnvLookup stLocal.env nd.inputs[0]! with | none => simp only [hX] at hE4; cases hE4 | some x =>
  simp only [hX] at hE4
  cases hTgt : parseStaticInitDims sp.values.toList with
  | error _ => simp only [hTgt, bind, Except.bind] at hE4; cases hE4
  | ok tgt =>
  simp only [hTgt] at hE4
  obtain ⟨_, hEqT, hE4⟩ := except_bind_ok hE4; cases hEqT
  cases hBc : onnxBroadcastShape? x.shape tgt with | none => simp only [hBc] at hE4; cases hE4 | some outSh =>
  simp only [hBc] at hE4
  obtain ⟨hNeO, hE5⟩ := except_ite_throw_any hE4
  split at hE5
  · rename_i hPos; cases hE5
    have hSpE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some sp := hI64Eq ▸ hSp
    have hNotI640E : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = none := hI64Eq ▸ hNotI640
    let y : TensorVal UInt16 := {
      shape := outSh
      data := fun outIdx =>
        let fIdx := flatIndex x.shape (broadcastInCoords x.shape outSh.length (unflatten outSh outIdx.val))
        if hlt : fIdx < shapeProd x.shape then x.data ⟨fIdx, hlt⟩ else x.data ⟨0, hPos⟩
    }
    refine ⟨y, onnxValEnvLookup_cons_self _ _ _, ?_⟩
    dsimp -zetaHave only [evalOnnxExpand]
    simp only [bind, Except.bind, pure, Except.pure, hOp8, hIO, hAt, hSpE, h1D, hNotI640E,
      hSub _ _ hX, hTgt, hBc, hNeO, hPos, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rfl
  · cases hE5

private theorem evalOnnxConcat_foldable_lift
    {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e1 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hC : evalOnnxConcat localEnv nd = .ok e1) :
    ∃ y, e1 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxConcat fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxConcat] at hC
  obtain ⟨hIO, hC1⟩ := except_ite_throw_any hC
  obtain ⟨ax, hAx, hC2⟩ := except_bind_ok hC1
  obtain ⟨hNe, hC3⟩ := except_ite_throw_any hC2
  obtain ⟨_, hC4⟩ := except_ite_throw_any hC3
  obtain ⟨ts, hTs, hC5⟩ := except_bind_ok hC4
  cases ts with
  | nil => cases hC5
  | cons t0 rest =>
    dsimp -zetaHave only at hC5
    obtain ⟨hRk, hC6⟩ := except_ite_throw_any hC5
    obtain ⟨hBnd, hC7⟩ := except_ite_throw_any hC6
    cases hEv : evalConcat (if ax < 0 then ax + (t0.shape.length : Int) else ax).toNat (t0 :: rest) with
    | none => simp only [hEv] at hC7; cases hC7
    | some y =>
      simp only [hEv] at hC7; cases hC7
      have hTsFull : lookupOnnxInputs "Concat" fullEnv nd.inputs.toList = .ok (t0 :: rest) := by
        suffices ∀ (l : List String) (rs : List (TensorVal UInt16)),
            lookupOnnxInputs "Concat" localEnv l = .ok rs →
            lookupOnnxInputs "Concat" fullEnv l = .ok rs from this _ _ hTs
        intro l; induction l with
        | nil => intro rs h; exact h
        | cons a r ih =>
          intro rs h; dsimp only [lookupOnnxInputs] at h ⊢
          cases hA : onnxValEnvLookup localEnv a with | none => simp only [hA] at h; cases h | some v =>
          simp only [hA] at h; obtain ⟨tl, hTl, hP⟩ := except_bind_ok h; cases hP
          simp only [hSub _ _ hA, ih tl hTl, except_bind_ok_eq]; rfl
      refine ⟨y, rfl, ?_⟩
      dsimp -zetaHave only [evalOnnxConcat]
      simp only [bind, Except.bind, pure, Except.pure, hIO, hAx, hNe, hFresh, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, hTsFull, hRk, hBnd, hEv]

private theorem evalOnnxSigmoid_foldable_lift
    {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e2 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hS : evalOnnxSigmoid localEnv nd = .ok e2) :
    ∃ y, e2 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxSigmoid fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxSigmoid] at hS
  obtain ⟨hIO, hS1⟩ := except_ite_throw_any hS
  obtain ⟨hAt, hS2⟩ := except_ite_throw_any hS1
  obtain ⟨hNe, hS3⟩ := except_ite_throw_any hS2
  obtain ⟨_, hS4⟩ := except_ite_throw_any hS3
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hS4; cases hS4 | some x =>
  simp only [hX] at hS4
  obtain ⟨validAct, hVA, hS5⟩ := except_bind_ok hS4
  cases hVA
  cases hRk : validateOnnxActShape "Sigmoid" x.shape with
  | ok u =>
    simp only [hRk] at hS5
    cases hEv : evalCoreLutVal (.lut .sigmoid) x { shape := x.shape.toArray } with
    | none => simp only [hEv] at hS5; cases hS5
    | some ys =>
      cases ys with
      | nil => rw [hEv] at hS5; cases hS5
      | cons y rest =>
        cases rest with
        | cons _ _ => rw [hEv] at hS5; cases hS5
        | nil =>
          rw [hEv] at hS5; cases hS5
          refine ⟨y, rfl, ?_⟩
          dsimp -zetaHave only [evalOnnxSigmoid]
          simp only [bind, Except.bind, pure, Except.pure, hIO, hAt, hNe,
            hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hRk, hEv]
  | error e =>
    simp only [hRk] at hS5
    obtain ⟨y, hEv, hP3⟩ := except_bind_ok hS5; cases hP3
    refine ⟨y, rfl, ?_⟩
    dsimp -zetaHave only [evalOnnxSigmoid]
    simp only [bind, Except.bind, pure, Except.pure, hIO, hAt, hNe,
      hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hRk, hEv]

private theorem evalOnnxGatherAct_foldable_lift
    {stLocal evalSt stLocal' : OnnxEvalState} {nd : OnnxNode} {idxSpec : OnnxInt64InitSpec}
    (hI64Eq : stLocal.int64Inits = evalSt.int64Inits)
    (hIn2 : nd.inputs.size = 2) (hOut1 : nd.outputs.size = 1)
    (hNotI640 : (onnxInt64EnvLookup stLocal.int64Inits nd.inputs[0]!).isSome = false)
    (hIdx : onnxInt64EnvLookup stLocal.int64Inits nd.inputs[1]! = some idxSpec)
    (hLe1 : idxSpec.shape.length ≤ 1)
    (hSub : ∀ nm tv, onnxValEnvLookup stLocal.env nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hG : evalOnnxGatherExtended stLocal nd = .ok stLocal') :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
      evalOnnxGatherExtended evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
  have hNotI640E : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false := hI64Eq ▸ hNotI640
  have hIdxE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some idxSpec := hI64Eq ▸ hIdx
  dsimp -zetaHave only [evalOnnxGatherExtended] at hG
  simp only [hIn2, hOut1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hNotI640, hIdx, hLe1] at hG
  dsimp -zetaHave only [evalOnnxGatherAct] at hG
  obtain ⟨hIO, hG1⟩ := except_ite_throw_any hG
  obtain ⟨ax, hAx, hG2⟩ := except_bind_ok hG1
  cases hX : onnxValEnvLookup stLocal.env nd.inputs[0]! with | none => simp only [hX] at hG2; cases hG2 | some x =>
  simp only [hX, hIdx] at hG2
  obtain ⟨hL1, hG3⟩ := except_ite_prop_throw_any hG2
  obtain ⟨hRk, hG4⟩ := except_ite_throw_any hG3
  obtain ⟨hBnd, hG5⟩ := except_ite_throw_any hG4
  obtain ⟨nIdx, hNIdx, hG6⟩ := except_bind_ok hG5
  obtain ⟨hPosO, hG7⟩ := except_ite_throw_any hG6
  split at hG7
  · rename_i hPosIn; cases hG7
    refine ⟨_, onnxValEnvLookup_cons_self _ _ _, ?_⟩
    dsimp -zetaHave only [evalOnnxGatherExtended, evalOnnxGatherAct]
    simp only [bind, Except.bind, pure, Except.pure, hIO, hNotI640E, hIdxE, hLe1, hAx, hSub _ _ hX,
      hL1, hRk, hBnd, hNIdx, hPosO, hPosIn, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  · cases hG7

private theorem evalOnnxTranspose_foldable_lift
    {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e2 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hTr : evalOnnxTranspose localEnv nd = .ok e2) :
    ∃ y, e2 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxTranspose fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxTranspose] at hTr ⊢
  obtain ⟨hIO, hT1⟩ := except_ite_throw_any hTr
  obtain ⟨pm?, hPm?, hT2⟩ := except_bind_ok hT1
  obtain ⟨hNe, hT3⟩ := except_ite_throw_any hT2
  obtain ⟨_, hT4⟩ := except_ite_throw_any hT3
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hT4; cases hT4 | some x =>
  simp only [hX] at hT4
  obtain ⟨pm, hPm, hT5⟩ := except_bind_ok hT4
  cases hEv : evalTranspose pm x with | none => simp only [hEv] at hT5; cases hT5 | some y =>
  rw [hEv] at hT5; cases hT5
  exact ⟨y, rfl, by
    simp only [bind, Except.bind, pure, Except.pure, hIO, hPm?, hNe,
      hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hPm, hEv]⟩

private theorem evalOnnxSqrt_foldable_lift
    {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e2 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hS : evalOnnxSqrt localEnv nd = .ok e2) :
    ∃ y, e2 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxSqrt fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxSqrt] at hS ⊢
  obtain ⟨hIO, hS1⟩ := except_ite_throw_any hS
  obtain ⟨hAt, hS2⟩ := except_ite_throw_any hS1
  obtain ⟨hNe, hS3⟩ := except_ite_throw_any hS2
  obtain ⟨_, hS4⟩ := except_ite_throw_any hS3
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hS4; cases hS4 | some x =>
  simp only [hX] at hS4
  obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
  exact ⟨y, rfl, by
    simp only [bind, Except.bind, pure, Except.pure, hIO, hAt, hNe,
      hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hEv]⟩

private theorem evalOnnxReciprocal_foldable_lift
    {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e2 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hS : evalOnnxReciprocal localEnv nd = .ok e2) :
    ∃ y, e2 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxReciprocal fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxReciprocal] at hS ⊢
  obtain ⟨hIO, hS1⟩ := except_ite_throw_any hS
  obtain ⟨hAt, hS2⟩ := except_ite_throw_any hS1
  obtain ⟨hNe, hS3⟩ := except_ite_throw_any hS2
  obtain ⟨_, hS4⟩ := except_ite_throw_any hS3
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hS4; cases hS4 | some x =>
  simp only [hX] at hS4
  obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
  exact ⟨y, rfl, by
    simp only [bind, Except.bind, pure, Except.pure, hIO, hAt, hNe,
      hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hEv]⟩

private theorem evalOnnxNeg_foldable_lift
    {opset : Int} {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e2 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hS : evalOnnxNeg opset localEnv nd = .ok e2) :
    ∃ y, e2 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxNeg opset fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxNeg] at hS ⊢
  obtain ⟨hOp6, hS0⟩ := except_ite_prop_throw_any hS
  obtain ⟨hIO, hS1⟩ := except_ite_throw_any hS0
  obtain ⟨hAt, hS2⟩ := except_ite_throw_any hS1
  obtain ⟨hNe, hS3⟩ := except_ite_throw_any hS2
  obtain ⟨_, hS4⟩ := except_ite_throw_any hS3
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hS4; cases hS4 | some x =>
  simp only [hX] at hS4
  obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
  exact ⟨y, rfl, by
    simp only [bind, Except.bind, pure, Except.pure, hOp6, hIO, hAt, hNe,
      hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hEv]⟩

private theorem evalOnnxTanh_foldable_lift
    {opset : Int} {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e2 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hS : evalOnnxTanh opset localEnv nd = .ok e2) :
    ∃ y, e2 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxTanh opset fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxTanh] at hS ⊢
  obtain ⟨hOp6, hS0⟩ := except_ite_prop_throw_any hS
  obtain ⟨hIO, hS1⟩ := except_ite_throw_any hS0
  obtain ⟨hAt, hS2⟩ := except_ite_throw_any hS1
  obtain ⟨hNe, hS3⟩ := except_ite_throw_any hS2
  obtain ⟨_, hS4⟩ := except_ite_throw_any hS3
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hS4; cases hS4 | some x =>
  simp only [hX] at hS4
  obtain ⟨y, hEv, hP3⟩ := except_bind_ok hS4; cases hP3
  exact ⟨y, rfl, by
    simp only [bind, Except.bind, pure, Except.pure, hOp6, hIO, hAt, hNe,
      hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hEv]⟩

private theorem evalOnnxGelu_foldable_lift
    {opset : Int} {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e2 : OnnxValEnv}
    (hFresh : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hS : evalOnnxGelu opset localEnv nd = .ok e2) :
    ∃ y, e2 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxGelu opset fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxGelu] at hS ⊢
  obtain ⟨hOp20, hS0⟩ := except_ite_prop_throw_any hS
  obtain ⟨hIO, hS1⟩ := except_ite_throw_any hS0
  obtain ⟨_, hAt, hS2⟩ := except_bind_ok hS1
  obtain ⟨hNe, hS3⟩ := except_ite_throw_any hS2
  obtain ⟨_, hS4⟩ := except_ite_throw_any hS3
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hS4; cases hS4 | some x =>
  simp only [hX] at hS4
  obtain ⟨y, hEv, hP3⟩ := except_map_ok hS4; subst hP3
  exact ⟨y, rfl, by
    simp only [bind, Except.bind, pure, Except.pure, hOp20, hIO, hAt, hNe,
      hFresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hEv]⟩

private theorem evalOnnxErf_foldable_lift
    {opset : Int} {stLocal evalSt stLocal' : OnnxEvalState} {nd : OnnxNode}
    (hSub : ∀ nm tv, onnxValEnvLookup stLocal.env nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hE : evalOnnxErf opset stLocal nd = .ok stLocal') :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
      evalOnnxErf opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
  dsimp -zetaHave only [evalOnnxErf] at hE ⊢
  obtain ⟨hOp9, hE1⟩ := except_ite_prop_throw_any hE
  obtain ⟨hIO, hE2⟩ := except_ite_throw_any hE1
  obtain ⟨hAt, hE3⟩ := except_ite_throw_any hE2
  cases hX : onnxValEnvLookup stLocal.env nd.inputs[0]! with | none => simp only [hX] at hE3; cases hE3 | some x =>
  simp only [hX] at hE3
  obtain ⟨y, hEv, hP⟩ := except_bind_ok hE3; cases hP
  exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by
    simp only [bind, Except.bind, pure, Except.pure, hOp9, hIO, hAt,
      Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hEv]⟩

private theorem evalOnnxReshape_foldable_lift
    {opset : Int} {i64Env : OnnxInt64InitMap} {localEnv fullEnv : OnnxValEnv} {nd : OnnxNode} {e1 : OnnxValEnv}
    (hFreshEnv : onnxValEnvLookup fullEnv nd.outputs[0]! = none)
    (hFreshI64 : onnxInt64EnvLookup i64Env nd.outputs[0]! = none)
    (hSub : ∀ nm tv, onnxValEnvLookup localEnv nm = some tv → onnxValEnvLookup fullEnv nm = some tv)
    (hR : evalOnnxReshape opset i64Env localEnv nd = .ok e1) :
    ∃ y, e1 = (nd.outputs[0]!, y) :: localEnv ∧
      evalOnnxReshape opset i64Env fullEnv nd = .ok ((nd.outputs[0]!, y) :: fullEnv) := by
  dsimp -zetaHave only [evalOnnxReshape] at hR ⊢
  obtain ⟨hOp5, hR1⟩ := except_ite_prop_throw_any hR
  obtain ⟨hIO, hR2⟩ := except_ite_throw_any hR1
  obtain ⟨az, hAz, hR3⟩ := except_bind_ok hR2
  obtain ⟨hNe, hR4⟩ := except_ite_throw_any hR3
  obtain ⟨_, hR5⟩ := except_ite_throw_any hR4
  cases hX : onnxValEnvLookup localEnv nd.inputs[0]! with | none => simp only [hX] at hR5; cases hR5 | some x =>
  simp only [hX] at hR5
  cases hS : onnxInt64EnvLookup i64Env nd.inputs[1]! with | none => simp only [hS] at hR5; cases hR5 | some sp =>
  simp only [hS] at hR5
  obtain ⟨h1D, hR6⟩ := except_ite_throw_any hR5
  obtain ⟨oSh, hOSh, hR7⟩ := except_bind_ok hR6
  cases hEv : evalReshape oSh.toArray x with | none => simp only [hEv] at hR7; cases hR7 | some y =>
  simp only [hEv] at hR7; cases hR7
  exact ⟨y, rfl, by
    simp only [bind, Except.bind, pure, Except.pure, hOp5, hIO, hAz, hNe, hFreshEnv, hFreshI64,
      Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hSub _ _ hX, hS, h1D, hOSh, hEv]⟩

private theorem evalOnnxUnsqueezeExt_foldable_lift
    {opset : Int} {stLocal evalSt stLocal' : OnnxEvalState} {nd : OnnxNode}
    (hI64Eq : stLocal.int64Inits = evalSt.int64Inits)
    (hSub : ∀ nm tv, onnxValEnvLookup stLocal.env nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hU : evalOnnxUnsqueezeExtended opset stLocal nd = .ok stLocal') :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
      evalOnnxUnsqueezeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
  dsimp -zetaHave only [evalOnnxUnsqueezeExtended] at hU ⊢
  obtain ⟨ax, hAx, hU1⟩ := except_bind_ok hU
  obtain ⟨hNe, hU2⟩ := except_ite_throw_any hU1
  cases hX : onnxValEnvLookup stLocal.env nd.inputs[0]! with | none => simp only [hX] at hU2; cases hU2 | some x =>
  simp only [hX] at hU2
  obtain ⟨sa, hSa, hU3⟩ := except_bind_ok hU2
  cases hEv : evalReshape (insertUnitAxesAux 0 sa (x.shape.length + ax.size) x.shape).toArray x with
  | none => simp only [hEv] at hU3; cases hU3
  | some y =>
    rw [hEv] at hU3; cases hU3
    have hAxE : extractOnnxUnsqueezeAxes opset evalSt.int64Inits nd = .ok ax := hI64Eq ▸ hAx
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by
      simp only [bind, Except.bind, pure, Except.pure, hAxE, hNe, Bool.false_eq_true, ↓reduceIte,
        hSub _ _ hX, hSa, hEv]⟩

private theorem evalOnnxSqueezeExt_foldable_lift
    {opset : Int} {stLocal evalSt stLocal' : OnnxEvalState} {nd : OnnxNode}
    (hI64Eq : stLocal.int64Inits = evalSt.int64Inits)
    (hSub : ∀ nm tv, onnxValEnvLookup stLocal.env nm = some tv → onnxValEnvLookup evalSt.env nm = some tv)
    (hSq : evalOnnxSqueezeExtended opset stLocal nd = .ok stLocal') :
    ∃ y : TensorVal UInt16,
      onnxValEnvLookup stLocal'.env nd.outputs[0]! = some y ∧
      evalOnnxSqueezeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
  dsimp -zetaHave only [evalOnnxSqueezeExtended] at hSq ⊢
  obtain ⟨ax?, hAx, hS1⟩ := except_bind_ok hSq
  cases hX : onnxValEnvLookup stLocal.env nd.inputs[0]! with | none => simp only [hX] at hS1; cases hS1 | some x =>
  simp only [hX] at hS1
  have hAxE : extractOnnxSqueezeAxes opset evalSt.int64Inits nd = .ok ax? := hI64Eq ▸ hAx
  cases ax? with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure] at hS1
    cases hEv : evalReshape (x.shape.filter (· != 1)).toArray x with | none => simp only [hEv] at hS1; cases hS1 | some y =>
    rw [hEv] at hS1; cases hS1
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by
      simp only [bind, Except.bind, pure, Except.pure, hAxE, hSub _ _ hX, hEv]⟩
  | some axesVals =>
    dsimp -zetaHave only at hS1
    obtain ⟨hEmp, hS2⟩ := except_ite_throw_any hS1
    obtain ⟨sa, hSa, hS3⟩ := except_bind_ok hS2
    obtain ⟨hUnit, hS4⟩ := except_ite_throw_any hS3
    simp only [bind, Except.bind, pure, Except.pure] at hS4
    cases hEv : evalReshape (dropAxesFromShapeAux 0 sa x.shape).toArray x with | none => simp only [hEv] at hS4; cases hS4 | some y =>
    rw [hEv] at hS4; cases hS4
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by
      simp only [bind, Except.bind, pure, Except.pure, hAxE, hSub _ _ hX, hEmp, hSa, hUnit,
        Bool.false_eq_true, ↓reduceIte, hEv]⟩

-- ============================================================================
-- 4c. Main foldable lift dispatcher (keeps both `evalOnnxNodeExtended` and
--     `evalOnnxNode` completely folded across the 23-arm `split`!)
-- ============================================================================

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
  have hFreshLocal := evalOnnxNodeExtended_of_ok_fresh hEvalLocal
  have hOut1 : nd.outputs.size = 1 := by
    dsimp -zetaHave only [foldableFp16InputNames?] at hFoldable
    split at hFoldable
    · cases hFoldable
    · rename_i hNe; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hNe)
  have hOutProp := hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; exact List.mem_cons_self)
  have hFreshParts := isNameBoundInState_false_parts hOutProp.2
  have hNotI64E : (nd.inputs.size >= 1 && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  have hDisjOk := checkOutputsDisjoint_of_outProps hOutProps
  dsimp -zetaHave only [foldableFp16InputNames?] at hFoldable
  have hOut1F : (nd.outputs.size != 1) = false := bne_eq_false_iff_eq.mpr hOut1
  simp only [hOut1F, Bool.false_eq_true, ↓reduceIte] at hFoldable
  -- Keep `evalOnnxNodeExtended` FOLDED across the 23-arm split!
  have hExtL := evalOnnxNodeExtended_eqs (opset := opset) (st := st.toEvalState localEnv) hDom hFreshLocal
  have hExtE := evalOnnxNodeExtended_eqs (opset := opset) (st := evalSt) hDom hFreshEval
  rcases nd with ⟨ndIns, ndOuts, ndName, opType, ndDom, ndAttrs⟩
  dsimp -zetaHave only at hDom hOut1 hFreshEval hFreshLocal hFreshParts hNotI64 hNotI64E hDisjOk hFoldable hExtL hExtE ⊢
  split at hFoldable
  · -- Transpose
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    rw [(evalOnnxNode_eqs hDom (evalOnnxNode_disjoint_ok hLeg)).1 rfl] at hLeg
    rw [(evalOnnxNode_eqs hDom hDisjOk).1 rfl]
    obtain ⟨e2, hEv, hP2⟩ := except_bind_ok hLeg; cases hP2
    obtain ⟨y, rfl, hEvF⟩ := evalOnnxTranspose_foldable_lift hFreshParts.1 hSub hEv
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hEvF]⟩
  · -- Sqrt
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    rw [(evalOnnxNode_eqs hDom (evalOnnxNode_disjoint_ok hLeg)).2.1 rfl] at hLeg
    rw [(evalOnnxNode_eqs hDom hDisjOk).2.1 rfl]
    obtain ⟨e2, hEv, hP2⟩ := except_bind_ok hLeg; cases hP2
    obtain ⟨y, rfl, hEvF⟩ := evalOnnxSqrt_foldable_lift hFreshParts.1 hSub hEv
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hEvF]⟩
  · -- Reciprocal
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    rw [(evalOnnxNode_eqs hDom (evalOnnxNode_disjoint_ok hLeg)).2.2.1 rfl] at hLeg
    rw [(evalOnnxNode_eqs hDom hDisjOk).2.2.1 rfl]
    obtain ⟨e2, hEv, hP2⟩ := except_bind_ok hLeg; cases hP2
    obtain ⟨y, rfl, hEvF⟩ := evalOnnxReciprocal_foldable_lift hFreshParts.1 hSub hEv
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hEvF]⟩
  · -- Neg
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    rw [(evalOnnxNode_eqs hDom (evalOnnxNode_disjoint_ok hLeg)).2.2.2.1 rfl] at hLeg
    rw [(evalOnnxNode_eqs hDom hDisjOk).2.2.2.1 rfl]
    obtain ⟨e2, hEv, hP2⟩ := except_bind_ok hLeg; cases hP2
    obtain ⟨y, rfl, hEvF⟩ := evalOnnxNeg_foldable_lift hFreshParts.1 hSub hEv
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hEvF]⟩
  · -- Relu
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    obtain ⟨y, hLu, hLegF⟩ := evalOnnxNode_relu_foldable_lift hDom hDisjOk hFreshParts.1 hSub rfl hLeg
    exact ⟨y, hLu, by simp only [bind, Except.bind, pure, Except.pure, hLegF]⟩
  · -- Sigmoid
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    rw [(evalOnnxNode_eqs hDom (evalOnnxNode_disjoint_ok hLeg)).2.2.2.2.1 rfl] at hLeg
    rw [(evalOnnxNode_eqs hDom hDisjOk).2.2.2.2.1 rfl]
    obtain ⟨e2, hEv, hP2⟩ := except_bind_ok hLeg; cases hP2
    obtain ⟨y, rfl, hEvF⟩ := evalOnnxSigmoid_foldable_lift hFreshParts.1 hSub hEv
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hEvF]⟩
  · -- Tanh
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    rw [(evalOnnxNode_eqs hDom (evalOnnxNode_disjoint_ok hLeg)).2.2.2.2.2.1 rfl] at hLeg
    rw [(evalOnnxNode_eqs hDom hDisjOk).2.2.2.2.2.1 rfl]
    obtain ⟨e2, hEv, hP2⟩ := except_bind_ok hLeg; cases hP2
    obtain ⟨y, rfl, hEvF⟩ := evalOnnxTanh_foldable_lift hFreshParts.1 hSub hEv
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hEvF]⟩
  · -- Gelu
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    rw [(evalOnnxNode_eqs hDom (evalOnnxNode_disjoint_ok hLeg)).2.2.2.2.2.2 rfl] at hLeg
    rw [(evalOnnxNode_eqs hDom hDisjOk).2.2.2.2.2.2 rfl]
    obtain ⟨e2, hEv, hP2⟩ := except_bind_ok hLeg; cases hP2
    obtain ⟨y, rfl, hEvF⟩ := evalOnnxGelu_foldable_lift hFreshParts.1 hSub hEv
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hEvF]⟩
  · -- Erf
    rw [hExtL.2.1 rfl] at hEvalLocal; rw [hExtE.2.1 rfl]
    exact evalOnnxErf_foldable_lift hSub hEvalLocal
  · -- Reshape
    rw [(hExtL.2.2.2.2.2 hNotI64).1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).1 rfl]
    obtain ⟨e1, hR, hP⟩ := except_bind_ok hEvalLocal; cases hP
    dsimp only [LowerState.toEvalState] at hR; rw [hRel.int64InitsEq] at hR
    obtain ⟨y, rfl, hRF⟩ := evalOnnxReshape_foldable_lift hFreshParts.1 hFreshParts.2.1 hSub hR
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hRF]⟩
  · -- Expand
    rw [hExtL.2.2.1 rfl] at hEvalLocal; rw [hExtE.2.2.1 rfl]
    exact evalOnnxExpand_foldable_lift (stLocal := st.toEvalState localEnv) hRel.int64InitsEq hNotI64 hSub hEvalLocal
  · -- Unsqueeze
    rw [(hExtL.2.2.2.2.2 hNotI64).2.1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.1 rfl]
    exact evalOnnxUnsqueezeExt_foldable_lift hRel.int64InitsEq hSub hEvalLocal
  · -- Squeeze
    rw [(hExtL.2.2.2.2.2 hNotI64).2.2.1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.2.1 rfl]
    exact evalOnnxSqueezeExt_foldable_lift hRel.int64InitsEq hSub hEvalLocal
  · -- Slice
    rw [(hExtL.2.2.2.2.2 hNotI64).2.2.2.1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.2.2.1 rfl]
    obtain ⟨e1, hSl, hP⟩ := except_bind_ok hEvalLocal; cases hP
    dsimp only [LowerState.toEvalState] at hSl; rw [hRel.int64InitsEq] at hSl
    obtain ⟨y, rfl, hSlF⟩ := evalOnnxSlice_foldable_lift hFreshParts.1 hFreshParts.2.1 hSub hSl
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hSlF]⟩
  · -- Gather (activation)
    by_cases hIn2 : ndIns.size = 2
    · simp only [hIn2, beq_self_eq_true, ↓reduceIte] at hFoldable
      cases hIdx : onnxInt64EnvLookup st.int64Inits ndIns[1]! with
      | none => simp only [hIdx] at hFoldable; cases hFoldable
      | some idxSpec =>
        simp only [hIdx] at hFoldable
        by_cases hLe1 : idxSpec.shape.length ≤ 1
        · simp only [hLe1, ↓reduceIte] at hFoldable
          have hNotI640 : (onnxInt64EnvLookup st.int64Inits ndIns[0]!).isSome = false := by
            have hG1 : ndIns.size ≥ 1 := by omega
            simp only [hG1, decide_true, Bool.true_and] at hNotI64; exact hNotI64
          rw [hExtL.2.2.2.1 rfl] at hEvalLocal; rw [hExtE.2.2.2.1 rfl]
          exact evalOnnxGatherAct_foldable_lift (stLocal := st.toEvalState localEnv)
            (nd := ⟨ndIns, ndOuts, ndName, "Gather", ndDom, ndAttrs⟩)
            hRel.int64InitsEq hIn2 hOut1 hNotI640 hIdx hLe1 hSub hEvalLocal
        · simp only [hLe1, ↓reduceIte] at hFoldable; cases hFoldable
    · have hIn2F : (ndIns.size == 2) = false := beq_false_of_ne hIn2
      simp only [hIn2F, Bool.false_eq_true, ↓reduceIte] at hFoldable; cases hFoldable
  · -- Add
    rw [(hExtL.2.2.2.2.2 hNotI64).2.2.2.2.2.1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.2.2.2.2.1 rfl]
    obtain ⟨e1, hB, hP⟩ := except_bind_ok hEvalLocal; cases hP
    obtain ⟨y, rfl, hBF⟩ := evalOnnxPeBinary_foldable_lift hFreshParts.1 hSub "Add" .add e1 hB
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hBF]⟩
  · -- Sub
    rw [(hExtL.2.2.2.2.2 hNotI64).2.2.2.2.2.2.1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.2.2.2.2.2.1 rfl]
    obtain ⟨e1, hB, hP⟩ := except_bind_ok hEvalLocal; cases hP
    obtain ⟨y, rfl, hBF⟩ := evalOnnxPeBinary_foldable_lift hFreshParts.1 hSub "Sub" .sub e1 hB
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hBF]⟩
  · -- Mul
    rw [(hExtL.2.2.2.2.2 hNotI64).2.2.2.2.2.2.2.1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.2.2.2.2.2.2.1 rfl]
    obtain ⟨e1, hB, hP⟩ := except_bind_ok hEvalLocal; cases hP
    obtain ⟨y, rfl, hBF⟩ := evalOnnxPeBinary_foldable_lift hFreshParts.1 hSub "Mul" .mul e1 hB
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hBF]⟩
  · -- Div
    rw [(hExtL.2.2.2.2.2 hNotI64).2.2.2.2.2.2.2.2 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.2.2.2.2.2.2.2 rfl]
    obtain ⟨e1, hB, hP⟩ := except_bind_ok hEvalLocal; cases hP
    obtain ⟨y, rfl, hBF⟩ := evalOnnxPeBinary_foldable_lift hFreshParts.1 hSub "Div" .div e1 hB
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hBF]⟩
  · -- Pow
    rw [hExtL.2.2.2.2.1 rfl] at hEvalLocal; rw [hExtE.2.2.2.2.1 rfl]
    exact evalOnnxPow_foldable_lift (stLocal := st.toEvalState localEnv) hSub hEvalLocal
  · -- Clip
    rw [hExtL.1 (by decide)] at hEvalLocal; rw [hExtE.1 (by decide)]
    obtain ⟨⟨e1, i1, d1⟩, hLeg, hP⟩ := except_bind_ok hEvalLocal; cases hP
    obtain ⟨y, hLu, hLegF⟩ := evalOnnxNode_clip_foldable_lift hDom hDisjOk hFreshParts.1 hSub rfl hLeg
    exact ⟨y, hLu, by simp only [bind, Except.bind, pure, Except.pure, hLegF]⟩
  · -- Concat
    rw [(hExtL.2.2.2.2.2 hNotI64).2.2.2.2.1 rfl] at hEvalLocal; rw [(hExtE.2.2.2.2.2 hNotI64E).2.2.2.2.1 rfl]
    obtain ⟨e1, hC, hP⟩ := except_bind_ok hEvalLocal; cases hP
    obtain ⟨y, rfl, hCF⟩ := evalOnnxConcat_foldable_lift hFreshParts.1 hSub hC
    exact ⟨y, onnxValEnvLookup_cons_self _ _ _, by simp only [bind, Except.bind, pure, Except.pure, hCF]⟩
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
  dsimp -zetaHave only [tryFoldFp16Const] at hFold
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
              dsimp -zetaHave only [foldableFp16InputNames?] at hIns
              split at hIns
              · cases hIns
              · rename_i hNe; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hNe)
            have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
              (isNameBoundInState_false_parts (hOutProps _ (by rw [array_toList_singleton hOut1]; exact List.mem_cons_self)).2).1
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
                rw [Array.size_ofFn]; exact h2
              change (if h : i < _ then _ else _) = y'.data ⟨i, h2⟩
              rw [dite_eq_left hLt]
              exact Array.getElem_ofFn hLt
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
              rw [hRel.fp16InitsEq]; exact hEvalFull
            exact lowerOnnxNodeExtResult_zero_nodes hEvalFull' hRel' hNN'
          · cases hFold

end Vane.Proofs.E2E
