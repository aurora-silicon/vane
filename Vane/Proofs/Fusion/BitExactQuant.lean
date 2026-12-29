module

import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.Fp16Helpers
public import Vane.IR.Passes.CoreFuse
public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

public section

namespace Vane.Proofs

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 7b. Quantized/Palettized Bit-Exact Fusion (`coreFp16QuantSem`) & E2E Theorem
-- ============================================================================

@[expose] def isFp16Scalar : CoreQuantScalar → Bool
  | .fp16 _ => true
  | _ => false

theorem eq_liftFp16Tensor_of_all_fp16 {t : TensorVal CoreQuantScalar}
    (h : ∀ i, isFp16Scalar (t.data i) = true) :
    ∃ tF : TensorVal UInt16, t = liftFp16Tensor tF := by
  refine ⟨{ shape := t.shape, data := fun i => match t.data i with | .fp16 u => u | _ => 0x0000 }, ?_⟩
  cases t with | mk sh d =>
  unfold liftFp16Tensor; congr 1; funext i
  specialize h i; dsimp only at h ⊢; cases hd : d i <;> rw [hd] at h <;> first | rfl | cases h

theorem findProducerNode?_of_nodup {Op : Type} {nds : List (IRNode Op)} {nd : IRNode Op} {v : ValueId}
    (hnd : (nds.flatMap IRNode.outputIds).Nodup) (hmem : nd ∈ nds) (hv : v ∈ nd.outputIds) :
    findProducerNode? nds v = some nd := by
  induction nds with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.flatMap_cons] at hnd
    obtain ⟨_, hRestNd, hDisj⟩ := List.nodup_append.mp hnd
    unfold findProducerNode?
    rcases List.mem_cons.mp hmem with rfl | hInRest
    · have hany : nd.outputs.any (fun o => o.1 == v) = true := by
        rw [← Array.any_toList, List.any_eq_true]
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
        exact ⟨o, ho, beq_self_eq_true _⟩
      simp only [hany, ↓reduceIte]
    · have hvNotA : v ∉ a.outputIds := fun hvA => hDisj v hvA v (List.mem_flatMap.mpr ⟨nd, hInRest, hv⟩) rfl
      have hany : a.outputs.any (fun o => o.1 == v) = false := by
        cases h : a.outputs.any (fun o => o.1 == v) with
        | false => rfl
        | true =>
          rw [← Array.any_toList, List.any_eq_true] at h
          obtain ⟨o, ho, heq⟩ := h
          exact absurd (List.mem_map.mpr ⟨o, ho, beq_iff_eq.mp heq⟩) hvNotA
      simp only [hany, Bool.false_eq_true, ↓reduceIte]; exact ih hRestNd hInRest

theorem bindOutputs_mem_or_prev {α : Type} {envP : Env α} {ps : List (ValueId × TensorType)}
    {vs : List (TensorVal α)} {v : ValueId} {qv : TensorVal α}
    (hlen : ps.length = vs.length) (h : bindOutputs envP ps vs v = some qv) :
    (v ∉ ps.map Prod.fst ∧ envP v = some qv) ∨ (v ∈ ps.map Prod.fst ∧ qv ∈ vs) := by
  induction ps generalizing envP vs with
  | nil => cases vs with | nil => exact Or.inl ⟨(fun hm => by cases hm), h⟩ | cons _ _ => cases hlen
  | cons p ps ih =>
    cases vs with
    | nil => cases hlen
    | cons val vs =>
      rcases p with ⟨pId, _⟩
      unfold bindOutputs at h
      rcases ih (Nat.succ.inj hlen) h with ⟨hNot, hSet⟩ | ⟨hIn, hMem⟩
      · by_cases hvp : v = pId
        · subst hvp; simp only [Env.set, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSet
          subst hSet; exact Or.inr ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        · simp only [Env.set, beq_iff_eq, hvp, ↓reduceIte] at hSet
          exact Or.inl ⟨fun hm => (List.mem_cons.mp hm).elim hvp hNot, hSet⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hIn, List.mem_cons_of_mem _ hMem⟩

theorem shapesMatch_len {α : Type} {ps : List (ValueId × TensorType)} {vs : List (TensorVal α)}
    (h : shapesMatch ps vs = true) : ps.length = vs.length := by
  induction ps generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => cases h
  | cons _ ps ih =>
    cases vs with
    | nil => cases h
    | cons _ vs => unfold shapesMatch at h; simp only [Bool.and_eq_true] at h; exact congrArg Nat.succ (ih h.2)

theorem lookupAll_forall_mem {α : Type} {P : TensorVal α → Prop} {env : Env α}
    {ids : List ValueId} {vals : List (TensorVal α)}
    (h : lookupAll env ids = some vals)
    (hP : ∀ id ∈ ids, ∀ t, env id = some t → P t) : ∀ t ∈ vals, P t := by
  induction ids generalizing vals with
  | nil => cases h; intro _ ht; cases ht
  | cons id rest ih =>
    unfold lookupAll at h
    cases h1 : env id with
    | none => rw [h1] at h; cases h
    | some t =>
      cases h2 : lookupAll env rest with
      | none => rw [h1, h2] at h; cases h
      | some ts =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxRest
        · exact hP id (List.mem_cons_self ..) x h1
        · exact ih h2 (fun u hu => hP u (List.mem_cons_of_mem _ hu)) x hxRest

theorem exists_map_liftFp16 :
    ∀ {ts : List (TensorVal CoreQuantScalar)},
      (∀ t ∈ ts, ∃ tF, t = liftFp16Tensor tF) → ∃ tsF : List (TensorVal UInt16), ts = tsF.map liftFp16Tensor
  | [], _ => ⟨[], rfl⟩
  | t :: rest, h => by
    obtain ⟨tF, rfl⟩ := h t (List.mem_cons_self ..)
    obtain ⟨restF, rfl⟩ := exists_map_liftFp16 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨tF :: restF, rfl⟩

theorem evalNodes_take_succ_elim {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} {env envNext : Env α} {k : Nat} (hkLt : k < g.nodes.size)
    (hev : evalNodes sem env (g.nodes.toList.take (k + 1)) = some envNext) :
    ∃ envPre ins outs,
      evalNodes sem env (g.nodes.toList.take k) = some envPre ∧
      lookupAll envPre (g.nodes[k]'hkLt).inputs.toList = some ins ∧
      sem.evalOp (g.nodes[k]'hkLt).op ins ((g.nodes[k]'hkLt).outputs.toList.map Prod.snd) = some outs ∧
      shapesMatch (g.nodes[k]'hkLt).outputs.toList outs = true ∧
      envNext = bindOutputs envPre (g.nodes[k]'hkLt).outputs.toList outs := by
  have htake : g.nodes.toList.take (k + 1) = g.nodes.toList.take k ++ [g.nodes[k]'hkLt] := by
    rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hkLt)]; rfl
  rw [htake, evalNodes_append] at hev
  cases hevPre : evalNodes sem env (g.nodes.toList.take k) with
  | none => rw [hevPre] at hev; cases hev
  | some envPre =>
    simp only [hevPre, evalNodes] at hev
    cases hevK : evalNode sem envPre (g.nodes[k]'hkLt) with
    | none => rw [hevK] at hev; cases hev
    | some envAfter =>
      simp only [hevK, Option.some.injEq] at hev; subst hev
      obtain ⟨ins, outs, hlu, hop, hsm, hEq⟩ := evalNode_elim hevK
      exact ⟨envPre, ins, outs, rfl, hlu, hop, hsm, hEq⟩

theorem mem_allDefinedIdsBefore_prev {Op : Type} {g : SSAGraph Op} {k : Nat}
    (hkLt : k < g.nodes.size) {v : ValueId}
    (hvDef : v ∈ g.allDefinedIdsBefore (k + 1))
    (hNotOut : v ∉ (g.nodes[k]'hkLt).outputs.toList.map Prod.fst) :
    v ∈ g.allDefinedIdsBefore k := by
  have htake : g.nodes.toList.take (k + 1) = g.nodes.toList.take k ++ [g.nodes[k]'hkLt] := by
    rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hkLt)]; rfl
  unfold SSAGraph.allDefinedIdsBefore at hvDef ⊢
  rw [htake, List.flatMap_append, List.flatMap_singleton] at hvDef
  rcases List.mem_append.mp hvDef with hIn | hNds
  · exact List.mem_append_left _ hIn
  · rcases List.mem_append.mp hNds with hPrev | hCur
    · exact List.mem_append_right _ hPrev
    · exact absurd hCur hNotOut

theorem findProducerNode?_at_k {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k : Nat} (hkLt : k < g.nodes.size) {v : ValueId}
    (hIsOut : v ∈ (g.nodes[k]'hkLt).outputs.toList.map Prod.fst) :
    findProducerNode? g.nodes.toList v = some (g.nodes[k]'hkLt) :=
  findProducerNode?_of_nodup (List.nodup_append.mp hwf.uniqueIds).2.1
    (List.getElem_mem (l := g.nodes.toList) (by rw [Array.length_toList]; exact hkLt)) hIsOut

theorem coreFp16Quant_fallback_fp16 {op : CoreOp} {ins outs : List (TensorVal CoreQuantScalar)}
    {outTys : List TensorType} {qv : TensorVal CoreQuantScalar}
    (hMem : qv ∈ outs)
    (h : (match unliftFp16Tensors? ins with
          | some insF => (coreFp16EvalCompute op insF outTys).map (·.map liftFp16Tensor)
          | none => none) = some outs) :
    ∃ tF : TensorVal UInt16, qv = liftFp16Tensor tF := by
  cases hUnl : unliftFp16Tensors? ins with
  | none => rw [hUnl] at h; cases h
  | some insF =>
    simp only [hUnl, Option.map_eq_some_iff] at h
    rcases h with ⟨outsF, _, rfl⟩
    obtain ⟨tF, _, rfl⟩ := List.mem_map.mp hMem
    exact ⟨tF, rfl⟩

theorem coreFp16Quant_unary_fp16 {op : CoreOp} {ins outs : List (TensorVal CoreQuantScalar)}
    {outTys : List TensorType} {qv : TensorVal CoreQuantScalar}
    {f : TensorVal CoreQuantScalar → Option (TensorVal CoreQuantScalar)}
    {fF : TensorVal UInt16 → Option (TensorVal UInt16)}
    (hMem : qv ∈ outs) (hIns : ∀ t ∈ ins, ∃ tF, t = liftFp16Tensor tF)
    (hLift : ∀ tF, f (liftFp16Tensor tF) = (fF tF).map liftFp16Tensor)
    (h1 : ∀ t ty, coreFp16QuantSem.evalOp op [t] [ty] = (f t).map (fun r => [r]))
    (hFb : ∀ is ots, (∀ t ty, is = [t] → ots = [ty] → False) →
      coreFp16QuantSem.evalOp op is ots = match unliftFp16Tensors? is with
        | some insF => (coreFp16EvalCompute op insF ots).map (·.map liftFp16Tensor) | none => none)
    (h : coreFp16QuantSem.evalOp op ins outTys = some outs) :
    ∃ tF : TensorVal UInt16, qv = liftFp16Tensor tF := by
  rcases ins with _ | ⟨t, _ | ⟨t2, rest2⟩⟩
  · rw [hFb _ _ (fun _ _ h0 _ => by cases h0)] at h
    exact coreFp16Quant_fallback_fp16 (op := op) (ins := []) (outTys := outTys) hMem h
  · rcases outTys with _ | ⟨ty, _ | ⟨ty2, restTy2⟩⟩
    · rw [hFb _ _ (fun _ _ _ h0 => by cases h0)] at h
      exact coreFp16Quant_fallback_fp16 (op := op) (ins := [t]) (outTys := []) hMem h
    · rw [h1] at h; obtain ⟨out, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨tF, rfl⟩ := hIns t (List.mem_cons_self ..); rw [hLift] at hf
      obtain ⟨outF, _, rfl⟩ := Option.map_eq_some_iff.mp hf
      rcases List.mem_singleton.mp hMem with rfl; exact ⟨outF, rfl⟩
    · rw [hFb _ _ (fun _ _ _ h0 => by injection h0 with _ h1; cases h1)] at h
      exact coreFp16Quant_fallback_fp16 (op := op) (ins := [t]) (outTys := ty :: ty2 :: restTy2) hMem h
  · rw [hFb _ _ (fun _ _ h0 _ => by injection h0 with _ h1; cases h1)] at h
    exact coreFp16Quant_fallback_fp16 (op := op) (ins := t :: t2 :: rest2) (outTys := outTys) hMem h

theorem evalCoreConvQuantVal_all_fp16 {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat}
    {act : ConvActivation} {xF : TensorVal UInt16} {w : TensorVal CoreQuantScalar}
    {b? : Option (TensorVal UInt16)} {outTy : TensorType} {outs : List (TensorVal CoreQuantScalar)}
    {qv : TensorVal CoreQuantScalar} (hMem : qv ∈ outs)
    (hQ : evalCoreConvQuantVal kh kw sh sw pads groups act xF w b? outTy = some outs) :
    ∃ tF, qv = liftFp16Tensor tF := by
  unfold evalCoreConvQuantVal at hQ
  obtain ⟨_, hQ⟩ := option_ite_none_some hQ
  obtain ⟨inD, outD, _, _, _, _, hQ⟩ := evalCoreConvVal_match7_some hQ
  generalize checkCoreConvGeom? inD outD kh kw 1 1 pads 1 = og at hQ
  rcases og with _ | ⟨_, _, isDw⟩; · cases hQ
  cases isDw with
  | true => cases hQ
  | false =>
    dsimp only at hQ
    obtain ⟨_, hQ⟩ := option_ite_some_none hQ
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hQ
    rcases List.mem_singleton.mp hMem with rfl; exact ⟨_, rfl⟩

theorem evalNodes_nonQuantCarrier_fp16 {g : SSAGraph CoreOp} (hwf : WellFormed g) (env : Env UInt16) :
    ∀ (idx : Nat) (_hidx : idx ≤ g.nodes.size) (envIdx : Env CoreQuantScalar),
      evalNodes coreFp16QuantSem (liftFp16Env env) (g.nodes.toList.take idx) = some envIdx →
      ∀ (v : ValueId) (qv : TensorVal CoreQuantScalar) (fuel : Nat),
        idx + 1 ≤ fuel → v ∈ g.allDefinedIdsBefore idx → envIdx v = some qv →
        isQuantWeightCarrierCore fuel g v = false → ∃ tF16 : TensorVal UInt16, qv = liftFp16Tensor tF16 := by
  intro idx; induction idx with
  | zero =>
    intro _ envIdx hev v qv _ _ _ hEnv _
    simp only [List.take_zero, evalNodes, Option.some.injEq] at hev; subst hev; unfold liftFp16Env at hEnv
    cases h0 : env v with | none => rw [h0] at hEnv; cases hEnv | some tF => simp only [h0, Option.map_some, Option.some.injEq] at hEnv; exact ⟨tF, hEnv.symm⟩
  | succ k ih =>
    intro hkLe envNext hev v qv fuel hFuel hvDef hEnv hNotQ
    have hkLt : k < g.nodes.size := Nat.lt_of_succ_le hkLe
    obtain ⟨envPre, ins, outs, hevPre, hlu, hop, hSm, rfl⟩ := evalNodes_take_succ_elim coreFp16QuantSem hkLt hev
    let nd := g.nodes[k]
    rcases bindOutputs_mem_or_prev (shapesMatch_len hSm) hEnv with ⟨hNotOut, hPre⟩ | ⟨hIsOut, hMemOut⟩
    · exact ih (Nat.le_of_lt hkLt) envPre hevPre v qv fuel (Nat.le_trans (Nat.le_succ _) hFuel) (mem_allDefinedIdsBefore_prev hkLt hvDef hNotOut) hPre hNotQ
    · have hProd : findProducerNode? g.nodes.toList v = some nd := findProducerNode?_at_k hwf hkLt hIsOut
      cases fuel with | zero => exact False.elim (Nat.not_lt_zero _ hFuel) | succ fuel' =>
      unfold isQuantWeightCarrierCore at hNotQ; rw [hProd] at hNotQ
      have hInsFp16 : (nd.inputs.any (isQuantWeightCarrierCore fuel' g) = false) → ∀ t ∈ ins, ∃ tF, t = liftFp16Tensor tF := fun hAny t ht =>
        lookupAll_forall_mem hlu (fun u hu x hx => ih (Nat.le_of_lt hkLt) envPre hevPre u x fuel' (Nat.le_of_succ_le_succ hFuel)
          (hwf.defBeforeUse k hkLt u hu) hx (by cases hq : isQuantWeightCarrierCore fuel' g u with | false => rfl | true =>
            have hT : nd.inputs.any (isQuantWeightCarrierCore fuel' g) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨u, hu, hq⟩
            rw [hT] at hAny; cases hAny)) t ht
      cases hOp : (g.nodes[k]'hkLt).op with
      | const payload =>
        cases payload with
        | quant _ => dsimp only [nd] at hNotQ; rw [hOp] at hNotQ; cases hNotQ
        | f32 _ | fp16 _ => rw [hOp] at hop; exact coreFp16Quant_fallback_fp16 hMemOut hop
      | dequantize _ => dsimp only [nd] at hNotQ; rw [hOp] at hNotQ; cases hNotQ
      | reshape targetShape =>
        simp only [nd, hOp] at hNotQ hop
        exact coreFp16Quant_unary_fp16 (f := evalReshape targetShape) (fF := evalReshape targetShape) hMemOut (hInsFp16 hNotQ) (evalReshape_lift targetShape) (fun _ _ => rfl)
          (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | exact (hne _ _ rfl rfl).elim) hop
      | transpose perm =>
        simp only [nd, hOp] at hNotQ hop
        exact coreFp16Quant_unary_fp16 (f := evalTranspose perm) (fF := evalTranspose perm) hMemOut (hInsFp16 hNotQ) (evalTranspose_lift perm) (fun _ _ => rfl)
          (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | exact (hne _ _ rfl rfl).elim) hop
      | slice b e s =>
        simp only [nd, hOp] at hNotQ hop
        exact coreFp16Quant_unary_fp16 (f := evalSlice b e s) (fF := evalSlice b e s) hMemOut (hInsFp16 hNotQ) (evalSlice_lift b e s) (fun _ _ => rfl)
          (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | exact (hne _ _ rfl rfl).elim) hop
      | concat axis =>
        simp only [nd, hOp] at hNotQ hop; unfold coreFp16QuantSem mkCoreSemantics at hop; dsimp only at hop
        rcases hOT : (g.nodes[k]'hkLt).outputs.toList.map Prod.snd with _ | ⟨_, _ | _⟩ <;> rw [hOT] at hop
        · exact coreFp16Quant_fallback_fp16 hMemOut hop
        · dsimp only at hop; obtain ⟨insF, rfl⟩ := exists_map_liftFp16 (hInsFp16 hNotQ); rw [evalConcat_lift] at hop
          obtain ⟨out, hC, rfl⟩ := Option.map_eq_some_iff.mp hop; obtain ⟨outF, _, rfl⟩ := Option.map_eq_some_iff.mp hC
          rcases List.mem_singleton.mp hMemOut with rfl; exact ⟨outF, rfl⟩
        · exact coreFp16Quant_fallback_fp16 hMemOut hop
      | conv kh kw sh sw pads groups hasBias act =>
        rw [hOp] at hop; unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hop; dsimp only at hop
        rcases hOT : (g.nodes[k]'hkLt).outputs.toList.map Prod.snd with _ | ⟨outTy, _ | _⟩ <;> rw [hOT] at hop
        · exact coreFp16Quant_fallback_fp16 hMemOut hop
        · have hDisp : ∀ {xF : TensorVal UInt16} {w : TensorVal CoreQuantScalar} {b? : Option (TensorVal UInt16)},
              (match unliftFp16Tensor? w with
               | some wF => (evalCoreConvVal kh kw sh sw pads groups act xF wF b? outTy).map (·.map liftFp16Tensor)
               | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF w b? outTy) = some outs → ∃ tF, qv = liftFp16Tensor tF := by
            intro xF w b? hD; cases hw : unliftFp16Tensor? w with
            | some wF => rw [hw] at hD; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hD; obtain ⟨tF, _, rfl⟩ := List.mem_map.mp hMemOut; exact ⟨tF, rfl⟩
            | none => rw [hw] at hD; exact evalCoreConvQuantVal_all_fp16 hMemOut hD
          rcases ins with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> try cases hop
          · dsimp only at hop; cases hasBias with | true => simp only [↓reduceIte] at hop; cases hop | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hop
            cases hx : unliftFp16Tensor? x with | none => rw [hx] at hop; cases hop | some xF => rw [hx] at hop; exact hDisp hop
          · dsimp only at hop; cases hasBias with | false => simp only [Bool.not_false, ↓reduceIte] at hop; cases hop | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hop
            cases hx : unliftFp16Tensor? x with | none => rw [hx] at hop; cases hop | some xF =>
            cases hb : unliftFp16Tensor? b with | none => rw [hx, hb] at hop; cases hop | some bF => rw [hx, hb] at hop; exact hDisp hop
        · exact coreFp16Quant_fallback_fp16 hMemOut hop
      | phaseConv _ _ _ _ _ _ _ _ _ _ _ | elemUnary _ | elemBinary _ | lut _ | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ =>
        rw [hOp] at hop; exact coreFp16Quant_fallback_fp16 hMemOut hop

theorem evalNeConvQuantTensor_act_and_valid {inD outD : Vane.Pe.TensorDims} {kh kw pt pl : Nat}
    {qW : QuantConvWeights} {bWords? : Option (Array UInt16)} {act : ConvActDesc}
    {tx : Tensor UInt16 inD} {outT : Tensor UInt16 outD}
    (h : evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? .none tx = some outT) :
    evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? act tx = some (fun ch r col => act.eval (outT ch r col)) ∧
    (∀ ch r col, neNorm (outT ch r col) = outT ch r col) := by
  unfold evalNeConvQuantTensor at h ⊢
  cases qW with
  | pal _ _ _ =>
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun _ _ _ => Fp16Helpers.neNorm_q15ToFp16 _⟩
  | int _ _ storedScales scalePexp _ fbs? =>
    cases bWords? with
    | none =>
      obtain rfl := Option.some.inj h
      exact ⟨rfl, fun _ _ _ => by
        unfold ConvActDesc.eval evalNeConvQuantIntPixel; simp only [Bool.false_eq_true, ↓reduceIte]
        exact neNorm_extToF16 (extMul_wf _ _)⟩
    | some bWords =>
      cases hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp bWords fbs? with
      | error _ => dsimp only at h; rw [hFold] at h; exact (none_ne_some h).elim
      | ok bf =>
        rcases bf with ⟨bShift, folded⟩; simp only [hFold] at h ⊢; obtain rfl := Option.some.inj h
        exact ⟨rfl, fun _ _ _ => by
          unfold ConvActDesc.eval evalNeConvQuantIntPixel; simp only [Bool.false_eq_true, ↓reduceIte]
          exact neNorm_extToF16 (extMul_wf _ _)⟩

end Vane.Proofs
