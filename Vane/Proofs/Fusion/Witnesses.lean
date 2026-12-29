module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import all Vane.IR.Passes.HighFuse
import Vane.Proofs.CoreIR
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.Fusion.Rational

public section

namespace Vane.Proofs

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 8. Concrete Kernel-Checked Firing Witnesses (`S_fusion_concrete_firing_witnesses`)
-- ============================================================================

theorem float_eq_of_toBits {a b : Float} (h : a.toBits = b.toBits) : a = b := by
  cases a with | ofModel ma => cases b with | ofModel mb => cases ma; cases mb; dsimp only [Float.toBits] at h; subst h; rfl

theorem float_sqrt_4 : Float.sqrt 4.0 = 2.0 := by
  apply float_eq_of_toBits
  dsimp only [Float.sqrt, Float.Model.sqrt, Float.Model.UnpackedFloat.sqrt, Float.Model.UnpackedFloat.sqrtCore]
  rw [show (4.0 : Float).toModel.unpack = Float.Model.UnpackedFloat.finite .positive 4503599627370496 (-50) (Nat.zero_lt_succ _) from rfl]
  dsimp only
  rw [show min ((-50 : Int).ediv 2) (Float.Model.Format.binary64.targetExponent ((Float.Model.totalExponent 4503599627370496 (-50) + 1).ediv 2)) = -51 from rfl,
      show (4503599627370496 <<< (-50 - 2 * (-51 : Int)).toNat) = 4503599627370496 * 4503599627370496 from rfl, nat_sqrt_mul_self]
  rfl

theorem forIn_range_one {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:1] init f = (f 0 init >>= fun s => match s with | .done b => pure b | .yield b => pure b) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil]; rfl

theorem computeFoldedScale_div2_concrete (nm : String) :
    computeFoldedScale nm 0x3c00 (f16ToFloat 0x4000) true = .ok (some 0x3800) := by
  unfold computeFoldedScale
  simp only [show f16ToFloat 0x4000 = 2.0 from float_eq_of_toBits rfl, show f16ToFloat 0x3c00 = 1.0 from float_eq_of_toBits rfl,
    Bool.true_and, show ((2.0 : Float) == 0.0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (1.0 : Float) / 2.0 = 0.5 from float_eq_of_toBits (by decide), show floatToF16CanonicalZero 0.5 = 0x3800 from rfl, pure, Except.pure]
  exact ite_eq_left_iff.mpr (fun h => absurd (of_decide_eq_true rfl) h)

theorem computeBNAffineF64_concrete (ctx : String) :
    computeBNAffineF64 #[2.0] #[3.0] #[1.0] #[4.0] 0.0 1 ctx = .ok (#[1.0], #[2.0]) := by
  unfold computeBNAffineF64
  simp only [List.size_toArray, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    show ((0.0 : Float).isNaN || (0.0 : Float).isInf || decide ((0.0 : Float) < 0.0)) = false from rfl, forIn_range_one,
    show (#[4.0] : Array Float)[0]! = 4.0 from rfl, show (#[2.0] : Array Float)[0]! = 2.0 from rfl,
    show (#[3.0] : Array Float)[0]! = 3.0 from rfl, show (#[1.0] : Array Float)[0]! = 1.0 from rfl,
    show ¬((4.0 : Float) < 0.0) from of_decide_eq_false rfl, show (4.0 : Float) + 0.0 = 4.0 from float_eq_of_toBits (by decide),
    show (decide ((4.0 : Float) <= 0.0) || (4.0 : Float).isNaN || (4.0 : Float).isInf) = false from rfl, float_sqrt_4,
    show (2.0 : Float) / 2.0 = 1.0 from float_eq_of_toBits (by decide), show ((1.0 : Float).isNaN || (1.0 : Float).isInf) = false from rfl,
    show (3.0 : Float) - (1.0 : Float) * 1.0 = 2.0 from float_eq_of_toBits (by decide), bind, Except.bind, pure, Except.pure]
  rfl

theorem foldBNAffineWeights_concrete :
    foldBNAffineWeights #[1.0] #[1.0] #[1.0] #[2.0] 1 = (#[1.0], #[3.0]) := by
  unfold foldBNAffineWeights
  simp only [Id.run, forIn_range_one, List.size_toArray, List.length_cons, List.length_nil, Nat.div_one, Nat.zero_mul, Nat.zero_add,
    show (#[1.0] : Array Float)[0]! = 1.0 from rfl, show (#[2.0] : Array Float)[0]! = 2.0 from rfl,
    show (1.0 : Float) * 1.0 = 1.0 from float_eq_of_toBits (by decide), show (1.0 : Float) + 2.0 = 3.0 from float_eq_of_toBits (by decide), bind, pure]
  rfl

def nodupNatBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNatBool xs

theorem nodup_of_nodupNatBool : ∀ {xs : List Nat}, nodupNatBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNatBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨(fun hm => by rw [List.elem_eq_true_of_mem hm] at h; cases h.1), nodup_of_nodupNatBool h.2⟩

theorem wellFormed_of_checks {Op : Type} (g : SSAGraph Op)
    (h1 : (g.inputs.toList.zipIdx.all fun p => p.1.1 == p.2) = true := by rfl)
    (h2 : (g.inputs.toList.all fun e => e.2.2.shape.toList.all (· > 0)) = true := by rfl)
    (h3 : nodupNatBool g.allDefinedIds = true := by rfl)
    (h4 : (g.nodes.toList.zipIdx.all fun p =>
      let avail := g.allDefinedIdsBefore p.2
      p.1.inputs.toList.all (avail.elem ·)) = true := by rfl)
    (h5 : (g.nodes.toList.all fun nd => nd.outputs.toList.all fun o => o.2.shape.toList.all (· > 0)) = true := by rfl)
    (h6 : (g.outputs.toList.all (g.allDefinedIds.elem ·)) = true := by rfl) :
    WellFormed g := by
  have hZipMem : ∀ {α : Type} {xs : Array α} {i : Nat} (hi : i < xs.size), (xs[i]'hi, i) ∈ xs.toList.zipIdx := by
    intro α xs i hi
    have hi' : i < xs.toList.zipIdx.length := by rw [List.length_zipIdx, Array.length_toList]; exact hi
    rw [← show xs.toList.zipIdx[i]'hi' = (xs[i]'hi, i) by simp only [List.getElem_zipIdx, Nat.zero_add, Array.getElem_toList]]
    exact List.getElem_mem hi'
  refine ⟨fun i hi => beq_iff_eq.mp (List.all_eq_true.mp h1 _ (hZipMem hi)),
    fun i hi d hd => decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 _ (List.getElem_mem (by rw [Array.length_toList]; exact hi))) d hd),
    nodup_of_nodupNatBool h3,
    fun i hi v hv => List.mem_of_elem_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h4 _ (hZipMem hi)) v hv),
    fun i hi o ho d hd => decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h5 _ (List.getElem_mem (by rw [Array.length_toList]; exact hi))) o ho) d hd),
    fun v hv => List.mem_of_elem_eq_true (List.all_eq_true.mp h6 v hv)⟩

def witnessTy2 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
def witnessTy1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
def witnessWTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
def witnessTy1f32 : TensorType := { shape := #[1], dtype := .f32 }

def witnessMmDivGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, witnessTy2)] },
    { name := "div", op := .elemUnary (.scalarDiv 0x4000), inputs := #[2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

def witnessMmDivFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3800, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

theorem witness_matmulDiv_firing :
    WellFormed witnessMmDivGraph ∧ GraphExactMatmulScales witnessMmDivGraph ∧
    (∃ nd ∈ witnessMmDivGraph.nodes.toList, nd.op = .matmul false false 0x3c00) ∧
    (∃ nd ∈ witnessMmDivGraph.nodes.toList, nd.op = .elemUnary (.scalarDiv 0x4000)) ∧
    fuseMatmulCore witnessMmDivGraph = .ok (witnessMmDivFused, 1) ∧ (1 : Nat) ≥ 1 ∧
    (∃ nd ∈ witnessMmDivFused.nodes.toList, nd.op = .matmul false false 0x3800) := by
  have hTrLoop : fuseMatmulTransposeLoop (witnessMmDivGraph.nodes.size + 1) witnessMmDivGraph 0 = .ok (witnessMmDivGraph, 0) := rfl
  have hScaleStep1 : fuseMatmulScaleStep witnessMmDivGraph = .ok (some witnessMmDivFused) := by
    change (match computeFoldedScale "div" 0x3c00 (f16ToFloat 0x4000) true with
      | Except.error e => Except.error e | Except.ok (some newBits) => Except.ok (some (dce (rewriteNodeInPlace witnessMmDivGraph 1 (.matmul false false newBits) #[0, 1] (some "mm")))) | Except.ok none => Except.ok none) = Except.ok (some witnessMmDivFused)
    rw [computeFoldedScale_div2_concrete]; rfl
  have hScaleStep2 : fuseMatmulScaleStep witnessMmDivFused = .ok none := rfl
  have hFuseMm : fuseMatmulCore witnessMmDivGraph = .ok (witnessMmDivFused, 1) := by
    unfold fuseMatmulCore; rw [hTrLoop]; dsimp only [bind, Except.bind]
    unfold fuseMatmulScaleLoop; rw [hScaleStep1]; dsimp only [bind, Except.bind]; unfold fuseMatmulScaleLoop; rw [hScaleStep2]; rfl
  refine ⟨wellFormed_of_checks _, ?_,
    ⟨witnessMmDivGraph.nodes[0]'(Nat.zero_lt_succ 1), List.mem_cons_self .., rfl⟩,
    ⟨witnessMmDivGraph.nodes[1]'(Nat.lt_succ_self 1), List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩,
    hFuseMm, Nat.le_refl 1, ⟨witnessMmDivFused.nodes[0]'(Nat.zero_lt_succ 0), List.mem_cons_self .., rfl⟩⟩
  intro g1 cnt1 hTr1; rw [hTrLoop] at hTr1; cases hTr1
  have hNo : ∀ {idx} (hidx : idx < witnessMmDivGraph.nodes.size) {op : CoreOp}, (witnessMmDivGraph.nodes[idx]'hidx).op = op →
      op ≠ .matmul false false 0x3c00 → idx = 1 ∧ op = .elemUnary (.scalarDiv 0x4000) := fun {idx} hidx _ hop hne => by
    change idx < 2 at hidx; rcases idx with _ | _ | _ <;> first | exact absurd hop.symm hne | exact ⟨rfl, hop.symm⟩ | exact (lt_add_false hidx).elim
  refine ⟨fun idx hidx => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ hop => (by cases (hNo hidx hop (fun h => by cases h)).2),
      ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop => (by cases (hNo hidx hop (fun h => by cases h)).2),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop => (by cases (hNo hidx hop (fun h => by cases h)).2)⟩,
    fun g1' hstep1 => by
      rw [hScaleStep1] at hstep1; cases hstep1
      exact ⟨fun idx hidx => by obtain rfl : idx = 0 := Nat.lt_one_iff.mp hidx; exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩,
        fun _ hstep2 => by rw [hScaleStep2] at hstep2; cases hstep2⟩⟩
  intro _ mmId _ _ mmNd _ _ _ newBits _ _ _ _ hop hin _ hprod hmmOp _ _ hcfs
  obtain ⟨rfl, hOp⟩ := hNo hidx hop (fun h => by cases h); cases hOp
  change [2] = [mmId] at hin; cases hin; change some witnessMmDivGraph.nodes[0] = some mmNd at hprod; cases hprod; cases hmmOp
  change computeFoldedScale "div" 0x3c00 (f16ToFloat 0x4000) true = .ok (some newBits) at hcfs
  rw [computeFoldedScale_div2_concrete] at hcfs; cases hcfs
  exact ⟨2, rfl, 1, mkRat 1 2, rfl, rfl, rat_ne_of_num rfl, by rw [Rat.div_def, Rat.one_mul, Rat.inv_def]; rfl⟩

def witnessConvBnGraph : SSAGraph HighOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "b", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(2, witnessTy1f32)] },
    { name := "scale", op := .core (.const (.f32 #[2.0])), inputs := #[], outputs := #[(3, witnessTy1f32)] },
    { name := "bn_b", op := .core (.const (.f32 #[3.0])), inputs := #[], outputs := #[(4, witnessTy1f32)] },
    { name := "mean", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(5, witnessTy1f32)] },
    { name := "var", op := .core (.const (.f32 #[4.0])), inputs := #[], outputs := #[(6, witnessTy1f32)] },
    { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
      inputs := #[0, 1, 2], outputs := #[(7, witnessTy1)] },
    { name := "bn", op := .batchNorm 0.0, inputs := #[7, 3, 4, 5, 6], outputs := #[(8, witnessTy1)] }
  ]
  outputs := #[8]
}

def witnessConvBnFused : SSAGraph HighOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "conv_bn_w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(9, witnessWTy4)] },
    { name := "conv_bn_b", op := .core (.const (.f32 #[3.0])), inputs := #[], outputs := #[(10, witnessTy1f32)] },
    { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
      inputs := #[0, 9, 10], outputs := #[(8, witnessTy1)] }
  ]
  outputs := #[8]
}

private theorem findFirstNodeMatchExceptHigh_at_last {β : Type}
    (f : Nat → IRNode HighOp → Except String (Option β))
    (pre : List (IRNode HighOp)) (last : IRNode HighOp) (start : Nat)
    (hpre : ∀ k (hk : k < pre.length), f (start + k) pre[k] = .ok none) :
    findFirstNodeMatchExceptHigh f start (pre ++ [last]) = f (start + pre.length) last := by
  induction pre generalizing start with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, findFirstNodeMatchExceptHigh,
      bind, Except.bind, pure, Except.pure]
    cases f start last with
    | error e => rfl
    | ok opt => cases opt <;> rfl
  | cons nd rest ih =>
    simp only [List.cons_append, List.length_cons, findFirstNodeMatchExceptHigh, bind, Except.bind]
    have h0 : f start nd = .ok none := hpre 0 (Nat.zero_lt_succ _)
    rw [h0]; dsimp only
    have hrest : ∀ k (hk : k < rest.length), f (start + 1 + k) rest[k] = .ok none := by
      intro k hk
      rw [Nat.add_assoc, Nat.add_comm 1 k]
      exact hpre (k + 1) (Nat.succ_lt_succ hk)
    rw [ih (start + 1) hrest, Nat.add_assoc, Nat.add_comm 1 rest.length]

theorem witness_convBn_step1 : fuseConvBatchNormStep witnessConvBnGraph = .ok (some witnessConvBnFused) := by
  have hnodes : witnessConvBnGraph.nodes.toList = witnessConvBnGraph.nodes.toList.take 7 ++ [witnessConvBnGraph.nodes[7]] := rfl
  unfold fuseConvBatchNormStep; rw [hnodes, findFirstNodeMatchExceptHigh_at_last]
  · rw [show (witnessConvBnGraph.nodes.toList.take 7).length = 7 from rfl, Nat.zero_add]; dsimp only
    rw [← hnodes, show witnessConvBnGraph.nodes[7] = { name := "bn", op := .batchNorm 0.0, inputs := #[7, 3, 4, 5, 6], outputs := #[(8, witnessTy1)] } from rfl]
    dsimp only; rw [show (witnessConvBnGraph.consumerCount 7 == 1) = true from rfl]; simp only [↓reduceIte]
    rw [show findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 7 = some witnessConvBnGraph.nodes[6] from rfl,
        show witnessConvBnGraph.nodes[6] = { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none), inputs := #[0, 1, 2], outputs := #[(7, witnessTy1)] } from rfl]
    dsimp only; rw [show (witnessTy1 == witnessTy1) = true from rfl]; simp only [↓reduceIte]
    rw [show findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 1 = some witnessConvBnGraph.nodes[0] from rfl,
        show witnessConvBnGraph.nodes[0] = { name := "w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(1, witnessWTy4)] } from rfl]
    dsimp only [ConstPayload.toFloat64?]
    rw [show (witnessWTy4.shape.size != 4) = false from rfl,
        show (witnessWTy4.shape[0]! == 0 || (#[1.0] : Array Float).isEmpty || (#[1.0] : Array Float).size % witnessWTy4.shape[0]! != 0) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show witnessWTy4.shape[0]! = 1 from rfl, show (toString "node '" ++ toString "bn" ++ toString "' (Conv+BatchNormalization)") = "node 'bn' (Conv+BatchNormalization)" from rfl,
        show readConvBiasBefore witnessConvBnGraph 7 (some 2) 1 "node 'bn' (Conv+BatchNormalization)" = .ok #[1.0] from rfl,
        show readBnConstBefore witnessConvBnGraph 7 3 "node 'bn' (Conv+BatchNormalization)" "scale" = .ok (.f32 #[2.0], #[2.0]) from rfl,
        show readBnConstBefore witnessConvBnGraph 7 4 "node 'bn' (Conv+BatchNormalization)" "B" = .ok (.f32 #[3.0], #[3.0]) from rfl,
        show readBnConstBefore witnessConvBnGraph 7 5 "node 'bn' (Conv+BatchNormalization)" "mean" = .ok (.f32 #[1.0], #[1.0]) from rfl,
        show readBnConstBefore witnessConvBnGraph 7 6 "node 'bn' (Conv+BatchNormalization)" "var" = .ok (.f32 #[4.0], #[4.0]) from rfl]
    simp only [bind, Except.bind]; rw [computeBNAffineF64_concrete]; dsimp only; rw [foldBNAffineWeights_concrete]; rfl
  · intro k hk; change k < 7 at hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact (lt_add_false hk).elim

theorem witness_convBn_firing :
    WellFormed witnessConvBnGraph ∧ GraphExactBnFolds witnessConvBnGraph ∧
    (∃ nd ∈ witnessConvBnGraph.nodes.toList, nd.op = .batchNorm 0.0) ∧ highFuse witnessConvBnGraph = .ok (witnessConvBnFused, 1, 0) ∧
    (1 : Nat) ≥ 1 ∧ (∃ nd ∈ witnessConvBnFused.nodes.toList, nd.op = .core (.const (.f32 #[1.0]))) ∧
    (∃ nd ∈ witnessConvBnFused.nodes.toList, nd.op = .core (.const (.f32 #[3.0]))) := by
  have hBnStep2 : fuseConvBatchNormStep witnessConvBnFused = .ok none := rfl
  have hHighFuse : highFuse witnessConvBnGraph = .ok (witnessConvBnFused, 1, 0) := by
    unfold highFuse fuseConvBatchNormPass; unfold fuseConvBatchNormLoop; rw [witness_convBn_step1]; dsimp only [bind, Except.bind]
    unfold fuseConvBatchNormLoop; rw [hBnStep2]; rfl
  have hConstEq : ∀ {v : ValueId} {j : Nat} (hj : j < witnessConvBnGraph.nodes.size) {p : ConstPayload} {arr vs : Array Float},
      findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 v = some (witnessConvBnGraph.nodes[j]'hj) →
      (witnessConvBnGraph.nodes[j]'hj).op = .core (.const (.f32 arr)) →
      (∃ (nd : IRNode HighOp) (oId : ValueId) (oTy : TensorType), findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 v = some nd ∧
        nd.op = .core (.const p) ∧ nd.inputs.toList = [] ∧ nd.outputs.toList = [(oId, oTy)] ∧ p.toFloat64? = some vs) → vs = arr :=
    by intro _ _ _ _ _ _ hP0 hO0 hEx; obtain ⟨_, _, _, hP, hO, _, _, hF⟩ := hEx; rw [hP0] at hP; cases hP; rw [hO0] at hO; cases hO; exact (Option.some.inj hF).symm
  refine ⟨wellFormed_of_checks _, ?_,
    ⟨witnessConvBnGraph.nodes[7]'(Nat.lt_succ_self 7), List.getElem_mem (l := witnessConvBnGraph.nodes.toList) (Nat.lt_succ_self 7), rfl⟩, hHighFuse, Nat.le_refl 1,
    ⟨witnessConvBnFused.nodes[0]'(Nat.zero_lt_succ 2), List.mem_cons_self .., rfl⟩,
    ⟨witnessConvBnFused.nodes[1]'(Nat.succ_lt_succ (Nat.zero_lt_succ 1)), List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩⟩
  refine ⟨?_, fun g1' hstep1 => by
    rw [witness_convBn_step1] at hstep1; cases hstep1
    exact ⟨fun idx hidx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBnOp =>
        (by change idx < 3 at hidx; rcases idx with _ | _ | _ | _ <;> first | cases hBnOp | exact (lt_add_false hidx).elim),
      fun _ hstep2 => by rw [hBnStep2] at hstep2; cases hstep2⟩⟩
  intro idx hidx eps xId scaleId bId meanId varId _ _ convNd wNd
    _ _ _ _ _ _ _ _ _ _ wId biasId? wPay _ wTy wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 factorF64 bnShiftF64 _ _ _ _
    hBnOp hBnIn _ _ hConvProd hConvOp _ _ hConvIn hWProd hWOp _ hWOut _ _cout _ hWF64 _ _ hBiasCase hScCase hBCase hMCase hVCase hCompBn
  have hIdx7 : idx = 7 := by change idx < 8 at hidx; rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases hBnOp | exact (lt_add_false hidx).elim
  subst hIdx7
  have hEps0 : eps = 0.0 := by cases hBnOp; rfl
  change [7, 3, 4, 5, 6] = [xId, scaleId, bId, meanId, varId] at hBnIn; simp only [List.cons.injEq, and_true] at hBnIn
  obtain ⟨hxEq, hscIdEq, hbIdEq, hmIdEq, hvIdEq⟩ := hBnIn
  rw [← hxEq] at hConvProd; change some witnessConvBnGraph.nodes[6] = some convNd at hConvProd
  have hConvEq := (Option.some.inj hConvProd).symm; rw [hConvEq] at hConvIn
  change (0, 1, some 2) = (_, wId, biasId?) at hConvIn; simp only [Prod.mk.injEq] at hConvIn
  have hwIdEq := hConvIn.2.1; have hbiEq := hConvIn.2.2
  rw [← hwIdEq] at hWProd; change some witnessConvBnGraph.nodes[0] = some wNd at hWProd
  have hWEq := (Option.some.inj hWProd).symm; rw [hWEq] at hWOp hWOut
  have hwPayEq : wPay = .f32 #[1.0] := by cases hWOp; rfl
  change [(1, witnessWTy4)] = [(_, wTy)] at hWOut
  have hwTyEq : wTy = witnessWTy4 := (Prod.mk.inj (List.cons.inj hWOut).1).2.symm
  rw [hwPayEq] at hWF64; have hWOrigEq : wF64Orig = #[1.0] := (Option.some.inj hWF64).symm
  have hBiasEq : convBiasOrig = #[1.0] := by
    rcases hBiasCase with ⟨hN, _⟩ | ⟨_, biasNd, _, _, _, hSome, hBProd, hBOp, _, _, hBF64, _⟩
    · rw [← hbiEq] at hN; cases hN
    · rw [← hbiEq] at hSome; obtain rfl := Option.some.inj hSome
      change some witnessConvBnGraph.nodes[1] = some biasNd at hBProd; cases hBProd; cases hBOp; exact (Option.some.inj hBF64).symm
  have hScEq : scaleF64 = #[2.0] := hConstEq (j := 2) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) rfl rfl (hscIdEq ▸ hScCase)
  have hBEq : bVecF64 = #[3.0] := hConstEq (j := 3) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) rfl rfl (hbIdEq ▸ hBCase)
  have hMEq : meanF64 = #[1.0] := hConstEq (j := 4) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) rfl rfl (hmIdEq ▸ hMCase)
  have hVEq : varF64 = #[4.0] := hConstEq (j := 5) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) rfl rfl (hvIdEq ▸ hVCase)
  dsimp only [_cout] at hCompBn ⊢
  rw [hScEq, hBEq, hMEq, hVEq, hEps0, hwTyEq] at hCompBn
  change computeBNAffineF64 #[2.0] #[3.0] #[1.0] #[4.0] 0.0 1 "node 'bn' (Conv+BatchNormalization)" = .ok (factorF64, bnShiftF64) at hCompBn
  rw [computeBNAffineF64_concrete] at hCompBn
  have hPair := Except.ok.inj hCompBn
  have hFacEq := (Prod.mk.inj hPair).1.symm; have hShEq := (Prod.mk.inj hPair).2.symm
  rw [hEps0, hwTyEq, hWOrigEq, hBiasEq, hScEq, hBEq, hMEq, hVEq, hFacEq, hShEq,
    show witnessWTy4.shape[0]! = 1 from rfl, show (#[1.0] : Array Float).size / 1 = 1 from rfl, foldBNAffineWeights_concrete]
  exact ⟨0, #[1], #[1], #[2], #[3], #[1], #[4], #[mkRat 1 2], #[1], #[2], #[1], #[3], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    bnAffineRat_unit 1 3 (by rw [Rat.mul_one, Rat.add_def]; rfl)⟩

def witnessConvReluGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, witnessTy1)] },
    { name := "relu", op := .lut .relu, inputs := #[2], outputs := #[(3, witnessTy1)] }
  ]
  outputs := #[3]
}

def witnessConvReluStep1 : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, witnessTy1)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
      inputs := #[0, 1], outputs := #[(3, witnessTy1)] }
  ]
  outputs := #[3]
}

theorem witnessConvRelu_notQuant :
    isConvQuantWeightCore witnessConvReluGraph witnessConvReluGraph.nodes[1] = false := by
  unfold isConvQuantWeightCore
  rw [show witnessConvReluGraph.nodes[1].inputs[1]? = some 1 from rfl,
      show witnessConvReluGraph.nodes.size + 1 = 4 from rfl]
  unfold isQuantWeightCarrierCore; dsimp only
  rw [show findProducerNode? witnessConvReluGraph.nodes.toList 1 =
      some { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] } by
    unfold findProducerNode? witnessConvReluGraph; dsimp only; rw [← Array.any_toList]; rfl]

theorem witnessConvRelu_rule1 :
    ruleFuseConvAct.apply witnessConvReluGraph = some witnessConvReluStep1 := by
  have hstep : ∀ (f : Nat → IRNode CoreOp → Option (SSAGraph CoreOp)),
      f 0 witnessConvReluGraph.nodes[0] = none → f 1 witnessConvReluGraph.nodes[1] = none →
      findFirstNodeMatch f 0 witnessConvReluGraph.nodes.toList = f 2 witnessConvReluGraph.nodes[2] := by
    intro f h0 h1
    change findFirstNodeMatch f 0 [witnessConvReluGraph.nodes[0], witnessConvReluGraph.nodes[1], witnessConvReluGraph.nodes[2]] = _
    simp only [findFirstNodeMatch, h0, h1]; cases f 2 witnessConvReluGraph.nodes[2] <;> rfl
  unfold ruleFuseConvAct; dsimp only; rw [hstep _ rfl rfl]
  rw [show witnessConvReluGraph.nodes[2] = { name := "relu", op := .lut .relu, inputs := #[2], outputs := #[(3, witnessTy1)] } from rfl]
  dsimp only [neActToConvAct]
  rw [show (witnessConvReluGraph.consumerCount 2 == 1) = true from rfl]; simp only [↓reduceIte]
  rw [show findSoleProducerBefore witnessConvReluGraph.nodes.toList 2 2 = some witnessConvReluGraph.nodes[1] from rfl]
  dsimp only; unfold isConvActQuantLegalCore; rw [witnessConvRelu_notQuant]
  rw [show witnessConvReluGraph.nodes[1] = { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(2, witnessTy1)] } from rfl]
  simp only [show (witnessTy1 == witnessTy1) = true from rfl, Bool.not_false, Bool.and_self, ↓reduceIte]; rfl

theorem witness_convRelu_firing :
    WellFormed witnessConvReluGraph ∧
    GraphBitExactConvActs witnessConvReluGraph ∧
    (fuseConvActCore witnessConvReluGraph).2 ≥ 1 := by
  have hcnt : (fuseConvActCore witnessConvReluGraph).2 = 1 := by
    have h2 : ruleFuseConvAct.apply witnessConvReluStep1 = none := rfl
    unfold fuseConvActCore
    rw [show witnessConvReluGraph.nodes.size + 1 = 4 from rfl]
    unfold applyRewritesCounted
    simp only [applyFirstRule, witnessConvRelu_rule1]
    unfold applyRewritesCounted
    simp only [applyFirstRule, h2]
  refine ⟨wellFormed_of_checks _, ?_, hcnt ▸ Nat.le_refl 1⟩
  · intro idx hidx neAct _ _ _ _ _ _ _ _ _ hop _ _ _ _
    change idx < 3 at hidx
    rcases idx with _ | _ | _ | _ <;> first | exact False.elim (lt_add_false hidx) | (cases hop; rfl) | cases hop

def witnessMmTr4DGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[1], outputs := #[(2, witnessTy2)] },
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

def witnessMmTr4DFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false true 0x3c00, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

theorem witness_matmulTr4D_firing :
    WellFormed witnessMmTr4DGraph ∧
    GraphBitExactMatmul4D witnessMmTr4DGraph ∧
    fuseMatmulTransposeLoop (witnessMmTr4DGraph.nodes.size + 1) witnessMmTr4DGraph 0 = .ok (witnessMmTr4DFused, 1) ∧
    (1 : Nat) ≥ 1 := by
  refine ⟨wellFormed_of_checks _, ?_, rfl, Nat.le_refl 1⟩
  · intro idx hidx trA trB scaleBits aId bId outId outTy aTy bTy hop hin hout haTy hbTy
    have hIdx1 : idx = 1 := by
      have hlt : idx < 2 := hidx
      rcases idx with _ | _ | _ <;> first | rfl | cases hop | exact False.elim (lt_add_false hlt)
    subst hIdx1; cases hop
    change [0, 2] = [aId, bId] at hin
    change [(3, witnessTy2)] = [(outId, outTy)] at hout
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hin hout
    obtain ⟨rfl, rfl⟩ := hin; obtain ⟨rfl, rfl⟩ := hout
    change some witnessTy2 = some aTy at haTy; change some witnessTy2 = some bTy at hbTy
    cases haTy; cases hbTy
    constructor
    · intro trNd perm origAId origATy _ hprod
      change (none : Option (IRNode CoreOp)) = some trNd at hprod; cases hprod
    · intro trNd perm origBId origBTy _ hprod htrOp htrIn horigTy
      change some witnessMmTr4DGraph.nodes[0] = some trNd at hprod; cases hprod; cases htrOp
      change [1] = [origBId] at htrIn; cases htrIn
      change some witnessTy2 = some origBTy at horigTy; cases horigTy
      exact ⟨rfl, 1, 2, 2, 2, Nat.lt_succ_self 1, Nat.le_of_ble_eq_true rfl, rfl, rfl, rfl, rfl⟩

theorem fusion_concrete_firing_witnesses : S_fusion_concrete_firing_witnesses :=
  ⟨⟨witnessMmDivGraph, witnessMmDivFused, 1, witness_matmulDiv_firing⟩,
   ⟨witnessConvBnGraph, witnessConvBnFused, 1, 0, witness_convBn_firing⟩,
   ⟨witnessConvReluGraph, witness_convRelu_firing⟩,
   ⟨witnessMmTr4DGraph, witnessMmTr4DFused, 1, witness_matmulTr4D_firing⟩⟩

end Vane.Proofs
