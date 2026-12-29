module

import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.CoreFuse
public import Vane.IR.Passes.CoreFuse
public import Vane.IR.Passes.ViewSimplify
public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.CoreToHwx.Common.DagInvariants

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
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Generic Graph-Insertion, Fresh-ID & Producer Helpers
-- ============================================================================

theorem lt_add_false {a b : Nat} (h : a + b < b) : False :=
  Nat.not_lt_of_ge (Nat.le_add_left b a) h

theorem none_ne_some {α : Type} {r : α} (h : (none : Option α) = some r) : False := by cases h
theorem ok_none_ne_ok_some {ε α : Type} {r : α} (h : (pure none : Except ε (Option α)) = .ok (some r)) : False := by cases h
theorem error_ne_ok {ε α : Type} {e : ε} {r : α} (h : (Except.error e : Except ε α) = .ok r) : False := by cases h

theorem coreFp16EvalCompute_match5_some {γ : Type} {a : Option NeActOpDesc} {b : Option Vane.Pe.TensorDims}
    {f : (actOp : NeActOpDesc) → (outD : Vane.Pe.TensorDims) → b = some outD → Option γ} {r : γ}
    (h : Vane.Spec.coreFp16EvalCompute.match_5 (fun _ _ => Option γ) a b f (fun _ _ _ => none) = some r) :
    ∃ actOp outD, ∃ hb : b = some outD, a = some actOp ∧ f actOp outD hb = some r := by
  cases a with | none => cases h | some actOp => cases b with | none => cases h | some outD => exact ⟨actOp, outD, rfl, rfl, h⟩

theorem evalCoreConvVal_match7_some {γ : Type} {a b : Option Vane.Pe.TensorDims} {c : Option ConvActDesc}
    {f : (inD outD : Vane.Pe.TensorDims) → ConvActDesc → a = some inD → b = some outD → Option γ} {r : γ}
    (h : Vane.Spec.evalCoreConvVal.match_7 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ => none) = some r) :
    ∃ inD outD actDesc, ∃ ha : a = some inD, ∃ hb : b = some outD, c = some actDesc ∧ f inD outD actDesc ha hb = some r := by
  cases a with | none => cases h | some inD => cases b with | none => cases h | some outD => cases c with | none => cases h | some actDesc => exact ⟨inD, outD, actDesc, rfl, rfl, rfl, h⟩

theorem evalCoreConvVal_match7_eq {γ : Type} {a b : Option Vane.Pe.TensorDims} {c : Option ConvActDesc}
    {inD outD : Vane.Pe.TensorDims} {actDesc : ConvActDesc} (ha : a = some inD) (hb : b = some outD) (hc : c = some actDesc)
    (f : (inD' outD' : Vane.Pe.TensorDims) → ConvActDesc → a = some inD' → b = some outD' → Option γ) :
    Vane.Spec.evalCoreConvVal.match_7 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ => none) = f inD outD actDesc ha hb := by
  subst ha hb hc; rfl

theorem evalCoreMatmulVal_match3_none3 {γ : Type} {a b c : Option Vane.Pe.TensorDims} (hc : c = none)
    (f : (aD bD outD : Vane.Pe.TensorDims) → a = some aD → b = some bD → c = some outD → Option γ) :
    Vane.Spec.evalCoreMatmulVal.match_3 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ _ => none) = none := by
  subst hc; cases a <;> cases b <;> rfl

theorem evalCoreMatmulVal_match3_eq {γ : Type} {a b c : Option Vane.Pe.TensorDims} {aD bD outD : Vane.Pe.TensorDims}
    (ha : a = some aD) (hb : b = some bD) (hc : c = some outD)
    (f : (aD' bD' outD' : Vane.Pe.TensorDims) → a = some aD' → b = some bD' → c = some outD' → Option γ) :
    Vane.Spec.evalCoreMatmulVal.match_3 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ _ => none) = f aD bD outD ha hb hc := by
  subst ha hb hc; rfl

theorem rat_ne_of_num {a b : Rat} (h : (a.num == b.num) = false) : a ≠ b :=
  fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (beq_self_eq_true a.num))

theorem getElem_mem_take_of_lt {α : Type} {xs : List α} {a b : Nat}
    (hab : a < b) (ha : a < xs.length) : xs[a]'ha ∈ xs.take b := by
  have hlt : a < (xs.take b).length := List.length_take ▸ Nat.lt_min.mpr ⟨hab, ha⟩
  exact List.getElem_take (h := hlt) ▸ List.getElem_mem hlt

theorem getElem_mem_drop_of_le {α : Type} {xs : List α} {b : Nat}
    (hb : b < xs.length) : xs[b]'hb ∈ xs.drop b := by
  have hlt : 0 < (xs.drop b).length := List.length_drop ▸ Nat.sub_pos_of_lt hb
  exact (show (xs.drop b)[0]'hlt = xs[b]'hb by simp only [List.getElem_drop, Nat.add_zero]) ▸ List.getElem_mem hlt

theorem semRefines_refl {Op α : Type} (sem : OpSemantics Op α) (g : SSAGraph Op) :
    SemRefines sem g g := fun _ _ h => h

theorem semRefines_trans {Op α : Type} (sem : OpSemantics Op α)
    {g1 g2 g3 : SSAGraph Op} (h1 : SemRefines sem g1 g2) (h2 : SemRefines sem g2 g3) :
    SemRefines sem g1 g3 := fun env outs hout => h2 env outs (h1 env outs hout)

theorem exceptFuelLoop_ind {Op : Type}
    (step : SSAGraph Op → Except String (Option (SSAGraph Op)))
    (loop : Nat → SSAGraph Op → Nat → Except String (SSAGraph Op × Nat))
    (hZero : ∀ g acc, loop 0 g acc = pure (g, acc))
    (hSucc : ∀ f g acc, loop (f + 1) g acc = (step g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => loop f g' (acc + 1))))
    (P : SSAGraph Op → Prop) (E : Nat → SSAGraph Op → Prop) (R : SSAGraph Op → SSAGraph Op → Prop)
    (hRRefl : ∀ g, R g g) (hRTrans : ∀ g1 g2 g3, R g1 g2 → R g2 g3 → R g1 g3)
    (hStepP : ∀ g g', P g → step g = .ok (some g') → P g')
    (hStepE : ∀ f g g', E (f + 1) g → step g = .ok (some g') → E f g')
    (hStepR : ∀ f g g', P g → E (f + 1) g → step g = .ok (some g') → R g g')
    (fuel : Nat) (g g' : SSAGraph Op) (acc cnt : Nat)
    (hP : P g) (hE : E fuel g) (h : loop fuel g acc = .ok (g', cnt)) : P g' ∧ R g g' := by
  induction fuel generalizing g acc with
  | zero => rw [hZero] at h; cases h; exact ⟨hP, hRRefl _⟩
  | succ f ih =>
    rw [hSucc] at h; obtain ⟨opt, hstep, hrest⟩ := except_bind_ok h
    cases opt with
    | none => cases hrest; exact ⟨hP, hRRefl _⟩
    | some g1 =>
      obtain ⟨hP', hR2⟩ := ih g1 (acc + 1) (hStepP g g1 hP hstep) (hStepE f g g1 hE hstep) hrest
      exact ⟨hP', hRTrans g g1 g' (hStepR f g g1 hP hE hstep) hR2⟩

theorem exceptFuelLoop_preserves {Op : Type}
    (step : SSAGraph Op → Except String (Option (SSAGraph Op)))
    (loop : Nat → SSAGraph Op → Nat → Except String (SSAGraph Op × Nat))
    (hZero : ∀ g acc, loop 0 g acc = pure (g, acc))
    (hSucc : ∀ f g acc, loop (f + 1) g acc = (step g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => loop f g' (acc + 1))))
    (P : SSAGraph Op → Prop) (hStepP : ∀ g g', P g → step g = .ok (some g') → P g')
    (fuel : Nat) (g g' : SSAGraph Op) (acc cnt : Nat) (hP : P g) (h : loop fuel g acc = .ok (g', cnt)) : P g' :=
  (exceptFuelLoop_ind step loop hZero hSucc P (fun _ _ => True) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) hStepP (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) fuel g g' acc cnt hP trivial h).1

theorem applyRewrites_single_ind {Op : Type} (r : RewriteRule Op)
    (P : SSAGraph Op → Prop) (R : SSAGraph Op → SSAGraph Op → Prop)
    (hRRefl : ∀ g, R g g) (hRTrans : ∀ g1 g2 g3, R g1 g2 → R g2 g3 → R g1 g3)
    (hStepP : ∀ g g', P g → r.apply g = some g' → P g')
    (hStepR : ∀ g g', P g → r.apply g = some g' → R g g')
    (fuel : Nat) (g : SSAGraph Op) (hP : P g) : P (applyRewrites fuel [r] g) ∧ R g (applyRewrites fuel [r] g) := by
  induction fuel generalizing g with
  | zero => exact ⟨hP, hRRefl g⟩
  | succ f ih =>
    unfold applyRewrites applyFirstRule
    cases happ : r.apply g with
    | none => exact ⟨hP, hRRefl g⟩
    | some g1 =>
      obtain ⟨hP', hR2⟩ := ih g1 (hStepP g g1 hP happ)
      exact ⟨hP', hRTrans g g1 _ (hStepR g g1 hP happ) hR2⟩

theorem dce_applyRewrites_single_wf {Op : Type} (r : RewriteRule Op)
    (hwfR : r.PreservesWF) (fuel : Nat) (g : SSAGraph Op) (hwf : WellFormed g) :
    WellFormed (dce (applyRewrites fuel [r] g)) :=
  wellFormed_dce _ (applyRewrites_single_ind r WellFormed (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) hwfR (fun _ _ _ _ => trivial) fuel g hwf).1

theorem dce_applyRewrites_single_sem {Op α : Type} (sem : OpSemantics Op α)
    (r : RewriteRule Op) (hwfR : r.PreservesWF) (hsemR : r.PreservesSem sem)
    (fuel : Nat) (g : SSAGraph Op) (hwf : WellFormed g) :
    SemRefines sem g (dce (applyRewrites fuel [r] g)) :=
  let h := applyRewrites_single_ind r WellFormed (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem) hwfR hsemR fuel g hwf
  semRefines_trans sem h.2 (evalGraph_dce sem _ h.1)

theorem allDefinedIdsBefore_mono_f {Op : Type} {g : SSAGraph Op} {j k : Nat}
    (hjk : j ≤ k) {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore j) :
    v ∈ g.allDefinedIdsBefore k := by
  unfold SSAGraph.allDefinedIdsBefore at hv ⊢
  rcases List.mem_append.mp hv with h1 | h2
  · exact List.mem_append_left _ h1
  · refine List.mem_append_right _ ?_
    have hsubT : (g.nodes.toList.take j).Sublist (g.nodes.toList.take k) := by
      have : g.nodes.toList.take j = (g.nodes.toList.take k).take j := by
        rw [List.take_take, Nat.min_eq_left hjk]
      rw [this]; exact List.take_sublist _ _
    exact (sublist_flatMap IRNode.outputIds hsubT).subset h2

theorem allDefinedIdsBefore_sub_all {Op : Type} {g : SSAGraph Op} {k : Nat}
    {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) : v ∈ g.allDefinedIds := by
  rw [allDefinedIds_split g k]
  exact List.mem_append_left _ hv

theorem defBeforeUse_of_lt {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j idx : Nat} (hj : j < idx) (hjSz : j < g.nodes.size) {v : ValueId}
    (hv : v ∈ (g.nodes[j]'hjSz).inputs.toList) : v ∈ g.allDefinedIdsBefore idx :=
  allDefinedIdsBefore_mono_f (Nat.le_of_lt hj) (hwf.defBeforeUse j hjSz v hv)

theorem dtype_eq_of_beq_f {a b : DType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | exact congrArg DType.pal (beq_iff_eq.mp h)

theorem tensorType_eq_of_beq_f {a b : TensorType} (h : (a == b) = true) : a = b := by
  cases a with | mk sa da =>
  cases b with | mk sb db =>
  change ((sa == sb) && (da == db)) = true at h
  rw [Bool.and_eq_true] at h
  rw [beq_iff_eq.mp h.1, dtype_eq_of_beq_f h.2]

theorem list_foldl_nested_ge_init {α β : Type} (g : α → List β) (f : β → Nat)
    (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => (g x).foldl (fun a y => max a (f y)) acc) init :=
  list_foldl_ge_init _ (fun acc x => list_foldl_max_ge_init f (g x) acc) xs init

theorem list_foldl_nested_ge_mem {α β : Type} (g : α → List β) (f : β → Nat)
    (xs : List α) (init : Nat) {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ g x) :
    f y ≤ xs.foldl (fun acc z => (g z).foldl (fun a w => max a (f w)) acc) init :=
  list_foldl_ge_of_mem _ (fun acc z => list_foldl_max_ge_init f (g z) acc) hx
    (fun acc => list_foldl_max_ge_mem f (g x) acc hy) init

theorem nextValueId_gt_allDefinedIds {Op : Type} (g : SSAGraph Op)
    {v : ValueId} (hv : v ∈ g.allDefinedIds) : v < g.nextValueId := by
  unfold SSAGraph.nextValueId
  rw [← Array.foldl_toList, ← Array.foldl_toList,
    list_foldl_congr (fun acc nd _ => by rw [← Array.foldl_toList])]
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
  rcases List.mem_append.mp hv with hvIn | hvNd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hvIn
    have h1 := list_foldl_max_ge_mem (fun e : ValueId × String × TensorType => e.1 + 1) g.inputs.toList 0 he
    have h2 := list_foldl_nested_ge_init (fun nd : IRNode Op => nd.outputs.toList)
      (fun o : ValueId × TensorType => o.1 + 1) g.nodes.toList
      (g.inputs.toList.foldl (fun acc (e : ValueId × String × TensorType) => max acc (e.1 + 1)) 0)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self e.1) (Nat.le_trans h1 h2)
  · obtain ⟨nd, hnd, hvOut⟩ := List.mem_flatMap.mp hvNd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hvOut
    have h1 := list_foldl_nested_ge_mem (fun nd : IRNode Op => nd.outputs.toList)
      (fun o : ValueId × TensorType => o.1 + 1) g.nodes.toList
      (g.inputs.toList.foldl (fun acc (e : ValueId × String × TensorType) => max acc (e.1 + 1)) 0) hnd ho
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self o.1) h1

theorem not_mem_allDefinedIds_of_ge_nextValueId {Op : Type} (g : SSAGraph Op)
    {v : ValueId} (hge : g.nextValueId ≤ v) : v ∉ g.allDefinedIds :=
  fun hv => Nat.not_lt_of_ge hge (nextValueId_gt_allDefinedIds g hv)

theorem findFirstNodeMatchExcept_some {Op β : Type}
    {f : Nat → IRNode Op → Except String (Option β)}
    {base : Nat} {xs : List (IRNode Op)} {y : β}
    (h : findFirstNodeMatchExcept f base xs = .ok (some y)) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = .ok (some y) := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    obtain ⟨opt, hf, hrest⟩ := except_bind_ok h
    cases opt with
    | some _ => cases hrest; exact ⟨0, Nat.zero_lt_succ _, Nat.add_zero base ▸ hf⟩
    | none =>
      obtain ⟨k, hk, hfk⟩ := ih hrest
      exact ⟨k + 1, Nat.succ_lt_succ hk, (show base + 1 + k = base + (k + 1) by rw [Nat.add_assoc, Nat.add_comm 1 k]) ▸ hfk⟩

theorem findFirstNodeMatch_graph_some {Op β : Type} {g : SSAGraph Op}
    {f : Nat → IRNode Op → Option β} {y : β}
    (h : findFirstNodeMatch f 0 g.nodes.toList = some y) :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size), f idx (g.nodes[idx]'hidx) = some y := by
  obtain ⟨idx, hidx, hm⟩ := findFirstNodeMatch_some h
  rw [Nat.zero_add] at hm; exact ⟨idx, hidx, hm⟩

theorem findFirstNodeMatchExcept_graph_some {Op β : Type} {g : SSAGraph Op}
    {f : Nat → IRNode Op → Except String (Option β)} {y : β}
    (h : findFirstNodeMatchExcept f 0 g.nodes.toList = .ok (some y)) :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size), f idx (g.nodes[idx]'hidx) = .ok (some y) := by
  obtain ⟨idx, hidx, hm⟩ := findFirstNodeMatchExcept_some h
  rw [Nat.zero_add] at hm; exact ⟨idx, hidx, hm⟩

theorem findSoleProducerBefore_some_idx {Op : Type} {g : SSAGraph Op}
    {limit : Nat} {v : ValueId} {nd : IRNode Op}
    (h : findSoleProducerBefore g.nodes.toList limit v = some nd) :
    ∃ (j : Nat) (_ : j < limit) (hjSz : j < g.nodes.size) (midTy : TensorType),
      g.nodes[j]'hjSz = nd ∧ nd.outputs.toList = [(v, midTy)] := by
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some h
  exact ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩

theorem node_outputIds_nodup {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) : g.nodes[j].outputIds.Nodup := by
  have hnd := (List.nodup_append.mp hwf.uniqueIds).2.1
  rw [list_split_at (l := g.nodes.toList) (Array.length_toList (xs := g.nodes) ▸ hj), List.flatMap_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

theorem unique_node_index_of_outputId {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j j' : Nat} (hj : j < g.nodes.size) (hj' : j' < g.nodes.size) {v : ValueId}
    (hv1 : v ∈ g.nodes[j].outputIds) (hv2 : v ∈ g.nodes[j'].outputIds) : j = j' := by
  have hnd := (List.nodup_append.mp hwf.uniqueIds).2.1
  have hlt_absurd : ∀ {a b : Nat} (_ : a < b) (_ : b < g.nodes.size),
      v ∈ g.nodes[a].outputIds → v ∈ g.nodes[b].outputIds → False := fun {a b} hab hb hva hvb => by
    have hnd' := hnd
    rw [← List.take_append_drop b g.nodes.toList, List.flatMap_append] at hnd'
    exact nodup_append_disjoint hnd' v
      (List.mem_flatMap.mpr ⟨g.nodes[a], getElem_mem_take_of_lt hab (Nat.lt_trans hab hb), hva⟩)
      (List.mem_flatMap.mpr ⟨g.nodes[b], getElem_mem_drop_of_le hb, hvb⟩)
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact False.elim (hlt_absurd h hj' hv1 hv2)
  · exact h
  · exact False.elim (hlt_absurd h hj hv2 hv1)

theorem valueType?_of_mem_node_outputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) {v : ValueId} {ty1 ty2 : TensorType}
    (hmem : (v, ty1) ∈ g.nodes[j].outputs.toList)
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 := by
  unfold SSAGraph.valueType? at hVT
  have hvOut : v ∈ g.nodes[j].outputIds := List.mem_map.mpr ⟨(v, ty1), hmem, rfl⟩
  have hvInNodes : v ∈ g.nodes.toList.flatMap IRNode.outputIds :=
    List.mem_flatMap.mpr ⟨g.nodes[j], Array.mem_def.mp (Array.getElem_mem hj), hvOut⟩
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    have heMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hIn)
    have heId : e.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × String × TensorType => x.1 == v) hIn)
    exact absurd hvInNodes (nodup_append_disjoint hwf.uniqueIds v (List.mem_map.mpr ⟨e, heMem, heId⟩))
  | none =>
    simp only [hIn] at hVT; rw [← Array.findSome?_toList] at hVT
    obtain ⟨nd', hnd'Mem, hmap⟩ := List.exists_of_findSome?_eq_some hVT
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o', ho'Find, rfl⟩ := hmap
    have ho'Mem := Array.mem_def.mp (Array.mem_of_find?_eq_some ho'Find)
    have ho'Id : o'.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) ho'Find)
    obtain ⟨j', hj', hj'Eq⟩ := List.mem_iff_getElem.mp hnd'Mem
    have hj'Sz : j' < g.nodes.size := Array.length_toList (xs := g.nodes) ▸ hj'
    have hndEq : g.nodes[j']'hj'Sz = nd' := hj'Eq
    have hjEqJ' : j = j' := unique_node_index_of_outputId hwf hj hj'Sz hvOut
      (by rw [hndEq]; exact List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩)
    subst hjEqJ'; subst hndEq
    obtain ⟨k1, hk1, hk1Eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨k2, hk2, hk2Eq⟩ := List.mem_iff_getElem.mp ho'Mem
    have hkEq : k1 = k2 := list_nodup_getElem_inj (node_outputIds_nodup hwf hj)
      (by rw [IRNode.outputIds, List.length_map]; exact hk1)
      (by rw [IRNode.outputIds, List.length_map]; exact hk2)
      (by simp only [IRNode.outputIds, List.getElem_map, hk1Eq, hk2Eq, ho'Id])
    subst hkEq; exact congrArg Prod.snd (hk1Eq.symm.trans hk2Eq)

theorem valueType_eq_of_soleProducer {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) {v : ValueId} {ty1 ty2 : TensorType}
    (hOut : g.nodes[j].outputs.toList = [(v, ty1)])
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 :=
  valueType?_of_mem_node_outputs hwf hj (by rw [hOut]; exact List.mem_cons_self ..) hVT

theorem lookupAll_cons_elim {α : Type} {env : Env α} {id : ValueId} {rest : List ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env (id :: rest) = some vals) :
    ∃ v vs, env id = some v ∧ lookupAll env rest = some vs ∧ vals = v :: vs := by
  unfold lookupAll at h
  cases h1 : env id with
  | none => rw [h1] at h; cases h
  | some v => cases h2 : lookupAll env rest with
    | none => rw [h1, h2] at h; cases h
    | some vs => rw [h1, h2] at h; cases h; exact ⟨v, vs, rfl, rfl, rfl⟩

theorem lookupAll_one_elim {α : Type} {env : Env α} {id : ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env [id] = some vals) :
    ∃ v, env id = some v ∧ vals = [v] := by
  obtain ⟨v, _, h1, h2, rfl⟩ := lookupAll_cons_elim h; cases h2; exact ⟨v, h1, rfl⟩

theorem lookupAll_two_elim {α : Type} {env : Env α} {a b : ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env [a, b] = some vals) :
    ∃ va vb, env a = some va ∧ env b = some vb ∧ vals = [va, vb] := by
  obtain ⟨va, _, h1, h2, rfl⟩ := lookupAll_cons_elim h
  obtain ⟨vb, h3, rfl⟩ := lookupAll_one_elim h2; exact ⟨va, vb, h1, h3, rfl⟩

theorem evalNode_elim {Op α : Type} {sem : OpSemantics Op α} {env envAfter : Env α}
    {nd : IRNode Op} (h : evalNode sem env nd = some envAfter) :
    ∃ inVals outVals, lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) = some outVals ∧
      shapesMatch nd.outputs.toList outVals = true ∧ envAfter = bindOutputs env nd.outputs.toList outVals := by
  unfold evalNode at h
  cases hlu : lookupAll env nd.inputs.toList with
  | none => rw [hlu] at h; cases h
  | some inVals =>
    rw [hlu] at h; dsimp only at h
    cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
    | none => rw [hop] at h; cases h
    | some outVals =>
      rw [hop] at h; dsimp only at h; obtain ⟨hsm, h⟩ := option_ite_some_none h; cases h
      exact ⟨inVals, outVals, rfl, hop, hsm, rfl⟩

theorem evalNode_singleOut_elim {Op α : Type} {sem : OpSemantics Op α} {env envAfter : Env α}
    {nd : IRNode Op} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs.toList = [(outId, outTy)]) (h : evalNode sem env nd = some envAfter) :
    ∃ inVals y, lookupAll env nd.inputs.toList = some inVals ∧ sem.evalOp nd.op inVals [outTy] = some [y] ∧
      shapesMatch [(outId, outTy)] [y] = true ∧ envAfter = bindOutputs env [(outId, outTy)] [y] := by
  obtain ⟨inVals, outVals, hlu, hop, hsm, hEq⟩ := evalNode_elim h
  rw [hOut] at hop hsm hEq
  rcases outVals with _ | ⟨y, _ | _⟩
  · cases hsm
  · exact ⟨inVals, y, hlu, hop, hsm, hEq⟩
  · unfold shapesMatch at hsm; simp only [Bool.and_eq_true] at hsm; cases hsm.2

theorem evalNode_singleOut_intro {Op α : Type} {sem : OpSemantics Op α} {env : Env α}
    {nd : IRNode Op} {outId : ValueId} {outTy : TensorType}
    {inVals : List (TensorVal α)} {y : TensorVal α}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hlu : lookupAll env nd.inputs.toList = some inVals)
    (hop : sem.evalOp nd.op inVals [outTy] = some [y])
    (hsm : shapesMatch [(outId, outTy)] [y] = true) :
    evalNode sem env nd = some (bindOutputs env [(outId, outTy)] [y]) := by
  unfold evalNode; rw [hlu, hOut]; simp only [List.map_cons, List.map_nil, hop, hsm, ↓reduceIte]

theorem evalNodes_take_const_at_j {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α}
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {cid : ValueId} {cTy : TensorType}
    (hJIn : (g.nodes[j]'(Nat.lt_trans hj hidx)).inputs.toList = [])
    (hJOut : (g.nodes[j]'(Nat.lt_trans hj hidx)).outputs.toList = [(cid, cTy)])
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx) :
    ∃ tc, envIdx cid = some tc ∧ sem.evalOp (g.nodes[j]'(Nat.lt_trans hj hidx)).op [] [cTy] = some [tc] := by
  obtain ⟨ins, tc, hlu, hEnv, hop⟩ := evalNodes_take_node_at_j sem hwf hj hidx hJOut hevPre
  rw [hJIn] at hlu; cases hlu; exact ⟨tc, hEnv, hop⟩

theorem rewriteNodeInPlace_size {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes.size = g.nodes.size :=
  Array.size_modify

theorem rewriteNodeInPlace_getElem {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    {k : Nat} (hk : k < (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes.size) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes[k]'hk =
      if fIdx = k then
        { g.nodes[k]'(rewriteNodeInPlace_size g fIdx newOp newInputs newName? ▸ hk) with
          name := newName?.getD (g.nodes[k]'(rewriteNodeInPlace_size g fIdx newOp newInputs newName? ▸ hk)).name
          op := newOp
          inputs := newInputs }
      else g.nodes[k]'(rewriteNodeInPlace_size g fIdx newOp newInputs newName? ▸ hk) := by
  have hkSz : k < g.nodes.size := rewriteNodeInPlace_size g fIdx newOp newInputs newName? ▸ hk
  change (g.nodes.modify fIdx _)[k]'(Array.size_modify.symm ▸ hkSz) = _
  rw [Array.getElem_modify]

theorem evalNodes_agree_on {Op α : Type} (sem : OpSemantics Op α)
    (S : List ValueId) (nodes : List (IRNode Op)) (env1 env2 final1 : Env α)
    (hagree : ∀ v ∈ S, env2 v = env1 v)
    (hInS : ∀ nd ∈ nodes, ∀ v ∈ nd.inputs.toList, v ∈ S)
    (hev : evalNodes sem env1 nodes = some final1) :
    ∃ final2, evalNodes sem env2 nodes = some final2 ∧ ∀ v ∈ S, final2 v = final1 v := by
  induction nodes generalizing env1 env2 with
  | nil => simp only [evalNodes, Option.some.injEq] at hev ⊢; subst hev; exact ⟨env2, rfl, hagree⟩
  | cons nd rest ih =>
    simp only [evalNodes] at hev ⊢
    cases hnd1 : evalNode sem env1 nd with
    | none => rw [hnd1] at hev; cases hev
    | some env1' =>
      rw [hnd1] at hev; dsimp only at hev
      obtain ⟨inVals, outVals, hlu, hop, hsm, rfl⟩ := evalNode_elim hnd1
      have hnd2 : evalNode sem env2 nd = some (bindOutputs env2 nd.outputs.toList outVals) := by
        unfold evalNode
        rw [lookupAll_congr (fun v hv => hagree v (hInS nd (List.mem_cons_self ..) v hv)), hlu]
        simp only [hop, hsm, ↓reduceIte]
      rw [hnd2]
      exact ih _ _
        (fun v hv => bindOutputs_agree env1 env2 nd.outputs.toList outVals v (hagree v hv))
        (fun m hm => hInS m (List.mem_cons_of_mem _ hm)) hev

theorem nodup_insert_middle {α : Type} {l1 l2 m : List α}
    (h12 : (l1 ++ l2).Nodup) (hm : m.Nodup)
    (hdisj : ∀ x ∈ m, x ∉ l1 ++ l2) :
    (l1 ++ m ++ l2).Nodup := by
  rw [List.append_assoc, List.nodup_append]
  have h12' := List.nodup_append.mp h12
  refine ⟨h12'.1, List.nodup_append.mpr ⟨hm, h12'.2.1, fun x hx y hy heq => by
    subst heq; exact hdisj x hx (List.mem_append_right _ hy)⟩, fun x hx y hy heq => by
    subst heq
    rcases List.mem_append.mp hy with hxm | hx2
    · exact hdisj x hxm (List.mem_append_left _ hx)
    · exact h12'.2.2 x hx x hx2 rfl⟩

theorem insertBeforeAndRewrite_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op)
    (hOutSame : newNd.outputs = g.nodes[idx].outputs)
    (hPreNoIn : ∀ p ∈ prefixNodes, p.inputs.toList = [])
    (hPreNodup : (prefixNodes.flatMap IRNode.outputIds).Nodup)
    (hPreFresh : ∀ v ∈ prefixNodes.flatMap IRNode.outputIds, v ∉ g.allDefinedIds)
    (hPrePos : ∀ p ∈ prefixNodes, ∀ o ∈ p.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hNewIn : ∀ v ∈ newNd.inputs.toList, v ∈ g.allDefinedIdsBefore idx ++ prefixNodes.flatMap IRNode.outputIds) :
    WellFormed { g with nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } := by
  let nodes' := g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)
  have hlenTake : (g.nodes.toList.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  have hnewOutIds : newNd.outputIds = g.nodes[idx].outputIds := by unfold IRNode.outputIds; rw [hOutSame]
  have hsplitG : g.nodes.toList = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) :=
    list_split_at (l := g.nodes.toList) (Array.length_toList (xs := g.nodes) ▸ hidx)
  have hallG : g.allDefinedIds =
      g.allDefinedIdsBefore idx ++ ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
    rw [congrArg (List.flatMap IRNode.outputIds) hsplitG, List.flatMap_append, List.flatMap_append, List.append_assoc, List.append_assoc]
  have hallG' : ({ g with nodes := nodes'.toArray } : SSAGraph Op).allDefinedIds =
      g.allDefinedIdsBefore idx ++ prefixNodes.flatMap IRNode.outputIds ++
      ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore nodes'
    simp only [SSAGraph.inputIds, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, hnewOutIds]
  refine ⟨hwf.inputsDense, hwf.inputsPositive,
    hallG' ▸ nodup_insert_middle (hallG ▸ hwf.uniqueIds) hPreNodup (fun x hx hmem => hPreFresh x hx (hallG.symm ▸ hmem)), ?_, ?_, ?_⟩
  · intro k hk v hv
    have hk' : k < nodes'.length := List.size_toArray ▸ hk
    have hv' : v ∈ nodes'[k].inputs.toList := List.getElem_toArray hk ▸ hv
    change v ∈ g.inputIds ++ (nodes'.take k).flatMap IRNode.outputIds
    by_cases hlt : k < idx
    · have hkTake : k < (g.nodes.toList.take idx).length := hlenTake.symm ▸ hlt
      rw [show nodes'[k] = g.nodes[k]'(Nat.lt_trans hlt hidx) by simp only [nodes', List.append_assoc]; rw [List.getElem_append_left hkTake, List.getElem_take]; rfl] at hv'
      rw [show nodes'.take k = g.nodes.toList.take k by simp only [nodes', List.append_assoc]; rw [List.take_append_of_le_length (Nat.le_of_lt hkTake), List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]]
      exact hwf.defBeforeUse k (Nat.lt_trans hlt hidx) v hv'
    · have hgeIdx : idx ≤ k := Nat.le_of_not_lt hlt
      have hgeTake : (g.nodes.toList.take idx).length ≤ k := hlenTake.symm ▸ hgeIdx
      by_cases hpre : k < idx + prefixNodes.length
      · have hsubLt : k - idx < prefixNodes.length := Nat.sub_lt_left_of_lt_add hgeIdx hpre
        rw [show nodes'[k] = prefixNodes[k - idx]'hsubLt by simp only [nodes', List.append_assoc]; rw [List.getElem_append_right hgeTake, List.getElem_append_left (hlenTake.symm ▸ hsubLt)]; simp only [hlenTake],
            hPreNoIn _ (List.getElem_mem _)] at hv'; cases hv'
      · have hgeSum : idx + prefixNodes.length ≤ k := Nat.le_of_not_lt hpre
        by_cases heq : k = idx + prefixNodes.length
        · subst heq
          rw [show nodes'[idx + prefixNodes.length] = newNd by
            simp only [nodes', List.append_assoc]
            rw [List.getElem_append_right hgeTake, List.getElem_append_right (by rw [hlenTake, Nat.add_sub_cancel_left]; exact Nat.le_refl _),
                List.getElem_append_left (by rw [hlenTake, Nat.add_sub_cancel_left, Nat.sub_self]; exact Nat.zero_lt_one)]
            simp only [hlenTake, Nat.add_sub_cancel_left, Nat.sub_self, List.getElem_singleton]] at hv'
          rw [show nodes'.take (idx + prefixNodes.length) = g.nodes.toList.take idx ++ prefixNodes by
            simp only [nodes', List.append_assoc]
            rw [List.take_append, List.take_of_length_le hgeTake, hlenTake, Nat.add_sub_cancel_left, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)],
            List.flatMap_append, ← List.append_assoc]; exact hNewIn v hv'
        · have hgePre : prefixNodes.length ≤ k - idx := Nat.le_sub_of_add_le' hgeSum
          let k0 := k - prefixNodes.length
          have hidxLtK0 : idx < k0 := Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_ne hgeSum (Ne.symm heq))
          have hsubShift : k - idx - prefixNodes.length = k0 - idx := Nat.sub_right_comm k idx prefixNodes.length
          have hk0Lt : k0 < g.nodes.size := Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_add_left _ _) hgeSum)
            ((by simp only [nodes', List.length_append, hlenTake, List.length_singleton, List.length_drop, Array.length_toList]
                 rw [Nat.add_right_comm idx prefixNodes.length 1, Nat.add_right_comm (idx + 1) prefixNodes.length, Nat.add_sub_cancel' hidx, Nat.add_comm] : nodes'.length = prefixNodes.length + g.nodes.size) ▸ hk')
          have h1Le : 1 ≤ k0 - idx := Nat.sub_pos_of_lt hidxLtK0
          rw [show nodes'[k] = g.nodes[k0] by
            simp only [nodes', List.append_assoc]
            rw [List.getElem_append_right hgeTake, List.getElem_append_right (hlenTake.symm ▸ hgePre),
                List.getElem_append_right (by rw [hlenTake, List.length_singleton, hsubShift]; exact h1Le)]
            simp only [hlenTake, List.length_singleton, List.getElem_drop,
              show idx + 1 + (k - idx - prefixNodes.length - 1) = k0 by rw [hsubShift, Nat.add_assoc, Nat.add_sub_cancel' h1Le, Nat.add_sub_cancel' (Nat.le_of_lt hidxLtK0)]]; rfl] at hv'
          have hdef0 := hwf.defBeforeUse k0 hk0Lt v hv'
          unfold SSAGraph.allDefinedIdsBefore at hdef0
          rw [show g.nodes.toList.take k0 = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) by
            rw [congrArg (List.take k0) hsplitG]
            simp only [List.append_assoc, List.take_append, List.take_of_length_le (hlenTake.symm ▸ Nat.le_of_lt hidxLtK0),
              hlenTake, List.take_of_length_le (show ([g.nodes[idx]] : List (IRNode Op)).length ≤ k0 - idx from h1Le), List.length_singleton]] at hdef0
          rw [show nodes'.take k = g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) by
            simp only [nodes', List.append_assoc, List.take_append, List.take_of_length_le hgeTake, hlenTake,
              List.take_of_length_le hgePre, hsubShift, List.take_of_length_le (show ([newNd] : List (IRNode Op)).length ≤ k0 - idx from h1Le), List.length_singleton]]
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, hnewOutIds] at hdef0 ⊢
          rcases hdef0 with h0 | ((h1 | h2) | h3)
          · exact Or.inl h0
          · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr h3)
  · intro k hk o ho d hd
    have hmem : nodes'[k]'(List.size_toArray ▸ hk) ∈ nodes' := List.getElem_mem _
    have ho' : o ∈ (nodes'[k]'(List.size_toArray ▸ hk)).outputs.toList := List.getElem_toArray hk ▸ ho
    simp only [nodes', List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((hTake | hPre) | hNew) | hDrop
    · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hTake); exact hwf.nodeOutputsPositive j (Array.length_toList (xs := g.nodes) ▸ hj) o (hjEq.symm ▸ ho') d hd
    · exact hPrePos _ hPre o ho' d hd
    · exact hwf.nodeOutputsPositive idx hidx o (by rw [← hOutSame, ← hNew]; exact ho') d hd
    · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hDrop); exact hwf.nodeOutputsPositive j (Array.length_toList (xs := g.nodes) ▸ hj) o (hjEq.symm ▸ ho') d hd
  · intro v hv; have hvG := hwf.outputsValid v hv; rw [hallG] at hvG; rw [hallG']
    simp only [List.mem_append] at hvG ⊢; exact hvG.imp Or.inl id

theorem insertBeforeAndRewrite_preservesSem_at {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op) (env : Env α)
    (hstep : ∀ (envIdx envAfter : Env α), inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx → evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ envPre' envAfter', evalNodes sem envIdx prefixNodes = some envPre' ∧ evalNode sem envPre' newNd = some envAfter' ∧
        (∀ v ∈ g.allDefinedIds, envAfter' v = envAfter v))
    (outs : List (TensorVal α)) (hout : evalGraphOutputs sem g env = some outs) :
    evalGraphOutputs sem { g with nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } env = some outs := by
  unfold evalGraphOutputs evalGraph at hout ⊢
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => rw [hInMatch] at hout; cases hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout ⊢
    cases hev : evalNodes sem env g.nodes.toList with | none => rw [hev] at hout; cases hout | some final1 =>
    rw [hev] at hout; dsimp only at hout
    rw [list_split_at (l := g.nodes.toList) (Array.length_toList (xs := g.nodes) ▸ hidx), evalNodes_append, evalNodes_append] at hev
    simp only [evalNodes_append]
    cases hevPre : evalNodes sem env (g.nodes.toList.take idx) with | none => rw [hevPre] at hev; cases hev | some envIdx =>
    rw [hevPre] at hev; dsimp only at hev
    cases hevI : evalNode sem envIdx g.nodes[idx] with
    | none => simp only [evalNodes, Array.getElem_toList, hevI] at hev; cases hev
    | some envAfter =>
    simp only [evalNodes, Array.getElem_toList, hevI] at hev
    obtain ⟨envPre', envAfter', hPreEv, hNewEv, hAgree⟩ := hstep envIdx envAfter hInMatch hevPre hevI
    simp only [hPreEv, evalNodes, hNewEv]
    have hDropIn : ∀ nd ∈ g.nodes.toList.drop (idx + 1), ∀ v ∈ nd.inputs.toList, v ∈ g.allDefinedIds := fun nd hnd v hv => by
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hnd)
      exact allDefinedIdsBefore_sub_all (hwf.defBeforeUse j (Array.length_toList (xs := g.nodes) ▸ hj) v (hjEq.symm ▸ hv))
    obtain ⟨final2, hev2, hFinalAgree⟩ := evalNodes_agree_on sem g.allDefinedIds (g.nodes.toList.drop (idx + 1)) envAfter envAfter' final1 hAgree hDropIn hev
    simp only [hev2]; rw [lookupAll_congr (fun v hv => hFinalAgree v (hwf.outputsValid v hv))]; exact hout

theorem insertBeforeAndRewrite_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op)
    (hstep : ∀ (env envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ envPre' envAfter',
        evalNodes sem envIdx prefixNodes = some envPre' ∧
        evalNode sem envPre' newNd = some envAfter' ∧
        (∀ v ∈ g.allDefinedIds, envAfter' v = envAfter v)) :
    SemRefines sem g { g with
      nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } :=
  fun env outs hout => insertBeforeAndRewrite_preservesSem_at sem hwf hidx prefixNodes newNd env (hstep env) outs hout

theorem isChannelBiasShapeCore_elim {bSh cSh : Array Nat}
    (h : isChannelBiasShapeCore bSh cSh = true) :
    cSh[1]! > 0 ∧ shapeProd bSh.toList = cSh[1]! ∧ (cSh.size = 2 ∨ cSh.size = 4) := by
  unfold isChannelBiasShapeCore at h
  cases h2 : (cSh.size == 2) with
  | true =>
    simp only [h2, ↓reduceIte] at h
    cases hc : (cSh[1]! == 0) with | true => rw [hc] at h; cases h | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
    refine ⟨Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp hc), ?_, Or.inl (beq_iff_eq.mp h2)⟩
    rcases h with (rfl | rfl) | ⟨hc1, hEmp⟩
    · exact shapeProd_1d_eq _
    · simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    · rw [hEmp, hc1]; rfl
  | false =>
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    cases h4 : (cSh.size == 4) with | false => rw [h4] at h; cases h | true =>
    simp only [h4, ↓reduceIte] at h
    cases hc : (cSh[1]! == 0) with | true => rw [hc] at h; cases h | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
    refine ⟨Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp hc), ?_, Or.inr (beq_iff_eq.mp h4)⟩
    rcases h with (rfl | rfl) | ⟨hc1, (hEmp | rfl) | rfl⟩
    · simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    · simp only [shapeProd, Nat.mul_one]
    · rw [hEmp, hc1]; rfl
    · rw [hc1]; rfl
    · rw [hc1]; rfl

theorem inputShapesMatch_typed {α : Type} {env : Env α}
    {ins : List (ValueId × String × TensorType)}
    (h : inputShapesMatch env ins = true)
    {v : ValueId} {nm : String} {ty : TensorType} (hmem : (v, nm, ty) ∈ ins) :
    ∃ t, env v = some t ∧ t.shape = ty.shape.toList := by
  induction ins with
  | nil => cases hmem
  | cons e rest ih =>
    rcases e with ⟨vid, enm, ety⟩; unfold inputShapesMatch at h
    cases he : env vid with
    | none => rw [he] at h; cases h
    | some t =>
      simp only [he, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hmem with hEq | hRest
      · cases hEq; exact ⟨t, he, h.1⟩
      · exact ih h.2 hRest

theorem bindOutputs_typed_of_shapesMatch {α : Type} (env : Env α)
    (os : List (ValueId × TensorType)) (ts : List (TensorVal α))
    (hnd : (os.map Prod.fst).Nodup) (hsm : shapesMatch os ts = true)
    {v : ValueId} {ty : TensorType} (hmem : (v, ty) ∈ os) :
    ∃ t, bindOutputs env os ts v = some t ∧ t.shape = ty.shape.toList := by
  induction os generalizing env ts with
  | nil => cases hmem
  | cons o rest ih =>
    cases ts with
    | nil => cases hsm
    | cons t ts' =>
      rcases o with ⟨oid, oty⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [bindOutputs]
      rcases List.mem_cons.mp hmem with hEq | hRest
      · cases hEq
        rw [bindOutputs_not_mem (Env.set env v t) rest ts' v
          (fun o' ho' heq => hnd.1 (List.mem_map.mpr ⟨o', ho', heq⟩))]
        exact ⟨t, by simp only [Env.set, beq_self_eq_true, ↓reduceIte], hsm.1⟩
      · exact ih (Env.set env oid t) ts' hnd.2 hsm.2 hRest

theorem valueType?_of_mem_inputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {v : ValueId} {nm : String} {ty1 ty2 : TensorType}
    (hmem : (v, nm, ty1) ∈ g.inputs.toList) (hVT : g.valueType? v = some ty2) : ty1 = ty2 := by
  unfold SSAGraph.valueType? at hVT
  cases hFind : g.inputs.find? (fun e => e.1 == v) with
  | none =>
    have hnone := Array.find?_eq_none.mp hFind (v, nm, ty1) (Array.mem_def.mpr hmem)
    exact absurd (beq_self_eq_true v) hnone
  | some e =>
    rw [hFind] at hVT; simp only [Option.some.injEq] at hVT
    have heMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hFind)
    have heId : e.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × String × TensorType => x.1 == v) hFind)
    obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp heMem
    have hInNd : (g.inputs.toList.map Prod.fst).Nodup := (List.nodup_append.mp hwf.uniqueIds).1
    have hiEq : i1 = i2 := list_nodup_getElem_inj hInNd
      (by rw [List.length_map]; exact hi1) (by rw [List.length_map]; exact hi2)
      (by simp only [List.getElem_map, hi1Eq, hi2Eq, heId])
    subst hiEq; rw [← hi1Eq.symm.trans hi2Eq] at hVT; exact hVT

theorem evalNodes_take_typed {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α} {idx : Nat}
    (_hidx : idx ≤ g.nodes.size)
    (hIn : inputShapesMatch env g.inputs.toList = true)
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx)
    {v : ValueId} {ty : TensorType} {t : TensorVal α}
    (hDef : v ∈ g.allDefinedIdsBefore idx)
    (hVT : g.valueType? v = some ty) (hEnv : envIdx v = some t) :
    t.shape = ty.shape.toList := by
  unfold SSAGraph.allDefinedIdsBefore at hDef
  rcases List.mem_append.mp hDef with hvIn | hvNd
  · obtain ⟨⟨vid, nm, ty1⟩, hmem, hvid⟩ := List.mem_map.mp hvIn
    dsimp only at hvid; subst vid
    have hTyEq : ty1 = ty := valueType?_of_mem_inputs hwf hmem hVT; subst hTyEq
    have hnotTake : v ∉ (g.nodes.toList.take idx).flatMap IRNode.outputIds := fun hmemTake =>
      nodup_append_disjoint hwf.uniqueIds v hvIn ((sublist_flatMap IRNode.outputIds (List.take_sublist idx _)).subset hmemTake)
    rw [evalNodes_not_mem_preserved sem _ _ _ v hnotTake hevPre] at hEnv
    obtain ⟨t0, ht0, hsh0⟩ := inputShapesMatch_typed hIn hmem
    rw [ht0] at hEnv; cases hEnv; exact hsh0
  · obtain ⟨nd, hndTake, hvOut⟩ := List.mem_flatMap.mp hvNd
    obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hndTake
    obtain ⟨hjLt, hjSz⟩ := Nat.lt_min.mp (List.length_take ▸ hjTake)
    have hndEq : g.nodes[j]'hjSz = nd := (List.getElem_take (h := hjTake)).symm.trans hjEq
    subst hndEq
    obtain ⟨⟨vid, ty1⟩, hoMem, hvid⟩ := List.mem_map.mp hvOut
    dsimp only at hvid; subst vid
    have hTyEq : ty1 = ty := valueType?_of_mem_node_outputs hwf hjSz hoMem hVT; subst hTyEq
    have hsplitPre : g.nodes.toList.take idx =
        g.nodes.toList.take j ++ [g.nodes[j]] ++ (g.nodes.toList.take idx).drop (j + 1) := by
      have hsp := list_split_at (l := g.nodes.toList.take idx) hjTake
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjLt), List.getElem_take] at hsp
      exact hsp
    rw [hsplitPre, evalNodes_append, evalNodes_append] at hevPre
    cases hevJPre : evalNodes sem env (g.nodes.toList.take j) with
    | none => rw [hevJPre] at hevPre; cases hevPre
    | some envJ =>
      rw [hevJPre] at hevPre; dsimp only at hevPre
      cases hevJNd : evalNode sem envJ g.nodes[j] with
      | none => unfold evalNodes at hevPre; rw [hevJNd] at hevPre; cases hevPre
      | some envAfterJ =>
        simp only [evalNodes, hevJNd] at hevPre
        have hnodupJ : (g.allDefinedIdsBefore (j + 1) ++
            (g.nodes.toList.drop (j + 1)).flatMap IRNode.outputIds).Nodup := by
          rw [← allDefinedIds_split g (j + 1)]; exact hwf.uniqueIds
        have hsubMid : ((g.nodes.toList.take idx).drop (j + 1)).Sublist (g.nodes.toList.drop (j + 1)) := by
          rw [List.drop_take]; exact List.take_sublist _ _
        have hnotDrop : v ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds := fun hmemD =>
          nodup_append_disjoint hnodupJ v
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.nodes[j],
              getElem_mem_take_of_lt (Nat.lt_succ_self j) hjSz, hvOut⟩))
            ((sublist_flatMap IRNode.outputIds hsubMid).subset hmemD)
        rw [evalNodes_not_mem_preserved sem _ _ _ v hnotDrop hevPre] at hEnv
        obtain ⟨_, outVals, _, _, hsm, rfl⟩ := evalNode_elim hevJNd
        obtain ⟨t0, ht0, hsh0⟩ := bindOutputs_typed_of_shapesMatch envJ _ outVals (node_outputIds_nodup hwf hjSz) hsm hoMem
        rw [ht0] at hEnv; cases hEnv; exact hsh0

theorem valueType?_isSome_of_mem_allDefinedIds {Op : Type} {g : SSAGraph Op}
    {v : ValueId} (hv : v ∈ g.allDefinedIds) : (g.valueType? v).isSome = true := by
  unfold SSAGraph.valueType?
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some _ => rfl
  | none =>
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
    rcases List.mem_append.mp hv with hvIn | hvNd
    · obtain ⟨e, heMem, heId⟩ := List.mem_map.mp hvIn
      have hnone := Array.find?_eq_none.mp hIn e (Array.mem_def.mpr heMem)
      exact absurd (beq_iff_eq.mpr heId) hnone
    · obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hvNd
      obtain ⟨o, hoMem, hoId⟩ := List.mem_map.mp hvOut
      rw [← Array.findSome?_toList]
      cases hfs : g.nodes.toList.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) with
      | some _ => rfl
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp hfs nd hndMem
        cases hof : nd.outputs.find? (fun o => o.1 == v) with
        | some _ => rw [hof] at hnone; cases hnone
        | none =>
          have hno := Array.find?_eq_none.mp hof o (Array.mem_def.mpr hoMem)
          exact absurd (beq_iff_eq.mpr hoId) hno

theorem dce_rewriteNodeInPlace_sem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} {idx : Nat} (hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (hwfR : WellFormed (rewriteNodeInPlace g idx newOp newInputs newName?))
    (hstep : ∀ (env envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      evalNode sem envIdx { g.nodes[idx] with
        name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs } = some envAfter) :
    SemRefines sem g (dce (rewriteNodeInPlace g idx newOp newInputs newName?)) :=
  semRefines_trans sem
    (rewriteNodeInPlace_preservesSem sem hidx newOp newInputs newName? hstep)
    (evalGraph_dce sem _ hwfR)

theorem fuseConvActCore_fst_eq (g : SSAGraph CoreOp) :
    (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) := by
  unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]

theorem valueType?_some_of_mem_before {Op : Type} {g : SSAGraph Op} {idx : Nat} {v : ValueId}
    (hv : v ∈ g.allDefinedIdsBefore idx) : ∃ ty, g.valueType? v = some ty := by
  have hs := valueType?_isSome_of_mem_allDefinedIds (allDefinedIdsBefore_sub_all hv)
  cases h : g.valueType? v with | none => rw [h] at hs; cases hs | some ty => exact ⟨ty, rfl⟩

theorem findSoleProducerBefore_of_unique {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j limit : Nat} (hjLt : j < limit) (hjSz : j < g.nodes.size)
    {v : ValueId} {ty : TensorType} (hOut : g.nodes[j].outputs.toList = [(v, ty)]) :
    findSoleProducerBefore g.nodes.toList limit v = some g.nodes[j] := by
  unfold findSoleProducerBefore
  have hjTake : j < (g.nodes.toList.take limit).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjLt, hjSz⟩
  have hget : (g.nodes.toList.take limit)[j]'hjTake = g.nodes[j] := List.getElem_take
  cases hf : (g.nodes.toList.take limit).find? (fun nd =>
      match nd.outputs.toList with | [(vid, _)] => vid == v | _ => false) with
  | none =>
    have hnone := List.find?_eq_none.mp hf g.nodes[j] (hget ▸ List.getElem_mem hjTake)
    rw [hOut] at hnone; exact absurd (beq_self_eq_true v) hnone
  | some nd' =>
    have hpred' := List.find?_some hf
    obtain ⟨j', hj'Take, hj'Eq⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
    have hj'Sz : j' < g.nodes.size := (Nat.lt_min.mp (List.length_take ▸ hj'Take)).2
    have hnd'Eq : g.nodes[j'] = nd' := (List.getElem_take (h := hj'Take)).symm.trans hj'Eq
    have hvOut' : v ∈ nd'.outputIds := by
      rcases ho : nd'.outputs.toList with _ | ⟨⟨vid, oty⟩, _ | _⟩
      · rw [ho] at hpred'; cases hpred'
      · rw [ho] at hpred'; unfold IRNode.outputIds; rw [ho, beq_iff_eq.mp hpred']; exact List.mem_cons_self ..
      · rw [ho] at hpred'; cases hpred'
    have hjEqJ' : j = j' := unique_node_index_of_outputId hwf hjSz hj'Sz
      (by unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..) (hnd'Eq.symm ▸ hvOut')
    subst hjEqJ'; exact hf.trans (congrArg some hnd'Eq.symm)

theorem findSoleProducerBefore_rewriteNodeInPlace_of_ne {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {fIdx k : Nat}
    {newOp : Op} {newInputs : Array ValueId} {newName? : Option String}
    {v : ValueId} {nd : IRNode Op}
    (hfp : findSoleProducerBefore (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes.toList k v = some nd)
    (hne : ∀ (hfSz : fIdx < g.nodes.size),
      nd ≠ { g.nodes[fIdx]'hfSz with
        name := newName?.getD (g.nodes[fIdx]'hfSz).name, op := newOp, inputs := newInputs }) :
    findSoleProducerBefore g.nodes.toList k v = some nd := by
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
  have hjSz : j < g.nodes.size := rewriteNodeInPlace_size g fIdx newOp newInputs newName? ▸ hjLen
  have hndEq := (rewriteNodeInPlace_getElem g fIdx newOp newInputs newName?
    (k := j) (rewriteNodeInPlace_size g fIdx newOp newInputs newName? ▸ hjSz)).symm.trans hgetJ'
  by_cases hje : fIdx = j
  · subst hje; simp only [↓reduceIte] at hndEq; exact absurd hndEq.symm (hne hjSz)
  · simp only [hje, ↓reduceIte] at hndEq
    rw [← hndEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (hndEq.symm ▸ hJOut')

theorem dceNodes_sublist_f {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    (dceNodes nodes needed).1.Sublist nodes := by
  induction nodes with
  | nil => exact List.Sublist.slnil
  | cons nd rest ih =>
    unfold dceNodes; dsimp only
    cases nd.outputs.toList.any (fun o => List.elem o.1 (dceNodes rest needed).2) with
    | true => exact List.Sublist.cons_cons nd ih
    | false => exact List.Sublist.cons nd ih

theorem sublist_lift_pair {α : Type} {xs ys : List α} (hsub : xs.Sublist ys) :
    ∀ {j k : Nat} (hj : j < k) (hk : k < xs.length),
      ∃ j' k', ∃ (hjk' : j' < k') (hk' : k' < ys.length),
        ys[j']'(Nat.lt_trans hjk' hk') = xs[j]'(Nat.lt_trans hj hk) ∧ ys[k']'hk' = xs[k]'hk := by
  induction hsub with
  | slnil => intro j k _ hk; exact False.elim (Nat.not_lt_zero _ hk)
  | @cons a l1 l2 _ ih =>
    intro j k hj hk
    obtain ⟨j', k', hjk', hk', heqJ, heqK⟩ := ih hj hk
    exact ⟨j' + 1, k' + 1, Nat.succ_lt_succ hjk', Nat.succ_lt_succ hk', heqJ, heqK⟩
  | @cons_cons l1 l2 a hsub' ih =>
    intro j k hj hk
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hj)
    | succ k1 =>
      cases j with
      | zero =>
        obtain ⟨k', hk', heqK⟩ := List.mem_iff_getElem.mp (hsub'.subset (List.getElem_mem (Nat.lt_of_succ_lt_succ hk)))
        exact ⟨0, k' + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk', rfl, heqK⟩
      | succ j1 =>
        obtain ⟨j', k', hjk', hk', heqJ, heqK⟩ := ih (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
        exact ⟨j' + 1, k' + 1, Nat.succ_lt_succ hjk', Nat.succ_lt_succ hk', heqJ, heqK⟩

theorem valueType?_dce_eq {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {v : ValueId} {ty : TensorType} (h : (dce g).valueType? v = some ty) :
    g.valueType? v = some ty := by
  unfold dce at h; unfold SSAGraph.valueType? at h ⊢; dsimp only at h ⊢
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e => rw [hIn] at h; exact h
  | none =>
    rw [hIn] at h; rw [← Array.findSome?_toList] at h
    obtain ⟨nd, hndMem, hmap⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o, hoFind, rfl⟩ := hmap
    have hoMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hoFind)
    have hoId : o.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) hoFind)
    have hndMemG : nd ∈ g.nodes.toList := (dceNodes_sublist_f _ _).subset (List.toList_toArray ▸ hndMem)
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hndMemG
    have hjSz : j < g.nodes.size := Array.length_toList (xs := g.nodes) ▸ hj
    have hSome := valueType?_isSome_of_mem_allDefinedIds (g := g) (v := v)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨nd, hndMemG, List.mem_map.mpr ⟨o, hoMem, hoId⟩⟩))
    cases hG : g.valueType? v with
    | none => rw [hG] at hSome; cases hSome
    | some tyG =>
      have hoMemJ : (v, o.2) ∈ g.nodes[j].outputs.toList := by
        have : (v, o.2) = o := by cases o; dsimp only at hoId; subst hoId; rfl
        rw [this]; change o ∈ g.nodes.toList[j].outputs.toList; rw [hjEq]; exact hoMem
      have hTyEq : o.2 = tyG := valueType?_of_mem_node_outputs hwf hjSz hoMemJ hG
      unfold SSAGraph.valueType? at hG; rw [hIn] at hG; rw [hTyEq]; exact hG

theorem evalTranspose_shape_eq {α : Type} {perm : Array Nat} {orig tT : TensorVal α}
    (hTr : evalTranspose perm orig = some tT) :
    tT.shape = transposeShape orig.shape perm ∧
    orig.shape.length = perm.size ∧
    (orig.shape.all (· > 0)) = true := by
  unfold evalTranspose at hTr
  obtain ⟨hcond, hTr⟩ := option_ite_some_none hTr
  obtain ⟨_, hTr⟩ := option_dite_some hTr; cases hTr
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  exact ⟨rfl, hcond.1.2.symm, hcond.2⟩

theorem isValidPerm_0132 : isValidPerm #[0, 1, 3, 2] = true := by
  unfold isValidPerm; rw [← Array.all_toList]; rfl

theorem evalTranspose_0132_pos_and_all {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) :
    0 < shapeProd [1, h, r, c] ∧ ([1, h, r, c].all (· > 0)) = true :=
  ⟨shapeProd_dimsToShape4D { c := h, h := r, w := c } ▸ Nat.mul_pos hh (Nat.mul_pos hr hc),
   by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.zero_lt_one, hh, hr, hc⟩⟩

theorem evalTranspose_0132_data_poly {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal α} (hSh : orig.shape = [1, h, r, c])
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) :
    ∃ hTSh : tT.shape = [1, h, c, r],
      ∀ (bi : Fin h) (ci : Fin c) (ri : Fin r),
        tT.data ⟨flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val, hTSh ▸ flatIdx4D_lt { c := h, h := c, w := r } bi ci ri⟩ =
        orig.data ⟨flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val, hSh ▸ flatIdx4D_lt { c := h, h := r, w := c } bi ri ci⟩ := by
  cases orig with | mk oSh oData =>
  dsimp only at hSh; subst hSh; unfold evalTranspose at hTr
  obtain ⟨hPos, hAll⟩ := evalTranspose_0132_pos_and_all hh hr hc
  simp only [isValidPerm_0132, show (#[0, 1, 3, 2] : Array Nat).size == [1, h, r, c].length from rfl,
    hAll, Bool.and_self, ↓reduceIte, hPos, ↓reduceDIte, Option.some.injEq] at hTr
  subst hTr; refine ⟨rfl, fun bi ci ri => ?_⟩
  dsimp only
  simp only [show invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] from rfl,
    show transposeShape [1, h, r, c] #[0, 1, 3, 2] = [1, h, c, r] from rfl,
    unflatten_flatIdx4D { c := h, h := c, w := r } bi ci ri]
  change (if hf : flatIndex [1, h, r, c] [0, bi.val, ri.val, ci.val] < shapeProd [1, h, r, c] then
    oData ⟨flatIndex [1, h, r, c] [0, bi.val, ri.val, ci.val], hf⟩ else _) = _
  simp only [flatIndex_4d { c := h, h := r, w := c } bi.val ri.val ci.val, flatIdx4D_lt { c := h, h := r, w := c } bi ri ci, ↓reduceDIte]

theorem evalTranspose_0132_exists_4D {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    (t : TensorVal α) (hSh : t.shape = [1, h, r, c]) : ∃ tT, evalTranspose #[0, 1, 3, 2] t = some tT := by
  obtain ⟨hPos, hAll⟩ := evalTranspose_0132_pos_and_all hh hr hc
  have hIsSome : (evalTranspose #[0, 1, 3, 2] t).isSome = true := by
    unfold evalTranspose; simp only [hSh, isValidPerm_0132, show (#[0, 1, 3, 2] : Array Nat).size == [1, h, r, c].length from rfl, hAll, Bool.and_self, ↓reduceIte, hPos, ↓reduceDIte, Option.isSome_some]
  exact ⟨(evalTranspose #[0, 1, 3, 2] t).get hIsSome, (Option.some_get hIsSome).symm⟩

theorem ite_eq_ok_some {α β : Type} {c : Bool} {a : Except α (Option β)} {y : β}
    (h : (if c = true then a else pure none) = .ok (some y)) : c = true ∧ a = .ok (some y) := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

theorem ite_false_ok_some {α β : Type} {c : Bool} {a : Except α (Option β)} {y : β}
    (h : (if c = true then pure none else a) = .ok (some y)) : c = false ∧ a = .ok (some y) := by
  cases c with | false => exact ⟨rfl, h⟩ | true => cases h

end Vane.Proofs
