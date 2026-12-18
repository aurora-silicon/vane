module

public import Vane.Spec.FrozenFusion
import all Vane.Conv
import all Vane.IR.Passes.CoreFuse
import all Vane.IR.Passes.HighFuse
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.CoreFuse
import Vane.Proofs.CoreToHwx.Common
import Vane.Proofs.BackendStripDag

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
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Generic Graph-Insertion, Fresh-ID & Producer Helpers
-- ============================================================================

private theorem lt_add_false {a b : Nat} (h : a + b < b) : False :=
  Nat.not_lt_of_ge (Nat.le_add_left b a) h

private theorem none_ne_some {α : Type} {r : α} (h : (none : Option α) = some r) : False := by cases h
private theorem ok_none_ne_ok_some {ε α : Type} {r : α} (h : (pure none : Except ε (Option α)) = .ok (some r)) : False := by cases h
private theorem error_ne_ok {ε α : Type} {e : ε} {r : α} (h : (Except.error e : Except ε α) = .ok r) : False := by cases h

private theorem coreFp16EvalCompute_match5_some {γ : Type} {a : Option NeActOpDesc} {b : Option Vane.Pe.TensorDims}
    {f : (actOp : NeActOpDesc) → (outD : Vane.Pe.TensorDims) → b = some outD → Option γ} {r : γ}
    (h : Vane.Spec.coreFp16EvalCompute.match_5 (fun _ _ => Option γ) a b f (fun _ _ _ => none) = some r) :
    ∃ actOp outD, ∃ hb : b = some outD, a = some actOp ∧ f actOp outD hb = some r := by
  cases a with | none => cases h | some actOp => cases b with | none => cases h | some outD => exact ⟨actOp, outD, rfl, rfl, h⟩

private theorem evalCoreConvVal_match7_some {γ : Type} {a b : Option Vane.Pe.TensorDims} {c : Option ConvActDesc}
    {f : (inD outD : Vane.Pe.TensorDims) → ConvActDesc → a = some inD → b = some outD → Option γ} {r : γ}
    (h : Vane.Spec.evalCoreConvVal.match_7 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ => none) = some r) :
    ∃ inD outD actDesc, ∃ ha : a = some inD, ∃ hb : b = some outD, c = some actDesc ∧ f inD outD actDesc ha hb = some r := by
  cases a with | none => cases h | some inD => cases b with | none => cases h | some outD => cases c with | none => cases h | some actDesc => exact ⟨inD, outD, actDesc, rfl, rfl, rfl, h⟩

private theorem evalCoreConvVal_match7_eq {γ : Type} {a b : Option Vane.Pe.TensorDims} {c : Option ConvActDesc}
    {inD outD : Vane.Pe.TensorDims} {actDesc : ConvActDesc} (ha : a = some inD) (hb : b = some outD) (hc : c = some actDesc)
    (f : (inD' outD' : Vane.Pe.TensorDims) → ConvActDesc → a = some inD' → b = some outD' → Option γ) :
    Vane.Spec.evalCoreConvVal.match_7 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ => none) = f inD outD actDesc ha hb := by
  subst ha hb hc; rfl

private theorem evalCoreMatmulVal_match3_none3 {γ : Type} {a b c : Option Vane.Pe.TensorDims} (hc : c = none)
    (f : (aD bD outD : Vane.Pe.TensorDims) → a = some aD → b = some bD → c = some outD → Option γ) :
    Vane.Spec.evalCoreMatmulVal.match_3 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ _ => none) = none := by
  subst hc; cases a <;> cases b <;> rfl

private theorem evalCoreMatmulVal_match3_eq {γ : Type} {a b c : Option Vane.Pe.TensorDims} {aD bD outD : Vane.Pe.TensorDims}
    (ha : a = some aD) (hb : b = some bD) (hc : c = some outD)
    (f : (aD' bD' outD' : Vane.Pe.TensorDims) → a = some aD' → b = some bD' → c = some outD' → Option γ) :
    Vane.Spec.evalCoreMatmulVal.match_3 (fun _ _ _ => Option γ) a b c f (fun _ _ _ _ _ _ => none) = f aD bD outD ha hb hc := by
  subst ha hb hc; rfl

private theorem rat_ne_of_num {a b : Rat} (h : (a.num == b.num) = false) : a ≠ b :=
  fun he => by subst he; exact Bool.false_ne_true (h.symm.trans (beq_self_eq_true a.num))

private theorem getElem_mem_take_of_lt {α : Type} {xs : List α} {a b : Nat}
    (hab : a < b) (ha : a < xs.length) : xs[a]'ha ∈ xs.take b := by
  have hlt : a < (xs.take b).length := List.length_take ▸ Nat.lt_min.mpr ⟨hab, ha⟩
  exact List.getElem_take (h := hlt) ▸ List.getElem_mem hlt

private theorem getElem_mem_drop_of_le {α : Type} {xs : List α} {b : Nat}
    (hb : b < xs.length) : xs[b]'hb ∈ xs.drop b := by
  have hlt : 0 < (xs.drop b).length := List.length_drop ▸ Nat.sub_pos_of_lt hb
  exact (show (xs.drop b)[0]'hlt = xs[b]'hb by simp only [List.getElem_drop, Nat.add_zero]) ▸ List.getElem_mem hlt

private theorem semRefines_refl {Op α : Type} (sem : OpSemantics Op α) (g : SSAGraph Op) :
    SemRefines sem g g := fun _ _ h => h

private theorem semRefines_trans {Op α : Type} (sem : OpSemantics Op α)
    {g1 g2 g3 : SSAGraph Op} (h1 : SemRefines sem g1 g2) (h2 : SemRefines sem g2 g3) :
    SemRefines sem g1 g3 := fun env outs hout => h2 env outs (h1 env outs hout)

private theorem exceptFuelLoop_ind {Op : Type}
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

private theorem exceptFuelLoop_preserves {Op : Type}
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

private theorem applyRewrites_single_ind {Op : Type} (r : RewriteRule Op)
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

private theorem dce_applyRewrites_single_wf {Op : Type} (r : RewriteRule Op)
    (hwfR : r.PreservesWF) (fuel : Nat) (g : SSAGraph Op) (hwf : WellFormed g) :
    WellFormed (dce (applyRewrites fuel [r] g)) :=
  wellFormed_dce _ (applyRewrites_single_ind r WellFormed (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) hwfR (fun _ _ _ _ => trivial) fuel g hwf).1

private theorem dce_applyRewrites_single_sem {Op α : Type} (sem : OpSemantics Op α)
    (r : RewriteRule Op) (hwfR : r.PreservesWF) (hsemR : r.PreservesSem sem)
    (fuel : Nat) (g : SSAGraph Op) (hwf : WellFormed g) :
    SemRefines sem g (dce (applyRewrites fuel [r] g)) :=
  let h := applyRewrites_single_ind r WellFormed (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem) hwfR hsemR fuel g hwf
  semRefines_trans sem h.2 (evalGraph_dce sem _ h.1)

private theorem allDefinedIdsBefore_mono_f {Op : Type} {g : SSAGraph Op} {j k : Nat}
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

private theorem allDefinedIdsBefore_sub_all {Op : Type} {g : SSAGraph Op} {k : Nat}
    {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) : v ∈ g.allDefinedIds := by
  rw [allDefinedIds_split g k]
  exact List.mem_append_left _ hv

private theorem defBeforeUse_of_lt {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j idx : Nat} (hj : j < idx) (hjSz : j < g.nodes.size) {v : ValueId}
    (hv : v ∈ (g.nodes[j]'hjSz).inputs.toList) : v ∈ g.allDefinedIdsBefore idx :=
  allDefinedIdsBefore_mono_f (Nat.le_of_lt hj) (hwf.defBeforeUse j hjSz v hv)

private theorem dtype_eq_of_beq_f {a b : DType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | exact congrArg DType.pal (beq_iff_eq.mp h)

private theorem tensorType_eq_of_beq_f {a b : TensorType} (h : (a == b) = true) : a = b := by
  cases a with | mk sa da =>
  cases b with | mk sb db =>
  change ((sa == sb) && (da == db)) = true at h
  rw [Bool.and_eq_true] at h
  rw [beq_iff_eq.mp h.1, dtype_eq_of_beq_f h.2]

private theorem list_foldl_nested_ge_init {α β : Type} (g : α → List β) (f : β → Nat)
    (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => (g x).foldl (fun a y => max a (f y)) acc) init :=
  list_foldl_ge_init _ (fun acc x => list_foldl_max_ge_init f (g x) acc) xs init

private theorem list_foldl_nested_ge_mem {α β : Type} (g : α → List β) (f : β → Nat)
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

private theorem not_mem_allDefinedIds_of_ge_nextValueId {Op : Type} (g : SSAGraph Op)
    {v : ValueId} (hge : g.nextValueId ≤ v) : v ∉ g.allDefinedIds :=
  fun hv => Nat.not_lt_of_ge hge (nextValueId_gt_allDefinedIds g hv)

private theorem findFirstNodeMatchExcept_some {Op β : Type}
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

private theorem findFirstNodeMatchExceptHigh_eq {β : Type}
    (f : Nat → IRNode HighOp → Except String (Option β)) (base : Nat) (xs : List (IRNode HighOp)) :
    findFirstNodeMatchExceptHigh f base xs = findFirstNodeMatchExcept f base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons nd rest ih =>
    unfold findFirstNodeMatchExceptHigh findFirstNodeMatchExcept
    cases f base nd with
    | error _ => rfl | ok opt => cases opt with | some _ => rfl | none => exact ih (base + 1)

private theorem findFirstNodeMatch_graph_some {Op β : Type} {g : SSAGraph Op}
    {f : Nat → IRNode Op → Option β} {y : β}
    (h : findFirstNodeMatch f 0 g.nodes.toList = some y) :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size), f idx (g.nodes[idx]'hidx) = some y := by
  obtain ⟨idx, hidx, hm⟩ := findFirstNodeMatch_some h
  rw [Nat.zero_add] at hm; exact ⟨idx, hidx, hm⟩

private theorem findFirstNodeMatchExcept_graph_some {Op β : Type} {g : SSAGraph Op}
    {f : Nat → IRNode Op → Except String (Option β)} {y : β}
    (h : findFirstNodeMatchExcept f 0 g.nodes.toList = .ok (some y)) :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size), f idx (g.nodes[idx]'hidx) = .ok (some y) := by
  obtain ⟨idx, hidx, hm⟩ := findFirstNodeMatchExcept_some h
  rw [Nat.zero_add] at hm; exact ⟨idx, hidx, hm⟩

private theorem findSoleProducerBefore_some_idx {Op : Type} {g : SSAGraph Op}
    {limit : Nat} {v : ValueId} {nd : IRNode Op}
    (h : findSoleProducerBefore g.nodes.toList limit v = some nd) :
    ∃ (j : Nat) (_ : j < limit) (hjSz : j < g.nodes.size) (midTy : TensorType),
      g.nodes[j]'hjSz = nd ∧ nd.outputs.toList = [(v, midTy)] := by
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some h
  exact ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩

private theorem node_outputIds_nodup {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) : g.nodes[j].outputIds.Nodup := by
  have hnd := (List.nodup_append.mp hwf.uniqueIds).2.1
  rw [list_split_at (l := g.nodes.toList) (Array.length_toList (xs := g.nodes) ▸ hj), List.flatMap_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

private theorem unique_node_index_of_outputId {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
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

private theorem valueType?_of_mem_node_outputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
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

private theorem valueType_eq_of_soleProducer {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) {v : ValueId} {ty1 ty2 : TensorType}
    (hOut : g.nodes[j].outputs.toList = [(v, ty1)])
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 :=
  valueType?_of_mem_node_outputs hwf hj (by rw [hOut]; exact List.mem_cons_self ..) hVT

private theorem lookupAll_cons_elim {α : Type} {env : Env α} {id : ValueId} {rest : List ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env (id :: rest) = some vals) :
    ∃ v vs, env id = some v ∧ lookupAll env rest = some vs ∧ vals = v :: vs := by
  unfold lookupAll at h
  cases h1 : env id with
  | none => rw [h1] at h; cases h
  | some v => cases h2 : lookupAll env rest with
    | none => rw [h1, h2] at h; cases h
    | some vs => rw [h1, h2] at h; cases h; exact ⟨v, vs, rfl, rfl, rfl⟩

private theorem lookupAll_one_elim {α : Type} {env : Env α} {id : ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env [id] = some vals) :
    ∃ v, env id = some v ∧ vals = [v] := by
  obtain ⟨v, _, h1, h2, rfl⟩ := lookupAll_cons_elim h; cases h2; exact ⟨v, h1, rfl⟩

private theorem lookupAll_two_elim {α : Type} {env : Env α} {a b : ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env [a, b] = some vals) :
    ∃ va vb, env a = some va ∧ env b = some vb ∧ vals = [va, vb] := by
  obtain ⟨va, _, h1, h2, rfl⟩ := lookupAll_cons_elim h
  obtain ⟨vb, h3, rfl⟩ := lookupAll_one_elim h2; exact ⟨va, vb, h1, h3, rfl⟩

private theorem evalNode_elim {Op α : Type} {sem : OpSemantics Op α} {env envAfter : Env α}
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

private theorem evalNode_singleOut_elim {Op α : Type} {sem : OpSemantics Op α} {env envAfter : Env α}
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

private theorem evalNode_singleOut_intro {Op α : Type} {sem : OpSemantics Op α} {env : Env α}
    {nd : IRNode Op} {outId : ValueId} {outTy : TensorType}
    {inVals : List (TensorVal α)} {y : TensorVal α}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hlu : lookupAll env nd.inputs.toList = some inVals)
    (hop : sem.evalOp nd.op inVals [outTy] = some [y])
    (hsm : shapesMatch [(outId, outTy)] [y] = true) :
    evalNode sem env nd = some (bindOutputs env [(outId, outTy)] [y]) := by
  unfold evalNode; rw [hlu, hOut]; simp only [List.map_cons, List.map_nil, hop, hsm, ↓reduceIte]

private theorem evalNodes_take_const_at_j {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α}
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {cid : ValueId} {cTy : TensorType}
    (hJIn : (g.nodes[j]'(Nat.lt_trans hj hidx)).inputs.toList = [])
    (hJOut : (g.nodes[j]'(Nat.lt_trans hj hidx)).outputs.toList = [(cid, cTy)])
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx) :
    ∃ tc, envIdx cid = some tc ∧ sem.evalOp (g.nodes[j]'(Nat.lt_trans hj hidx)).op [] [cTy] = some [tc] := by
  obtain ⟨ins, tc, hlu, hEnv, hop⟩ := evalNodes_take_node_at_j sem hwf hj hidx hJOut hevPre
  rw [hJIn] at hlu; cases hlu; exact ⟨tc, hEnv, hop⟩

private theorem rewriteNodeInPlace_size {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes.size = g.nodes.size :=
  Array.size_modify

private theorem rewriteNodeInPlace_getElem {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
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

private theorem evalNodes_agree_on {Op α : Type} (sem : OpSemantics Op α)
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

private theorem nodup_insert_middle {α : Type} {l1 l2 m : List α}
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

private theorem insertBeforeAndRewrite_preservesWF {Op : Type}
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

private theorem insertBeforeAndRewrite_preservesSem_at {Op α : Type} (sem : OpSemantics Op α)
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

private theorem insertBeforeAndRewrite_preservesSem {Op α : Type} (sem : OpSemantics Op α)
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

private theorem isChannelBiasShapeCore_elim {bSh cSh : Array Nat}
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

private theorem inputShapesMatch_typed {α : Type} {env : Env α}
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

private theorem bindOutputs_typed_of_shapesMatch {α : Type} (env : Env α)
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

private theorem valueType?_of_mem_inputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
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

private theorem evalNodes_take_typed {Op α : Type} (sem : OpSemantics Op α)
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

private theorem valueType?_isSome_of_mem_allDefinedIds {Op : Type} {g : SSAGraph Op}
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

private theorem dce_rewriteNodeInPlace_sem {Op α : Type} (sem : OpSemantics Op α)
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

private theorem fuseConvActCore_fst_eq (g : SSAGraph CoreOp) :
    (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) := by
  unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]

private theorem fuseConvGeluPass_fst_eq (g : SSAGraph HighOp) :
    (fuseConvGeluPass g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvGelu] g) := by
  unfold fuseConvGeluPass; dsimp only; rw [applyRewritesCounted_fst]

private theorem valueType?_some_of_mem_before {Op : Type} {g : SSAGraph Op} {idx : Nat} {v : ValueId}
    (hv : v ∈ g.allDefinedIdsBefore idx) : ∃ ty, g.valueType? v = some ty := by
  have hs := valueType?_isSome_of_mem_allDefinedIds (allDefinedIdsBefore_sub_all hv)
  cases h : g.valueType? v with | none => rw [h] at hs; cases hs | some ty => exact ⟨ty, rfl⟩

private theorem findSoleProducerBefore_of_unique {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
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

private theorem findSoleProducerBefore_rewriteNodeInPlace_of_ne {Op : Type}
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

private theorem dceNodes_sublist_f {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    (dceNodes nodes needed).1.Sublist nodes := by
  induction nodes with
  | nil => exact List.Sublist.slnil
  | cons nd rest ih =>
    unfold dceNodes; dsimp only
    cases nd.outputs.toList.any (fun o => List.elem o.1 (dceNodes rest needed).2) with
    | true => exact List.Sublist.cons_cons nd ih
    | false => exact List.Sublist.cons nd ih

private theorem sublist_lift_pair {α : Type} {xs ys : List α} (hsub : xs.Sublist ys) :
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

private theorem valueType?_dce_eq {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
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

private theorem evalTranspose_shape_eq {α : Type} {perm : Array Nat} {orig tT : TensorVal α}
    (hTr : evalTranspose perm orig = some tT) :
    tT.shape = transposeShape orig.shape perm ∧
    orig.shape.length = perm.size ∧
    (orig.shape.all (· > 0)) = true := by
  unfold evalTranspose at hTr
  obtain ⟨hcond, hTr⟩ := option_ite_some_none hTr
  obtain ⟨_, hTr⟩ := option_dite_some hTr; cases hTr
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  exact ⟨rfl, hcond.1.2.symm, hcond.2⟩

private theorem isValidPerm_0132 : isValidPerm #[0, 1, 3, 2] = true := by
  unfold isValidPerm; rw [← Array.all_toList]; rfl

private theorem evalTranspose_0132_pos_and_all {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c) :
    0 < shapeProd [1, h, r, c] ∧ ([1, h, r, c].all (· > 0)) = true :=
  ⟨shapeProd_dimsToShape4D { c := h, h := r, w := c } ▸ Nat.mul_pos hh (Nat.mul_pos hr hc),
   by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.zero_lt_one, hh, hr, hc⟩⟩

private theorem evalTranspose_0132_data_poly {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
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

private theorem evalTranspose_0132_exists_4D {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    (t : TensorVal α) (hSh : t.shape = [1, h, r, c]) : ∃ tT, evalTranspose #[0, 1, 3, 2] t = some tT := by
  obtain ⟨hPos, hAll⟩ := evalTranspose_0132_pos_and_all hh hr hc
  have hIsSome : (evalTranspose #[0, 1, 3, 2] t).isSome = true := by
    unfold evalTranspose; simp only [hSh, isValidPerm_0132, show (#[0, 1, 3, 2] : Array Nat).size == [1, h, r, c].length from rfl, hAll, Bool.and_self, ↓reduceIte, hPos, ↓reduceDIte, Option.isSome_some]
  exact ⟨(evalTranspose #[0, 1, 3, 2] t).get hIsSome, (Option.some_get hIsSome).symm⟩

private theorem ite_eq_ok_some {α β : Type} {c : Bool} {a : Except α (Option β)} {y : β}
    (h : (if c = true then a else pure none) = .ok (some y)) : c = true ∧ a = .ok (some y) := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

private theorem ite_false_ok_some {α β : Type} {c : Bool} {a : Except α (Option β)} {y : β}
    (h : (if c = true then pure none else a) = .ok (some y)) : c = false ∧ a = .ok (some y) := by
  cases c with | false => exact ⟨rfl, h⟩ | true => cases h

-- ============================================================================
-- 2. Genuine Non-Degenerate Rational Evaluators & Witnesses
--    (`coreFusionAllLawsInhabited`, `highFusionLawsInhabited`)
-- ============================================================================

private def ratMapTensorF (f : Rat → Rat) (t : TensorVal Rat) : TensorVal Rat where
  shape := t.shape
  data := fun i => f (t.data i)

private def ratConstTensorF (sh : List Nat) (q : Rat) : TensorVal Rat where
  shape := sh
  data := fun _ => q

private def ratSigF (q : Rat) : Rat := 1 / (1 + q * q)

private def ratActFnF : ConvActivation → Rat → Rat
  | .none => id
  | .relu => fun q => if q < 0 then 0 else q
  | .lut .sigmoid => ratSigF
  | .lut .silu => fun q => q * ratSigF q
  | .lut .gelu => fun q => q * q
  | .lut _ => id

private def ratNeActFnF : NeActSpec → Rat → Rat
  | .relu => ratActFnF .relu
  | .copy => id
  | .lut s => ratActFnF (.lut s)

private def ratSum (n : Nat) (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

private theorem ratSum_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    ratSum n (fun i => f i * c) = ratSum n f * c := by
  have haux : ∀ (xs : List (Fin n)) (init : Rat),
      xs.foldl (fun acc i => acc + f i * c) (init * c) =
      xs.foldl (fun acc i => acc + f i) init * c := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, ← Rat.add_mul]
      exact ih (init + f x)
  unfold ratSum
  have h0 := haux (List.finRange n) 0
  rwa [Rat.zero_mul] at h0

private theorem ratSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    ratSum n f = ratSum n g := by
  unfold ratSum; congr 1; funext acc i; rw [h i]

private theorem nat_sqrt_mul_self (a : Nat) : Nat.sqrt (a * a) = a :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun h => Nat.not_le_of_gt (Nat.mul_lt_mul_of_lt_of_lt h h) (Nat.sqrt_le (a * a)))
    (Nat.le_of_not_lt fun h => Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)) (Nat.lt_succ_sqrt (a * a)))

private theorem rat_sq_num_den (r : Rat) :
    (r * r).num = r.num * r.num ∧ (r * r).den = r.den * r.den := by
  rw [Rat.mul_def]
  unfold Rat.normalize
  have hcop : (r.num * r.num).natAbs.Coprime (r.den * r.den) := by
    rw [Int.natAbs_mul]
    exact (r.reduced.mul_left r.reduced).mul_right (r.reduced.mul_left r.reduced)
  have hgcd : (r.num * r.num).natAbs.gcd (r.den * r.den) = 1 := hcop
  simp only [hgcd, Rat.maybeNormalize, ↓reduceDIte, and_self]

private theorem ratSqrt?_sq_of_pos (r : Rat) (hr : 0 < r) :
    ratSqrt? (r * r) = some r := by
  have hrNumPos : 0 < r.num := by
    have hlt := (Rat.lt_iff 0 r).mp hr
    change (0 : Int) * ↑r.den < r.num * (1 : Int) at hlt
    rwa [Int.zero_mul, Int.mul_one] at hlt
  obtain ⟨hNum, hDen⟩ := rat_sq_num_den r
  have hNumNonNeg : ¬((r * r).num < 0) :=
    hNum ▸ Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt hrNumPos) (Int.le_of_lt hrNumPos))
  have hToNat : (r * r).num.toNat = r.num.toNat * r.num.toNat := by
    rw [hNum]
    have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
    have hmul : ((r.num.toNat * r.num.toNat : Nat) : Int) = r.num * r.num := by
      rw [Int.natCast_mul, heq]
    rw [← hmul]; rfl
  unfold ratSqrt?
  simp only [hNumNonNeg, ↓reduceIte, hToNat, hDen, nat_sqrt_mul_self, beq_self_eq_true, Bool.and_self]
  congr 1
  have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
  rw [heq, Rat.mkRat_self]

private theorem f64ListToRat?_len {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) : qs.length = fs.length := by
  induction fs generalizing qs with
  | nil => cases h; rfl
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with | none => rw [hf] at h; cases h | some q =>
    cases hr : f64ListToRat? rest with | none => rw [hf, hr] at h; cases h | some qs' =>
    rw [hf, hr] at h; cases h; exact congrArg Nat.succ (ih hr)

private theorem f64ListToRat?_getElem {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) :
    ∀ i (hi : i < fs.length), f64ToRat? fs[i] = some (qs[i]'(f64ListToRat?_len h ▸ hi)) := by
  induction fs generalizing qs with
  | nil => intro i hi; cases hi
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with | none => rw [hf] at h; cases h | some q =>
    cases hr : f64ListToRat? rest with | none => rw [hf, hr] at h; cases h | some qs' =>
    rw [hf, hr] at h; cases h
    intro i hi; cases i with | zero => exact hf | succ i' => exact ih hr i' (Nat.lt_of_succ_lt_succ hi)

private theorem f64ArrayToRat?_size {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) : qs.size = fs.size := by
  obtain ⟨ql, hql, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.size_toArray, f64ListToRat?_len hql, Array.length_toList]

private theorem f64ArrayToRat?_getD {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) {i : Nat} (hi : i < fs.size) :
    f64ToRat? fs[i] = some (qs.getD i 0) := by
  obtain ⟨ql, hql, rfl⟩ := Option.map_eq_some_iff.mp h
  have hiQ : i < ql.toArray.size := by rw [List.size_toArray, f64ListToRat?_len hql]; exact hi
  simp only [Array.getD, hiQ, ↓reduceDIte]
  exact f64ListToRat?_getElem hql i (Array.length_toList (xs := fs) ▸ hi)

private theorem f64ArrayToRat?_replicate_zero (n : Nat) :
    f64ArrayToRat? (Array.replicate n 0.0) = some (Array.replicate n (0 : Rat)) := by
  have hList : f64ListToRat? (List.replicate n (0.0 : Float)) = some (List.replicate n (0 : Rat)) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, f64ListToRat?, ih]
      have h0 : f64ToRat? (0.0 : Float) = some (0 : Rat) := rfl
      rw [h0]
  unfold f64ArrayToRat?
  rw [Array.toList_replicate, hList]; rfl

private theorem tensorVal_eq_of_data {α : Type} {a b : TensorVal α}
    (hsh : a.shape = b.shape)
    (hdata : ∀ (i : Fin (shapeProd a.shape)), a.data i = b.data ⟨i.val, hsh ▸ i.isLt⟩) :
    a = b := by
  cases a; cases b; dsimp only at hsh; subst hsh; congr; funext i; exact hdata i

private def ratChannelIdx (sh : List Nat) (flatIdx : Nat) : Nat :=
  match sh with
  | [_, c, h, w] => (flatIdx / (h * w)) % c
  | _ => 0

private theorem ratChannelIdx_lt {sh : List Nat} (hlen : sh.length = 4)
    (hcPos : 0 < sh[1]!) (flatIdx : Nat) : ratChannelIdx sh flatIdx < sh[1]! := by
  rcases sh with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try cases hlen
  exact Nat.mod_lt _ hcPos

private def ratEvalConst (p : ConstPayload) (outTy : TensorType) : Option (TensorVal Rat) :=
  if !outTy.hasPositiveDims then none
  else match p.toFloat64? with
    | none => none
    | some fs =>
      match f64ArrayToRat? fs with
      | none => none
      | some qs =>
        if qs.size == shapeProd outTy.shape.toList then
          some { shape := outTy.shape.toList, data := fun i => qs.getD i.val 0 }
        else none

private def ratBiasOk (b? : Option (TensorVal Rat)) (cout : Nat) : Bool :=
  match b? with
  | none => true
  | some b => shapeProd b.shape == cout

private def ratBiasVal (b? : Option (TensorVal Rat)) (oc : Nat) : Rat :=
  match b? with
  | none => 0
  | some b => if hb : oc < shapeProd b.shape then b.data ⟨oc, hb⟩ else 0

private def list4? {α : Type} : List α → Option (α × α × α × α)
  | [a, b, c, d] => some (a, b, c, d)
  | _ => none

private theorem list4?_eq_some {α : Type} : ∀ {xs : List α} {a b c d : α},
    list4? xs = some (a, b, c, d) → xs = [a, b, c, d]
  | [_, _, _, _], _, _, _, _, h => by cases h; rfl

private def ratEvalConv (act : ConvActivation)
    (x w : TensorVal Rat) (b? : Option (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  if !(outTy.hasPositiveDims && outTy.shape.size == 4) then none
  else
    let cout := outTy.shape[1]!
    if hx : 0 < shapeProd x.shape then
      match list4? w.shape with
      | some (cW, d1, d2, d3) =>
        let perOut := d1 * (d2 * d3)
        if cW == cout && cout > 0 && perOut > 0 && ratBiasOk b? cout then
          some {
            shape := outTy.shape.toList
            data := fun i =>
              let oc := ratChannelIdx outTy.shape.toList i.val
              let lin : Rat := ratSum perOut fun k =>
                let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
                let wIdx := oc * perOut + k.val
                let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
                xi * wi
              ratActFnF act (lin + ratBiasVal b? oc)
          }
        else none
      | none => none
    else none

private def ratMatmulGrid (trA trB : Bool) (qSc : Rat) (h m k n : Nat)
    (a b : TensorVal Rat) : TensorVal Rat where
  shape := [1, h, m, n]
  data := fun outIdx =>
    let mn := m * n
    let bi := outIdx.val / mn
    let rem := outIdx.val % mn
    let mi := rem / n
    let ni := rem % n
    qSc * ratSum k fun ki =>
      let idxA := if trA then bi * (k * m) + ki.val * m + mi else bi * (m * k) + mi * k + ki.val
      let idxB := if trB then bi * (n * k) + ni * k + ki.val else bi * (k * n) + ki.val * n + ni
      let va := if hlt : idxA < shapeProd a.shape then a.data ⟨idxA, hlt⟩ else 0
      let vb := if hlt : idxB < shapeProd b.shape then b.data ⟨idxB, hlt⟩ else 0
      va * vb

private def ratMatmul4DSpec? (trA trB : Bool) (aSh bSh oSh : List Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  match list4? aSh, list4? bSh, list4? oSh with
  | some (nA, cA, hA, wA), some (nB, cB, hB, wB), some (nO, cO, hO, wO) =>
    let (m, kA) := if trA then (wA, hA) else (hA, wA)
    let (kB, n) := if trB then (wB, hB) else (hB, wB)
    if nA == 1 && nB == 1 && nO == 1 && cA > 0 && m > 1 && kA > 1 && n > 1 &&
       cA == cB && kA == kB && cO == cA && hO == m && wO == n then
      some (cA, m, kA, n)
    else none
  | _, _, _ => none

private def ratEvalMatmul (trA trB : Bool) (scaleBits : UInt16)
    (a b : TensorVal Rat) (outTy : TensorType) : Option (TensorVal Rat) :=
  match f16ToRat? scaleBits with
  | none => none
  | some qSc =>
    match ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList with
    | none => none
    | some (h, m, k, n) => some (ratMatmulGrid trA trB qSc h m k n a b)

private def ratCoreAllEvalOp1 (op : CoreOp) (ins : List (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  match op with
  | .const p => match ins with | [] => ratEvalConst p outTy | _ => none
  | .lut neAct => match ins with
    | [t] => if t.shape == outTy.shape.toList then some (ratMapTensorF (ratNeActFnF neAct) t) else none
    | _ => none
  | .elemUnary (.scalarMul bits) => match ins with
    | [m] =>
      if m.shape == outTy.shape.toList then
        (f16ToRat? bits).map fun qSc => ratMapTensorF (· * qSc) m
      else none
    | _ => none
  | .elemUnary (.scalarDiv bits) => match ins with
    | [m] =>
      if m.shape == outTy.shape.toList then
        match f16ToRat? bits with
        | some qSc => if qSc == 0 then none else some (ratMapTensorF (· / qSc) m)
        | none => none
      else none
    | _ => none
  | .elemBinary .mul => match ins with
    | [a, b] =>
      if h : a.shape = b.shape then
        if a.shape == outTy.shape.toList then
          some { shape := a.shape, data := fun i => a.data i * b.data ⟨i.val, h ▸ i.isLt⟩ }
        else none
      else if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
        if hb : 0 < shapeProd b.shape then some (ratMapTensorF (· * b.data ⟨0, hb⟩) a) else none
      else if b.shape == outTy.shape.toList && shapeProd a.shape == 1 then
        if ha : 0 < shapeProd a.shape then some (ratMapTensorF (a.data ⟨0, ha⟩ * ·) b) else none
      else none
    | _ => none
  | .elemBinary .div => match ins with
    | [a, b] =>
      if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
        if hb : 0 < shapeProd b.shape then
          let d := b.data ⟨0, hb⟩
          if d == 0 then none else some (ratMapTensorF (· / d) a)
        else none
      else none
    | _ => none
  | .elemBinary .add => match ins with
    | [a, b] =>
      if a.shape == outTy.shape.toList && isChannelBiasShapeCore b.shape.toArray outTy.shape then
        some { shape := a.shape, data := fun i => a.data i + ratBiasVal (some b) (ratChannelIdx a.shape i.val) }
      else if b.shape == outTy.shape.toList && isChannelBiasShapeCore a.shape.toArray outTy.shape then
        some { shape := b.shape, data := fun i => ratBiasVal (some a) (ratChannelIdx b.shape i.val) + b.data i }
      else if h : a.shape = b.shape then
        if a.shape == outTy.shape.toList then
          some { shape := a.shape, data := fun i => a.data i + b.data ⟨i.val, h ▸ i.isLt⟩ }
        else none
      else none
    | _ => none
  | .conv _ _ _ _ _ _ false act => match ins with | [x, w] => ratEvalConv act x w none outTy | _ => none
  | .conv _ _ _ _ _ _ true act => match ins with | [x, w, b] => ratEvalConv act x w (some b) outTy | _ => none
  | .transpose perm => match ins with | [x] => evalTranspose perm x | _ => none
  | .matmul trA trB scaleBits => match ins with | [a, b] => ratEvalMatmul trA trB scaleBits a b outTy | _ => none
  | _ => none

private theorem ratOptMap_singleton_eq {α : Type} {o : Option α} {x : α} :
    o.map (fun r => [r]) = some [x] ↔ o = some x := by
  cases o with
  | none => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | some y => exact ⟨(fun h => by cases h; rfl), (fun h => by cases h; rfl)⟩

private def mkSingleOutSemantics {Op α : Type}
    (eval1 : Op → List (TensorVal α) → TensorType → Option (TensorVal α)) : OpSemantics Op α where
  evalOp op ins
    | [outTy] => (eval1 op ins outTy).map (fun r => [r])
    | _ => none
  evalOp_len _ _ outTys _ h := by
    rcases outTys with _ | ⟨_, _ | _⟩ <;> try cases h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

private theorem mkSingleOutSemantics_evalOp_eq {Op α : Type}
    {eval1 : Op → List (TensorVal α) → TensorType → Option (TensorVal α)}
    {op : Op} {ins : List (TensorVal α)} {ty : TensorType} {v : TensorVal α} :
    (mkSingleOutSemantics eval1).evalOp op ins [ty] = some [v] ↔ eval1 op ins ty = some v :=
  ratOptMap_singleton_eq

private def ratCoreAllSemantics : OpSemantics CoreOp Rat :=
  mkSingleOutSemantics ratCoreAllEvalOp1

private theorem array_toList_getElem!_one (a : Array Nat) (h : a.size = 4) : a.toList[1]! = a[1]! := by
  have hlen : a.toList.length = 4 := (Array.length_toList (xs := a)).trans h
  rcases hs : a.toList with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;>
    try (rw [hs] at hlen; cases hlen)
  rw [← Array.toArray_toList (xs := a), hs]; rfl

private theorem ratChannelIdx_eq_of_selfBias {sh : Array Nat} (h4 : sh.size = 4)
    (hSelf : isChannelBiasShapeCore sh sh = true) {i : Nat} (hi : i < sh[1]!) :
    ratChannelIdx sh.toList i = i := by
  have hne0 : (sh[1]! == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
  unfold isChannelBiasShapeCore at hSelf
  simp only [h4, show (4 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hne0] at hSelf
  have hlen : sh.toList.length = 4 := (Array.length_toList (xs := sh)).trans h4
  rcases hs : sh.toList with _ | ⟨n, _ | ⟨c, _ | ⟨h, _ | ⟨w, _ | _⟩⟩⟩⟩ <;>
    try (rw [hs] at hlen; cases hlen)
  have hArr : sh = #[n, c, h, w] := by rw [← Array.toArray_toList (xs := sh), hs]
  rw [hArr] at hSelf
  change (#[n, c, h, w] == #[1, c, 1, 1] || #[n, c, h, w] == #[c, 1, 1] ||
    (c == 1 && (#[n, c, h, w].isEmpty || #[n, c, h, w] == #[1] || #[n, c, h, w] == #[1, 1]))) = true at hSelf
  have hhw1 : h = 1 ∧ w = 1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hSelf
    rcases hSelf with (hEq | hEq) | ⟨_, (hE | hE) | hE⟩
    · have hsz := congrArg Array.toList hEq
      simp only [List.cons.injEq, and_true] at hsz
      exact ⟨hsz.2.2.1, hsz.2.2.2⟩
    · have hsz := congrArg Array.size hEq; cases hsz
    · have hsz := congrArg Array.size hE; cases hsz
    · have hsz := congrArg Array.size hE; cases hsz
    · have hsz := congrArg Array.size hE; cases hsz
  rw [show sh[1]! = c by rw [hArr]; rfl] at hi
  rw [ratChannelIdx, hhw1.1, hhw1.2, Nat.mul_one, Nat.div_one, Nat.mod_eq_of_lt hi]

private theorem ratEvalConv_elim {act : ConvActivation} {x w : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {outTy : TensorType} {c : TensorVal Rat}
    (h : ratEvalConv act x w b? outTy = some c) :
    outTy.hasPositiveDims = true ∧ outTy.shape.size = 4 ∧
    ∃ (hx : 0 < shapeProd x.shape) (cW d1 d2 d3 : Nat),
      w.shape = [cW, d1, d2, d3] ∧
      cW = outTy.shape[1]! ∧ outTy.shape[1]! > 0 ∧ d1 * (d2 * d3) > 0 ∧
      ratBiasOk b? outTy.shape[1]! = true ∧
      c = {
        shape := outTy.shape.toList
        data := fun i =>
          let oc := ratChannelIdx outTy.shape.toList i.val
          let lin : Rat := ratSum (d1 * (d2 * d3)) fun k =>
            let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
            let wIdx := oc * (d1 * (d2 * d3)) + k.val
            let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
            xi * wi
          ratActFnF act (lin + ratBiasVal b? oc)
      } := by
  unfold ratEvalConv at h
  cases hOut : (outTy.hasPositiveDims && outTy.shape.size == 4) with
  | false => rw [hOut] at h; cases h
  | true =>
    simp only [hOut, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hOut
    obtain ⟨hx, h⟩ := option_dite_some h
    cases hW : list4? w.shape with
    | none => rw [hW] at h; cases h
    | some p =>
      rcases p with ⟨cW, d1, d2, d3⟩
      rw [hW] at h; dsimp only at h
      obtain ⟨hc, h⟩ := option_ite_some_none h; cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨hOut.1, hOut.2, hx, cW, d1, d2, d3, list4?_eq_some hW, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, rfl⟩

private theorem ratMatmul4DSpec?_elim {trA trB : Bool} {aSh bSh oSh : List Nat} {h m k n : Nat}
    (hSp : ratMatmul4DSpec? trA trB aSh bSh oSh = some (h, m, k, n)) :
    aSh = (if trA then [1, h, k, m] else [1, h, m, k]) ∧
    bSh = (if trB then [1, h, n, k] else [1, h, k, n]) ∧
    oSh = [1, h, m, n] ∧ h > 0 ∧ m > 1 ∧ k > 1 ∧ n > 1 := by
  unfold ratMatmul4DSpec? at hSp
  cases hA : list4? aSh with | none => rw [hA] at hSp; exact (none_ne_some hSp).elim | some pA =>
  cases hB : list4? bSh with | none => rw [hA, hB] at hSp; exact (none_ne_some hSp).elim | some pB =>
  cases hO : list4? oSh with | none => rw [hA, hB, hO] at hSp; exact (none_ne_some hSp).elim | some pO =>
  rcases pA with ⟨nA, cA, hA', wA⟩; rcases pB with ⟨nB, cB, hB', wB⟩; rcases pO with ⟨nO, cO, hO', wO⟩
  rw [hA, hB, hO] at hSp; dsimp only at hSp
  obtain ⟨hc, hEq⟩ := option_ite_some_none hSp
  have hTup := Option.some.inj hEq; simp only [Prod.mk.injEq] at hTup
  obtain ⟨rfl, hmEq, hkEq, hnEq⟩ := hTup
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcP⟩, hm⟩, hk⟩, hn⟩, rfl⟩, hK⟩, rfl⟩, hH⟩, hW⟩ := hc
  rw [list4?_eq_some hA, list4?_eq_some hB, list4?_eq_some hO]
  cases trA <;> cases trB <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hmEq hkEq hnEq hm hk hn hK hH hW
     subst hmEq hkEq hnEq; exact ⟨rfl, by rw [hK]; rfl, by rw [hH, hW], hcP, hm, hk, hn⟩)

private theorem ratEvalMatmul_shape (trA trB : Bool) (scaleBits : UInt16) (a b m : TensorVal Rat)
    (outTy : TensorType) (h : ratEvalMatmul trA trB scaleBits a b outTy = some m) :
    m.shape = outTy.shape.toList := by
  unfold ratEvalMatmul at h
  generalize f16ToRat? scaleBits = oSc at h; rcases oSc with _ | qSc; · cases h
  dsimp only at h
  generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at h
  rcases oSp with _ | ⟨hh, mm, kk, nn⟩; · cases h
  cases h; exact (ratMatmul4DSpec?_elim hSp).2.2.1.symm

private theorem ratEvalMatmul_scale_eq (trA trB : Bool) (oldBits newBits : UInt16)
    (qOld qNew : Rat) (a b m : TensorVal Rat) (outTy : TensorType)
    (hOld : f16ToRat? oldBits = some qOld) (hNew : f16ToRat? newBits = some qNew)
    (hMm : ratEvalMatmul trA trB oldBits a b outTy = some m)
    (f : Rat → Rat) (hf : ∀ d : Rat, f (qOld * d) = qNew * d) :
    ratEvalMatmul trA trB newBits a b outTy = some (ratMapTensorF f m) := by
  unfold ratEvalMatmul at hMm ⊢; rw [hOld] at hMm; rw [hNew]
  generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at hMm ⊢
  rcases oSp with _ | ⟨h, m0, k, n⟩; · cases hMm
  cases hMm; exact congrArg some (tensorVal_eq_of_data rfl fun i => (hf _).symm)

private theorem matmulOutIdx_bounds {h m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (outIdx : Fin (shapeProd [1, h, m, n])) :
    outIdx.val / (m * n) < h ∧ outIdx.val % (m * n) / n < m ∧ outIdx.val % (m * n) % n < n := by
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by
    have hlt := outIdx.isLt; simp only [shapeProd, Nat.one_mul, Nat.mul_one] at hlt; exact hlt
  exact ⟨(Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt,
    (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mod_lt _ hmnPos), Nat.mod_lt _ hn⟩

private theorem ratMatmulGrid_trA_0132 (trB : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (origA aT b : TensorVal Rat)
    (hOrigSh : origA.shape = [1, h, k, m]) (hTr : evalTranspose #[0, 1, 3, 2] origA = some aT) :
    ratMatmulGrid false trB qSc h m k n aT b = ratMatmulGrid true trB qSc h m k n origA b := by
  obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data_poly hh hk hm hOrigSh hTr
  refine tensorVal_eq_of_data rfl fun outIdx => ?_
  dsimp only [ratMatmulGrid]; congr 1; apply ratSum_congr; intro ki
  obtain ⟨hbiLt, hmiLt, _⟩ := matmulOutIdx_bounds hm hn outIdx
  have h1 : flatIdx4D { c := h, h := m, w := k } (outIdx.val / (m * n)) (outIdx.val % (m * n) / n) ki.val < shapeProd aT.shape :=
    haTSh ▸ flatIdx4D_lt { c := h, h := m, w := k } ⟨_, hbiLt⟩ ⟨_, hmiLt⟩ ki
  have h2 : flatIdx4D { c := h, h := k, w := m } (outIdx.val / (m * n)) ki.val (outIdx.val % (m * n) / n) < shapeProd origA.shape :=
    hOrigSh ▸ flatIdx4D_lt { c := h, h := k, w := m } ⟨_, hbiLt⟩ ki ⟨_, hmiLt⟩
  have hEq := haTData ⟨_, hbiLt⟩ ⟨_, hmiLt⟩ ki
  dsimp only [flatIdx4D] at h1 h2 hEq
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte, hEq]

private theorem ratMatmulGrid_trB_0132 (trA : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (a origB bT : TensorVal Rat)
    (hOrigSh : origB.shape = [1, h, n, k]) (hTr : evalTranspose #[0, 1, 3, 2] origB = some bT) :
    ratMatmulGrid trA false qSc h m k n a bT = ratMatmulGrid trA true qSc h m k n a origB := by
  obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data_poly hh hn hk hOrigSh hTr
  refine tensorVal_eq_of_data rfl fun outIdx => ?_
  dsimp only [ratMatmulGrid]; congr 1; apply ratSum_congr; intro ki
  obtain ⟨hbiLt, _, hniLt⟩ := matmulOutIdx_bounds hm hn outIdx
  have h1 : flatIdx4D { c := h, h := k, w := n } (outIdx.val / (m * n)) ki.val (outIdx.val % (m * n) % n) < shapeProd bT.shape :=
    hbTSh ▸ flatIdx4D_lt { c := h, h := k, w := n } ⟨_, hbiLt⟩ ki ⟨_, hniLt⟩
  have h2 : flatIdx4D { c := h, h := n, w := k } (outIdx.val / (m * n)) (outIdx.val % (m * n) % n) ki.val < shapeProd origB.shape :=
    hOrigSh ▸ flatIdx4D_lt { c := h, h := n, w := k } ⟨_, hbiLt⟩ ⟨_, hniLt⟩ ki
  have hEq := hbTData ⟨_, hbiLt⟩ ki ⟨_, hniLt⟩
  dsimp only [flatIdx4D] at h1 h2 hEq
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte, hEq]

private theorem evalTranspose_0132_orig_shape {α : Type} {orig tT : TensorVal α} {b0 h r c : Nat}
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) (hTSh : tT.shape = [b0, h, r, c]) :
    orig.shape = [b0, h, c, r] := by
  obtain ⟨hsh, hlen, _⟩ := evalTranspose_shape_eq hTr
  rcases hs : orig.shape with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;>
    try (rw [hs] at hlen; cases hlen)
  rw [hTSh, hs] at hsh
  change [b0, h, r, c] = [d0, d1, d3, d2] at hsh
  simp only [List.cons.injEq, and_true] at hsh
  rcases hsh with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem ratEvalConst_elim {p : ConstPayload} {outTy : TensorType} {v : TensorVal Rat}
    (h : ratEvalConst p outTy = some v) :
    outTy.hasPositiveDims = true ∧ ∃ fs qs, p.toFloat64? = some fs ∧ f64ArrayToRat? fs = some qs ∧
      qs.size = shapeProd outTy.shape.toList ∧ v = { shape := outTy.shape.toList, data := fun i => qs.getD i.val 0 } := by
  unfold ratEvalConst at h; obtain ⟨hpos, h⟩ := option_ite_none_some h
  cases hf : p.toFloat64? with | none => rw [hf] at h; cases h | some fs =>
  rw [hf] at h; dsimp only at h
  cases hq : f64ArrayToRat? fs with | none => rw [hq] at h; cases h | some qs =>
  rw [hq] at h; dsimp only at h
  obtain ⟨hsz, h⟩ := option_ite_some_none h; cases h
  exact ⟨(by cases hp : outTy.hasPositiveDims <;> rw [hp] at hpos <;> first | rfl | cases hpos), fs, qs, rfl, hq, beq_iff_eq.mp hsz, rfl⟩

private theorem ratEvalConst_elim_known {p : ConstPayload} {fs : Array Float} {qs : Array Rat}
    {ty : TensorType} {v : TensorVal Rat}
    (hpf : p.toFloat64? = some fs) (hq : f64ArrayToRat? fs = some qs)
    (hc : ratEvalConst p ty = some v) :
    ty.hasPositiveDims = true ∧ qs.size = shapeProd ty.shape.toList ∧
    v = { shape := ty.shape.toList, data := fun i => qs.getD i.val 0 } := by
  obtain ⟨hpos, fs', qs', hpf', hq', hsz, hv⟩ := ratEvalConst_elim hc
  rcases Option.some.inj (hpf.symm.trans hpf') with rfl
  rcases Option.some.inj (hq.symm.trans hq') with rfl
  exact ⟨hpos, hsz, hv⟩

private theorem ratEvalConst_singleton (f : Float) (q : Rat) (ty : TensorType)
    (hq : f64ToRat? f = some q) (hpos : ty.hasPositiveDims = true) (hsp : shapeProd ty.shape.toList = 1) :
    ratEvalConst (.f32 #[f]) ty = some (ratConstTensorF ty.shape.toList q) := by
  unfold ratEvalConst
  simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
    f64ArrayToRat?, f64ListToRat?, hq, hsp, Option.map_some, List.size_toArray,
    List.length_cons, List.length_nil, beq_self_eq_true, Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  have hi0 : i.val = 0 := Nat.lt_one_iff.mp (hsp ▸ i.isLt)
  simp only [ratConstTensorF, hi0]; rfl

private theorem ratEvalConv_act_fuse {convAct : ConvActivation} {x w c y : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {convTy : TensorType}
    (hC : ratEvalConv .none x w b? convTy = some c) (hy : y = ratMapTensorF (ratActFnF convAct) c) :
    ratEvalConv convAct x w b? convTy = some y := by
  obtain ⟨hPos, h4, hx, cW, d1, d2, d3, hW, hcW, hCout, hPer, hBias, rfl⟩ := ratEvalConv_elim hC
  cases w with | mk wSh wData =>
  dsimp only at hW; subst hW; subst hy; unfold ratEvalConv
  simp only [hPos, h4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hx, ↓reduceDIte, list4?, hcW, hCout, hPer, decide_true, hBias]; rfl

private theorem ratEvalConv_unit (qx qw : Rat) (b? : Option Rat) :
    ratEvalConv .none (ratConstTensorF [1, 1, 1, 1] qx) (ratConstTensorF [1, 1, 1, 1] qw)
      (b?.map (ratConstTensorF [1])) { shape := #[1, 1, 1, 1], dtype := .fp16 } =
    some (ratConstTensorF [1, 1, 1, 1] (qx * qw + b?.getD 0)) := by
  unfold ratEvalConv ratBiasOk
  have h1 : (({ shape := #[1, 1, 1, 1], dtype := .fp16 } : TensorType).hasPositiveDims &&
      ((#[1, 1, 1, 1] : Array Nat).size == 4)) = true := by
    rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl
  have hx : 0 < 1 := Nat.zero_lt_one
  cases b? <;>
    (simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
       h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ratConstTensorF, shapeProd, Nat.mul_one,
       hx, ↓reduceDIte, list4?, show (#[1, 1, 1, 1] : Array Nat)[1]! = 1 from rfl, beq_self_eq_true,
       decide_true, Bool.and_self, Option.some.injEq]
     refine tensorVal_eq_of_data rfl fun i => ?_
     have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
     dsimp only [ratChannelIdx, ratSum, ratActFnF, id, ratBiasVal]
     rw [hi0]
     simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons, List.foldl_nil,
       shapeProd, Fin.val_zero, Nat.mul_one, Nat.div_one, Nat.zero_mod, Nat.zero_add, Nat.zero_lt_one, ↓reduceDIte, Rat.zero_add])

private theorem ratTensor_data0_eq {a b : TensorVal Rat} (heq : a = b)
    (ha : 0 < shapeProd a.shape) (hb : 0 < shapeProd b.shape) :
    a.data ⟨0, ha⟩ = b.data ⟨0, hb⟩ := by subst heq; rfl

private theorem ratConstTensorF_ne {sh : List Nat} {q1 q2 : Rat}
    (hpos : 0 < shapeProd sh) (hne : q1 ≠ q2) :
    ratConstTensorF sh q1 ≠ ratConstTensorF sh q2 :=
  fun heq => hne (ratTensor_data0_eq heq hpos hpos)

private theorem ratCoreAll_convAddBiasLaw : ConvAddBiasFusionLaw ratCoreAllSemantics := by
  intro kh kw sh sw pads groups bPay bTy convOutTy x w bOrig c y hShapeOk _ hConst hConv hAdd
  rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConst hConv
  obtain ⟨hCoutPos, hbProd, _⟩ := isChannelBiasShapeCore_elim hShapeOk
  obtain ⟨_, fs, qs, hF64Val, hQVal, hQSz, hbOrigEq⟩ := ratEvalConst_elim hConst
  have hQSzEq : qs.size = convOutTy.shape[1]! := hQSz.trans hbProd
  obtain ⟨hOutPos, hOut4, hxPos, cW, d1, d2, d3, hWSh, hcW, _, hPerPos, _, hcEq⟩ := ratEvalConv_elim hConv
  let linFn (i : Fin (shapeProd convOutTy.shape.toList)) : Rat :=
    let oc := ratChannelIdx convOutTy.shape.toList i.val
    ratSum (d1 * (d2 * d3)) fun k =>
      x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
      if hw : oc * (d1 * (d2 * d3)) + k.val < shapeProd w.shape then w.data ⟨oc * (d1 * (d2 * d3)) + k.val, hw⟩ else 0
  have hcEq' : c = { shape := convOutTy.shape.toList, data := linFn } :=
    hcEq.trans (tensorVal_eq_of_data rfl fun _ => Rat.add_zero _)
  have hocLtCout : ∀ i : Fin (shapeProd convOutTy.shape.toList), ratChannelIdx convOutTy.shape.toList i.val < convOutTy.shape[1]! := fun i => by
    have h1Eq := array_toList_getElem!_one convOutTy.shape hOut4
    have hlt := ratChannelIdx_lt ((Array.length_toList (xs := convOutTy.shape)).trans hOut4) (h1Eq ▸ hCoutPos) i.val
    rwa [h1Eq] at hlt
  have hYEq : y = { shape := convOutTy.shape.toList, data := fun i => linFn i + qs.getD (ratChannelIdx convOutTy.shape.toList i.val) 0 } := by
    have hocLt : ∀ i : Fin (shapeProd convOutTy.shape.toList), ratChannelIdx convOutTy.shape.toList i.val < shapeProd bTy.shape.toList := fun i => hbProd ▸ hocLtCout i
    rcases hAdd with hAdd | hAdd <;> (rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq, hcEq', hbOrigEq] at hAdd; dsimp only [ratCoreAllEvalOp1] at hAdd)
    · simp only [beq_self_eq_true, Array.toArray_toList, hShapeOk, Bool.and_self, ↓reduceIte, Option.some.injEq] at hAdd
      exact hAdd.symm.trans (tensorVal_eq_of_data rfl fun i => by simp only [ratBiasVal, hocLt i, ↓reduceDIte])
    · by_cases hSame : bTy.shape.toList = convOutTy.shape.toList
      · have hSelfOk : isChannelBiasShapeCore convOutTy.shape convOutTy.shape = true :=
          (by rw [← Array.toArray_toList (xs := bTy.shape), ← Array.toArray_toList (xs := convOutTy.shape), hSame] : bTy.shape = convOutTy.shape) ▸ hShapeOk
        simp only [hSame, beq_self_eq_true, Array.toArray_toList, hSelfOk, Bool.and_self, ↓reduceIte, Option.some.injEq] at hAdd
        refine hAdd.symm.trans (tensorVal_eq_of_data hSame fun i => ?_)
        have hiSame := ratChannelIdx_eq_of_selfBias hOut4 hSelfOk (Nat.lt_of_lt_of_eq i.isLt hbProd)
        have hltI : i.val < shapeProd convOutTy.shape.toList := Nat.lt_of_lt_of_eq i.isLt (congrArg shapeProd hSame)
        dsimp only; simp only [ratBiasVal, hiSame, hltI, ↓reduceDIte]; exact Rat.add_comm _ _
      · simp only [beq_eq_false_iff_ne.mpr hSame, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Array.toArray_toList, hShapeOk, Bool.and_self, Option.some.injEq] at hAdd
        exact hAdd.symm.trans (tensorVal_eq_of_data rfl fun i => by simp only [ratBiasVal, hocLt i, ↓reduceDIte]; exact Rat.add_comm _ _)
  have hConvWithBias : ∀ (bSh : List Nat) (hbP : shapeProd bSh = convOutTy.shape[1]!),
      ratEvalConv .none x w (some { shape := bSh, data := fun i => qs.getD i.val 0 }) convOutTy = some y := fun bSh hbP => by
    rw [hYEq]; unfold ratEvalConv ratBiasOk
    simp only [hOutPos, hOut4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hxPos, ↓reduceDIte, hWSh, list4?, hcW, hCoutPos, hPerPos, decide_true, hbP, Option.some.injEq]
    exact tensorVal_eq_of_data rfl fun i => by simp only [ratBiasVal, hbP, hocLtCout i, ↓reduceDIte, ratActFnF, id, linFn, hWSh, hcW]
  cases h1D : (bTy.shape == #[convOutTy.shape[1]!]) with
  | true => simp only [↓reduceIte, hbOrigEq]; exact mkSingleOutSemantics_evalOp_eq.mpr (hConvWithBias bTy.shape.toList hbProd)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hPos1D : ({ shape := #[convOutTy.shape[1]!], dtype := bTy.dtype } : TensorType).hasPositiveDims = true := by
      rw [TensorType.hasPositiveDims, ← Array.all_toList]; simp only [List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true]; exact hCoutPos
    refine ⟨{ shape := [convOutTy.shape[1]!], data := fun i => qs.getD i.val 0 }, rfl, ?_,
      mkSingleOutSemantics_evalOp_eq.mpr (hConvWithBias [convOutTy.shape[1]!] (shapeProd_1d_eq _))⟩
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; unfold ratEvalConst
    simp only [hPos1D, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hF64Val, hQVal, shapeProd_1d_eq, hQSzEq, beq_self_eq_true]

private theorem ratCoreAll_matmulTransposeLaw : MatmulTransposeFusionLaw ratCoreAllSemantics := by
  have h4D_perm : ∀ {aTy bTy : TensorType} {perm : Array Nat} {trA trB : Bool} {cA hA wA cB hB wB : Nat},
      aTy.shape.toList = [1, cA, hA, wA] → bTy.shape.toList = [1, cB, hB, wB] → hA > 1 →
      isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB = true → perm = #[0, 1, 3, 2] := fun {aTy bTy _ _ _ _ hA _ _ _ _} ha hb hGt hV => by
    have h4a : aTy.shape.size = 4 := (Array.length_toList (xs := aTy.shape)).symm.trans (congrArg List.length ha)
    have h4b : bTy.shape.size = 4 := (Array.length_toList (xs := bTy.shape)).symm.trans (congrArg List.length hb)
    have hA2 : aTy.shape[2]! = hA := by rw [← Array.toArray_toList (xs := aTy.shape), ha]; rfl
    unfold isValidMatmulTrPerm at hV
    simp only [h4a, h4b, show (4 == 3 && 4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, hA2, hGt, decide_true, Bool.true_or, beq_iff_eq] at hV
    exact hV
  have hMmElim : ∀ {trA trB : Bool} {scaleBits : UInt16} {a b y : TensorVal Rat} {outTy : TensorType},
      ratEvalMatmul trA trB scaleBits a b outTy = some y →
      ∃ qSc h m k n, f16ToRat? scaleBits = some qSc ∧ ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = some (h, m, k, n) ∧ y = ratMatmulGrid trA trB qSc h m k n a b := by
    intro trA trB scaleBits a b y outTy hMm; dsimp only [ratEvalMatmul] at hMm
    generalize hSc : f16ToRat? scaleBits = oSc at hMm; rcases oSc with _ | qSc; · cases hMm
    dsimp only at hMm; generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at hMm
    rcases oSp with _ | ⟨h, m, k, n⟩; · cases hMm
    cases hMm; exact ⟨qSc, h, m, k, n, rfl, rfl, rfl⟩
  have hSpec4D : ∀ (trA trB : Bool) {h m k n : Nat}, h > 0 → m > 1 → k > 1 → n > 1 →
      ratMatmul4DSpec? trA trB (if trA then [1, h, k, m] else [1, h, m, k]) (if trB then [1, h, n, k] else [1, h, k, n]) [1, h, m, n] = some (h, m, k, n) := by
    intro trA trB h m k n hh hm hk hn
    cases trA <;> cases trB <;> simp only [ratMatmul4DSpec?, list4?, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hh, hm, hk, hn, decide_true, Bool.and_self]
  constructor
  · intro trB scaleBits perm aTy bTy outTy origA aT b y haTSh hbSh hValid hTr hMm
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hTr hMm ⊢
    obtain ⟨qSc, h, m, k, n, hSc, hSp, rfl⟩ := hMmElim hMm
    obtain ⟨hsA, hsB, hsO, hhP, hmGt1, hkGt1, hnGt1⟩ := ratMatmul4DSpec?_elim hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsA
    obtain rfl : perm = #[0, 1, 3, 2] := by cases trB <;> exact h4D_perm (haTSh.symm.trans hsA) (hbSh.symm.trans hsB) hmGt1 hValid
    have hOrigSh : origA.shape = [1, h, k, m] := evalTranspose_0132_orig_shape hTr hsA
    dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]
    rw [hSc, show ratMatmul4DSpec? true trB origA.shape b.shape outTy.shape.toList = some (h, m, k, n) by rw [hOrigSh, hsB, hsO]; exact hSpec4D true trB hhP hmGt1 hkGt1 hnGt1]
    exact congrArg some (ratMatmulGrid_trA_0132 trB qSc h m k n hhP (Nat.lt_trans Nat.zero_lt_one hmGt1) (Nat.lt_trans Nat.zero_lt_one hkGt1) (Nat.lt_trans Nat.zero_lt_one hnGt1) origA aT b hOrigSh hTr).symm
  · intro trA scaleBits perm aTy bTy outTy a origB bT y haSh hbTSh hValid hTr hMm
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hTr hMm ⊢
    obtain ⟨qSc, h, m, k, n, hSc, hSp, rfl⟩ := hMmElim hMm
    obtain ⟨hsA, hsB, hsO, hhP, hmGt1, hkGt1, hnGt1⟩ := ratMatmul4DSpec?_elim hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsB
    obtain rfl : perm = #[0, 1, 3, 2] := by cases trA <;> first | exact h4D_perm (haSh.symm.trans hsA) (hbTSh.symm.trans hsB) hmGt1 hValid | exact h4D_perm (haSh.symm.trans hsA) (hbTSh.symm.trans hsB) hkGt1 hValid
    have hOrigSh : origB.shape = [1, h, n, k] := evalTranspose_0132_orig_shape hTr hsB
    dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]
    rw [hSc, show ratMatmul4DSpec? trA true a.shape origB.shape outTy.shape.toList = some (h, m, k, n) by rw [hsA, hOrigSh, hsO]; exact hSpec4D trA true hhP hmGt1 hkGt1 hnGt1]
    exact congrArg some (ratMatmulGrid_trB_0132 trA qSc h m k n hhP (Nat.lt_trans Nat.zero_lt_one hmGt1) (Nat.lt_trans Nat.zero_lt_one hkGt1) (Nat.lt_trans Nat.zero_lt_one hnGt1) a origB bT hOrigSh hTr).symm

private theorem ratCoreAll_matmulScaleLaw : MatmulScaleFusionLaw ratCoreAllSemantics := by
  have hConst1 : ∀ {cPay : ConstPayload} {vs : Array Float} {cTy : TensorType} {c : TensorVal Rat} {qSc : Rat},
      cPay.toFloat64? = some vs → vs.size = 1 → f64ToRat? vs[0]! = some qSc → ratEvalConst cPay cTy = some c →
      ∃ qs : Array Rat, shapeProd cTy.shape.toList = 1 ∧ qs.getD 0 0 = qSc ∧ c = { shape := cTy.shape.toList, data := fun i => qs.getD i.val 0 } := by
    intro cPay vs cTy c qSc hF64 hVs1 hSc hConst
    obtain ⟨_, fs', qs, hF64', hQ, hQSz, hcEq⟩ := ratEvalConst_elim hConst
    obtain rfl := some_eq_of_eq_some hF64 hF64'
    have h0Lt : 0 < vs.size := hVs1 ▸ Nat.zero_lt_one
    have h0 := f64ArrayToRat?_getD hQ h0Lt
    rw [show vs[0]'h0Lt = vs[0]! by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0Lt]; rfl, hSc] at h0
    exact ⟨qs, hQSz.symm.trans ((f64ArrayToRat?_size hQ).trans hVs1), (Option.some.inj h0).symm, hcEq⟩
  have hMulAlg : ∀ (qOld qSc qNew d : Rat), qNew = qOld * qSc → (qOld * d) * qSc = qNew * d := fun qOld qSc qNew d hEq => by
    rw [hEq, Rat.mul_comm (qOld * d) qSc, ← Rat.mul_assoc, Rat.mul_comm qSc qOld]
  have hDivAlg : ∀ (qOld qSc qNew d : Rat), qNew = qOld / qSc → (qOld * d) / qSc = qNew * d := fun qOld qSc qNew d hEq => by
    rw [hEq, Rat.div_def, Rat.div_def, Rat.mul_comm (qOld * d) qSc⁻¹, ← Rat.mul_assoc, Rat.mul_comm qSc⁻¹ qOld]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hEq hMm hUn
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hMm hUn ⊢; dsimp only [ratCoreAllEvalOp1] at hMm hUn ⊢
    obtain ⟨_, hUn⟩ := option_ite_some_none hUn; rw [hSc] at hUn; cases hUn
    exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· * qSc) (hMulAlg _ _ _ · hEq)
  · intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hScNe hEq hMm hUn
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hMm hUn ⊢; dsimp only [ratCoreAllEvalOp1] at hMm hUn ⊢
    obtain ⟨_, hUn⟩ := option_ite_some_none hUn; rw [hSc] at hUn
    simp only [beq_eq_false_iff_ne.mpr hScNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hUn; subst hUn
    exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· / qSc) (hDivAlg _ _ _ · hEq)
  · intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y _ hF64 hVs1 hOld hSc hNew hScNe hEq hConst hMm hDiv
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConst hMm hDiv ⊢; dsimp only [ratCoreAllEvalOp1] at hConst hMm hDiv ⊢
    obtain ⟨qs, hCProd1, hq0, rfl⟩ := hConst1 hF64 hVs1 hSc hConst
    obtain ⟨_, hDiv⟩ := option_ite_some_none hDiv
    simp only [show 0 < shapeProd cTy.shape.toList from hCProd1.symm ▸ Nat.zero_lt_one, ↓reduceDIte, hq0, beq_eq_false_iff_ne.mpr hScNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hDiv
    subst hDiv; exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· / qSc) (hDivAlg _ _ _ · hEq)
  · intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y _ hF64 hVs1 hOld hSc hNew hEq hConst hMm hMul
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConst hMm ⊢; dsimp only [ratCoreAllEvalOp1] at hConst hMm ⊢
    obtain ⟨qs, hCProd1, hq0, rfl⟩ := hConst1 hF64 hVs1 hSc hConst
    have hMSh : m.shape = outTy.shape.toList := ratEvalMatmul_shape trA trB oldBits a b m outTy hMm
    have hYEq : y = ratMapTensorF (· * qSc) m := by
      rcases hMul with hMul | hMul <;> (rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hMul; dsimp only [ratCoreAllEvalOp1] at hMul)
      · by_cases hEqSh : m.shape = cTy.shape.toList
        · simp only [hEqSh, ↓reduceDIte] at hMul; obtain ⟨_, hMul⟩ := option_ite_some_none hMul; cases hMul
          exact tensorVal_eq_of_data rfl fun ⟨iv, ilt⟩ => by simp only [ratMapTensorF, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq ilt (by rw [hEqSh, hCProd1])), hq0]
        · simp only [hEqSh, ↓reduceDIte] at hMul
          simp only [hMSh, hCProd1, beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.zero_lt_one, ↓reduceDIte, Option.some.injEq] at hMul
          exact hMul.symm.trans (tensorVal_eq_of_data rfl fun ⟨_, _⟩ => by dsimp only [ratMapTensorF]; rw [hq0])
      · by_cases hEqSh : cTy.shape.toList = m.shape
        · simp only [hEqSh, ↓reduceDIte] at hMul; obtain ⟨_, hMul⟩ := option_ite_some_none hMul; cases hMul
          exact tensorVal_eq_of_data hEqSh fun ⟨iv, ilt⟩ => by
            obtain rfl : iv = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq ilt hCProd1); dsimp only [ratMapTensorF]; rw [hq0]; exact Rat.mul_comm qSc _
        · simp only [hEqSh, ↓reduceDIte] at hMul
          simp only [beq_eq_false_iff_ne.mpr (fun h => hEqSh (h.trans hMSh.symm)), Bool.false_and, Bool.false_eq_true, ↓reduceIte, hMSh, hCProd1, beq_self_eq_true, Bool.and_self, Nat.zero_lt_one, ↓reduceDIte, Option.some.injEq] at hMul
          exact hMul.symm.trans (tensorVal_eq_of_data rfl fun ⟨_, _⟩ => by dsimp only [ratMapTensorF]; rw [hq0]; exact Rat.mul_comm qSc _)
    rw [hYEq]; exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· * qSc) (hMulAlg _ _ _ · hEq)

private theorem ratEvalConv_nonDegen {Op : Type} (sem : OpSemantics Op Rat)
    (mkConv : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ConvActivation → Op)
    (hEval : ∀ kh kw sh sw pads groups x w b ty,
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x, w, b] [ty] = (ratEvalConv .none x w (some b) ty).map (fun r => [r])) :
    ∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (x1 x2 w1 w2 b1 b2 yx1 yx2 yw1 yw2 yb1 yb2 : TensorVal Rat) (ty : TensorType),
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yx1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x2, w1, b1] [ty] = some [yx2] ∧ yx1 ≠ yx2 ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yw1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w2, b1] [ty] = some [yw2] ∧ yw1 ≠ yw2 ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yb1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b2] [ty] = some [yb2] ∧ yb1 ≠ yb2 := by
  refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1,
    ratConstTensorF [1, 1, 1, 1] 1, ratConstTensorF [1, 1, 1, 1] 2, ratConstTensorF [1, 1, 1, 1] 1, ratConstTensorF [1, 1, 1, 1] 3,
    ratConstTensorF [1] 0, ratConstTensorF [1] 5,
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (2 * 1 + 0),
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 3 + 0),
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 1 + 5), { shape := #[1, 1, 1, 1], dtype := .fp16 },
    ?_, ?_, ratConstTensorF_ne Nat.zero_lt_one (by rw [Rat.add_zero, Rat.add_zero, Rat.mul_one, Rat.mul_one]; exact rat_ne_of_num rfl),
    ?_, ?_, ratConstTensorF_ne Nat.zero_lt_one (by rw [Rat.add_zero, Rat.add_zero, Rat.one_mul, Rat.one_mul]; exact rat_ne_of_num rfl),
    ?_, ?_, ratConstTensorF_ne Nat.zero_lt_one (by rw [Rat.mul_one, Rat.add_zero, Rat.add_def]; exact rat_ne_of_num rfl)⟩ <;>
    (rw [hEval, ratOptMap_singleton_eq]; exact ratEvalConv_unit _ _ (some _))

private theorem ratEvalConv_act_step {convAct : ConvActivation} {x w c y : TensorVal Rat} {b? : Option (TensorVal Rat)} {convTy : TensorType}
    (hC : ratEvalConv .none x w b? convTy = some c)
    (hAct : (if c.shape == convTy.shape.toList then some (ratMapTensorF (ratActFnF convAct) c) else none) = some y) :
    ratEvalConv convAct x w b? convTy = some y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ratEvalConv_elim hC
  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hAct; exact ratEvalConv_act_fuse hC hAct.symm

theorem coreFusionAllLawsInhabited : CoreFusionAllLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let ty4 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1; let w1 := ratConstTensorF [1, 1, 1, 1] 1
  have hConv1 : ratCoreAllSemantics.evalOp (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none) [x1, w1] [ty1] = some [x1] :=
    mkSingleOutSemantics_evalOp_eq.mpr (by have h := ratEvalConv_unit 1 1 none; dsimp only [Option.map_none, Option.getD_none] at h; rwa [Rat.mul_one, Rat.add_zero] at h)
  refine ⟨ratCoreAllSemantics, ?_, ?_, ratCoreAll_convAddBiasLaw, ratCoreAll_matmulTransposeLaw,
    ratCoreAll_matmulScaleLaw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ratEvalConv_nonDegen ratCoreAllSemantics CoreOp.conv fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  · intro x s y sigTy outTy _ hsig hmul
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hsig ⊢; dsimp only [ratCoreAllEvalOp1] at hsig ⊢
    obtain ⟨_, hsig⟩ := option_ite_some_none hsig; cases hsig
    rcases hmul with hmul | hmul <;>
      (rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hmul; dsimp only [ratCoreAllEvalOp1] at hmul
       simp only [show (ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x).shape = x.shape from rfl, ↓reduceDIte] at hmul
       obtain ⟨hEqTy, hmul⟩ := option_ite_some_none hmul; cases hmul; simp only [hEqTy, ↓reduceIte, Option.some.injEq])
    · rfl
    · exact tensorVal_eq_of_data rfl fun i => Rat.mul_comm (x.data i) (ratSigF (x.data i))
  · intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hTyEq hConv hLut
    subst hTyEq; rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConv hLut ⊢
    have hfn : ratNeActFnF neAct = ratActFnF convAct := by cases neAct with | copy => cases hAct | relu => cases hAct; rfl | lut _ => cases hAct; rfl
    have hL' : (if c.shape == convTy.shape.toList then some (ratMapTensorF (ratActFnF convAct) c) else none) = some y := by dsimp only [ratCoreAllEvalOp1] at hLut; rwa [hfn] at hLut
    cases hasBias with
    | false => rcases convIns with _ | ⟨x, _ | ⟨w, _ | _⟩⟩ <;> first | exact ratEvalConv_act_step hConv hL' | cases hConv
    | true => rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> first | exact ratEvalConv_act_step hConv hL' | cases hConv
  · let s := ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x1
    exact ⟨x1, s, { shape := [1, 1, 1, 1], data := fun i => x1.data i * s.data i }, ty1, rfl, rfl⟩
  · exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], x1, ratMapTensorF (ratNeActFnF .relu) x1, ty1, hConv1, rfl⟩
  · refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, .f32 #[1.0], ty1, ty1, x1, w1, x1, x1, ratConstTensorF [1, 1, 1, 1] 2,
      rfl, rfl, mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1 rfl (by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl) rfl), hConv1, ?_⟩
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]
    simp only [x1, ty1, ratConstTensorF, beq_self_eq_true, show isChannelBiasShapeCore #[1, 1, 1, 1] #[1, 1, 1, 1] = true from rfl, Bool.and_self, ↓reduceIte, Option.some.injEq]
    exact tensorVal_eq_of_data rfl fun i => by
      simp only [ratBiasVal, ratChannelIdx, Nat.lt_one_iff.mp i.isLt, shapeProd, Nat.mul_one, Nat.zero_div, Nat.zero_mod, Nat.zero_lt_one, ↓reduceDIte]; rw [Rat.add_def]; rfl
  · let a4 := ratConstTensorF [1, 1, 2, 2] 1
    obtain ⟨a4T, hTrA4⟩ := evalTranspose_0132_exists_4D Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two a4 rfl
    have hShT : a4T.shape = [1, 1, 2, 2] := (evalTranspose_0132_data_poly Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two rfl hTrA4).1
    exact ⟨0x3c00, #[0, 1, 3, 2], ty4, ty4, ty4, a4, a4T, a4, ratMatmulGrid false false 1 1 2 2 2 a4T a4, hShT, rfl, rfl, mkSingleOutSemantics_evalOp_eq.mpr hTrA4,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [show f16ToRat? 0x3c00 = some 1 from rfl, hShT]; rfl⟩
  · let a4 := ratConstTensorF [1, 1, 2, 2] 1; let m := ratMatmulGrid false false 1 1 2 2 2 a4 a4
    have hSc1 : f16ToRat? 0x3c00 = some 1 := rfl; have hScHalf : f16ToRat? 0x3800 = some (mkRat 1 2) := rfl
    exact ⟨0x3c00, 0x3800, 0x3800, 1, mkRat 1 2, mkRat 1 2, a4, a4, m, ratMapTensorF (· * mkRat 1 2) m, ty4, hSc1, hScHalf, hScHalf, (Rat.one_mul _).symm,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [hSc1]; rfl,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [hScHalf]; rfl⟩
  · have hP : ty1f32.hasPositiveDims = true := by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl
    exact ⟨ratConstTensorF [1] 1, ratConstTensorF [1] 2, ty1f32, mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1f32 rfl hP rfl),
      mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 2.0 2 ty1f32 rfl hP rfl), ratConstTensorF_ne Nat.zero_lt_one (rat_ne_of_num rfl)⟩
  · have h2 : f16ToRat? 0x4000 = some 2 := rfl
    exact ⟨x1, ratMapTensorF (· * (2 : Rat)) x1, ratMapTensorF (· / (2 : Rat)) x1, ty1,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [h2]; rfl,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [h2]; rfl,
      fun heq => by have h0 := ratTensor_data0_eq heq Nat.zero_lt_one Nat.zero_lt_one; change (1 : Rat) * 2 = 1 at h0; rw [Rat.one_mul] at h0; exact rat_ne_of_num rfl h0,
      fun heq => by
        have h0 := ratTensor_data0_eq heq Nat.zero_lt_one Nat.zero_lt_one; change (1 : Rat) / 2 = 1 at h0
        have hmul := congrArg (· * (2 : Rat)) h0
        rw [Rat.div_def, Rat.one_mul, Rat.mul_comm (2 : Rat)⁻¹, Rat.mul_inv_cancel _ (rat_ne_of_num rfl), Rat.one_mul] at hmul; exact rat_ne_of_num rfl hmul⟩
  · let xNS : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => (i.val : Rat) }
    obtain ⟨yNS, hTrNS⟩ := evalTranspose_0132_exists_4D Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two xNS rfl
    obtain ⟨hyNSSh, hyNSData⟩ := evalTranspose_0132_data_poly Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two rfl hTrNS
    refine ⟨xNS, yNS, rfl, mkSingleOutSemantics_evalOp_eq.mpr hTrNS, fun heq => ?_⟩
    have h1 := congrArg (fun t : TensorVal Rat => if h : 1 < shapeProd t.shape then t.data ⟨1, h⟩ else 0) heq
    have hlt4 : 1 < 4 := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
    have hltY : 1 < shapeProd yNS.shape := hyNSSh.symm ▸ hlt4
    simp only [hltY, show 1 < shapeProd xNS.shape from hlt4, ↓reduceDIte] at h1
    rw [show yNS.data ⟨1, hltY⟩ = (2 : Rat) from hyNSData ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩] at h1; exact rat_ne_of_num rfl h1
  · let matA : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4 }
    let matB : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 1 }
    have h1 : f16ToRat? 0x3c00 = some 1 := rfl; have h2 : f16ToRat? 0x4000 = some 2 := rfl
    have h04 : 0 < 4 := Nat.zero_lt_succ 3; have h14 : 1 < 4 := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)); have h24 : 2 < 4 := Nat.lt_succ_of_lt (Nat.lt_succ_self 2)
    have hSum2 : ∀ f : Fin 2 → Rat, ratSum 2 f = f ⟨0, Nat.zero_lt_two⟩ + f ⟨1, Nat.lt_succ_self 1⟩ := fun f => by
      simp only [ratSum, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Rat.zero_add]; rfl
    have hGrid0 : ∀ (trA trB : Bool) (q : Rat), (ratMatmulGrid trA trB q 1 2 2 2 matA matB).data ⟨0, h04⟩ =
        q * (1 * 1 + (if trA then (3 : Rat) else 2) * (if trB then (0 : Rat) else 2)) := fun trA trB q => by
      dsimp only [ratMatmulGrid]; rw [hSum2]
      cases trA <;> cases trB <;> (simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) / (2 * 2) = 0 from rfl, show (0 : Nat) % (2 * 2) = 0 from rfl,
        Nat.zero_mul, Nat.zero_add, Nat.one_mul, show shapeProd matA.shape = 4 from rfl, show shapeProd matB.shape = 4 from rfl, h04, h14, h24, ↓reduceDIte]; rfl)
    have hEvalMm : ∀ (trA trB : Bool) (bits : UInt16) (q : Rat), f16ToRat? bits = some q →
        ratCoreAllSemantics.evalOp (.matmul trA trB bits) [matA, matB] [ty4] = some [ratMatmulGrid trA trB q 1 2 2 2 matA matB] := fun trA trB _ _ hq => by
      rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [hq]; cases trA <;> cases trB <;> rfl
    have hNe0 : ∀ {t1 t2 : TensorVal Rat} {q1 q2 : Rat} {h1 : 0 < shapeProd t1.shape} {h2 : 0 < shapeProd t2.shape},
        t1.data ⟨0, h1⟩ = q1 → t2.data ⟨0, h2⟩ = q2 → q1 ≠ q2 → t1 ≠ t2 := fun {t1 t2 _ _ h1 h2} hd1 hd2 hne heq => hne (hd1.symm.trans ((ratTensor_data0_eq heq h1 h2).trans hd2))
    have hFF0 : (ratMatmulGrid false false 1 1 2 2 2 matA matB).data ⟨0, h04⟩ = 5 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.one_mul, Rat.mul_one, Rat.mul_def, Rat.add_def]; rfl
    have hTF0 : (ratMatmulGrid true false 1 1 2 2 2 matA matB).data ⟨0, h04⟩ = 7 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.one_mul, Rat.mul_one, Rat.mul_def, Rat.add_def]; rfl
    have hFT0 : (ratMatmulGrid false true 1 1 2 2 2 matA matB).data ⟨0, h04⟩ = 1 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.one_mul, Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    have hSc0 : (ratMatmulGrid false false 2 1 2 2 2 matA matB).data ⟨0, h04⟩ = 10 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.mul_one, Rat.mul_def, Rat.add_def, Rat.mul_def]; rfl
    exact ⟨matA, matB, _, _, _, _, ty4, hEvalMm false false 0x3c00 1 h1, hEvalMm true false 0x3c00 1 h1, hEvalMm false true 0x3c00 1 h1, hEvalMm false false 0x4000 2 h2,
      hNe0 hFF0 hTF0 (rat_ne_of_num rfl), hNe0 hFF0 hFT0 (rat_ne_of_num rfl), hNe0 hTF0 hFT0 (rat_ne_of_num rfl), hNe0 hFF0 hSc0 (rat_ne_of_num rfl)⟩

private def ratBnValidVar (cout : Nat) (qEps : Rat) (var : TensorVal Rat) : Bool :=
  (List.range cout).all fun oc =>
    let qVar := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
    match ratSqrt? (qVar + qEps) with
    | some r => decide (0 < r)
    | none => false

private def ratEvalBatchNorm (eps : Float) (c sc bnB mean var : TensorVal Rat) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  if !(c.shape == outTy.shape.toList && c.shape.length == 4) then none
  else
    let cout := c.shape[1]!
    if !(cout > 0 && shapeProd sc.shape == cout && shapeProd bnB.shape == cout &&
         shapeProd mean.shape == cout && shapeProd var.shape == cout) then none
    else match f64ToRat? eps with
      | none => none
      | some qEps =>
        if !ratBnValidVar cout qEps var then none
        else
          some {
            shape := c.shape
            data := fun i =>
              let oc := ratChannelIdx c.shape i.val
              let qSc := if hs : oc < shapeProd sc.shape then sc.data ⟨oc, hs⟩ else 0
              let qB := if hb : oc < shapeProd bnB.shape then bnB.data ⟨oc, hb⟩ else 0
              let qM := if hm : oc < shapeProd mean.shape then mean.data ⟨oc, hm⟩ else 0
              let qV := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
              let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
              (c.data i - qM) * (qSc * qInv) + qB
          }

private def ratHighEvalOp1 (op : HighOp) (ins : List (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  match op with
  | .core (.const p) => match ins with | [] => ratEvalConst p outTy | _ => none
  | .core (.conv _ _ _ _ _ _ false act) => match ins with | [x, w] => ratEvalConv act x w none outTy | _ => none
  | .core (.conv _ _ _ _ _ _ true act) => match ins with | [x, w, b] => ratEvalConv act x w (some b) outTy | _ => none
  | .gelu .exact => match ins with
    | [c] => if c.shape == outTy.shape.toList then some (ratMapTensorF (ratActFnF (.lut .gelu)) c) else none
    | _ => none
  | .batchNorm eps => match ins with | [c, sc, bnB, mean, var] => ratEvalBatchNorm eps c sc bnB mean var outTy | _ => none
  | _ => none

private def ratHighSemantics : OpSemantics HighOp Rat :=
  mkSingleOutSemantics ratHighEvalOp1

private theorem rat_sub_mul_f (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem rat_bn_algebra (lin qBOrig qMean qFac qBnB : Rat) :
    (lin + qBOrig - qMean) * qFac + qBnB =
    lin * qFac + (qBOrig * qFac + (qBnB - qMean * qFac)) := by
  rw [rat_sub_mul_f, Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc]
  congr 1; congr 1; exact Rat.add_comm _ _

private theorem ratEvalBatchNorm_unit :
    ratEvalBatchNorm 0.0 (ratConstTensorF [1, 1, 1, 1] 1) (ratConstTensorF [1] 2)
      (ratConstTensorF [1] 3) (ratConstTensorF [1] 1) (ratConstTensorF [1] 4)
      { shape := #[1, 1, 1, 1], dtype := .fp16 } =
    some (ratConstTensorF [1, 1, 1, 1] 3) := by
  let vVal := ratConstTensorF [1] 4
  change ratEvalBatchNorm 0.0 (ratConstTensorF [1, 1, 1, 1] 1) (ratConstTensorF [1] 2)
    (ratConstTensorF [1] 3) (ratConstTensorF [1] 1) vVal { shape := #[1, 1, 1, 1], dtype := .fp16 } = _
  unfold ratEvalBatchNorm
  have h0 : f64ToRat? (0.0 : Float) = some 0 := rfl
  have hSq4 : ratSqrt? (4 : Rat) = some 2 :=
    (show (2 : Rat) * 2 = 4 by rw [Rat.mul_def]; rfl) ▸
      ratSqrt?_sq_of_pos 2 (by rw [Rat.lt_iff]; exact Int.ofNat_lt.mpr Nat.zero_lt_two)
  have hval : ratBnValidVar 1 0 vVal = true := by
    unfold ratBnValidVar
    simp only [List.range_succ, List.range_zero, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
      vVal, ratConstTensorF, shapeProd, Nat.mul_one, Nat.zero_lt_one, ↓reduceDIte, Rat.add_zero, hSq4,
      decide_eq_true_eq]
    rw [Rat.lt_iff]; exact Int.ofNat_lt.mpr Nat.zero_lt_two
  have hvSh : vVal.shape = [1] := rfl
  simp only [h0, hvSh, hval, ratConstTensorF, shapeProd, Nat.mul_one, beq_self_eq_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
    List.getElem!_cons_succ, List.getElem!_cons_zero, show decide ((1 : Nat) > 0) = true from rfl,
    Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  simp only [vVal, ratConstTensorF, ratChannelIdx, hi0, Nat.mul_one, Nat.div_one, Nat.zero_mod,
    Nat.zero_lt_one, ↓reduceDIte, Rat.sub_self, Rat.zero_mul, Rat.zero_add]

private theorem rat_inv_sq_sqrt {inv v : Rat} (hPos : 0 < inv) (hSq : inv * inv * v = 1) :
    ratSqrt? v = some inv⁻¹ ∧ 1 / inv⁻¹ = inv := by
  have hNe : inv ≠ 0 := Rat.ne_of_gt hPos
  have hrSq : inv⁻¹ * inv⁻¹ = v := by
    have h2 : inv⁻¹ * inv⁻¹ * (inv * inv) = 1 := by
      calc inv⁻¹ * inv⁻¹ * (inv * inv)
          = (inv⁻¹ * inv) * (inv⁻¹ * inv) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc inv⁻¹ inv, Rat.mul_comm inv⁻¹ inv,
              Rat.mul_assoc inv, ← Rat.mul_assoc, Rat.mul_comm inv⁻¹ inv]
        _ = 1 * 1 := by rw [Rat.mul_comm inv⁻¹, Rat.mul_inv_cancel _ hNe]
        _ = 1 := Rat.mul_one 1
    calc inv⁻¹ * inv⁻¹ = (inv⁻¹ * inv⁻¹) * 1 := (Rat.mul_one _).symm
      _ = (inv⁻¹ * inv⁻¹) * ((inv * inv) * v) := by rw [hSq]
      _ = (inv⁻¹ * inv⁻¹ * (inv * inv)) * v := (Rat.mul_assoc _ _ _).symm
      _ = v := by rw [h2, Rat.one_mul]
  exact ⟨hrSq ▸ ratSqrt?_sq_of_pos inv⁻¹ (Rat.inv_pos.mpr hPos), by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_inv _⟩

private theorem ratEvalBatchNorm_elim {eps : Float} {c sc bnB mean var y : TensorVal Rat} {outTy : TensorType}
    {qEps : Rat} (hEps : f64ToRat? eps = some qEps)
    (h : ratEvalBatchNorm eps c sc bnB mean var outTy = some y) :
    y = {
      shape := c.shape
      data := fun i =>
        let oc := ratChannelIdx c.shape i.val
        let qSc := if hs : oc < shapeProd sc.shape then sc.data ⟨oc, hs⟩ else 0
        let qB := if hb : oc < shapeProd bnB.shape then bnB.data ⟨oc, hb⟩ else 0
        let qM := if hm : oc < shapeProd mean.shape then mean.data ⟨oc, hm⟩ else 0
        let qV := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
        let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
        (c.data i - qM) * (qSc * qInv) + qB
    } := by
  unfold ratEvalBatchNorm at h
  obtain ⟨_, h⟩ := option_ite_none_some h
  obtain ⟨_, h⟩ := option_ite_none_some h
  rw [hEps] at h; dsimp only at h
  obtain ⟨_, h⟩ := option_ite_none_some h
  exact (Option.some.inj h).symm

private theorem ratEvalConv_bn_fold {x : TensorVal Rat} {outTy scaleTy bnBTy meanTy varTy : TensorType}
    {wSh : List Nat} {cout d1 d2 d3 perOut : Nat} {qEps : Rat} {b? : Option (TensorVal Rat)}
    {wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew : Array Rat}
    (hWSh : wSh = [cout, d1, d2, d3]) (hOutPos : outTy.hasPositiveDims = true) (hOut4 : outTy.shape.size = 4)
    (hxPos : 0 < shapeProd x.shape) (hCoutOut : outTy.shape[1]! = cout) (hPerPos : d1 * (d2 * d3) > 0)
    (hPerEq : d1 * (d2 * d3) = perOut) (hScEq : scale.size = shapeProd scaleTy.shape.toList)
    (hBEq : bnB.size = shapeProd bnBTy.shape.toList) (hMEq : mean.size = shapeProd meanTy.shape.toList)
    (hVEq : var.size = shapeProd varTy.shape.toList)
    (hBiasEq : ∀ oc, oc < cout → ratBiasVal b? oc = bOrig.getD oc 0)
    (hAff : ExactBnAffineRat cout perOut qEps wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew) :
    ratEvalConv .none x { shape := wSh, data := fun i => wNew.getD i.val 0 }
      (some { shape := [cout], data := fun i => bNew.getD i.val 0 }) outTy =
    some {
      shape := outTy.shape.toList
      data := fun i =>
        let oc := ratChannelIdx outTy.shape.toList i.val
        let qSc := if _ : oc < shapeProd scaleTy.shape.toList then scale.getD oc 0 else 0
        let qB := if _ : oc < shapeProd bnBTy.shape.toList then bnB.getD oc 0 else 0
        let qM := if _ : oc < shapeProd meanTy.shape.toList then mean.getD oc 0 else 0
        let qV := if _ : oc < shapeProd varTy.shape.toList then var.getD oc 0 else 0
        let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
        let lin := ratSum (d1 * (d2 * d3)) fun k =>
          x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
          if _ : oc * (d1 * (d2 * d3)) + k.val < shapeProd wSh then
            wOrig.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0
        (lin + ratBiasVal b? oc - qM) * (qSc * qInv) + qB
    } := by
  subst hWSh
  obtain ⟨hCoutPos, _, _, _, hScSz, hBnBSz, hMeanSz, hVarSz, _, _, _, _, _, hChanEqs⟩ := hAff
  have hC1Eq : outTy.shape.toList[1]! = cout := (array_toList_getElem!_one outTy.shape hOut4).trans hCoutOut
  unfold ratEvalConv ratBiasOk
  simp only [hOutPos, hOut4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hxPos, ↓reduceDIte, list4?, hCoutOut, hCoutPos, hPerPos, decide_true, shapeProd_1d_eq, Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  let oc := ratChannelIdx outTy.shape.toList i.val
  have hocLt : oc < cout := by
    have hlt := ratChannelIdx_lt ((Array.length_toList (xs := outTy.shape)).trans hOut4) (hC1Eq ▸ hCoutPos) i.val
    rwa [hC1Eq] at hlt
  obtain ⟨hInvPos, hInvSq, hFacEq, hShEq, hBNewEq, hWNewEq⟩ := hChanEqs oc hocLt
  obtain ⟨hSqrt, hOneDivR⟩ := rat_inv_sq_sqrt hInvPos hInvSq
  simp only [ratActFnF, id, show ratChannelIdx outTy.shape.toList i.val = oc from rfl,
    Nat.lt_of_lt_of_eq hocLt (hScSz.symm.trans hScEq), Nat.lt_of_lt_of_eq hocLt (hBnBSz.symm.trans hBEq),
    Nat.lt_of_lt_of_eq hocLt (hMeanSz.symm.trans hMEq), Nat.lt_of_lt_of_eq hocLt (hVarSz.symm.trans hVEq),
    ↓reduceDIte, hSqrt, hOneDivR]
  rw [show ratBiasVal (some { shape := [cout], data := fun i => bNew.getD i.val 0 }) oc = bNew.getD oc 0 by
    simp only [ratBiasVal, shapeProd_1d_eq, hocLt, ↓reduceDIte], hBiasEq oc hocLt, ← hFacEq, hBNewEq, hShEq]
  have hSumEq :
      (ratSum (d1 * (d2 * d3)) fun k =>
        x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
        if _ : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] then
          wNew.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0) =
      (ratSum (d1 * (d2 * d3)) fun k =>
        x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
        if _ : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] then
          wOrig.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0) * factor.getD oc 0 := by
    rw [← ratSum_mul_right]; apply ratSum_congr; intro k
    have hltW : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] := by
      simp only [shapeProd, Nat.mul_one]; exact mul_add_lt_mul hocLt k.isLt
    simp only [hltW, ↓reduceDIte]
    have hwk := hWNewEq k.val (hPerEq ▸ k.isLt); rw [← hPerEq] at hwk; rw [hwk, ← Rat.mul_assoc]
  rw [hSumEq]; exact (rat_bn_algebra _ _ _ _ _).symm

private theorem ratHigh_convBatchNormLaw : ConvBatchNormFusionLaw ratHighSemantics := by
  intro kh kw sh sw pads groups hasBias eps
    wPay scalePay bnBPay meanPay varPay wTy scaleTy bnBTy meanTy varTy outTy
    wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 wF64New bF64New
    qEps wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew
    x wVal scaleVal bnBVal meanVal varVal c y convIns
    hWShape4 cout perOut hEps hWF64 hWOrigR hBOrigR hWConst hIns
    hScF64 hBF64 hMF64 hVF64 hScR hBR hMR hVR hWNewR hBNewR hAff
    hScConst hBConst hMConst hVConst hConv hBn
  rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq] at hWConst hScConst hBConst hMConst hVConst hConv hBn
  have hAff' := hAff
  obtain ⟨hCoutPos, _, hWOrigSz, hBOrigSz, _, _, _, _, _, _, _, hWNewSz, hBNewSz, _⟩ := hAff'
  obtain ⟨hWPos, hWProd, hwValEq⟩ := ratEvalConst_elim_known hWF64 hWOrigR hWConst
  obtain ⟨_, hScProd, hscValEq⟩ := ratEvalConst_elim_known hScF64 hScR hScConst
  obtain ⟨_, hBProd, hbValEq⟩ := ratEvalConst_elim_known hBF64 hBR hBConst
  obtain ⟨_, hMProd, hmValEq⟩ := ratEvalConst_elim_known hMF64 hMR hMConst
  obtain ⟨_, hVProd, hvValEq⟩ := ratEvalConst_elim_known hVF64 hVR hVConst
  have hWLen4 : wTy.shape.toList.length = 4 := (Array.length_toList (xs := wTy.shape)).trans hWShape4
  rcases hsW : wTy.shape.toList with _ | ⟨cW, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;>
    try (rw [hsW] at hWLen4; cases hWLen4)
  have hcWEq : cW = cout := by dsimp only [cout]; rw [← Array.toArray_toList (xs := wTy.shape), hsW]; rfl
  subst hcWEq
  have hPerEq : d1 * (d2 * d3) = perOut :=
    (Nat.mul_left_cancel hCoutPos (hWOrigSz.symm.trans (hWProd.trans (by
      rw [hsW]; simp only [shapeProd, Nat.mul_one])))).symm
  have hConvUnf : ∃ (b? : Option (TensorVal Rat)),
      ratEvalConv .none x { shape := wTy.shape.toList, data := fun i => wOrig.getD i.val 0 } b? outTy = some c ∧
      (∀ oc, oc < cout → ratBiasVal b? oc = bOrig.getD oc 0) := by
    rcases hIns with ⟨hInsEq, hZeroB⟩ | ⟨bPay, bTy, bVal, hBF, _, hBConst', hInsEq⟩
    · rw [hInsEq, hwValEq] at hConv
      cases hasBias with | true => cases hConv | false => exact ⟨none, hConv, fun oc hoc => (hZeroB oc hoc).symm⟩
    · rw [hInsEq, hwValEq] at hConv
      cases hasBias with | false => cases hConv | true =>
      rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq] at hBConst'
      obtain ⟨_, hBiProd, hBiEq⟩ := ratEvalConst_elim_known hBF hBOrigR hBConst'
      rw [hBiEq] at hConv
      exact ⟨some { shape := bTy.shape.toList, data := fun i => bOrig.getD i.val 0 }, hConv,
        fun oc hoc => by simp only [ratBiasVal, Nat.lt_of_lt_of_eq hoc (hBOrigSz.symm.trans hBiProd), ↓reduceDIte]⟩
  obtain ⟨b?, hConv', hBiasEq⟩ := hConvUnf
  obtain ⟨hOutPos, hOut4, hxPos, cW', d1', d2', d3', hWSh', hcW', _, hPerPos', _, hcEq⟩ := ratEvalConv_elim hConv'
  have hWListEq : [cout, d1, d2, d3] = [cW', d1', d2', d3'] := hsW.symm.trans hWSh'
  simp only [List.cons.injEq, and_true] at hWListEq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hWListEq
  have hYEq := ratEvalBatchNorm_elim hEps hBn
  rw [hscValEq, hbValEq, hmValEq, hvValEq, hcEq] at hYEq
  have hB1Pos : ({ shape := #[cout], dtype := .f32 } : TensorType).hasPositiveDims = true := by
    rw [TensorType.hasPositiveDims, ← Array.all_toList]
    simp only [List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true]; exact hCoutPos
  refine ⟨{ shape := wTy.shape.toList, data := fun i => wNew.getD i.val 0 },
          { shape := [cout], data := fun i => bNew.getD i.val 0 }, hsW, rfl, ?_, ?_, ?_⟩
  · rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratHighEvalOp1]; unfold ratEvalConst
    simp only [show ({ shape := wTy.shape, dtype := .f32 } : TensorType).hasPositiveDims = true from hWPos,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?, hWNewR,
      hWNewSz.trans (hWOrigSz.symm.trans hWProd), beq_self_eq_true]
  · rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratHighEvalOp1]; unfold ratEvalConst
    simp only [hB1Pos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?, hBNewR,
      show bNew.size = shapeProd [cout] from hBNewSz.trans (shapeProd_1d_eq cout).symm, beq_self_eq_true]
  · rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratHighEvalOp1]; rw [hYEq]
    exact ratEvalConv_bn_fold hsW hOutPos hOut4 hxPos hcW'.symm hPerPos' hPerEq
      hScProd hBProd hMProd hVProd hBiasEq hAff

private theorem bnAffineRat_unit (bOrig bNew : Rat) (hB : bNew = bOrig * 1 + 2) :
    ExactBnAffineRat 1 1 0 #[1] #[bOrig] #[2] #[3] #[1] #[4] #[mkRat 1 2] #[1] #[2] #[1] #[bNew] := by
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun oc hoc => ?_⟩
  obtain rfl : oc = 0 := Nat.lt_one_iff.mp hoc
  refine ⟨by change (0 : Rat) < mkRat 1 2; rw [Rat.lt_iff]; exact Int.zero_lt_one,
    by change mkRat 1 2 * mkRat 1 2 * (4 + 0) = 1; rw [Rat.add_zero, Rat.mul_def, Rat.mul_def]; rfl,
    by change (1 : Rat) = 2 * mkRat 1 2; rw [Rat.mul_def]; rfl,
    by change (2 : Rat) = 3 - 1 * 1; rw [Rat.mul_one, Rat.sub_def]; rfl,
    hB, fun k hk => ?_⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  exact (Rat.mul_one 1).symm

theorem highFusionLawsInhabited : HighFusionLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let wTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1; let w1 := ratConstTensorF [1, 1, 1, 1] 1
  have hC1 : ∀ (f : Float) (q : Rat), f64ToRat? f = some q →
      ratHighSemantics.evalOp (.core (.const (.f32 #[f]))) [] [ty1f32] = some [ratConstTensorF [1] q] :=
    fun f q hq => mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton f q ty1f32 hq (by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl) rfl)
  have hConvUnit1 : ratHighSemantics.evalOp (.core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)) [x1, w1] [ty1] = some [x1] :=
    mkSingleOutSemantics_evalOp_eq.mpr (by have h := ratEvalConv_unit 1 1 none; dsimp only [Option.map_none, Option.getD_none] at h; rwa [Rat.mul_one, Rat.add_zero] at h)
  refine ⟨ratHighSemantics, ?_, ratHigh_convBatchNormLaw,
    ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], x1, ratMapTensorF (ratActFnF (.lut .gelu)) x1, ty1, hConvUnit1, rfl⟩,
    ?_,
    ⟨ratConstTensorF [1] 1, ratConstTensorF [1] 2, ty1f32, hC1 1.0 1 rfl, hC1 2.0 2 rfl, ratConstTensorF_ne Nat.zero_lt_one (rat_ne_of_num rfl)⟩,
    ratEvalConv_nonDegen ratHighSemantics (fun kh kw sh sw pads groups hb act => .core (.conv kh kw sh sw pads groups hb act)) (fun _ _ _ _ _ _ _ _ _ _ => rfl),
    ⟨x1, ratConstTensorF [1] 2, ratConstTensorF [1] 3, ratConstTensorF [1] 1, ratConstTensorF [1] 4, ratConstTensorF [1, 1, 1, 1] 3,
      rfl, hC1 2.0 2 rfl, hC1 3.0 3 rfl, hC1 1.0 1 rfl, hC1 4.0 4 rfl, mkSingleOutSemantics_evalOp_eq.mpr ratEvalBatchNorm_unit, ratConstTensorF_ne Nat.zero_lt_one (rat_ne_of_num rfl)⟩⟩
  · intro kh kw sh sw pads groups hasBias convIns c y convTy outTy hTyEq hConv hGelu
    subst hTyEq; rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq] at hConv hGelu ⊢
    cases hasBias with
    | false => rcases convIns with _ | ⟨x, _ | ⟨w, _ | _⟩⟩ <;> first | exact ratEvalConv_act_step hConv hGelu | cases hConv
    | true => rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> first | exact ratEvalConv_act_step hConv hGelu | cases hConv
  · exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1,
      .f32 #[1.0], .f32 #[2.0], .f32 #[3.0], .f32 #[1.0], .f32 #[4.0], wTy4, ty1f32, ty1f32, ty1f32, ty1f32, ty1,
      #[1.0], #[0.0], #[2.0], #[3.0], #[1.0], #[4.0], #[1.0], #[2.0],
      0, #[1], #[0], #[2], #[3], #[1], #[4], #[mkRat 1 2], #[1], #[2], #[1], #[2],
      x1, w1, ratConstTensorF [1] 2, ratConstTensorF [1] 3, ratConstTensorF [1] 1, ratConstTensorF [1] 4, x1, ratConstTensorF [1, 1, 1, 1] 3,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun oc hoc => by obtain rfl : oc = 0 := Nat.lt_one_iff.mp hoc; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [show wTy4.shape[0]! = 1 from rfl, show (#[1.0] : Array Float).size / 1 = 1 from rfl]; exact bnAffineRat_unit 0 2 (by rw [Rat.zero_mul, Rat.zero_add]),
      mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 wTy4 rfl (by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl) rfl),
      hC1 2.0 2 rfl, hC1 3.0 3 rfl, hC1 1.0 1 rfl, hC1 4.0 4 rfl, hConvUnit1, mkSingleOutSemantics_evalOp_eq.mpr ratEvalBatchNorm_unit⟩

-- ============================================================================
-- 3. `fuseConvAddBiasCore` WF Preservation & Soundness
-- ============================================================================

private inductive ConvAddBiasMatch1 {β : Type}
    (k : Nat → Nat → Nat → Nat → Array Nat → Nat → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Option β)
    (op1 : CoreOp) (in1 : List ValueId) (out1 : List (ValueId × TensorType))
    (op2 : CoreOp) (in2 : List ValueId) (out2 : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (xId wId o1 : ValueId) (convOutTy : TensorType)
      (bPay : ConstPayload) (o2 : ValueId) (bTy : TensorType)
      (h1 : op1 = .conv kh kw sh sw pads groups false .none) (h2 : in1 = [xId, wId]) (h3 : out1 = [(o1, convOutTy)])
      (h4 : op2 = .const bPay) (h5 : in2 = []) (h6 : out2 = [(o2, bTy)])
      (hk : k kh kw sh sw pads groups xId wId o1 convOutTy bPay o2 bTy = some r) :
      ConvAddBiasMatch1 k op1 in1 out1 op2 in2 out2 r

private theorem convAddBiasCheckSide_match1_some {β : Type} {op1 : CoreOp} {in1 : List ValueId} {out1 : List (ValueId × TensorType)}
    {op2 : CoreOp} {in2 : List ValueId} {out2 : List (ValueId × TensorType)}
    {k : Nat → Nat → Nat → Nat → Array Nat → Nat → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.convAddBiasCheckSide.match_1 (fun _ _ _ _ _ _ => Option β) op1 in1 out1 op2 in2 out2 k (fun _ _ _ _ _ _ => none) = some r) :
    ConvAddBiasMatch1 k op1 in1 out1 op2 in2 out2 r := by
  cases op1 with
  | conv kh kw sh sw pads groups hasBias act =>
    cases hasBias with | true => exact (none_ne_some h).elim | false =>
    cases act with
    | none =>
      rcases in1 with _ | ⟨xId, _ | ⟨wId, _ | _⟩⟩ <;> try exact (none_ne_some h).elim
      rcases out1 with _ | ⟨⟨o1, convOutTy⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
      cases op2 with
      | const bPay =>
        rcases in2 with _ | _ <;> try exact (none_ne_some h).elim
        rcases out2 with _ | ⟨⟨o2, bTy⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
        exact .mk kh kw sh sw pads groups xId wId o1 convOutTy bPay o2 bTy rfl rfl rfl rfl rfl rfl h
      | _ => exact (none_ne_some h).elim
    | _ => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

private theorem ruleFuseConvAddBias_match1_some {β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : ValueId → ValueId → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvAddBias.match_1 (fun _ _ _ => Option β) op ins outs k (fun _ _ _ => none) = some r) :
    ∃ a b o ty, op = .elemBinary .add ∧ ins = [a, b] ∧ outs = [(o, ty)] ∧ k a b o ty = some r := by
  cases op with
  | elemBinary bop =>
    cases bop with
    | add =>
      rcases ins with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact (none_ne_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
      exact ⟨a, b, o, ty, rfl, rfl, rfl, h⟩
    | _ => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

private inductive ConvAddBiasSideData (g : SSAGraph CoreOp) (idx : Nat) (addOutTy : TensorType)
    (convOutId biasId : ValueId) (g' : SSAGraph CoreOp) : Prop where
  | mk (j1 j2 : Nat) (hj1Lt : j1 < idx) (hj2Lt : j2 < idx) (hj1Sz : j1 < g.nodes.size) (hj2Sz : j2 < g.nodes.size)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (xId wId : ValueId) (bPay : ConstPayload) (bTy : TensorType)
      (hJ1Op : (g.nodes[j1]'hj1Sz).op = .conv kh kw sh sw pads groups false .none)
      (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [xId, wId]) (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(convOutId, addOutTy)])
      (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const bPay) (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = []) (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(biasId, bTy)])
      (hShOk : isChannelBiasShapeCore bTy.shape addOutTy.shape = true) (hF64 : bPay.toFloat64?.isSome = true)
      (hgEq : g' = (if bTy.shape == #[addOutTy.shape[1]!] then
          rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name)
        else
          insertBeforeAndRewriteNode g idx
            [{ name := s!"{(g.nodes[j1]'hj1Sz).name}_bias_1d", op := .const bPay, inputs := #[],
               outputs := #[(g.nextValueId, { shape := #[addOutTy.shape[1]!], dtype := bTy.dtype })] }]
            (.conv kh kw sh sw pads groups true .none) #[xId, wId, g.nextValueId] (some (g.nodes[j1]'hj1Sz).name))) :
      ConvAddBiasSideData g idx addOutTy convOutId biasId g'

private theorem convAddBiasCheckSide_elim {g : SSAGraph CoreOp} {idx : Nat}
    {convOutId biasId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    ConvAddBiasSideData g idx addOutTy convOutId biasId g' := by
  unfold convAddBiasCheckSide at h
  obtain ⟨_, h⟩ := option_ite_some_none h
  generalize hfp1 : findSoleProducerBefore g.nodes.toList idx convOutId = o1 at h
  generalize hfp2 : findSoleProducerBefore g.nodes.toList idx biasId = o2 at h
  rcases o1 with _ | convNd; · cases h
  rcases o2 with _ | biasNd; · cases h
  dsimp only at h
  obtain ⟨j1, hj1Lt, hj1Sz, midTy1, hgetJ1', hJ1Out0⟩ := findSoleProducerBefore_some_idx hfp1
  obtain ⟨j2, hj2Lt, hj2Sz, midTy2, hgetJ2', hJ2Out0⟩ := findSoleProducerBefore_some_idx hfp2
  obtain ⟨kh, kw, sh, sw, pads, groups, xId, wId, _, midTy1', bPay, _, midTy2',
    hJ1Op, hJ1In, hJ1Out, hJ2Op, hJ2In, hJ2Out, h⟩ := convAddBiasCheckSide_match1_some h
  obtain ⟨hcond, hBody⟩ := option_ite_some_none h
  simp only [Bool.and_eq_true] at hcond
  have h1 : midTy1' = midTy1 := by rw [hJ1Out0] at hJ1Out; cases hJ1Out; rfl
  have h2 : midTy2' = midTy2 := by rw [hJ2Out0] at hJ2Out; cases hJ2Out; rfl
  subst midTy1'; subst midTy2'
  have hTyEq : midTy1 = addOutTy := tensorType_eq_of_beq_f hcond.1.1
  subst addOutTy
  have hgEq : g' = (if midTy2.shape == #[midTy1.shape[1]!] then
      rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name)
    else
      insertBeforeAndRewriteNode g idx
        [{ name := s!"{(g.nodes[j1]'hj1Sz).name}_bias_1d", op := .const bPay, inputs := #[],
           outputs := #[(g.nextValueId, { shape := #[midTy1.shape[1]!], dtype := midTy2.dtype })] }]
        (.conv kh kw sh sw pads groups true .none) #[xId, wId, g.nextValueId] (some (g.nodes[j1]'hj1Sz).name)) := by
    cases hShape : (midTy2.shape == #[midTy1.shape[1]!]) <;>
      (simp only [hShape, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBody ⊢; rw [← hBody, hgetJ1'])
  exact .mk j1 j2 hj1Lt hj2Lt hj1Sz hj2Sz kh kw sh sw pads groups xId wId bPay midTy2
    (hgetJ1'.symm ▸ hJ1Op) (hgetJ1'.symm ▸ hJ1In) (hgetJ1'.symm ▸ hJ1Out0)
    (hgetJ2'.symm ▸ hJ2Op) (hgetJ2'.symm ▸ hJ2In) (hgetJ2'.symm ▸ hJ2Out0)
    hcond.1.2 hcond.2 hgEq

private theorem convAddBiasCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    WellFormed g' := by
  obtain ⟨j1, j2, hj1Lt, hj2Lt, hj1Sz, hj2Sz, kh, kw, sh, sw, pads, groups, xId, wId, bPay, bTy,
    _, hJ1In, _, _, _, hJ2Out, hShOk, _, rfl⟩ := convAddBiasCheckSide_elim h
  have hxDef : xId ∈ g.allDefinedIdsBefore idx := defBeforeUse_of_lt hwf hj1Lt hj1Sz (hJ1In.symm ▸ List.mem_cons_self ..)
  have hwDef : wId ∈ g.allDefinedIdsBefore idx := defBeforeUse_of_lt hwf hj1Lt hj1Sz (hJ1In.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases h1D : (bTy.shape == #[addOutTy.shape[1]!]) with
  | true =>
    simp only [↓reduceIte]
    have hbDef : biasId ∈ g.allDefinedIdsBefore idx :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.nodes[j2]'hj2Sz,
        getElem_mem_take_of_lt hj2Lt hj2Sz, by unfold IRNode.outputIds; rw [hJ2Out]; exact List.mem_cons_self ..⟩)
    apply rewriteNodeInPlace_preservesWF hwf hidx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId]
      (some (g.nodes[j1]'hj1Sz).name)
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold insertBeforeAndRewriteNode; rw [Array.getElem?_eq_getElem hidx]
    exact insertBeforeAndRewrite_preservesWF hwf hidx _ _ rfl
      (by intro p hp; rcases List.mem_singleton.mp hp with rfl; rfl)
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
            List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self])
      (by intro v hv; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
            List.map_cons, List.map_nil, List.mem_singleton] at hv; subst hv
          exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _))
      (by intro p hp o ho d hd
          rcases List.mem_singleton.mp hp with rfl
          rcases List.mem_singleton.mp ho with rfl
          rcases List.mem_singleton.mp hd with rfl
          exact (isChannelBiasShapeCore_elim hShOk).1)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact List.mem_append_left _ hxDef
          · exact List.mem_append_left _ hwDef
          · exact List.mem_append_right _ (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              IRNode.outputIds, List.map_cons, List.map_nil, List.mem_singleton]))

private theorem convAddBiasCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem) {g : SSAGraph CoreOp} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId addOutId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .add)
    (hIn : g.nodes[idx].inputs.toList = [convOutId, biasId] ∨ g.nodes[idx].inputs.toList = [biasId, convOutId])
    (hOut : g.nodes[idx].outputs.toList = [(addOutId, addOutTy)])
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') : SemRefines sem g g' := by
  obtain ⟨j1, j2, hj1Lt, hj2Lt, hj1Sz, hj2Sz, kh, kw, sh, sw, pads, groups, xId, wId, bPay, bTy,
    hJ1Op, hJ1In, hJ1Out, hJ2Op, hJ2In, hJ2Out, hShOk, hF64, hgEq⟩ := convAddBiasCheckSide_elim h
  have hStepData : ∀ {env envIdx envAfter : Env α},
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx → evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ tx tw tb y, envIdx xId = some tx ∧ envIdx wId = some tw ∧ envIdx biasId = some tb ∧
        shapesMatch [(addOutId, addOutTy)] [y] = true ∧ envAfter = bindOutputs envIdx [(addOutId, addOutTy)] [y] ∧
        (if bTy.shape == #[addOutTy.shape[1]!] then
          sem.evalOp (.conv kh kw sh sw pads groups true .none) [tx, tw, tb] [addOutTy] = some [y]
        else ∃ b1D : TensorVal α, b1D.shape = [addOutTy.shape[1]!] ∧
          sem.evalOp (.const bPay) [] [{ shape := #[addOutTy.shape[1]!], dtype := bTy.dtype }] = some [b1D] ∧
          sem.evalOp (.conv kh kw sh sw pads groups true .none) [tx, tw, b1D] [addOutTy] = some [y]) := by
    intro env envIdx envAfter hevPre hevI
    obtain ⟨cIns, tc, hlu1, hEnvC, hop1⟩ := evalNodes_take_node_at_j sem hwf hj1Lt hidx hJ1Out hevPre
    obtain ⟨tb, hEnvB, hop2⟩ := evalNodes_take_const_at_j sem hwf hj2Lt hidx hJ2In hJ2Out hevPre
    rw [hJ1In] at hlu1; rw [hJ1Op] at hop1; rw [hJ2Op] at hop2
    obtain ⟨tx, tw, hEnvX, hEnvW, hCInsEq⟩ := lookupAll_two_elim hlu1; rw [hCInsEq] at hop1
    obtain ⟨addIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hOut hevI; rw [hOp] at hopI
    have haddOp : sem.evalOp (.elemBinary .add) [tc, tb] [addOutTy] = some [y] ∨ sem.evalOp (.elemBinary .add) [tb, tc] [addOutTy] = some [y] := by
      rcases hIn with hIn1 | hIn2
      · rw [hIn1] at hluI; simp only [lookupAll, hEnvC, hEnvB, Option.some.injEq] at hluI; rw [← hluI] at hopI; exact Or.inl hopI
      · rw [hIn2] at hluI; simp only [lookupAll, hEnvC, hEnvB, Option.some.injEq] at hluI; rw [← hluI] at hopI; exact Or.inr hopI
    exact ⟨tx, tw, tb, y, hEnvX, hEnvW, hEnvB, hsmI, hAfterEq, hlaw kh kw sh sw pads groups bPay bTy addOutTy tx tw tb tc y hShOk hF64 hop2 hop1 haddOp⟩
  rw [hgEq]; cases hShape1D : (bTy.shape == #[addOutTy.shape[1]!]) with
  | true =>
    simp only [↓reduceIte]
    refine rewriteNodeInPlace_preservesSem sem hidx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name) fun env envIdx envAfter _ hevPre hevI => ?_
    obtain ⟨tx, tw, tb, y, hEnvX, hEnvW, hEnvB, hsmI, hAfterEq, hlawApp⟩ := hStepData hevPre hevI
    simp only [hShape1D, ↓reduceIte] at hlawApp; rw [hAfterEq]
    exact evalNode_singleOut_intro hOut (by simp only [lookupAll, hEnvX, hEnvW, hEnvB]) hlawApp hsmI
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold insertBeforeAndRewriteNode; rw [Array.getElem?_eq_getElem hidx]
    refine insertBeforeAndRewrite_preservesSem sem hwf hidx _ _ fun env envIdx envAfter _ hevPre hevI => ?_
    obtain ⟨tx, tw, tb, y, hEnvX, hEnvW, _, hsmI, hAfterEq, hlawApp⟩ := hStepData hevPre hevI
    simp only [hShape1D, Bool.false_eq_true, ↓reduceIte] at hlawApp
    obtain ⟨b1D, hb1DSh, hb1DConst, hFusedConv⟩ := hlawApp
    have hNeN : ∀ {v}, v ∈ g.allDefinedIds → (v == g.nextValueId) = false := fun hv => beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv))
    have hxNe := hNeN (allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz xId (hJ1In.symm ▸ List.mem_cons_self ..)))
    have hwNe := hNeN (allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz wId (hJ1In.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    let envPre' := Env.set envIdx g.nextValueId b1D
    exact ⟨envPre', bindOutputs envPre' [(addOutId, addOutTy)] [y],
      by simp only [evalNodes, evalNode, lookupAll, List.map_cons, List.map_nil, hb1DConst, shapesMatch, hb1DSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre'],
      evalNode_singleOut_intro hOut (by simp only [lookupAll, envPre', Env.set, hxNe, hwNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hEnvX, hEnvW]) hFusedConv hsmI,
      fun v hv => by rw [hAfterEq]; exact bindOutputs_agree envIdx envPre' [(addOutId, addOutTy)] [y] v (by simp only [envPre', Env.set, hNeN hv, Bool.false_eq_true, ↓reduceIte])⟩

private theorem ruleFuseConvAddBias_elim {g g' : SSAGraph CoreOp}
    (happ : ruleFuseConvAddBias.apply g = some g') :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size) (convOutId biasId outId : ValueId) (outTy : TensorType),
      (g.nodes[idx]'hidx).op = .elemBinary .add ∧
      ((g.nodes[idx]'hidx).inputs.toList = [convOutId, biasId] ∨
       (g.nodes[idx]'hidx).inputs.toList = [biasId, convOutId]) ∧
      (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] ∧
      convAddBiasCheckSide g idx outTy convOutId biasId = some g' := by
  unfold ruleFuseConvAddBias at happ
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some happ
  obtain ⟨a, b, outId, outTy, hOp, hIn, hOut, hmatch⟩ := ruleFuseConvAddBias_match1_some hmatch
  cases h1 : convAddBiasCheckSide g idx outTy a b with
  | some g1 =>
    rw [h1] at hmatch; cases hmatch
    exact ⟨idx, hidx', a, b, outId, outTy, hOp, Or.inl hIn, hOut, h1⟩
  | none =>
    rw [h1] at hmatch
    exact ⟨idx, hidx', b, a, outId, outTy, hOp, Or.inr hIn, hOut, hmatch⟩

theorem ruleFuseConvAddBias_preservesWF : ruleFuseConvAddBias.PreservesWF := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, _, _, _, _, hside⟩ := ruleFuseConvAddBias_elim happ
  exact convAddBiasCheckSide_wf hwf hidx hside

theorem ruleFuseConvAddBias_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem) : ruleFuseConvAddBias.PreservesSem sem := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, _, hOp, hIn, hOut, hside⟩ := ruleFuseConvAddBias_elim happ
  exact convAddBiasCheckSide_sem sem hlaw hwf hidx hOp hIn hOut hside

theorem fuseConvAddBiasCore_wf : WF_fuseConvAddBiasCore :=
  fun g hwf => dce_applyRewrites_single_wf ruleFuseConvAddBias ruleFuseConvAddBias_preservesWF _ g hwf

theorem fuseConvAddBiasCore_sound : S_fuseConvAddBiasCore :=
  fun sem hlaw g hwf => dce_applyRewrites_single_sem sem ruleFuseConvAddBias
    ruleFuseConvAddBias_preservesWF (ruleFuseConvAddBias_preservesSem sem hlaw) _ g hwf

-- ============================================================================
-- 4. `fuseMatmulCore` & Full `coreFuse` WF Preservation & Soundness
-- ============================================================================

private inductive CoreOpMatmulMatch {ε β : Type}
    (k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → Except ε (Option β))
    (op : CoreOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (trA trB : Bool) (sb : UInt16) (aId bId o : ValueId) (ty : TensorType)
      (h1 : op = .matmul trA trB sb) (h2 : ins = [aId, bId]) (h3 : outs = [(o, ty)]) (hk : k trA trB sb aId bId o ty = .ok (some r)) :
      CoreOpMatmulMatch k op ins outs r

private inductive MatmulScaleConstBinMatch {ε β : Type}
    (k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Except ε (Option β))
    (op1 : CoreOp) (in1 : List ValueId) (out1 : List (ValueId × TensorType))
    (op2 : CoreOp) (in2 : List ValueId) (out2 : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (trA trB : Bool) (oldBits : UInt16) (aId bId o1 : ValueId) (mmOutTy : TensorType) (cPay : ConstPayload) (o2 : ValueId) (cTy : TensorType)
      (h1 : op1 = .matmul trA trB oldBits) (h2 : in1 = [aId, bId]) (h3 : out1 = [(o1, mmOutTy)])
      (h4 : op2 = .const cPay) (h5 : in2 = []) (h6 : out2 = [(o2, cTy)]) (hk : k trA trB oldBits aId bId o1 mmOutTy cPay o2 cTy = .ok (some r)) :
      MatmulScaleConstBinMatch k op1 in1 out1 op2 in2 out2 r

private inductive FuseMatmulScaleMatch1 {ε β : Type}
    (k1 k2 : UInt16 → ValueId → ValueId → TensorType → Except ε (Option β))
    (k3 k4 : ValueId → ValueId → ValueId → TensorType → Except ε (Option β))
    (op : CoreOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | scalarMul (scBits : UInt16) (mmId o : ValueId) (ty : TensorType) (h1 : op = .elemUnary (.scalarMul scBits)) (h2 : ins = [mmId]) (h3 : outs = [(o, ty)]) (hk : k1 scBits mmId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r
  | scalarDiv (scBits : UInt16) (mmId o : ValueId) (ty : TensorType) (h1 : op = .elemUnary (.scalarDiv scBits)) (h2 : ins = [mmId]) (h3 : outs = [(o, ty)]) (hk : k2 scBits mmId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r
  | binDiv (mmId cId o : ValueId) (ty : TensorType) (h1 : op = .elemBinary .div) (h2 : ins = [mmId, cId]) (h3 : outs = [(o, ty)]) (hk : k3 mmId cId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r
  | binMul (aId bId o : ValueId) (ty : TensorType) (h1 : op = .elemBinary .mul) (h2 : ins = [aId, bId]) (h3 : outs = [(o, ty)]) (hk : k4 aId bId o ty = .ok (some r)) : FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r

private theorem matmulCheckTransposeSide_match1_ok {ε β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : Array Nat → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.matmulCheckTransposeSide.match_1 (fun _ _ _ => Except ε (Option β)) op ins outs k (fun _ _ _ => pure none) = .ok (some r)) :
    ∃ perm origInId o ty, op = .transpose perm ∧ ins = [origInId] ∧ outs = [(o, ty)] ∧ k perm origInId o ty = .ok (some r) := by
  cases op with
  | transpose perm =>
    rcases ins with _ | ⟨origInId, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    exact ⟨perm, origInId, o, ty, rfl, rfl, rfl, h⟩
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem coreOp_matmul_match_ok {ε β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.fuseMatmulTransposeStep.match_3 (fun _ _ _ => Except ε (Option β)) op ins outs k (fun _ _ _ => pure none) = .ok (some r)) :
    CoreOpMatmulMatch k op ins outs r := by
  cases op with
  | matmul trA trB sb =>
    rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    exact .mk trA trB sb aId bId o ty rfl rfl rfl h
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem matmulScale_constBin_match_ok {ε β : Type} {op1 : CoreOp} {in1 : List ValueId} {out1 : List (ValueId × TensorType)}
    {op2 : CoreOp} {in2 : List ValueId} {out2 : List (ValueId × TensorType)}
    {k : Bool → Bool → UInt16 → ValueId → ValueId → ValueId → TensorType → ConstPayload → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.matmulScaleMulCheckSide.match_5 (fun _ _ _ _ _ _ => Except ε (Option β)) op1 in1 out1 op2 in2 out2 k (fun _ _ _ _ _ _ => pure none) = .ok (some r)) :
    MatmulScaleConstBinMatch k op1 in1 out1 op2 in2 out2 r := by
  cases op1 with
  | matmul trA trB oldBits =>
    rcases in1 with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases out1 with _ | ⟨⟨o1, mmOutTy⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    cases op2 with
    | const cPay =>
      rcases in2 with _ | _ <;> try exact (ok_none_ne_ok_some h).elim
      rcases out2 with _ | ⟨⟨o2, cTy⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .mk trA trB oldBits aId bId o1 mmOutTy cPay o2 cTy rfl rfl rfl rfl rfl rfl h
    | _ => exact (ok_none_ne_ok_some h).elim
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem fuseMatmulScaleStep_match1_ok {ε β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k1 k2 : UInt16 → ValueId → ValueId → TensorType → Except ε (Option β)}
    {k3 k4 : ValueId → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.fuseMatmulScaleStep.match_1 (fun _ _ _ => Except ε (Option β)) op ins outs k1 k2 k3 k4 (fun _ _ _ => pure none) = .ok (some r)) :
    FuseMatmulScaleMatch1 k1 k2 k3 k4 op ins outs r := by
  cases op with
  | elemUnary uop =>
    cases uop with
    | scalarMul scBits =>
      rcases ins with _ | ⟨mmId, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .scalarMul scBits mmId o ty rfl rfl rfl h
    | scalarDiv scBits =>
      rcases ins with _ | ⟨mmId, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .scalarDiv scBits mmId o ty rfl rfl rfl h
    | _ => exact (ok_none_ne_ok_some h).elim
  | elemBinary bop =>
    cases bop with
    | div =>
      rcases ins with _ | ⟨mmId, _ | ⟨cId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .binDiv mmId cId o ty rfl rfl rfl h
    | mul =>
      rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
      exact .binMul aId bId o ty rfl rfl rfl h
    | _ => exact (ok_none_ne_ok_some h).elim
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem matmulCheckTransposeSide_elim {g : SSAGraph CoreOp} {idx : Nat}
    {ndName : String} {trA trB isLHS : Bool} {aTy bTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeSide g idx ndName trA trB aTy bTy isLHS inpId = .ok (some origInId)) :
    (if isLHS then trA else trB) = false ∧
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (perm : Array Nat) (trOutTy : TensorType),
      (g.nodes[j]'hjSz).op = .transpose perm ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB = true := by
  unfold matmulCheckTransposeSide at h
  obtain ⟨hCond0, h⟩ := ite_false_ok_some h
  obtain ⟨hAlreadyFalse, _⟩ := Bool.or_eq_false_iff.mp hCond0
  generalize hfp : findSoleProducerBefore g.nodes.toList idx inpId = otr at h
  rcases otr with _ | trNd; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨perm, origId', _, _, hJOp, hJIn, _, h⟩ := matmulCheckTransposeSide_match1_ok h
  cases hValid : isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB with
  | true =>
    simp only [hValid, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨hAlreadyFalse, j, hjLt, hjSz, perm, midTy,
      hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hValid⟩
  | false =>
    simp only [hValid, Bool.false_eq_true, ↓reduceIte] at h
    cases h4 : (aTy.shape.size == 4 && bTy.shape.size == 4 &&
        (decide (aTy.shape[2]! > 1) || decide (bTy.shape[2]! > 1)) && perm == #[0, 3, 2, 1]) with
    | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; exact (ok_none_ne_ok_some h).elim
    | true =>
      simp only [h4, ↓reduceIte] at h
      cases isLHS <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at h
         cases hkm : (aTy.shape[3]! != bTy.shape[2]!) <;> rw [hkm] at h
         · exact (ok_none_ne_ok_some h).elim
         · exact (error_ne_ok h).elim)

private inductive FuseMatmulTrStepData (g g' : SSAGraph CoreOp) : Prop where
  | lhs (idx : Nat) (hidx : idx < g.nodes.size) (trB : Bool) (scaleBits : UInt16) (aId bId outId : ValueId) (outTy aTy bTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (perm : Array Nat) (newA : ValueId)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul false trB scaleBits) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose perm) (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newA]) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)])
      (hValid : isValidMatmulTrPerm aTy.shape bTy.shape perm false trB = true) (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId])) :
      FuseMatmulTrStepData g g'
  | rhs (idx : Nat) (hidx : idx < g.nodes.size) (trA : Bool) (scaleBits : UInt16) (aId bId outId : ValueId) (outTy aTy bTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (perm : Array Nat) (newB : ValueId)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul trA false scaleBits) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose perm) (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newB]) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)])
      (hValid : isValidMatmulTrPerm aTy.shape bTy.shape perm trA false = true) (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB])) :
      FuseMatmulTrStepData g g'

private theorem fuseMatmulTransposeStep_elim {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : FuseMatmulTrStepData g g' := by
  unfold fuseMatmulTransposeStep at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatchExcept_graph_some h
  obtain ⟨trA, trB, scaleBits, aId, bId, outId, outTy, hIOp, hIIn, hIOut, hmatch⟩ := coreOp_matmul_match_ok hmatch
  generalize haTy : g.valueType? aId = oa at hmatch
  generalize hbTy : g.valueType? bId = ob at hmatch
  rcases oa with _ | aTy; · exact (ok_none_ne_ok_some hmatch).elim
  rcases ob with _ | bTy; · exact (ok_none_ne_ok_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨optA, hchkA, hrestA⟩ := except_bind_ok hmatch
  cases optA with
  | some newA =>
    cases hrestA
    obtain ⟨hTrAF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ := matmulCheckTransposeSide_elim hchkA
    subst hTrAF
    have hTyEq : trOutTy = aTy := valueType_eq_of_soleProducer hwf hjSz hJOut haTy
    subst hTyEq
    exact .lhs idx hidx' trB scaleBits aId bId outId outTy trOutTy bTy j hjLt hjSz perm newA
      hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid rfl
  | none =>
    obtain ⟨optB, hchkB, hrestB⟩ := except_bind_ok hrestA
    cases optB with
    | none => exact (ok_none_ne_ok_some hrestB).elim
    | some newB =>
      cases hrestB
      obtain ⟨hTrBF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ := matmulCheckTransposeSide_elim hchkB
      subst hTrBF
      have hTyEq : trOutTy = bTy := valueType_eq_of_soleProducer hwf hjSz hJOut hbTy
      subst hTyEq
      exact .rhs idx hidx' trA scaleBits aId bId outId outTy aTy trOutTy j hjLt hjSz perm newB
        hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid rfl

private theorem matmulTranspose_rewrite_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    (newOp : CoreOp) (in1 in2 : ValueId)
    (h1 : in1 ∈ (g.nodes[idx]'hidx).inputs.toList ∨ in1 ∈ (g.nodes[j]'hjSz).inputs.toList)
    (h2 : in2 ∈ (g.nodes[idx]'hidx).inputs.toList ∨ in2 ∈ (g.nodes[j]'hjSz).inputs.toList) :
    WellFormed (rewriteNodeInPlace g idx newOp #[in1, in2]) := by
  apply rewriteNodeInPlace_preservesWF hwf hidx newOp #[in1, in2]
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have hdef : ∀ u, u ∈ (g.nodes[idx]'hidx).inputs.toList ∨ u ∈ (g.nodes[j]'hjSz).inputs.toList →
      u ∈ g.allDefinedIdsBefore idx := fun u hu => hu.elim (hwf.defBeforeUse idx hidx u) (defBeforeUse_of_lt hwf hjLt hjSz)
  rcases hv with rfl | rfl
  · exact hdef _ h1
  · exact hdef _ h2

private theorem fuseMatmulTransposeStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : WellFormed g' := by
  cases fuseMatmulTransposeStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId _ _ _ _ j hjLt hjSz _ newA _ hIIn _ _ _ _ hJIn _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul true trB scaleBits) newA bId
      (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  | rhs idx hidx trA scaleBits aId bId _ _ _ _ j hjLt hjSz _ newB _ hIIn _ _ _ _ hJIn _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul trA true scaleBits) aId newB
      (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))

private theorem fuseMatmulTransposeStep_sem_gen {α : Type} (sem : OpSemantics CoreOp α)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (h : fuseMatmulTransposeStep g = .ok (some g'))
    (hL : ∀ {idx j : Nat} {trB : Bool} {scaleBits : UInt16} {aId bId outId newA : ValueId}
        {perm : Array Nat} {outTy aTy bTy origATy : TensorType} {origA aT bVal y : TensorVal α}
        (hidx : idx < g.nodes.size) (_ : j < idx) (hjSz : j < g.nodes.size),
        (g.nodes[idx]'hidx).op = .matmul false trB scaleBits → (g.nodes[idx]'hidx).inputs.toList = [aId, bId] → (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] →
        g.valueType? aId = some aTy → g.valueType? bId = some bTy → g.valueType? newA = some origATy →
        (g.nodes[j]'hjSz).op = .transpose perm → (g.nodes[j]'hjSz).inputs.toList = [newA] → (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)] →
        isValidMatmulTrPerm aTy.shape bTy.shape perm false trB = true →
        origA.shape = origATy.shape.toList → aT.shape = aTy.shape.toList → bVal.shape = bTy.shape.toList →
        sem.evalOp (.transpose perm) [origA] [aTy] = some [aT] → sem.evalOp (.matmul false trB scaleBits) [aT, bVal] [outTy] = some [y] →
        sem.evalOp (.matmul true trB scaleBits) [origA, bVal] [outTy] = some [y])
    (hR : ∀ {idx j : Nat} {trA : Bool} {scaleBits : UInt16} {aId bId outId newB : ValueId}
        {perm : Array Nat} {outTy aTy bTy origBTy : TensorType} {aVal origB bT y : TensorVal α}
        (hidx : idx < g.nodes.size) (_ : j < idx) (hjSz : j < g.nodes.size),
        (g.nodes[idx]'hidx).op = .matmul trA false scaleBits → (g.nodes[idx]'hidx).inputs.toList = [aId, bId] → (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] →
        g.valueType? aId = some aTy → g.valueType? bId = some bTy → g.valueType? newB = some origBTy →
        (g.nodes[j]'hjSz).op = .transpose perm → (g.nodes[j]'hjSz).inputs.toList = [newB] → (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)] →
        isValidMatmulTrPerm aTy.shape bTy.shape perm trA false = true →
        aVal.shape = aTy.shape.toList → origB.shape = origBTy.shape.toList → bT.shape = bTy.shape.toList →
        sem.evalOp (.transpose perm) [origB] [bTy] = some [bT] → sem.evalOp (.matmul trA false scaleBits) [aVal, bT] [outTy] = some [y] →
        sem.evalOp (.matmul trA true scaleBits) [aVal, origB] [outTy] = some [y]) :
    SemRefines sem g g' := by
  cases fuseMatmulTransposeStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId outId outTy aTy bTy j hjLt hjSz perm newA hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    obtain ⟨origATy, hOrigTy⟩ := valueType?_some_of_mem_before hNewDef
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul true trB scaleBits) #[newA, bId] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ newA bId (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, aT, hluJ, hEnvA, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origA, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aT', bVal, hEnvA', hEnvB, rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvA hEnvA'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvOrig, hEnvB])
      (hL hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hValid
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB) hopJ hopI) hsmI
  | rhs idx hidx trA scaleBits aId bId outId outTy aTy bTy j hjLt hjSz perm newB hIOp hIIn hIOut haTy hbTy hJOp hJIn hJOut hValid hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    obtain ⟨origBTy, hOrigTy⟩ := valueType?_some_of_mem_before hNewDef
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul trA true scaleBits) #[aId, newB] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ aId newB (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, bT, hluJ, hEnvB, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origB, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aVal, bT', hEnvA, hEnvB', rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvB hEnvB'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvA, hEnvOrig])
      (hR hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hValid
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig)
        (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB) hopJ hopI) hsmI

private theorem fuseMatmulTransposeStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines sem g g' :=
  fuseMatmulTransposeStep_sem_gen sem hwf h
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hValid _ haT hb hTr hMm => hlaw.1 _ _ _ _ _ _ _ _ _ _ haT hb hValid hTr hMm)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hValid ha _ hbT hTr hMm => hlaw.2 _ _ _ _ _ _ _ _ _ _ ha hbT hValid hTr hMm)

private theorem fuseMatmulTransposeLoop_succ (f : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    fuseMatmulTransposeLoop (f + 1) g acc = (fuseMatmulTransposeStep g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => fuseMatmulTransposeLoop f g' (acc + 1))) := by
  rw [fuseMatmulTransposeLoop]; cases fuseMatmulTransposeStep g with
  | error _ => rfl | ok o => cases o <;> rfl

private theorem fuseMatmulTransposeLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' :=
  exceptFuelLoop_preserves fuseMatmulTransposeStep fuseMatmulTransposeLoop
    (fun _ _ => rfl) fuseMatmulTransposeLoop_succ WellFormed (fun _ _ => fuseMatmulTransposeStep_wf)
    fuel g g' acc cnt hwf h

private theorem fuseMatmulTransposeLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseMatmulTransposeStep fuseMatmulTransposeLoop
    (fun _ _ => rfl) fuseMatmulTransposeLoop_succ WellFormed (fun _ _ => True) (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ => fuseMatmulTransposeStep_wf) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ hwf _ h => fuseMatmulTransposeStep_sem sem hlaw hwf h)
    fuel g g' acc cnt hwf trivial h).2

theorem fuseMatmulTransposeLoop_sound : S_fuseMatmulTransposeLoop :=
  fun sem hlaw fuel g g' acc cnt hwf h => fuseMatmulTransposeLoop_sem sem hlaw fuel g g' acc cnt hwf h

private theorem matmulScale_rewrite_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {trA trB : Bool} {newBits : UInt16} {aId bId : ValueId} {nm : String}
    (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId]) :
    WellFormed (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some nm)) := by
  apply rewriteNodeInPlace_preservesWF hwf hidx (.matmul trA trB newBits) #[aId, bId] (some nm)
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
  · exact defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))

private theorem matmulScale_unary_sem {α : Type} (sem : OpSemantics CoreOp α)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {trA trB : Bool} {oldBits newBits : UInt16} {aId bId mmId outId : ValueId} {mmOutTy : TensorType}
    {unOp : CoreOp}
    (hIOp : (g.nodes[idx]'hidx).op = unOp)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, mmOutTy)])
    (hJOp : (g.nodes[j]'hjSz).op = .matmul trA trB oldBits)
    (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId])
    (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(mmId, mmOutTy)])
    (hFuse : ∀ ta tb tm y,
      sem.evalOp (.matmul trA trB oldBits) [ta, tb] [mmOutTy] = some [tm] →
      sem.evalOp unOp [tm] [mmOutTy] = some [y] →
      sem.evalOp (.matmul trA trB newBits) [ta, tb] [mmOutTy] = some [y]) :
    SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name))) :=
  dce_rewriteNodeInPlace_sem sem hidx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name)
    (matmulScale_rewrite_wf hwf hidx hjLt hjSz (trA := trA) (trB := trB) (newBits := newBits)
      (nm := (g.nodes[j]'hjSz).name) hJIn) fun env envIdx envAfter _ hevPre hevI => by
    obtain ⟨mmIns, tm, hluJ, hEnvM, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ
    obtain ⟨ta, tb, hEnvA, hEnvB, rfl⟩ := lookupAll_two_elim hluJ
    obtain ⟨unIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI
    simp only [lookupAll, hEnvM, Option.some.injEq] at hluI; subst hluI
    exact evalNode_singleOut_intro hIOut
      (by simp only [lookupAll, hEnvA, hEnvB]) (hFuse ta tb tm y hopJ hopI) hsmI

private theorem matmulScale_constBin_sem {α : Type} (sem : OpSemantics CoreOp α)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j1 j2 : Nat} (hidx : idx < g.nodes.size)
    (hj1Lt : j1 < idx) (hj1Sz : j1 < g.nodes.size) (hj2Lt : j2 < idx) (hj2Sz : j2 < g.nodes.size)
    {trA trB rev : Bool} {oldBits newBits : UInt16} {aId bId mmId cId outId : ValueId}
    {mmOutTy cTy : TensorType} {binOp : CoreOp} {cPay : ConstPayload}
    (hIOp : (g.nodes[idx]'hidx).op = binOp)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = if rev then [cId, mmId] else [mmId, cId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, mmOutTy)])
    (hJ1Op : (g.nodes[j1]'hj1Sz).op = .matmul trA trB oldBits)
    (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [aId, bId])
    (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(mmId, mmOutTy)])
    (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const cPay)
    (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = [])
    (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(cId, cTy)])
    (hFuse : ∀ ta tb tm tc y,
      sem.evalOp (.const cPay) [] [cTy] = some [tc] →
      sem.evalOp (.matmul trA trB oldBits) [ta, tb] [mmOutTy] = some [tm] →
      sem.evalOp binOp (if rev then [tc, tm] else [tm, tc]) [mmOutTy] = some [y] →
      sem.evalOp (.matmul trA trB newBits) [ta, tb] [mmOutTy] = some [y]) :
    SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :=
  dce_rewriteNodeInPlace_sem sem hidx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name)
    (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz (trA := trA) (trB := trB) (newBits := newBits)
      (nm := (g.nodes[j1]'hj1Sz).name) hJ1In) fun env envIdx envAfter _ hevPre hevI => by
    obtain ⟨mmIns, tm, hlu1, hEnvM, hop1⟩ := evalNodes_take_node_at_j sem hwf hj1Lt hidx hJ1Out hevPre
    obtain ⟨tc, hEnvC, hop2⟩ := evalNodes_take_const_at_j sem hwf hj2Lt hidx hJ2In hJ2Out hevPre
    rw [hJ1In] at hlu1; rw [hJ1Op] at hop1; rw [hJ2Op] at hop2
    obtain ⟨ta, tb, hEnvA, hEnvB, rfl⟩ := lookupAll_two_elim hlu1
    obtain ⟨binIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIOp] at hopI; rw [hIIn] at hluI
    have hbinOp : sem.evalOp binOp (if rev then [tc, tm] else [tm, tc]) [mmOutTy] = some [y] := by
      cases rev <;> (simp only [Bool.false_eq_true, ↓reduceIte, lookupAll, hEnvM, hEnvC, Option.some.injEq] at hluI; subst hluI; exact hopI)
    exact evalNode_singleOut_intro hIOut
      (by simp only [lookupAll, hEnvA, hEnvB]) (hFuse ta tb tm tc y hop2 hop1 hbinOp) hsmI

private inductive MatmulScaleUnaryData (g : SSAGraph CoreOp) (idx : Nat) (scName : String)
    (scBits : UInt16) (mmId : ValueId) (scOutTy : TensorType) (isDiv : Bool) (g' : SSAGraph CoreOp) : Prop where
  | mk (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (trA trB : Bool) (oldBits newBits : UInt16) (aId bId : ValueId)
      (hfp : findSoleProducerBefore g.nodes.toList idx mmId = some (g.nodes[j]'hjSz))
      (hJOp : (g.nodes[j]'hjSz).op = .matmul trA trB oldBits) (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId]) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(mmId, scOutTy)])
      (hSc : computeFoldedScale scName oldBits (f16ToFloat scBits) isDiv = .ok (some newBits))
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name))) :
      MatmulScaleUnaryData g idx scName scBits mmId scOutTy isDiv g'

private theorem matmulScale_unary_elim {g g' : SSAGraph CoreOp} {idx : Nat} {scName : String}
    {scBits : UInt16} {mmId : ValueId} {scOutTy : TensorType} {isDiv : Bool}
    (h : (if g.consumerCount mmId == 1 then
            match findSoleProducerBefore g.nodes.toList idx mmId with
            | some mmNd =>
              Vane.IR.fuseMatmulTransposeStep.match_3 (fun _ _ _ => Except String (Option (SSAGraph CoreOp)))
                mmNd.op mmNd.inputs.toList mmNd.outputs.toList
                (fun trA trB oldBits aId bId _ mmOutTy =>
                  if mmOutTy == scOutTy then do
                    match ← computeFoldedScale scName oldBits (f16ToFloat scBits) isDiv with
                    | some newBits => pure (some (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
                    | none => pure none
                  else pure none) (fun _ _ _ => pure none)
            | none => pure none
          else pure none) = .ok (some g')) :
    MatmulScaleUnaryData g idx scName scBits mmId scOutTy isDiv g' := by
  obtain ⟨_, h⟩ := ite_eq_ok_some h
  generalize hfp : findSoleProducerBefore g.nodes.toList idx mmId = omm at h
  rcases omm with _ | mmNd; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨trA, trB, oldBits, aId, bId, _, midTy', hJOp, hJIn, hJOut, h⟩ := coreOp_matmul_match_ok h
  obtain ⟨hTyBeq, hBody⟩ := ite_eq_ok_some h
  have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
  have hTyEq : midTy = scOutTy := hm ▸ tensorType_eq_of_beq_f hTyBeq
  obtain ⟨opt, hSc, hrest⟩ := except_bind_ok hBody
  cases opt with
  | none => exact (ok_none_ne_ok_some hrest).elim
  | some newBits =>
    cases hrest
    exact .mk j hjLt hjSz trA trB oldBits newBits aId bId
      (hgetJ'.symm ▸ hfp) (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hJIn) (hgetJ'.symm ▸ hTyEq ▸ hJOut0) hSc (by rw [hgetJ'])

private inductive MatmulScaleConstBinData (g : SSAGraph CoreOp) (idx : Nat) (scName : String)
    (scOutTy : TensorType) (mmId cId : ValueId) (isDiv : Bool) (g' : SSAGraph CoreOp) : Prop where
  | mk (j1 j2 : Nat) (hj1Lt : j1 < idx) (hj1Sz : j1 < g.nodes.size) (hj2Lt : j2 < idx) (hj2Sz : j2 < g.nodes.size)
      (trA trB : Bool) (oldBits newBits : UInt16) (aId bId : ValueId) (cTy : TensorType) (cPay : ConstPayload) (vs : Array Float)
      (hfp1 : findSoleProducerBefore g.nodes.toList idx mmId = some (g.nodes[j1]'hj1Sz)) (hfp2 : findSoleProducerBefore g.nodes.toList idx cId = some (g.nodes[j2]'hj2Sz))
      (hJ1Op : (g.nodes[j1]'hj1Sz).op = .matmul trA trB oldBits) (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [aId, bId]) (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(mmId, scOutTy)])
      (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const cPay) (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = []) (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(cId, cTy)])
      (hNum1 : cTy.numElems = 1) (hF64 : cPay.toFloat64? = some vs) (hVs1 : vs.size = 1) (hSc : computeFoldedScale scName oldBits vs[0]! isDiv = .ok (some newBits))
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :
      MatmulScaleConstBinData g idx scName scOutTy mmId cId isDiv g'

private theorem matmulScale_constBin_elim {g g' : SSAGraph CoreOp} {idx : Nat} {scName : String}
    {scOutTy : TensorType} {mmId cId : ValueId} {isDiv : Bool}
    (h : (if g.consumerCount mmId == 1 then
            match findSoleProducerBefore g.nodes.toList idx mmId, findSoleProducerBefore g.nodes.toList idx cId with
            | some mmNd, some cNd =>
              Vane.IR.matmulScaleMulCheckSide.match_5 (fun _ _ _ _ _ _ => Except String (Option (SSAGraph CoreOp)))
                mmNd.op mmNd.inputs.toList mmNd.outputs.toList cNd.op cNd.inputs.toList cNd.outputs.toList
                (fun trA trB oldBits aId bId _ mmOutTy cPay _ cTy =>
                  if cTy.numElems == 1 then
                    match cPay.toFloat64? with
                    | some vs =>
                      if mmOutTy == scOutTy && vs.size == 1 then do
                        match ← computeFoldedScale scName oldBits vs[0]! isDiv with
                        | some newBits => pure (some (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
                        | none => pure none
                      else pure none
                    | none => pure none
                  else pure none) (fun _ _ _ _ _ _ => pure none)
            | _, _ => pure none
          else pure none) = .ok (some g')) :
    MatmulScaleConstBinData g idx scName scOutTy mmId cId isDiv g' := by
  obtain ⟨_, h⟩ := ite_eq_ok_some h
  generalize hfp1 : findSoleProducerBefore g.nodes.toList idx mmId = o1 at h
  generalize hfp2 : findSoleProducerBefore g.nodes.toList idx cId = o2 at h
  rcases o1 with _ | mmNd; · exact (ok_none_ne_ok_some h).elim
  rcases o2 with _ | cNd; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨j1, hj1Lt, hj1Sz, midTy1, hgetJ1', hJ1Out0⟩ := findSoleProducerBefore_some_idx hfp1
  obtain ⟨j2, hj2Lt, hj2Sz, midTy2, hgetJ2', hJ2Out0⟩ := findSoleProducerBefore_some_idx hfp2
  obtain ⟨trA, trB, oldBits, aId, bId, _, midTy1', cPay, _, midTy2', hJ1Op, hJ1In, hJ1Out, hJ2Op, hJ2In, hJ2Out, h⟩ := matmulScale_constBin_match_ok h
  obtain ⟨hNum1, h⟩ := ite_eq_ok_some h
  generalize hF64 : cPay.toFloat64? = ovs at h
  rcases ovs with _ | vs; · exact (ok_none_ne_ok_some h).elim
  dsimp only at h
  obtain ⟨hcond, hBody⟩ := ite_eq_ok_some h
  simp only [Bool.and_eq_true] at hcond
  have h1 : midTy1' = midTy1 := by rw [hJ1Out0] at hJ1Out; cases hJ1Out; rfl
  have h2 : midTy2' = midTy2 := by rw [hJ2Out0] at hJ2Out; cases hJ2Out; rfl
  have hTyEq : midTy1 = scOutTy := h1 ▸ tensorType_eq_of_beq_f hcond.1
  obtain ⟨opt, hSc, hrest⟩ := except_bind_ok hBody
  cases opt with
  | none => exact (ok_none_ne_ok_some hrest).elim
  | some newBits =>
    cases hrest
    exact .mk j1 j2 hj1Lt hj1Sz hj2Lt hj2Sz trA trB oldBits newBits aId bId midTy2 cPay vs
      (hgetJ1'.symm ▸ hfp1) (hgetJ2'.symm ▸ hfp2) (hgetJ1'.symm ▸ hJ1Op) (hgetJ1'.symm ▸ hJ1In)
      (hgetJ1'.symm ▸ hTyEq ▸ hJ1Out0) (hgetJ2'.symm ▸ hJ2Op) (hgetJ2'.symm ▸ hJ2In) (hgetJ2'.symm ▸ hJ2Out0)
      (h2 ▸ beq_iff_eq.mp hNum1) hF64 (beq_iff_eq.mp hcond.2) hSc (by rw [hgetJ1'])

private theorem matmulScaleMulCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {scName : String} {scOutTy : TensorType} {mmId cId : ValueId} {g' : SSAGraph CoreOp}
    (h : matmulScaleMulCheckSide g idx scName scOutTy mmId cId = .ok (some g')) :
    WellFormed g' := by
  obtain ⟨j1, _, hj1Lt, hj1Sz, _, _, trA, trB, _, newBits, aId, bId, _, _, _,
    _, _, _, hJ1In, _, _, _, _, _, _, _, _, rfl⟩ := matmulScale_constBin_elim h
  exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz
    (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j1]'hj1Sz).name) hJ1In)

private theorem matmulScaleMulCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {mmId cId outId : ValueId} {scOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .mul)
    (hIn : g.nodes[idx].inputs.toList = [mmId, cId] ∨ g.nodes[idx].inputs.toList = [cId, mmId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, scOutTy)])
    (h : matmulScaleMulCheckSide g idx g.nodes[idx].name scOutTy mmId cId = .ok (some g')) :
    SemRefines sem g g' := by
  obtain ⟨j1, j2, hj1Lt, hj1Sz, hj2Lt, hj2Sz, trA, trB, oldBits, newBits, aId, bId,
    cTy, cPay, vs, hfp1, hfp2, hJ1Op, hJ1In, hJ1Out,
    hJ2Op, hJ2In, hJ2Out, hNum1, hF64, hVs1, hSc, rfl⟩ := matmulScale_constBin_elim h
  obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
    (hExact idx hidx).2.2.2 mmId cId outId scOutTy (g.nodes[j1]'hj1Sz) (g.nodes[j2]'hj2Sz)
      trA trB oldBits newBits aId bId mmId cId scOutTy cTy cPay vs
      hOp hIn hOut hfp1 hfp2 hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out hF64 hVs1 hSc
  have hStep : ∀ (rev : Bool), (g.nodes[idx]'hidx).inputs.toList = (if rev then [cId, mmId] else [mmId, cId]) →
      SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :=
    fun rev hInR => matmulScale_constBin_sem sem hwf hidx hj1Lt hj1Sz hj2Lt hj2Sz (rev := rev)
      hOp hInR hOut hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out fun ta tb tm tc y hop2 hop1 hmulOp =>
        hlaw.2.2.2 trA trB oldBits newBits qOld qSc qNew cPay vs cTy scOutTy ta tb tm tc y
          hNum1 hF64 hVs1 hqOld hqSc hqNew hqEq hop2 hop1 (by cases rev with | false => exact Or.inl hmulOp | true => exact Or.inr hmulOp)
  exact hIn.elim (hStep false) (hStep true)

private inductive FuseMatmulScaleStepKind (g g' : SSAGraph CoreOp) : Prop where
  | scalarMul (idx : Nat) (hidx : idx < g.nodes.size) (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemUnary (.scalarMul scBits)) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleUnaryData g idx (g.nodes[idx]'hidx).name scBits mmId scOutTy false g') : FuseMatmulScaleStepKind g g'
  | scalarDiv (idx : Nat) (hidx : idx < g.nodes.size) (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemUnary (.scalarDiv scBits)) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleUnaryData g idx (g.nodes[idx]'hidx).name scBits mmId scOutTy true g') : FuseMatmulScaleStepKind g g'
  | constDiv (idx : Nat) (hidx : idx < g.nodes.size) (mmId cId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemBinary .div) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId, cId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleConstBinData g idx (g.nodes[idx]'hidx).name scOutTy mmId cId true g') : FuseMatmulScaleStepKind g g'
  | constMul (idx : Nat) (hidx : idx < g.nodes.size) (mmId cId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemBinary .mul) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId, cId] ∨ (g.nodes[idx]'hidx).inputs.toList = [cId, mmId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)]) (hSide : matmulScaleMulCheckSide g idx (g.nodes[idx]'hidx).name scOutTy mmId cId = .ok (some g')) : FuseMatmulScaleStepKind g g'

private theorem fuseMatmulScaleStep_elim {g g' : SSAGraph CoreOp}
    (h : fuseMatmulScaleStep g = .ok (some g')) : FuseMatmulScaleStepKind g g' := by
  unfold fuseMatmulScaleStep at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatchExcept_graph_some h
  cases fuseMatmulScaleStep_match1_ok hmatch with
  | scalarMul scBits mmId outId scOutTy hIOp hIIn hIOut hmatch =>
    exact .scalarMul idx hidx' scBits mmId outId scOutTy hIOp hIIn hIOut (matmulScale_unary_elim hmatch)
  | scalarDiv scBits mmId outId scOutTy hIOp hIIn hIOut hmatch =>
    exact .scalarDiv idx hidx' scBits mmId outId scOutTy hIOp hIIn hIOut (matmulScale_unary_elim hmatch)
  | binDiv mmId cId outId scOutTy hIOp hIIn hIOut hmatch =>
    exact .constDiv idx hidx' mmId cId outId scOutTy hIOp hIIn hIOut (matmulScale_constBin_elim hmatch)
  | binMul aId bId outId scOutTy hIOp hIIn hIOut hmatch =>
    obtain ⟨opt, hchk1, hrest⟩ := except_bind_ok hmatch
    cases opt with
    | some _ => cases hrest; exact .constMul idx hidx' aId bId outId scOutTy hIOp (Or.inl hIIn) hIOut hchk1
    | none => exact .constMul idx hidx' bId aId outId scOutTy hIOp (Or.inr hIIn) hIOut hrest

private theorem fuseMatmulScaleStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : WellFormed g' := by
  cases fuseMatmulScaleStep_elim h with
  | scalarMul idx hidx _ _ _ _ _ _ _ hData | scalarDiv idx hidx _ _ _ _ _ _ _ hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, _, newBits, aId, bId, _, _, hJIn, _, _, rfl⟩ := hData
    exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hjLt hjSz
      (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j]'hjSz).name) hJIn)
  | constDiv idx hidx _ _ _ _ _ _ _ hData =>
    obtain ⟨j1, _, hj1Lt, hj1Sz, _, _, trA, trB, _, newBits, aId, bId, _, _, _,
      _, _, _, hJ1In, _, _, _, _, _, _, _, _, rfl⟩ := hData
    exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz
      (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j1]'hj1Sz).name) hJ1In)
  | constMul idx hidx _ _ _ _ _ _ _ hSide => exact matmulScaleMulCheckSide_wf hwf hidx hSide

private theorem fuseMatmulScaleStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : SemRefines sem g g' := by
  cases fuseMatmulScaleStep_elim h with
  | scalarMul idx hidx scBits mmId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, oldBits, newBits, aId, bId, hfp, hJOp, hJIn, hJOut, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
      (hExact idx hidx).1 scBits mmId outId scOutTy (g.nodes[j]'hjSz) trA trB oldBits newBits
        aId bId mmId scOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut hSc
    exact matmulScale_unary_sem sem hwf hidx hjLt hjSz hIOp hIIn hIOut hJOp hJIn hJOut
      (fun ta tb tm y hopJ hopI => hlaw.1 trA trB oldBits scBits newBits qOld qSc qNew ta tb tm y scOutTy hqOld hqSc hqNew hqEq hopJ hopI)
  | scalarDiv idx hidx scBits mmId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, oldBits, newBits, aId, bId, hfp, hJOp, hJIn, hJOut, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
      (hExact idx hidx).2.1 scBits mmId outId scOutTy (g.nodes[j]'hjSz) trA trB oldBits newBits
        aId bId mmId scOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut hSc
    exact matmulScale_unary_sem sem hwf hidx hjLt hjSz hIOp hIIn hIOut hJOp hJIn hJOut
      (fun ta tb tm y hopJ hopI => hlaw.2.1 trA trB oldBits scBits newBits qOld qSc qNew ta tb tm y scOutTy hqOld hqSc hqNew hqNe hqEq hopJ hopI)
  | constDiv idx hidx mmId cId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j1, j2, hj1Lt, hj1Sz, hj2Lt, hj2Sz, trA, trB, oldBits, newBits, aId, bId,
      cTy, cPay, vs, hfp1, hfp2, hJ1Op, hJ1In, hJ1Out,
      hJ2Op, hJ2In, hJ2Out, hNum1, hF64, hVs1, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
      (hExact idx hidx).2.2.1 mmId cId outId scOutTy (g.nodes[j1]'hj1Sz) (g.nodes[j2]'hj2Sz)
        trA trB oldBits newBits aId bId mmId cId scOutTy cTy cPay vs
        hIOp hIIn hIOut hfp1 hfp2 hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out hF64 hVs1 hSc
    exact matmulScale_constBin_sem sem hwf hidx hj1Lt hj1Sz hj2Lt hj2Sz (rev := false)
      hIOp hIIn hIOut hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out
      (fun ta tb tm tc y hop2 hop1 hopI =>
        hlaw.2.2.1 trA trB oldBits newBits qOld qSc qNew cPay vs cTy scOutTy ta tb tm tc y
          hNum1 hF64 hVs1 hqOld hqSc hqNew hqNe hqEq hop2 hop1 hopI)
  | constMul idx hidx _ _ _ _ hIOp hIIn hIOut hSide =>
    exact matmulScaleMulCheckSide_sem sem hlaw hwf hExact hidx hIOp hIIn hIOut hSide

private theorem fuseMatmulScaleLoop_succ (f : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    fuseMatmulScaleLoop (f + 1) g acc = (fuseMatmulScaleStep g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => fuseMatmulScaleLoop f g' (acc + 1))) := by
  rw [fuseMatmulScaleLoop]; cases fuseMatmulScaleStep g with
  | error _ => rfl | ok o => cases o <;> rfl

private theorem fuseMatmulScaleLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' :=
  exceptFuelLoop_preserves fuseMatmulScaleStep fuseMatmulScaleLoop
    (fun _ _ => rfl) fuseMatmulScaleLoop_succ WellFormed (fun _ _ => fuseMatmulScaleStep_wf)
    fuel g g' acc cnt hwf h

private theorem fuseMatmulScaleLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactMatmulScalesAux fuel g)
    (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseMatmulScaleStep fuseMatmulScaleLoop
    (fun _ _ => rfl) fuseMatmulScaleLoop_succ WellFormed GraphExactMatmulScalesAux (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ => fuseMatmulScaleStep_wf) (fun _ _ g1 hE hstep => hE.2 g1 hstep)
    (fun _ _ _ hwf hE hstep => fuseMatmulScaleStep_sem sem hlaw hwf hE.1 hstep)
    fuel g g' acc cnt hwf hExact h).2

theorem fuseMatmulCore_wf : WF_fuseMatmulCore := by
  intro g g' cnt hwf h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok h
  exact fuseMatmulScaleLoop_wf _ g1 g' cnt1 cnt (fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1) h2

theorem fuseMatmulCore_sound : S_fuseMatmulCore := by
  intro α sem hTr hSc g g' cnt hwf hExact h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok h
  have hwf1 := fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1
  have hsem1 := fuseMatmulTransposeLoop_sem sem hTr _ g g1 0 cnt1 hwf h1
  have hsem2 := fuseMatmulScaleLoop_sem sem hSc _ g1 g' cnt1 cnt hwf1 (hExact g1 cnt1 h1) h2
  exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

theorem coreFuse_wf : WF_coreFuse := by
  intro g g' actCnt mmCnt hwf h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok h; cases hret
  exact fuseMatmulCore_wf _ g' mmCnt (wellFormed_fuseConvActCore _ (fuseConvAddBiasCore_wf _ (wellFormed_fuseSiluCore g hwf))) h4

theorem coreFuse_sound : S_coreFuse := by
  intro α sem hSilu hBias hAct hTr hSc g g' actCnt mmCnt hwf hExact h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok h; cases hret
  have hwf1 := wellFormed_fuseSiluCore g hwf
  have hwf2 := fuseConvAddBiasCore_wf _ hwf1
  have hwf3 := wellFormed_fuseConvActCore _ hwf2
  have h1 := s_fuseSiluCore_unfolded sem hSilu g hwf
  have h2 := fuseConvAddBiasCore_sound sem hBias _ hwf1
  have h3 := s_fuseConvActCore_unfolded sem hAct _ hwf2
  have h4s := fuseMatmulCore_sound sem hTr hSc _ g' mmCnt hwf3 hExact h4
  exact fun env outs hout => h4s env outs (h3 env outs (h2 env outs (h1 env outs hout)))

-- ============================================================================
-- 5. `highFuse` (`Conv + BatchNorm` & `Conv + Gelu`) WF Preservation & Soundness
-- ============================================================================

private inductive HighOpConstMatch {γ : Type}
    (k : ConstPayload → ValueId → TensorType → γ)
    (op : HighOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (res : γ) : Prop where
  | mk (p : ConstPayload) (o : ValueId) (ty : TensorType)
      (h1 : op = .core (.const p)) (h2 : ins = []) (h3 : outs = [(o, ty)]) (hk : k p o ty = res) :
      HighOpConstMatch k op ins outs res

private inductive HighOpBatchNormMatch {ε β : Type}
    (k : Float → ValueId → ValueId → ValueId → ValueId → ValueId → ValueId → TensorType → Except ε (Option β))
    (op : HighOp) (ins : List ValueId) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (eps : Float) (xId scaleId bId meanId varId o : ValueId) (ty : TensorType)
      (h1 : op = .batchNorm eps) (h2 : ins = [xId, scaleId, bId, meanId, varId]) (h3 : outs = [(o, ty)])
      (hk : k eps xId scaleId bId meanId varId o ty = .ok (some r)) :
      HighOpBatchNormMatch k op ins outs r

private inductive HighOpConvMatch {γ : Type}
    (k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → γ)
    (op : HighOp) (outs : List (ValueId × TensorType)) (res : γ) : Prop where
  | mk (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (o : ValueId) (ty : TensorType)
      (h1 : op = .core (.conv kh kw sh sw pads groups hasBias .none)) (h2 : outs = [(o, ty)])
      (hk : k kh kw sh sw pads groups hasBias o ty = res) :
      HighOpConvMatch k op outs res

private theorem highOp_const_match_ne {γ : Type} {d r : γ}
    {op : HighOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : ConstPayload → ValueId → TensorType → γ}
    (hNe : d ≠ r)
    (h : Vane.IR.readBnConstBefore.match_4 (fun _ _ _ => γ) op ins outs k (fun _ _ _ => d) = r) :
    HighOpConstMatch k op ins outs r := by
  cases op with
  | core cop =>
    cases cop with
    | const p =>
      rcases ins with _ | _ <;> try exact (hNe h).elim
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (hNe h).elim
      exact .mk p o ty rfl rfl rfl h
    | _ => exact (hNe h).elim
  | _ => exact (hNe h).elim

private theorem highOp_batchNorm_match_ok_some {ε β : Type}
    {op : HighOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : Float → ValueId → ValueId → ValueId → ValueId → ValueId → ValueId → TensorType → Except ε (Option β)} {r : β}
    (h : Vane.IR.fuseConvBatchNormStep.match_15 (fun _ _ _ => Except ε (Option β))
      op ins outs k (fun _ _ _ => pure none) = .ok (some r)) :
    HighOpBatchNormMatch k op ins outs r := by
  cases op with
  | batchNorm eps =>
    rcases ins with _ | ⟨xId, _ | ⟨scaleId, _ | ⟨bId, _ | ⟨meanId, _ | ⟨varId, _ | _⟩⟩⟩⟩⟩ <;> try exact (ok_none_ne_ok_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (ok_none_ne_ok_some h).elim
    exact .mk eps xId scaleId bId meanId varId o ty rfl rfl rfl h
  | _ => exact (ok_none_ne_ok_some h).elim

private theorem highOp_conv_match_ne {γ : Type} {d r : γ}
    {op : HighOp} {outs : List (ValueId × TensorType)}
    {k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → γ}
    (hNe : d ≠ r)
    (h : Vane.IR.fuseConvBatchNormStep.match_11 (fun _ _ => γ) op outs k (fun _ _ => d) = r) :
    HighOpConvMatch k op outs r := by
  cases op with
  | core cop =>
    cases cop with
    | conv kh kw sh sw pads groups hasBias act =>
      cases act with
      | none =>
        rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (hNe h).elim
        exact .mk kh kw sh sw pads groups hasBias o ty rfl rfl h
      | _ => exact (hNe h).elim
    | _ => exact (hNe h).elim
  | _ => exact (hNe h).elim

private theorem highOp_gelu_match_some {β : Type}
    {op : HighOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : ValueId → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvGelu.match_1 (fun _ _ _ => Option β)
      op ins outs k (fun _ _ _ => none) = some r) :
    ∃ inId o ty, op = .gelu .exact ∧ ins = [inId] ∧ outs = [(o, ty)] ∧ k inId o ty = some r := by
  cases op with
  | gelu m =>
    cases m
    rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
    exact ⟨inId, o, ty, rfl, rfl, rfl, h⟩
  | _ => exact (none_ne_some h).elim

private theorem readBnConstBefore_elim {g : SSAGraph HighOp} {idx : Nat} {vid : ValueId}
    {ctx label : String} {p : ConstPayload} {vs : Array Float}
    (h : readBnConstBefore g idx vid ctx label = .ok (p, vs)) :
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (cTy : TensorType),
      (g.nodes[j]'hjSz).op = .core (.const p) ∧
      (g.nodes[j]'hjSz).inputs.toList = [] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(vid, cTy)] ∧
      p.toFloat64? = some vs := by
  unfold readBnConstBefore at h
  generalize hfp : findSoleProducerBefore g.nodes.toList idx vid = oc at h
  rcases oc with _ | cNd; · cases h
  dsimp only at h
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨p', _, _, hJOp, hJIn, _, h⟩ := highOp_const_match_ne error_ne_ok h
  generalize hF64 : p'.toFloat64? = ovs at h
  rcases ovs with _ | vs'; · cases h
  cases h
  exact ⟨j, hjLt, hjSz, midTy, hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hF64⟩

private theorem readConvBiasBefore_elim {g : SSAGraph HighOp} {idx : Nat}
    {biasId? : Option ValueId} {cout : Nat} {ctx : String} {convBiasOrig : Array Float}
    (h : readConvBiasBefore g idx biasId? cout ctx = .ok convBiasOrig) :
    (biasId? = none ∧ convBiasOrig = Array.replicate cout 0.0) ∨
    ∃ (bid : ValueId) (jBi : Nat) (_ : jBi < idx) (hjBiSz : jBi < g.nodes.size)
      (bPay : ConstPayload) (bTy : TensorType),
      biasId? = some bid ∧
      findSoleProducerBefore g.nodes.toList idx bid = some (g.nodes[jBi]'hjBiSz) ∧
      (g.nodes[jBi]'hjBiSz).op = .core (.const bPay) ∧
      (g.nodes[jBi]'hjBiSz).inputs.toList = [] ∧
      (g.nodes[jBi]'hjBiSz).outputs.toList = [(bid, bTy)] ∧
      bPay.toFloat64? = some convBiasOrig ∧
      convBiasOrig.size = cout := by
  unfold readConvBiasBefore at h
  cases biasId? with
  | none => cases h; exact Or.inl ⟨rfl, rfl⟩
  | some bid =>
    dsimp only at h
    generalize hfpBi : findSoleProducerBefore g.nodes.toList idx bid = ob at h
    rcases ob with _ | biasNd; · cases h
    dsimp only at h
    obtain ⟨jBi, hjBiLt, hjBiSz, midTyBi, hgetJBi', hJBiOut0⟩ := findSoleProducerBefore_some_idx hfpBi
    obtain ⟨bPay, _, _, hBiOp, hBiIn, _, h⟩ := highOp_const_match_ne error_ne_ok h
    generalize hBiF : bPay.toFloat64? = obv at h
    rcases obv with _ | bv; · cases h
    dsimp only at h
    cases hNe : (bv.size != cout) with
    | true => simp only [hNe, ↓reduceIte] at h; cases h
    | false =>
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
      exact Or.inr ⟨bid, jBi, hjBiLt, hjBiSz, bPay, midTyBi, rfl, hgetJBi'.symm ▸ hfpBi,
        hgetJBi'.symm ▸ hBiOp, hgetJBi'.symm ▸ hBiIn, hgetJBi'.symm ▸ hJBiOut0,
        hBiF, bne_eq_false_iff_eq.mp hNe⟩

private theorem convBn_insert_wf {g : SSAGraph HighOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {inXId : ValueId}
    {wTy : TensorType} {wF64 bF64 : Array Float} {convName : String}
    (hinXDef : inXId ∈ g.allDefinedIdsBefore idx)
    (hWPos : ∀ d ∈ wTy.shape.toList, d > 0)
    (hCoutPos : wTy.shape[0]! > 0) :
    WellFormed (insertBeforeAndRewriteHigh g idx
      [{ name := s!"{convName}_bn_w", op := .core (.const (.f32 wF64)), inputs := #[],
         outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
       { name := s!"{convName}_bn_b", op := .core (.const (.f32 bF64)), inputs := #[],
         outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
      (.core (.conv kh kw sh sw pads groups true .none))
      #[inXId, g.nextValueId, g.nextValueId + 1] (some convName)) := by
  unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx]
  exact insertBeforeAndRewrite_preservesWF hwf hidx _ _ rfl
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl)
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        exact Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId))
    (by intro v hv; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _)
        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_succ _))
    (by intro p hp o ho d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · cases List.mem_singleton.mp ho; exact hWPos d hd
        · cases List.mem_singleton.mp ho; cases List.mem_singleton.mp hd; exact hCoutPos)
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact List.mem_append_left _ hinXDef
        · exact List.mem_append_right _ (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            IRNode.outputIds, List.map_cons, List.map_nil, List.cons_append, List.mem_cons, true_or])
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private inductive FuseConvBnStepData (g g' : SSAGraph HighOp) : Prop where
  | mk (idx : Nat) (hidx : idx < g.nodes.size) (eps : Float) (xId scaleId bId meanId varId bnOutId : ValueId) (outTy : TensorType)
      (jC : Nat) (hjCLt : jC < idx) (hjCSz : jC < g.nodes.size) (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (inXId wId : ValueId) (biasId? : Option ValueId) (jW : Nat) (hjWLt : jW < idx) (hjWSz : jW < g.nodes.size)
      (wPay : ConstPayload) (wTy : TensorType) (wF64Orig convBiasOrig : Array Float) (scalePay bnBPay meanPay varPay : ConstPayload)
      (scale bVec mean variance factor bnBiasShift : Array Float)
      (hIOp : (g.nodes[idx]'hidx).op = .batchNorm eps) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [xId, scaleId, bId, meanId, varId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(bnOutId, outTy)]) (hccEq : g.consumerCount xId = 1)
      (hfpC : findSoleProducerBefore g.nodes.toList idx xId = some (g.nodes[jC]'hjCSz))
      (hJCOp : (g.nodes[jC]'hjCSz).op = .core (.conv kh kw sh sw pads groups hasBias .none)) (hJCOut : (g.nodes[jC]'hjCSz).outputs.toList = [(xId, outTy)])
      (hConvInsForm : (biasId? = none ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId]) ∨ (∃ bid, biasId? = some bid ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId, bid]))
      (hfpW : findSoleProducerBefore g.nodes.toList idx wId = some (g.nodes[jW]'hjWSz))
      (hJWOp : (g.nodes[jW]'hjWSz).op = .core (.const wPay)) (hJWIn : (g.nodes[jW]'hjWSz).inputs.toList = []) (hJWOut : (g.nodes[jW]'hjWSz).outputs.toList = [(wId, wTy)])
      (hWShape4 : wTy.shape.size = 4) (hCoutPos : wTy.shape[0]! > 0) (hWF64 : wPay.toFloat64? = some wF64Orig) (hWSizePos : wF64Orig.size > 0) (hMod0 : wF64Orig.size % wTy.shape[0]! = 0)
      (hBiasRead : readConvBiasBefore g idx biasId? wTy.shape[0]! s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" = .ok convBiasOrig)
      (hScR : readBnConstBefore g idx scaleId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "scale" = .ok (scalePay, scale))
      (hBR : readBnConstBefore g idx bId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "B" = .ok (bnBPay, bVec))
      (hMR : readBnConstBefore g idx meanId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "mean" = .ok (meanPay, mean))
      (hVR : readBnConstBefore g idx varId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "var" = .ok (varPay, variance))
      (hAff : computeBNAffineF64 scale bVec mean variance eps wTy.shape[0]! s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" = .ok (factor, bnBiasShift))
      (hgEq : let folded := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift wTy.shape[0]!
        g' = dce (insertBeforeAndRewriteHigh g idx
          [{ name := s!"{(g.nodes[jC]'hjCSz).name}_bn_w", op := .core (.const (.f32 folded.1)), inputs := #[], outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
           { name := s!"{(g.nodes[jC]'hjCSz).name}_bn_b", op := .core (.const (.f32 folded.2)), inputs := #[], outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
          (.core (.conv kh kw sh sw pads groups true .none)) #[inXId, g.nextValueId, g.nextValueId + 1] (some (g.nodes[jC]'hjCSz).name))) :
      FuseConvBnStepData g g'

private def mkConvBnFusedGraph (g : SSAGraph HighOp) (idx : Nat) (convName : String)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (inXId : ValueId) (wTy : TensorType)
    (wF64Orig convBiasOrig factor bnBiasShift : Array Float) : SSAGraph HighOp :=
  let cout := wTy.shape[0]!
  let (wF64, convBias) := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift cout
  let newWId := g.nextValueId; let newBId := newWId + 1
  dce (insertBeforeAndRewriteHigh g idx
    [{ name := s!"{convName}_bn_w", op := .core (.const (.f32 wF64)), inputs := #[], outputs := #[(newWId, { shape := wTy.shape, dtype := .f32 })] },
     { name := s!"{convName}_bn_b", op := .core (.const (.f32 convBias)), inputs := #[], outputs := #[(newBId, { shape := #[cout], dtype := .f32 })] }]
    (.core (.conv kh kw sh sw pads groups true .none)) #[inXId, newWId, newBId] (some convName))

private def fuseConvBnTail (g : SSAGraph HighOp) (idx : Nat) (bnName convName : String)
    (eps : Float) (scaleId bId meanId varId : ValueId) (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
    (inXId : ValueId) (biasId? : Option ValueId) (wPay : ConstPayload) (wTy : TensorType) : Except String (Option (SSAGraph HighOp)) := do
  let ctx := s!"node '{bnName}' (Conv+BatchNormalization)"
  if wTy.shape.size != 4 then throw s!"{ctx}: Conv weight must be 4D, got {wTy.shape.toList}"
  let cout := wTy.shape[0]!
  let some wF64Orig := wPay.toFloat64? | throw s!"{ctx}: Conv weight must be float"
  if cout == 0 || wF64Orig.isEmpty || wF64Orig.size % cout != 0 then throw s!"{ctx}: invalid Conv weight length {wF64Orig.size} for Cout={cout}"
  let convBiasOrig ← readConvBiasBefore g idx biasId? cout ctx
  let (_, scale) ← readBnConstBefore g idx scaleId ctx "scale"
  let (_, bVec) ← readBnConstBefore g idx bId ctx "B"
  let (_, mean) ← readBnConstBefore g idx meanId ctx "mean"
  let (_, variance) ← readBnConstBefore g idx varId ctx "var"
  let (factor, bnBiasShift) ← computeBNAffineF64 scale bVec mean variance eps cout ctx
  pure (some (mkConvBnFusedGraph g idx convName kh kw sh sw pads groups inXId wTy wF64Orig convBiasOrig factor bnBiasShift))

private theorem fuseConvBn_tail_elim {g g' : SSAGraph HighOp} {idx : Nat} {hidx : idx < g.nodes.size} {eps : Float}
    {xId scaleId bId meanId varId bnOutId : ValueId} {outTy : TensorType} {jC : Nat} {hjCLt : jC < idx} {hjCSz : jC < g.nodes.size}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {inXId wId : ValueId} {biasId? : Option ValueId}
    {jW : Nat} {hjWLt : jW < idx} {hjWSz : jW < g.nodes.size} {wPay : ConstPayload} {wTy : TensorType}
    (hIOp : (g.nodes[idx]'hidx).op = .batchNorm eps) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [xId, scaleId, bId, meanId, varId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(bnOutId, outTy)]) (hccEq : g.consumerCount xId = 1)
    (hfpC : findSoleProducerBefore g.nodes.toList idx xId = some (g.nodes[jC]'hjCSz))
    (hJCOp : (g.nodes[jC]'hjCSz).op = .core (.conv kh kw sh sw pads groups hasBias .none)) (hJCOut : (g.nodes[jC]'hjCSz).outputs.toList = [(xId, outTy)])
    (hConvInsForm : (biasId? = none ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId]) ∨ (∃ bid, biasId? = some bid ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId, bid]))
    (hfpW : findSoleProducerBefore g.nodes.toList idx wId = some (g.nodes[jW]'hjWSz))
    (hJWOp : (g.nodes[jW]'hjWSz).op = .core (.const wPay)) (hJWIn : (g.nodes[jW]'hjWSz).inputs.toList = []) (hJWOut : (g.nodes[jW]'hjWSz).outputs.toList = [(wId, wTy)])
    (hmatch : fuseConvBnTail g idx (g.nodes[idx]'hidx).name (g.nodes[jC]'hjCSz).name eps scaleId bId meanId varId kh kw sh sw pads groups inXId biasId? wPay wTy = .ok (some g')) :
    FuseConvBnStepData g g' := by
  unfold fuseConvBnTail at hmatch
  obtain ⟨hSh4, hmatch⟩ := except_ite_throw_ok hmatch
  generalize hWF64 : wPay.toFloat64? = owf at hmatch
  rcases owf with _ | wF64Orig; · exact (error_ne_ok hmatch).elim
  dsimp only at hmatch
  obtain ⟨hBad, hmatch⟩ := except_ite_throw_ok hmatch
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBad
  have hWSizePos : wF64Orig.size > 0 := by cases hsz : wF64Orig.size with | zero => rw [Array.isEmpty_iff_size_eq_zero.mpr hsz] at hBad; cases hBad.1.2 | succ _ => exact Nat.zero_lt_succ _
  obtain ⟨convBiasOrig, ⟨scalePay, scale⟩, ⟨bnBPay, bVec⟩, ⟨meanPay, mean⟩, ⟨varPay, variance⟩, ⟨factor, bnBiasShift⟩, hBiasR, hScR, hBR, hMR, hVR, hAff, hEnd⟩ := except_bind_6 hmatch
  cases hEnd
  exact .mk idx hidx eps xId scaleId bId meanId varId bnOutId outTy jC hjCLt hjCSz kh kw sh sw pads groups hasBias inXId wId biasId?
    jW hjWLt hjWSz wPay wTy wF64Orig convBiasOrig scalePay bnBPay meanPay varPay scale bVec mean variance factor bnBiasShift
    hIOp hIIn hIOut hccEq hfpC hJCOp hJCOut hConvInsForm hfpW hJWOp hJWIn hJWOut (bne_eq_false_iff_eq.mp hSh4) (Nat.pos_of_ne_zero hBad.1.1) hWF64 hWSizePos hBad.2 hBiasR hScR hBR hMR hVR hAff rfl

private theorem parseConvInputs_ok_some {α : Type} {xs : List ValueId}
    {k : ValueId → ValueId → Option ValueId → Except String (Option α)} {r : α}
    (h : (match (match xs with
      | [a, b] => some (a, b, none)
      | [a, b, c] => some (a, b, some c)
      | _ => none) with
    | none => Except.ok none
    | some (a, b, c) => k a b c) = .ok (some r)) :
    ∃ inXId wId biasId?,
      ((biasId? = none ∧ xs = [inXId, wId]) ∨ (∃ bid, biasId? = some bid ∧ xs = [inXId, wId, bid])) ∧
      k inXId wId biasId? = .ok (some r) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact (ok_none_ne_ok_some h).elim
  · exact (ok_none_ne_ok_some h).elim
  · exact ⟨a, b, none, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨a, b, some c, Or.inr ⟨c, rfl, rfl⟩, h⟩
  · exact (ok_none_ne_ok_some h).elim

private theorem fuseConvBatchNormStep_elim {g g' : SSAGraph HighOp}
    (h : fuseConvBatchNormStep g = .ok (some g')) : FuseConvBnStepData g g' := by
  unfold fuseConvBatchNormStep at h; rw [findFirstNodeMatchExceptHigh_eq] at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatchExcept_graph_some h
  obtain ⟨eps, xId, scaleId, bId, meanId, varId, bnOutId, bnOutTy, hIOp, hIIn, hIOut, hmatch⟩ := highOp_batchNorm_match_ok_some hmatch
  obtain ⟨hcc, hmatch⟩ := ite_eq_ok_some hmatch
  generalize hfpC : findSoleProducerBefore g.nodes.toList idx xId = oc at hmatch
  rcases oc with _ | convNd; · exact (ok_none_ne_ok_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨jC, hjCLt, hjCSz, midTyC, hgetJC', hJCOut0⟩ := findSoleProducerBefore_some_idx hfpC
  cases hgetJC'
  obtain ⟨kh, kw, sh, sw, pads, groups, hasBias, _, midTyC', hJCOp, hJCOut, hmatch⟩ := highOp_conv_match_ne ok_none_ne_ok_some hmatch
  obtain ⟨hTyBeq, hBodyC⟩ := ite_eq_ok_some hmatch
  obtain ⟨inXId, wId, biasId?, hCI, hBodyC⟩ := parseConvInputs_ok_some hBodyC
  generalize hfpW : findSoleProducerBefore g.nodes.toList idx wId = ow at hBodyC
  rcases ow with _ | wNd; · exact (ok_none_ne_ok_some hBodyC).elim
  dsimp only at hBodyC
  obtain ⟨jW, hjWLt, hjWSz, midTyW, hgetJW', hJWOut0⟩ := findSoleProducerBefore_some_idx hfpW
  cases hgetJW'
  obtain ⟨wPay, _, midTyW', hJWOp, hJWIn, hJWOut, hBodyC⟩ := highOp_const_match_ne ok_none_ne_ok_some hBodyC
  have hTail : fuseConvBnTail g idx (g.nodes[idx]'hidx').name (g.nodes[jC]'hjCSz).name eps
      scaleId bId meanId varId kh kw sh sw pads groups inXId biasId? wPay midTyW' = .ok (some g') := by
    cases wPay with | quant _ => exact (ok_none_ne_ok_some hBodyC).elim | f32 _ | fp16 _ => exact hBodyC
  have hmC : midTyC' = midTyC := by rw [hJCOut0] at hJCOut; cases hJCOut; rfl
  have hTyEq : midTyC = bnOutTy := hmC ▸ tensorType_eq_of_beq_f hTyBeq
  have hmW : midTyW' = midTyW := by rw [hJWOut0] at hJWOut; cases hJWOut; rfl
  exact fuseConvBn_tail_elim (hidx := hidx') (hjCLt := hjCLt) (hjCSz := hjCSz) (hjWLt := hjWLt) (hjWSz := hjWSz)
    hIOp hIIn hIOut (beq_iff_eq.mp hcc) hfpC hJCOp (hTyEq ▸ hJCOut0) hCI hfpW hJWOp hJWIn hJWOut0 (hmW ▸ hTail)

private theorem fuseConvBatchNormStep_wf {g g' : SSAGraph HighOp} (hwf : WellFormed g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : WellFormed g' := by
  obtain ⟨idx, hidx, _, _, _, _, _, _, _, _, jC, hjCLt, hjCSz, _, _, _, _, _, _, _, inXId, wId, _,
    jW, _, hjWSz, _, wTy, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hConvInsForm, _, _, _, hJWOut, _, hCoutPos, _, _, _, _, _, _, _, _, _, hgEq⟩ :=
    fuseConvBatchNormStep_elim h
  have hinXDef : inXId ∈ g.allDefinedIdsBefore idx :=
    defBeforeUse_of_lt hwf hjCLt hjCSz (by rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> exact hCI.symm ▸ List.mem_cons_self ..)
  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 := hwf.nodeOutputsPositive jW hjWSz (wId, wTy) (hJWOut.symm ▸ List.mem_cons_self ..)
  rw [hgEq]; exact wellFormed_dce _ (convBn_insert_wf hwf hidx hinXDef hWPos hCoutPos)

private theorem bnConst_of_read {α : Type} {sem : OpSemantics HighOp α} {g : SSAGraph HighOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size) {vid : ValueId} {ctx lbl : String} {p : ConstPayload} {vs : Array Float}
    (hR : readBnConstBefore g idx vid ctx lbl = .ok (p, vs)) :
    ∃ (ty : TensorType), p.toFloat64? = some vs ∧
      (∃ nd oId oTy, findSoleProducerBefore g.nodes.toList idx vid = some nd ∧
        nd.op = .core (.const p) ∧ nd.inputs.toList = [] ∧ nd.outputs.toList = [(oId, oTy)] ∧ p.toFloat64? = some vs) ∧
      (∀ {env envIdx : Env α}, evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
        ∃ t, envIdx vid = some t ∧ sem.evalOp (.core (.const p)) [] [ty] = some [t]) := by
  obtain ⟨j, hjLt, hjSz, ty, hOp, hIn, hOut, hF64⟩ := readBnConstBefore_elim hR
  exact ⟨ty, hF64, ⟨g.nodes[j]'hjSz, vid, ty, findSoleProducerBefore_of_unique hwf hjLt hjSz hOut, hOp, hIn, hOut, hF64⟩,
    fun hevPre => by obtain ⟨t, hE, hEv⟩ := evalNodes_take_const_at_j sem hwf hjLt hidx hIn hOut hevPre; exact ⟨t, hE, hOp ▸ hEv⟩⟩

private theorem fuseConvBatchNormStep_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    {g g' : SSAGraph HighOp} (hwf : WellFormed g) (hExact : GraphStepExactBnFold g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : SemRefines sem g g' := by
  obtain ⟨idx, hidx, eps, xId, scaleId, bId, meanId, varId, bnOutId, outTy,
    jC, hjCLt, hjCSz, kh, kw, sh, sw, pads, groups, hasBias, inXId, wId, biasId?,
    jW, hjWLt, hjWSz, wPay, wTy, wF64Orig, convBiasOrig,
    scalePay, bnBPay, meanPay, varPay, scale, bVec, mean, variance, factor, bnBiasShift,
    hIOp, hIIn, hIOut, hccEq, hfpC, hJCOp, hJCOut, hConvInsForm,
    hfpW, hJWOp, hJWIn, hJWOut, hWShape4, hCoutPos, hWF64, hWSizePos, hMod0,
    hBiasRead, hScR, hBR, hMR, hVR, hAff, hgEq⟩ := fuseConvBatchNormStep_elim h
  have hinXDefIdx : inXId ∈ g.allDefinedIdsBefore idx :=
    defBeforeUse_of_lt hwf hjCLt hjCSz (by rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> exact hCI.symm ▸ List.mem_cons_self ..)
  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 := hwf.nodeOutputsPositive jW hjWSz (wId, wTy) (hJWOut.symm ▸ List.mem_cons_self ..)
  obtain ⟨scTy, hScF64, hScEx, hScEval⟩ := bnConst_of_read (sem := sem) hwf hidx hScR
  obtain ⟨bnBTy, hBF64, hBEx, hBEval⟩ := bnConst_of_read (sem := sem) hwf hidx hBR
  obtain ⟨mTy, hMF64, hMEx, hMEval⟩ := bnConst_of_read (sem := sem) hwf hidx hMR
  obtain ⟨vTy, hVF64, hVEx, hVEval⟩ := bnConst_of_read (sem := sem) hwf hidx hVR
  have hBiasE := readConvBiasBefore_elim hBiasRead
  clear hScR hBR hMR hVR hBiasRead h
  obtain ⟨qEps, wOrig, bOrig, scaleR, bnBR, meanR, varR, invStdR, factorR, bnShiftR, wNewR, bNewR,
    hEpsR, hWOrigR, hBOrigR, hScR', hBR', hMR', hVR', hWNewR, hBNewR, hAffRat⟩ :=
    hExact idx hidx eps xId scaleId bId meanId varId bnOutId outTy (g.nodes[jC]'hjCSz) (g.nodes[jW]'hjWSz)
      kh kw sh sw pads groups hasBias xId outTy inXId wId biasId?
      wPay wId wTy wF64Orig convBiasOrig scale bVec mean variance factor bnBiasShift
      scalePay bnBPay meanPay varPay
      hIOp hIIn hIOut hccEq hfpC hJCOp hJCOut rfl
      (by rcases hConvInsForm with ⟨rfl, hCI⟩ | ⟨bid, rfl, hCI⟩ <;> simp only [hCI])
      hfpW hJWOp hJWIn hJWOut hWShape4 hCoutPos hWF64 hWSizePos hMod0
      (hBiasE.imp id fun hBi => by
        obtain ⟨bid, jBi, _, hjBiSz, bPay, bTy, hbi, hfpBi, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩ := hBi
        exact ⟨bid, g.nodes[jBi]'hjBiSz, bPay, bid, bTy, hbi, hfpBi, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩)
      hScEx hBEx hMEx hVEx hAff
  clear hExact hccEq hfpC hfpW hWSizePos hMod0 hScEx hBEx hMEx hVEx hAff
  let folded := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift wTy.shape[0]!
  let cName := (g.nodes[jC]'hjCSz).name
  let preNds : List (IRNode HighOp) :=
    [{ name := s!"{cName}_bn_w", op := .core (.const (.f32 folded.1)), inputs := #[], outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
     { name := s!"{cName}_bn_b", op := .core (.const (.f32 folded.2)), inputs := #[], outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
  rw [hgEq]
  refine fun env outs hout => evalGraph_dce sem _ (convBn_insert_wf hwf hidx (kh := kh) (kw := kw) (sh := sh) (sw := sw) (pads := pads)
      (groups := groups) (wF64 := folded.1) (bF64 := folded.2) (convName := cName) hinXDefIdx hWPos hCoutPos) env outs ?_
  unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx]
  refine insertBeforeAndRewrite_preservesSem sem hwf hidx preNds _ (fun env envIdx envAfter _ hevPre hevI => ?_) env outs hout
  obtain ⟨cIns, tc, hluC, hEnvC, hopC⟩ := evalNodes_take_node_at_j sem hwf hjCLt hidx hJCOut hevPre
  obtain ⟨tw, hEnvW, hopW⟩ := evalNodes_take_const_at_j sem hwf hjWLt hidx hJWIn hJWOut hevPre
  obtain ⟨tS, hEnvS, hopS⟩ := hScEval hevPre; obtain ⟨tB, hEnvB, hopB⟩ := hBEval hevPre
  obtain ⟨tM, hEnvM, hopM⟩ := hMEval hevPre; obtain ⟨tV, hEnvV, hopV⟩ := hVEval hevPre
  rw [hJCOp] at hopC; rw [hJWOp] at hopW
  have hxAndIns : ∃ tx, envIdx inXId = some tx ∧
      (cIns = [tx, tw] ∧ (∀ oc, oc < wTy.shape[0]! → bOrig.getD oc 0 = 0) ∨
        ∃ (bPay : ConstPayload) (bTy : TensorType) (bVal : TensorVal α),
          bPay.toFloat64? = some convBiasOrig ∧ convBiasOrig.size = wTy.shape[0]! ∧
          sem.evalOp (.core (.const bPay)) [] [bTy] = some [bVal] ∧ cIns = [tx, tw, bVal]) := by
    rcases hConvInsForm with ⟨hbiN, hCI⟩ | ⟨bid, hbiS, hCI⟩
    · rcases hBiasE with ⟨_, hZero⟩ | ⟨_, _, _, _, _, _, hEq, _⟩
      · rw [hCI] at hluC; obtain ⟨tx, tw', hEnvX, hEnvW', hCEq⟩ := lookupAll_two_elim hluC
        obtain rfl := some_eq_of_eq_some hEnvW hEnvW'
        have hB0 : bOrig = Array.replicate wTy.shape[0]! (0 : Rat) := by
          rw [hZero, f64ArrayToRat?_replicate_zero] at hBOrigR; exact (Option.some.inj hBOrigR).symm
        exact ⟨tx, hEnvX, Or.inl ⟨hCEq, fun oc _ => by rw [hB0]; exact array_replicate_getD _ _ _⟩⟩
      · rw [hbiN] at hEq; cases hEq
    · rcases hBiasE with ⟨hEq, _⟩ | ⟨bid', jBi, hjBiLt, hjBiSz, bPay, bTy, hEq, _, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩
      · rw [hbiS] at hEq; cases hEq
      · rw [hbiS] at hEq; cases hEq
        obtain ⟨tBi, hEnvBi, hopBi⟩ := evalNodes_take_const_at_j sem hwf hjBiLt hidx hBiIn hBiOut hevPre
        rw [hBiOp] at hopBi; rw [hCI] at hluC
        obtain ⟨tx, rest, hEnvX, hluR, hCEq⟩ := lookupAll_cons_elim hluC
        simp only [lookupAll, hEnvW, hEnvBi, Option.some.injEq] at hluR
        exact ⟨tx, hEnvX, Or.inr ⟨bPay, bTy, tBi, hBiF, hBvEq, hopBi, hCEq.trans (congrArg (tx :: ·) hluR.symm)⟩⟩
  obtain ⟨tx, hEnvX, hInsSpec⟩ := hxAndIns
  obtain ⟨bnIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvC, hEnvS, hEnvB, hEnvM, hEnvV, Option.some.injEq] at hluI; rw [← hluI] at hopI
  obtain ⟨wNew, bNew, hwNewSh, hbNewSh, hwNewEv, hbNewEv, hFusedConv⟩ :=
    hlaw kh kw sh sw pads groups hasBias eps wPay scalePay bnBPay meanPay varPay wTy scTy bnBTy mTy vTy outTy
      wF64Orig convBiasOrig scale bVec mean variance folded.1 folded.2
      qEps wOrig bOrig scaleR bnBR meanR varR invStdR factorR bnShiftR wNewR bNewR
      tx tw tS tB tM tV tc y cIns
      hWShape4 hEpsR hWF64 hWOrigR hBOrigR hopW hInsSpec
      hScF64 hBF64 hMF64 hVF64 hScR' hBR' hMR' hVR' hWNewR hBNewR hAffRat hopS hopB hopM hopV hopC hopI
  let envPre1 := Env.set envIdx g.nextValueId wNew
  let envPre2 := Env.set envPre1 (g.nextValueId + 1) bNew
  have hNe : ∀ {v}, v ∈ g.allDefinedIds → (v == g.nextValueId) = false ∧ (v == g.nextValueId + 1) = false := fun hv =>
    ⟨beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv)),
     beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_of_lt (nextValueId_gt_allDefinedIds g hv)))⟩
  have hNextNe : (g.nextValueId == g.nextValueId + 1) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId))
  have hxNe := hNe (allDefinedIdsBefore_sub_all hinXDefIdx)
  exact ⟨envPre2, bindOutputs envPre2 [(bnOutId, outTy)] [y],
    by simp only [preNds, evalNodes, evalNode, lookupAll, List.map_cons, List.map_nil, hwNewEv, hbNewEv, shapesMatch, hwNewSh, hbNewSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre2, envPre1],
    evalNode_singleOut_intro hIOut (by simp only [lookupAll, envPre2, envPre1, Env.set, hxNe.1, hxNe.2, hNextNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hEnvX]) hFusedConv hsmI,
    fun v hv => by rw [hAfterEq]; exact bindOutputs_agree envIdx envPre2 [(bnOutId, outTy)] [y] v (by simp only [envPre2, envPre1, Env.set, (hNe hv).1, (hNe hv).2, Bool.false_eq_true, ↓reduceIte])⟩

private theorem fuseConvBatchNormLoop_succ (f : Nat) (g : SSAGraph HighOp) (acc : Nat) :
    fuseConvBatchNormLoop (f + 1) g acc = (fuseConvBatchNormStep g >>= fun opt =>
      Option.elim opt (pure (g, acc)) (fun g' => fuseConvBatchNormLoop f g' (acc + 1))) := by
  rw [fuseConvBatchNormLoop]; cases fuseConvBatchNormStep g with
  | error _ => rfl | ok o => cases o <;> rfl

private theorem fuseConvBatchNormLoop_wf (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' :=
  exceptFuelLoop_preserves fuseConvBatchNormStep fuseConvBatchNormLoop
    (fun _ _ => rfl) fuseConvBatchNormLoop_succ WellFormed (fun _ _ => fuseConvBatchNormStep_wf)
    fuel g g' acc cnt hwf h

private theorem fuseConvBatchNormLoop_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactBnFoldsAux fuel g)
    (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseConvBatchNormStep fuseConvBatchNormLoop
    (fun _ _ => rfl) fuseConvBatchNormLoop_succ WellFormed GraphExactBnFoldsAux (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ => fuseConvBatchNormStep_wf) (fun _ _ g1 hE hstep => hE.2 g1 hstep)
    (fun _ _ _ hwf hE hstep => fuseConvBatchNormStep_sem sem hlaw hwf hE.1 hstep)
    fuel g g' acc cnt hwf hExact h).2

private inductive RuleFuseConvGeluData (g g' : SSAGraph HighOp) : Prop where
  | mk (idx : Nat) (hidx : idx < g.nodes.size) (inId outId : ValueId) (outTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (hIOp : (g.nodes[idx]'hidx).op = .gelu .exact) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [inId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (hJOp : (g.nodes[j]'hjSz).op = .core (.conv kh kw sh sw pads groups hasBias .none)) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(inId, outTy)])
      (hgEq : g' = rewriteNodeInPlace g idx (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu))) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)) :
      RuleFuseConvGeluData g g'

private theorem ruleFuseConvGelu_elim {g g' : SSAGraph HighOp} (happ : ruleFuseConvGelu.apply g = some g') :
    RuleFuseConvGeluData g g' := by
  unfold ruleFuseConvGelu at happ
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some happ
  obtain ⟨inId, outId, geluOutTy, hIOp, hIIn, hIOut, hmatch⟩ := highOp_gelu_match_some hmatch
  obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
  generalize hfp : findSoleProducerBefore g.nodes.toList idx inId = oc at hmatch
  rcases oc with _ | convNd; · exact (none_ne_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨kh, kw, sh, sw, pads, groups, hasBias, _, midTy', hJOp, hJOut, hmatch⟩ := highOp_conv_match_ne none_ne_some hmatch
  obtain ⟨hcond, hmatch⟩ := option_ite_some_none hmatch
  cases hmatch
  have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
  simp only [Bool.and_eq_true] at hcond
  have hTyEq : midTy = geluOutTy := hm ▸ tensorType_eq_of_beq_f hcond.1
  exact .mk idx hidx' inId outId geluOutTy j hjLt hjSz kh kw sh sw pads groups hasBias
    hIOp hIIn hIOut (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hTyEq ▸ hJOut0) (by rw [hgetJ'])

private theorem ruleFuseConvGelu_preservesWF : ruleFuseConvGelu.PreservesWF := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, j, hjLt, hjSz, _, _, _, _, _, _, _, _, _, _, _, _, hgEq⟩ := ruleFuseConvGelu_elim happ
  rw [hgEq]; exact rewriteNodeInPlace_preservesWF hwf hidx _ _ _ (fun v hv => defBeforeUse_of_lt hwf hjLt hjSz hv)

private theorem ruleFuseConvGelu_preservesSem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvGeluFusionLaw sem) : ruleFuseConvGelu.PreservesSem sem := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, inId, outId, outTy, j, hjLt, hjSz, kh, kw, sh, sw, pads, groups, hasBias,
    hIOp, hIIn, hIOut, hJOp, hJOut, hgEq⟩ := ruleFuseConvGelu_elim happ
  rw [hgEq]
  apply rewriteNodeInPlace_preservesSem sem hidx _ _ (some (g.nodes[j]'hjSz).name)
  intro env envIdx envAfter _ hevPre hevI
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨gIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
  exact evalNode_singleOut_intro hIOut hluJ
    (hlaw kh kw sh sw pads groups hasBias convIns c y outTy outTy rfl hopJ hopI) hsmI

theorem fuseConvGeluPass_sound : S_fuseConvGeluPass := by
  intro α sem hGelu g hwf
  rw [fuseConvGeluPass_fst_eq]
  exact dce_applyRewrites_single_sem sem ruleFuseConvGelu
    ruleFuseConvGelu_preservesWF (ruleFuseConvGelu_preservesSem sem hGelu) _ g hwf

theorem highFuse_wf : WF_highFuse := by
  intro g g' bnCnt geluCnt hwf h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok h; dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret; cases hret
    have hwf1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hg2 : g2 = dce (applyRewrites (g1.nodes.size + 1) [ruleFuseConvGelu] g1) :=
      (congrArg Prod.fst h2.symm).trans (fuseConvGeluPass_fst_eq g1)
    rw [hg2]
    exact dce_applyRewrites_single_wf ruleFuseConvGelu ruleFuseConvGelu_preservesWF _ g1 hwf1

theorem highFuse_sound : S_highFuse := by
  intro α sem hBn hGelu g g' bnCnt geluCnt hwf hExact h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok h; dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret; cases hret
    have hwf1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hsem1 := fuseConvBatchNormLoop_sem sem hBn _ g g1 0 bnCnt hwf hExact h1
    have hsem2 : SemRefines sem g1 g2 := by
      rw [show g2 = (fuseConvGeluPass g1).1 from congrArg Prod.fst h2.symm]
      exact fuseConvGeluPass_sound sem hGelu g1 hwf1
    exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

-- ============================================================================
-- 6. Bit-Exact `coreFp16Sem` Proofs (Group 1) & E2E Concurrent HWX Composition
-- ============================================================================

-- 6a. `q15ToFp16` normalization & non-NaN properties

private theorem uint16_exp_ne_31_of_and_ne {v : UInt16} (hfin : (v &&& 0x7c00) ≠ 0x7c00) :
    ((v >>> 10) &&& 0x1f).toNat ≠ 31 := by
  rw [u16_expRaw_toNat]; intro h31
  have hiff := u16_and_7c00_eq_iff v
  rw [beq_eq_false_iff_ne.mpr hfin] at hiff
  have hge : 31744 ≤ v.toNat % 32768 := by
    rw [show (31744 : Nat) = 31 * 1024 from rfl, ← h31]; exact Nat.div_mul_le_self _ 1024
  exact absurd hge (of_decide_eq_false hiff.symm)

private theorem f16ToExtRaw_eq_f16ToExt_of_fin_norm {v : UInt16}
    (hfin : (v &&& 0x7c00) ≠ 0x7c00) (hneNeg0 : v ≠ 0x8000) :
    f16ToExtRaw v = f16ToExt v := by
  have hnorm : neNorm v = v := neNorm_of_fin_ne_negZero hfin hneNeg0
  unfold f16ToExtRaw f16ToExt; rw [hnorm]
  have hZeroIff : ((v &&& 0x7fff) == 0) = (v == 0) := by
    by_cases hv0 : v = 0
    · subst hv0; rfl
    · have h2 : ((v &&& 0x7fff) == 0) = false :=
        beq_eq_false_iff_ne.mpr fun hand =>
          (u16_and_7fff_eq_zero hand).elim hv0 hneNeg0
      rw [beq_eq_false_iff_ne.mpr hv0, h2]
  rw [hZeroIff]; dsimp only
  by_cases hv0 : (v == 0) = true
  · simp only [hv0, ↓reduceIte]
  · simp only [hv0, beq_eq_false_iff_ne.mpr (uint16_exp_ne_31_of_and_ne hfin), Bool.false_eq_true, ↓reduceIte]

private theorem preScale_ge_one_props {p : UInt16}
    (hfin : isFiniteNormF16 p = true) (hge : (p &&& 0x7fff) ≥ 0x3c00) :
    (p &&& 0x7c00) ≠ 0x7c00 ∧ p ≠ 0x8000 ∧
    (f16ToExt p).isInf = false ∧ 1024 ≤ (f16ToExt p).mant ∧ (-10 : Int) ≤ (f16ToExt p).exp := by
  unfold isFiniteNormF16 f16IsFinite at hfin
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfin
  obtain ⟨hneInf, hnorm⟩ := hfin
  have hneNeg0 : p ≠ 0x8000 := fun heq => by subst heq; cases hnorm
  have hpNe0 : p ≠ 0 := fun heq => by
    subst heq; exact Nat.not_le_of_gt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) hge
  have hexpGe15 : 15 ≤ ((p >>> 10) &&& 0x1f).toNat := by
    rw [u16_expRaw_toNat]
    have hmagGe : 15 * 1024 ≤ p.toNat % 32768 := u16_and_7fff_toNat p ▸ hge
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ 1023)).mpr hmagGe
  have hexpNe31 : ((p >>> 10) &&& 0x1f).toNat ≠ 31 := uint16_exp_ne_31_of_and_ne hneInf
  have hexpNe0 : ((p >>> 10) &&& 0x1f).toNat ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 14) hexpGe15)
  have hf16 : f16ToExt p =
      { sign := (p &&& 0x8000) != 0, isInf := false,
        mant := 1024 + (p &&& 0x3ff).toNat, exp := (((p >>> 10) &&& 0x1f).toNat : Int) - 25 } := by
    unfold f16ToExt; rw [hnorm]
    simp only [beq_eq_false_iff_ne.mpr hpNe0, beq_eq_false_iff_ne.mpr hexpNe31,
      beq_eq_false_iff_ne.mpr hexpNe0, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hneInf, hneNeg0, by rw [hf16], by rw [hf16]; exact Nat.le_add_right 1024 _, ?_⟩
  rw [hf16]; exact Int.sub_le_sub_right (Int.ofNat_le.mpr hexpGe15) 25

private theorem clampExt_extMul_inf_raw_eq (s : Bool) {p : ExtF16}
    (hfin : p.isInf = false) (hmant : 1024 ≤ p.mant) (hexp : (-10 : Int) ≤ p.exp) :
    clampExt (extMul (extInf s) p) =
      clampExt (extMul { sign := s, isInf := false, mant := 1024, exp := 6 } p) := by
  have hmNe0 : p.mant ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1023) hmant)
  rw [show clampExt (extMul (extInf s) p) = extInf (s != p.sign) by
    simp only [extMul, extInf, clampExt, hfin, beq_eq_false_iff_ne.mpr hmNe0,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_self,
      Bool.false_eq_true, Bool.true_or, ↓reduceIte]]
  unfold extMul
  simp only [hfin, Bool.false_eq_true, ↓reduceIte, show (1024 == 0) = false from rfl,
    beq_eq_false_iff_ne.mpr hmNe0, Bool.or_false]
  unfold normRtaz
  let m := 1024 * p.mant
  have hprodGe : 2 ^ 20 ≤ m := Nat.mul_le_mul_left 1024 hmant
  have hmNe : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 20) hprodGe)
  simp only [show (1024 * p.mant == 0) = false from beq_eq_false_iff_ne.mpr hmNe, Bool.false_eq_true, ↓reduceIte]
  let msb := Nat.log2 m
  have hmsbGe20 : 20 ≤ msb := (Nat.le_log2 hmNe).mpr hprodGe
  have hmsbGt10 : 10 < msb := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) hmsbGe20
  simp only [show ¬(Nat.log2 (1024 * p.mant) ≤ 10) from Nat.not_le_of_gt hmsbGt10, ↓reduceIte]
  obtain ⟨hqGe, _⟩ := round_shift_bounds (m := m) (k := msb) hmsbGt10
    (Nat.log2_self_le hmNe) ((Nat.log2_lt hmNe).mp (Nat.lt_succ_self _))
  have hge6 : (6 : Int) ≤ 6 + p.exp + ((msb - 10 : Nat) : Int) := by
    have hsubGe10 : 10 ≤ msb - 10 := Nat.le_sub_of_add_le (show 10 + 10 ≤ msb from hmsbGe20)
    have h1 : (0 : Int) ≤ p.exp + ((msb - 10 : Nat) : Int) :=
      Int.add_le_add hexp (Int.ofNat_le.mpr hsubGe10)
    rw [Int.add_assoc]; exact Int.le_add_of_nonneg_right h1
  by_cases hov : (m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) ≥ 2048
  · simp only [show ((1024 * p.mant + (1 <<< (Nat.log2 (1024 * p.mant) - 10 - 1))) >>> (Nat.log2 (1024 * p.mant) - 10) ≥ 2048) from hov, ↓reduceIte]
    have hqShiftNe : ((m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) >>> 1) ≠ 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 511) ((Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr hqGe))
    have hge6' : (6 : Int) ≤ 6 + p.exp + ((msb - 10 : Nat) : Int) + 1 :=
      Int.le_trans hge6 (Int.le_add_of_nonneg_right (Int.le_of_lt Int.zero_lt_one))
    dsimp only [msb, m] at hqShiftNe hge6'
    unfold clampExt
    simp only [beq_eq_false_iff_ne.mpr hqShiftNe, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hge6']
  · simp only [show ¬((1024 * p.mant + (1 <<< (Nat.log2 (1024 * p.mant) - 10 - 1))) >>> (Nat.log2 (1024 * p.mant) - 10) ≥ 2048) from hov, ↓reduceIte]
    have hqNe : (m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1023) hqGe)
    dsimp only [msb, m] at hqNe hge6
    unfold clampExt
    simp only [beq_eq_false_iff_ne.mpr hqNe, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hge6]

private theorem lutTable_eval_fromConv_eq_of_valid (tbl : LutTable) (preScale u : UInt16)
    (hu : neNorm u = u)
    (hSc : (preScale == 0x3c00 || (isFiniteNormF16 preScale && (preScale &&& 0x7fff) >= 0x3c00)) = true) :
    tbl.eval preScale none u true = tbl.eval preScale none u false := by
  have hxEq :
      (let x0 := f16ToExt (neNorm u); if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))) =
      (if preScale == 0x3c00 then f16ToExt u else clampExt (extMul (f16ToExtRaw u) (f16ToExtRaw preScale))) := by
    dsimp only; rw [hu]
    by_cases h1 : (preScale == 0x3c00) = true
    · simp only [h1, ↓reduceIte]
    · have h1f : (preScale == 0x3c00) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hSc
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpFin, hpNeNeg0, hpNotInf, hpMant, hpExp⟩ := preScale_ge_one_props hSc.1 hSc.2
      rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm hpFin hpNeNeg0]
      rcases neNorm_cases hu with rfl | rfl | rfl | ⟨huFin, huNeNeg0⟩
      · rw [show f16ToExtRaw 0x0000 = f16ToExt 0x0000 from rfl]
      · rw [show f16ToExt 0x7c00 = extInf false from rfl,
            show f16ToExtRaw 0x7c00 = { sign := false, isInf := false, mant := 1024, exp := 6 } from rfl]
        exact clampExt_extMul_inf_raw_eq false hpNotInf hpMant hpExp
      · rw [show f16ToExt 0xfc00 = extInf true from rfl,
            show f16ToExtRaw 0xfc00 = { sign := true, isInf := false, mant := 1024, exp := 6 } from rfl]
        exact clampExt_extMul_inf_raw_eq true hpNotInf hpMant hpExp
      · rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm huFin huNeNeg0]
  unfold LutTable.eval; rw [hxEq]; rfl

-- 6b. `convAct_bitExact_coreFp16Sem`

private theorem extractNeActOp?_lut_body {lspec : LutSpec} {actOp : NeActOpDesc}
    (h : (match buildLutTable lspec with
      | .error _ => none
      | .ok lp =>
        if !isFiniteNormF16 lp.preScaleBits then none
        else if !(match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) then none
        else match decodeLutBytes lp.bytes 0 with
          | .error _ => none
          | .ok tbl => some (.generalLut tbl lp.preScaleBits lp.inputShiftBits)) = some actOp) :
    ∃ lp tbl, buildLutTable lspec = .ok lp ∧ actOp = .generalLut tbl lp.preScaleBits lp.inputShiftBits := by
  cases hB : buildLutTable lspec with
  | error _ => rw [hB] at h; cases h
  | ok lp =>
    rw [hB] at h; dsimp only at h
    obtain ⟨_, h⟩ := option_ite_none_some h
    obtain ⟨_, h⟩ := option_ite_none_some h
    cases h3 : decodeLutBytes lp.bytes 0 with
    | error _ => rw [h3] at h; cases h
    | ok tbl => rw [h3] at h; cases h; exact ⟨lp, tbl, rfl, rfl⟩

private theorem extractNeActOp?_lut_elim {lspec : LutSpec} {actOp : NeActOpDesc}
    (h : extractNeActOp? (.lut lspec) = some actOp) :
    actOp ≠ .relu ∧ actOp ≠ .copy ∧
    (∀ tbl preSc sh?, actOp = .generalLut tbl preSc sh? →
      ∃ lp, buildLutTable lspec = .ok lp ∧ preSc = lp.preScaleBits ∧ sh? = lp.inputShiftBits) := by
  cases lspec with
  | relu6 | abs | sign =>
    simp only [extractNeActOp?, Option.some.injEq] at h; subst h
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | clip lo hi =>
    unfold extractNeActOp? at h
    obtain ⟨_, h⟩ := option_ite_none_some h
    cases hlo : floatToFiniteNormF16? lo "clip.lo" with
    | none => rw [hlo] at h; cases h
    | some loH =>
      cases hhi : floatToFiniteNormF16? hi "clip.hi" with
      | none => rw [hlo, hhi] at h; cases h
      | some hiH =>
        rw [hlo, hhi] at h; dsimp only at h
        obtain ⟨_, h⟩ := option_ite_some_none h; cases h
        exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | threshold a | thresholdedRelu a | clampMax a | clampMin a =>
    unfold extractNeActOp? at h; rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | _ =>
    obtain ⟨lp, _, hB, rfl⟩ := extractNeActOp?_lut_body h
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), fun _ _ _ he => by
      injection he with _ h1 h2; exact ⟨lp, hB, h1.symm, h2.symm⟩⟩

private theorem bitExact_convAct_desc_valid {neAct : NeActSpec} {convAct : ConvActivation} {actOp : NeActOpDesc}
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hExt : extractNeActOp? neAct = some actOp) :
    ∃ actDesc : ConvActDesc,
      extractConvAct? convAct = some actDesc ∧
      actDesc.inputShift? = none ∧
      ∀ u : UInt16, neNorm u = u → actDesc.eval u = actOp.eval u := by
  unfold isBitExactConvAct at hBit; rw [hExt] at hBit
  cases neAct with
  | copy => cases hAct
  | relu =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    simp only [extractNeActOp?, Option.some.injEq] at hExt; subst hExt
    exact ⟨.relu, rfl, rfl, fun _ _ => rfl⟩
  | lut lspec =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    obtain ⟨hNeRelu, _, _⟩ := extractNeActOp?_lut_elim hExt
    cases hOp : actOp with
    | copy => rw [hOp] at hBit; cases hBit
    | relu => exact absurd hOp hNeRelu
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
      exact ⟨.lut actOp, by dsimp only [extractConvAct?]; rw [hExt, hOp], by rw [hOp]; rfl, fun _ _ => by rw [hOp]; rfl⟩
    | generalLut tbl preScale shift? =>
      rw [hOp] at hBit; cases shift? with
      | some _ => cases hBit
      | none =>
        exact ⟨.lut (.generalLut tbl preScale none), by dsimp only [extractConvAct?]; rw [hExt, hOp], rfl,
          fun u hu => lutTable_eval_fromConv_eq_of_valid tbl preScale u hu hBit⟩

private theorem coreFp16EvalCompute_lut_of_logical
    {neAct : NeActSpec} {outTy : TensorType} {outD : Vane.Pe.TensorDims}
    (hdt : (outTy.dtype != .fp16) = false) (hOut : logicalToDims? outTy.shape.toList = some outD)
    (f : Tensor UInt16 outD) {y : TensorVal UInt16}
    (hLut : coreFp16EvalCompute (.lut neAct) [tensorToTensorValLogical outTy.shape.toList outD hOut f] [outTy] = some [y]) :
    ∃ actOp, extractNeActOp? neAct = some actOp ∧
      y = tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col => actOp.eval (f ch r col)) := by
  dsimp only [coreFp16EvalCompute] at hLut
  simp only [hdt, Bool.false_eq_true, ↓reduceIte] at hLut
  obtain ⟨actOp, outD1, hOut1, hExt, hLut⟩ := coreFp16EvalCompute_match5_some hLut
  obtain rfl := Option.some.inj (hOut.symm.trans hOut1)
  simp only [show (tensorToTensorValLogical outTy.shape.toList outD hOut f).shape = outTy.shape.toList from rfl,
    ↓reduceDIte, Option.some.injEq, List.cons.injEq, and_true] at hLut
  subst hLut
  exact ⟨actOp, hExt, by congr 1; funext ch r col; rw [tensorValToTensorLogical_tensorToTensorValLogical]⟩

private theorem evalCoreConvVal_bitExact_act
    (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (c y : TensorVal UInt16) (outTy : TensorType)
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hConv : evalCoreConvVal kh kw sy sx pads groups .none x w b? outTy = some [c])
    (hLut : coreFp16EvalCompute (.lut neAct) [c] [outTy] = some [y]) :
    evalCoreConvVal kh kw sy sx pads groups convAct x w b? outTy = some [y] := by
  unfold evalCoreConvVal at hConv ⊢
  cases hdt : outTy.dtype != .fp16 with
  | true => rw [hdt] at hConv; cases hConv
  | false =>
    cases hPair : convShapePairOk x.shape outTy.shape.toList kh kw sy sx pads groups with
    | false => rw [hdt, hPair] at hConv; cases hConv
    | true =>
      simp only [hdt, hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hConv ⊢
      obtain ⟨inD, outD, act0, hIn, hOut, hAct0, hConv⟩ := evalCoreConvVal_match7_some hConv
      simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
      cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
      | none => rw [hGeom] at hConv; cases hConv
      | some geom =>
        rcases geom with ⟨pt, pl, isDw⟩
        rw [hGeom] at hConv; dsimp only at hConv
        obtain ⟨hWB, hConv⟩ := option_ite_some_none hConv
        simp only [effectiveConvBias?, ConvActDesc.inputShift?, ConvActDesc.eval,
          Option.some.injEq, List.cons.injEq, and_true] at hConv
        obtain ⟨actOp, hExt, hyEq⟩ := coreFp16EvalCompute_lut_of_logical hdt hOut _ (hConv ▸ hLut)
        obtain ⟨actDesc, hExtC, hNoShift, hEvalEq⟩ := bitExact_convAct_desc_valid hAct hBit hExt
        rw [evalCoreConvVal_match7_eq hIn hOut hExtC, hyEq]
        simp only [hGeom, hWB, ↓reduceIte, effectiveConvBias?, hNoShift]
        congr 2; congr 1; funext ch r col
        exact hEvalEq _ (Fp16Helpers.neNorm_q15ToFp16 _)

theorem convAct_bitExact_coreFp16Sem : S_convAct_bitExact_coreFp16Sem := by
  intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hBit hTyEq hConv hLut
  subst hTyEq
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias .none) convIns [convTy] = some [c] at hConv
  change coreFp16EvalCompute (.lut neAct) [c] [convTy] = some [y] at hLut
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias convAct) convIns [convTy] = some [y]
  unfold coreFp16EvalCompute at hConv ⊢
  cases hasBias with
  | false =>
    rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩
    · cases hConv
    · cases hConv
    · exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w none c y convTy hAct hBit hConv hLut
    · cases hConv
    · cases hConv
  | true =>
    rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩
    · cases hConv
    · cases hConv
    · cases hConv
    · exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w (some b) c y convTy hAct hBit hConv hLut
    · cases hConv

-- 6c. `fuseConvActCore_bitExact_coreFp16Sem` (narrowed `GraphBitExactConvActs`)

private inductive RuleFuseConvActMatch1 {β : Type}
    (k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → Option β)
    (op : CoreOp) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (o : ValueId) (ty : TensorType)
      (h1 : op = .conv kh kw sh sw pads groups hasBias .none) (h2 : outs = [(o, ty)]) (hk : k kh kw sh sw pads groups hasBias o ty = some r) :
      RuleFuseConvActMatch1 k op outs r

private theorem ruleFuseConvAct_match5_some {β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : NeActSpec → ValueId → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvAct.match_5 (fun _ _ _ => Option β) op ins outs k (fun _ _ _ => none) = some r) :
    ∃ neAct inId o ty, op = .lut neAct ∧ ins = [inId] ∧ outs = [(o, ty)] ∧ k neAct inId o ty = some r := by
  cases op with
  | lut neAct =>
    rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
    exact ⟨neAct, inId, o, ty, rfl, rfl, rfl, h⟩
  | _ => exact (none_ne_some h).elim

private theorem ruleFuseConvAct_match1_some {β : Type} {op : CoreOp} {outs : List (ValueId × TensorType)}
    {k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvAct.match_1 (fun _ _ => Option β) op outs k (fun _ _ => none) = some r) :
    RuleFuseConvActMatch1 k op outs r := by
  cases op with
  | conv kh kw sh sw pads groups hasBias act =>
    cases act with
    | none =>
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
      exact .mk kh kw sh sw pads groups hasBias o ty rfl rfl h
    | _ => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

private inductive RuleFuseConvActData (g g' : SSAGraph CoreOp) : Prop where
  | mk (idx : Nat) (hidx : idx < g.nodes.size) (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size)
      (neAct : NeActSpec) (convAct : ConvActivation) (inId actOutId : ValueId) (actOutTy : TensorType)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (hIOp : (g.nodes[idx]'hidx).op = .lut neAct) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [inId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)])
      (hna : neActToConvAct neAct = some convAct) (hNeNone : convAct ≠ .none)
      (hfp : findSoleProducerBefore g.nodes.toList idx inId = some (g.nodes[j]'hjSz))
      (hJOp : (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(inId, actOutTy)])
      (hLegal : isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true)
      (hgEq : g' = rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)) :
      RuleFuseConvActData g g'

private theorem ruleFuseConvAct_elim {g g' : SSAGraph CoreOp}
    (happ : ruleFuseConvAct.apply g = some g') : RuleFuseConvActData g g' := by
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some happ
  obtain ⟨neAct, inId, actOutId, actOutTy, hIOp, hIIn, hIOut, hmatch⟩ := ruleFuseConvAct_match5_some hmatch
  generalize hna : neActToConvAct neAct = oa at hmatch
  rcases oa with _ | convAct; · exact (none_ne_some hmatch).elim
  dsimp only at hmatch
  have hNeNone : convAct ≠ .none := by
    cases neAct with
    | copy => cases hna
    | relu => cases hna; intro h; cases h
    | lut _ => cases hna; intro h; cases h
  obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
  generalize hfp : findSoleProducerBefore g.nodes.toList idx inId = oc at hmatch
  rcases oc with _ | convNd; · exact (none_ne_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨kh, kw, sh, sw, pads, groups, hasBias, _, midTy', hJOp, hJOut, hmatch⟩ := ruleFuseConvAct_match1_some hmatch
  obtain ⟨hcond, hmatch⟩ := option_ite_some_none hmatch
  cases hmatch
  have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
  simp only [Bool.and_eq_true] at hcond
  have hTyEq : midTy = actOutTy := hm ▸ tensorType_eq_of_beq_f hcond.1
  exact .mk idx hidx' j hjLt hjSz neAct convAct inId actOutId actOutTy
    kh kw sh sw pads groups hasBias hIOp hIIn hIOut hna hNeNone
    (hgetJ'.symm ▸ hfp) (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hTyEq ▸ hJOut0)
    (hgetJ'.symm ▸ hcond.2) (by rw [hgetJ'])

private theorem ruleFuseConvAct_preserves_bitExact {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    GraphBitExactConvActs g' := by
  obtain ⟨fIdx, _, j0, _, hj0Sz, _, convAct0, _, _, _, kh0, kw0, sh0, sw0, pads0, groups0, hasBias0,
    _, _, _, _, hConvActNeNone, _, _, _, _, hgEq⟩ := ruleFuseConvAct_elim happ
  rw [hgEq]
  intro k hk neAct inId convNd kh kw sh sw pads groups hasBias hOp hIn hFus hProd hConvOp
  have hkSz : k < g.nodes.size := rewriteNodeInPlace_size g fIdx _ _ _ ▸ hk
  have hgetK := rewriteNodeInPlace_getElem g fIdx (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0)
    (g.nodes[j0]'hj0Sz).inputs (some (g.nodes[j0]'hj0Sz).name) hk
  by_cases hke : fIdx = k
  · subst hke; simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
  · simp only [hke, ↓reduceIte] at hgetK
    have hProdG := findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hProd fun _ hEq => by
      rw [hEq] at hConvOp; exact hConvActNeNone (by injection hConvOp)
    exact hBit k hkSz neAct inId convNd kh kw sh sw pads groups hasBias
      (hgetK ▸ hOp) (hgetK ▸ hIn) hFus hProdG hConvOp

private theorem ruleFuseConvAct_bitExact_sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    SemRefines coreFp16Sem g g' := by
  obtain ⟨idx, hidx, j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
    kh, kw, sh, sw, pads, groups, hasBias, hIOp, hIIn, hIOut, hna, _, hfp, hJOp, hJOut, _, hgEq⟩ :=
    ruleFuseConvAct_elim happ
  rw [hgEq]
  have hBitAct : isBitExactConvAct neAct = true :=
    hBit idx hidx neAct inId (g.nodes[j]'hjSz) kh kw sh sw pads groups hasBias
      hIOp hIIn (by rw [hna]; exact Option.some_ne_none _) hfp hJOp
  apply rewriteNodeInPlace_preservesSem coreFp16Sem hidx
    (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)
  intro env envIdx envAfter _ hevPre hevI
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ :=
    evalNodes_take_node_at_j coreFp16Sem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨lutIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
  exact evalNode_singleOut_intro hIOut hluJ
    (convAct_bitExact_coreFp16Sem kh kw sh sw pads groups hasBias
      neAct convAct convIns c y actOutTy actOutTy hna hBitAct rfl hopJ hopI) hsmI

theorem fuseConvActCore_bitExact_coreFp16Sem : S_fuseConvActCore_bitExact_coreFp16Sem := by
  intro g hwf hBit
  rw [fuseConvActCore_fst_eq]
  obtain ⟨⟨hwf1, _⟩, hsem1⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactConvActs g) (SemRefines coreFp16Sem)
    (semRefines_refl coreFp16Sem) (fun _ _ _ => semRefines_trans coreFp16Sem)
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExact hP.1 hP.2 happ⟩)
    (fun _ _ hP happ => ruleFuseConvAct_bitExact_sem hP.1 hP.2 happ)
    (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact semRefines_trans coreFp16Sem hsem1 (evalGraph_dce coreFp16Sem _ hwf1)

-- 6d. `matmulTranspose4D_bitExact_coreFp16Sem`

private theorem evalTranspose_0132_pos_4D {α : Type} {h r c : Nat} {orig tT : TensorVal α}
    (hSh : orig.shape = [1, h, r, c]) (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) :
    0 < h ∧ 0 < r ∧ 0 < c := by
  obtain ⟨_, _, hAll⟩ := evalTranspose_shape_eq hTr
  simp only [hSh, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hAll
  exact ⟨hAll.2.1, hAll.2.2.1, hAll.2.2.2⟩

private theorem parseCoreMatmulModeLogical_4D (trA trB : Bool) (scaleBits : UInt16)
    (aD bD outD : Vane.Pe.TensorDims) :
    parseCoreMatmulModeLogical? trA trB scaleBits
      [1, aD.c, aD.h, aD.w] [1, bD.c, bD.h, bD.w] [1, outD.c, outD.h, outD.w] aD bD outD =
    parseCoreMatmulMode? trA trB scaleBits aD bD outD := by
  unfold parseCoreMatmulModeLogical? parseCoreMatmulMode?
  cases (!f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0) with
  | true => rfl
  | false =>
    dsimp only
    cases (decide (aD.c == bD.c) && decide (bD.c == outD.c) &&
      decide ((if trA then aD.w else aD.h) == outD.h) &&
      decide ((if trA then aD.h else aD.w) == (if trB then bD.w else bD.h)) &&
      decide ((if trB then bD.h else bD.w) == outD.w)) <;> rfl

private theorem parseCoreMatmulMode?_4D_exact (trA trB : Bool) (scaleBits : UInt16) (h m k n : Nat) :
    parseCoreMatmulMode? trA trB scaleBits
      (if trA then { c := h, h := k, w := m } else { c := h, h := m, w := k })
      (if trB then { c := h, h := n, w := k } else { c := h, h := k, w := n })
      { c := h, h := m, w := n } =
    if !f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0 then none
    else if (decide (h > 0) && decide (h ≤ 65535) && decide (m > 0) && decide (m ≤ 2048) &&
             decide (k > 0) && decide (k ≤ 65535) && decide (n > 0) && decide (n ≤ 65535) &&
             decide (Vane.Binary.alignUp (2 * k) 64 ≤ 0x10000) &&
             (!trA || decide (k ≤ 128)) && (!trB || decide (n ≤ 128))) then
      some (true, h, m, k, n)
    else none := by
  unfold parseCoreMatmulMode?
  cases (!f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0) with
  | true => rfl
  | false =>
    cases trA <;> cases trB <;>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true,
        Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or]

private theorem evalCoreMatmulVal_4D_eq_none_of_out {trA trB : Bool} {scaleBits : UInt16}
    {a b : TensorVal UInt16} {outTy : TensorType}
    (ho : logicalToDims? outTy.shape.toList = none) :
    evalCoreMatmulVal trA trB scaleBits a b outTy = none := by
  unfold evalCoreMatmulVal
  cases (outTy.dtype != .fp16) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalCoreMatmulVal_match3_none3 ho _

private def evalCoreMatmul4DCell (trA trB : Bool) (k : Nat) (scaleBits : UInt16)
    (aD bD : Vane.Pe.TensorDims) (a b : TensorVal UInt16)
    (haD : logicalToDims? a.shape = some aD) (hbD : logicalToDims? b.shape = some bD)
    (ch r col : Nat) : UInt16 :=
  evalNeMatmulCell k scaleBits
    (fun ki =>
      let rr := if trA then ki else r; let cc := if trA then r else ki
      let v := if hc : ch < aD.c ∧ rr < aD.h ∧ cc < aD.w then tensorValToTensorLogical aD a haD ⟨ch, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩ else 0
      if (true && aD.h != 1) || trA then neNorm v else v)
    (fun ki =>
      let rr := if trB then col else ki; let cc := if trB then ki else col
      let v := if hc : ch < bD.c ∧ rr < bD.h ∧ cc < bD.w then tensorValToTensorLogical bD b hbD ⟨ch, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩ else 0
      if (true && bD.h != 1) || trB then neNorm v else v)

private theorem evalCoreMatmulVal_4D_eq {trA trB : Bool} {scaleBits : UInt16}
    {a b : TensorVal UInt16} {outTy : TensorType}
    (hdt : (outTy.dtype != .fp16) = false)
    {aD bD outD : Vane.Pe.TensorDims}
    (haD : logicalToDims? a.shape = some aD) (hbD : logicalToDims? b.shape = some bD)
    (hoD : logicalToDims? outTy.shape.toList = some outD)
    (haSh : a.shape = [1, aD.c, aD.h, aD.w]) (hbSh : b.shape = [1, bD.c, bD.h, bD.w])
    (hoSh : outTy.shape.toList = [1, outD.c, outD.h, outD.w])
    {opt : Option (Nat × Nat × Nat × Nat)}
    (hMode : parseCoreMatmulMode? trA trB scaleBits aD bD outD =
      opt.map fun p => (true, p.1, p.2.1, p.2.2.1, p.2.2.2)) :
    evalCoreMatmulVal trA trB scaleBits a b outTy =
      opt.map fun p => [tensorToTensorValLogical outTy.shape.toList outD hoD fun ch r col =>
        evalCoreMatmul4DCell trA trB p.2.2.1 scaleBits aD bD a b haD hbD ch.val r.val col.val] := by
  unfold evalCoreMatmulVal; simp only [hdt, Bool.false_eq_true, ↓reduceIte]
  rw [evalCoreMatmulVal_match3_eq haD hbD hoD]
  have hML : parseCoreMatmulModeLogical? trA trB scaleBits a.shape b.shape outTy.shape.toList aD bD outD =
      parseCoreMatmulMode? trA trB scaleBits aD bD outD :=
    haSh.symm ▸ hbSh.symm ▸ hoSh.symm ▸ parseCoreMatmulModeLogical_4D trA trB scaleBits aD bD outD
  rw [hML, hMode]
  cases opt with
  | none => rfl
  | some p => simp only [Option.map_some, ↓reduceIte]; rfl

private theorem parseCoreMatmulMode?_4D_some {trA trB : Bool} {scaleBits : UInt16} {h m k n : Nat}
    {res : Bool × Nat × Nat × Nat × Nat}
    (hMode : parseCoreMatmulMode? trA trB scaleBits
      (if trA then { c := h, h := k, w := m } else { c := h, h := m, w := k })
      (if trB then { c := h, h := n, w := k } else { c := h, h := k, w := n })
      { c := h, h := m, w := n } = some res) :
    res = (true, h, m, k, n) := by
  rw [parseCoreMatmulMode?_4D_exact] at hMode
  obtain ⟨_, hMode⟩ := option_ite_none_some hMode
  obtain ⟨_, hMode⟩ := option_ite_some_none hMode
  exact (Option.some.inj hMode).symm

private theorem evalCoreMatmulVal_4D_congr {trA1 trB1 trA2 trB2 : Bool} {scaleBits : UInt16}
    {h m k n : Nat} {a1 b1 a2 b2 : TensorVal UInt16} {outTy : TensorType}
    (hhPos : 0 < h) (hkPos : 0 < k)
    (haSh1 : a1.shape = if trA1 then [1, h, k, m] else [1, h, m, k]) (hbSh1 : b1.shape = if trB1 then [1, h, n, k] else [1, h, k, n])
    (haSh2 : a2.shape = if trA2 then [1, h, k, m] else [1, h, m, k]) (hbSh2 : b2.shape = if trB2 then [1, h, n, k] else [1, h, k, n])
    (houtSh : outTy.shape = #[1, h, m, n])
    (hModeEq : parseCoreMatmulMode? trA1 trB1 scaleBits
        (if trA1 then { c := h, h := k, w := m } else { c := h, h := m, w := k })
        (if trB1 then { c := h, h := n, w := k } else { c := h, h := k, w := n }) { c := h, h := m, w := n } =
      parseCoreMatmulMode? trA2 trB2 scaleBits
        (if trA2 then { c := h, h := k, w := m } else { c := h, h := m, w := k })
        (if trB2 then { c := h, h := n, w := k } else { c := h, h := k, w := n }) { c := h, h := m, w := n })
    (hCell : ∀ {haD1 : logicalToDims? a1.shape = some (if trA1 then { c := h, h := k, w := m } else { c := h, h := m, w := k })}
      {hbD1 : logicalToDims? b1.shape = some (if trB1 then { c := h, h := n, w := k } else { c := h, h := k, w := n })}
      {haD2 : logicalToDims? a2.shape = some (if trA2 then { c := h, h := k, w := m } else { c := h, h := m, w := k })}
      {hbD2 : logicalToDims? b2.shape = some (if trB2 then { c := h, h := n, w := k } else { c := h, h := k, w := n })}
      (ch : Fin h) (r : Fin m) (col : Fin n),
      evalCoreMatmul4DCell trA1 trB1 k scaleBits _ _ a1 b1 haD1 hbD1 ch.val r.val col.val =
      evalCoreMatmul4DCell trA2 trB2 k scaleBits _ _ a2 b2 haD2 hbD2 ch.val r.val col.val) :
    evalCoreMatmulVal trA1 trB1 scaleBits a1 b1 outTy = evalCoreMatmulVal trA2 trB2 scaleBits a2 b2 outTy := by
  have hoShL : outTy.shape.toList = [1, h, m, n] := by rw [houtSh]
  cases hdt : outTy.dtype != .fp16 with
  | true => unfold evalCoreMatmulVal; simp only [hdt, ↓reduceIte]
  | false =>
    by_cases hmn : 0 < m ∧ 0 < n
    · obtain ⟨hmPos, hnPos⟩ := hmn
      have hDim : ∀ (tr : Bool) {d1 d2 : Nat} {t : TensorVal UInt16}, 0 < d1 → 0 < d2 →
          t.shape = (if tr then [1, h, d2, d1] else [1, h, d1, d2]) →
          let d : Vane.Pe.TensorDims := if tr then { c := h, h := d2, w := d1 } else { c := h, h := d1, w := d2 }
          t.shape = [1, d.c, d.h, d.w] ∧ logicalToDims? t.shape = some d := by
        intro tr d1 d2 t h1 h2 hSh
        have hEq : t.shape = [1, (if tr then ({ c := h, h := d2, w := d1 } : Vane.Pe.TensorDims) else { c := h, h := d1, w := d2 }).c,
          (if tr then ({ c := h, h := d2, w := d1 } : Vane.Pe.TensorDims) else { c := h, h := d1, w := d2 }).h,
          (if tr then ({ c := h, h := d2, w := d1 } : Vane.Pe.TensorDims) else { c := h, h := d1, w := d2 }).w] := by rw [hSh]; cases tr <;> rfl
        exact ⟨hEq, hEq ▸ logicalToDims_of_4D (by cases tr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact ⟨hhPos, h2, h1⟩ | exact ⟨hhPos, h1, h2⟩)⟩
      obtain ⟨haEq1, haD1⟩ := hDim trA1 hmPos hkPos haSh1; obtain ⟨hbEq1, hbD1⟩ := hDim trB1 hkPos hnPos hbSh1
      obtain ⟨haEq2, haD2⟩ := hDim trA2 hmPos hkPos haSh2; obtain ⟨hbEq2, hbD2⟩ := hDim trB2 hkPos hnPos hbSh2
      have hoD : logicalToDims? outTy.shape.toList = some { c := h, h := m, w := n } := hoShL ▸ logicalToDims_of_4D (d := { c := h, h := m, w := n }) ⟨hhPos, hmPos, hnPos⟩
      cases hMode : parseCoreMatmulMode? trA2 trB2 scaleBits (if trA2 then { c := h, h := k, w := m } else { c := h, h := m, w := k })
          (if trB2 then { c := h, h := n, w := k } else { c := h, h := k, w := n }) { c := h, h := m, w := n } with
      | none =>
        rw [evalCoreMatmulVal_4D_eq hdt haD1 hbD1 hoD haEq1 hbEq1 hoShL (opt := none) (hModeEq.trans hMode),
            evalCoreMatmulVal_4D_eq hdt haD2 hbD2 hoD haEq2 hbEq2 hoShL (opt := none) hMode]
        simp only [Option.map_none]
      | some res =>
        obtain rfl := parseCoreMatmulMode?_4D_some hMode
        rw [evalCoreMatmulVal_4D_eq hdt haD1 hbD1 hoD haEq1 hbEq1 hoShL (opt := some (h, m, k, n)) (hModeEq.trans hMode),
            evalCoreMatmulVal_4D_eq hdt haD2 hbD2 hoD haEq2 hbEq2 hoShL (opt := some (h, m, k, n)) hMode]
        simp only [Option.map_some]
        exact congrArg (fun t => some [tensorToTensorValLogical outTy.shape.toList { c := h, h := m, w := n } hoD t]) (funext fun ch => funext fun r => funext fun col => hCell ch r col)
    · have hoNone : logicalToDims? outTy.shape.toList = none := by
        rw [hoShL]; unfold logicalToDims?
        by_cases hm : 0 < m
        · simp only [decide_eq_false (fun hn => hmn ⟨hm, hn⟩), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [decide_eq_false hm, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [evalCoreMatmulVal_4D_eq_none_of_out hoNone, evalCoreMatmulVal_4D_eq_none_of_out hoNone]

theorem matmulTranspose4D_bitExact_coreFp16Sem : S_matmulTranspose4D_bitExact_coreFp16Sem := by
  constructor
  · intro trA scaleBits h m k n a origB bT outTy hkGt1 hnLe128 haSh hbSh houtSh hTr
    obtain ⟨bT', hTr', hEqT⟩ := Option.map_eq_some_iff.mp hTr; cases (List.cons.inj hEqT).1
    obtain ⟨hhPos, hnPos, hkPos⟩ := evalTranspose_0132_pos_4D hbSh hTr'
    obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data_poly hhPos hnPos hkPos hbSh hTr'
    refine evalCoreMatmulVal_4D_congr hhPos hkPos haSh hbTSh haSh hbSh houtSh
      (by rw [parseCoreMatmulMode?_4D_exact, parseCoreMatmulMode?_4D_exact]
          simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, hnLe128, decide_true]) fun ch r col => ?_
    unfold evalCoreMatmul4DCell; congr 1; funext ki
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ((true && k != 1) || false) = ((true && n != 1) || true) by
      simp only [Bool.true_and, bne_iff_ne.mpr (Nat.ne_of_gt hkGt1), Bool.true_or, Bool.or_true]]
    by_cases hc : ch.val < h ∧ ki < k ∧ col.val < n
    · simp only [hc, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tensorValToTensorLogical]; rw [hbTData ⟨ch.val, hc.1⟩ ⟨ki, hc.2.1⟩ ⟨col.val, hc.2.2⟩]
    · simp only [hc, show ¬(ch.val < h ∧ col.val < n ∧ ki < k) from fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩, ↓reduceDIte]
  · intro trB scaleBits h m k n origA aT b outTy hmGt1 hkLe128 haSh hbSh houtSh hTr
    obtain ⟨aT', hTr', hEqT⟩ := Option.map_eq_some_iff.mp hTr; cases (List.cons.inj hEqT).1
    obtain ⟨hhPos, hkPos, hmPos⟩ := evalTranspose_0132_pos_4D haSh hTr'
    obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data_poly hhPos hkPos hmPos haSh hTr'
    refine evalCoreMatmulVal_4D_congr hhPos hkPos haTSh hbSh haSh hbSh houtSh
      (by rw [parseCoreMatmulMode?_4D_exact, parseCoreMatmulMode?_4D_exact]
          simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, hkLe128, decide_true]) fun ch r col => ?_
    unfold evalCoreMatmul4DCell; congr 2; funext ki
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ((true && m != 1) || false) = ((true && k != 1) || true) by
      simp only [Bool.true_and, bne_iff_ne.mpr (Nat.ne_of_gt hmGt1), Bool.true_or, Bool.or_true]]
    by_cases hc : ch.val < h ∧ r.val < m ∧ ki < k
    · simp only [hc, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tensorValToTensorLogical]; rw [haTData ⟨ch.val, hc.1⟩ ⟨r.val, hc.2.1⟩ ⟨ki, hc.2.2⟩]
    · simp only [hc, show ¬(ch.val < h ∧ ki < k ∧ r.val < m) from fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩, ↓reduceDIte]

-- 6e. Whole-Graph `fuseMatmulTranspose4D_bitExact_coreFp16Sem` & Upgraded E2E Concurrent HWX Composition

private theorem valueType?_rewriteNodeInPlace {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String) (v : ValueId) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).valueType? v = g.valueType? v := by
  unfold SSAGraph.valueType? rewriteNodeInPlace; dsimp only
  cases g.inputs.find? (fun e => e.1 == v) with
  | some _ => rfl
  | none =>
    rw [← Array.findSome?_toList, ← Array.findSome?_toList]
    have haux : ∀ (l1 l2 : List (IRNode Op)), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].outputs = l2[i].outputs) →
        l1.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) =
        l2.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) := by
      intro l1; induction l1 with
      | nil => intro l2 hlen _; cases l2 with | nil => rfl | cons _ _ => cases hlen
      | cons a1 r1 ih =>
        intro l2 hlen hall; cases l2 with
        | nil => cases hlen
        | cons a2 r2 =>
          have h0 : a1.outputs = a2.outputs := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.findSome?_cons]; rw [h0]
          cases (a2.outputs.find? fun o => o.1 == v).map Prod.snd with
          | some _ => rfl
          | none => exact ih r2 (Nat.succ.inj hlen) (fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    apply haux _ _ (by rw [Array.length_toList, Array.length_toList, Array.size_modify])
    intro i _ h2
    have hiSz : i < g.nodes.size := Array.length_toList (xs := g.nodes) ▸ h2
    change ((g.nodes.modify fIdx _)[i]'(Array.size_modify.symm ▸ hiSz)).outputs = g.nodes[i].outputs
    rw [Array.getElem_modify]
    by_cases hfi : fIdx = i <;> simp only [hfi, ↓reduceIte]

private theorem dce_preserves_bitExactMatmul4D {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (hBit : GraphBitExactMatmul4D g) : GraphBitExactMatmul4D (dce g) := by
  intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  have hsub : (dce g).nodes.toList.Sublist g.nodes.toList := dceNodes_sublist_f _ _
  have haTyG := valueType?_dce_eq hwf haTy
  have hbTyG := valueType?_dce_eq hwf hbTy
  have hLift : ∀ {vId : ValueId} {trNd : IRNode CoreOp},
      findSoleProducerBefore (dce g).nodes.toList k vId = some trNd →
      ∃ (k' : Nat) (hk'Sz : k' < g.nodes.size), g.nodes[k']'hk'Sz = (dce g).nodes[k]'hk ∧
        findSoleProducerBefore g.nodes.toList k' vId = some trNd := by
    intro vId trNd hfp
    obtain ⟨j, hjLt, _, _, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
    obtain ⟨j', k', hjk', hk'Len, heqJ, heqK⟩ := sublist_lift_pair hsub hjLt (Array.length_toList (xs := (dce g).nodes) ▸ hk)
    have hk'Sz : k' < g.nodes.size := Array.length_toList (xs := g.nodes) ▸ hk'Len
    have hj'Sz : j' < g.nodes.size := Nat.lt_trans hjk' hk'Sz
    have hndJ : g.nodes[j']'hj'Sz = trNd := heqJ.trans hgetJ
    exact ⟨k', hk'Sz, heqK, by rw [← hndJ]; exact findSoleProducerBefore_of_unique hwf hjk' hj'Sz (hndJ.symm ▸ hJOut)⟩
  constructor
  · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
    obtain ⟨k', hk'Sz, hndK, hfpG⟩ := hLift hfp
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).1
      trNd perm origAId origATy hTrAF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)
  · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
    obtain ⟨k', hk'Sz, hndK, hfpG⟩ := hLift hfp
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).2
      trNd perm origBId origBTy hTrBF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)

private def Matmul4DNodeBitExact (g : SSAGraph CoreOp) (k : Nat) (trA trB : Bool)
    (aId bId : ValueId) (outTy aTy bTy : TensorType) : Prop :=
  (∀ trNd perm origAId origATy, trA = false →
    findSoleProducerBefore g.nodes.toList k aId = some trNd →
    trNd.op = .transpose perm → trNd.inputs.toList = [origAId] →
    g.valueType? origAId = some origATy →
    perm = #[0, 1, 3, 2] ∧ ∃ h m k' n, m > 1 ∧ k' ≤ 128 ∧ origATy.shape = #[1, h, k', m] ∧
      aTy.shape = #[1, h, m, k'] ∧ bTy.shape = (if trB then #[1, h, n, k'] else #[1, h, k', n]) ∧ outTy.shape = #[1, h, m, n]) ∧
  (∀ trNd perm origBId origBTy, trB = false →
    findSoleProducerBefore g.nodes.toList k bId = some trNd →
    trNd.op = .transpose perm → trNd.inputs.toList = [origBId] →
    g.valueType? origBId = some origBTy →
    perm = #[0, 1, 3, 2] ∧ ∃ h m k' n, k' > 1 ∧ n ≤ 128 ∧
      aTy.shape = (if trA then #[1, h, k', m] else #[1, h, m, k']) ∧ origBTy.shape = #[1, h, n, k'] ∧
      bTy.shape = #[1, h, k', n] ∧ outTy.shape = #[1, h, m, n])

private theorem rewriteNodeInPlace_bitExactMatmul4D_ne {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (hBit : GraphBitExactMatmul4D g) {fIdx : Nat} {newOp : CoreOp} {newIns : Array ValueId}
    {newName? : Option String} (hNotTr : ∀ p, newOp ≠ .transpose p)
    {k : Nat} (hk : k < (rewriteNodeInPlace g fIdx newOp newIns newName?).nodes.size)
    (hne : fIdx ≠ k) {trA trB scaleBits aId bId outId outTy aTy bTy}
    (hOp : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).op = .matmul trA trB scaleBits)
    (hIn : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).inputs.toList = [aId, bId])
    (hOut : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).outputs.toList = [(outId, outTy)])
    (haTy : (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? aId = some aTy)
    (hbTy : (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? bId = some bTy) :
    Matmul4DNodeBitExact (rewriteNodeInPlace g fIdx newOp newIns newName?) k trA trB aId bId outTy aTy bTy := by
  have hkSz : k < g.nodes.size := rewriteNodeInPlace_size g fIdx newOp newIns newName? ▸ hk
  rw [valueType?_rewriteNodeInPlace] at haTy hbTy
  have hgetK := rewriteNodeInPlace_getElem g fIdx newOp newIns newName? hk
  simp only [hne, ↓reduceIte] at hgetK
  have hK := hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy
  exact ⟨fun trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy =>
      hK.1 trNd perm origAId origATy hTrAF
        (findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => hNotTr perm (by rw [hEq] at hTrOp; exact hTrOp))
        hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy),
    fun trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy =>
      hK.2 trNd perm origBId origBTy hTrBF
        (findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => hNotTr perm (by rw [hEq] at hTrOp; exact hTrOp))
        hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy)⟩

private theorem ruleFuseConvAct_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (happ : ruleFuseConvAct.apply g = some g') : GraphBitExactMatmul4D g' := by
  obtain ⟨fIdx, _, j0, _, hj0Sz, _, convAct0, _, _, _, kh0, kw0, sh0, sw0, pads0, groups0, hasBias0,
    _, _, _, _, _, _, _, _, _, hgEq⟩ := ruleFuseConvAct_elim happ
  rw [hgEq]
  intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  by_cases hke : fIdx = k
  · subst hke
    have hgetK := rewriteNodeInPlace_getElem g fIdx (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0)
      (g.nodes[j0]'hj0Sz).inputs (some (g.nodes[j0]'hj0Sz).name) hk
    simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
  · exact rewriteNodeInPlace_bitExactMatmul4D_ne hwf hBit (fun _ hc => by cases hc) hk hke hOp hIn hOut haTy hbTy

private theorem fuseConvActCore_preserves_bitExactMatmul4D (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g) :
    GraphBitExactMatmul4D (fuseConvActCore g).1 := by
  rw [fuseConvActCore_fst_eq]
  obtain ⟨⟨hwf1, hBit1⟩, _⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactMatmul4D g) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExactMatmul4D hP.1 hP.2 happ⟩)
    (fun _ _ _ _ => trivial) (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact dce_preserves_bitExactMatmul4D hwf1 hBit1

private theorem dce_rewriteNodeInPlace_matmul_bitExactMatmul4D {g : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    {fIdx : Nat} (hfIdx : fIdx < g.nodes.size) {trA1 trB1 : Bool} {scaleBits : UInt16}
    {inA1 inB1 outId0 : ValueId} {outTy0 : TensorType}
    (hIOut : (g.nodes[fIdx]'hfIdx).outputs.toList = [(outId0, outTy0)])
    (hwfR : WellFormed (rewriteNodeInPlace g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1]))
    (hAt : ∀ aTy bTy, g.valueType? inA1 = some aTy → g.valueType? inB1 = some bTy →
      Matmul4DNodeBitExact g fIdx trA1 trB1 inA1 inB1 outTy0 aTy bTy) :
    GraphBitExactMatmul4D (dce (rewriteNodeInPlace g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1])) := by
  apply dce_preserves_bitExactMatmul4D hwfR
  intro k hk trA trB sb aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  by_cases hke : fIdx = k
  · subst hke
    rw [valueType?_rewriteNodeInPlace] at haTy hbTy
    have hgetK := rewriteNodeInPlace_getElem g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1] none hk
    simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp hIn hOut
    injection hOp with h1 h2 h3; subst h1 h2 h3
    simp only [List.cons.injEq, and_true] at hIn; rcases hIn with ⟨rfl, rfl⟩
    rw [hIOut] at hOut; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hOut; rcases hOut with ⟨rfl, rfl⟩
    have hLift := hAt aTy bTy haTy hbTy
    have hfpG : ∀ {v trNd p}, findSoleProducerBefore (rewriteNodeInPlace g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1]).nodes.toList fIdx v = some trNd →
        trNd.op = .transpose p → findSoleProducerBefore g.nodes.toList fIdx v = some trNd := fun hfp hTrOp =>
      findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => by rw [hEq] at hTrOp; cases hTrOp
    exact ⟨fun trNd perm origAId origATy hF hfp hTrOp hTrIn hOrigTy =>
        hLift.1 trNd perm origAId origATy hF (hfpG hfp hTrOp) hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy),
      fun trNd perm origBId origBTy hF hfp hTrOp hTrIn hOrigTy =>
        hLift.2 trNd perm origBId origBTy hF (hfpG hfp hTrOp) hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy)⟩
  · exact rewriteNodeInPlace_bitExactMatmul4D_ne hwf hBit (fun _ hc => by cases hc) hk hke hOp hIn hOut haTy hbTy

private theorem fuseMatmulTransposeStep_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : GraphBitExactMatmul4D g' := by
  cases fuseMatmulTransposeStep_elim hwf h with
  | lhs fIdx hfIdx trB0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 j0 hj0Lt hj0Sz perm0 newA
      hIOp hIIn hIOut haTy0 hbTy0 hJ0Op hJ0In hJ0Out _ hgEq =>
    rw [hgEq]
    have hB0 := hBit fIdx hfIdx false trB0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 hIOp hIIn hIOut haTy0 hbTy0
    refine dce_rewriteNodeInPlace_matmul_bitExactMatmul4D hwf hBit hfIdx hIOut
      (matmulTranspose_rewrite_wf hwf hfIdx hj0Lt hj0Sz (.matmul true trB0 scaleBits0) newA bId0
        (Or.inr (hJ0In.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      fun aTy bTy haTy hbTy => ?_
    obtain rfl := some_eq_of_eq_some hbTy0 hbTy
    refine ⟨(fun _ _ _ _ hF => by cases hF), fun trNd perm origBId origBTy hTrBF hfpBG hTrOp hTrIn hOrigTy => ?_⟩
    rcases hB0.1 (g.nodes[j0]'hj0Sz) perm0 newA aTy rfl (findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out) hJ0Op hJ0In haTy with
      ⟨_, h1, m1, k1, n1, _, _, hOrigASh, hATy1, _, _⟩
    rcases hB0.2 trNd perm origBId origBTy hTrBF hfpBG hTrOp hTrIn hOrigTy with
      ⟨hPermB, h2, m2, k2, n2, hk2Gt, hn2Le, hATy2, hOrigBSh, hBTy2, hOut2⟩
    have hListA : [1, h1, m1, k1] = [1, h2, m2, k2] := congrArg Array.toList (hATy1.symm.trans hATy2)
    cases hListA
    exact ⟨hPermB, h1, m1, k1, n2, hk2Gt, hn2Le, hOrigASh, hOrigBSh, hBTy2, hOut2⟩
  | rhs fIdx hfIdx trA0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 j0 hj0Lt hj0Sz perm0 newB
      hIOp hIIn hIOut haTy0 hbTy0 hJ0Op hJ0In hJ0Out _ hgEq =>
    rw [hgEq]
    have hB0 := hBit fIdx hfIdx trA0 false scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 hIOp hIIn hIOut haTy0 hbTy0
    refine dce_rewriteNodeInPlace_matmul_bitExactMatmul4D hwf hBit hfIdx hIOut
      (matmulTranspose_rewrite_wf hwf hfIdx hj0Lt hj0Sz (.matmul trA0 true scaleBits0) aId0 newB
        (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJ0In.symm ▸ List.mem_cons_self ..)))
      fun aTy bTy haTy hbTy => ?_
    obtain rfl := some_eq_of_eq_some haTy0 haTy
    refine ⟨fun trNd perm origAId origATy hTrAF hfpAG hTrOp hTrIn hOrigTy => ?_, fun _ _ _ _ hF => by cases hF⟩
    rcases hB0.1 trNd perm origAId origATy hTrAF hfpAG hTrOp hTrIn hOrigTy with
      ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hBTy1, hOut1⟩
    rcases hB0.2 (g.nodes[j0]'hj0Sz) perm0 newB bTy rfl (findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out) hJ0Op hJ0In hbTy with
      ⟨_, h2, m2, k2, n2, _, _, _, hOrigBSh, hBTy2, _⟩
    have hListB : [1, h1, k1, n1] = [1, h2, k2, n2] := congrArg Array.toList (hBTy1.symm.trans hBTy2)
    cases hListB
    exact ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hOrigBSh, hOut1⟩

private theorem fuseMatmulTransposeStep_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hLHS : ∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat) (origA aT b y : TensorVal α) (aTy outTy : TensorType),
      m > 1 → k ≤ 128 → origA.shape = [1, h, k, m] →
      b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [aTy] = some [aT] →
      sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
      sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y])
    (hRHS : ∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat) (a origB bT y : TensorVal α) (bTy outTy : TensorType),
      k > 1 → n ≤ 128 → a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
      origB.shape = [1, h, n, k] → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [bTy] = some [bT] →
      sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
      sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines sem g g' :=
  fuseMatmulTransposeStep_sem_gen sem hwf h
    (fun hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut _ hOrigSh _ hbSh hTr hMm => by
      obtain ⟨rfl, hH, m, k, n, hmGt1, hkLe128, hOrigASh, _, hbTySh, houtSh⟩ :=
        (hBit _ hidx false _ _ _ _ _ _ _ _ hIOp hIIn hIOut haTy hbTy).1
          (g.nodes[_]'hjSz) _ _ _ rfl (findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut) hJOp hJIn hOrigTy
      exact hLHS _ _ hH m k n _ _ _ _ _ _ hmGt1 hkLe128 (hOrigSh.trans (by rw [hOrigASh]))
        (by rw [hbSh, hbTySh]; cases ‹Bool› <;> rfl) houtSh hTr hMm)
    (fun hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut _ haSh hOrigSh _ hTr hMm => by
      obtain ⟨rfl, hH, m, k, n, hkGt1, hnLe128, haTySh, hOrigBSh, _, houtSh⟩ :=
        (hBit _ hidx _ false _ _ _ _ _ _ _ hIOp hIIn hIOut haTy hbTy).2
          (g.nodes[_]'hjSz) _ _ _ rfl (findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut) hJOp hJIn hOrigTy
      exact hRHS _ _ hH m k n _ _ _ _ _ _ hkGt1 hnLe128 (by rw [haSh, haTySh]; cases ‹Bool› <;> rfl)
        (hOrigSh.trans (by rw [hOrigBSh])) houtSh hTr hMm)

private theorem fuseMatmulTransposeLoop_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hStep : ∀ g g', WellFormed g → GraphBitExactMatmul4D g →
      fuseMatmulTransposeStep g = .ok (some g') → SemRefines sem g g')
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) : SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseMatmulTransposeStep fuseMatmulTransposeLoop
    (fun _ _ => rfl) fuseMatmulTransposeLoop_succ
    (fun g => WellFormed g ∧ GraphBitExactMatmul4D g) (fun _ _ => True) (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ hP hs => ⟨fuseMatmulTransposeStep_wf hP.1 hs, fuseMatmulTransposeStep_preserves_bitExactMatmul4D hP.1 hP.2 hs⟩)
    (fun _ _ _ _ _ => trivial)
    (fun _ g0 g1 hP _ hs => hStep g0 g1 hP.1 hP.2 hs) fuel g g' acc cnt ⟨hwf, hBit⟩ trivial h).2

theorem fuseMatmulTranspose4D_bitExact_coreFp16Sem : S_fuseMatmulTranspose4D_bitExact_coreFp16Sem :=
  fun g g' cnt hwf hBit h =>
    fuseMatmulTransposeLoop_bitExact_of_laws coreFp16Sem
      (fun _ _ hwf0 hBit0 hs => fuseMatmulTransposeStep_bitExact_of_laws coreFp16Sem
        (fun trB sb hh m k n origA aT b _ _ outTy hm hk hO hB hOut hTr hMm =>
          matmulTranspose4D_bitExact_coreFp16Sem.2 trB sb hh m k n origA aT b outTy hm hk hO hB hOut hTr ▸ hMm)
        (fun trA sb hh m k n a origB bT _ _ outTy hk hn hA hO hOut hTr hMm =>
          matmulTranspose4D_bitExact_coreFp16Sem.1 trA sb hh m k n a origB bT outTy hk hn hA hO hOut hTr ▸ hMm)
        hwf0 hBit0 hs)
      _ g g' 0 cnt hwf hBit h

-- ============================================================================
-- 7b. Quantized/Palettized Bit-Exact Fusion (`coreFp16QuantSem`) & E2E Theorem
-- ============================================================================

private def isFp16Scalar : CoreQuantScalar → Bool
  | .fp16 _ => true
  | _ => false

private theorem eq_liftFp16Tensor_of_all_fp16 {t : TensorVal CoreQuantScalar}
    (h : ∀ i, isFp16Scalar (t.data i) = true) :
    ∃ tF : TensorVal UInt16, t = liftFp16Tensor tF := by
  refine ⟨{ shape := t.shape, data := fun i => match t.data i with | .fp16 u => u | _ => 0x0000 }, ?_⟩
  cases t with | mk sh d =>
  unfold liftFp16Tensor; congr 1; funext i
  specialize h i; dsimp only at h ⊢; cases hd : d i <;> rw [hd] at h <;> first | rfl | cases h

private theorem findProducerNode?_of_nodup {Op : Type} {nds : List (IRNode Op)} {nd : IRNode Op} {v : ValueId}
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

private theorem bindOutputs_mem_or_prev {α : Type} {envP : Env α} {ps : List (ValueId × TensorType)}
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

private theorem shapesMatch_len {α : Type} {ps : List (ValueId × TensorType)} {vs : List (TensorVal α)}
    (h : shapesMatch ps vs = true) : ps.length = vs.length := by
  induction ps generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => cases h
  | cons _ ps ih =>
    cases vs with
    | nil => cases h
    | cons _ vs => unfold shapesMatch at h; simp only [Bool.and_eq_true] at h; exact congrArg Nat.succ (ih h.2)

private theorem lookupAll_forall_mem {α : Type} {P : TensorVal α → Prop} {env : Env α}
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

private theorem exists_map_liftFp16 :
    ∀ {ts : List (TensorVal CoreQuantScalar)},
      (∀ t ∈ ts, ∃ tF, t = liftFp16Tensor tF) → ∃ tsF : List (TensorVal UInt16), ts = tsF.map liftFp16Tensor
  | [], _ => ⟨[], rfl⟩
  | t :: rest, h => by
    obtain ⟨tF, rfl⟩ := h t (List.mem_cons_self ..)
    obtain ⟨restF, rfl⟩ := exists_map_liftFp16 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨tF :: restF, rfl⟩

private theorem evalNodes_take_succ_elim {Op α : Type} (sem : OpSemantics Op α)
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

private theorem mem_allDefinedIdsBefore_prev {Op : Type} {g : SSAGraph Op} {k : Nat}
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

private theorem findProducerNode?_at_k {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k : Nat} (hkLt : k < g.nodes.size) {v : ValueId}
    (hIsOut : v ∈ (g.nodes[k]'hkLt).outputs.toList.map Prod.fst) :
    findProducerNode? g.nodes.toList v = some (g.nodes[k]'hkLt) :=
  findProducerNode?_of_nodup (List.nodup_append.mp hwf.uniqueIds).2.1
    (List.getElem_mem (l := g.nodes.toList) (by rw [Array.length_toList]; exact hkLt)) hIsOut

private theorem coreFp16Quant_fallback_fp16 {op : CoreOp} {ins outs : List (TensorVal CoreQuantScalar)}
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

private theorem coreFp16Quant_unary_fp16 {op : CoreOp} {ins outs : List (TensorVal CoreQuantScalar)}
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

private theorem evalCoreConvQuantVal_all_fp16 {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat}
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

private theorem evalNodes_nonQuantCarrier_fp16 {g : SSAGraph CoreOp} (hwf : WellFormed g) (env : Env UInt16) :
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

private theorem evalNeConvQuantTensor_act_and_valid {inD outD : Vane.Pe.TensorDims} {kh kw pt pl : Nat}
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

private theorem evalCoreConvQuantOutTensor_act_and_valid {kh kw pt pl : Nat} {inD outD : Vane.Pe.TensorDims}
    {act : ConvActDesc} {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar}
    {bWords? : Option (Array UInt16)} {outT : Tensor UInt16 outD}
    (h : evalCoreConvQuantOutTensor? kh kw pt pl .none inD outD tx w bWords? = some outT)
    (hSup : ∀ (hPos : 0 < shapeProd w.shape),
      match w.data ⟨0, hPos⟩ with
      | .deqPal _ _ _ => act.quantSupported true = true
      | .deqInt _ _ _ _ _ _ => act.quantSupported false = true
      | _ => True) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      some (fun ch r col => act.eval (outT ch r col)) ∧
    (∀ ch r col, neNorm (outT ch r col) = outT ch r col) := by
  unfold evalCoreConvQuantOutTensor? at h ⊢; dsimp only at h ⊢
  obtain ⟨hFin, h⟩ := option_ite_none_some h
  rw [hFin]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hPos, h⟩ := option_dite_some h
  simp only [hPos, ↓reduceDIte]
  have hSup0 := hSup hPos
  generalize w.data ⟨0, hPos⟩ = s0 at h hSup0 ⊢
  cases s0 with
  | deqPal _ _ _ =>
    obtain ⟨hPal, h⟩ := option_ite_none_some h
    simp only [Bool.or_eq_false_iff] at hPal
    simp only [hPal.1, hSup0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun _ _ _ => Fp16Helpers.neNorm_q15ToFp16 _⟩
  | deqInt _ _ _ _ _ _ =>
    obtain ⟨hMeta, h⟩ := option_ite_none_some h
    simp only [Bool.or_eq_false_iff] at hMeta
    simp only [hMeta.1, hSup0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact evalNeConvQuantTensor_act_and_valid h
  | fp16 _ | quantPal _ _ _ | quantInt _ _ _ _ _ _ => exact (none_ne_some h).elim

private theorem quantSupported_of_quantFormatSupportsLut {lspec : LutSpec}
    {actDesc : ConvActDesc} {isPal : Bool}
    (hExt : extractConvAct? (.lut lspec) = some actDesc)
    (hSup : Vane.Quant.quantFormatSupportsLut (if isPal then .pal 4 else .int8) lspec = true) :
    actDesc.quantSupported isPal = true := by
  dsimp only [extractConvAct?] at hExt
  cases hNe : extractNeActOp? (.lut lspec) with
  | none => rw [hNe] at hExt; cases hExt
  | some actOp =>
    obtain ⟨_, _, hGen⟩ := extractNeActOp?_lut_elim hNe
    cases hOp : actOp with
    | copy | relu => rw [hNe, hOp] at hExt; cases hExt
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
      simp only [hNe, hOp, Option.some.injEq] at hExt; subst hExt
      cases isPal <;> rfl
    | generalLut tbl preSc sh? =>
      simp only [hNe, hOp, Option.some.injEq] at hExt; subst hExt
      obtain ⟨lp, hB, rfl, rfl⟩ := hGen tbl preSc sh? hOp
      unfold Vane.Quant.quantFormatSupportsLut at hSup; rw [hB] at hSup; dsimp only at hSup
      cases hSh : lp.inputShiftBits with
      | some _ => rw [hSh] at hSup; cases hSup
      | none =>
        cases isPal with
        | true => rfl
        | false =>
          simp only [hSh, Option.isNone_none, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            Vane.Quant.QuantFormat.isPalette, Bool.false_or, beq_iff_eq] at hSup
          simp only [ConvActDesc.quantSupported, NeActOpDesc.inputShift?, NeActOpDesc.preScale,
            Option.isNone_none, hSup, Vane.Float16.f16PosOne, beq_self_eq_true, Bool.or_true, Bool.and_self]

private theorem map_liftFp16_notDeqInt {o : Option (List (TensorVal UInt16))}
    {outs : List (TensorVal CoreQuantScalar)}
    (h : o.map (·.map liftFp16Tensor) = some outs)
    {qv : TensorVal CoreQuantScalar} (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; trivial

private theorem coreFp16QuantEvalCompute_constQuant_notDeqInt
    (q : Vane.Quant.QuantWeightSpec) (ins : List (TensorVal CoreQuantScalar))
    (outTys : List TensorType) (outs : List (TensorVal CoreQuantScalar))
    (h : coreFp16QuantEvalCompute (.const (.quant q)) ins outTys = some outs)
    (qv : TensorVal CoreQuantScalar) (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  unfold coreFp16QuantEvalCompute at h
  rcases ins with _ | ⟨x, xs⟩
  · rcases outTys with _ | ⟨outTy, _ | _⟩
    · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
    · dsimp only at h
      obtain ⟨_, h⟩ := option_ite_none_some h
      generalize outTy.shape.toList = sh at h
      rcases sh with _ | ⟨cout, _ | ⟨cin, _ | ⟨kh, _ | ⟨kw, _ | _⟩⟩⟩⟩ <;> try cases h
      dsimp only at h
      cases hW : extractQuantConvWeights? q cout cin (kh * kw) with
      | none => rw [hW] at h; cases h
      | some qW => rw [hW] at h; cases h; rcases List.mem_singleton.mp hm with rfl; cases qW <;> trivial
    · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
  · dsimp only at h; cases hu : unliftFp16Tensors? (x :: xs) with
    | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos

private theorem coreFp16QuantEvalCompute_deqPal_notDeqInt
    (fmt : Vane.Quant.QuantFormat) (ins : List (TensorVal CoreQuantScalar))
    (outTys : List TensorType) (outs : List (TensorVal CoreQuantScalar))
    (hPal : fmt.isPalette = true)
    (h : coreFp16QuantEvalCompute (.dequantize fmt) ins outTys = some outs)
    (qv : TensorVal CoreQuantScalar) (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  unfold coreFp16QuantEvalCompute at h
  rcases ins with _ | ⟨qVal, _ | ⟨x, xs⟩⟩
  · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
  · rcases outTys with _ | ⟨outTy, _ | _⟩
    · dsimp only at h; cases hu : unliftFp16Tensors? [qVal] with
      | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos
    · dsimp only at h; unfold evalCoreDeqVal at h
      obtain ⟨hCond, h⟩ := option_ite_none_some h
      have hFmt : isQuantTensorOfFormat fmt qVal = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hCond; exact hCond.2
      cases h; rcases List.mem_singleton.mp hm with rfl; dsimp only
      unfold isQuantTensorOfFormat at hFmt
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hFmt
      have h0 := hFmt.2 0 hPos; simp only [hPos, ↓reduceDIte] at h0
      cases hq0 : qVal.data ⟨0, hPos⟩ with
      | quantPal _ _ _ => trivial
      | quantInt _ _ _ _ _ _ =>
        rw [hq0] at h0
        cases fmt with
        | pal _ => simp only [Vane.Quant.QuantFormat.isInteger, Bool.false_and] at h0; cases h0
        | _ => cases hPal
      | fp16 _ | deqPal _ _ _ | deqInt _ _ _ _ _ _ => rw [hq0] at h0; cases h0
    · dsimp only at h; cases hu : unliftFp16Tensors? [qVal] with
      | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos
  · dsimp only at h; cases hu : unliftFp16Tensors? (qVal :: x :: xs) with
    | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos

private theorem evalNodes_directPalWeight_notDeqInt {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (env : Env UInt16) :
    ∀ (idx : Nat) (_hidx : idx ≤ g.nodes.size) (envIdx : Env CoreQuantScalar),
      evalNodes coreFp16QuantSem (liftFp16Env env) (g.nodes.toList.take idx) = some envIdx →
      ∀ (v : ValueId) (qv : TensorVal CoreQuantScalar),
        v ∈ g.allDefinedIdsBefore idx →
        envIdx v = some qv →
        isDirectPalWeightCore g v = true →
        ∀ (hPos : 0 < shapeProd qv.shape),
          match qv.data ⟨0, hPos⟩ with
          | .deqInt _ _ _ _ _ _ => False
          | _ => True := by
  intro idx
  induction idx with
  | zero =>
    intro _ envIdx hev v qv _ hEnv _ hPos
    simp only [List.take_zero, evalNodes, Option.some.injEq] at hev; subst hev
    unfold liftFp16Env at hEnv
    cases h0 : env v with
    | none => rw [h0] at hEnv; cases hEnv
    | some tF => simp only [h0, Option.map_some, Option.some.injEq] at hEnv; subst hEnv; trivial
  | succ k ih =>
    intro hkLe envNext hev v qv hvDef hEnv hPal hPos
    have hkLt : k < g.nodes.size := Nat.lt_of_succ_le hkLe
    obtain ⟨envPre, ins, outs, hevPre, _, hop, hSm, rfl⟩ := evalNodes_take_succ_elim coreFp16QuantSem hkLt hev
    rcases bindOutputs_mem_or_prev (shapesMatch_len hSm) hEnv with ⟨hNotOut, hPre⟩ | ⟨hIsOut, hMemOut⟩
    · exact ih (Nat.le_of_lt hkLt) envPre hevPre v qv
        (mem_allDefinedIdsBefore_prev hkLt hvDef hNotOut) hPre hPal hPos
    · unfold isDirectPalWeightCore at hPal; rw [findProducerNode?_at_k hwf hkLt hIsOut] at hPal; dsimp only at hPal
      cases hOp : (g.nodes[k]'hkLt).op with
      | const payload =>
        cases payload with
        | quant q => rw [hOp] at hop; exact coreFp16QuantEvalCompute_constQuant_notDeqInt q _ _ _ hop qv hMemOut hPos
        | f32 _ | fp16 _ => rw [hOp] at hPal; cases hPal
      | dequantize fmt =>
        simp only [hOp] at hPal; rw [hOp] at hop
        exact coreFp16QuantEvalCompute_deqPal_notDeqInt fmt _ _ _ hPal hop qv hMemOut hPos
      | _ => rw [hOp] at hPal; cases hPal

private theorem coreFp16Quant_lut_lift_elim {neAct : NeActSpec} {cF : TensorVal UInt16}
    {y : TensorVal CoreQuantScalar} {outTy : TensorType}
    (h : coreFp16QuantSem.evalOp (.lut neAct) [liftFp16Tensor cF] [outTy] = some [y]) :
    ∃ yF, y = liftFp16Tensor yF ∧ coreFp16EvalCompute (.lut neAct) [cF] [outTy] = some [yF] := by
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at h; dsimp only at h
  rw [show unliftFp16Tensors? [liftFp16Tensor cF] = some [cF] by simp only [unliftFp16Tensors?, unliftFp16Tensor_lift]] at h
  obtain ⟨ysF, hysF, hmap⟩ := Option.map_eq_some_iff.mp h
  rcases ysF with _ | ⟨yF, _ | _⟩
  · cases hmap
  · exact ⟨yF, (List.cons.inj hmap).1.symm, hysF⟩
  · cases hmap

private theorem evalCoreConvQuantVal_bitExact_act
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (xF16 : TensorVal UInt16) (w : TensorVal CoreQuantScalar)
    (b? : Option (TensorVal UInt16)) (c y : TensorVal CoreQuantScalar)
    (convOutTy actOutTy : TensorType)
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hTyEq : convOutTy = actOutTy)
    (hConv : evalCoreConvQuantVal kh kw sh sw pads groups .none xF16 w b? convOutTy = some [c])
    (hLut : coreFp16QuantSem.evalOp (.lut neAct) [c] [actOutTy] = some [y])
    (hSup : ∀ actDesc, extractConvAct? convAct = some actDesc →
      ∀ (hPos : 0 < shapeProd w.shape),
        match w.data ⟨0, hPos⟩ with
        | .deqPal _ _ _ => actDesc.quantSupported true = true
        | .deqInt _ _ _ _ _ _ => actDesc.quantSupported false = true
        | _ => True) :
    evalCoreConvQuantVal kh kw sh sw pads groups convAct xF16 w b? actOutTy = some [y] := by
  subst hTyEq; unfold evalCoreConvQuantVal at hConv ⊢
  obtain ⟨hPreF, hConv⟩ := option_ite_none_some hConv
  simp only [hPreF, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨inD, outD, act0, hIn, hOut, hAct0, hConv⟩ := evalCoreConvVal_match7_some hConv
  simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
  cases hGeom : checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
  | none => rw [hGeom] at hConv; cases hConv
  | some g3 =>
    rcases g3 with ⟨pt, pl, isDw⟩
    cases isDw with
    | true => rw [hGeom] at hConv; cases hConv
    | false =>
      rw [hGeom] at hConv; dsimp only at hConv
      obtain ⟨hShOk, hConv⟩ := option_ite_some_none hConv
      obtain ⟨outT, hOutT, hCEq⟩ := Option.map_eq_some_iff.mp hConv
      have hC : c = liftFp16Tensor (tensorToTensorValLogical convOutTy.shape.toList outD hOut outT) :=
        (List.cons.inj hCEq).1.symm
      subst hC
      obtain ⟨yF, rfl, hActF⟩ := coreFp16Quant_lut_lift_elim hLut
      have hdtF : (convOutTy.dtype != .fp16) = false := by
        simp only [Bool.or_eq_false_iff] at hPreF; exact hPreF.1.1.1.1.1
      obtain ⟨actOp, hActOp, hyF⟩ := coreFp16EvalCompute_lut_of_logical hdtF hOut outT hActF
      obtain ⟨actDesc, hExtC, _, hEvalEq⟩ := bitExact_convAct_desc_valid hAct hBit hActOp
      rw [evalCoreConvVal_match7_eq hIn hOut hExtC, hyF]
      simp only [hGeom, hShOk, ↓reduceIte]
      obtain ⟨hActOut, hValidOut⟩ := evalCoreConvQuantOutTensor_act_and_valid hOutT (hSup actDesc hExtC)
      rw [hActOut]
      simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
      congr 2; funext ch r col
      exact hEvalEq (outT ch r col) (hValidOut ch r col)

private theorem list_set_eq_take_cons_drop {α : Type}
    (xs : List α) (idx : Nat) (v : α) (h : idx < xs.length) :
    xs.set idx v = xs.take idx ++ [v] ++ xs.drop (idx + 1) := by
  induction xs generalizing idx with
  | nil => cases h
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ idx =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih idx (Nat.lt_of_succ_lt_succ h))

private theorem rewriteNodeInPlace_preservesSem_at {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (env : Env α)
    (hstep : ∀ (envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      evalNode sem envIdx { g.nodes[idx] with
        name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs } = some envAfter)
    (outs : List (TensorVal α))
    (hout : evalGraphOutputs sem g env = some outs) :
    evalGraphOutputs sem (rewriteNodeInPlace g idx newOp newInputs newName?) env = some outs := by
  let newNd : IRNode Op := { g.nodes[idx] with name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs }
  have hEq : rewriteNodeInPlace g idx newOp newInputs newName? =
      { g with nodes := (g.nodes.toList.take idx ++ [] ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } := by
    unfold rewriteNodeInPlace; congr 1
    apply Array.toList_inj.mp
    rw [List.toList_toArray, List.append_nil]
    unfold Array.modify
    simp only [Array.modifyM, Id.run, pure, hidx, ↓reduceDIte]
    exact list_set_eq_take_cons_drop g.nodes.toList idx newNd hidx
  rw [hEq]
  exact insertBeforeAndRewrite_preservesSem_at sem hwf hidx [] newNd env
    (fun envIdx envAfter hIn hevPre hevI => ⟨envIdx, envAfter, rfl, hstep envIdx envAfter hIn hevPre hevI, fun _ _ => rfl⟩)
    outs hout

private theorem lookupAll_get1 {α : Type} {env : Env α} {ids : List ValueId} {x w : TensorVal α} {rest : List (TensorVal α)}
    (h : lookupAll env ids = some (x :: w :: rest)) :
    ∃ wId, ids[1]? = some wId ∧ env wId = some w := by
  rcases ids with _ | ⟨_, _ | ⟨wId, _⟩⟩
  · cases h
  · obtain ⟨_, _, hEq⟩ := lookupAll_one_elim h; cases hEq
  · obtain ⟨_, _, _, h1, hEq1⟩ := lookupAll_cons_elim h
    obtain ⟨_, _, hw, _, hEq2⟩ := lookupAll_cons_elim h1
    subst hEq2; injection hEq1 with _ htl; injection htl with hwEq; subst hwEq
    exact ⟨wId, rfl, hw⟩

theorem convAct_rewriteInPlace_bitExact_quant_sem {g : SSAGraph CoreOp}
    (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {j : Nat} (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {neAct : NeActSpec} {convAct : ConvActivation} {inId actOutId : ValueId} {actOutTy : TensorType}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool}
    (hIOp : (g.nodes[idx]'hidx).op = .lut neAct)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = [inId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)])
    (hna : neActToConvAct neAct = some convAct)
    (hBitAct : isBitExactConvAct neAct = true)
    (hJOp : (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none)
    (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(inId, actOutTy)])
    (hLegal : isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem
        (rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct)
          (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name))
        (liftFp16Env env) = some qOuts := by
  intro env qOuts hqOuts
  refine rewriteNodeInPlace_preservesSem_at coreFp16QuantSem hwf hidx (.conv kh kw sh sw pads groups hasBias convAct)
    (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) (liftFp16Env env) (fun envIdx envAfter _ hevPre hevI => ?_) qOuts hqOuts
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_take_node_at_j coreFp16QuantSem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨lutIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; rw [← hluI] at hopI
  have hWQuantSup : ∀ (w : TensorVal CoreQuantScalar) (wId : ValueId),
      (g.nodes[j]'hjSz).inputs[1]? = some wId → envIdx wId = some w → unliftFp16Tensor? w = none →
      ∀ actDesc, extractConvAct? convAct = some actDesc → ∀ (hPos : 0 < shapeProd w.shape),
        match w.data ⟨0, hPos⟩ with | .deqPal _ _ _ => actDesc.quantSupported true = true | .deqInt _ _ _ _ _ _ => actDesc.quantSupported false = true | _ => True := by
    intro w wId hwId hEnvW hwNone actDesc hExtA hPos
    have hwDefIdx : wId ∈ g.allDefinedIdsBefore idx := by
      simp only [Array.getElem?_eq_some_iff] at hwId
      exact defBeforeUse_of_lt hwf hjLt hjSz (hwId.2 ▸ List.getElem_mem (l := (g.nodes[j]'hjSz).inputs.toList) (by rw [Array.length_toList]; exact hwId.1))
    unfold isConvActQuantLegalCore at hLegal
    cases hIsQ : isConvQuantWeightCore g (g.nodes[j]'hjSz) with
    | false =>
      unfold isConvQuantWeightCore at hIsQ; rw [hwId] at hIsQ
      obtain ⟨wF, hwLift⟩ := evalNodes_nonQuantCarrier_fp16 hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w (g.nodes.size + 1) (Nat.succ_le_succ (Nat.le_of_lt hidx)) hwDefIdx hEnvW hIsQ
      rw [hwLift, unliftFp16Tensor_lift] at hwNone; cases hwNone
    | true =>
      simp only [hIsQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLegal
      cases convAct with
      | none | relu => cases hExtA; cases w.data ⟨0, hPos⟩ <;> trivial
      | lut lspec =>
        simp only [hwId] at hLegal
        cases hPal : isDirectPalWeightCore g wId with
        | true =>
          simp only [hPal, ↓reduceIte] at hLegal
          have hNotInt := evalNodes_directPalWeight_notDeqInt hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w hwDefIdx hEnvW hPal hPos
          cases hw0 : w.data ⟨0, hPos⟩ with
          | deqPal _ _ _ => exact quantSupported_of_quantFormatSupportsLut (isPal := true) hExtA hLegal
          | deqInt _ _ _ _ _ _ => rw [hw0] at hNotInt; exact False.elim hNotInt
          | _ => trivial
        | false =>
          simp only [hPal, Bool.false_eq_true, ↓reduceIte] at hLegal
          have hSupF := quantSupported_of_quantFormatSupportsLut (isPal := false) hExtA hLegal
          have hSupT : actDesc.quantSupported true = true := by cases actDesc with | none | relu => rfl | lut _ => simp only [ConvActDesc.quantSupported, Bool.and_eq_true] at hSupF ⊢; exact ⟨hSupF.1, rfl⟩
          cases w.data ⟨0, hPos⟩ <;> first | exact hSupT | exact hSupF | trivial
  have hDisp : ∀ (xF : TensorVal UInt16) (w : TensorVal CoreQuantScalar) (bF? : Option (TensorVal UInt16))
      (hW : ∃ wId, (g.nodes[j]'hjSz).inputs[1]? = some wId ∧ envIdx wId = some w),
      (match unliftFp16Tensor? w with | some wF => (evalCoreConvVal kh kw sh sw pads groups .none xF wF bF? actOutTy).map (·.map liftFp16Tensor) | none => evalCoreConvQuantVal kh kw sh sw pads groups .none xF w bF? actOutTy) = some [c] →
      (match unliftFp16Tensor? w with | some wF => (evalCoreConvVal kh kw sh sw pads groups convAct xF wF bF? actOutTy).map (·.map liftFp16Tensor) | none => evalCoreConvQuantVal kh kw sh sw pads groups convAct xF w bF? actOutTy) = some [y] := by
    intro xF w bF? ⟨wId, hwId, hEnvW⟩ hD
    cases hw : unliftFp16Tensor? w with
    | some wF =>
      simp only [hw] at hD ⊢; obtain ⟨csF, hcsF, hmap⟩ := Option.map_eq_some_iff.mp hD
      rcases csF with _ | ⟨cF, _ | _⟩
      · cases hmap
      · obtain ⟨yF, rfl, hActF⟩ := coreFp16Quant_lut_lift_elim ((List.cons.inj hmap).1.symm ▸ hopI)
        exact congrArg (Option.map (List.map liftFp16Tensor)) (evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct xF wF bF? cF yF actOutTy hna hBitAct hcsF hActF)
      · cases hmap
    | none =>
      simp only [hw] at hD ⊢
      exact evalCoreConvQuantVal_bitExact_act kh kw sh sw pads groups neAct convAct xF w bF? c y actOutTy actOutTy hna hBitAct rfl hD hopI (hWQuantSup w wId hwId hEnvW hw)
  rw [hAfterEq]; refine evalNode_singleOut_intro hIOut hluJ ?_ hsmI
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hopJ ⊢; dsimp only at hopJ ⊢
  rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> try cases hopJ
  · dsimp only at hopJ ⊢; cases hasBias with | true => simp only [↓reduceIte] at hopJ; cases hopJ | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
    cases hx : unliftFp16Tensor? x with | none => rw [hx] at hopJ; cases hopJ | some xF =>
    simp only [hx] at hopJ ⊢; obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
    exact hDisp xF w none ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ
  · dsimp only at hopJ ⊢; cases hasBias with | false => simp only [Bool.not_false, ↓reduceIte] at hopJ; cases hopJ | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
    cases hx : unliftFp16Tensor? x with | none => rw [hx] at hopJ; cases hopJ | some xF =>
    cases hb : unliftFp16Tensor? b with | none => rw [hx, hb] at hopJ; cases hopJ | some bF =>
    simp only [hx, hb] at hopJ ⊢; obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
    exact hDisp xF w (some bF) ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ

private theorem ruleFuseConvAct_bitExact_quant_sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g) (happ : ruleFuseConvAct.apply g = some g') :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem g' (liftFp16Env env) = some qOuts := by
  obtain ⟨idx, hidx, j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
    kh, kw, sh, sw, pads, groups, hasBias, hIOp, hIIn, hIOut, hna, _, hfp, hJOp, hJOut, hLegal, hgEq⟩ := ruleFuseConvAct_elim happ
  rw [hgEq]
  have hBitAct : isBitExactConvAct neAct = true :=
    hBit idx hidx neAct inId (g.nodes[j]'hjSz) kh kw sh sw pads groups hasBias hIOp hIIn (by rw [hna]; exact Option.some_ne_none _) hfp hJOp
  exact convAct_rewriteInPlace_bitExact_quant_sem hwf hidx hjLt hjSz hIOp hIIn hIOut hna hBitAct hJOp hJOut hLegal

theorem fuseConvActCore_bitExact_coreFp16QuantSem (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem (fuseConvActCore g).1 (liftFp16Env env) = some qOuts := by
  rw [fuseConvActCore_fst_eq]
  obtain ⟨⟨hwf1, _⟩, hsem1⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactConvActs g)
    (fun g1 g2 => ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g1 (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem g2 (liftFp16Env env) = some qOuts)
    (fun _ _ _ h => h) (fun _ _ _ h1 h2 env outs hout => h2 env outs (h1 env outs hout))
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExact hP.1 hP.2 happ⟩)
    (fun _ _ hP happ => ruleFuseConvAct_bitExact_quant_sem hP.1 hP.2 happ)
    (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact fun env outs hout => evalGraph_dce coreFp16QuantSem _ hwf1 (liftFp16Env env) outs (hsem1 env outs hout)

private theorem unflatten3D_flatIdx4D {h r c : Nat} (hr : 0 < r) (hc : 0 < c) {i : Nat}
    (hi : i < h * (r * c)) :
    ∃ (bi : Fin h) (ri : Fin r) (ci : Fin c), flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val = i := by
  have hrcPos : 0 < r * c := Nat.mul_pos hr hc
  refine ⟨⟨i / (r * c), (Nat.div_lt_iff_lt_mul hrcPos).mpr hi⟩,
    ⟨(i % (r * c)) / c, (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mod_lt _ hrcPos)⟩,
    ⟨(i % (r * c)) % c, Nat.mod_lt _ hc⟩, ?_⟩
  dsimp only [flatIdx4D]
  have h1 : (i % (r * c)) / c * c + (i % (r * c)) % c = i % (r * c) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have h2 : i / (r * c) * (r * c) + i % (r * c) = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [Nat.add_assoc, h1, h2]

private theorem evalTranspose_0132_unlift {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal CoreQuantScalar} {tTF : TensorVal UInt16}
    (hSh : orig.shape = [1, h, r, c])
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT)
    (hUnl : unliftFp16Tensor? tT = some tTF) :
    ∃ origF : TensorVal UInt16,
      orig = liftFp16Tensor origF ∧ evalTranspose #[0, 1, 3, 2] origF = some tTF := by
  have hTlift : tT = liftFp16Tensor tTF := liftFp16Tensor_of_unlift hUnl; subst hTlift
  obtain ⟨_, hData⟩ := evalTranspose_0132_data_poly hh hr hc hSh hTr
  have hOrigFp16 : ∀ i : Fin (shapeProd orig.shape), isFp16Scalar (orig.data i) = true := by
    intro i
    obtain ⟨bi, ri, ci, hIdxEq⟩ := unflatten3D_flatIdx4D (h := h) hr hc
      (Nat.lt_of_lt_of_eq i.isLt (by rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]))
    have hEq := hData bi ci ri
    rw [show (⟨flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val, _⟩ : Fin (shapeProd orig.shape)) = i from Fin.ext hIdxEq] at hEq
    rw [← hEq]; rfl
  obtain ⟨origF, rfl⟩ := eq_liftFp16Tensor_of_all_fp16 hOrigFp16
  rw [evalTranspose_lift] at hTr
  obtain ⟨tTF', hTrF, hEq⟩ := Option.map_eq_some_iff.mp hTr
  obtain rfl := some_eq_of_eq_some (unliftFp16Tensor_lift tTF') (hEq ▸ unliftFp16Tensor_lift tTF)
  exact ⟨origF, rfl, hTrF⟩

private theorem coreFp16Quant_matmul_transfer {trA1 trB1 trA2 trB2 : Bool} {scaleBits : UInt16}
    {a1 b1 a2 b2 y : TensorVal CoreQuantScalar} {outTy : TensorType}
    (hMm : coreFp16QuantSem.evalOp (.matmul trA1 trB1 scaleBits) [a1, b1] [outTy] = some [y])
    (hBody : ∀ aF1 bF1, unliftFp16Tensor? a1 = some aF1 → unliftFp16Tensor? b1 = some bF1 →
      ∃ aF2 bF2, a2 = liftFp16Tensor aF2 ∧ b2 = liftFp16Tensor bF2 ∧
        coreFp16Sem.evalOp (.matmul trA1 trB1 scaleBits) [aF1, bF1] [outTy] =
        coreFp16Sem.evalOp (.matmul trA2 trB2 scaleBits) [aF2, bF2] [outTy]) :
    coreFp16QuantSem.evalOp (.matmul trA2 trB2 scaleBits) [a2, b2] [outTy] = some [y] := by
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hMm ⊢; dsimp only at hMm ⊢
  cases huA : unliftFp16Tensor? a1 with
  | none => simp only [unliftFp16Tensors?, huA] at hMm; cases hMm
  | some aF1 =>
    cases huB : unliftFp16Tensor? b1 with
    | none => simp only [unliftFp16Tensors?, huA, huB] at hMm; cases hMm
    | some bF1 =>
      simp only [unliftFp16Tensors?, huA, huB] at hMm
      obtain ⟨aF2, bF2, rfl, rfl, hEq⟩ := hBody aF1 bF1 huA huB
      simp only [unliftFp16Tensors?, unliftFp16Tensor_lift]
      exact (congrArg (Option.map (List.map liftFp16Tensor)) hEq).symm.trans hMm

theorem fuseMatmulTransposeLoop_bitExact_coreFp16QuantSem (fuel : Nat) (g g' : SSAGraph CoreOp)
    (acc cnt : Nat) (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines coreFp16QuantSem g g' := by
  have hTrRawElim : ∀ {orig tT : TensorVal CoreQuantScalar} {ty : TensorType},
      coreFp16QuantSem.evalOp (.transpose #[0, 1, 3, 2]) [orig] [ty] = some [tT] →
      evalTranspose #[0, 1, 3, 2] orig = some tT := by
    intro orig tT ty hOp
    unfold coreFp16QuantSem mkCoreSemantics at hOp; dsimp only at hOp
    obtain ⟨t1, h1, hEq⟩ := Option.map_eq_some_iff.mp hOp; cases (List.cons.inj hEq).1; exact h1
  refine fuseMatmulTransposeLoop_bitExact_of_laws coreFp16QuantSem (fun _ _ hwf0 hBit0 hs =>
    fuseMatmulTransposeStep_bitExact_of_laws coreFp16QuantSem ?_ ?_ hwf0 hBit0 hs) fuel g g' acc cnt hwf hBit h
  · intro trB scaleBits hH m k n origA aT bVal y _ outTy hmGt1 hkLe128 hOrigShVal hbShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hkP, hmP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    refine coreFp16Quant_matmul_transfer hMm fun aTF bF huA huB => ?_
    obtain ⟨origAF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hkP hmP hOrigShVal hTrRaw huA
    exact ⟨origAF, bF, hOrigLift, liftFp16Tensor_of_unlift huB,
      matmulTranspose4D_bitExact_coreFp16Sem.2 trB scaleBits hH m k n origAF aTF bF outTy hmGt1 hkLe128
        (by rwa [hOrigLift] at hOrigShVal) (by rwa [liftFp16Tensor_of_unlift huB] at hbShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩
  · intro trA scaleBits hH m k n aVal origB bT y _ outTy hkGt1 hnLe128 haShVal hOrigShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hnP, hkP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    refine coreFp16Quant_matmul_transfer hMm fun aF bTF huA huB => ?_
    obtain ⟨origBF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hnP hkP hOrigShVal hTrRaw huB
    exact ⟨aF, origBF, liftFp16Tensor_of_unlift huA, hOrigLift,
      matmulTranspose4D_bitExact_coreFp16Sem.1 trA scaleBits hH m k n aF origBF bTF outTy hkGt1 hnLe128
        (by rwa [liftFp16Tensor_of_unlift huA] at haShVal) (by rwa [hOrigLift] at hOrigShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩

theorem e2e_strict_verified_fused_concurrent_sound : S_e2e_strict_verified_fused_concurrent := by
  intro g0 g1 mmTrCnt fuel opts stripMode allowW aneProg aneOut cm
    hwf0 hBitConv0 hBitMm0 gConv hMmTr g2 hLower hComp
  have hwfConv : WellFormed gConv := wellFormed_fuseConvActCore g0 hwf0
  have hsemConv := fuseConvActCore_bitExact_coreFp16QuantSem g0 hwf0 hBitConv0
  have hBitMmConv : GraphBitExactMatmul4D gConv :=
    fuseConvActCore_preserves_bitExactMatmul4D g0 hwf0 hBitMm0
  have hwf1 : WellFormed g1 := fuseMatmulTransposeLoop_wf _ gConv g1 0 mmTrCnt hwfConv hMmTr
  have hsem1 : SemRefines coreFp16QuantSem gConv g1 :=
    fuseMatmulTransposeLoop_bitExact_coreFp16QuantSem _ gConv g1 0 mmTrCnt hwfConv hBitMmConv hMmTr
  obtain ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, hEval1⟩ :=
    e2e_strict_verified_concurrent_sound g1 fuel opts stripMode allowW
      aneProg aneOut cm hwf1 hLower hComp
  refine ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, ?_⟩
  intro env ysCore hNonNaN hNeNorm hEval0
  have hEval1' : evalCoreFp16Outputs g1 env = some ysCore := by
    unfold evalCoreFp16Outputs at hEval0 ⊢
    cases hev0 : evalGraphOutputs coreFp16QuantSem g0 (liftFp16Env env) with
    | none => rw [hev0] at hEval0; cases hEval0
    | some qOuts =>
      simp only [hev0, Option.bind_some] at hEval0
      rw [hsem1 (liftFp16Env env) qOuts (hsemConv env qOuts hev0)]
      exact hEval0
  exact hEval1 env ysCore hNonNaN hNeNorm hEval1'

-- ============================================================================
-- 8. Concrete Kernel-Checked Firing Witnesses (`S_fusion_concrete_firing_witnesses`)
-- ============================================================================

private theorem float_eq_of_toBits {a b : Float} (h : a.toBits = b.toBits) : a = b := by
  cases a with | ofModel ma => cases b with | ofModel mb => cases ma; cases mb; dsimp only [Float.toBits] at h; subst h; rfl

private theorem float_sqrt_4 : Float.sqrt 4.0 = 2.0 := by
  apply float_eq_of_toBits
  dsimp only [Float.sqrt, Float.Model.sqrt, Float.Model.UnpackedFloat.sqrt, Float.Model.UnpackedFloat.sqrtCore]
  rw [show (4.0 : Float).toModel.unpack = Float.Model.UnpackedFloat.finite .positive 4503599627370496 (-50) (Nat.zero_lt_succ _) from rfl]
  dsimp only
  rw [show min ((-50 : Int).ediv 2) (Float.Model.Format.binary64.targetExponent ((Float.Model.totalExponent 4503599627370496 (-50) + 1).ediv 2)) = -51 from rfl,
      show (4503599627370496 <<< (-50 - 2 * (-51 : Int)).toNat) = 4503599627370496 * 4503599627370496 from rfl, nat_sqrt_mul_self]
  rfl

private theorem forIn_range_one {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:1] init f = (f 0 init >>= fun s => match s with | .done b => pure b | .yield b => pure b) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil]; rfl

private theorem computeFoldedScale_div2_concrete (nm : String) :
    computeFoldedScale nm 0x3c00 (f16ToFloat 0x4000) true = .ok (some 0x3800) := by
  unfold computeFoldedScale
  simp only [show f16ToFloat 0x4000 = 2.0 from float_eq_of_toBits rfl, show f16ToFloat 0x3c00 = 1.0 from float_eq_of_toBits rfl,
    Bool.true_and, show ((2.0 : Float) == 0.0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (1.0 : Float) / 2.0 = 0.5 from float_eq_of_toBits (by decide), show floatToF16CanonicalZero 0.5 = 0x3800 from rfl, pure, Except.pure]
  exact ite_eq_left_iff.mpr (fun h => absurd (of_decide_eq_true rfl) h)

private theorem computeBNAffineF64_concrete (ctx : String) :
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

private theorem foldBNAffineWeights_concrete :
    foldBNAffineWeights #[1.0] #[1.0] #[1.0] #[2.0] 1 = (#[1.0], #[3.0]) := by
  unfold foldBNAffineWeights
  simp only [Id.run, forIn_range_one, List.size_toArray, List.length_cons, List.length_nil, Nat.div_one, Nat.zero_mul, Nat.zero_add,
    show (#[1.0] : Array Float)[0]! = 1.0 from rfl, show (#[2.0] : Array Float)[0]! = 2.0 from rfl,
    show (1.0 : Float) * 1.0 = 1.0 from float_eq_of_toBits (by decide), show (1.0 : Float) + 2.0 = 3.0 from float_eq_of_toBits (by decide), bind, pure]
  rfl

private def nodupNatBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNatBool xs

private theorem nodup_of_nodupNatBool : ∀ {xs : List Nat}, nodupNatBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNatBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨(fun hm => by rw [List.elem_eq_true_of_mem hm] at h; cases h.1), nodup_of_nodupNatBool h.2⟩

private theorem wellFormed_of_checks {Op : Type} (g : SSAGraph Op)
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

private def witnessTy2 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
private def witnessTy1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
private def witnessWTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
private def witnessTy1f32 : TensorType := { shape := #[1], dtype := .f32 }

private def witnessMmDivGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, witnessTy2)] },
    { name := "div", op := .elemUnary (.scalarDiv 0x4000), inputs := #[2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private def witnessMmDivFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3800, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private theorem witness_matmulDiv_firing :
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

private def witnessConvBnGraph : SSAGraph HighOp := {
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

private def witnessConvBnFused : SSAGraph HighOp := {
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

private theorem witness_convBn_step1 : fuseConvBatchNormStep witnessConvBnGraph = .ok (some witnessConvBnFused) := by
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

private theorem witness_convBn_firing :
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

private def witnessConvReluGraph : SSAGraph CoreOp := {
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

private def witnessConvReluStep1 : SSAGraph CoreOp := {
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

private theorem witnessConvRelu_notQuant :
    isConvQuantWeightCore witnessConvReluGraph witnessConvReluGraph.nodes[1] = false := by
  unfold isConvQuantWeightCore
  rw [show witnessConvReluGraph.nodes[1].inputs[1]? = some 1 from rfl,
      show witnessConvReluGraph.nodes.size + 1 = 4 from rfl]
  unfold isQuantWeightCarrierCore; dsimp only
  rw [show findProducerNode? witnessConvReluGraph.nodes.toList 1 =
      some { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] } by
    unfold findProducerNode? witnessConvReluGraph; dsimp only; rw [← Array.any_toList]; rfl]

private theorem witnessConvRelu_rule1 :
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

private theorem witness_convRelu_firing :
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

private def witnessMmTr4DGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[1], outputs := #[(2, witnessTy2)] },
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private def witnessMmTr4DFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false true 0x3c00, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private theorem witness_matmulTr4D_firing :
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

-- ============================================================================
-- 9. Per-Node Bit-Exact Guarded `fuseMatmulTransposeBitExactLoop` Proofs
-- ============================================================================

private theorem matmulCheckTransposeBitExactSide_lhs_elim
    {g : SSAGraph CoreOp} {idx : Nat} {trA trB : Bool}
    {aTy bTy outTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy true inpId = some origInId) :
    trA = false ∧
    ∃ (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size) (trOutTy origTy : TensorType)
      (hH m k n : Nat),
      (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2] ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      g.valueType? origInId = some origTy ∧
      m > 1 ∧ k ≤ 128 ∧
      origTy.shape.toList = [1, hH, k, m] ∧
      bTy.shape.toList = (if trB then [1, hH, n, k] else [1, hH, k, n]) ∧
      outTy.shape = #[1, hH, m, n] := by
  unfold matmulCheckTransposeBitExactSide at h
  simp only [↓reduceIte] at h
  cases hCond0 : (trA || g.consumerCount inpId != 1) with
  | true => simp [hCond0] at h
  | false =>
    simp only [hCond0, Bool.false_eq_true, ↓reduceIte] at h
    have hTrAF : trA = false := (Bool.or_eq_false_iff.mp hCond0).1
    generalize hfp : findSoleProducerBefore g.nodes.toList idx inpId = otr at h
    rcases otr with _ | trNd
    · cases h
    · dsimp only at h
      obtain ⟨j, hjLt, hjSz, trOutTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some_idx hfp
      generalize hTrOp : trNd.op = op at h
      generalize hTrIn : trNd.inputs.toList = ins at h
      generalize hTrOut : trNd.outputs.toList = outs at h
      cases op <;> try cases h
      rename_i perm
      rcases ins with _ | ⟨origId', _ | _⟩ <;> try cases h
      rcases outs with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try cases h
      dsimp only at h
      cases hPerm : (perm == #[0, 1, 3, 2]) with
      | false => simp [hPerm] at h
      | true =>
        simp only [hPerm, ↓reduceIte] at h
        have hPermEq : perm = #[0, 1, 3, 2] := by simpa [beq_iff_eq] using hPerm
        subst hPermEq
        generalize hOrigTy : g.valueType? origId' = oTy at h
        rcases oTy with _ | origTy
        · cases h
        · dsimp only at h
          split at h
          · rename_i hO kO mO hA mA kA hB b2 b3 hY mY nY hOSh hASh hBSh hYSh
            cases hAll : (hO == hA && hB == hA && hY == hA && mO == mA && kO == kA && mY == mA &&
                (if trB then b2 == nY && b3 == kA else b2 == kA && b3 == nY) &&
                decide (mA > 1) && decide (kA ≤ 128)) with
            | false => simp [hAll] at h
            | true =>
              simp only [hAll, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAll
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hBMatch⟩, hmGt⟩, hkLe⟩ := hAll
              subst hO hB hY mO kO mY
              have hBList : bTy.shape.toList =
                  (if trB then [1, hA, nY, kA] else [1, hA, kA, nY]) := by
                cases trB <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hBMatch ⊢ <;>
                  obtain ⟨rfl, rfl⟩ := hBMatch <;> exact hBSh
              have hOutArr : outTy.shape = #[1, hA, mA, nY] := by
                cases outTy with
                | mk sh dt =>
                  cases sh with
                  | mk l =>
                    dsimp only at hYSh
                    subst hYSh; rfl
              exact ⟨hTrAF, j, hjLt, hjSz, trOutTy, origTy, hA, mA, kA, nY,
                hgetJ.symm ▸ hTrOp, hgetJ.symm ▸ hTrIn, hgetJ.symm ▸ hJOut0,
                hOrigTy, hmGt, hkLe, hOSh, hBList, hOutArr⟩
          · cases h

private theorem matmulCheckTransposeBitExactSide_rhs_elim
    {g : SSAGraph CoreOp} {idx : Nat} {trA trB : Bool}
    {aTy bTy outTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy false inpId = some origInId) :
    trB = false ∧
    ∃ (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size) (trOutTy origTy : TensorType)
      (hH m k n : Nat),
      (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2] ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      g.valueType? origInId = some origTy ∧
      k > 1 ∧ n ≤ 128 ∧
      aTy.shape.toList = (if trA then [1, hH, k, m] else [1, hH, m, k]) ∧
      origTy.shape.toList = [1, hH, n, k] ∧
      outTy.shape = #[1, hH, m, n] := by
  unfold matmulCheckTransposeBitExactSide at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases hCond0 : (trB || g.consumerCount inpId != 1) with
  | true => simp [hCond0] at h
  | false =>
    simp only [hCond0, Bool.false_eq_true, ↓reduceIte] at h
    have hTrBF : trB = false := (Bool.or_eq_false_iff.mp hCond0).1
    generalize hfp : findSoleProducerBefore g.nodes.toList idx inpId = otr at h
    rcases otr with _ | trNd
    · cases h
    · dsimp only at h
      obtain ⟨j, hjLt, hjSz, trOutTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some_idx hfp
      generalize hTrOp : trNd.op = op at h
      generalize hTrIn : trNd.inputs.toList = ins at h
      generalize hTrOut : trNd.outputs.toList = outs at h
      cases op <;> try cases h
      rename_i perm
      rcases ins with _ | ⟨origId', _ | _⟩ <;> try cases h
      rcases outs with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try cases h
      dsimp only at h
      cases hPerm : (perm == #[0, 1, 3, 2]) with
      | false => simp [hPerm] at h
      | true =>
        simp only [hPerm, ↓reduceIte] at h
        have hPermEq : perm = #[0, 1, 3, 2] := by simpa [beq_iff_eq] using hPerm
        subst hPermEq
        generalize hOrigTy : g.valueType? origId' = oTy at h
        rcases oTy with _ | origTy
        · cases h
        · dsimp only at h
          split at h
          · rename_i hA a2 a3 hO nO kO hB kB nB hY mY nY hASh hOSh hBSh hYSh
            cases hAll : (hA == hB && hO == hB && hY == hB && nO == nB && kO == kB && nY == nB &&
                (if trA then a2 == kB && a3 == mY else a2 == mY && a3 == kB) &&
                decide (kB > 1) && decide (nB ≤ 128)) with
            | false => simp [hAll] at h
            | true =>
              simp only [hAll, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAll
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hAMatch⟩, hkGt⟩, hnLe⟩ := hAll
              subst hA hO hY nO kO nY
              have hAList : aTy.shape.toList =
                  (if trA then [1, hB, kB, mY] else [1, hB, mY, kB]) := by
                cases trA <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hAMatch ⊢ <;>
                  obtain ⟨rfl, rfl⟩ := hAMatch <;> exact hASh
              have hOutArr : outTy.shape = #[1, hB, mY, nB] := by
                cases outTy with
                | mk sh dt =>
                  cases sh with
                  | mk l =>
                    dsimp only at hYSh
                    subst hYSh; rfl
              exact ⟨hTrBF, j, hjLt, hjSz, trOutTy, origTy, hB, mY, kB, nB,
                hgetJ.symm ▸ hTrOp, hgetJ.symm ▸ hTrIn, hgetJ.symm ▸ hJOut0,
                hOrigTy, hkGt, hnLe, hAList, hOSh, hOutArr⟩
          · cases h

private inductive FuseMatmulTrBitExactStepData (g g' : SSAGraph CoreOp) : Prop where
  | lhs (idx : Nat) (hidx : idx < g.nodes.size) (trB : Bool) (scaleBits : UInt16)
      (aId bId outId : ValueId) (outTy aTy bTy origTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (newA : ValueId)
      (hH m k n : Nat)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul false trB scaleBits)
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hOrigTy : g.valueType? newA = some origTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2])
      (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newA])
      (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)])
      (hmGt : m > 1) (hkLe : k ≤ 128)
      (hOrigSh : origTy.shape.toList = [1, hH, k, m])
      (hBSh : bTy.shape.toList = (if trB then [1, hH, n, k] else [1, hH, k, n]))
      (hOutSh : outTy.shape = #[1, hH, m, n])
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId])) :
      FuseMatmulTrBitExactStepData g g'
  | rhs (idx : Nat) (hidx : idx < g.nodes.size) (trA : Bool) (scaleBits : UInt16)
      (aId bId outId : ValueId) (outTy aTy bTy origTy : TensorType)
      (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size) (newB : ValueId)
      (hH m k n : Nat)
      (hIOp : (g.nodes[idx]'hidx).op = .matmul trA false scaleBits)
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [aId, bId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)])
      (haTy : g.valueType? aId = some aTy) (hbTy : g.valueType? bId = some bTy)
      (hOrigTy : g.valueType? newB = some origTy)
      (hJOp : (g.nodes[j]'hjSz).op = .transpose #[0, 1, 3, 2])
      (hJIn : (g.nodes[j]'hjSz).inputs.toList = [newB])
      (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)])
      (hkGt : k > 1) (hnLe : n ≤ 128)
      (hASh : aTy.shape.toList = (if trA then [1, hH, k, m] else [1, hH, m, k]))
      (hOrigSh : origTy.shape.toList = [1, hH, n, k])
      (hOutSh : outTy.shape = #[1, hH, m, n])
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB])) :
      FuseMatmulTrBitExactStepData g g'

private theorem fuseMatmulTransposeBitExactStep_elim {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : FuseMatmulTrBitExactStepData g g' := by
  unfold fuseMatmulTransposeBitExactStep at h
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some h
  generalize hIOp : (g.nodes[idx]'hidx').op = iOp at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = iIns at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = iOuts at hmatch
  cases iOp <;> try cases hmatch
  rename_i trA trB scaleBits
  rcases iIns with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hmatch
  rcases iOuts with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hmatch
  dsimp only at hmatch
  generalize haTy : g.valueType? aId = oa at hmatch
  generalize hbTy : g.valueType? bId = ob at hmatch
  rcases oa with _ | aTy; · cases hmatch
  rcases ob with _ | bTy; · cases hmatch
  dsimp only at hmatch
  cases hChkA : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy true aId with
  | some newA =>
    rw [hChkA] at hmatch; cases hmatch
    obtain ⟨rfl, j, hjLt, hjSz, trOutTy, origTy, hH, m, k, n,
      hJOp, hJIn, hJOut, hOrigTy, hmGt, hkLe, hOrigSh, hBSh, hOutSh⟩ :=
      matmulCheckTransposeBitExactSide_lhs_elim hChkA
    have hTyEq : trOutTy = aTy := valueType_eq_of_soleProducer hwf hjSz hJOut haTy
    subst hTyEq
    exact .lhs idx hidx' trB scaleBits aId bId outId outTy trOutTy bTy origTy j hjLt hjSz newA
      hH m k n hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hmGt hkLe hOrigSh hBSh hOutSh rfl
  | none =>
    rw [hChkA] at hmatch; dsimp only at hmatch
    cases hChkB : matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy false bId with
    | none => rw [hChkB] at hmatch; cases hmatch
    | some newB =>
      rw [hChkB] at hmatch; cases hmatch
      obtain ⟨rfl, j, hjLt, hjSz, trOutTy, origTy, hH, m, k, n,
        hJOp, hJIn, hJOut, hOrigTy, hkGt, hnLe, hASh, hOrigSh, hOutSh⟩ :=
        matmulCheckTransposeBitExactSide_rhs_elim hChkB
      have hTyEq : trOutTy = bTy := valueType_eq_of_soleProducer hwf hjSz hJOut hbTy
      subst hTyEq
      exact .rhs idx hidx' trA scaleBits aId bId outId outTy aTy trOutTy origTy j hjLt hjSz newB
        hH m k n hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hkGt hnLe hASh hOrigSh hOutSh rfl

theorem fuseMatmulTransposeBitExactStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : WellFormed g' := by
  cases fuseMatmulTransposeBitExactStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId _ _ _ _ _ j hjLt hjSz newA _ _ _ _ _ hIIn _ _ _ _ _ hJIn _ _ _ _ _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul true trB scaleBits) newA bId
      (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  | rhs idx hidx trA scaleBits aId bId _ _ _ _ _ j hjLt hjSz newB _ _ _ _ _ hIIn _ _ _ _ _ hJIn _ _ _ _ _ _ hgEq =>
    rw [hgEq]
    exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul trA true scaleBits) aId newB
      (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))

theorem fuseMatmulTransposeBitExactStep_inputs {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : g'.inputs = g.inputs := by
  cases fuseMatmulTransposeBitExactStep_elim hwf h with
  | lhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgEq =>
    rw [hgEq]; rfl
  | rhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgEq =>
    rw [hgEq]; rfl

theorem fuseMatmulTransposeBitExactLoop_wf (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat)
    (hwf : WellFormed g) : WellFormed (fuseMatmulTransposeBitExactLoop fuel g acc).1 := by
  induction fuel generalizing g acc with
  | zero => exact hwf
  | succ f ih =>
    unfold fuseMatmulTransposeBitExactLoop
    cases hs : fuseMatmulTransposeBitExactStep g with
    | none => exact hwf
    | some g' => exact ih g' (acc + 1) (fuseMatmulTransposeBitExactStep_wf hwf hs)

theorem fuseMatmulTransposeBitExactLoop_inputs (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat)
    (hwf : WellFormed g) : (fuseMatmulTransposeBitExactLoop fuel g acc).1.inputs = g.inputs := by
  induction fuel generalizing g acc with
  | zero => rfl
  | succ f ih =>
    unfold fuseMatmulTransposeBitExactLoop
    cases hs : fuseMatmulTransposeBitExactStep g with
    | none => rfl
    | some g' =>
      rw [ih g' (acc + 1) (fuseMatmulTransposeBitExactStep_wf hwf hs),
        fuseMatmulTransposeBitExactStep_inputs hwf hs]

theorem fuseMatmulTransposeBitExactStep_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hLHS : ∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat) (origA aT b y : TensorVal α) (aTy outTy : TensorType),
      m > 1 → k ≤ 128 → origA.shape = [1, h, k, m] →
      b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [aTy] = some [aT] →
      sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
      sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y])
    (hRHS : ∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat) (a origB bT y : TensorVal α) (bTy outTy : TensorType),
      k > 1 → n ≤ 128 → a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
      origB.shape = [1, h, n, k] → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [bTy] = some [bT] →
      sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
      sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeBitExactStep g = some g') : SemRefines sem g g' := by
  cases fuseMatmulTransposeBitExactStep_elim hwf h with
  | lhs idx hidx trB scaleBits aId bId outId outTy aTy bTy origTy j hjLt hjSz newA hH m k n
      hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hmGt hkLe hOrigSh hBSh hOutSh hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul true trB scaleBits) #[newA, bId] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ newA bId
        (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, aT, hluJ, hEnvA, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origA, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aT', bVal, hEnvA', hEnvB, rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvA hEnvA'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvOrig, hEnvB])
      (hLHS trB scaleBits hH m k n origA aT bVal y aTy outTy hmGt hkLe
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig).trans hOrigSh)
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB).trans hBSh)
        hOutSh hopJ hopI) hsmI
  | rhs idx hidx trA scaleBits aId bId outId outTy aTy bTy origTy j hjLt hjSz newB hH m k n
      hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hkGt hnLe hASh hOrigSh hOutSh hgEq =>
    rw [hgEq]
    have haDef := hwf.defBeforeUse idx hidx aId (hIIn.symm ▸ List.mem_cons_self ..)
    have hbDef := hwf.defBeforeUse idx hidx bId (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (hJIn.symm ▸ List.mem_cons_self ..)
    refine dce_rewriteNodeInPlace_sem sem hidx (.matmul trA true scaleBits) #[aId, newB] none
      (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz _ aId newB
        (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJIn.symm ▸ List.mem_cons_self ..)))
      fun env envIdx envAfter hInMatch hevPre hevI => ?_
    obtain ⟨_, bT, hluJ, hEnvB, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ; obtain ⟨origB, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
    obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI; obtain ⟨aVal, bT', hEnvA, hEnvB', rfl⟩ := lookupAll_two_elim hluI
    obtain rfl := some_eq_of_eq_some hEnvB hEnvB'
    exact evalNode_singleOut_intro hIOut (by simp only [lookupAll, hEnvA, hEnvOrig])
      (hRHS trA scaleBits hH m k n aVal origB bT y bTy outTy hkGt hnLe
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA).trans hASh)
        ((evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig).trans hOrigSh)
        hOutSh hopJ hopI) hsmI

theorem fuseMatmulTransposeBitExactLoop_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hLHS : ∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat) (origA aT b y : TensorVal α) (aTy outTy : TensorType),
      m > 1 → k ≤ 128 → origA.shape = [1, h, k, m] →
      b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [aTy] = some [aT] →
      sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
      sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y])
    (hRHS : ∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat) (a origB bT y : TensorVal α) (bTy outTy : TensorType),
      k > 1 → n ≤ 128 → a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
      origB.shape = [1, h, n, k] → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [bTy] = some [bT] →
      sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
      sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])
    (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) (hwf : WellFormed g) :
    SemRefines sem g (fuseMatmulTransposeBitExactLoop fuel g acc).1 := by
  induction fuel generalizing g acc with
  | zero => exact semRefines_refl sem g
  | succ f ih =>
    unfold fuseMatmulTransposeBitExactLoop
    cases hs : fuseMatmulTransposeBitExactStep g with
    | none => exact semRefines_refl sem g
    | some g' =>
      exact semRefines_trans sem
        (fuseMatmulTransposeBitExactStep_bitExact_of_laws sem hLHS hRHS hwf hs)
        (ih g' (acc + 1) (fuseMatmulTransposeBitExactStep_wf hwf hs))

theorem fuseMatmulTransposeBitExactLoop_bitExact_of_quant
    (sem : OpSemantics CoreOp CoreQuantScalar)
    (hTrRawElim : ∀ {orig tT : TensorVal CoreQuantScalar} {ty : TensorType},
      sem.evalOp (.transpose #[0, 1, 3, 2]) [orig] [ty] = some [tT] →
      evalTranspose #[0, 1, 3, 2] orig = some tT)
    (hMmEq : ∀ trA trB scaleBits a b outTy,
      sem.evalOp (.matmul trA trB scaleBits) [a, b] [outTy] =
      coreFp16QuantSem.evalOp (.matmul trA trB scaleBits) [a, b] [outTy])
    (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) (hwf : WellFormed g) :
    SemRefines sem g (fuseMatmulTransposeBitExactLoop fuel g acc).1 := by
  refine fuseMatmulTransposeBitExactLoop_bitExact_of_laws sem ?_ ?_ fuel g acc hwf
  · intro trB scaleBits hH m k n origA aT bVal y _ outTy hmGt1 hkLe128 hOrigShVal hbShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hkP, hmP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    rw [hMmEq] at hMm ⊢
    refine coreFp16Quant_matmul_transfer hMm fun aTF bF huA huB => ?_
    obtain ⟨origAF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hkP hmP hOrigShVal hTrRaw huA
    exact ⟨origAF, bF, hOrigLift, liftFp16Tensor_of_unlift huB,
      matmulTranspose4D_bitExact_coreFp16Sem.2 trB scaleBits hH m k n origAF aTF bF outTy hmGt1 hkLe128
        (by rwa [hOrigLift] at hOrigShVal) (by rwa [liftFp16Tensor_of_unlift huB] at hbShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩
  · intro trA scaleBits hH m k n aVal origB bT y _ outTy hkGt1 hnLe128 haShVal hOrigShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hnP, hkP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    rw [hMmEq] at hMm ⊢
    refine coreFp16Quant_matmul_transfer hMm fun aF bTF huA huB => ?_
    obtain ⟨origBF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hnP hkP hOrigShVal hTrRaw huB
    exact ⟨aF, origBF, liftFp16Tensor_of_unlift huA, hOrigLift,
      matmulTranspose4D_bitExact_coreFp16Sem.1 trA scaleBits hH m k n aF origBF bTF outTy hkGt1 hnLe128
        (by rwa [liftFp16Tensor_of_unlift huA] at haShVal) (by rwa [hOrigLift] at hOrigShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩

theorem fuseMatmulTransposeBitExactLoop_bitExact_coreFp16QuantSem
    (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) (hwf : WellFormed g) :
    SemRefines coreFp16QuantSem g (fuseMatmulTransposeBitExactLoop fuel g acc).1 :=
  fuseMatmulTransposeBitExactLoop_bitExact_of_quant coreFp16QuantSem
    (fun hOp => by
      unfold coreFp16QuantSem mkCoreSemantics at hOp; dsimp only at hOp
      obtain ⟨t1, h1, hEq⟩ := Option.map_eq_some_iff.mp hOp
      cases (List.cons.inj hEq).1; exact h1)
    (fun _ _ _ _ _ _ => rfl) fuel g acc hwf

end Vane.Proofs
