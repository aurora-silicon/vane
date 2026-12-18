module

public import Vane.Proofs.CoreToHwx.ConstBinary
import all Vane.Pool
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.ProofHelpers

public section

/-!
# CoreIR Extraction Soundness (`extractCoreDagNode_step`, `evalCoreNodes_satisfies`)

Proves that extracting `DagAneNode`s from a CoreIR `SSAGraph` preserves exact fp16 semantics
under `coreFp16Sem`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Guard, Option, Shape, and Index Helpers
-- ============================================================================

private theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a with | true => rfl | false => cases h
private theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a with | true => exact h | false => cases h
private theorem bor_l {a b : Bool} (h : (a || b) = false) : a = false := by cases a with | false => rfl | true => cases h
private theorem bor_r {a b : Bool} (h : (a || b) = false) : b = false := by cases a with | false => exact h | true => cases h
private inductive And3 (p1 p2 p3 : Prop) : Prop where | mk (a : p1) (b : p2) (c : p3)
private inductive And4 (p1 p2 p3 p4 : Prop) : Prop where | mk (a : p1) (b : p2) (c : p3) (d : p4)
private theorem band3 {a b c : Bool} (h : (a && b && c) = true) : And3 (a = true) (b = true) (c = true) :=
  ⟨band_l (band_l h), band_r (band_l h), band_r h⟩
private theorem band4 {a b c d : Bool} (h : (a && b && c && d) = true) : And4 (a = true) (b = true) (c = true) (d = true) :=
  ⟨band_l (band_l (band_l h)), band_r (band_l (band_l h)), band_r (band_l h), band_r h⟩
private theorem bor4 {a b c d : Bool} (h : (a || b || c || d) = false) : And4 (a = false) (b = false) (c = false) (d = false) :=
  ⟨bor_l (bor_l (bor_l h)), bor_r (bor_l (bor_l h)), bor_r (bor_l h), bor_r h⟩
private theorem snd1_qEnv_of_some {α β : Type} {a1 a2 : α} {m1 m2 : CoreMatState} {b1 b2 : β}
    (h : some (a1, m1, b1) = some (a2, m2, b2)) (hq : m1.qEnv = m2.qEnv → m2.qEnv = m1.qEnv) : m2.qEnv = m1.qEnv :=
  hq (congrArg CoreMatState.qEnv (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).1)
private theorem ite_t {p : Prop} [h : Decidable p] {α : Type} {a b : α} (hp : p) : (if p then a else b) = a := by
  cases h with | isTrue _ => rfl | isFalse hn => exact absurd hp hn
private theorem ite_f {p : Prop} [h : Decidable p] {α : Type} {a b : α} (hp : ¬ p) : (if p then a else b) = b := by
  cases h with | isTrue ht => exact absurd ht hp | isFalse _ => rfl
private theorem dite_t {p : Prop} [h : Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (hp : p) : (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hn => exact absurd hp hn
private theorem dite_f {p : Prop} [h : Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (hp : ¬ p) : (if h' : p then a h' else b h') = b hp := by
  cases h with | isTrue ht => exact absurd ht hp | isFalse _ => rfl
private theorem ite_bt {α : Type} {a b : α} : (if true = true then a else b) = a := rfl
private theorem ite_bf {α : Type} {a b : α} : (if false = true then a else b) = b := rfl
private theorem eq_true_of_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by cases b with | true => rfl | false => cases h
private theorem eq_none_of_isSome_false {α : Type} {o : Option α} (h : o.isSome = false) : o = none := by cases o with | none => rfl | some _ => cases h
private theorem isSome_of_eq_some {α : Type} {o : Option α} {a : α} (h : o = some a) : o.isSome = true := h ▸ rfl
private theorem ite_prop_some_none {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α}
    (h : (if p then x else none) = some y) : p ∧ x = some y := by
  by_cases hp : p
  · rw [ite_t hp] at h; exact ⟨hp, h⟩
  · rw [ite_f hp] at h; cases h
private theorem opt_guard_t {α : Type} {c : Bool} {a : Option α} {y : α} (h : (if c = true then a else none) = some y) : a = some y := by
  cases c with | true => exact h | false => cases h
private theorem opt_guard_f {α : Type} {c : Bool} {a : Option α} {y : α} (h : (if c = true then none else a) = some y) : a = some y := by
  cases c with | false => exact h | true => cases h
private theorem option_ite_elim {α : Type} {c : Bool} {t e : Option α} {res : α} (h : (if c = true then t else e) = some res) :
    (c = true ∧ t = some res) ∨ (c = false ∧ e = some res) := by
  cases c with | true => exact Or.inl ⟨rfl, h⟩ | false => exact Or.inr ⟨rfl, h⟩
private theorem eq_of_opt_dep {α β : Type} {x : Option α} {a : α} (hx : x = some a) (P : (o : Option α) → x = o → β) :
    P x rfl = P (some a) hx := by cases hx; rfl
private theorem eq_of_opt2_dep {α₁ α₂ β : Type} {x1 : Option α₁} {x2 : Option α₂} {a1 : α₁} {a2 : α₂}
    (h1 : x1 = some a1) (h2 : x2 = some a2) (P : (o1 : Option α₁) → (o2 : Option α₂) → x2 = o2 → β) :
    P x1 x2 rfl = P (some a1) (some a2) h2 := by cases h1; cases h2; rfl
private theorem eq_of_opt3_dep {α₁ α₂ α₃ β : Type} {x1 : Option α₁} {x2 : Option α₂} {x3 : Option α₃} {a1 : α₁} {a2 : α₂} {a3 : α₃}
    (h1 : x1 = some a1) (h2 : x2 = some a2) (h3 : x3 = some a3)
    (P : (o1 : Option α₁) → x1 = o1 → (o2 : Option α₂) → x2 = o2 → (o3 : Option α₃) → β) :
    P x1 rfl x2 rfl x3 = P (some a1) h1 (some a2) h2 (some a3) := by cases h1; cases h2; cases h3; rfl
private theorem dtype_eq_fp16_of_bne_false {dt : DType} (h : (dt != .fp16) = false) : dt = .fp16 := by cases dt <;> first | rfl | cases h
private theorem bne_fp16_false {dt : DType} (h : dt = .fp16) : (dt != .fp16) = false := by rw [h]; rfl
private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => by have ht : (a != b) = true := bne_iff_ne.mpr hne; rw [ht] at h; cases h
private theorem tensorDims_eq_of_bne_false {a b : TensorDims} (h : (a != b) = false) : a = b :=
  tensorDims_eq_of_not_bne_c2a (fun ht => Bool.noConfusion (h.symm.trans ht))
private theorem envSet_self {α : Type} (env : Env α) (k : ValueId) (v : TensorVal α) : Env.set env k v k = some v := by
  dsimp only [Env.set]; rw [beq_self_eq_true, ite_bt]
private theorem envSet_ne {α : Type} (env : Env α) {k v : ValueId} (h : v ≠ k) (x : TensorVal α) : Env.set env k x v = env v := by
  dsimp only [Env.set]; rw [beq_false_of_ne h]; rfl
private theorem lookupLogicalShape_head_isSome (outId : ValueId) (outLog : List Nat) (outDims : TensorDims) (sEnv : CoreShapeEnv) :
    (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) outId).isSome = true := by
  dsimp only [lookupLogicalShape]; rw [beq_self_eq_true]; rfl
private theorem array_toList_nil_of_isEmpty {α : Type} {a : Array α} (h : a.isEmpty = true) : a.toList = [] := by
  rcases a with ⟨l⟩; cases l with | nil => rfl | cons _ _ => cases h
private theorem nat_add_le_of_sub_one_lt {a b c : Nat} (hb : 0 < b) (h : a + (b - 1) < c) : a + b ≤ c := by
  cases b with | zero => cases hb | succ _ => exact h
private theorem nat_add_lt_of_lt_sub {a b c d : Nat} (hba : a < b) (hbc : b ≤ c) (hd : d < b - a) : a + d < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd a) (by rw [Nat.add_sub_cancel' (Nat.le_of_lt hba)]; exact hbc)
private theorem outDims?_to_logicalToDims {allowLogical : Bool} {sh : Array Nat} {outDims : TensorDims}
    (h : (if allowLogical then logicalToDims? sh.toList else parseDims4D? sh) = some outDims) : logicalToDims? sh.toList = some outDims := by
  cases allowLogical with
  | true => exact h
  | false => obtain ⟨hSh, hPos⟩ := parseDims4D_props h; rw [hSh]; exact logicalToDims_of_4D hPos
private theorem logicalToDims_3d_inv {h0 m0 k0 : Nat} {d : TensorDims} (h : logicalToDims? [h0, m0, k0] = some d) :
    d = { c := h0 * m0, h := 1, w := k0 } ∧ 0 < h0 ∧ 0 < m0 ∧ 0 < k0 := by
  have h1 : (if h0 > 0 && m0 > 0 && k0 > 0 then some { c := h0 * m0, h := 1, w := k0 } else none) = some d := by
    rcases h0 with _ | _ | _ <;> exact h
  obtain ⟨hp, hEq⟩ := option_ite_some_none h1
  obtain ⟨h1, h2, h3⟩ := band3 hp
  exact ⟨(Option.some.inj hEq).symm, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩

private inductive LogicalToDimsCases (sh : List Nat) (d : TensorDims) : Prop where
  | d4 (c h0 w0 : Nat) (hSh : sh = [1, c, h0, w0]) (hD : d = { c := c, h := h0, w := w0 }) (hc : 0 < c) (hh : 0 < h0) (hw : 0 < w0)
  | d3 (h0 m0 k0 : Nat) (hSh : sh = [h0, m0, k0]) (hD : d = { c := h0 * m0, h := 1, w := k0 }) (hh : 0 < h0) (hm : 0 < m0) (hk : 0 < k0)
  | d2 (c : Nat) (hSh : sh = [1, c]) (hD : d = { c := c, h := 1, w := 1 }) (hc : 0 < c)

private theorem logicalToDims_cases {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : LogicalToDimsCases sh d := by
  rcases sh with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩
  · cases h
  · rcases a with _ | _ | _ <;> cases h
  · rcases a with _ | _ | _; · cases h
    · obtain ⟨hp, hEq⟩ := ite_prop_some_none (p := b > 0) h
      exact .d2 b rfl (Option.some.inj hEq).symm hp
    · cases h
  · obtain ⟨hd, h1, h2, h3⟩ := logicalToDims_3d_inv h
    exact .d3 a b c rfl hd h1 h2 h3
  · rcases a with _ | _ | _; · cases h
    · obtain ⟨hp, hEq⟩ := option_ite_some_none h
      exact .d4 b c e rfl (Option.some.inj hEq).symm
        (of_decide_eq_true (band_l (band_l hp)))
        (of_decide_eq_true (band_r (band_l hp)))
        (of_decide_eq_true (band_r hp))
    · cases h
  · rcases a with _ | _ | _ <;> cases h

private inductive SameRankDimsCases (sh1 sh2 : List Nat) (d1 d2 : TensorDims) : Prop where
  | d4 (c1 h1 w1 c2 h2 w2 : Nat)
      (hSh1 : sh1 = [1, c1, h1, w1]) (hSh2 : sh2 = [1, c2, h2, w2])
      (hD1 : d1 = { c := c1, h := h1, w := w1 }) (hD2 : d2 = { c := c2, h := h2, w := w2 })
  | d3 (h1 m1 k1 h2 m2 k2 : Nat)
      (hSh1 : sh1 = [h1, m1, k1]) (hSh2 : sh2 = [h2, m2, k2])
      (hD1 : d1 = { c := h1 * m1, h := 1, w := k1 }) (hD2 : d2 = { c := h2 * m2, h := 1, w := k2 })
      (hh1 : 0 < h1) (hm1 : 0 < m1) (hk1 : 0 < k1) (hm2 : 0 < m2)
  | d2 (c1 c2 : Nat) (hSh1 : sh1 = [1, c1]) (hSh2 : sh2 = [1, c2])
      (hD1 : d1 = { c := c1, h := 1, w := 1 }) (hD2 : d2 = { c := c2, h := 1, w := 1 })

private theorem sameRankDims_cases {sh1 sh2 : List Nat} {d1 d2 : TensorDims}
    (hLog1 : logicalToDims? sh1 = some d1) (hLog2 : logicalToDims? sh2 = some d2)
    (hLen : sh2.length = sh1.length) : SameRankDimsCases sh1 sh2 d1 d2 := by
  rcases logicalToDims_cases hLog1 with
    ⟨c1, h1, w1, rfl, hd1, _, _, _⟩ | ⟨h1, m1, k1, rfl, hd1, hh1, hm1, hk1⟩ | ⟨c1, rfl, hd1, _⟩
  · rcases logicalToDims_cases hLog2 with ⟨c2, h2, w2, rfl, hd2, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _, _⟩ | ⟨_, rfl, _, _⟩ <;> try cases hLen
    exact .d4 c1 h1 w1 c2 h2 w2 rfl rfl hd1 hd2
  · rcases logicalToDims_cases hLog2 with ⟨_, _, _, rfl, _, _, _, _⟩ | ⟨h2, m2, k2, rfl, hd2, _, hm2, _⟩ | ⟨_, rfl, _, _⟩ <;> try cases hLen
    exact .d3 h1 m1 k1 h2 m2 k2 rfl rfl hd1 hd2 hh1 hm1 hk1 hm2
  · rcases logicalToDims_cases hLog2 with ⟨_, _, _, rfl, _, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _, _⟩ | ⟨c2, rfl, hd2, _⟩ <;> try cases hLen
    exact .d2 c1 c2 rfl rfl hd1 hd2

private theorem logicalToDims_of_len4 {sh : List Nat} {d : TensorDims}
    (hLen : sh.length = 4) (hLog : logicalToDims? sh = some d) : sh = [1, d.c, d.h, d.w] := by
  rcases logicalToDims_cases hLog with ⟨c, h0, w0, rfl, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _, _⟩ | ⟨_, rfl, _, _⟩ <;> try cases hLen
  rfl

private theorem parseDims4D?_of_len4 {sh : Array Nat} {d : TensorDims}
    (hLen : sh.toList.length = 4) (hLog : logicalToDims? sh.toList = some d) : parseDims4D? sh = some d := by
  have h4 := logicalToDims_of_len4 hLen hLog
  have hLog4 : logicalToDims? [1, d.c, d.h, d.w] = some d := h4 ▸ hLog
  unfold parseDims4D?; rw [h4]; exact hLog4

private structure FreshGuard {α : Type}
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState) (outId : ValueId) (x : Option α) (res : α) : Prop where
  freshS : lookupLogicalShape sEnv outId = none
  freshC : lookupCoreConst constEnv outId = none
  freshQ : lookupCoreQuant mat.qEnv outId = none
  cont : x = some res

private theorem fresh_guard_some {α : Type}
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState) (outId : ValueId) {x : Option α} {res : α}
    (h : (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none else x) = some res) :
    FreshGuard sEnv constEnv mat outId x res := by
  obtain ⟨hf, hx⟩ := option_ite_none_some h
  exact ⟨eq_none_of_isSome_false (bor_l (bor_l hf)),
    eq_none_of_isSome_false (bor_r (bor_l hf)),
    eq_none_of_isSome_false (bor_r hf), hx⟩

private inductive ListLen2 {α : Type} (l : List α) : Prop where | mk (a b : α) (eq : l = [a, b])
private inductive ListLen3 {α : Type} (l : List α) : Prop where | mk (a b c : α) (eq : l = [a, b, c])
private inductive ListLen4 {α : Type} (l : List α) : Prop where | mk (a b c d : α) (eq : l = [a, b, c, d])
private theorem list_len_2 {α : Type} {l : List α} (h : l.length = 2) : ListLen2 l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases h
  exact ⟨a, b, rfl⟩
private theorem list_len_3 {α : Type} {l : List α} (h : l.length = 3) : ListLen3 l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> try cases h
  exact ⟨a, b, c, rfl⟩
private theorem list_len_4 {α : Type} {l : List α} (h : l.length = 4) : ListLen4 l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases h
  exact ⟨a, b, c, d, rfl⟩

private inductive Fp16Guard {α : Type} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState)
    (outId : ValueId) (outTy : TensorType) (f : TensorDims → Option α) (res : α) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (fp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (outLog : logicalToDims? outTy.shape.toList = some outDims)
      (outPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (cont : f outDims = some res)

private theorem fp16_guard_some {α : Type} {allowLogical : Bool} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
    (mat : CoreMatState) (outId : ValueId) (outTy : TensorType) {f : TensorDims → Option α} {res : α}
    (h : (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none
          else if outTy.dtype != .fp16 then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => none | some outDims => f outDims) = some res) :
    Fp16Guard sEnv constEnv mat outId outTy f res := by
  obtain ⟨hfS, hfC, hfQ, h1⟩ := fresh_guard_some sEnv constEnv mat outId h
  obtain ⟨hdt, h2⟩ := option_ite_none_some h1
  cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hdims] at h2; cases h2
  | some outDims =>
    rw [hdims] at h2; have hOutLog := outDims?_to_logicalToDims hdims
    exact ⟨hfS, hfC, hfQ, dtype_eq_fp16_of_bne_false hdt, outDims, hOutLog, logicalToDims_pos hOutLog, h2⟩

private inductive MatchSingleIn {α : Type} (sEnv : CoreShapeEnv) (ins : List ValueId)
    (f : ValueId → List Nat → TensorDims → Option α) (res : α) : Prop where
  | mk (inId : ValueId) (inLog : List Nat) (inDims : TensorDims) (insEq : ins = [inId])
      (inSh : lookupLogicalShape sEnv inId = some (inLog, inDims)) (cont : f inId inLog inDims = some res)

private theorem match_single_in_some {α : Type} {sEnv : CoreShapeEnv} {ins : List ValueId}
    {f : ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (match ins with
          | [inId] => match lookupLogicalShape sEnv inId with | some (inLog, inDims) => f inId inLog inDims | none => none
          | _ => none) = some res) : MatchSingleIn sEnv ins f res := by
  rcases ins with _ | ⟨inId, _ | _⟩ <;> try cases h
  dsimp only at h
  cases hl : lookupLogicalShape sEnv inId with
  | none => rw [hl] at h; cases h
  | some p => rcases p with ⟨inLog, inDims⟩; rw [hl] at h; exact ⟨inId, inLog, inDims, rfl, hl, h⟩

private inductive Fp16SingleIn {α : Type} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState)
    (outId : ValueId) (outTy : TensorType) (ins : List ValueId)
    (f : TensorDims → ValueId → List Nat → TensorDims → Option α) (res : α) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (fp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (inId : ValueId) (inLog : List Nat) (inDims : TensorDims)
      (outLog : logicalToDims? outTy.shape.toList = some outDims) (outPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
      (insEq : ins = [inId]) (inSh : lookupLogicalShape sEnv inId = some (inLog, inDims)) (cont : f outDims inId inLog inDims = some res)

private theorem fp16_single_in_some {α : Type} {allowLogical : Bool} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
    (mat : CoreMatState) (outId : ValueId) (outTy : TensorType) {ins : List ValueId}
    {f : TensorDims → ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none
          else if outTy.dtype != .fp16 then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => none
            | some outDims => match ins with
              | [inId] => match lookupLogicalShape sEnv inId with | some (inLog, inDims) => f outDims inId inLog inDims | none => none
              | _ => none) = some res) : Fp16SingleIn sEnv constEnv mat outId outTy ins f res := by
  obtain ⟨hfS, hfC, hfQ, hFp16, outDims, hOutLog, houtPos, h1⟩ := fp16_guard_some sEnv constEnv mat outId outTy h
  obtain ⟨inId, inLog, inDims, hIns, hinSh, h2⟩ := match_single_in_some h1
  exact ⟨hfS, hfC, hfQ, hFp16, outDims, inId, inLog, inDims, hOutLog, houtPos, hIns, hinSh, h2⟩

private theorem fp16_single_in_inputs {α : Type} {allowLogical : Bool} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {mat : CoreMatState} {outId : ValueId} {outTy : TensorType} {ins : List ValueId}
    {f : TensorDims → ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none
          else if outTy.dtype != .fp16 then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => none
            | some outDims => match ins with
              | [inId] => match lookupLogicalShape sEnv inId with | some (inLog, inDims) => f outDims inId inLog inDims | none => none
              | _ => none) = some res) :
    lookupCoreQuant mat.qEnv outId = none ∧
    ∀ v ∈ ins, (lookupLogicalShape sEnv v).isSome = true ∨ (lookupCoreConst constEnv v).isSome = true := by
  obtain ⟨_, _, hfQ, _, _, _, _, _, _, _, rfl, hl, _⟩ := fp16_single_in_some sEnv constEnv mat outId outTy h
  exact ⟨hfQ, fun v hv => by rw [List.mem_singleton] at hv; subst hv; exact Or.inl (isSome_of_eq_some hl)⟩

private theorem lookupAll_singleton {α : Type} {env : Env α} {a : ValueId} {va : TensorVal α} {vs : List (TensorVal α)}
    (hlu : lookupAll env [a] = some vs) (ha : env a = some va) : vs = [va] := by
  simp only [lookupAll, ha, Option.some.injEq] at hlu; exact hlu.symm
private theorem lookupAll_pair {α : Type} {env : Env α} {a b : ValueId} {va vb : TensorVal α} {vs : List (TensorVal α)}
    (hlu : lookupAll env [a, b] = some vs) (ha : env a = some va) (hb : env b = some vb) : vs = [va, vb] := by
  simp only [lookupAll, ha, hb, Option.some.injEq] at hlu; exact hlu.symm
private theorem lookupAll_triple {α : Type} {env : Env α} {a b c : ValueId} {va vb vc : TensorVal α} {vs : List (TensorVal α)}
    (hlu : lookupAll env [a, b, c] = some vs) (ha : env a = some va) (hb : env b = some vb) (hc : env c = some vc) : vs = [va, vb, vc] := by
  simp only [lookupAll, ha, hb, hc, Option.some.injEq] at hlu; exact hlu.symm

private theorem ceilDiv_sub_one_mul_lt {a b s : Nat} (hs : 0 < s) (hab : a < b) : (ceilDiv (b - a) s - 1) * s < b - a := by
  unfold ceilDiv; rw [beq_false_of_ne (Nat.ne_of_gt hs), ite_bf]
  have hbaPos : 0 < b - a := Nat.sub_pos_of_lt hab
  have h1 : s ≤ b - a + s - 1 := Nat.le_sub_of_add_le (Nat.add_comm s 1 ▸ Nat.add_le_add_right hbaPos s)
  have hPos : 1 ≤ (b - a + s - 1) / s := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.one_mul]; exact h1)
  refine Nat.lt_of_add_lt_add_right (n := s) ?_; rw [pred_mul_add hPos]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ s) (Nat.sub_lt (Nat.add_pos_left hbaPos s) Nat.zero_lt_one)

private theorem slice_step_bound_lt {c0 c1 inC outC s : Nat} (hs : 1 ≤ s) (hc01 : c0 < c1) (hc1 : c1 ≤ inC)
    (hout : outC = ceilDiv (c1 - c0) s) : c0 + (outC - 1) * (if outC == 1 then 1 else s) < inC := by
  by_cases h1 : outC = 1
  · simp only [h1, beq_self_eq_true, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact Nat.lt_of_lt_of_le hc01 hc1
  · rw [beq_false_of_ne h1, ite_bf, hout]; exact nat_add_lt_of_lt_sub hc01 hc1 (ceilDiv_sub_one_mul_lt hs hc01)

private theorem slice_elem_lt {c0 i outC step inC : Nat} (hi : i < outC) (hB : c0 + (outC - 1) * step < inC) : c0 + i * step < inC :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.le_sub_one_of_lt hi)) c0) hB

private theorem slice_mul_step_eq {i outC s : Nat} (hi : i < outC) : i * s = i * (if outC == 1 then 1 else s) := by
  by_cases h1 : outC = 1
  · have hi0 : i = 0 := Nat.lt_one_iff.mp (h1 ▸ hi); rw [hi0, Nat.zero_mul, Nat.zero_mul]
  · rw [beq_false_of_ne h1]; rfl

private theorem ceilDiv_one_eq {n : Nat} : ceilDiv n 1 = n := by
  unfold ceilDiv; simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one]

private theorem bias_ofFn_eq {n : Nat} {tbVal : TensorVal UInt16} {bWords : Array UInt16}
    (htbSh : tbVal.shape = [n]) (hbSz : bWords.size = n)
    (htbData : ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000) :
    (Array.ofFn (n := n) fun i => if hi : i.val < shapeProd tbVal.shape then tbVal.data ⟨i.val, hi⟩ else 0x0000) = bWords := by
  apply Array.ext
  · rw [Array.size_ofFn, hbSz]
  · intro i hi1 hi2; rw [Array.size_ofFn] at hi1
    have hiSh : i < shapeProd tbVal.shape := by rw [htbSh, shapeProd_1d_eq]; exact hi1
    simp only [Array.getElem_ofFn, hiSh, ↓reduceDIte, htbData ⟨i, hiSh⟩, Array.getD, hi2]; rfl

private theorem conv_pixel_eq {kh kw sh sw pt pl : Nat} {isDw : Bool}
    {inDims outDims : TensorDims} {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {actDesc : ConvActDesc} {txVal rxVal twVal : TensorVal UInt16}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    actDesc.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sh sw pt pl isDw
      (fun ci y x => if hc : ci < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        tensorValToTensorLogical inDims txVal htxLog ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      (fun oc ci tp => if hi : (oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp < shapeProd twVal.shape then
        twVal.data ⟨(oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp, hi⟩ else 0x0000)
      (fun oc => match bWords? with | none => 0x0000 | some bs => bs.getD oc 0x0000)
      ch.val r.val col.val) =
    actDesc.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sh sw pt pl isDw
      (fun ci y x => if hc : ci < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        tensorValToTensorLogical inDims rxVal hrxLog ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      (fun oc ci tp => wWords.getD ((oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp) 0x0000)
      (fun oc => match bWords? with | none => 0x0000 | some bs => bs.getD oc 0x0000)
      ch.val r.val col.val) :=
  congrArg actDesc.eval (evalNeConvPixel_congr rfl
    (fun ci hci tp htp _ => by
      have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp < shapeProd twVal.shape := by
        rw [htwSh']; exact conv_weight_idx_lt ch.isLt hci htp
      simp only [hlt, ↓reduceDIte, htwData])
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun ci _ y hy x hx => by
      by_cases hc : (if isDw then ch.val else ci) < inDims.c
      · have hAll : (if isDw then ch.val else ci) < inDims.c ∧ y < inDims.h ∧ x < inDims.w := ⟨hc, hy, hx⟩
        rw [dite_t hAll, dite_t hAll]; exact (hRXPix _ _ _).symm
      · have hNot : ¬ ((if isDw then ch.val else ci) < inDims.c ∧ y < inDims.h ∧ x < inDims.w) := fun h => hc h.1
        rw [dite_f hNot, dite_f hNot]))

private theorem phaseConv_lane_lt {outC hx vy c py px : Nat}
    (hc : c < outC) (hpy : py < vy) (hpx : px < hx) :
    (c * vy + py) * hx + px < outC * (hx * vy) := by
  have h1 : c * vy + py < outC * vy :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpy _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right vy hc)
  have h2 : (c * vy + py) * hx + px < (outC * vy) * hx :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpx _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right hx h1)
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2

private theorem phaseConv_pixel_eq {kh kw sh sw pt pl hx vy : Nat} {isDw edgePad : Bool}
    {inDims outDims : TensorDims} {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {actDesc : ConvActDesc} {txVal rxVal twVal : TensorVal UInt16}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hinPos : 0 < inDims.h ∧ 0 < inDims.w)
    (hhxPos : 0 < hx) (hvyPos : 0 < vy)
    (htwSh' : twVal.shape = [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let qy := r.val / vy
    let py := r.val % vy
    let qx := col.val / hx
    let px := col.val % hx
    let lane := (ch.val * vy + py) * hx + px
    actDesc.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sh sw pt pl isDw
      (fun ci y x => if hc : ci < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        tensorValToTensorLogical inDims txVal htxLog ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      (fun _ ci tp => if hi : (lane * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp < shapeProd twVal.shape then
        twVal.data ⟨(lane * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp, hi⟩ else 0x0000)
      (fun _ => match bWords? with | none => 0x0000 | some bs => bs.getD lane 0x0000)
      ch.val qy qx edgePad) =
    actDesc.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sh sw pt pl isDw
      (fun ci y x => if hc : ci < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        tensorValToTensorLogical inDims rxVal hrxLog ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      (fun _ ci tp => wWords.getD ((lane * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp) 0x0000)
      (fun _ => match bWords? with | none => 0x0000 | some bs => bs.getD lane 0x0000)
      ch.val qy qx edgePad) :=
  congrArg actDesc.eval (evalNeConvPixel_congr_gen rfl
    (fun ci hci tp htp _ => by
      have hLaneLt := phaseConv_lane_lt ch.isLt (Nat.mod_lt r.val hvyPos) (Nat.mod_lt col.val hhxPos)
      have hlt : (((ch.val * vy + r.val % vy) * hx + col.val % hx) * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp < shapeProd twVal.shape := by
        rw [htwSh']; exact conv_weight_idx_lt hLaneLt hci htp
      simp only [hlt, ↓reduceDIte, htwData])
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ => ⟨rfl, rfl, hinPos.1, hinPos.2⟩)
    (fun ci _ y hy x hx => by
      by_cases hc : (if isDw then ch.val else ci) < inDims.c
      · have hAll : (if isDw then ch.val else ci) < inDims.c ∧ y < inDims.h ∧ x < inDims.w := ⟨hc, hy, hx⟩
        rw [dite_t hAll, dite_t hAll]; exact (hRXPix _ _ _).symm
      · have hNot : ¬ ((if isDw then ch.val else ci) < inDims.c ∧ y < inDims.h ∧ x < inDims.w) := fun h => hc h.1
        rw [dite_f hNot, dite_f hNot]))

private theorem unliftFp16Env_eq_some_inv {qEnv : Env CoreQuantScalar} {v : ValueId} {t : TensorVal UInt16}
    (h : unliftFp16Env qEnv v = some t) : qEnv v = some (liftFp16Tensor t) := by
  unfold unliftFp16Env at h
  cases hq : qEnv v with
  | none => rw [hq] at h; cases h
  | some qv => rw [hq] at h; dsimp only [Option.bind] at h; exact congrArg some (liftFp16Tensor_of_unlift h)

-- Arm-abstracting pattern-match inversion helpers (prevent match_k explosion)

private theorem match_slice_4d {α : Type}
    {f4 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {f3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {f2 : Nat → Nat → Nat → Nat → Nat → Option α}
    {cI hI wI cO hO wO g0 c0 h0 w0 e0 c1 h1 w1 s0 sC sH s3 : Nat} {res : α}
    (h : (match [1, cI, hI, wI], [1, cO, hO, wO], [g0, c0, h0, w0], [e0, c1, h1, w1], [s0, sC, sH, s3] with
      | [1, _, _, _], [1, _, _, _], [0, c0, h0, w0], [1, c1, h1, w1], [1, sC, sH, 1] => f4 c0 h0 w0 c1 h1 w1 sC sH
      | [hIn, mIn, kIn], [hOut, mOut, kOut], [b0, b1, b2], [e0, e1, e2], [1, 1, 1] => f3 hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2
      | [1, cIn], [1, cOut], [0, c0], [1, c1], [1, sC] => f2 cIn cOut c0 c1 sC
      | _, _, _, _, _ => none) = some res) :
    g0 = 0 ∧ e0 = 1 ∧ s0 = 1 ∧ s3 = 1 ∧ f4 c0 h0 w0 c1 h1 w1 sC sH = some res := by
  cases g0 with | succ _ => cases h | zero =>
    rcases e0 with _ | _ | _ <;> try cases h
    rcases s0 with _ | _ | _ <;> try cases h
    rcases s3 with _ | _ | _ <;> try cases h
    exact ⟨rfl, rfl, rfl, rfl, h⟩

private theorem match_slice_3d {α : Type}
    {f4 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {f3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {f2 : Nat → Nat → Nat → Nat → Nat → Option α}
    {hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2 s0 s1 s2 : Nat} {res : α}
    (h : (match [hIn, mIn, kIn], [hOut, mOut, kOut], [b0, b1, b2], [e0, e1, e2], [s0, s1, s2] with
      | [1, _, _, _], [1, _, _, _], [0, c0, h0, w0], [1, c1, h1, w1], [1, sC, sH, 1] => f4 c0 h0 w0 c1 h1 w1 sC sH
      | [hIn, mIn, kIn], [hOut, mOut, kOut], [b0, b1, b2], [e0, e1, e2], [1, 1, 1] => f3 hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2
      | [1, cIn], [1, cOut], [0, c0], [1, c1], [1, sC] => f2 cIn cOut c0 c1 sC
      | _, _, _, _, _ => none) = some res) :
    s0 = 1 ∧ s1 = 1 ∧ s2 = 1 ∧ f3 hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2 = some res := by
  rcases hIn with _ | _ | _ <;> (
    rcases s0 with _ | _ | _ <;> try cases h
    rcases s1 with _ | _ | _ <;> try cases h
    rcases s2 with _ | _ | _ <;> try cases h
    exact ⟨rfl, rfl, rfl, h⟩)

private theorem match_slice_2d {α : Type}
    {f4 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {f3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {f2 : Nat → Nat → Nat → Nat → Nat → Option α}
    {cIn cOut g0 c0 e0 c1 s0 sC : Nat} {res : α}
    (h : (match [1, cIn], [1, cOut], [g0, c0], [e0, c1], [s0, sC] with
      | [1, _, _, _], [1, _, _, _], [0, c0, h0, w0], [1, c1, h1, w1], [1, sC, sH, 1] => f4 c0 h0 w0 c1 h1 w1 sC sH
      | [hIn, mIn, kIn], [hOut, mOut, kOut], [b0, b1, b2], [e0, e1, e2], [1, 1, 1] => f3 hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2
      | [1, cIn], [1, cOut], [0, c0], [1, c1], [1, sC] => f2 cIn cOut c0 c1 sC
      | _, _, _, _, _ => none) = some res) :
    g0 = 0 ∧ e0 = 1 ∧ s0 = 1 ∧ f2 cIn cOut c0 c1 sC = some res := by
  cases g0 with | succ _ => cases h | zero =>
    rcases e0 with _ | _ | _ <;> try cases h
    rcases s0 with _ | _ | _ <;> try cases h
    exact ⟨rfl, rfl, rfl, h⟩

private theorem match_transpose_3d {α : Type}
    {f2 f4 : Option α} {f3 : Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {h0 r0 c0 hO rO cO : Nat} {res : α}
    (h : (match [h0, r0, c0], [hO, rO, cO] with
      | [1, _], [1, _] => f2
      | [h0, r0, c0], [hO, rO, cO] => f3 h0 r0 c0 hO rO cO
      | [1, _, _, _], [1, _, _, _] => f4
      | _, _ => none) = some res) :
    f3 h0 r0 c0 hO rO cO = some res := by
  rcases h0 with _ | _ | _ <;> exact h

private theorem match_concat_3d {α : Type}
    {f4 : Option α} {f3 : Nat → Nat → Nat → Option α} {f2 : Nat → Option α}
    {a0 a1 a2 : Nat} {res : α}
    (h : (match [a0, a1, a2] with
      | [1, _, _, _] => f4
      | [hO, mO, kO] => f3 hO mO kO
      | [1, cO] => f2 cO
      | _ => none) = some res) :
    f3 a0 a1 a2 = some res := by
  rcases a0 with _ | _ | _ <;> exact h

-- ============================================================================
-- 2. Shared Step Invariants, Postconditions, and Step-Closing Builders
-- ============================================================================

private abbrev CoreExtractResult :=
  List DagAneNode × CoreShapeEnv × CoreConstEnv × CoreAliasEnv × CoreMatState × ValueId

private structure ExtractStepPre
    (synthBase nextSynthId : ValueId)
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState)
    (cEnv cEnvExt : Env UInt16) : Prop where
  baseLe : synthBase ≤ nextSynthId
  shapeLt : ∀ p ∈ sEnv, p.1 < synthBase
  posDims : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w
  envTyped : CoreEnvTyped sEnv cEnv
  constTyped : CoreConstEnvTyped constEnv cEnv
  aliasValid : CoreAliasEnvValid sEnv aEnv cEnv
  matValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat
  extAgree : ∀ v < synthBase, cEnvExt v = cEnv v

private structure DagNodeOk (synthBase nextSynthId' : ValueId) (sEnv' : CoreShapeEnv)
    (cEnvExt' : Env UInt16) (cn : DagAneNode) : Prop where
  sat : CoreNodeSatisfied cEnvExt' cn
  outLt : cn.outId < nextSynthId'
  outShape : cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true
  inProps : ∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true)

private inductive ExtractStepPostCore
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (cEnv cEnv' cEnvExt : Env UInt16) : Prop where
  | mk (cEnvExt' : Env UInt16)
      (nextLe : nextSynthId ≤ nextSynthId')
      (shapeLt : ∀ p ∈ sEnv', p.1 < synthBase)
      (posDims : ∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
      (envTyped : CoreEnvTyped sEnv' cEnv')
      (constTyped : CoreConstEnvTyped constEnv' cEnv')
      (aliasValid : CoreAliasEnvValid sEnv' aEnv' cEnv')
      (matValid : CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat')
      (extAgree : ∀ v < synthBase, cEnvExt' v = cEnv' v)
      (presS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v)
      (presSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
      (presShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d))
      (nodesOk : ∀ cn ∈ cNodes1, DagNodeOk synthBase nextSynthId' sEnv' cEnvExt' cn)

private structure ExtractStepPost
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (cEnv cEnv' cEnvExt : Env UInt16) : Prop where
  qEnvEq : mat'.qEnv = mat.qEnv
  core : ExtractStepPostCore synthBase nextSynthId nextSynthId' sEnv sEnv' constEnv' aEnv' mat' cNodes1 cEnv cEnv' cEnvExt

private structure ExtractQuantStepPost
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (qEnv qEnv' : Env CoreQuantScalar) (cEnvExt : Env UInt16) : Prop where
  qTyped : CoreQuantEnvTyped mat'.qEnv qEnv'
  core : ExtractStepPostCore synthBase nextSynthId nextSynthId' sEnv sEnv' constEnv' aEnv' mat' cNodes1
    (unliftFp16Env qEnv) (unliftFp16Env qEnv') cEnvExt

private structure StepCtx where
  synthBase : ValueId
  nextSynthId : ValueId
  sEnv : CoreShapeEnv
  constEnv : CoreConstEnv
  aEnv : CoreAliasEnv
  mat : CoreMatState
  cEnv : Env UInt16
  cEnvExt : Env UInt16

private def StepPre (ctx : StepCtx) : Prop :=
  ExtractStepPre ctx.synthBase ctx.nextSynthId ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.cEnv ctx.cEnvExt

private def StepPost (ctx : StepCtx) (outId : ValueId) (tyVal : TensorVal UInt16) (res : CoreExtractResult) : Prop :=
  ExtractStepPost ctx.synthBase ctx.nextSynthId res.2.2.2.2.2
    ctx.sEnv res.2.1 res.2.2.1 res.2.2.2.1 ctx.mat res.2.2.2.2.1 res.1
    ctx.cEnv (Env.set ctx.cEnv outId tyVal) ctx.cEnvExt

private def QuantStepPost (ctx : StepCtx) (qEnv qEnv' : Env CoreQuantScalar) (res : CoreExtractResult) : Prop :=
  ExtractQuantStepPost ctx.synthBase ctx.nextSynthId res.2.2.2.2.2
    ctx.sEnv res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.1
    qEnv qEnv' ctx.cEnvExt

section StepProofs
variable {allowLogical : Bool}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}

private theorem evalNode_coreFp16_single_out
    {cEnv cEnv' : Env UInt16} {op : CoreOp}
    (hev : evalNode coreFp16Sem cEnv ⟨name, op, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some cEnv') :
    ∃ inVals tyVal,
      lookupAll cEnv ins = some inVals ∧
      coreFp16Sem.evalOp op inVals [outTy] = some [tyVal] ∧
      tyVal.shape = outTy.shape.toList ∧
      cEnv' = Env.set cEnv outId tyVal := by
  unfold evalNode at hev
  cases hlu : lookupAll cEnv ins with
  | none => rw [hlu] at hev; cases hev
  | some inVals =>
    rw [hlu] at hev; simp only [List.map_cons, List.map_nil] at hev
    cases hopEval : coreFp16Sem.evalOp op inVals [outTy] with
    | none => rw [hopEval] at hev; cases hev
    | some outVals =>
      rw [hopEval] at hev
      obtain ⟨hsm, hbind⟩ := option_ite_some_none hev
      have houtValsLen := coreFp16Sem.evalOp_len op inVals [outTy] outVals hopEval
      rcases outVals with _ | ⟨tyVal, _ | _⟩
      · cases houtValsLen
      · simp only [shapesMatch, Bool.and_true] at hsm
        exact ⟨inVals, tyVal, rfl, hopEval, list_eq_of_beq hsm, (Option.some.inj hbind).symm⟩
      · cases houtValsLen

private theorem envSet_pres_shape {sEnv : CoreShapeEnv} {cEnv : Env UInt16} (hfreshS : lookupLogicalShape sEnv outId = none) :
    ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v := fun v _ _ hlv =>
  envSet_ne cEnv (fun h => by subst h; rw [hfreshS] at hlv; cases hlv) tyVal
private theorem envSet_pres_const {constEnv : CoreConstEnv} {cEnv : Env UInt16} (hfreshC : lookupCoreConst constEnv outId = none) :
    ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) → Env.set cEnv outId tyVal v = cEnv v := fun v _ _ hlv =>
  envSet_ne cEnv (fun h => by subst h; rw [hfreshC] at hlv; cases hlv) tyVal
private theorem lookupLogicalShape_lt {synthBase : ValueId} {sEnv : CoreShapeEnv} (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    {v : ValueId} {logSh : List Nat} {d : TensorDims} (hlv : lookupLogicalShape sEnv v = some (logSh, d)) : v < synthBase := by
  obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv; exact hpid ▸ hShapeLt p hp
private theorem lookupLogicalShape_cons_pres {sEnv : CoreShapeEnv} {outLog : List Nat} {outDims : TensorDims}
    (hfreshS : lookupLogicalShape sEnv outId = none) :
    ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
  intro v logSh d hlv; have hne : outId ≠ v := fun h => by subst h; rw [hfreshS] at hlv; cases hlv
  dsimp only [lookupLogicalShape]; rw [beq_false_of_ne hne]; exact hlv
private theorem envSet_extAgree {synthBase : ValueId} {cEnv cEnvExt : Env UInt16} (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v) :
    ∀ v < synthBase, Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
  intro v hv; by_cases heq : v = outId
  · subst heq; rw [envSet_self, envSet_self]
  · rw [envSet_ne _ heq, envSet_ne _ heq, hExtAgree v hv]
private theorem envSet_presSynth {synthBase nextSynthId : ValueId} {cEnvExt : Env UInt16} (hOutLt : outId < synthBase) :
    ∀ v, synthBase ≤ v → v < nextSynthId → Env.set cEnvExt outId tyVal v = cEnvExt v :=
  fun _ hlo _ => envSet_ne cEnvExt (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) tyVal

private inductive ResolveInVal (ctx : StepCtx) (inId : ValueId) (inLog : List Nat) (inDims : TensorDims) : Prop where
  | mk (txVal rxVal : TensorVal UInt16) (rLogSh : List Nat)
      (txEnv : ctx.cEnv inId = some txVal) (txSh : txVal.shape = inLog)
      (txLog : logicalToDims? txVal.shape = some inDims) (rxLog : logicalToDims? rxVal.shape = some inDims)
      (rInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rLogSh, inDims))
      (rxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
      (rPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal rxLog ch r col = tensorValToTensorLogical inDims txVal txLog ch r col)
      (rInLt : resolveAlias ctx.aEnv inId < ctx.synthBase)

private theorem resolve_in_val {ctx : StepCtx} {inId : ValueId} {inLog : List Nat} {inDims : TensorDims}
    (hPre : StepPre ctx) (hinSh : lookupLogicalShape ctx.sEnv inId = some (inLog, inDims)) : ResolveInVal ctx inId inLog inDims := by
  obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := hPre.envTyped inId inLog inDims hinSh
  obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hPre.aliasValid.2 inId inLog inDims hinSh
  obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
  exact ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, lookupLogicalShape_lt hPre.shapeLt hRInSh⟩

private theorem coreAliasEnvValid_of_agree {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv} {cEnv1 cEnv2 : Env UInt16}
    (hVal : CoreAliasEnvValid sEnv aEnv cEnv1) (hPres : ∀ v lsh d, lookupLogicalShape sEnv v = some (lsh, d) → cEnv2 v = cEnv1 v) :
    CoreAliasEnvValid sEnv aEnv cEnv2 :=
  ⟨hVal.1, fun v lsh d hlu => by
    obtain ⟨rLog, hrLu, hrFn⟩ := hVal.2 v lsh d hlu
    exact ⟨rLog, hrLu, fun t hsh ht => by
      rw [hPres v lsh d hlu] at ht; obtain ⟨rt, hrtSh, hrtEnv, hPix⟩ := hrFn t hsh ht
      exact ⟨rt, hrtSh, by rw [hPres _ rLog d hrLu]; exact hrtEnv, hPix⟩⟩⟩

private theorem coreQuantEnvTyped_of_agree {qEnvM : CoreQuantEnv} {qEnv1 qEnv2 : Env CoreQuantScalar}
    (hqtyped : CoreQuantEnvTyped qEnvM qEnv1) (hAgree : ∀ v isDeq qSh qW, lookupCoreQuant qEnvM v = some (isDeq, qSh, qW) → qEnv2 v = qEnv1 v) :
    CoreQuantEnvTyped qEnvM qEnv2 := by
  intro v isDeq qSh qW hlu; have hEqV := hAgree v isDeq qSh qW hlu
  obtain ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, h7⟩ := hqtyped v isDeq qSh qW hlu
  refine ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, ?_⟩
  cases isDeq with
  | false => dsimp only at h7 ⊢; rw [hEqV]; exact h7
  | true => rcases h7 with ⟨t, ht, hShT, hDataT⟩; exact ⟨t, by rw [hEqV]; exact ht, hShT, hDataT⟩

private theorem forall_mem_singleton {α : Type} {P : α → Prop} {a : α} (ha : P a) : ∀ x ∈ [a], P x := by
  intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ha
private theorem forall_mem_pair {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) : ∀ x ∈ [a, b], P x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ha; exact hb
private theorem forall_mem_triple {α : Type} {P : α → Prop} {a b c : α} (ha : P a) (hb : P b) (hc : P c) : ∀ x ∈ [a, b, c], P x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl; exact ha; exact hb; exact hc

private theorem extractCoreConst_nonQuant {res : CoreExtractResult} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {mat : CoreMatState} {nextSynthId : ValueId} {payload : ConstPayload}
    (hNotQ : ∀ q, payload ≠ .quant q)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .const payload, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    lookupLogicalShape sEnv outId = none ∧ lookupCoreConst constEnv outId = none ∧
    lookupCoreQuant mat.qEnv outId = none ∧ ins = [] ∧ outTy.hasPositiveDims = true ∧
    (match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
      | some words => some ([], sEnv, (outId, outTy.shape.toList, words) :: constEnv, aEnv, mat, nextSynthId)
      | none => none) = some res := by
  have hNonQ :
      (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome then none
       else if !(Array.mk ins).isEmpty || !outTy.hasPositiveDims then none
       else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
         | some words => some ([], sEnv, (outId, outTy.shape.toList, words) :: constEnv, aEnv, mat, nextSynthId)
         | none => none) = some res := by
    cases payload with
    | quant q => exact absurd rfl (hNotQ q)
    | fp16 _ | f32 _ => exact hext
  obtain ⟨hfS, hfC, hfQ, h1⟩ := fresh_guard_some sEnv constEnv mat outId hNonQ
  obtain ⟨hCond, h2⟩ := option_ite_none_some h1
  exact ⟨hfS, hfC, hfQ,
    array_toList_nil_of_isEmpty (eq_true_of_not_eq_false (bor_l hCond)),
    eq_true_of_not_eq_false (bor_r hCond), h2⟩

private theorem finishShapeExtBase {ctx : StepCtx} {cNodes1 : List DagAneNode} {aEnv' : CoreAliasEnv}
    {mat' : CoreMatState} {nextSynthId' : ValueId} {cEnvExt' : Env UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hQEnvEq : mat'.qEnv = ctx.mat.qEnv) (hNextLe : ctx.nextSynthId ≤ nextSynthId')
    (hAlias' : CoreAliasEnvValid ((outId, outLog, outDims) :: ctx.sEnv) aEnv' (Env.set ctx.cEnv outId tyVal))
    (hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = Env.set ctx.cEnv outId tyVal v)
    (hPresSyn' : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v)
    (hMat' : CoreMatStateValid ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) ctx.constEnv cEnvExt' mat')
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) cEnvExt' cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, aEnv', mat', nextSynthId') := by
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  have hPresC := envSet_pres_const (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshC
  have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: ctx.sEnv) (Env.set ctx.cEnv outId tyVal) := by
    intro v lsh d hlv; dsimp only [lookupLogicalShape] at hlv
    by_cases heq : outId = v
    · subst heq; rw [beq_self_eq_true, ite_bt] at hlv; rcases Prod.mk.inj (Option.some.inj hlv) with ⟨rfl, rfl⟩
      exact ⟨tyVal, envSet_self .., htyShRaw, htyLog⟩
    · rw [beq_false_of_ne heq, ite_bf] at hlv; rw [hPresS v lsh d hlv]; exact hPre.envTyped v lsh d hlv
  exact ⟨hQEnvEq, ⟨cEnvExt', hNextLe,
    (fun p hm => (List.mem_cons.mp hm).elim (· ▸ hOutLt) (hPre.shapeLt p)),
    (fun p hm => (List.mem_cons.mp hm).elim (· ▸ houtPos) (hPre.posDims p)),
    hTyped', (fun v sh ws hlv => by rw [hPresC v sh ws hlv]; exact hPre.constTyped v sh ws hlv),
    hAlias', hMat', hAgree', hPresS, hPresSyn', lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS, hNodesOk⟩⟩

private theorem finishShapeExt {ctx : StepCtx} {cNodes1 : List DagAneNode} {mat' : CoreMatState} {nextSynthId' : ValueId} {cEnvExt' : Env UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hQEnvEq : mat'.qEnv = ctx.mat.qEnv) (hNextLe : ctx.nextSynthId ≤ nextSynthId')
    (hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = Env.set ctx.cEnv outId tyVal v)
    (hPresSyn' : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v)
    (hMat' : CoreMatStateValid ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) ctx.constEnv cEnvExt' mat')
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) cEnvExt' cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, mat', nextSynthId') :=
  finishShapeExtBase hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hQEnvEq hNextLe
    (coreAliasEnvValid_step hPre.aliasValid hfreshS (envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS)
      (lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS)) hAgree' hPresSyn' hMat' hNodesOk

private theorem finishShapeExtSameMat {ctx : StepCtx} {cNodes1 : List DagAneNode} {nextSynthId' : ValueId} {cEnvExt' : Env UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hNextLe : ctx.nextSynthId ≤ nextSynthId') (hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = Env.set ctx.cEnv outId tyVal v)
    (hPresSyn' : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v)
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase nextSynthId' ((outId, outLog, outDims) :: ctx.sEnv) cEnvExt' cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, nextSynthId') :=
  finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl hNextLe hAgree' hPresSyn'
    (coreMatStateValid_mono hNextLe (lookupLogicalShape_cons_pres hfreshS) (fun _ _ _ h => h) hPresSyn' hPre.matValid) hNodesOk

private theorem finishSingle {ctx : StepCtx} (cn : DagAneNode) (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims) (hCnOut : cn.outId = outId)
    (hSat : CoreNodeSatisfied (Env.set ctx.cEnv outId tyVal) cn) (hInSome : ∀ v ∈ cn.inIds, (lookupLogicalShape ctx.sEnv v).isSome = true) :
    StepPost ctx outId tyVal ([cn], (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) := by
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
  have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  refine finishShapeExtSameMat hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (Nat.le_refl _) hAgree1 hPresSyn1 (forall_mem_singleton ?_)
  refine ⟨coreNodeSatisfied_of_agree hSat (hAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
      have hs := hInSome v hv; cases hlv : lookupLogicalShape ctx.sEnv v with
      | none => rw [hlv] at hs; cases hs | some _ => exact hAgree1 v (lookupLogicalShape_lt hPre.shapeLt hlv)),
    Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hPre.baseLe, fun _ => by rw [hCnOut]; exact lookupLogicalShape_head_isSome .., fun v hv => ?_⟩
  have hs := hInSome v hv; cases hlv : lookupLogicalShape ctx.sEnv v with
  | none => rw [hlv] at hs; cases hs
  | some entry => exact ⟨Nat.lt_of_lt_of_le (lookupLogicalShape_lt hPre.shapeLt hlv) hPre.baseLe, fun _ => isSome_of_eq_some (hPresShape v entry.1 entry.2 hlv)⟩

private theorem finishSingle1In {ctx : StepCtx} {inV : ValueId} {inVLog : List Nat} {inVDims : TensorDims} (cn : DagAneNode)
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hInSh : lookupLogicalShape ctx.sEnv inV = some (inVLog, inVDims)) (hCnOut : cn.outId = outId) (hCnIn : cn.inIds = [inV])
    (hSat : CoreNodeSatisfied (Env.set ctx.cEnv outId tyVal) cn) :
    StepPost ctx outId tyVal ([cn], (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) :=
  finishSingle cn hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hCnOut hSat fun v hv => by
    rw [hCnIn, List.mem_singleton] at hv; subst hv; exact isSome_of_eq_some hInSh

private theorem finishAlias {ctx : StepCtx} {inLog : List Nat} (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hInSh : lookupLogicalShape ctx.sEnv inId = some (inLog, outDims)) (hInEnv : ctx.cEnv inId = some txVal)
    (hInLog : logicalToDims? txVal.shape = some outDims) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal htyLog ch r col = tensorValToTensorLogical outDims txVal hInLog ch r col) :
    StepPost ctx outId tyVal ([], (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId) := by
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
  exact finishShapeExtBase hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl (Nat.le_refl _)
    (coreAliasEnvValid_alias hPre.aliasValid hInSh hInEnv hInLog htyLog hPix (envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS) hPresShape)
    (envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree) hPresSyn1
    (coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSyn1 hPre.matValid) (fun _ hm => by cases hm)

private def setSynth (base : Env UInt16) (startId : ValueId) : List (TensorVal UInt16) → Env UInt16
  | [] => base
  | tv :: rest => setSynth (Env.set base startId tv) (startId + 1) rest

private theorem setSynth_lt (base : Env UInt16) : ∀ (startId : ValueId) (tvs : List (TensorVal UInt16)) {v : ValueId},
    v < startId → setSynth base startId tvs v = base v
  | _, [], _, _ => rfl
  | startId, tv :: rest, _, hv => by
    dsimp only [setSynth]; rw [setSynth_lt (Env.set base startId tv) (startId + 1) rest (Nat.lt_succ_of_lt hv)]
    exact envSet_ne base (Nat.ne_of_lt hv) tv
private theorem setSynth_at (base : Env UInt16) : ∀ (startId : ValueId) (tvs : List (TensorVal UInt16)) (k : Nat) (hk : k < tvs.length),
    setSynth base startId tvs (startId + k) = some tvs[k]
  | startId, tv :: rest, 0, _ => by
    simp only [setSynth, Nat.add_zero, List.getElem_cons_zero]
    rw [setSynth_lt (Env.set base startId tv) (startId + 1) rest (Nat.lt_succ_self startId)]; exact envSet_self base startId tv
  | startId, tv :: rest, k + 1, hk => by
    dsimp only [setSynth, List.getElem_cons_succ]
    rw [show startId + (k + 1) = (startId + 1) + k from by rw [Nat.add_assoc, Nat.add_comm 1 k]]
    exact setSynth_at (Env.set base startId tv) (startId + 1) rest k (Nat.lt_of_succ_lt_succ hk)
private theorem setSynth_at0 (base : Env UInt16) (startId : ValueId) (tv0 : TensorVal UInt16) (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: rest) startId = some tv0 := by
  have h := setSynth_at base startId (tv0 :: rest) 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at h; exact h
private theorem setSynth_at1 (base : Env UInt16) (startId : ValueId) (tv0 tv1 : TensorVal UInt16) (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: tv1 :: rest) (startId + 1) = some tv1 :=
  setSynth_at base startId (tv0 :: tv1 :: rest) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
private theorem setSynth_at2 (base : Env UInt16) (startId : ValueId) (tv0 tv1 tv2 : TensorVal UInt16) (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: tv1 :: tv2 :: rest) (startId + 2) = some tv2 :=
  setSynth_at base startId (tv0 :: tv1 :: tv2 :: rest) 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))

private theorem finishSynthChain {ctx : StepCtx} {cNodes1 : List DagAneNode} {n : Nat} (tvs : List (TensorVal UInt16))
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk ctx.synthBase (ctx.nextSynthId + n) ((outId, outLog, outDims) :: ctx.sEnv)
      (setSynth (Env.set ctx.cEnvExt outId tyVal) ctx.nextSynthId tvs) cn) :
    StepPost ctx outId tyVal (cNodes1, (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + n) :=
  finishShapeExtSameMat hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (Nat.le_add_right _ _)
    (fun v hv => by rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hv hPre.baseLe)]; exact envSet_extAgree hPre.extAgree v hv)
    (fun v hlo hhi => by rw [setSynth_lt _ _ _ hhi]; exact envSet_presSynth hOutLt v hlo hhi) hNodesOk

private theorem dagNodeOk_in_to_synth {synthBase nextSynthId outId inV : ValueId} {k n : Nat}
    {sEnv : CoreShapeEnv} {outLog inLog : List Nat} {outDims inDims : TensorDims} {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId) (hfreshS : lookupLogicalShape sEnv outId = none)
    (hInLt : inV < synthBase) (hInSh : lookupLogicalShape sEnv inV = some (inLog, inDims))
    (hkn : k < n) (hOutId : cn.outId = nextSynthId + k) (hInIds : cn.inIds = [inV]) (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv) cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.add_lt_add_left hkn nextSynthId,
    fun hc => absurd (hOutId ▸ hc) (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _))),
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hInLt hBaseLe) (Nat.le_add_right _ _),
        fun _ => isSome_of_eq_some (lookupLogicalShape_cons_pres hfreshS _ inLog inDims hInSh)⟩⟩

private theorem dagNodeOk_synth_to_synth {synthBase nextSynthId : ValueId} {j k n : Nat}
    {sEnv' : CoreShapeEnv} {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId) (hjn : j < n) (hkn : k < n) (hOutId : cn.outId = nextSynthId + k)
    (hInIds : cn.inIds = [nextSynthId + j]) (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) sEnv' cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.add_lt_add_left hkn nextSynthId,
    fun hc => absurd (hOutId ▸ hc) (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _))),
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.add_lt_add_left hjn nextSynthId, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _)))⟩⟩

private theorem dagNodeOk_synth_to_out {synthBase nextSynthId outId : ValueId} {j n : Nat}
    {sEnv : CoreShapeEnv} {outLog : List Nat} {outDims : TensorDims} {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId) (hOutLt : outId < synthBase) (hjn : j < n) (hOutId : cn.outId = outId)
    (hInIds : cn.inIds = [nextSynthId + j]) (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv) cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hOutLt hBaseLe) (Nat.le_add_right _ _),
    fun _ => by rw [hOutId]; exact lookupLogicalShape_head_isSome ..,
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.add_lt_add_left hjn nextSynthId, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _)))⟩⟩

private theorem unary_in_to_synth_ok {ctx : StepCtx} {inV : ValueId} {n : Nat} {outLog inLog : List Nat} {d outDims : TensorDims}
    {rxVal tv0 : TensorVal UInt16} {rest : List (TensorVal UInt16)} {op : DagNodeOp} {hrxLog : logicalToDims? rxVal.shape = some d}
    (hPre : StepPre ctx) (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hInLt : inV < ctx.synthBase)
    (hInSh : lookupLogicalShape ctx.sEnv inV = some (inLog, d)) (hrxEnv : ctx.cEnv inV = some rxVal)
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hn : 0 < n)
    (htv0 : tv0 = tensorToTensorVal d (fun ch r col => evalDagUnaryOp op (tensorValToTensorLogical d rxVal hrxLog ch r col))) :
    DagNodeOk ctx.synthBase (ctx.nextSynthId + n) ((outId, outLog, outDims) :: ctx.sEnv)
      (setSynth (Env.set ctx.cEnvExt outId tyVal) ctx.nextSynthId (tv0 :: rest)) (.unary inV ctx.nextSynthId d op) := by
  subst htv0
  exact dagNodeOk_in_to_synth hPre.baseLe hfreshS hInLt hInSh hn (Nat.add_zero _).symm rfl
    ⟨rxVal, _, hrxLog, logicalToDims_of_4D hPos,
      by rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hInLt hPre.baseLe), envSet_extAgree hPre.extAgree _ hInLt,
        envSet_pres_shape hfreshS _ inLog d hInSh]; exact hrxEnv,
      setSynth_at0 _ _ _ rest, fun ch r col => tensorToTensorVal_data_flatIdx4D d _ ch r col⟩

private theorem unary_synth_to_synth_ok {synthBase nextSynthId inV : ValueId} {j k n : Nat} {d : TensorDims}
    {sEnv' : CoreShapeEnv} {cEnvExt : Env UInt16} {tvs : List (TensorVal UInt16)} {tJ : Tensor UInt16 d} {op : DagNodeOp}
    (hBaseLe : synthBase ≤ nextSynthId) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hIn : inV = nextSynthId + j) (hjn : j < n) (hkn : k < n)
    (hj : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + j) = some (tensorToTensorVal d tJ))
    (hk : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + k) =
      some (tensorToTensorVal d (fun ch r col => evalDagUnaryOp op (tJ ch r col)))) :
    DagNodeOk synthBase (nextSynthId + n) sEnv' (setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs) (.unary inV (nextSynthId + k) d op) := by
  subst hIn
  exact dagNodeOk_synth_to_synth hBaseLe hjn hkn rfl rfl
    ⟨_, _, logicalToDims_of_4D hPos, logicalToDims_of_4D hPos, hj, hk, fun ch r col => by
      rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPos), tensorValToTensorLogical_tensorToTensorVal (hPos := hPos)]⟩

private theorem unary_synth_to_out_ok {synthBase nextSynthId inV : ValueId} {j n : Nat}
    {sEnv : CoreShapeEnv} {cEnvExt : Env UInt16} {outLog : List Nat} {d : TensorDims}
    {tvs : List (TensorVal UInt16)} {tJ : Tensor UInt16 d} {op : DagNodeOp} {houtLog : logicalToDims? outLog = some d}
    (hBaseLe : synthBase ≤ nextSynthId) (hOutLt : outId < synthBase) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hIn : inV = nextSynthId + j) (hjn : j < n)
    (hj : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + j) = some (tensorToTensorVal d tJ))
    (hTyEq : tyVal = tensorToTensorValLogical outLog d houtLog (fun ch r col => evalDagUnaryOp op (tJ ch r col))) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, d) :: sEnv)
      (setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs) (.unary inV outId d op) := by
  subst hIn hTyEq
  exact dagNodeOk_synth_to_out hBaseLe hOutLt hjn rfl rfl
    ⟨_, tensorToTensorValLogical outLog d houtLog (fun ch r col => evalDagUnaryOp op (tJ ch r col)),
      logicalToDims_of_4D hPos, houtLog, hj, by rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hOutLt hBaseLe)]; exact envSet_self ..,
      fun ch r col => by rw [tensorValToTensorLogical_tensorToTensorValLogical, tensorValToTensorLogical_tensorToTensorVal (hPos := hPos)]⟩

@[expose] def deqWeightAt (cin kh kw : Nat) (qWeights : QuantConvWeights) (i : Nat) : CoreQuantScalar :=
  match (generalizing := false) qWeights with
  | .pal wWidth pal codes => let code := codes.getD i 0; .deqPal wWidth code (pal.getD code.toNat 0x0000)
  | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    let stride := cin * kh * kw
    let oc := if stride == 0 then 0 else i / stride
    let sc := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
    .deqInt wKind (codes.getD i 0) (zeroPoints?.map fun zps => zps.getD oc 0) sc scalePexp forcedBiasShift?

private theorem finishQuantEnvOnly {ctx : StepCtx} {isDeq : Bool} {qShape : List Nat} {qWeights : QuantConvWeights} {qVal : TensorVal CoreQuantScalar}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (hfreshQ : lookupCoreQuant ctx.mat.qEnv outId = none)
    (hEntry : ∃ cout cin kh kw, qShape = [cout, cin, kh, kw] ∧ 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw ∧ qWeights.Valid cout cin (kh * kw) ∧
      (if isDeq then ∃ t : TensorVal CoreQuantScalar, Env.set qEnv outId qVal outId = some t ∧ t.shape = [cout, cin, kh, kw] ∧
          (∀ i : Fin (shapeProd t.shape), t.data i = deqWeightAt cin kh kw qWeights i.val)
       else Env.set qEnv outId qVal outId = some (quantWeightsToTensorVal cout cin kh kw qWeights))) :
    QuantStepPost ctx qEnv (Env.set qEnv outId qVal)
      ([], ctx.sEnv, ctx.constEnv, ctx.aEnv, { ctx.mat with qEnv := (outId, isDeq, qShape, qWeights) :: ctx.mat.qEnv }, ctx.nextSynthId) := by
  have hUnlEq : ∀ v, v ≠ outId → unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v :=
    fun v hne => by unfold unliftFp16Env; rw [envSet_ne qEnv hne qVal]
  have hPresS : ∀ v lsh d, lookupLogicalShape ctx.sEnv v = some (lsh, d) → unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v :=
    fun v _ _ hlv => hUnlEq v (fun hEq => by subst hEq; rw [hfreshS] at hlv; cases hlv)
  have hPresC : ∀ v sh ws, lookupCoreConst ctx.constEnv v = some (sh, ws) → unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v :=
    fun v _ _ hlv => hUnlEq v (fun hEq => by subst hEq; rw [hfreshC] at hlv; cases hlv)
  let cEnvExt' : Env UInt16 := fun v => if v == outId then unliftFp16Env (Env.set qEnv outId qVal) outId else ctx.cEnvExt v
  have hAgree' : ∀ v < ctx.synthBase, cEnvExt' v = unliftFp16Env (Env.set qEnv outId qVal) v := by
    intro v hv; dsimp only [cEnvExt']; by_cases hveq : v = outId
    · subst hveq; rw [beq_self_eq_true, ite_bt]
    · rw [beq_false_of_ne hveq, ite_bf, hPre.extAgree v hv, hcEnv, hUnlEq v hveq]
  have hPresSynth : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → cEnvExt' v = ctx.cEnvExt v := fun v hlo _ => by
    dsimp only [cEnvExt']; rw [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]; rfl
  have hQTyped' : CoreQuantEnvTyped ((outId, isDeq, qShape, qWeights) :: ctx.mat.qEnv) (Env.set qEnv outId qVal) := by
    intro v isDeq' qSh' qW' hlu; dsimp only [lookupCoreQuant] at hlu
    by_cases heq : outId = v
    · subst heq; rw [beq_self_eq_true, ite_bt] at hlu
      rcases Prod.mk.inj (Option.some.inj hlu) with ⟨rfl, hTail⟩; rcases Prod.mk.inj hTail with ⟨rfl, rfl⟩; exact hEntry
    · rw [beq_false_of_ne heq, ite_bf] at hlu
      exact coreQuantEnvTyped_of_agree hqtyped (fun u _ _ _ hluU => envSet_ne qEnv (fun hu => by subst hu; rw [hfreshQ] at hluU; cases hluU) qVal) v isDeq' qSh' qW' hlu
  exact ⟨hQTyped', ⟨cEnvExt', Nat.le_refl _, hPre.shapeLt, hPre.posDims,
    (fun v lsh d hlv => by rw [hPresS v lsh d hlv, ← hcEnv]; exact hPre.envTyped v lsh d hlv),
    (fun v sh ws hlv => by rw [hPresC v sh ws hlv, ← hcEnv]; exact hPre.constTyped v sh ws hlv),
    coreAliasEnvValid_of_agree (hcEnv ▸ hPre.aliasValid) hPresS,
    coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) hPresSynth hPre.matValid,
    hAgree', hPresS, hPresSynth, fun _ _ _ h => h, fun _ hm => by cases hm⟩⟩

-- ============================================================================
-- 3. Per-Op fp16 Extraction Step Soundness
-- ============================================================================

private theorem extractCoreConst_step {ctx : StepCtx} {res : CoreExtractResult} {payload : ConstPayload}
    (hNotQ : ∀ q, payload ≠ .quant q) (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals) (hopEval : coreFp16Sem.evalOp (.const payload) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .const payload, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  obtain ⟨hfreshS, hfreshC, _, hInNil, hPosDims, h2⟩ := extractCoreConst_nonQuant hNotQ hext
  subst hInNil; cases hlu
  cases hcw : constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
  | none => rw [hcw] at h2; cases h2
  | some words =>
    rw [hcw] at h2; cases h2
    change (if !outTy.hasPositiveDims then none
      else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
        | some ws => some [{ shape := outTy.shape.toList, data := fun idx => ws.getD idx.val 0x0000 }] | none => none) = some [tyVal] at hopEval
    rw [hPosDims, Bool.not_true, ite_bf, hcw] at hopEval
    have htyEq : { shape := outTy.shape.toList, data := fun idx => words.getD idx.val 0x0000 } = tyVal := (List.cons.inj (Option.some.inj hopEval)).1
    have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
    have hPresC := envSet_pres_const (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshC
    have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
    have hCTyped' : CoreConstEnvTyped ((outId, outTy.shape.toList, words) :: ctx.constEnv) (Env.set ctx.cEnv outId tyVal) := by
      intro v sh ws hlv; dsimp only [lookupCoreConst] at hlv
      by_cases heq : outId = v
      · subst heq; rw [beq_self_eq_true, ite_bt] at hlv; rcases Prod.mk.inj (Option.some.inj hlv) with ⟨rfl, rfl⟩
        exact ⟨constPayloadToF16Words?_size hcw, tyVal, envSet_self .., htyShRaw, fun _ => by subst htyEq; rfl⟩
      · rw [beq_false_of_ne heq, ite_bf] at hlv; rw [hPresC v sh ws hlv]; exact hPre.constTyped v sh ws hlv
    have hPresConst : ∀ v sh ws, lookupCoreConst ctx.constEnv v = some (sh, ws) →
        lookupCoreConst ((outId, outTy.shape.toList, words) :: ctx.constEnv) v = some (sh, ws) := fun v _ _ hlv => by
      dsimp only [lookupCoreConst]; rw [beq_false_of_ne (fun h => by subst h; rw [hfreshC] at hlv; cases hlv)]; exact hlv
    exact ⟨rfl, ⟨Env.set ctx.cEnvExt outId tyVal, Nat.le_refl _, hPre.shapeLt, hPre.posDims,
      (fun v lsh d hlv => by rw [hPresS v lsh d hlv]; exact hPre.envTyped v lsh d hlv), hCTyped',
      coreAliasEnvValid_const hPre.aliasValid hPresS,
      coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) hPresConst hPresSyn1 hPre.matValid,
      envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree, hPresS, hPresSyn1, fun _ _ _ h => h, fun _ hm => by cases hm⟩⟩

private def evalCoreUnaryBody (uop : ElemUnaryOp) (txVal : TensorVal UInt16)
    (outTy : TensorType) (outD : TensorDims) (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hsh : txVal.shape = outTy.shape.toList) : Option (List (TensorVal UInt16)) :=
  have tx := tensorValToTensorLogical outD txVal (hsh ▸ hOut)
  match coreUnaryToDagOp? uop with
  | some dagOp =>
    some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col => evalDagUnaryOp dagOp (tx ch r col))]
  | none => match uop with
    | .log => match extractNeActOp? (.lut .log2) with
      | some log2Act =>
        some [tensorToTensorValLogical outTy.shape.toList outD hOut
          (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2))
            (evalDagUnaryOp (.neAct log2Act) (tx ch r col)))]
      | none => none
    | .softplus => match extractNeActOp? (.lut .exp), extractNeActOp? (.lut .log2) with
      | some expAct, some log2Act =>
        some [tensorToTensorValLogical outTy.shape.toList outD hOut
          (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2))
            (evalDagUnaryOp (.neAct log2Act)
              (evalDagUnaryOp (.peChain none (some f16PosOne) none)
                (evalDagUnaryOp (.neAct expAct) (tx ch r col)))))]
      | _, _ => none
    | _ => none

private theorem evalCoreUnaryVal_eq {uop : ElemUnaryOp} {txVal : TensorVal UInt16}
    {outTy : TensorType} {inDims : TensorDims}
    (hFp16 : outTy.dtype = .fp16) (hOutLog : logicalToDims? outTy.shape.toList = some inDims)
    (hTxShOut : txVal.shape = outTy.shape.toList) :
    evalCoreUnaryVal uop txVal outTy = evalCoreUnaryBody uop txVal outTy inDims hOutLog hTxShOut := by
  unfold evalCoreUnaryVal
  rw [bne_fp16_false hFp16, ite_bf]
  have hRed := eq_of_opt_dep hOutLog (fun o ho =>
    match (generalizing := false) hOut : o with
    | none => none
    | some outD =>
      if hsh : txVal.shape = outTy.shape.toList then evalCoreUnaryBody uop txVal outTy outD (ho.trans hOut) hsh
      else none)
  refine hRed.trans ?_
  dsimp only; rw [dite_t hTxShOut]

private theorem extractCoreElemUnary_step {ctx : StepCtx} {res : CoreExtractResult}
    {uop : ElemUnaryOp}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemUnary uop) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .elemUnary uop, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, inId, inLog, inDims, hOutLog, houtPos, rfl, hinSh, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨hdeq, hext⟩ := option_ite_none_some hext1; clear hext1
  have hLogEq : inLog = outTy.shape.toList := eq_of_bne_false (bor_l hdeq)
  have hdeq' : inDims = outDims := tensorDims_eq_of_bne_false (bor_r hdeq)
  subst hdeq'
  have htyLog : logicalToDims? tyVal.shape = some inDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  obtain ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, _, hrxLog, hRInSh, hrxEnv, hRPix, hRInLt⟩ := resolve_in_val hPre hinSh
  have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
  have hEv := (evalCoreUnaryVal_eq hFp16 hOutLog (htxSh.trans hLogEq)).symm.trans hopEval
  dsimp only [evalCoreUnaryBody] at hEv
  clear hlu hopEval hFp16 hdeq htxEnv hinSh
  cases hdu : coreUnaryToDagOp? uop with
  | some dagOp =>
    rw [hdu] at hext hEv; cases hext
    have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hEv)).1
    exact finishSingle1In (.unary (resolveAlias ctx.aEnv inId) outId inDims dagOp)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
      ⟨rxVal, tyVal, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hrxEnv,
        envSet_self .., fun ch r col => by subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix]⟩
  | none =>
    rw [hdu] at hext hEv; dsimp only at hext hEv
    cases uop with
    | log =>
      cases hLog2 : extractNeActOp? (.lut .log2) with
      | none => rw [hLog2] at hext; cases hext
      | some log2Act =>
        rw [hLog2] at hext hEv; cases hext
        have hTyEv : _ = tyVal := (List.cons.inj (Option.some.inj hEv)).1
        let t0 : Tensor UInt16 inDims := fun ch r col =>
          evalDagUnaryOp (.neAct log2Act) (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
        have hTyEq : tyVal = tensorToTensorValLogical outTy.shape.toList inDims hOutLog
            (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2)) (t0 ch r col)) :=
          hTyEv.symm.trans (congrArg (tensorToTensorValLogical outTy.shape.toList inDims hOutLog)
            (by funext ch r col; dsimp only [t0]; rw [hRPix]))
        refine finishSynthChain (n := 1) [tensorToTensorVal inDims t0]
          hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
        · exact unary_in_to_synth_ok hPre hfreshS hRInLt hRInSh hrxEnv houtPos Nat.zero_lt_one rfl
        · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos (Nat.add_zero _).symm Nat.zero_lt_one
            (setSynth_at0 _ _ _ []) hTyEq
    | softplus =>
      cases hExp : extractNeActOp? (.lut .exp) with
      | none => rw [hExp] at hext; cases hext
      | some expAct =>
        cases hLog2 : extractNeActOp? (.lut .log2) with
        | none => rw [hExp, hLog2] at hext; cases hext
        | some log2Act =>
          rw [hExp, hLog2] at hext hEv; cases hext
          have hTyEv : _ = tyVal := (List.cons.inj (Option.some.inj hEv)).1
          let t0 : Tensor UInt16 inDims := fun ch r col =>
            evalDagUnaryOp (.neAct expAct) (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
          let t1 : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp (.peChain none (some f16PosOne) none) (t0 ch r col)
          let t2 : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp (.neAct log2Act) (t1 ch r col)
          have hTyEq : tyVal = tensorToTensorValLogical outTy.shape.toList inDims hOutLog
              (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2)) (t2 ch r col)) :=
            hTyEv.symm.trans (congrArg (tensorToTensorValLogical outTy.shape.toList inDims hOutLog)
              (by funext ch r col; dsimp only [t2, t1, t0]; rw [hRPix]))
          refine finishSynthChain (n := 3)
            [tensorToTensorVal inDims t0, tensorToTensorVal inDims t1, tensorToTensorVal inDims t2]
            hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact unary_in_to_synth_ok hPre hfreshS hRInLt hRInSh hrxEnv houtPos (Nat.zero_lt_succ _) rfl
          · exact unary_synth_to_synth_ok hPre.baseLe houtPos (Nat.add_zero _).symm (Nat.zero_lt_succ _)
              (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (setSynth_at0 _ _ _ _) (setSynth_at1 _ _ _ _ _)
          · exact unary_synth_to_synth_ok hPre.baseLe houtPos rfl (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at1 _ _ _ _ _) (setSynth_at2 _ _ _ _ _ [])
          · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos rfl
              (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at2 _ _ _ _ _ []) hTyEq
    | abs | neg | square | scalarAdd _ | scalarSub _ | scalarRSub _ | scalarMul _ | scalarDiv _ | linearAct _ _ =>
      cases hext

private theorem extractCoreLut_step {ctx : StepCtx} {res : CoreExtractResult} {act : NeActSpec}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.lut act) inVals [outTy] = some [tyVal]) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .lut act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  rcases ins with _ | ⟨inId, _ | _⟩ <;> try cases hext1
  dsimp only at hext1; revert hext1
  cases hinSh : lookupLogicalShape ctx.sEnv inId with
  | none => intro hext1; cases hext1
  | some inEntry =>
    rcases inEntry with ⟨inLog, inDims⟩
    cases hact : extractNeActOp? act with
    | none => intro hext1; cases hext1
    | some actOp =>
      intro hext1; obtain ⟨hdeq, hext⟩ := option_ite_none_some hext1; clear hext1
      have hLogEq : inLog = outTy.shape.toList := eq_of_bne_false (bor_l hdeq)
      have hdeq' : inDims = outDims := tensorDims_eq_of_bne_false (bor_r hdeq)
      subst hdeq'; cases hext
      have htyLog : logicalToDims? tyVal.shape = some inDims := htyShRaw ▸ hOutLog
      obtain ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, _, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ := resolve_in_val hPre hinSh
      have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
      change (if outTy.dtype != .fp16 then none
        else match extractNeActOp? act, hOut : logicalToDims? outTy.shape.toList with
          | some actOp', some outD =>
            if hsh : txVal.shape = outTy.shape.toList then
              some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col => actOp'.eval (tensorValToTensorLogical outD txVal (hsh ▸ hOut) ch r col))]
            else none
          | _, _ => none) = some [tyVal] at hopEval
      rw [bne_fp16_false hFp16, ite_bf] at hopEval
      have hRed := eq_of_opt2_dep hact hOutLog (fun o1 o2 ho2 =>
        match (generalizing := false) o1, hOut : o2 with
        | some actOp', some outD =>
          if hsh : txVal.shape = outTy.shape.toList then
            some [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) (fun ch r col => actOp'.eval (tensorValToTensorLogical outD txVal (hsh ▸ (ho2.trans hOut)) ch r col))]
          else none
        | _, _ => none)
      have hopEval' : _ = some [tyVal] := hRed.symm.trans hopEval
      dsimp only at hopEval'; rw [dite_t (htxSh.trans hLogEq)] at hopEval'
      have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval')).1
      exact finishSingle1In (.unary (resolveAlias ctx.aEnv inId) outId inDims (.neAct actOp))
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rLogSh inDims hRInSh]; exact hrxEnv,
          envSet_self .., fun ch r col => by subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix ch r col]; rfl⟩

private theorem extractCoreConstBinary?_qEnv_eq {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat}
    {outDims xDims : TensorDims} {cSh : List Nat} {cWords : Array UInt16} {constOnLeft : Bool} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId = some (nds, mat', nextSynthId')) :
    mat'.qEnv = mat.qEnv := by
  unfold extractCoreConstBinary? at h
  have h1 := opt_guard_f (opt_guard_f h); clear h; revert h1
  cases alignToLogical? xLog outLog with
  | none => intro h1; cases h1
  | some _ =>
    cases alignToLogical? cSh outLog with
    | none => intro h1; cases h1
    | some cDims =>
      intro h1; have h2 := opt_guard_f (opt_guard_f h1); clear h1; revert h2
      cases (if outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div) then uniformFiniteF16? cWords else none) with
      | some _ =>
        intro h2; cases bop with
        | add | mul => exact snd1_qEnv_of_some (opt_guard_t h2) Eq.symm
        | sub => cases constOnLeft <;> exact snd1_qEnv_of_some (opt_guard_t h2) Eq.symm
        | div => revert h2; cases extractNeActOp? (.lut .inverse) with
          | none => intro h2; cases h2 | some _ => intro h2; cases constOnLeft <;> exact snd1_qEnv_of_some (opt_guard_t h2) Eq.symm
        | max | min => cases h2
      | none =>
        intro h2; have h3 := opt_guard_f h2; clear h2; revert h3
        cases coreBinaryToPeBinOp? bop with
        | some _ => intro h3; rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj h3)).2).1]; exact bindStaticConst_qEnv mat cId cDims cWords nextSynthId
        | none => cases extractNeActOp? (.lut .inverse) with
          | none => intro h3; cases h3
          | some _ => intro h3; rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj h3)).2).1]; exact bindStaticConst_qEnv mat cId cDims cWords nextSynthId

private theorem alignToLogical_of_bne_false {l outLog : List Nat} {d0 : TensorDims} (h : (alignToLogical? l outLog != some d0) = false) :
    alignToLogical? l outLog = some d0 := by
  cases ha : alignToLogical? l outLog with
  | none => rw [ha] at h; cases h
  | some d =>
    rw [ha] at h; cases hb : (d == d0) with
    | true => rw [tensorDims_eq_of_beq hb]
    | false => have hne : (some d != some d0) = true := by change (!(d == d0)) = true; rw [hb]; rfl
               rw [hne] at h; cases h

private theorem extractCoreElemBinary_const_finish {ctx : StepCtx} {res : CoreExtractResult} {bop : ElemBinaryOp}
    {outId xId cId : ValueId} {xLog cSh : List Nat} {xDims outDims : TensorDims} {cWords : Array UInt16} {constOnLeft : Bool}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (hfp16 : outTy.dtype = .fp16)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyShRaw : tyVal.shape = outTy.shape.toList) (hxSh : lookupLogicalShape ctx.sEnv xId = some (xLog, xDims))
    (hCLu : lookupCoreConst ctx.constEnv cId = some (cSh, cWords))
    (hlu : lookupAll ctx.cEnv (if constOnLeft then [cId, xId] else [xId, cId]) = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemBinary bop) inVals [outTy] = some [tyVal])
    (hext : (extractCoreConstBinary? bop outId outTy.shape.toList outDims
        (resolveAlias ctx.aEnv xId) xLog xDims cId cSh cWords constOnLeft ctx.mat ctx.nextSynthId).map
      (fun (nds, mat1, nid1) => (nds, (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, mat1, nid1)) = some res) :
    StepPost ctx outId tyVal res := by
  simp only [Option.map_eq_some_iff] at hext; rcases hext with ⟨⟨nodes, mat1, nid1⟩, hCb, rfl⟩
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
  obtain ⟨_, tcVal, htcEnv, htcSh, htcData⟩ := hPre.constTyped cId cSh cWords hCLu
  have hInEq : inVals = if constOnLeft then [tcVal, txVal] else [txVal, tcVal] := by
    cases constOnLeft; exact lookupAll_pair hlu htxEnv htcEnv; exact lookupAll_pair hlu htcEnv htxEnv
  subst hInEq
  obtain ⟨cEnvExt', hNextLe, hAgree', hPresSyn', hMatValid', hNodesSat⟩ :=
    extractCoreConstBinary_step (constOnLeft := constOnLeft)
      hPre.baseLe hOutLt hfreshS hRXSh hCLu hPre.shapeLt hPre.posDims hPre.envTyped houtPos rfl hOutLog hfp16
      hrxEnv hrxLog htxSh htxLog hRXPix htcEnv htcSh htcData htyLog hPre.extAgree
      (envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS)
      (lookupLogicalShape_cons_pres (outLog := outTy.shape.toList) (outDims := outDims) hfreshS)
      hPre.matValid hCb (by cases constOnLeft <;> exact hopEval)
  exact finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog
    (extractCoreConstBinary?_qEnv_eq hCb) hNextLe hAgree' hPresSyn' hMatValid'
    (fun cn hcn => have hS := hNodesSat cn hcn; ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2⟩)

private theorem extractCoreElemBinary_step {ctx : StepCtx} {res : CoreExtractResult}
    {bop : ElemBinaryOp}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemBinary bop) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .elemBinary bop, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hfp16, outDims, hOutLog, houtPos, hext1⟩ :=
    fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  let outLog := outTy.shape.toList
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩ <;> try cases hext1
  dsimp only at hext1; revert hext1
  cases hxSh : lookupLogicalShape ctx.sEnv xId with
  | some xEntry =>
    rcases xEntry with ⟨xLog, xDims⟩
    cases hzSh : lookupLogicalShape ctx.sEnv zId with
    | some zEntry =>
      rcases zEntry with ⟨zLog, zDims⟩; intro hext1
      obtain ⟨hCondF, hext⟩ := option_ite_none_some hext1; clear hext1
      obtain ⟨h2, hAlignX, hAlignZ, hbc⟩ := bor4 hCondF; clear hCondF
      have hMaxLen : max xLog.length zLog.length = outLog.length := eq_of_bne_false (bor_l (bor_l h2))
      have hAlignX : alignToLogical? xLog outLog = some xDims := alignToLogical_of_bne_false hAlignX
      have hAlignZ : alignToLogical? zLog outLog = some zDims := alignToLogical_of_bne_false hAlignZ
      have hbc : bcastCompatible xDims zDims outDims = true := eq_true_of_not_eq_false hbc
      clear h2
      obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, hXLt⟩ :=
        resolve_in_val hPre hxSh
      obtain ⟨tzVal, rzVal, rzLog, htzEnv, htzSh, htzLog, hrzLog, hRZSh, hrzEnv, hRZPix, hZLt⟩ :=
        resolve_in_val hPre hzSh
      have hInEq := lookupAll_pair hlu htxEnv htzEnv; subst hInEq
      have hxp := logicalToDims_pos htxLog; have hzp := logicalToDims_pos htzLog
      have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) := shapeProd_of_logicalToDims htxLog
      have hZProd : shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) := shapeProd_of_logicalToDims htzLog
      obtain ⟨houtEq, hbx, hbz⟩ := bcastCompatible_props hxp hzp hbc
      have hcond : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) ∧
          shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) ∧
          outDims = bcastDims xDims zDims := ⟨hXProd, hZProd, houtEq⟩
      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
      have hAlignX' : alignToLogical? txVal.shape outTy.shape.toList = some xDims := htxSh.symm ▸ hAlignX
      have hAlignZ' : alignToLogical? tzVal.shape outTy.shape.toList = some zDims := htzSh.symm ▸ hAlignZ
      have hMaxF : (max txVal.shape.length tzVal.shape.length != outTy.shape.toList.length) = false := by
        rw [htxSh, htzSh, hMaxLen]; exact bne_self_eq_false _
      change evalCoreBinaryVal bop txVal tzVal outTy = some [tyVal] at hopEval
      unfold evalCoreBinaryVal at hopEval; dsimp only at hopEval
      rw [bne_fp16_false hfp16, ite_bf, hMaxF, ite_bf] at hopEval
      have hRed := eq_of_opt_dep hOutLog (fun o ho =>
        match (generalizing := false) hOut : o with
        | none => none
        | some outD =>
          match (generalizing := false) alignToLogical? txVal.shape outTy.shape.toList,
                alignToLogical? tzVal.shape outTy.shape.toList with
          | some dx, some dz =>
            if h : shapeProd txVal.shape = dx.c * (dx.h * dx.w) ∧
                   shapeProd tzVal.shape = dz.c * (dz.h * dz.w) ∧
                   outD = bcastDims dx dz then
              if hb : BcastValid dx outD ∧ BcastValid dz outD then
                let tx := tensorValToTensorAligned dx txVal h.1
                let tz := tensorValToTensorAligned dz tzVal h.2.1
                match (generalizing := false) coreBinaryToPeBinOp? bop with
                | some peBin =>
                  some [tensorToTensorValLogical outTy.shape.toList outD (ho.trans hOut)
                    (fun ch r col => peF16Binary (peBinOpToMachine peBin) (tx.bget hb.1 ch r col) (tz.bget hb.2 ch r col))]
                | none =>
                  match (generalizing := false) extractNeActOp? (.lut .inverse) with
                  | some invAct =>
                    some [tensorToTensorValLogical outTy.shape.toList outD (ho.trans hOut)
                      (fun ch r col => peF16Binary .mul (tx.bget hb.1 ch r col) (invAct.eval (tz.bget hb.2 ch r col)))]
                  | none => none
              else none
            else none
          | _, _ => none)
      have hopEval' : _ = some [tyVal] := hRed.symm.trans hopEval
      dsimp only at hopEval'; rw [hAlignX', hAlignZ'] at hopEval'; dsimp only at hopEval'
      rw [dite_t hcond, dite_t hb] at hopEval'
      have hAlignedXEq : tensorValToTensorAligned xDims txVal hXProd =
          tensorValToTensorLogical xDims rxVal hrxLog := by funext ch r col; exact (hRXPix ch r col).symm
      have hAlignedZEq : tensorValToTensorAligned zDims tzVal hZProd =
          tensorValToTensorLogical zDims rzVal hrzLog := by funext ch r col; exact (hRZPix ch r col).symm
      clear hopEval hRed hlu hfp16 hMaxLen hMaxF hAlignX hAlignZ hAlignX' hAlignZ' hbc hxp houtEq hxSh hzSh htxEnv htzEnv htxSh htzSh htxLog htzLog hRXPix hRZPix
      cases hbin : coreBinaryToPeBinOp? bop with
      | some peBin =>
        rw [hbin] at hext hopEval'; cases hext
        have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval')).1
        refine finishSingle (.binary (resolveAlias ctx.aEnv xId) (resolveAlias ctx.aEnv zId) outId xDims zDims outDims peBin false)
          hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl ?_
          (forall_mem_pair (isSome_of_eq_some hRXSh) (isSome_of_eq_some hRZSh))
        exact ⟨rfl, rxVal, rzVal, tyVal, hrxLog, hrzLog, htyLog, hbx, hbz,
          by rw [hPresS _ rxLog xDims hRXSh]; exact hrxEnv,
          by rw [hPresS _ rzLog zDims hRZSh]; exact hrzEnv,
          envSet_self .., fun ch r col => by
            subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hAlignedXEq, hAlignedZEq]⟩
      | none =>
        rw [hbin] at hext hopEval'; dsimp only at hext hopEval'
        cases hInv : extractNeActOp? (.lut .inverse) with
        | none => rw [hInv] at hext; cases hext
        | some invAct =>
          rw [hInv] at hext hopEval'; cases hext
          have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval')).1
          let tInv : TensorVal UInt16 := tensorToTensorVal zDims
            (fun ch r col => invAct.eval (tensorValToTensorLogical zDims rzVal hrzLog ch r col))
          have hTInvLog : logicalToDims? tInv.shape = some zDims := logicalToDims_of_4D hzp
          have hXLt0 : resolveAlias ctx.aEnv xId < ctx.nextSynthId := Nat.lt_of_lt_of_le hXLt hPre.baseLe
          have hOutLt0 : outId < ctx.nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.baseLe
          refine finishSynthChain (n := 1) [tInv] hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
          · exact unary_in_to_synth_ok hPre hfreshS hZLt hRZSh hrzEnv hzp Nat.zero_lt_one rfl
          · refine ⟨⟨rfl, rxVal, tInv, tyVal, hrxLog, hTInvLog, htyLog, hbx, hbz,
                by rw [setSynth_lt _ _ _ hXLt0, hAgree1 _ hXLt, hPresS _ rxLog xDims hRXSh]; exact hrxEnv,
                setSynth_at0 _ _ tInv [],
                by rw [setSynth_lt _ _ _ hOutLt0]; exact envSet_self ..,
                fun ch r col => by
                  subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical, hAlignedXEq, hAlignedZEq]
                  have hInvBget : (tensorValToTensorLogical zDims tInv hTInvLog).bget hbz ch r col =
                      invAct.eval ((tensorValToTensorLogical zDims rzVal hrzLog).bget hbz ch r col) := by
                    unfold Tensor.bget; exact tensorToTensorVal_data_flatIdx4D zDims _ _ _ _
                  rw [hInvBget]; rfl⟩,
              Nat.lt_succ_of_lt hOutLt0, fun _ => lookupLogicalShape_head_isSome ..,
              forall_mem_pair
                ⟨Nat.lt_succ_of_lt hXLt0, fun _ => isSome_of_eq_some (hPresShape _ rxLog xDims hRXSh)⟩
                ⟨Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hPre.baseLe)⟩⟩
    | none =>
      cases hCLu : lookupCoreConst ctx.constEnv zId with
      | none => intro hext1; cases hext1
      | some cPair =>
        rcases cPair with ⟨cSh, cWords⟩; intro hext1
        exact extractCoreElemBinary_const_finish (constOnLeft := false) hPre hOutLt hfreshS hfreshC
          hfp16 hOutLog houtPos htyShRaw hxSh hCLu hlu hopEval hext1
  | none =>
    cases hzSh : lookupLogicalShape ctx.sEnv zId with
    | none => intro hext1; cases hext1
    | some zEntry =>
      rcases zEntry with ⟨zLog, zDims⟩
      cases hCLu : lookupCoreConst ctx.constEnv xId with
      | none => intro hext1; cases hext1
      | some cPair =>
        rcases cPair with ⟨cSh, cWords⟩; intro hext1
        exact extractCoreElemBinary_const_finish (constOnLeft := true) hPre hOutLt hfreshS hfreshC
          hfp16 hOutLog houtPos htyShRaw hzSh hCLu hlu hopEval hext1

private theorem extractCoreConv_finish {ctx : StepCtx} {res : CoreExtractResult}
    {xId : ValueId} {kh kw sh sw pt pl : Nat} {pads : Array Nat} {groups : Nat} {isDw : Bool}
    {act : Conv.ConvActivation} {actDesc : ConvActDesc} {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {twVal : TensorVal UInt16} {tbVal? : Option (TensorVal UInt16)} {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims} (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (hFp16 : outTy.dtype = .fp16) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hact : extractConvAct? act = some actDesc) (hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true)
    (hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups = some (pt, pl, isDw))
    (hRXSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv xId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hBRel : match bWords?, tbVal? with
      | none, none => True | some bWords, some tbVal => tbVal.shape = [outDims.c] ∧ bWords.size = outDims.c ∧ ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000 | _, _ => False)
    (hExtB : (if (effectiveConvBias? outDims.c bWords? actDesc).isSome then
        some ([DagAneNode.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc],
          (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) else none) = some res)
    (hConvEv : evalCoreConvVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some [tyVal]) : StepPost ctx outId tyVal res := by
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  cases hEff : effectiveConvBias? outDims.c bWords? actDesc with
  | none => rw [hEff] at hExtB; cases hExtB
  | some effBias? =>
    rw [hEff] at hExtB; dsimp only [Option.isSome_some] at hExtB; rw [ite_bt] at hExtB; cases hExtB
    unfold evalCoreConvVal at hConvEv; rw [bne_fp16_false hFp16, hPairTx, Bool.not_true, Bool.or_self, ite_bf] at hConvEv
    have hRed := eq_of_opt3_dep htxLog hOutLog hact (fun o1 ho1 o2 ho2 o3 =>
      match (generalizing := false) hIn : o1, hOut : o2, o3 with
      | some inD, some outD, some actD =>
        match checkCoreConvGeom? inD outD kh kw sh sw pads groups with
        | some (pt', pl', isDw') =>
          if coreConvWBShapeOk twVal tbVal? inD.c outD.c kh kw isDw' then
            let cinW := if isDw' then 1 else inD.c
            let tx := tensorValToTensorLogical inD txVal (ho1.trans hIn)
            let readIn (ch y x : Nat) : UInt16 := if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
            let weightAt (oc ci tp : Nat) : UInt16 := let idx := (oc * cinW + ci) * (kh * kw) + tp; if hi : idx < shapeProd twVal.shape then twVal.data ⟨idx, hi⟩ else 0x0000
            let bW? : Option (Array UInt16) := tbVal?.map fun (b : TensorVal UInt16) => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
            match effectiveConvBias? outD.c bW? actD with
            | none => none
            | some eb? => some [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) (fun ch r col =>
                actD.eval (evalNeConvPixel inD.h inD.w cinW kh kw sh sw pt' pl' isDw' readIn weightAt (fun oc => match eb? with | none => 0x0000 | some b => b.getD oc 0x0000) ch.val r.val col.val))]
          else none
        | none => none
      | _, _, _ => none)
    have hConvEv' : _ = some [tyVal] := hRed.symm.trans hConvEv; dsimp only at hConvEv'
    have hBiasMap : (tbVal?.map fun b => Array.ofFn fun (i : Fin outDims.c) => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) = bWords? := by
      cases bWords? <;> cases tbVal? <;> first | rfl | exact False.elim hBRel | exact congrArg some (bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2)
    have hWbOk : coreConvWBShapeOk twVal tbVal? inDims.c outDims.c kh kw isDw = true := by
      dsimp only [coreConvWBShapeOk]
      cases bWords? <;> cases tbVal? <;> first | exact False.elim hBRel | (dsimp only; rw [htwSh', beq_self_eq_true]; rfl) | (dsimp only; rw [htwSh', hBRel.1, beq_self_eq_true, beq_self_eq_true]; rfl)
    rw [hGeom] at hConvEv'; dsimp only at hConvEv'; rw [hWbOk, ite_bt, hBiasMap, hEff] at hConvEv'; dsimp only at hConvEv'
    have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hConvEv')).1
    exact finishSingle1In (.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRXSh rfl rfl
      ⟨effBias?, by rw [Nat.mul_one]; exact hEff, rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rxLog inDims hRXSh]; exact hrxEnv,
        envSet_self .., fun ch r col => by
          subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical]
          simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
          exact conv_pixel_eq (bWords? := effBias?) htwSh' htwData hRXPix ch r col⟩

private inductive ConvExtractArm
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId)
    (outId : ValueId) (outTy : TensorType) (outDims : TensorDims)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (actDesc : ConvActDesc)
    (xId wId : ValueId) (bId? : Option ValueId) (inLog : List Nat) (inDims : TensorDims)
    (res : CoreExtractResult) : Prop where
  | fp16 (wShape : List Nat) (wWords : Array UInt16) (hwLu : lookupCoreConst constEnv wId = some (wShape, wWords))
      (hPairOk : convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups = true)
      (pt pl : Nat) (isDw : Bool) (hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups = some (pt, pl, isDw))
      (hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw])
      (bWords? : Option (Array UInt16))
      (hBiasInfo : match bId?, bWords? with
        | none, none => True | some bId, some bWords => lookupCoreConst constEnv bId = some ([outDims.c], bWords) | _, _ => False)
      (hExtB : (if (effectiveConvBias? outDims.c bWords? actDesc).isSome then
          some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc],
            (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
        else none) = some res)
  | quant (hwNone : lookupCoreConst constEnv wId = none)
      (wShape : List Nat) (qWeights : QuantConvWeights) (hQLu : lookupCoreQuant mat.qEnv wId = some (true, wShape, qWeights))
      (hGrp1 : groups = 1) (hSh1 : sh = 1) (hSw1 : sw = 1)
      (hKwKh : (!((kh == 1 && kw == 1) || (kh == 3 && kw == 3))) = false)
      (hActSup : actDesc.quantSupported qWeights.isPalette = true)
      (hPairOk : (!convShapePairOk inLog outTy.shape.toList kh kw 1 1 pads 1) = false)
      (hwShEq : wShape = [outDims.c, inDims.c, kh, kw])
      (pt pl : Nat) (hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 = some (pt, pl, false))
      (bWords? : Option (Array UInt16))
      (hBiasInfo : match bId?, bWords? with
        | none, none => True | some bId, some bWords => lookupCoreConst constEnv bId = some ([outDims.c], bWords) | _, _ => False)
      (hbOk : neConvQuantBiasOk qWeights outDims.c bWords? = true)
      (hRes : res = ([DagAneNode.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc],
        (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId))

private inductive ConvExtractCases
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId)
    (ins : List ValueId) (outId : ValueId) (outTy : TensorType)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (act : Conv.ConvActivation)
    (res : CoreExtractResult) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (hFp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
      (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
      (xId wId : ValueId) (bId? : Option ValueId)
      (hIns : ins = bId?.elim [xId, wId] (fun b => [xId, wId, b])) (hBias : hasBias = bId?.isSome)
      (inLog : List Nat) (inDims : TensorDims) (hxSh : lookupLogicalShape sEnv xId = some (inLog, inDims))
      (actDesc : ConvActDesc) (hAct : extractConvAct? act = some actDesc)
      (arm : ConvExtractArm sEnv constEnv aEnv mat nextSynthId outId outTy outDims kh kw sh sw pads groups actDesc xId wId bId? inLog inDims res)

private theorem extractCoreConv_unpack {res : CoreExtractResult} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {mat : CoreMatState} {nextSynthId : ValueId} {kh kw sh sw : Nat} {pads : Array Nat}
    {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation}
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    ConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hasBias act res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
  have hBody : ∀ (xId wId : ValueId) (bId? : Option ValueId), ins = bId?.elim [xId, wId] (fun b => [xId, wId, b]) → hasBias = bId?.isSome →
      (match lookupLogicalShape sEnv xId with
        | none => none
        | some (inLog, inDims) => match lookupCoreConst constEnv wId with
          | some (wShape, wWords) => match extractConvAct? act with
            | none => none
            | some actDesc =>
              if !convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups then none
              else match checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                | none => none
                | some (pt, pl, isDw) =>
                  if wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw] then none
                  else match bId? with
                    | none => if (effectiveConvBias? outDims.c none actDesc).isSome then
                        some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc],
                          (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                    | some bId => match lookupCoreConst constEnv bId with
                      | some (bShape, bWords) => if bShape != [outDims.c] then none
                        else if (effectiveConvBias? outDims.c (some bWords) actDesc).isSome then
                          some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc],
                            (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                      | none => none
          | none => match lookupCoreQuant mat.qEnv wId, extractConvAct? act with
            | some (true, wShape, qWeights), some actDesc =>
              if groups != 1 || sh != 1 || sw != 1 || !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) ||
                 !actDesc.quantSupported qWeights.isPalette || !convShapePairOk inLog outTy.shape.toList kh kw 1 1 pads 1 ||
                 wShape != [outDims.c, inDims.c, kh, kw] then none
              else match checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with
                | some (pt, pl, false) => match bId? with
                  | none => some ([DagAneNode.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights none actDesc],
                      (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
                  | some bId => match lookupCoreConst constEnv bId with
                    | some (bShape, bWords) => if bShape == [outDims.c] && neConvQuantBiasOk qWeights outDims.c (some bWords) then
                        some ([DagAneNode.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights (some bWords) actDesc],
                          (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                    | none => none
                | _ => none
            | _, _ => none) = some res →
      ConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hasBias act res := by
    intro xId wId bId? hIns hBias h; revert h
    cases hxSh : lookupLogicalShape sEnv xId with
    | none => intro h; cases h
    | some inEntry =>
      rcases inEntry with ⟨inLog, inDims⟩
      cases hwLu : lookupCoreConst constEnv wId with
      | some wPair =>
        rcases wPair with ⟨wShape, wWords⟩
        cases hAct : extractConvAct? act with
        | none => intro h; cases h
        | some actDesc =>
          intro h; obtain ⟨hPairF, h2⟩ := option_ite_none_some h; clear h; revert h2
          cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
          | none => intro h2; cases h2
          | some gT =>
            rcases gT with ⟨pt, pl, isDw⟩; intro h2; obtain ⟨hwShF, hB⟩ := option_ite_none_some h2; clear h2
            refine .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId bId? hIns hBias inLog inDims hxSh actDesc hAct ?_
            cases bId? with
            | none => exact .fp16 wShape wWords hwLu (eq_true_of_not_eq_false hPairF) pt pl isDw hGeom (eq_of_bne_false hwShF) none trivial hB
            | some bId =>
              dsimp only at hB; revert hB; cases hbLu : lookupCoreConst constEnv bId with
              | none => intro hB; cases hB
              | some bPair =>
                rcases bPair with ⟨bShape, bWords⟩; intro hB; obtain ⟨hbShF, hB'⟩ := option_ite_none_some hB; clear hB
                exact .fp16 wShape wWords hwLu (eq_true_of_not_eq_false hPairF) pt pl isDw hGeom (eq_of_bne_false hwShF) (some bWords) (eq_of_bne_false hbShF ▸ hbLu) hB'
      | none =>
        cases hQLu : lookupCoreQuant mat.qEnv wId with
        | none => intro h; cases h
        | some qEntry =>
          rcases qEntry with ⟨isDeqW, wShape, qWeights⟩
          cases isDeqW with
          | false => intro h; cases h
          | true =>
            cases hAct : extractConvAct? act with
            | none => intro h; cases h
            | some actDesc =>
              intro h; obtain ⟨hCond, h2⟩ := option_ite_none_some h; clear h
              obtain ⟨h3, hActSupF, hPairOk, hwShF⟩ := bor4 hCond; obtain ⟨hGrpF, hShF, hSwF, hKwKh⟩ := bor4 h3; clear hCond h3
              revert h2; cases hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with
              | none => intro h2; cases h2
              | some gT =>
                rcases gT with ⟨pt, pl, isDw⟩; cases isDw with
                | true => intro h2; cases h2
                | false =>
                  intro h2; refine .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId bId? hIns hBias inLog inDims hxSh actDesc hAct ?_
                  cases bId? with
                  | none =>
                    exact .quant hwLu wShape qWeights hQLu (eq_of_bne_false hGrpF) (eq_of_bne_false hShF) (eq_of_bne_false hSwF) hKwKh
                      (eq_true_of_not_eq_false hActSupF) hPairOk (eq_of_bne_false hwShF) pt pl hGeom none trivial rfl (Option.some.inj h2).symm
                  | some bId =>
                    dsimp only at h2; revert h2; cases hbLu : lookupCoreConst constEnv bId with
                    | none => intro h2; cases h2
                    | some bPair =>
                      rcases bPair with ⟨bShape, bWords⟩; intro h2; obtain ⟨hbCond, h3⟩ := option_ite_some_none h2; clear h2
                      exact .quant hwLu wShape qWeights hQLu (eq_of_bne_false hGrpF) (eq_of_bne_false hShF) (eq_of_bne_false hSwF) hKwKh
                        (eq_true_of_not_eq_false hActSupF) hPairOk (eq_of_bne_false hwShF) pt pl hGeom (some bWords)
                        (beq_iff_eq.mp (band_l hbCond) ▸ hbLu) (band_r hbCond) (Option.some.inj h3).symm
  dsimp only at hext1
  rcases ins with _ | ⟨xId, _ | ⟨wId, _ | ⟨bId, _ | _⟩⟩⟩ <;> try cases hext1
  · cases hasBias with | true => cases hext1 | false => exact hBody xId wId none rfl rfl hext1
  · cases hasBias with | false => cases hext1 | true => exact hBody xId wId (some bId) rfl rfl hext1

private theorem extractCoreConv_step {ctx : StepCtx} {res : CoreExtractResult}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hNotQConv : ∀ xId wId r, ins = xId :: wId :: r → (lookupCoreConst ctx.constEnv wId).isSome = true)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.conv kh kw sh sw pads groups hasBias act) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  rcases extractCoreConv_unpack hext with
    ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, xId, wId, bId?, rfl, rfl,
      inLog, inDims, hxSh, actDesc, hact, arm⟩
  rcases arm with
    ⟨wShape, wWords, hwLu, hPairOk, pt, pl, isDw, hGeom, hwShEq, bWords?, hBiasInfo, hExtB⟩ |
    ⟨hwNone, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  · obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
    obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hPre.constTyped wId wShape wWords hwLu
    have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] := htwSh.trans hwShEq
    have hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true := htxSh.symm ▸ hPairOk
    cases bId? with
    | none =>
      cases bWords? with
      | some _ => exact False.elim hBiasInfo
      | none =>
        have hInEq := lookupAll_pair hlu htxEnv htwEnv; subst hInEq
        exact extractCoreConv_finish (bWords? := none) (tbVal? := none)
          hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
          hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData trivial hExtB hopEval
    | some bId =>
      cases bWords? with
      | none => exact False.elim hBiasInfo
      | some bWords =>
        obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.constTyped bId [outDims.c] bWords hBiasInfo
        have hInEq := lookupAll_triple hlu htxEnv htwEnv htbEnv; subst hInEq
        have hbSz' : bWords.size = outDims.c := by rw [hbSz, shapeProd_1d_eq]
        exact extractCoreConv_finish (bWords? := some bWords) (tbVal? := some tbVal)
          hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
          hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData ⟨htbSh, hbSz', htbData⟩ hExtB hopEval
  · have hw := hNotQConv xId wId (bId?.elim [] (fun b => [b])) (by cases bId? <;> rfl)
    rw [hwNone] at hw; cases hw

private theorem checkCorePhaseConvGeom_hvPos {inD outD : TensorDims}
    {kh kw sy sx : Nat} {pads : Array Nat} {groups hx vy pt pl : Nat} {isDw : Bool}
    (h : checkCorePhaseConvGeom? inD outD kh kw sy sx pads groups hx vy = some (pt, pl, isDw)) :
    0 < hx ∧ 0 < vy := by
  unfold checkCorePhaseConvGeom? at h
  cases hp : pads.toList with
  | nil => rw [hp] at h; cases h
  | cons p0 r0 =>
    cases r0 with
    | nil => rw [hp] at h; cases h
    | cons p1 r1 =>
      cases r1 with
      | nil => rw [hp] at h; cases h
      | cons p2 r2 =>
        cases r2 with
        | nil => rw [hp] at h; cases h
        | cons p3 r3 =>
          cases r3 with
          | cons _ _ => rw [hp] at h; cases h
          | nil =>
            rw [hp] at h; dsimp only at h
            obtain ⟨hOk, _⟩ := option_ite_some_none h
            have h1 := band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l hOk))))))))))))
            have hHx : (hx == 1 || hx == 2) = true := band_r (band_l h1)
            have hVy : (vy == 1 || vy == 2) = true := band_r h1
            simp only [Bool.or_eq_true, beq_iff_eq] at hHx hVy
            exact ⟨by rcases hHx with rfl | rfl <;> omega, by rcases hVy with rfl | rfl <;> omega⟩

private theorem extractCorePhaseConv_finish {ctx : StepCtx} {res : CoreExtractResult}
    {xId : ValueId} {kh kw sh sw pt pl hx vy : Nat} {pads : Array Nat} {groups : Nat}
    {isDw edgePad : Bool} {act : Conv.ConvActivation} {actDesc : ConvActDesc}
    {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {twVal : TensorVal UInt16} {tbVal? : Option (TensorVal UInt16)}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (hFp16 : outTy.dtype = .fp16) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hact : extractConvAct? act = some actDesc)
    (hPairTx : phaseConvShapePairOk txVal.shape outTy.shape.toList kh sh pads vy = true)
    (hGeom : checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy = some (pt, pl, isDw))
    (hRXSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv xId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (htwSh' : twVal.shape = [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hBRel : match bWords?, tbVal? with
      | none, none => True
      | some bWords, some tbVal =>
        tbVal.shape = [outDims.c * (hx * vy)] ∧ bWords.size = outDims.c * (hx * vy) ∧
        ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000
      | _, _ => False)
    (hExtB : (if (effectiveConvBias? (outDims.c * (hx * vy)) bWords? actDesc).isSome then
        some ([DagAneNode.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc hx vy edgePad],
          (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) else none) = some res)
    (hConvEv : evalCorePhaseConvVal kh kw sh sw pads groups hx vy edgePad act txVal twVal tbVal? outTy = some [tyVal]) :
    StepPost ctx outId tyVal res := by
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hinPos : 0 < inDims.h ∧ 0 < inDims.w :=
    let hp := logicalToDims_pos htxLog; ⟨hp.2.1, hp.2.2⟩
  have ⟨hhxPos, hvyPos⟩ := checkCorePhaseConvGeom_hvPos hGeom
  cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bWords? actDesc with
  | none => rw [hEff] at hExtB; cases hExtB
  | some effBias? =>
    rw [hEff] at hExtB; dsimp only [Option.isSome_some] at hExtB; rw [ite_bt] at hExtB; cases hExtB
    unfold evalCorePhaseConvVal at hConvEv; rw [bne_fp16_false hFp16, hPairTx, Bool.not_true, Bool.or_self, ite_bf] at hConvEv
    have hRed := eq_of_opt3_dep htxLog hOutLog hact (fun o1 ho1 o2 ho2 o3 =>
      match (generalizing := false) hIn : o1, hOut : o2, o3 with
      | some inD, some outD, some actD =>
        match checkCorePhaseConvGeom? inD outD kh kw sh sw pads groups hx vy with
        | some (pt', pl', isDw') =>
          if corePhaseConvWBShapeOk twVal tbVal? inD.c outD.c kh kw hx vy isDw' then
            let cinW := if isDw' then 1 else inD.c
            let totalLanes := outD.c * (hx * vy)
            let tx := tensorValToTensorLogical inD txVal (ho1.trans hIn)
            let readIn (ch y x : Nat) : UInt16 := if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
            let weightAt (lane ci tp : Nat) : UInt16 := let idx := (lane * cinW + ci) * (kh * kw) + tp; if hi : idx < shapeProd twVal.shape then twVal.data ⟨idx, hi⟩ else 0x0000
            let bW? : Option (Array UInt16) := tbVal?.map fun (b : TensorVal UInt16) => Array.ofFn (n := totalLanes) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
            match effectiveConvBias? totalLanes bW? actD with
            | none => none
            | some eb? => some [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) (fun ch r col =>
                let qy := r.val / vy
                let py := r.val % vy
                let qx := col.val / hx
                let px := col.val % hx
                let lane := (ch.val * vy + py) * hx + px
                actD.eval (evalNeConvPixel inD.h inD.w cinW kh kw sh sw pt' pl' isDw' readIn
                  (fun _ ci tp => weightAt lane ci tp)
                  (fun _ => match eb? with | none => 0x0000 | some b => b.getD lane 0x0000)
                  ch.val qy qx edgePad))]
          else none
        | none => none
      | _, _, _ => none)
    have hConvEv' : _ = some [tyVal] := hRed.symm.trans hConvEv; dsimp only at hConvEv'
    have hBiasMap : (tbVal?.map fun b => Array.ofFn fun (i : Fin (outDims.c * (hx * vy))) => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) = bWords? := by
      cases bWords? <;> cases tbVal? <;> first | rfl | exact False.elim hBRel | exact congrArg some (bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2)
    have hWbOk : corePhaseConvWBShapeOk twVal tbVal? inDims.c outDims.c kh kw hx vy isDw = true := by
      dsimp only [corePhaseConvWBShapeOk]
      cases bWords? <;> cases tbVal? <;> first | exact False.elim hBRel | (dsimp only; rw [htwSh', beq_self_eq_true]; rfl) | (dsimp only; rw [htwSh', hBRel.1, beq_self_eq_true, beq_self_eq_true]; rfl)
    rw [hGeom] at hConvEv'; dsimp only at hConvEv'; rw [hWbOk, ite_bt, hBiasMap, hEff] at hConvEv'; dsimp only at hConvEv'
    have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hConvEv')).1
    exact finishSingle1In (.neConv (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc hx vy edgePad)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRXSh rfl rfl
      ⟨effBias?, hEff, rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rxLog inDims hRXSh]; exact hrxEnv,
        envSet_self .., fun ch r col => by
          subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical]
          exact phaseConv_pixel_eq (bWords? := effBias?) hinPos hhxPos hvyPos htwSh' htwData hRXPix ch r col⟩

private inductive PhaseConvExtractCases
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId)
    (ins : List ValueId) (outId : ValueId) (outTy : TensorType)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups hx vy : Nat) (edgePad hasBias : Bool) (act : Conv.ConvActivation)
    (res : CoreExtractResult) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (hFp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
      (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
      (xId wId : ValueId) (bId? : Option ValueId)
      (hIns : ins = bId?.elim [xId, wId] (fun b => [xId, wId, b])) (hBias : hasBias = bId?.isSome)
      (inLog : List Nat) (inDims : TensorDims) (hxSh : lookupLogicalShape sEnv xId = some (inLog, inDims))
      (wShape : List Nat) (wWords : Array UInt16) (hwLu : lookupCoreConst constEnv wId = some (wShape, wWords))
      (actDesc : ConvActDesc) (hAct : extractConvAct? act = some actDesc)
      (hPairOk : phaseConvShapePairOk inLog outTy.shape.toList kh sh pads vy = true)
      (pt pl : Nat) (isDw : Bool) (hGeom : checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy = some (pt, pl, isDw))
      (hwShEq : wShape = [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw])
      (bWords? : Option (Array UInt16))
      (hBiasInfo : match bId?, bWords? with
        | none, none => True
        | some bId, some bWords => lookupCoreConst constEnv bId = some ([outDims.c * (hx * vy)], bWords)
        | _, _ => False)
      (hExtB : (if (effectiveConvBias? (outDims.c * (hx * vy)) bWords? actDesc).isSome then
          some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc hx vy edgePad],
            (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
        else none) = some res)

private theorem extractCorePhaseConv_unpack {res : CoreExtractResult} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {mat : CoreMatState} {nextSynthId : ValueId} {kh kw sh sw : Nat} {pads : Array Nat}
    {groups hx vy : Nat} {edgePad hasBias : Bool} {act : Conv.ConvActivation}
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    PhaseConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hx vy edgePad hasBias act res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
  have hBody : ∀ (xId wId : ValueId) (bId? : Option ValueId), ins = bId?.elim [xId, wId] (fun b => [xId, wId, b]) → hasBias = bId?.isSome →
      (match lookupLogicalShape sEnv xId with
        | none => none
        | some (inLog, inDims) => match lookupCoreConst constEnv wId, extractConvAct? act with
          | some (wShape, wWords), some actDesc =>
            if !phaseConvShapePairOk inLog outTy.shape.toList kh sh pads vy then none
            else match checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy with
              | none => none
              | some (pt, pl, isDw) =>
                if wShape != [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw] then none
                else match bId? with
                  | none => if (effectiveConvBias? (outDims.c * (hx * vy)) none actDesc).isSome then
                      some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc hx vy edgePad],
                        (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                  | some bId => match lookupCoreConst constEnv bId with
                    | some (bShape, bWords) => if bShape != [outDims.c * (hx * vy)] then none
                      else if (effectiveConvBias? (outDims.c * (hx * vy)) (some bWords) actDesc).isSome then
                        some ([DagAneNode.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc hx vy edgePad],
                          (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId) else none
                    | none => none
          | _, _ => none) = some res →
      PhaseConvExtractCases sEnv constEnv aEnv mat nextSynthId ins outId outTy kh kw sh sw pads groups hx vy edgePad hasBias act res := by
    intro xId wId bId? hIns hBias h; revert h
    cases hxSh : lookupLogicalShape sEnv xId with
    | none => intro h; cases h
    | some inEntry =>
      rcases inEntry with ⟨inLog, inDims⟩
      cases hwLu : lookupCoreConst constEnv wId with
      | none => intro h; cases h
      | some wPair =>
        rcases wPair with ⟨wShape, wWords⟩
        cases hAct : extractConvAct? act with
        | none => intro h; cases h
        | some actDesc =>
          intro h; obtain ⟨hPairF, h2⟩ := option_ite_none_some h; clear h; revert h2
          cases hGeom : checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy with
          | none => intro h2; cases h2
          | some gT =>
            rcases gT with ⟨pt, pl, isDw⟩; intro h2; obtain ⟨hwShF, hB⟩ := option_ite_none_some h2; clear h2
            cases bId? with
            | none =>
              exact .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId none hIns hBias
                inLog inDims hxSh wShape wWords hwLu actDesc hAct (eq_true_of_not_eq_false hPairF)
                pt pl isDw hGeom (eq_of_bne_false hwShF) none trivial hB
            | some bId =>
              dsimp only at hB; revert hB; cases hbLu : lookupCoreConst constEnv bId with
              | none => intro hB; cases hB
              | some bPair =>
                rcases bPair with ⟨bShape, bWords⟩; intro hB; obtain ⟨hbShF, hB'⟩ := option_ite_none_some hB; clear hB
                exact .mk hfreshS hfreshC hfreshQ hFp16 outDims hOutLog houtPos xId wId (some bId) hIns hBias
                  inLog inDims hxSh wShape wWords hwLu actDesc hAct (eq_true_of_not_eq_false hPairF)
                  pt pl isDw hGeom (eq_of_bne_false hwShF) (some bWords) (eq_of_bne_false hbShF ▸ hbLu) hB'
  dsimp only at hext1
  rcases ins with _ | ⟨xId, _ | ⟨wId, _ | ⟨bId, _ | _⟩⟩⟩ <;> try cases hext1
  · cases hasBias with | true => cases hext1 | false => exact hBody xId wId none rfl rfl hext1
  · cases hasBias with | false => cases hext1 | true => exact hBody xId wId (some bId) rfl rfl hext1

private theorem extractCorePhaseConv_step {ctx : StepCtx} {res : CoreExtractResult}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups hx vy : Nat} {edgePad hasBias : Bool} {act : Conv.ConvActivation}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  rcases extractCorePhaseConv_unpack hext with
    ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, xId, wId, bId?, rfl, rfl,
      inLog, inDims, hxSh, wShape, wWords, hwLu, actDesc, hact, hPairOk, pt, pl, isDw, hGeom, hwShEq, bWords?, hBiasInfo, hExtB⟩
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
  obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hPre.constTyped wId wShape wWords hwLu
  have htwSh' : twVal.shape = [outDims.c * (hx * vy), if isDw then 1 else inDims.c, kh, kw] := htwSh.trans hwShEq
  have hPairTx : phaseConvShapePairOk txVal.shape outTy.shape.toList kh sh pads vy = true := htxSh.symm ▸ hPairOk
  cases bId? with
  | none =>
    cases bWords? with
    | some _ => exact False.elim hBiasInfo
    | none =>
      have hInEq := lookupAll_pair hlu htxEnv htwEnv; subst hInEq
      exact extractCorePhaseConv_finish (bWords? := none) (tbVal? := none)
        hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
        hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData trivial hExtB hopEval
  | some bId =>
    cases bWords? with
    | none => exact False.elim hBiasInfo
    | some bWords =>
      obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.constTyped bId [outDims.c * (hx * vy)] bWords hBiasInfo
      have hInEq := lookupAll_triple hlu htxEnv htwEnv htbEnv; subst hInEq
      have hbSz' : bWords.size = outDims.c * (hx * vy) := by rw [hbSz, shapeProd_1d_eq]
      exact extractCorePhaseConv_finish (bWords? := some bWords) (tbVal? := some tbVal)
        hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
        hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData ⟨htbSh, hbSz', htbData⟩ hExtB hopEval

private theorem extractCorePool_step {ctx : StepCtx} {res : CoreExtractResult}
    {kind : Pool.PoolKind} {kh kw sh sw : Nat} {pad : Pool.PoolPad} {excl : Bool}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.pool kind kh kw sh sw pad excl) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .pool kind kh kw sh sw pad excl, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext1⟩ :=
    fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨hOutLen4F, hext2⟩ := option_ite_none_some hext1; clear hext1
  obtain ⟨inId, inLog, inDims, rfl, hinSh, hext3⟩ := match_single_in_some hext2; clear hext2
  obtain ⟨hInLen4F, hext4⟩ := option_ite_none_some hext3; clear hext3
  dsimp only at hext4; revert hext4
  cases hRes : Vane.Pool.resolvePoolBackend
    { target := .h16, op := kind, dims := inDims,
      kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
  | error _ => intro hext4; cases hext4
  | ok triple =>
    rcases triple with ⟨backend, gh, gw⟩; intro hext4
    obtain ⟨hOutOk, hext⟩ := option_ite_some_none hext4; clear hext4
    have hParseOut4D : parseDims4D? outTy.shape = some outDims :=
      parseDims4D?_of_len4 (eq_of_bne_false hOutLen4F) hOutLog
    have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
    have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
    obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ :=
      resolve_in_val hPre hinSh
    have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
    have htxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] :=
      logicalToDims_of_len4 (htxSh.symm ▸ eq_of_bne_false hInLen4F) htxLog
    have hpX : parseDims4DList? txVal.shape = some inDims :=
      htxSh4D.symm ▸ parseDims4DList_of_pos (logicalToDims_pos htxLog)
    have hEqT : tensorValToTensorLogical inDims rxVal hrxLog =
        tensorValToTensor inDims txVal htxSh4D := by
      funext c0 r0 col0; exact hRPix c0 r0 col0
    change evalCorePoolVal kind kh kw sh sw pad excl txVal outTy = some [tyVal] at hopEval
    unfold evalCorePoolVal at hopEval
    rw [bne_fp16_false hFp16, ite_bf, hpX, hParseOut4D] at hopEval
    dsimp only at hopEval
    rw [dite_t htxSh4D, hRes] at hopEval; dsimp only at hopEval
    rw [hOutOk, ite_bt] at hopEval
    clear hlu hFp16 hOutLen4F hInLen4F hParseOut4D hRes hOutOk hinSh htxEnv htxSh htxLog hRPix
    cases backend <;> dsimp only at hext hopEval
    all_goals
      obtain ⟨hOk, hext'⟩ := option_ite_some_none hext; clear hext; cases hext'
      rw [hOk, ite_bt] at hopEval
      have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval)).1
      exact finishSingle1In _ hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, tyVal, hrxLog, htyLog, by rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv,
          envSet_self .., fun ch r col => by subst hTyEq; rw [hEqT]; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col⟩

private theorem neChanRed_synth_ok {synthBase nextSynthId : ValueId} {n : Nat}
    {sEnv' : CoreShapeEnv} {cEnvExt : Env UInt16} {inDims outDims : TensorDims} {tSq : Tensor UInt16 inDims}
    {rKind : NeChannelReduceKind} {rest : List (TensorVal UInt16)}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (h1n : 1 < n) :
    let tRd : Tensor UInt16 outDims := fun _ r col =>
      evalNeChannelReducePixel inDims.c rKind
        (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
        r.val col.val
    DagNodeOk synthBase (nextSynthId + n) sEnv'
      (setSynth (Env.set cEnvExt outId tyVal) nextSynthId (tensorToTensorVal inDims tSq :: tensorToTensorVal outDims tRd :: rest))
      (.neChannelReduce nextSynthId (nextSynthId + 1) inDims outDims rKind) :=
  dagNodeOk_synth_to_synth hBaseLe (Nat.lt_trans Nat.zero_lt_one h1n) h1n rfl (Nat.add_zero _ ▸ rfl)
    ⟨_, _, logicalToDims_of_4D hinPos, logicalToDims_of_4D houtPos, setSynth_at0 _ _ _ _, setSynth_at1 _ _ _ _ _,
      fun ch r col => by
        rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]
        dsimp only; congr 1; funext c' y' x'
        by_cases hc : c' < inDims.c ∧ y' < inDims.h ∧ x' < inDims.w
        · rw [dite_t hc, dite_t hc, tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
        · rw [dite_f hc, dite_f hc]⟩

private theorem extractCoreReduce_sqAct3 {ctx : StepCtx}
    {houtLog : logicalToDims? outLog = some outDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal) (hInLt : resolveAlias ctx.aEnv inId < ctx.synthBase)
    (rKind : NeChannelReduceKind) (actOp : NeActOpDesc)
    (hTyEq : tyVal = tensorToTensorValLogical outLog outDims houtLog (fun _ r col =>
      evalDagUnaryOp (.neAct actOp) (evalNeChannelReducePixel inDims.c rKind
        (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
          evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩)
        else 0x0000) r.val col.val))) :
    StepPost ctx outId tyVal
      ([.unary (resolveAlias ctx.aEnv inId) ctx.nextSynthId inDims .peSquare,
        .neChannelReduce ctx.nextSynthId (ctx.nextSynthId + 1) inDims outDims rKind,
        .unary (ctx.nextSynthId + 1) outId outDims (.neAct actOp)],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + 2) := by
  let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
  let tRd : Tensor UInt16 outDims := fun _ r col => evalNeChannelReducePixel inDims.c rKind
    (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val
  refine finishSynthChain (n := 2) [tensorToTensorVal inDims tSq, tensorToTensorVal outDims tRd]
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos (htyShRaw ▸ houtLog) (forall_mem_triple ?_ ?_ ?_)
  · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos (Nat.zero_lt_succ _) rfl
  · exact neChanRed_synth_ok hPre.baseLe hinPos houtPos (Nat.succ_lt_succ Nat.zero_lt_one)
  · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos rfl (Nat.succ_lt_succ Nat.zero_lt_one) (setSynth_at1 _ _ _ _ []) hTyEq

private theorem extractCoreReduce_sqAddAct4 {ctx : StepCtx} {eps : UInt16}
    {houtLog : logicalToDims? outLog = some outDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal) (hInLt : resolveAlias ctx.aEnv inId < ctx.synthBase)
    (rKind : NeChannelReduceKind) (actOp : NeActOpDesc)
    (hTyEq : tyVal = tensorToTensorValLogical outLog outDims houtLog (fun _ r col =>
      evalDagUnaryOp (.neAct actOp) (evalDagUnaryOp (.peChain none (some eps) none)
        (evalNeChannelReducePixel inDims.c rKind
          (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩)
          else 0x0000) r.val col.val)))) :
    StepPost ctx outId tyVal
      ([.unary (resolveAlias ctx.aEnv inId) ctx.nextSynthId inDims .peSquare,
        .neChannelReduce ctx.nextSynthId (ctx.nextSynthId + 1) inDims outDims rKind,
        .unary (ctx.nextSynthId + 1) (ctx.nextSynthId + 2) outDims (.peChain none (some eps) none),
        .unary (ctx.nextSynthId + 2) outId outDims (.neAct actOp)],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + 3) := by
  let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
  let tRd : Tensor UInt16 outDims := fun _ r col => evalNeChannelReducePixel inDims.c rKind
    (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val
  let tPre : Tensor UInt16 outDims := fun ch r col => evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
  refine finishSynthChain (n := 3)
    [tensorToTensorVal inDims tSq, tensorToTensorVal outDims tRd, tensorToTensorVal outDims tPre]
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos (htyShRaw ▸ houtLog) fun cn0 hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos (Nat.zero_lt_succ _) rfl
  · exact neChanRed_synth_ok hPre.baseLe hinPos houtPos (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  · exact unary_synth_to_synth_ok hPre.baseLe houtPos rfl (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at1 _ _ _ _ _) (setSynth_at2 _ _ _ _ _ [])
  · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos rfl
      (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) (setSynth_at2 _ _ _ _ _ []) hTyEq

private theorem extractCoreReduce_neChan {ctx : StepCtx} {res : CoreExtractResult} {nKind : NeChannelReduceKind}
    {houtLog : logicalToDims? outLog = some outDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hextN : (if inDims.c ≤ 65535 then
        some ([DagAneNode.neChannelReduce (resolveAlias ctx.aEnv inId) outId inDims outDims nKind],
          (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
       else none) = some res)
    (hopN : Option.map (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT])
        (if inDims.c ≤ 65535 then some (fun _ r col => evalNeChannelReducePixel inDims.c nKind
          (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val) else none) = some [tyVal]) :
    StepPost ctx outId tyVal res := by
  obtain ⟨hcLim, hextN⟩ := ite_prop_some_none hextN; cases hextN
  rw [ite_t hcLim] at hopN; dsimp only [Option.map_some] at hopN
  have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopN)).1
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
  exact finishSingle1In (.neChannelReduce (resolveAlias ctx.aEnv inId) outId inDims outDims nKind)
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
    ⟨rxVal, tyVal, hrxLog, htyLog, by rw [envSet_pres_shape hfreshS _ rxLog inDims hRInSh]; exact hrxEnv,
      envSet_self .., fun ch r col => by subst hTyEq; exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col⟩

private theorem extractCoreReduce_step {ctx : StepCtx} {res : CoreExtractResult} {op : Pool.ReduceOp} {axes : Array Nat} {keepDims : Bool} {eps : UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.reduce op axes keepDims eps) inVals [outTy] = some [tyVal]) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .reduce op axes keepDims eps, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, houtLog, houtPos, hext1⟩ := fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  cases keepDims with
  | false => cases hext1
  | true =>
    obtain ⟨inId, inLog, inDims, rfl, hinSh, hext2⟩ := match_single_in_some hext1; clear hext1; revert hext2
    cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
    | none => intro hext2; cases hext2
    | some axTriple =>
      rcases axTriple with ⟨rc, rh, rw⟩; intro hext2
      obtain ⟨hExpShF, hext3⟩ := option_ite_none_some hext2; clear hext2
      obtain ⟨hBadOut, hext4⟩ := option_ite_none_some hext3; clear hext3
      have hExpEq : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) = true := by
        cases hb : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) with
        | true => rfl
        | false => have hne : (expectedReduceLogicalShape? inLog rc rh rw != some outTy.shape.toList) = true := by dsimp only [bne]; rw [hb]; rfl
                   rw [hne] at hExpShF; cases hExpShF
      let outLog := outTy.shape.toList
      have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
      have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
      obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, hInLt⟩ := resolve_in_val hPre hinSh
      have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
      have hinPos := logicalToDims_pos htxLog
      have hopEval0 : (evalCoreReduceTensor? op rc rh rw eps inDims outDims
          (tensorValToTensorLogical inDims rxVal hrxLog)).map (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT]) = some [tyVal] := by
        change evalCoreReduceVal op axes true eps txVal outTy = some [tyVal] at hopEval
        unfold evalCoreReduceVal at hopEval; rw [bne_fp16_false hFp16, Bool.not_true, Bool.or_self, ite_bf] at hopEval
        have hRed := eq_of_opt3_dep htxLog houtLog (htxSh.symm ▸ hAx) (fun o1 ho1 o2 ho2 o3 =>
          match (generalizing := false) hIn : o1, hOut : o2, o3 with
          | some inD, some outD, some (rc', rh', rw') =>
            if expectedReduceLogicalShape? txVal.shape rc' rh' rw' == some outTy.shape.toList then
              (evalCoreReduceTensor? op rc' rh' rw' eps inD outD (tensorValToTensorLogical inD txVal (ho1.trans hIn))).map
                fun outT => [tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) outT]
            else none
          | _, _, _ => none)
        have hopEval' : _ = some [tyVal] := hRed.symm.trans hopEval
        have hExpTx : (expectedReduceLogicalShape? txVal.shape rc rh rw == some outTy.shape.toList) = true := htxSh.symm ▸ hExpEq
        dsimp only at hopEval'; rw [hExpTx, ite_bt] at hopEval'
        rwa [show tensorValToTensorLogical inDims txVal htxLog = tensorValToTensorLogical inDims rxVal hrxLog by funext ch r col; exact (hRPix ch r col).symm] at hopEval'
      clear hopEval hFp16 hExpShF hExpEq hAx hlu htxEnv htxSh htxLog hRPix hinSh
      rcases option_ite_elim hext4 with ⟨hPePath, hext5⟩ | ⟨hPePath, hext5⟩
      · clear hext4; obtain ⟨hPeOk, hE⟩ := option_ite_some_none hext5; clear hext5; cases hE
        unfold evalCoreReduceTensor? at hopEval0; dsimp only at hopEval0
        rw [hBadOut, ite_bf, hPePath, ite_bt, hPeOk, ite_bt] at hopEval0; dsimp only [Option.map_some] at hopEval0
        have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval0)).1
        exact finishSingle1In _ hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
          ⟨rxVal, tyVal, hrxLog, htyLog, by rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv,
            envSet_self .., fun ch r col => by subst hTyEq; exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col⟩
      · clear hext4; obtain ⟨hNeC, hext6⟩ := option_ite_some_none hext5; clear hext5
        rcases option_ite_elim hext6 with ⟨hSup, hext7⟩ | ⟨hSup, hext7⟩
        · clear hext6; unfold evalCoreReduceTensor? at hopEval0; dsimp only at hopEval0
          rw [hBadOut, ite_bf, hPePath, ite_bf, hNeC, ite_bt, hSup, ite_bt] at hopEval0
          cases op with
          | max | min | sum => exact extractCoreReduce_neChan hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hext7 hopEval0
          | mean =>
            by_cases hcMean : inDims.c ≤ 16384
            · rw [ite_t hcMean] at hext7 hopEval0; exact extractCoreReduce_neChan hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hext7 hopEval0
            · rw [ite_f hcMean] at hext7; cases hext7
          | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare => cases hSup
        · clear hext6; obtain ⟨hcLim, hextC⟩ := ite_prop_some_none hext7; clear hext7
          unfold evalCoreReduceTensor? at hopEval0; dsimp only at hopEval0 hextC
          rw [hBadOut, ite_bf, hPePath, ite_bf, hNeC, ite_bt, hSup, ite_bf, ite_t hcLim] at hopEval0
          clear hBadOut hPePath hNeC hSup hcLim
          have hInLt0 : resolveAlias ctx.aEnv inId < ctx.nextSynthId := Nat.lt_of_lt_of_le hInLt hPre.baseLe
          have hOutLt0 : outId < ctx.nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.baseLe
          cases op with
          | rsqrtMeanSquare | rsqrtSumSquare =>
            obtain ⟨hBadR, hext1⟩ := option_ite_none_some hextC; clear hextC
            rw [hBadR, ite_bf] at hopEval0; revert hext1 hopEval0
            cases extractNeActOp? (.lut (.rsqrt 0.0)) with
            | none => intro _ hext1; cases hext1
            | some actOp =>
              intro hopEval0 hext1
              rcases option_ite_elim hext1 with ⟨hEps0, hE⟩ | ⟨hEps0, hE⟩
              · cases hE; rw [hEps0, ite_bt] at hopEval0; dsimp only [Option.map_some] at hopEval0
                exact extractCoreReduce_sqAct3 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos hRInSh hrxEnv hInLt _ actOp (List.cons.inj (Option.some.inj hopEval0)).1.symm
              · cases hE; rw [hEps0, ite_bf] at hopEval0; dsimp only [Option.map_some] at hopEval0
                exact extractCoreReduce_sqAddAct4 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos hRInSh hrxEnv hInLt _ actOp (List.cons.inj (Option.some.inj hopEval0)).1.symm
          | sumSquare =>
            cases hextC; dsimp only [Option.map_some] at hopEval0
            have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval0)).1
            let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
            refine finishSynthChain (n := 1) [tensorToTensorVal inDims tSq] hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
            · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos Nat.zero_lt_one rfl
            · exact dagNodeOk_synth_to_out hPre.baseLe hOutLt Nat.zero_lt_one rfl (Nat.add_zero _ ▸ rfl)
                ⟨_, tyVal, logicalToDims_of_4D hinPos, htyLog, setSynth_at0 _ _ _ [], by rw [setSynth_lt _ _ _ hOutLt0]; exact envSet_self ..,
                  fun ch r col => by
                    subst hTyEq; rw [tensorValToTensorLogical_tensorToTensorValLogical]; dsimp only; congr 1; funext c' y' x'
                    by_cases hc : c' < inDims.c ∧ y' < inDims.h ∧ x' < inDims.w
                    · simp only [hc, tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos), tSq]
                    · simp only [hc, ↓reduceDIte]⟩
          | l2 =>
            revert hextC hopEval0; cases extractNeActOp? (.lut .sqrt) with
            | none => intro _ hextC; cases hextC
            | some actOp =>
              intro hopEval0 hextC; cases hextC; dsimp only [Option.map_some] at hopEval0
              exact extractCoreReduce_sqAct3 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos hRInSh hrxEnv hInLt (.sum 0x3c00) actOp (List.cons.inj (Option.some.inj hopEval0)).1.symm
          | invSum =>
            revert hextC hopEval0; cases extractNeActOp? (.lut .inverse) with
            | none => intro _ hextC; cases hextC
            | some actOp =>
              intro hopEval0 hextC; cases hextC; dsimp only [Option.map_some] at hopEval0
              have hTyEq : _ = tyVal := (List.cons.inj (Option.some.inj hopEval0)).1
              have hRxExt1 : Env.set ctx.cEnvExt outId tyVal (resolveAlias ctx.aEnv inId) = some rxVal := by
                rw [envSet_extAgree hPre.extAgree _ hInLt, hPresS _ rxLog inDims hRInSh]; exact hrxEnv
              let tRd : Tensor UInt16 outDims := fun _ r col => evalNeChannelReducePixel inDims.c (.sum 0x3c00)
                (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                  tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000) r.val col.val
              refine finishSynthChain (n := 1) [tensorToTensorVal outDims tRd] hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog (forall_mem_pair ?_ ?_)
              · exact dagNodeOk_in_to_synth hPre.baseLe hfreshS hInLt hRInSh Nat.zero_lt_one (Nat.add_zero _).symm rfl
                  ⟨rxVal, _, hrxLog, logicalToDims_of_4D houtPos, by rw [setSynth_lt _ _ _ hInLt0]; exact hRxExt1,
                    setSynth_at0 _ _ _ [], fun ch r col => tensorToTensorVal_data_flatIdx4D outDims tRd ch r col⟩
              · exact unary_synth_to_out_ok hPre.baseLe hOutLt houtPos (Nat.add_zero _).symm Nat.zero_lt_one (setSynth_at0 _ _ _ []) hTyEq.symm
          | sum | mean | max | min | l1 => cases hextC

private theorem evalSlice_lengths {α : Type} {beg en st : Array Nat} {tx sl : TensorVal α}
    (h : evalSlice beg en st tx = some sl) :
    sl.shape.length = tx.shape.length ∧
    beg.toList.length = tx.shape.length ∧
    en.toList.length = tx.shape.length ∧
    st.toList.length = tx.shape.length := by
  unfold evalSlice at h
  obtain ⟨hc, h1⟩ := option_ite_some_none h
  obtain ⟨_, h2⟩ := option_dite_some h1
  cases Option.some.inj h2
  unfold validSliceParams at hc
  have h1 := band_l (band_l hc)
  have hL : (sliceShape tx.shape beg en st).length = tx.shape.length := by
    dsimp only [sliceShape]; rw [List.length_map, List.length_range]
  exact ⟨hL, beq_iff_eq.mp (band_l (band_l h1)), beq_iff_eq.mp (band_r (band_l h1)), beq_iff_eq.mp (band_r h1)⟩

private theorem evalTranspose_len {α : Type} {perm : Array Nat} {tx ty : TensorVal α}
    (h : evalTranspose perm tx = some ty) : ty.shape.length = tx.shape.length := by
  unfold evalTranspose at h
  obtain ⟨hc, h1⟩ := option_ite_some_none h
  obtain ⟨_, h2⟩ := option_dite_some h1
  cases Option.some.inj h2
  have hP : perm.toList.length = tx.shape.length := beq_iff_eq.mp (band_r (band_l hc))
  dsimp only [transposeShape]; rw [List.length_map, hP]

private theorem evalSlice_pixel_eq {beg en st : Array Nat} {inDims outDims : TensorDims}
    {txVal slVal : TensorVal UInt16}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    {outCoords inCoords : List Nat} {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w}
    {inCh : Fin inDims.c} {inR : Fin inDims.h} {inCol : Fin inDims.w}
    (hEvSl : evalSlice beg en st txVal = some slVal)
    (hUnf : unflatten slVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hInCoords : (List.range txVal.shape.length).map
      (fun i => beg.getD i 0 + outCoords.getD i 0 * st.getD i 0) = inCoords)
    (hFlat : flatIndex txVal.shape inCoords = flatIdx4D inDims inCh.val inR.val inCol.val) :
    tensorValToTensorLogical outDims slVal htyLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog inCh inR inCol := by
  unfold evalSlice at hEvSl
  obtain ⟨_, hEvSl⟩ := option_ite_some_none hEvSl
  obtain ⟨_, hEvSl⟩ := option_dite_some hEvSl
  cases Option.some.inj hEvSl
  dsimp only [tensorValToTensorLogical]
  have hFlt : flatIndex txVal.shape inCoords < shapeProd txVal.shape := by
    rw [hFlat]; exact flatIdx4D_lt_of_logicalToDims htxLog inCh inR inCol
  simp only [hUnf, hInCoords, hFlt, ↓reduceDIte]
  congr 1; exact Fin.ext hFlat

private theorem finishSliceCSlice {ctx : StepCtx}
    {slVal : TensorVal UInt16} {outLog : List Nat} {c0 : Nat}
    (hrxLog : logicalToDims? rxVal.shape = some inDims)
    (htyLog : logicalToDims? slVal.shape = some outDims)
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : slVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hhEq : outDims.h = inDims.h) (hwEq : outDims.w = inDims.w) (hcLe : c0 + outDims.c ≤ inDims.c)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims slVal htyLog ch r col =
        tensorValToTensorLogical inDims rxVal hrxLog
          ⟨c0 + ch.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ch.isLt c0) hcLe⟩
          ⟨r.val, hhEq ▸ r.isLt⟩ ⟨col.val, hwEq ▸ col.isLt⟩) :
    StepPost ctx outId slVal
      ([.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) :=
  finishSingle1In (.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0)
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
    ⟨hhEq, hwEq, hcLe, rxVal, slVal, hrxLog, htyLog,
      by rw [envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := slVal) hfreshS _ rxLog _ hRInSh]; exact hrxEnv,
      envSet_self .., hPix⟩

private theorem finishSlice4D {ctx : StepCtx}
    {slVal : TensorVal UInt16} {outLog : List Nat} {c0 h0 w0 cStep hStep : Nat}
    (hrxLog : logicalToDims? rxVal.shape = some inDims)
    (htyLog : logicalToDims? slVal.shape = some outDims)
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : slVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
    (hHB : h0 + (outDims.h - 1) * hStep < inDims.h) (hWB : w0 + outDims.w ≤ inDims.w)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims slVal htyLog ch r col =
        tensorValToTensorLogical inDims rxVal hrxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩
          ⟨h0 + r.val * hStep, slice_elem_lt r.isLt hHB⟩
          ⟨w0 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt w0) hWB⟩) :
    StepPost ctx outId slVal
      ([.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) :=
  finishSingle1In (.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep)
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
    ⟨hCB, hHB, hWB, rxVal, slVal, hrxLog, htyLog,
      by rw [envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := slVal) hfreshS _ rxLog _ hRInSh]; exact hrxEnv,
      envSet_self .., hPix⟩

private theorem extractCoreSlice_4d {ctx : StepCtx} {res : CoreExtractResult}
    {slVal : TensorVal UInt16} {cI hI wI cO hO wO c0 h0 w0 c1 h1 w1 sC sH : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape ctx.sEnv inId = some ([1, cI, hI, wI], inDims))
    (htxEnv : ctx.cEnv inId = some txVal) (htxSh : txVal.shape = [1, cI, hI, wI])
    (htyShRaw : slVal.shape = [1, cO, hO, wO])
    (hInD4 : inDims = { c := cI, h := hI, w := wI }) (hOutD4 : outDims = { c := cO, h := hO, w := wO })
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[0, c0, h0, w0] #[1, c1, h1, w1] #[1, sC, sH, 1] txVal = some slVal)
    (hext : (if sC >= 1 && sH >= 1 && w0 % 32 == 0 && c0 < c1 && c1 <= inDims.c && h0 < h1 && h1 <= inDims.h && w0 < w1 && w1 <= inDims.w &&
        outDims.c == ceilDiv (c1 - c0) sC && outDims.h == ceilDiv (h1 - h0) sH && outDims.w == w1 - w0 then
        if c0 == 0 && h0 == 0 && w0 == 0 && c1 == inDims.c && h1 == inDims.h && w1 == inDims.w && sC == 1 && sH == 1 then
          some ([], (outId, [1, cO, hO, wO], outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else
          let cStep := if outDims.c == 1 then 1 else sC; let hStep := if outDims.h == 1 then 1 else sH
          if h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w && cStep == 1 && hStep == 1 then
            some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0], (outId, [1, cO, hO, wO], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
          else
            some ([DagAneNode.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep], (outId, [1, cO, hO, wO], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
      else none) = some res) : StepPost ctx outId slVal res := by
  subst hInD4 hOutD4
  obtain ⟨hSlCond, hext1⟩ := option_ite_some_none hext; clear hext
  obtain ⟨h8, hoc, hoh, how⟩ := band4 hSlCond; obtain ⟨h5, hh1Le, hw01, hw1Le⟩ := band4 h8
  obtain ⟨h2, hc01, hc1Le, hh01⟩ := band4 h5; obtain ⟨hsCGe, hsHGe, _⟩ := band3 h2; clear hSlCond h8 h5 h2
  have how : wO = w1 - w0 := beq_iff_eq.mp how
  have hoh : hO = ceilDiv (h1 - h0) sH := beq_iff_eq.mp hoh
  have hoc : cO = ceilDiv (c1 - c0) sC := beq_iff_eq.mp hoc
  let cStep := if cO == 1 then 1 else sC; let hStep := if hO == 1 then 1 else sH
  have hCB : c0 + (cO - 1) * cStep < cI := slice_step_bound_lt (of_decide_eq_true hsCGe) (of_decide_eq_true hc01) (of_decide_eq_true hc1Le) hoc
  have hHB : h0 + (hO - 1) * hStep < hI := slice_step_bound_lt (of_decide_eq_true hsHGe) (of_decide_eq_true hh01) (of_decide_eq_true hh1Le) hoh
  have hWB : w0 + wO ≤ wI := by rw [how, Nat.add_sub_cancel' (Nat.le_of_lt (of_decide_eq_true hw01))]; exact of_decide_eq_true hw1Le
  have hPixEq : ∀ (ch : Fin cO) (r : Fin hO) (col : Fin wO),
      tensorValToTensorLogical { c := cO, h := hO, w := wO } slVal htyLog ch r col =
        tensorValToTensorLogical { c := cI, h := hI, w := wI } txVal htxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩ ⟨h0 + r.val * hStep, slice_elem_lt r.isLt hHB⟩
          ⟨w0 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt w0) hWB⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [0, ch.val, r.val, col.val]) (inCoords := [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val]) hEvSl
      (by rw [htyShRaw]; exact unflatten_flatIdx4D { c := cO, h := hO, w := wO } ch r col)
      (by rw [htxSh]; change [0 + 0 * 1, c0 + ch.val * sC, h0 + r.val * sH, w0 + col.val * 1] = _
          simp only [cStep, hStep, Nat.add_zero, Nat.mul_one, slice_mul_step_eq (s := sC) ch.isLt, slice_mul_step_eq (s := sH) r.isLt])
      (by rw [htxSh]; exact flatIndex_4d { c := cI, h := hI, w := wI } _ _ _)
  rcases option_ite_elim hext1 with ⟨hNoOp, hE⟩ | ⟨_, hext2⟩
  · cases hE; obtain ⟨h4, hw1In, hsC1, hsH1⟩ := band4 hNoOp; obtain ⟨h1, hw00, hc1In, hh1In⟩ := band4 h4; clear hNoOp h4
    have hc00 := beq_iff_eq.mp (band_l h1); have hh00 := beq_iff_eq.mp (band_r h1); have hw00 := beq_iff_eq.mp hw00
    have hsC1 := beq_iff_eq.mp hsC1; have hsH1 := beq_iff_eq.mp hsH1
    rw [hc00, beq_iff_eq.mp hc1In, hsC1, Nat.sub_zero, ceilDiv_one_eq] at hoc
    rw [hh00, beq_iff_eq.mp hh1In, hsH1, Nat.sub_zero, ceilDiv_one_eq] at hoh
    rw [hw00, beq_iff_eq.mp hw1In, Nat.sub_zero] at how; subst hoc hoh how
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hcs1 : cStep = 1 := by dsimp only [cStep]; rw [hsC1]; cases (cO == 1) <;> rfl
    have hhs1 : hStep = 1 := by dsimp only [hStep]; rw [hsH1]; cases (hO == 1) <;> rfl
    rw [hPixEq ch r col]; congr 1 <;> apply Fin.ext <;> dsimp only <;> simp only [hc00, hh00, hw00, hcs1, hhs1, Nat.zero_add, Nat.mul_one]
  · clear hext1; rcases option_ite_elim hext2 with ⟨hIsCSlice, hE⟩ | ⟨_, hE⟩
    · cases hE; obtain ⟨h2, howIn, hcs1, hhs1⟩ := band4 hIsCSlice; obtain ⟨hh0Eq, hw0Eq, hohIn⟩ := band3 h2; clear hIsCSlice h2
      have hcs1 : cStep = 1 := beq_iff_eq.mp hcs1; have hhs1 : hStep = 1 := beq_iff_eq.mp hhs1
      refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv
        (beq_iff_eq.mp hohIn) (beq_iff_eq.mp howIn) (nat_add_le_of_sub_one_lt houtPos.1 (by rw [hcs1, Nat.mul_one] at hCB; exact hCB)) fun ch r col => ?_
      rw [hPixEq ch r col, ← hRPix]; congr 1 <;> apply Fin.ext <;> dsimp only <;>
        simp only [hcs1, hhs1, beq_iff_eq.mp hh0Eq, beq_iff_eq.mp hw0Eq, Nat.zero_add, Nat.mul_one]
    · cases hE; exact finishSlice4D hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hCB hHB hWB fun ch r col => by rw [hPixEq ch r col, ← hRPix]

private theorem extractCoreSlice_3d {ctx : StepCtx} {res : CoreExtractResult}
    {slVal : TensorVal UInt16} {hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2 : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims} {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape ctx.sEnv inId = some ([hIn, mIn, kIn], inDims)) (htxEnv : ctx.cEnv inId = some txVal)
    (htxSh : txVal.shape = [hIn, mIn, kIn]) (htyShRaw : slVal.shape = [hOut, mOut, kOut])
    (hInD3 : inDims = { c := hIn * mIn, h := 1, w := kIn }) (hOutD3 : outDims = { c := hOut * mOut, h := 1, w := kOut })
    (hhInPos : 0 < hIn) (hmInPos : 0 < mIn) (hmOutPos : 0 < mOut)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims)) (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[b0, b1, b2] #[e0, e1, e2] #[1, 1, 1] txVal = some slVal)
    (hext : (if b0 < e0 && e0 <= hIn && b1 < e1 && e1 <= mIn && b2 < e2 && e2 <= kIn && hOut == e0 - b0 && mOut == e1 - b1 && kOut == e2 - b2 then
        if b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn then
          some ([], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else if b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0 then
          some ([DagAneNode.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims 0 0 b2 1 1], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else if b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn then
          some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims (b0 * mIn)], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else if hIn == 1 && hOut == 1 && b0 == 0 && e0 == 1 && b2 == 0 && e2 == kIn then
          some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims b1], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else none
      else none) = some res) : StepPost ctx outId slVal res := by
  subst hInD3 hOutD3
  obtain ⟨hSlCond, hext1⟩ := option_ite_some_none hext; clear hext
  obtain ⟨h5, hhOEq, hmOEq, hkOEq⟩ := band4 hSlCond; obtain ⟨h2, he1L, hb2e, he2L⟩ := band4 h5
  obtain ⟨hb0e, he0L, hb1e⟩ := band3 h2; clear hSlCond h5 h2
  have hhOEq := beq_iff_eq.mp hhOEq; have hmOEq := beq_iff_eq.mp hmOEq; have hkOEq := beq_iff_eq.mp hkOEq
  have hb0e := of_decide_eq_true hb0e; have he0L := of_decide_eq_true he0L
  have hInChOf : ∀ ch : Fin (hOut * mOut), (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < hIn * mIn := fun ch =>
    mul_add_lt_mul (nat_add_lt_of_lt_sub hb0e he0L (hhOEq ▸ Nat.div_lt_of_lt_mul (Nat.mul_comm hOut mOut ▸ ch.isLt)))
      (nat_add_lt_of_lt_sub (of_decide_eq_true hb1e) (of_decide_eq_true he1L) (hmOEq ▸ Nat.mod_lt _ hmOutPos))
  have hKB : b2 + kOut ≤ kIn := by rw [hkOEq, Nat.add_sub_cancel' (Nat.le_of_lt (of_decide_eq_true hb2e))]; exact of_decide_eq_true he2L
  have hPix3 : ∀ (ch : Fin (hOut * mOut)) (r : Fin 1) (col : Fin kOut),
      tensorValToTensorLogical { c := hOut * mOut, h := 1, w := kOut } slVal htyLog ch r col =
        tensorValToTensorLogical { c := hIn * mIn, h := 1, w := kIn } txVal htxLog
          ⟨(b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut), hInChOf ch⟩ ⟨0, Nat.zero_lt_one⟩
          ⟨b2 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt b2) hKB⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [ch.val / mOut, ch.val % mOut, col.val]) (inCoords := [b0 + ch.val / mOut, b1 + ch.val % mOut, b2 + col.val]) hEvSl
      (by rw [htyShRaw, Nat.lt_one_iff.mp r.isLt]; exact unflatten_flatIdx4D_3d hOut mOut kOut ch col)
      (by rw [htxSh]; change [b0 + ch.val / mOut * 1, b1 + ch.val % mOut * 1, b2 + col.val * 1] = _; simp only [Nat.mul_one])
      (by rw [htxSh, flatIndex_3d])
  rcases option_ite_elim hext1 with ⟨hNoOp, hE⟩ | ⟨_, hext2⟩
  · cases hE; obtain ⟨h2, he0In, he1In, he2In⟩ := band4 hNoOp; obtain ⟨hb00, hb10, hb20⟩ := band3 h2; clear hNoOp h2
    have hb00 := beq_iff_eq.mp hb00; have hb10 := beq_iff_eq.mp hb10; have hb20 := beq_iff_eq.mp hb20
    have hhEq : hOut = hIn := by rw [hhOEq, beq_iff_eq.mp he0In, hb00, Nat.sub_zero]
    have hmEq : mOut = mIn := by rw [hmOEq, beq_iff_eq.mp he1In, hb10, Nat.sub_zero]
    have hkEq : kOut = kIn := by rw [hkOEq, beq_iff_eq.mp he2In, hb20, Nat.sub_zero]
    subst hhEq hmEq hkEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hRec : ch.val / mOut * mOut + ch.val % mOut = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    rw [hPix3 ch r col]; congr 1 <;> apply Fin.ext
    · dsimp only; rw [hb00, hb10, Nat.zero_add, Nat.zero_add, hRec]
    · exact (Nat.lt_one_iff.mp r.isLt).symm
    · dsimp only; rw [hb20, Nat.zero_add]
  · clear hext1; rcases option_ite_elim hext2 with ⟨hWSl, hE⟩ | ⟨_, hext3⟩
    · cases hE; obtain ⟨hb00, he0In, hb10, he1In⟩ := band4 (band_l hWSl); clear hWSl
      have hb00 := beq_iff_eq.mp hb00; have hb10 := beq_iff_eq.mp hb10
      have hhEq : hOut = hIn := by rw [hhOEq, beq_iff_eq.mp he0In, hb00, Nat.sub_zero]
      have hmEq : mOut = mIn := by rw [hmOEq, beq_iff_eq.mp he1In, hb10, Nat.sub_zero]
      refine finishSlice4D hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv
        (by dsimp only; rw [hhEq, hmEq, Nat.zero_add, Nat.mul_one]; exact Nat.sub_lt (Nat.mul_pos hhInPos hmInPos) Nat.zero_lt_one)
        Nat.zero_lt_one hKB fun ch r col => ?_
      have hRec : ch.val / mOut * mIn + ch.val % mOut = ch.val := by rw [← hmEq, Nat.mul_comm, Nat.div_add_mod]
      rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
      · dsimp only; rw [hb00, hb10, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.mul_one, hRec]
      · dsimp only; rw [Nat.zero_add, Nat.mul_one, Nat.lt_one_iff.mp r.isLt]
    · clear hext2; rcases option_ite_elim hext3 with ⟨hHSl, hE⟩ | ⟨_, hext4⟩
      · cases hE
        obtain ⟨hb10, he1In, hb20, he2In⟩ := band4 hHSl; clear hHSl
        have hb10 := beq_iff_eq.mp hb10; have hb20 := beq_iff_eq.mp hb20
        have hmEq : mOut = mIn := by rw [hmOEq, beq_iff_eq.mp he1In, hb10, Nat.sub_zero]
        have hkEq : kOut = kIn := by rw [hkOEq, beq_iff_eq.mp he2In, hb20, Nat.sub_zero]
        refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv rfl hkEq
          (by dsimp only; rw [hmEq, hhOEq, ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hb0e)]; exact Nat.mul_le_mul_right mIn he0L) fun ch r col => ?_
        have hRec : (b0 + ch.val / mOut) * mIn + ch.val % mOut = b0 * mIn + ch.val := by
          rw [Nat.add_mul, Nat.add_assoc, ← hmEq, Nat.mul_comm (ch.val / mOut) mOut, Nat.div_add_mod]
        rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
        · dsimp only; rw [hb10, Nat.zero_add, hRec]
        · exact (Nat.lt_one_iff.mp r.isLt).symm
        · dsimp only; rw [hb20, Nat.zero_add]
      · clear hext3; obtain ⟨hMSl, hE⟩ := option_ite_some_none hext4; clear hext4; cases hE
        obtain ⟨h3, _, hb20, he2In⟩ := band4 hMSl
        obtain ⟨hhIn1, hhOut1, hb00⟩ := band3 h3; clear hMSl h3
        have hhIn1 := beq_iff_eq.mp hhIn1; have hhOut1 := beq_iff_eq.mp hhOut1
        have hb00 := beq_iff_eq.mp hb00; have hb20 := beq_iff_eq.mp hb20
        have hkEq : kOut = kIn := by rw [hkOEq, beq_iff_eq.mp he2In, hb20, Nat.sub_zero]
        refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv rfl hkEq
          (by dsimp only; rw [hhIn1, hhOut1, Nat.one_mul, Nat.one_mul, hmOEq,
                Nat.add_sub_cancel' (Nat.le_of_lt (of_decide_eq_true hb1e))]
              exact of_decide_eq_true he1L) fun ch r col => ?_
        have hchLt : ch.val < mOut := by simpa only [hhOut1, Nat.one_mul] using ch.isLt
        rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
        · dsimp only
          rw [hb00, Nat.div_eq_of_lt hchLt, Nat.mod_eq_of_lt hchLt, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
        · exact (Nat.lt_one_iff.mp r.isLt).symm
        · dsimp only; rw [hb20, Nat.zero_add]

private theorem extractCoreSlice_2d {ctx : StepCtx} {res : CoreExtractResult}
    {slVal : TensorVal UInt16} {cIn cOut c0 c1 sC : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape ctx.sEnv inId = some ([1, cIn], inDims))
    (htxEnv : ctx.cEnv inId = some txVal) (htxSh : txVal.shape = [1, cIn])
    (htyShRaw : slVal.shape = [1, cOut])
    (hInD2 : inDims = { c := cIn, h := 1, w := 1 }) (hOutD2 : outDims = { c := cOut, h := 1, w := 1 })
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[0, c0] #[1, c1] #[1, sC] txVal = some slVal)
    (hext : (if sC >= 1 && c0 < c1 && c1 <= cIn && cOut == ceilDiv (c1 - c0) sC then
        if c0 == 0 && c1 == cIn && sC == 1 then
          some ([], (outId, [1, cOut], outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else
          let cStep := if cOut == 1 then 1 else sC
          if cStep == 1 then
            some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0],
              (outId, [1, cOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
          else
            some ([DagAneNode.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 0 0 cStep 1],
              (outId, [1, cOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
      else none) = some res) :
    StepPost ctx outId slVal res := by
  subst hInD2 hOutD2
  obtain ⟨hSlCond, hext1⟩ := option_ite_some_none hext; clear hext
  obtain ⟨hsCGe, hc01, hc1Le, hcOEq⟩ := band4 hSlCond; clear hSlCond
  have hcOEq := beq_iff_eq.mp hcOEq
  let cStep := if cOut == 1 then 1 else sC
  have hCB : c0 + (cOut - 1) * cStep < cIn :=
    slice_step_bound_lt (of_decide_eq_true hsCGe) (of_decide_eq_true hc01) (of_decide_eq_true hc1Le) hcOEq
  have hPix2 : ∀ (ch : Fin cOut) (r : Fin 1) (col : Fin 1),
      tensorValToTensorLogical { c := cOut, h := 1, w := 1 } slVal htyLog ch r col =
        tensorValToTensorLogical { c := cIn, h := 1, w := 1 } txVal htxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [0, ch.val]) (inCoords := [0, c0 + ch.val * cStep]) hEvSl
      (by rw [htyShRaw, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt]; exact unflatten_flatIdx4D_2d cOut ch)
      (by rw [htxSh]; change [0 + 0 * 1, c0 + ch.val * sC] = _
          simp only [cStep, Nat.add_zero, Nat.mul_one, slice_mul_step_eq (s := sC) ch.isLt])
      (by rw [htxSh, flatIndex_2d])
  rcases option_ite_elim hext1 with ⟨hNoOp, hE⟩ | ⟨_, hext2⟩
  · cases hE
    obtain ⟨hc00, hc1In, hsC1⟩ := band3 hNoOp; clear hNoOp
    have hc00 := beq_iff_eq.mp hc00; have hsC1 := beq_iff_eq.mp hsC1
    rw [hc00, beq_iff_eq.mp hc1In, hsC1, Nat.sub_zero, ceilDiv_one_eq] at hcOEq; subst hcOEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hcs1 : cStep = 1 := by dsimp only [cStep]; rw [hsC1]; cases (cOut == 1) <;> rfl
    rw [hPix2 ch r col]; congr 1 <;> apply Fin.ext
    · dsimp only; rw [hc00, hcs1, Nat.zero_add, Nat.mul_one]
    · exact (Nat.lt_one_iff.mp r.isLt).symm
    · exact (Nat.lt_one_iff.mp col.isLt).symm
  · clear hext1
    rcases option_ite_elim hext2 with ⟨hStep1, hE⟩ | ⟨_, hE⟩
    · cases hE
      have hcs1 : cStep = 1 := beq_iff_eq.mp hStep1
      refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv rfl rfl
        (nat_add_le_of_sub_one_lt houtPos.1 (by rw [hcs1, Nat.mul_one] at hCB; exact hCB)) fun ch r col => ?_
      rw [hPix2 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
      · dsimp only; rw [hcs1, Nat.mul_one]
      · exact (Nat.lt_one_iff.mp r.isLt).symm
      · exact (Nat.lt_one_iff.mp col.isLt).symm
    · cases hE
      refine finishSlice4D hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv
        hCB Nat.zero_lt_one (Nat.le_refl _) fun ch r col => ?_
      rw [hPix2 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
      · dsimp only; rw [Nat.zero_add, Nat.mul_one, Nat.lt_one_iff.mp r.isLt]
      · dsimp only; rw [Nat.zero_add, Nat.lt_one_iff.mp col.isLt]

private theorem extractCoreSlice_step {ctx : StepCtx} {res : CoreExtractResult}
    {beg en st : Array Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.slice beg en st) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .slice beg en st, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, inId, inLog, inDims, houtLog, houtPos, rfl, hinSh, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ :=
    resolve_in_val hPre hinSh
  have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
  change (evalSlice beg en st txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨slVal, hEvSl, rfl⟩
  obtain ⟨hSlLen, hBLen, hELen, hSLen⟩ := evalSlice_lengths hEvSl
  rw [htyShRaw, htxSh] at hSlLen; rw [htxSh] at hBLen hELen hSLen
  have htyLog : logicalToDims? slVal.shape = some outDims := htyShRaw ▸ houtLog
  rcases beg with ⟨begL⟩; rcases en with ⟨enL⟩; rcases st with ⟨stL⟩
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext1 hEvSl htyShRaw houtLog hSlLen hBLen hELen hSLen
  clear hlu
  rcases sameRankDims_cases (htxSh ▸ htxLog) houtLog hSlLen with
    ⟨cI, hI, wI, cO, hO, wO, rfl, rfl, hInD4, hOutD4⟩ |
    ⟨hIn, mIn, kIn, hOut, mOut, kOut, rfl, rfl, hInD3, hOutD3, hhInPos, hmInPos, _, hmOutPos⟩ |
    ⟨cIn, cOut, rfl, rfl, hInD2, hOutD2⟩
  · obtain ⟨g0, c0, h0, w0, rfl⟩ := list_len_4 hBLen; clear hBLen
    obtain ⟨e0, c1, h1, w1, rfl⟩ := list_len_4 hELen; clear hELen
    obtain ⟨s0, sC, sH, s3, rfl⟩ := list_len_4 hSLen; clear hSLen
    obtain ⟨hg0, he0, hs0, hs3, hext2⟩ := match_slice_4d hext1; clear hext1; subst hg0 he0 hs0 hs3
    exact extractCoreSlice_4d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
      hInD4 hOutD4 hRInSh hrxEnv hRPix hEvSl hext2
  · obtain ⟨b0, b1, b2, rfl⟩ := list_len_3 hBLen; clear hBLen
    obtain ⟨e0, e1, e2, rfl⟩ := list_len_3 hELen; clear hELen
    obtain ⟨s0, s1, s2, rfl⟩ := list_len_3 hSLen; clear hSLen
    obtain ⟨hs0, hs1, hs2, hext2⟩ := match_slice_3d hext1; clear hext1; subst hs0 hs1 hs2
    exact extractCoreSlice_3d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
      hInD3 hOutD3 hhInPos hmInPos hmOutPos hRInSh hrxEnv hRPix hEvSl hext2
  · obtain ⟨g0, c0, rfl⟩ := list_len_2 hBLen; clear hBLen
    obtain ⟨e0, c1, rfl⟩ := list_len_2 hELen; clear hELen
    obtain ⟨s0, sC, rfl⟩ := list_len_2 hSLen; clear hSLen
    obtain ⟨hg0, he0, hs0, hext2⟩ := match_slice_2d hext1; clear hext1; subst hg0 he0 hs0
    exact extractCoreSlice_2d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
      hInD2 hOutD2 hRInSh hrxEnv hRPix hEvSl hext2

private theorem concatValsMatch_logical :
    ∀ {vs : List (TensorVal UInt16)} {es : List (List Nat × TensorDims)}
      {ts' : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vs es ts' → ∀ p ∈ es, logicalToDims? p.1 = some p.2
  | [], [], [], _, _, hp => by cases hp
  | [], _ :: _, _, hm, _, _ => False.elim hm
  | [], [], _ :: _, hm, _, _ => False.elim hm
  | _ :: _, [], _, hm, _, _ => False.elim hm
  | _ :: _, _ :: _, [], hm, _, _ => False.elim hm
  | _ :: _, ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, ⟨rfl, hvSh, ⟨hvLog, _⟩, hRest⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [← hvSh]; exact hvLog
    · exact concatValsMatch_logical hRest p hp'

private theorem evalConcat_pixel_eq {axis : Nat} {v0 : TensorVal UInt16} {vsRest : List (TensorVal UInt16)}
    {catVal srcT : TensorVal UInt16} {outDims : TensorDims}
    {htyLog : logicalToDims? catVal.shape = some outDims}
    {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w}
    (outCoords : List Nat) {inCoords : List Nat} {axVal localAx : Nat}
    (hEvCat : evalConcat axis (v0 :: vsRest) = some catVal)
    (hUnf : unflatten catVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hv0Len : v0.shape.length = outCoords.length)
    (hAx : outCoords.getD axis 0 = axVal)
    (hCL : concatLookup axis (v0 :: vsRest) axVal = some (srcT, localAx))
    (hFlt : flatIndex srcT.shape inCoords < shapeProd srcT.shape)
    (hInCoords : (List.range outCoords.length).map
      (fun i => if i == axis then localAx else outCoords.getD i 0) = inCoords) :
    tensorValToTensorLogical outDims catVal htyLog ch r col =
      srcT.data ⟨flatIndex srcT.shape inCoords, hFlt⟩ := by
  unfold evalConcat at hEvCat
  obtain ⟨_, hEvCat⟩ := option_ite_none_some hEvCat
  obtain ⟨_, hEvCat⟩ := option_ite_none_some hEvCat
  obtain ⟨_, hEvCat⟩ := option_dite_some hEvCat
  cases Option.some.inj hEvCat
  dsimp only [tensorValToTensorLogical]
  have hMap : (List.range v0.shape.length).map
      (fun i => if i == axis then localAx else outCoords.getD i 0) = inCoords := by
    rw [hv0Len]; exact hInCoords
  simp only [hUnf, hAx, hCL, hMap, hFlt, ↓reduceDIte]

private theorem resolveCoreConcatInputs_inputs_fp16
    {allowLogical : Bool} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {aEnv : CoreAliasEnv} :
    ∀ {ins : List ValueId} {mat mat' : CoreMatState} {nid nid' : ValueId}
      {rIns : List ValueId} {inPairs : List (List Nat × TensorDims)},
      resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid ins =
        some (rIns, inPairs, mat', nid') →
      ∀ v ∈ ins, (lookupLogicalShape sEnv v).isSome = true ∨ (lookupCoreConst constEnv v).isSome = true := by
  intro ins; induction ins with
  | nil => intro _ _ _ _ _ _ _ _ hv; cases hv
  | cons iv rest ih =>
    intro mat mat' nid nid' rIns inPairs hRes v hv
    dsimp only [resolveCoreConcatInputs] at hRes
    cases hls : lookupLogicalShape sEnv iv with
    | some p =>
      rw [hls] at hRes; dsimp only at hRes
      cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid rest with
      | none => rw [hTail] at hRes; cases hRes
      | some t =>
        rcases List.mem_cons.mp hv with rfl | hInRest
        · exact Or.inl (isSome_of_eq_some hls)
        · exact ih hTail v hInRest
    | none =>
      rw [hls] at hRes; dsimp only at hRes
      cases hlc : lookupCoreConst constEnv iv with
      | none => rw [hlc] at hRes; cases hRes
      | some cp =>
        rcases cp with ⟨cSh, cWords⟩; rw [hlc] at hRes; dsimp only at hRes
        cases hcd : (if allowLogical then logicalToDims? cSh else parseDims4DList? cSh) with
        | none => rw [hcd] at hRes; cases hRes
        | some cDims =>
          rw [hcd] at hRes; dsimp only at hRes
          obtain ⟨_, hRes1⟩ := option_ite_some_none hRes
          cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv
              (bindStaticConst mat iv cDims cWords nid).2.1
              (bindStaticConst mat iv cDims cWords nid).2.2 rest with
          | none => rw [hTail] at hRes1; cases hRes1
          | some t =>
            rcases List.mem_cons.mp hv with rfl | hInRest
            · exact Or.inr (isSome_of_eq_some hlc)
            · exact ih hTail v hInRest

private theorem resolveCoreConcatInputs_step
    {allowLogical : Bool} {synthBase : ValueId} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {cEnv : Env UInt16}
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hTyped : CoreEnvTyped sEnv cEnv)
    (hConstTyped : CoreConstEnvTyped constEnv cEnv)
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv) :
    ∀ {ins : List ValueId} {mat mat' : CoreMatState} {nid nid' : ValueId}
      {rIns : List ValueId} {inPairs : List (List Nat × TensorDims)} {cEnvExt : Env UInt16},
      synthBase ≤ nid →
      CoreMatStateValid synthBase nid sEnv constEnv cEnvExt mat →
      (∀ v < synthBase, cEnvExt v = cEnv v) →
      resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid ins =
        some (rIns, inPairs, mat', nid') →
      ∃ (cEnvExt' : Env UInt16) (vals : List (TensorVal UInt16)) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        nid ≤ nid' ∧
        mat'.qEnv = mat.qEnv ∧
        (∀ v < nid, cEnvExt' v = cEnvExt v) ∧
        CoreMatStateValid synthBase nid' sEnv constEnv cEnvExt' mat' ∧
        lookupAll cEnv ins = some vals ∧
        CoreConcatInputs cEnvExt' rIns (inPairs.map Prod.snd) ts ∧
        ConcatValsMatch vals inPairs ts ∧
        vals.length = inPairs.length ∧
        (∀ (i : Nat) (hi1 : i < vals.length) (hi2 : i < inPairs.length), vals[i].shape = inPairs[i].1) ∧
        (∀ v ∈ rIns, v < nid' ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) := by
  intro ins; induction ins with
  | nil =>
    intro mat mat' nid nid' rIns inPairs cEnvExt _ hMatValid _ hRes
    cases hRes
    exact ⟨cEnvExt, [], [], Nat.le_refl _, rfl, (fun _ _ => rfl), hMatValid, rfl, trivial, trivial,
      rfl, (fun _ h _ => by cases h), (fun _ hm => by cases hm)⟩
  | cons iv rest ih =>
    intro mat mat' nid nid' rIns inPairs cEnvExt hBaseLe hMatValid hExtAgree hRes
    dsimp only [resolveCoreConcatInputs] at hRes
    cases hls : lookupLogicalShape sEnv iv with
    | some p =>
      rcases p with ⟨logSh0, d0⟩
      rw [hls] at hRes; dsimp only at hRes
      cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid rest with
      | none => rw [hTail] at hRes; cases hRes
      | some resRest =>
        rcases resRest with ⟨rRest, pRest, matR, nidR⟩
        rw [hTail] at hRes
        rcases Prod.mk.inj (Option.some.inj hRes) with ⟨rfl, hEq1⟩
        rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        obtain ⟨cEnvExt', valsRest, tsRest, hNidLe, hQEq, hAgree', hMatValid', hLuRest, hCciRest,
          hMatchRest, hLenRest, hShRest, hInBndRest⟩ := ih hBaseLe hMatValid hExtAgree hTail
        obtain ⟨txVal, hTxEnv, hTxSh, hTxLog⟩ := hTyped iv logSh0 d0 hls
        obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hAlias.2 iv logSh0 d0 hls
        obtain ⟨rxVal, hRxLog, hRxEnv, hRPix⟩ := hRInFn txVal hTxLog hTxEnv
        have hRInLt : resolveAlias aEnv iv < synthBase := lookupLogicalShape_lt hShapeLt hRInSh
        have hRxExt' : cEnvExt' (resolveAlias aEnv iv) = some rxVal :=
          (hAgree' _ (Nat.lt_of_lt_of_le hRInLt hBaseLe)).trans ((hExtAgree _ hRInLt).trans hRxEnv)
        refine ⟨cEnvExt', txVal :: valsRest, ⟨d0, tensorValToTensorLogical d0 rxVal hRxLog⟩ :: tsRest,
          hNidLe, hQEq, hAgree', hMatValid',
          by dsimp only [lookupAll]; rw [hTxEnv, hLuRest],
          ⟨rfl, ⟨rxVal, hRxLog, hRxExt', fun _ _ _ => rfl⟩, hCciRest⟩,
          ⟨rfl, hTxSh, ⟨hTxLog, fun ch r col => hRPix ch r col⟩, hMatchRest⟩,
          congrArg Nat.succ hLenRest,
          fun i hi1 hi2 => by
            cases i with
            | zero => exact hTxSh
            | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2),
          fun v hv => (List.mem_cons.mp hv).elim
            (fun hEq => hEq ▸ ⟨Nat.lt_of_lt_of_le hRInLt (Nat.le_trans hBaseLe hNidLe),
              fun _ => isSome_of_eq_some hRInSh⟩)
            (hInBndRest v)⟩
    | none =>
      rw [hls] at hRes; dsimp only at hRes
      cases hlc : lookupCoreConst constEnv iv with
      | none => rw [hlc] at hRes; cases hRes
      | some cp =>
        rcases cp with ⟨cSh, cWords⟩; rw [hlc] at hRes; dsimp only at hRes
        cases hcd : (if allowLogical then logicalToDims? cSh else parseDims4DList? cSh) with
        | none => rw [hcd] at hRes; cases hRes
        | some cDims =>
          rw [hcd] at hRes; dsimp only at hRes
          obtain ⟨hCond, hRes1⟩ := option_ite_some_none hRes
          have hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w) := beq_iff_eq.mp (band_l hCond)
          have hCLog : logicalToDims? cSh = some cDims := by
            cases allowLogical
            · exact outDims?_to_logicalToDims (allowLogical := false) (sh := cSh.toArray) hcd
            · exact hcd
          have hCPos := logicalToDims_pos hCLog
          obtain ⟨_, tcVal, hTcEnv, hTcSh, hTcData⟩ := hConstTyped iv cSh cWords hlc
          have hMatStep := bindStaticConst_step hBaseLe hlc hCPos hCWordsSz hMatValid
          have hQBind := bindStaticConst_qEnv mat iv cDims cWords nid
          generalize hBT : bindStaticConst mat iv cDims cWords nid = bindRes at hRes1 hMatStep hQBind
          rcases bindRes with ⟨constVid, mat1, nid1⟩; dsimp only at hRes1 hMatStep hQBind
          obtain ⟨cEnvMat, hNid1Ge, hCvLo, hCvLt, hMatAgree, hMatValid1,
            ⟨tMat, hMatLog, hMatEnv, hMatPix⟩⟩ := hMatStep
          cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat1 nid1 rest with
          | none => rw [hTail] at hRes1; cases hRes1
          | some resRest =>
            rcases resRest with ⟨rRest, pRest, matR, nidR⟩
            rw [hTail] at hRes1
            rcases Prod.mk.inj (Option.some.inj hRes1) with ⟨rfl, hEq1⟩
            rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
            rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
            have hAgreeMatBase : ∀ v < synthBase, cEnvMat v = cEnv v :=
              fun v hv => (hMatAgree v (Nat.lt_of_lt_of_le hv hBaseLe)).trans (hExtAgree v hv)
            obtain ⟨cEnvExt', valsRest, tsRest, hNid2Ge, hQEqRest, hAgree2, hMatValid2, hLuRest,
              hCciRest, hMatchRest, hLenRest, hShRest, hInBndRest⟩ :=
              ih (Nat.le_trans hBaseLe hNid1Ge) hMatValid1 hAgreeMatBase hTail
            have hMatEnv' : cEnvExt' constVid = some tMat := (hAgree2 constVid hCvLt).trans hMatEnv
            have hTcLog : logicalToDims? tcVal.shape = some cDims := hTcSh.symm ▸ hCLog
            refine ⟨cEnvExt', tcVal :: valsRest, ⟨cDims, tensorValToTensorLogical cDims tMat hMatLog⟩ :: tsRest,
              Nat.le_trans hNid1Ge hNid2Ge, hQEqRest.trans hQBind,
              (fun v hv => (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hMatAgree v hv)),
              hMatValid2,
              by dsimp only [lookupAll]; rw [hTcEnv, hLuRest],
              ⟨rfl, ⟨tMat, hMatLog, hMatEnv', fun _ _ _ => rfl⟩, hCciRest⟩,
              ⟨rfl, hTcSh, ⟨hTcLog, fun ch r col => by
                rw [hMatPix ch r col]
                exact (hTcData ⟨flatIdx4D cDims ch.val r.val col.val, _⟩).symm⟩, hMatchRest⟩,
              congrArg Nat.succ hLenRest,
              fun i hi1 hi2 => by
                cases i with
                | zero => exact hTcSh
                | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2),
              fun v hv => (List.mem_cons.mp hv).elim
                (fun hEq => hEq ▸ ⟨Nat.lt_of_lt_of_le hCvLt hNid2Ge,
                  fun hlt => absurd hlt (Nat.not_lt_of_ge hCvLo)⟩)
                (hInBndRest v)⟩

private theorem extractCoreConcat_step {ctx : StepCtx} {res : CoreExtractResult}
    {axis : Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.concat axis) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .concat axis, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, houtLog, houtPos, hext1⟩ :=
    fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  by_cases hSzLt2 : (Array.mk ins).size < 2
  · rw [ite_t hSzLt2] at hext1; cases hext1
  · rw [ite_f hSzLt2] at hext1; clear hSzLt2; revert hext1
    cases hResIn : resolveCoreConcatInputs allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId ins with
    | none => intro hext1; cases hext1
    | some rTuple =>
      rcases rTuple with ⟨rIns, inPairs, mat', nid'⟩
      intro hext1
      let inDims := inPairs.map Prod.snd
      have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
      have hPresShape := lookupLogicalShape_cons_pres (outLog := outTy.shape.toList) (outDims := outDims) hfreshS
      obtain ⟨cEnvExt', vals, ts, hNidLe, hQEnv', hAgreeExt', hMatValid', hLuVals, hCci', hMatch,
        hLenV, hShV, hInBnd⟩ :=
        resolveCoreConcatInputs_step hPre.shapeLt hPre.envTyped hPre.constTyped hPre.aliasValid
          hPre.baseLe hPre.matValid hPre.extAgree hResIn
      have hValsEq : inVals = vals := Option.some.inj (hlu.symm.trans hLuVals)
      subst hValsEq; clear hlu hLuVals hResIn
      change (evalConcat axis inVals).map (fun r => [r]) = some [tyVal] at hopEval
      simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
      rcases hopEval with ⟨catVal, hEvCat, rfl⟩
      cases hInValsCons : inVals with
      | nil => rw [hInValsCons] at hEvCat; cases hEvCat
      | cons v0 vsRest =>
        rw [hInValsCons] at hEvCat
        let envF : Env UInt16 := Env.set cEnvExt' outId catVal
        have hAgreeF : ∀ v < ctx.synthBase, envF v = Env.set ctx.cEnv outId catVal v := fun v hv => by
          dsimp only [envF]; unfold Env.set
          by_cases heq : (v == outId) = true
          · simp only [heq, ↓reduceIte]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte,
              hAgreeExt' v (Nat.lt_of_lt_of_le hv hPre.baseLe), hPre.extAgree v hv]
        have hPresSynF : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → envF v = ctx.cEnvExt v :=
          fun v hlo hhi =>
            (envSet_ne cEnvExt' (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) catVal).trans (hAgreeExt' v hhi)
        have hPresSynNid' : ∀ v, ctx.synthBase ≤ v → v < nid' → envF v = cEnvExt' v :=
          fun v hlo _ => envSet_ne cEnvExt' (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) catVal
        have hMatF : CoreMatStateValid ctx.synthBase nid'
            ((outId, outTy.shape.toList, outDims) :: ctx.sEnv) ctx.constEnv envF mat' :=
          coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSynNid' hMatValid'
        have hCciF : CoreConcatInputs envF rIns inDims ts :=
          coreConcatInputs_of_agree hCci' fun v hv => by
            apply envSet_ne; intro hEq; subst hEq
            have hSome := (hInBnd v hv).2 hOutLt
            rw [hfreshS] at hSome; cases hSome
        have hInBndF : ∀ v ∈ rIns, v < nid' ∧
            (v < ctx.synthBase → (lookupLogicalShape ((outId, outTy.shape.toList, outDims) :: ctx.sEnv) v).isSome = true) :=
          fun v hv => ⟨(hInBnd v hv).1, fun hlt => by
            have hs := (hInBnd v hv).2 hlt
            cases hlv : lookupLogicalShape ctx.sEnv v with
            | none => rw [hlv] at hs; cases hs
            | some e => exact isSome_of_eq_some (hPresShape v e.1 e.2 hlv)⟩
        have finishConcat : ∀ (cn : DagAneNode), cn.outId = outId → cn.inIds = rIns →
            CoreNodeSatisfied envF cn →
            StepPost ctx outId catVal ([cn], (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, mat', nid') :=
          fun cn hCnOut hCnIn hSat =>
            finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hQEnv' hNidLe
              hAgreeF hPresSynF hMatF
              (forall_mem_singleton ⟨hSat, hCnOut ▸ Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hPre.baseLe hNidLe),
                fun _ => by rw [hCnOut]; exact lookupLogicalShape_head_isSome ..,
                fun v hv => hInBndF v (hCnIn ▸ hv)⟩)
        have hv0ShOf : ∀ k, (∀ p ∈ inPairs, p.1.length = k) → v0.shape.length = k := fun k hAll => by
          have h0 : 0 < inVals.length := by rw [hInValsCons]; exact Nat.zero_lt_succ _
          have h0p : 0 < inPairs.length := hLenV ▸ h0
          have hsh0 := hShV 0 h0 h0p
          simp only [hInValsCons, List.getElem_cons_zero] at hsh0
          rw [hsh0]; exact hAll _ (List.getElem_mem h0p)
        clear hCci' hLenV hShV hAgreeExt' hMatValid' hInBnd hPresShape
        rcases outTy with ⟨⟨outShL⟩, outDt⟩
        dsimp only at hext1 htyShRaw houtLog finishConcat
        rcases logicalToDims_cases houtLog with
          ⟨cO, hO, wO, rfl, hOutD4, _, _, _⟩ | ⟨a0, a1, a2, rfl, hOutD3, _, _, _⟩ | ⟨a1, rfl, hOutD2, _⟩
        · have htySh4 : catVal.shape = [1, outDims.c, outDims.h, outDims.w] := by rw [htyShRaw, hOutD4]
          obtain ⟨hNot4F, hext4⟩ := option_ite_none_some hext1; clear hext1
          have hAll4 : ∀ p ∈ inPairs, p.1.length = 4 := fun p hp =>
            beq_iff_eq.mp (List.all_eq_true.mp (eq_true_of_not_eq_false hNot4F) p hp)
          have hv0Len : v0.shape.length = 4 := hv0ShOf 4 hAll4
          clear hNot4F hv0ShOf hOutD4
          rcases option_ite_elim hext4 with ⟨hAx1, hext4'⟩ | ⟨_, hext4'⟩
          · clear hext4; have hAxEq1 : axis = 1 := beq_iff_eq.mp hAx1; subst hAxEq1
            obtain ⟨hCatCond, hE⟩ := option_ite_some_none hext4'; clear hext4'; cases hE
            have hSumC : cConcatSumC inDims = outDims.c := beq_iff_eq.mp (band_r hCatCond)
            have hAllHW : ∀ d ∈ inDims, d.h = outDims.h ∧ d.w = outDims.w := fun d hd =>
              have h := List.all_eq_true.mp (band_l hCatCond) d hd
              ⟨beq_iff_eq.mp (band_l h), beq_iff_eq.mp (band_r h)⟩
            refine finishConcat (.cConcat rIns outId inDims outDims) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_4d_c hMatch outDims.h outDims.w ch.val r col
                (fun p hp => ⟨hAll4 p hp, hAllHW p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩)
                (by rw [show inPairs.map Prod.snd = inDims from rfl, hSumC]; exact ch.isLt)
            rw [evalConcat_pixel_eq [0, ch.val, r.val, col.val] hEvCat (by rw [htySh4]; exact unflatten_flatIdx4D outDims ch r col)
              hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl]
            exact hEqPix
          · clear hext4
            obtain ⟨hHwAx, hext4''⟩ := option_ite_some_none hext4'; clear hext4'
            simp only [Bool.or_eq_true, beq_iff_eq] at hHwAx
            obtain ⟨hCatCond, hE⟩ := option_ite_some_none hext4''; clear hext4''; cases hE
            have hCompat := band_l hCatCond
            have hSumEq : hwConcatSumAxis axis inDims = if axis == 2 then outDims.h else outDims.w :=
              beq_iff_eq.mp (band_r hCatCond)
            have hAllD : ∀ p ∈ inPairs, p.1.length = 4 ∧ p.2.c = outDims.c ∧
                (axis = 2 → p.2.w = outDims.w) ∧ (axis = 3 → p.2.h = outDims.h) := by
              intro p hp
              have hd : p.2 ∈ inDims := List.mem_map.mpr ⟨p, hp, rfl⟩
              rcases hHwAx with h2 | h3
              · rw [h2] at hCompat; rw [beq_self_eq_true, ite_bt] at hCompat
                have h := List.all_eq_true.mp hCompat p.2 hd
                exact ⟨hAll4 p hp, beq_iff_eq.mp (band_l h), fun _ => beq_iff_eq.mp (band_r h), fun h3 => by rw [h2] at h3; cases h3⟩
              · rw [h3] at hCompat; rw [show ((3 : Nat) == 2) = false from rfl, ite_bf] at hCompat
                have h := List.all_eq_true.mp (band_l hCompat) p.2 hd
                exact ⟨hAll4 p hp, beq_iff_eq.mp (band_l h), (fun h2 => by rw [h3] at h2; cases h2), fun _ => beq_iff_eq.mp (band_r h)⟩
            refine finishConcat (.hwConcat rIns outId inDims outDims axis) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            have hCoordLt : (if axis == 2 then r.val else col.val) < hwConcatSumAxis axis (inPairs.map Prod.snd) := by
              rw [show inPairs.map Prod.snd = inDims from rfl, hSumEq]
              rcases hHwAx with rfl | rfl; exact r.isLt; exact col.isLt
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_4d_hw hMatch axis outDims ch r col (if axis == 2 then r.val else col.val) hHwAx hAllD hCoordLt
            rcases hHwAx with rfl | rfl <;>
              (simp only [beq_self_eq_true, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hFlt hCL hEqPix ⊢
               rw [evalConcat_pixel_eq [0, ch.val, r.val, col.val] hEvCat (by rw [htySh4]; exact unflatten_flatIdx4D outDims ch r col)
                 hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl]
               exact hEqPix)
        · have hBody3 := match_concat_3d hext1; clear hext1
          rcases option_ite_elim hBody3 with ⟨hC, hE⟩ | ⟨_, hBody3b⟩
          · cases hE
            have hSum3 : hwConcatSumAxis 3 inDims = a2 := beq_iff_eq.mp (band_r hC)
            have hAll3B := List.all_eq_true.mp (band_r (band_l (band_l hC)))
            have hAx2 : axis = 2 := beq_iff_eq.mp (band_l (band_l (band_l hC)))
            subst hAx2 hOutD3
            have hAll3Spec : ∀ p ∈ inPairs, ∃ kI, p.1 = [a0, a1, kI] ∧ p.2 = { c := a0 * a1, h := 1, w := kI } := by
              intro p hp; have hpm := hAll3B p hp
              rcases hp1 : p.1 with _ | ⟨hI, _ | ⟨mI, _ | ⟨kI, _ | _⟩⟩⟩ <;> try (rw [hp1] at hpm; cases hpm)
              rw [hp1] at hpm
              have hpEq : [hI, mI, kI] = [a0, a1, kI] := by rw [beq_iff_eq.mp (band_l hpm), beq_iff_eq.mp (band_r hpm)]
              have hpl := concatValsMatch_logical hMatch p hp; rw [hp1, hpEq] at hpl
              exact ⟨kI, hpEq, (logicalToDims_3d_inv hpl).1⟩
            have hv0Len : v0.shape.length = 3 := hv0ShOf 3 fun p hp => by
              obtain ⟨kI, hp1, _⟩ := hAll3Spec p hp; rw [hp1]; rfl
            refine finishConcat (.hwConcat rIns outId inDims _ 3) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_3d_w hMatch a0 a1 a2 ch ⟨0, Nat.zero_lt_one⟩ col col.val
                hAll3Spec (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum3]; exact col.isLt)
            rw [evalConcat_pixel_eq [ch.val / a1, ch.val % a1, col.val] hEvCat
              (by rw [htyShRaw]; exact unflatten_flatIdx4D_3d a0 a1 a2 ch col)
              hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]
            rfl
          · clear hBody3
            obtain ⟨hC1, hE⟩ := option_ite_some_none hBody3b; clear hBody3b; cases hE
            have hSum1 : cConcatSumC inDims = a1 := beq_iff_eq.mp (band_r hC1)
            have hAll1B := List.all_eq_true.mp (band_r (band_l hC1))
            have hA01 : a0 = 1 := beq_iff_eq.mp (band_r (band_l (band_l hC1)))
            have hAx1 : axis = 1 := beq_iff_eq.mp (band_l (band_l (band_l hC1)))
            subst hAx1 hA01 hOutD3
            have hAll1Spec : ∀ p ∈ inPairs, ∃ mI, p.1 = [1, mI, a2] ∧ p.2 = { c := mI, h := 1, w := a2 } := by
              intro p hp; have hpm := hAll1B p hp
              rcases hp1 : p.1 with _ | ⟨hI, _ | ⟨mI, _ | ⟨kI, _ | _⟩⟩⟩ <;> try (rw [hp1] at hpm; cases hpm)
              rw [hp1] at hpm
              have hpEq : [hI, mI, kI] = [1, mI, a2] := by rw [beq_iff_eq.mp (band_l hpm), beq_iff_eq.mp (band_r hpm)]
              have hpl := concatValsMatch_logical hMatch p hp; rw [hp1, hpEq] at hpl
              have hd := (logicalToDims_3d_inv hpl).1
              rw [Nat.one_mul] at hd
              exact ⟨mI, hpEq, hd⟩
            have hv0Len : v0.shape.length = 3 := hv0ShOf 3 fun p hp => by
              obtain ⟨mI, hp1, _⟩ := hAll1Spec p hp; rw [hp1]; rfl
            refine finishConcat (.cConcat rIns outId inDims _) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
            have hchLt : ch.val < a1 := by simpa only [Nat.one_mul] using ch.isLt
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_3d_h1_m hMatch a2 ch.val ⟨0, Nat.zero_lt_one⟩ col
                hAll1Spec (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum1]; exact hchLt)
            rw [evalConcat_pixel_eq [0, ch.val, col.val] hEvCat
              (by rw [htyShRaw]; have hu := unflatten_flatIdx4D_3d 1 a1 a2 ch col
                  rw [Nat.div_eq_of_lt hchLt, Nat.mod_eq_of_lt hchLt] at hu; exact hu)
              hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]
        · obtain ⟨hCond2, hext2'⟩ := option_ite_some_none hext1; clear hext1; cases hext2'
          have hSum2 : cConcatSumC inDims = a1 := beq_iff_eq.mp (band_r hCond2)
          have hAll2 : ∀ p ∈ inPairs, p.1.length = 2 := fun p hp =>
            beq_iff_eq.mp (List.all_eq_true.mp (band_r (band_l hCond2)) p hp)
          have hAx1 : axis = 1 := beq_iff_eq.mp (band_l (band_l hCond2))
          subst hAx1 hOutD2
          have hv0Len : v0.shape.length = 2 := hv0ShOf 2 hAll2
          refine finishConcat (.cConcat rIns outId inDims _) rfl rfl
            ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
          have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
          have hcolEq : col = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp col.isLt)
          subst hrEq hcolEq
          obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
            concatValsMatch_2d_c hMatch ch.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
              hAll2 (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum2]; exact ch.isLt)
          rw [evalConcat_pixel_eq [0, ch.val] hEvCat
            (by rw [htyShRaw]; exact unflatten_flatIdx4D_2d a1 ch)
            hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]

private theorem extractCoreReshape_step {ctx : StepCtx} {res : CoreExtractResult} {targetShape : Array Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.reshape targetShape) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .reshape targetShape, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, inId, inLog, inDims, hOutLog, houtPos, rfl, hlsIn, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨hCond, hext⟩ := option_ite_some_none hext1; clear hext1
  have hCntEq : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := beq_iff_eq.mp (band_r hCond)
  clear hCond
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  obtain ⟨txVal, rxVal, rLogSh, hTxEnv, _, hTxLog, hrxLog, hRInSh, hRxEnv, hRPix, _⟩ := resolve_in_val hPre hlsIn
  have hinPos := logicalToDims_pos hTxLog
  have hInEq := lookupAll_singleton hlu hTxEnv; subst hInEq
  change (evalReshape targetShape txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨t, hEvalResh, rfl⟩
  have hPix := evalReshape_pixel_eq hinPos hCntEq hTxLog htyLog hEvalResh
  rcases option_ite_elim hext with ⟨hNoOp, hE⟩ | ⟨_, hE⟩
  · cases hE; have hDimEq : outDims = inDims := tensorDims_eq_of_beq hNoOp; subst hDimEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
    rw [hPix ch r col]
    have hremLt : r.val * outDims.w + col.val < outDims.h * outDims.w := mul_add_lt_mul r.isLt col.isLt
    have hflatEq : (ch.val * outDims.h + r.val) * outDims.w + col.val =
        ch.val * (outDims.h * outDims.w) + (r.val * outDims.w + col.val) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hDiv1 := mul_add_div (a := ch.val) hremLt; have hMod1 := mul_add_mod (a := ch.val) hremLt
    have hDiv2 := mul_add_div (a := r.val) col.isLt; have hMod2 := mul_add_mod (a := r.val) col.isLt
    dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
    simp only [flatIdx4D, hflatEq, hDiv1, hMod1, hDiv2, hMod2]
  · cases hE
    exact finishSingle1In (.reshape (resolveAlias ctx.aEnv inId) outId inDims outDims false)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
      ⟨hinPos, hCntEq, rxVal, t, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
        envSet_self .., fun ch r col => by simp only [ite_bf]; rw [hPix ch r col, ← hRPix]⟩

private theorem extractCoreTranspose_3d_swap_multi {ctx : StepCtx} {h0 r0 c0 : Nat}
    {hTxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? tyVal.shape = some outDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH0Pos : 0 < h0) (hR0Pos : 0 < r0) (hC0Pos : 0 < c0)
    (hInDimsEq : inDims = { c := h0 * r0, h := 1, w := c0 }) (hOutDimsEq : outDims = { c := h0 * c0, h := 1, w := r0 })
    (hx3 : txVal.shape = [h0, r0, c0]) (hy3 : tyVal.shape = [h0, c0, r0])
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hRxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal hTxLog ch r col)
    (hRInLt : resolveAlias ctx.aEnv inId < ctx.synthBase) (hEvalTr : evalTranspose #[0, 2, 1] txVal = some tyVal) :
    StepPost ctx outId tyVal
      ([.reshape (resolveAlias ctx.aEnv inId) ctx.nextSynthId inDims { c := h0, h := r0, w := c0 } false,
        .transpose ctx.nextSynthId (ctx.nextSynthId + 1) { c := h0, h := r0, w := c0 } { c := h0, h := c0, w := r0 } #[0, 1, 3, 2],
        .reshape (ctx.nextSynthId + 1) outId { c := h0, h := c0, w := r0 } outDims false],
       (outId, [h0, c0, r0], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + 2) := by
  subst hInDimsEq hOutDimsEq
  let sh4In : TensorDims := { c := h0, h := r0, w := c0 }
  let sh4Out : TensorDims := { c := h0, h := c0, w := r0 }
  have hPosSh4In : 0 < sh4In.c ∧ 0 < sh4In.h ∧ 0 < sh4In.w := ⟨hH0Pos, hR0Pos, hC0Pos⟩
  have hPosSh4Out : 0 < sh4Out.c ∧ 0 < sh4Out.h ∧ 0 < sh4Out.w := ⟨hH0Pos, hC0Pos, hR0Pos⟩
  let tV1 : Tensor UInt16 sh4In := fun bi ri ci =>
    tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } rxVal hrxLog
      ⟨bi.val * r0 + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci
  let tV2 : Tensor UInt16 sh4Out := fun bi ci ri => tV1 bi ri ci
  let tv1 : TensorVal UInt16 := tensorToTensorVal sh4In tV1
  let tv2 : TensorVal UInt16 := tensorToTensorVal sh4Out tV2
  have hTv1Log : logicalToDims? tv1.shape = some sh4In := logicalToDims_of_4D hPosSh4In
  have hTv2Log : logicalToDims? tv2.shape = some sh4Out := logicalToDims_of_4D hPosSh4Out
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
  have hInLt0 : resolveAlias ctx.aEnv inId < ctx.nextSynthId := Nat.lt_of_lt_of_le hRInLt hPre.baseLe
  have hOutLt0 : outId < ctx.nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.baseLe
  have hRxExt1 : Env.set ctx.cEnvExt outId tyVal (resolveAlias ctx.aEnv inId) = some rxVal := by
    rw [hAgree1 _ hRInLt, hPresS _ rxLog _ hRInSh]; exact hRxEnv
  refine finishSynthChain (n := 2) [tv1, tv2] hPre hOutLt hfreshS hfreshC hy3 houtPos htyLog (forall_mem_triple ?_ ?_ ?_)
  · refine dagNodeOk_in_to_synth hPre.baseLe hfreshS hRInLt hRInSh (Nat.zero_lt_succ _) (Nat.add_zero _).symm rfl ?_
    refine ⟨logicalToDims_pos hTxLog, by dsimp only [sh4In]; rw [Nat.mul_one],
      rxVal, tv1, hrxLog, hTv1Log,
      by rw [setSynth_lt _ _ _ hInLt0]; exact hRxExt1,
      setSynth_at0 _ _ tv1 [tv2], fun bi ri ci => ?_⟩
    simp only [ite_bf]; rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
    have hDiv1 := mul_add_div (a := bi.val * r0 + ri.val) ci.isLt; have hMod1 := mul_add_mod (a := bi.val * r0 + ri.val) ci.isLt
    dsimp only [tV1, tensorValToTensorLogical]; congr 1; apply Fin.ext
    simp only [flatIdx4D, sh4In, Nat.one_mul, hDiv1, hMod1, Nat.div_eq_of_lt ci.isLt, Nat.mod_eq_of_lt ci.isLt]
  · refine dagNodeOk_synth_to_synth hPre.baseLe (Nat.zero_lt_succ _) (Nat.succ_lt_succ Nat.zero_lt_one) rfl (Nat.add_zero _ ▸ rfl) ?_
    refine ⟨tv1, tv2, hTv1Log, hTv2Log, setSynth_at0 _ _ tv1 [tv2], setSynth_at1 _ _ tv1 tv2 [], fun bi ci ri => ?_⟩
    rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out),
        tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
    have hBnd : bi.val < h0 ∧ ri.val < r0 ∧ ci.val < c0 := ⟨bi.isLt, ri.isLt, ci.isLt⟩
    change _ = if hc : bi.val < h0 ∧ ri.val < r0 ∧ ci.val < c0 then tV1 ⟨bi.val, hc.1⟩ ⟨ri.val, hc.2.1⟩ ⟨ci.val, hc.2.2⟩ else 0x0000
    rw [dite_t hBnd]
  · refine dagNodeOk_synth_to_out hPre.baseLe hOutLt (Nat.succ_lt_succ Nat.zero_lt_one) rfl rfl ?_
    refine ⟨hPosSh4Out, by dsimp only [sh4Out]; rw [Nat.mul_one],
      tv2, tyVal, hTv2Log, htyLog, setSynth_at1 _ _ tv1 tv2 [],
      by rw [setSynth_lt _ _ _ hOutLt0]; exact envSet_self .., fun ch r col => ?_⟩
    simp only [ite_bf]; rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out)]
    have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
    have hbi : ch.val / c0 < h0 := Nat.div_lt_of_lt_mul (Nat.mul_comm h0 c0 ▸ ch.isLt)
    have hci : ch.val % c0 < c0 := Nat.mod_lt _ hC0Pos
    have hRec : ch.val / c0 * c0 + ch.val % c0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hRemLt : ch.val % c0 * r0 + col.val < c0 * r0 := mul_add_lt_mul hci col.isLt
    have hFlatEq : (ch.val * 1 + 0) * r0 + col.val = (ch.val / c0) * (c0 * r0) + (ch.val % c0 * r0 + col.val) := by
      conv => lhs; rw [Nat.mul_one, Nat.add_zero, ← hRec, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hDiv1 := mul_add_div (a := ch.val / c0) hRemLt; have hMod1 := mul_add_mod (a := ch.val / c0) hRemLt
    have hDiv2 := mul_add_div (a := ch.val % c0) col.isLt; have hMod2 := mul_add_mod (a := ch.val % c0) col.isLt
    dsimp only [sh4Out, tV2, tV1]
    simp only [hFlatEq, hDiv1, hMod1, hDiv2, hMod2]
    rw [hRPix]
    have hTr := evalTranspose_3d_021_pixel_eq hx3 hy3 hTxLog htyLog hEvalTr ⟨ch.val / c0, hbi⟩ ⟨ch.val % c0, hci⟩ col
    have hChEq : (⟨ch.val / c0 * c0 + ch.val % c0, hRec.symm ▸ ch.isLt⟩ : Fin (h0 * c0)) = ch := Fin.ext hRec
    dsimp only at hTr; rw [hChEq] at hTr; exact hTr

private theorem extractCoreTranspose_step {ctx : StepCtx} {res : CoreExtractResult}
    {perm : Array Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.transpose perm) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .transpose perm, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, inId, inLog, inDims, hOutLog, houtPos, rfl, hlsIn, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨txVal, rxVal, rLogSh, hTxEnv, hTxSh, hTxLog, hrxLog, hRInSh, hRxEnv, hRPix, hRInLt⟩ :=
    resolve_in_val hPre hlsIn
  have hInEq := lookupAll_singleton hlu hTxEnv; subst hInEq
  change (evalTranspose perm txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨t, hEvalTr, rfl⟩
  have hTrLen := evalTranspose_len hEvalTr
  rw [htyShRaw, hTxSh] at hTrLen
  have htyLog : logicalToDims? t.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := t) hfreshS
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext1 htyShRaw hOutLog hTrLen
  clear hlu
  rcases sameRankDims_cases (hTxSh ▸ hTxLog) hOutLog hTrLen with
    ⟨cI, hI, wI, cO, hO, wO, rfl, rfl, hInD4, hOutD4⟩ |
    ⟨h0, r0, c0, hO, rO, cO, rfl, rfl, hInD3, hOutD3, hH0Pos, hR0Pos, hC0Pos, _⟩ |
    ⟨cIn, cOut, rfl, rfl, hInD2, hOutD2⟩
  · obtain ⟨hCond, hext⟩ := option_ite_some_none hext1; clear hext1
    obtain ⟨h2, hOc, hOh, hOw⟩ := band4 hCond; obtain ⟨hSz, h0, hV⟩ := band3 h2; clear hCond h2
    have hOw : outDims.w = dimAt inDims perm[3]! := beq_iff_eq.mp hOw
    have hOh : outDims.h = dimAt inDims perm[2]! := beq_iff_eq.mp hOh
    have hOc : outDims.c = dimAt inDims perm[1]! := beq_iff_eq.mp hOc
    have h0 : perm[0]! = 0 := beq_iff_eq.mp h0
    have hSz : perm.size = 4 := beq_iff_eq.mp hSz
    have hTxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] := by rw [hTxSh, hInD4]
    have htySh4D : t.shape = [1, outDims.c, outDims.h, outDims.w] := by rw [htyShRaw, hOutD4]
    have hPix := evalTranspose_pixel_eq hTxSh4D htySh4D hTxLog htyLog hSz h0 hV hOc hOh hOw hEvalTr
    rcases option_ite_elim hext with ⟨hNoOp, hE⟩ | ⟨_, hE⟩
    · cases hE
      have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hNoOp; subst hPermEq
      have hDimEq : outDims = inDims := by
        cases outDims; cases inDims; dsimp only [dimAt] at hOc hOh hOw; rw [hOc, hOh, hOw]; rfl
      subst hDimEq
      refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
      rw [hPix ch r col]
      have hBnd : ch.val < outDims.c ∧ r.val < outDims.h ∧ col.val < outDims.w := ⟨ch.isLt, r.isLt, col.isLt⟩
      change (if hc : ch.val < outDims.c ∧ r.val < outDims.h ∧ col.val < outDims.w then
        tensorValToTensorLogical outDims txVal hTxLog ⟨ch.val, hc.1⟩ ⟨r.val, hc.2.1⟩ ⟨col.val, hc.2.2⟩ else 0x0000) = _
      rw [dite_t hBnd]
    · cases hE
      exact finishSingle1In (.transpose (resolveAlias ctx.aEnv inId) outId inDims outDims perm)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, t, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
          envSet_self .., fun ch r col => by
            rw [hPix ch r col]; dsimp only
            by_cases hc : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
                transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
                transposeReadCoord perm ch.val r.val col.val 3 < inDims.w
            · simp only [hc, hRPix]
            · simp only [hc, ↓reduceDIte]⟩
  · have hBody3 := match_transpose_3d hext1; clear hext1
    rcases option_ite_elim hBody3 with ⟨hId, hE⟩ | ⟨_, hext2⟩
    · clear hBody3; cases hE
      have hPermId : perm = #[0, 1, 2] := beq_iff_eq.mp (band_l hId)
      have hLogEq : [h0, r0, c0] = [hO, rO, cO] := beq_iff_eq.mp (band_r hId)
      injection hLogEq with h1 hT1; injection hT1 with h2 hT2; injection hT2 with h3 _
      subst hPermId h1 h2 h3
      have hDimEq : outDims = inDims := by rw [hOutD3, hInD3]
      subst hDimEq
      refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
      subst hOutD3; exact evalTranspose_3d_id_pixel_eq hTxSh htyShRaw hTxLog htyLog hEvalTr ch r col
    · clear hBody3
      obtain ⟨hSw, hext3⟩ := option_ite_some_none hext2; clear hext2
      obtain ⟨hPermSw, hHEq, hREq, hCEq⟩ := band4 hSw; clear hSw
      have hPermSw : perm = #[0, 2, 1] := beq_iff_eq.mp hPermSw
      have hHEq : hO = h0 := beq_iff_eq.mp hHEq
      have hREq : rO = c0 := beq_iff_eq.mp hREq
      have hCEq : cO = r0 := beq_iff_eq.mp hCEq
      subst hPermSw hO rO cO
      rcases option_ite_elim hext3 with ⟨hH1, hext4⟩ | ⟨_, hext4⟩
      · clear hext3; obtain ⟨_, hE⟩ := option_ite_some_none hext4; clear hext4; cases hE
        have hH01 : h0 = 1 := beq_iff_eq.mp hH1; subst hH01
        have hInD1 : inDims = { c := r0, h := 1, w := c0 } := by rw [Nat.one_mul] at hInD3; exact hInD3
        have hOutD1 : outDims = { c := c0, h := 1, w := r0 } := by rw [Nat.one_mul] at hOutD3; exact hOutD3
        refine finishSingle1In (.transpose (resolveAlias ctx.aEnv inId) outId inDims outDims #[0, 3, 2, 1])
          hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
          ⟨rxVal, t, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
            envSet_self .., fun ch r col => ?_⟩
        subst hInD1 hOutD1
        have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
        have hBnd : col.val < r0 ∧ 0 < 1 ∧ ch.val < c0 := ⟨col.isLt, Nat.zero_lt_one, ch.isLt⟩
        change _ = if hc : col.val < r0 ∧ 0 < 1 ∧ ch.val < c0 then
          tensorValToTensorLogical { c := r0, h := 1, w := c0 } rxVal hrxLog ⟨col.val, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ch.val, hc.2.2⟩ else 0x0000
        rw [dite_t hBnd, hRPix]
        have hTxLog1 : logicalToDims? txVal.shape = some { c := 1 * r0, h := 1, w := c0 } := by rw [Nat.one_mul]; exact hTxLog
        have htyLog1 : logicalToDims? t.shape = some { c := 1 * c0, h := 1, w := r0 } := by rw [Nat.one_mul]; exact htyLog
        have hTr := evalTranspose_3d_021_pixel_eq hTxSh htyShRaw hTxLog1 htyLog1 hEvalTr ⟨0, Nat.zero_lt_one⟩ ch col
        simp only [Nat.zero_mul, Nat.zero_add] at hTr; exact hTr
      · clear hext3; obtain ⟨_, hE⟩ := option_ite_some_none hext4; clear hext4; cases hE
        exact extractCoreTranspose_3d_swap_multi (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos
          hH0Pos hR0Pos hC0Pos hInD3 hOutD3 hTxSh htyShRaw hRInSh hRxEnv hRPix hRInLt hEvalTr
  · obtain ⟨hCond, hext⟩ := option_ite_some_none hext1; clear hext1; cases hext
    have hPerm2 : perm = #[0, 1] := beq_iff_eq.mp (band_l hCond)
    have hLogEq : [1, cIn] = [1, cOut] := beq_iff_eq.mp (band_r hCond)
    injection hLogEq with _ hTail; injection hTail with hCEq _
    subst hPerm2 hCEq
    have hDimEq : outDims = inDims := by rw [hOutD2, hInD2]
    subst hDimEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
    subst hOutD2; exact evalTranspose_2d_id_pixel_eq hTxSh htyShRaw hTxLog htyLog hEvalTr ch r col

private theorem extractCoreMatmul_step {ctx : StepCtx} {res : CoreExtractResult} {trA trB : Bool} {scaleBits : UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.matmul trA trB scaleBits) inVals [outTy] = some [tyVal]) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .matmul trA trB scaleBits, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hext1
  dsimp only at hext1; revert hext1
  cases hlsA : lookupLogicalShape ctx.sEnv aId with
  | none => intro hext1; cases hext1
  | some aEntry =>
    rcases aEntry with ⟨aLog, aDims⟩
    cases hlsB : lookupLogicalShape ctx.sEnv bId with
    | none => intro hext1; cases hext1
    | some bEntry =>
      rcases bEntry with ⟨bLog, bDims⟩; intro hext1; dsimp only at hext1; revert hext1
      cases hMode : parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outDims with
      | none => intro hext1; cases hext1
      | some tup =>
        rcases tup with ⟨is4D, heads, m, k, n⟩; intro hext1; cases hext1
        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
        have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
        have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
        have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
        obtain ⟨taVal, raVal, raLogSh, hAEnv, hASh, hALog, hRALog, hRASh, hRAEnv, hRAPix, hALt⟩ := resolve_in_val hPre hlsA
        obtain ⟨tbVal, rbVal, rbLogSh, hBEnv, hBSh, hBLog, hRBLog, hRBSh, hRBEnv, hRBPix, hBLt⟩ := resolve_in_val hPre hlsB
        have hInEq := lookupAll_pair hlu hAEnv hBEnv; subst hInEq
        change evalCoreMatmulVal trA trB scaleBits taVal tbVal outTy = some [tyVal] at hopEval
        obtain ⟨cEnvExt', hNextLe, hPresBase, hMmSat⟩ :=
          buildCoreMatmulDagNodes_sound (logicalToDims_pos hALog) (logicalToDims_pos hBLog)
            hRALog hRBLog hALog hBLog hRAPix hRBPix htyLog ⟨hFp16, hOutLog, htyShRaw⟩ (by rw [hASh, hBSh]; exact hMode) hopEval
            hPre.baseLe hALt hBLt hOutLt
            (by rw [hAgree1 _ hALt, hPresS _ raLogSh aDims hRASh]; exact hRAEnv)
            (by rw [hAgree1 _ hBLt, hPresS _ rbLogSh bDims hRBSh]; exact hRBEnv) (envSet_self ..)
        have hPresShape := lookupLogicalShape_cons_pres (outLog := outTy.shape.toList) (outDims := outDims) hfreshS
        refine finishShapeExtSameMat (cEnvExt' := cEnvExt') hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hNextLe
          (fun v hv => by rw [hPresBase v (Nat.lt_of_lt_of_le hv hPre.baseLe)]; exact hAgree1 v hv)
          (fun v hlo hhi => by rw [hPresBase v hhi]; exact hPresSyn1 v hlo hhi) fun cn hcn => ?_
        obtain ⟨hSubSat, hOutLt', hOutBase, hInsProps⟩ := hMmSat cn hcn
        refine ⟨(by cases cn with | reshape _ _ _ _ _ | matmulTr _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ => exact hSubSat | _ => exact False.elim hSubSat),
          hOutLt', (fun hlt => by rw [hOutBase hlt]; exact lookupLogicalShape_head_isSome ..),
          fun v hv => have hP := hInsProps v hv; ⟨hP.1, fun hlt => by
            rcases hP.2 hlt with hEqA | hEqB
            · rw [hEqA]; exact isSome_of_eq_some (hPresShape _ raLogSh aDims hRASh)
            · rw [hEqB]; exact isSome_of_eq_some (hPresShape _ rbLogSh bDims hRBSh)⟩⟩

private theorem extractCoreDagNode_step {ctx : StepCtx} {res : CoreExtractResult} {nd : IRNode CoreOp} {cEnv' : Env UInt16}
    (hNdLt : maxGraphNodeValueId nd < ctx.synthBase) (hPre : StepPre ctx)
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q)) (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act, nd.op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, nd.inputs.toList = xId :: wId :: r → (lookupCoreConst ctx.constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId nd = some res)
    (hev : evalNode coreFp16Sem ctx.cEnv nd = some cEnv') :
    ExtractStepPost ctx.synthBase ctx.nextSynthId res.2.2.2.2.2 ctx.sEnv res.2.1 res.2.2.1 res.2.2.2.1 ctx.mat res.2.2.2.2.1 res.1 ctx.cEnv cEnv' ctx.cEnvExt := by
  rcases nd with ⟨name, op, ⟨ins⟩, ⟨outs⟩⟩
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hext
  have hOutLt : outId < ctx.synthBase := Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (List.mem_cons_self ..)) hNdLt
  obtain ⟨inVals, tyVal, hlu, hopEval, htyShRaw, rfl⟩ := evalNode_coreFp16_single_out hev
  cases op with
  | const payload => exact extractCoreConst_step (fun q hq => hNotQConst q (congrArg CoreOp.const hq)) hPre hOutLt hlu hopEval htyShRaw hext
  | elemUnary _ => exact extractCoreElemUnary_step hPre hOutLt hlu hopEval htyShRaw hext
  | elemBinary _ => exact extractCoreElemBinary_step hPre hOutLt hlu hopEval htyShRaw hext
  | lut _ => exact extractCoreLut_step hPre hOutLt hlu hopEval htyShRaw hext
  | conv kh kw sh sw pads groups hasBias act => exact extractCoreConv_step hPre hOutLt (hNotQConv kh kw sh sw pads groups hasBias act rfl) hlu hopEval htyShRaw hext
  | phaseConv _ _ _ _ _ _ _ _ _ _ _ => exact extractCorePhaseConv_step hPre hOutLt hlu hopEval htyShRaw hext
  | pool _ _ _ _ _ _ _ => exact extractCorePool_step hPre hOutLt hlu hopEval htyShRaw hext
  | reduce _ _ _ _ => exact extractCoreReduce_step hPre hOutLt hlu hopEval htyShRaw hext
  | slice _ _ _ => exact extractCoreSlice_step hPre hOutLt hlu hopEval htyShRaw hext
  | concat _ => exact extractCoreConcat_step hPre hOutLt hlu hopEval htyShRaw hext
  | reshape _ => exact extractCoreReshape_step hPre hOutLt hlu hopEval htyShRaw hext
  | transpose _ => exact extractCoreTranspose_step hPre hOutLt hlu hopEval htyShRaw hext
  | matmul _ _ _ => exact extractCoreMatmul_step hPre hOutLt hlu hopEval htyShRaw hext
  | dequantize fmt => exact absurd rfl (hNotDeq fmt)

-- ============================================================================
-- 4. Quantized Extraction & Quantized Step Soundness
-- ============================================================================

private theorem lookupLogicalShapeList_mem {sEnv : CoreShapeEnv} :
    ∀ {vs : List ValueId} {pairs : List (List Nat × TensorDims)},
      lookupLogicalShapeList sEnv vs = some pairs →
      ∀ v ∈ vs, (lookupLogicalShape sEnv v).isSome = true
  | [], _, _, _, hv => by cases hv
  | u :: rest, _, h, v, hv => by
    unfold lookupLogicalShapeList at h
    cases hu : lookupLogicalShape sEnv u with
    | none => rw [hu] at h; cases h
    | some _ =>
      rw [hu] at h
      cases hr : lookupLogicalShapeList sEnv rest with
      | none => rw [hr] at h; cases h
      | some _ =>
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact isSome_of_eq_some hu
        · exact lookupLogicalShapeList_mem hr v hv'

private theorem extractCoreDagNode_inputs_fp16 {res : CoreExtractResult}
    {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
    {mat : CoreMatState} {nextSynthId : ValueId} {op : CoreOp}
    (hNotQConst : ∀ q, op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
      op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, ins = xId :: wId :: r →
        (lookupCoreConst constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, op, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    lookupCoreQuant mat.qEnv outId = none ∧
    ∀ v ∈ ins, (lookupLogicalShape sEnv v).isSome = true ∨ (lookupCoreConst constEnv v).isSome = true := by
  cases op with
  | const payload =>
    have h := extractCoreConst_nonQuant (fun q hq => hNotQConst q (congrArg CoreOp.const hq)) hext
    have hNil := h.2.2.2.1; subst hNil; exact ⟨h.2.2.1, fun _ hv => by cases hv⟩
  | dequantize fmt => exact absurd rfl (hNotDeq fmt)
  | elemUnary _ | slice _ _ _ | reshape _ | transpose _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    exact fp16_single_in_inputs hext
  | lut _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    rcases ins with _ | ⟨inId, _ | _⟩ <;> try cases hext1
    dsimp only at hext1; revert hext1
    cases hl : lookupLogicalShape sEnv inId with
    | none => intro hext1; cases hext1
    | some _ => intro _; exact ⟨hfQ, forall_mem_singleton (Or.inl (isSome_of_eq_some hl))⟩
  | pool _ _ _ _ _ _ _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    obtain ⟨_, _, _, rfl, hl, _⟩ := match_single_in_some (opt_guard_f hext1)
    exact ⟨hfQ, forall_mem_singleton (Or.inl (isSome_of_eq_some hl))⟩
  | reduce _ _ keepDims _ =>
    clear hNotQConst hNotDeq hNotQConv
    cases keepDims with
    | false =>
      dsimp -zeta only [extractCoreDagNode] at hext
      obtain ⟨_, _, _, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext
      cases hext1
    | true =>
      dsimp -zeta only [extractCoreDagNode] at hext
      exact fp16_single_in_inputs hext
  | concat _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    by_cases hLt : (Array.mk ins).size < 2
    · rw [ite_t hLt] at hext1; cases hext1
    · rw [ite_f hLt] at hext1; revert hext1
      cases hll : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nextSynthId ins with
      | none => intro hext1; cases hext1
      | some _ => intro _; exact ⟨hfQ, resolveCoreConcatInputs_inputs_fp16 hll⟩
  | matmul _ _ _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hext1
    dsimp only at hext1; revert hext1
    cases ha : lookupLogicalShape sEnv aId with
    | none => intro hext1; cases hext1
    | some _ =>
      cases hb : lookupLogicalShape sEnv bId with
      | none => intro hext1; cases hext1
      | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some ha)) (Or.inl (isSome_of_eq_some hb))⟩
  | elemBinary _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩ <;> try cases hext1
    dsimp only at hext1; revert hext1
    cases hx : lookupLogicalShape sEnv xId with
    | some _ =>
      cases hz : lookupLogicalShape sEnv zId with
      | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inl (isSome_of_eq_some hz))⟩
      | none =>
        cases hcz : lookupCoreConst constEnv zId with
        | none => intro hext1; cases hext1
        | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hcz))⟩
    | none =>
      cases hz : lookupLogicalShape sEnv zId with
      | none => intro hext1; cases hext1
      | some _ =>
        cases hcx : lookupCoreConst constEnv xId with
        | none => intro hext1; cases hext1
        | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inr (isSome_of_eq_some hcx)) (Or.inl (isSome_of_eq_some hz))⟩
  | conv kh kw sh sw pads groups hasBias act =>
    clear hNotQConst hNotDeq
    rcases extractCoreConv_unpack hext with ⟨_, _, hfQ, _, _, _, _, xId, wId, bId?, rfl, _, _, _, hx, _, _, arm⟩
    rcases arm with ⟨_, _, hwLu, _, _, _, _, _, _, bWords?, hBiasInfo, _⟩ | ⟨hwNone, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    · cases bId? <;> cases bWords? <;> try exact False.elim hBiasInfo
      · exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu))⟩
      · exact ⟨hfQ, forall_mem_triple (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu)) (Or.inr (isSome_of_eq_some hBiasInfo))⟩
    · have hw := hNotQConv kh kw sh sw pads groups hasBias act rfl xId wId (bId?.elim [] (fun b => [b])) (by cases bId? <;> rfl)
      rw [hwNone] at hw; cases hw
  | phaseConv _ _ _ _ _ _ _ _ _ _ _ =>
    clear hNotQConst hNotDeq hNotQConv
    rcases extractCorePhaseConv_unpack hext with ⟨_, _, hfQ, _, _, _, _, _, _, bId?, rfl, _, _, _, hx, _, _, hwLu, _, _, _, _, _, _, _, _, bWords?, hBiasInfo, _⟩
    cases bId? <;> cases bWords? <;> try exact False.elim hBiasInfo
    · exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu))⟩
    · exact ⟨hfQ, forall_mem_triple (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu)) (Or.inr (isSome_of_eq_some hBiasInfo))⟩

private theorem foldQuantBiasesExact_of_scales_eq {s1 s2 biasWords : Array UInt16} {scalePexp : Nat} {forcedShift? : Option Nat}
    (hPos : 0 < biasWords.size) (hSz1 : s1.size = 1 ∨ s1.size = biasWords.size) (hSz2 : s2.size = 1 ∨ s2.size = biasWords.size)
    (hEq : ∀ i < biasWords.size, (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD i 0x3c00) = (if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD i 0x3c00)) :
    Vane.Quant.foldQuantBiasesExact s1 scalePexp biasWords forcedShift? = Vane.Quant.foldQuantBiasesExact s2 scalePexp biasWords forcedShift? := by
  have hPosOf : ∀ {a : Array UInt16}, (a.size = 1 ∨ a.size = biasWords.size) → 0 < a.size := fun h => h.elim (· ▸ Nat.zero_lt_one) (· ▸ hPos)
  have hAllImp : ∀ (a b : Array UInt16) (pred : UInt16 → Bool), (a.size = 1 ∨ a.size = biasWords.size) → (b.size = 1 ∨ b.size = biasWords.size) →
      (∀ i < biasWords.size, (if a.size == 1 then a.getD 0 0x3c00 else a.getD i 0x3c00) = (if b.size == 1 then b.getD 0 0x3c00 else b.getD i 0x3c00)) →
      (∀ i (hi : i < a.size), pred a[i] = true) → ∀ i (hi : i < b.size), pred b[i] = true := by
    intro a b pred hSa hSb hAB h i hi
    have hiLt : i < biasWords.size := hSb.elim (fun h1 => (Nat.lt_one_iff.mp (h1 ▸ hi)).symm ▸ hPos) (· ▸ hi)
    have hElemB : b[i] = (if b.size == 1 then b.getD 0 0x3c00 else b.getD i 0x3c00) := by
      by_cases h1 : b.size = 1
      · have hi0 := Nat.lt_one_iff.mp (h1 ▸ hi); subst hi0; simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, Nat.zero_lt_one, ↓reduceDIte]; rfl
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Array.getD, hi, ↓reduceDIte]; rfl
    rw [hElemB, ← hAB i hiLt]
    by_cases h1 : a.size = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, Nat.zero_lt_one, ↓reduceDIte]; exact h 0 (h1.symm ▸ Nat.zero_lt_one)
    · have hiA : i < a.size := (hSa.resolve_left h1).symm ▸ hiLt
      simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Array.getD, hiA, ↓reduceDIte]; exact h i hiA
  have hMapEq : ∀ {α : Type} (f : Fin biasWords.size → UInt16 → α),
      (Array.ofFn (n := biasWords.size) fun o => f o (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD o.val 0x3c00)) =
      (Array.ofFn (n := biasWords.size) fun o => f o (if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD o.val 0x3c00)) := fun f => by
    apply Array.ext
    · rw [Array.size_ofFn, Array.size_ofFn]
    · intro i hi1 _; rw [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn, hEq i hi1]
  have hAuxEq : ∀ n cur : Nat, maxQuantBiasShift - cur ≤ n →
      Vane.Quant.computeBiasShiftExactAux s1 scalePexp biasWords cur = Vane.Quant.computeBiasShiftExactAux s2 scalePexp biasWords cur := by
    intro n; induction n with
    | zero => intro cur hle; have hge : cur ≥ maxQuantBiasShift := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hle)
              unfold Vane.Quant.computeBiasShiftExactAux; rw [ite_t hge, ite_t hge]
    | succ k ih =>
      intro cur hle; by_cases hge : cur ≥ maxQuantBiasShift
      · unfold Vane.Quant.computeBiasShiftExactAux; rw [ite_t hge, ite_t hge]
      · conv => lhs; unfold Vane.Quant.computeBiasShiftExactAux
        conv => rhs; unfold Vane.Quant.computeBiasShiftExactAux
        have hB : Vane.Quant.biasShiftAllBelow32768 s1 scalePexp cur biasWords = Vane.Quant.biasShiftAllBelow32768 s2 scalePexp cur biasWords :=
          congrArg (Array.all · id) (hMapEq fun o s => Vane.Quant.biasRatioBelow32768 biasWords[o] s scalePexp cur)
        rw [ite_f hge, ite_f hge, ← hB]
        by_cases hAll : Vane.Quant.biasShiftAllBelow32768 s1 scalePexp cur biasWords = true
        · rw [ite_t hAll, ite_t hAll]
        · rw [ite_f hAll, ite_f hAll]
          exact ih (cur + 1) (by rw [Nat.sub_add_eq]; exact Nat.le_of_succ_le_succ (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hge)) ▸ hle))
  have hNotEmpty : ∀ (a : Array UInt16), 0 < a.size → a.isEmpty = false := fun ⟨l⟩ hp => by cases l with | nil => cases hp | cons _ _ => rfl
  have hCompEq : Vane.Quant.computeBiasShiftExact s1 scalePexp biasWords = Vane.Quant.computeBiasShiftExact s2 scalePexp biasWords := by
    unfold Vane.Quant.computeBiasShiftExact
    simp only [hNotEmpty biasWords hPos, hNotEmpty s1 (hPosOf hSz1), hNotEmpty s2 (hPosOf hSz2), Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact hAuxEq maxQuantBiasShift 0 (Nat.le_refl _)
  unfold Vane.Quant.foldQuantBiasesExact; dsimp only
  have hSzOk1 : (s1.size != 1 && s1.size != biasWords.size) = false := by simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]; exact hSz1
  have hSzOk2 : (s2.size != 1 && s2.size != biasWords.size) = false := by simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]; exact hSz2
  rw [hSzOk1, hSzOk2, ite_bf, ite_bf]
  by_cases hPexp : scalePexp > maxQuantScalePexp
  · rw [ite_t hPexp, ite_t hPexp]
  · let scPred := fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0
    have hAllEq : s1.all scPred = s2.all scPred :=
      Bool.eq_iff_iff.mpr (by simp only [Array.all_eq_true]; exact ⟨hAllImp s1 s2 scPred hSz1 hSz2 hEq, hAllImp s2 s1 scPred hSz2 hSz1 (fun i hi => (hEq i hi).symm)⟩)
    rw [ite_f hPexp, ite_f hPexp, hAllEq]
    by_cases hScOk : s2.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true
    · rw [hScOk, Bool.not_true, ite_bf, ite_bf]
      by_cases hBFin : (!biasWords.all f16IsFinite) = true
      · rw [hBFin, ite_bt, ite_bt]
      · rw [Bool.eq_false_iff.mpr hBFin, ite_bf, ite_bf]
        cases forcedShift? with
        | none => dsimp only; rw [hCompEq, hMapEq (fun o s => Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp (Vane.Quant.computeBiasShiftExact s2 scalePexp biasWords))]
        | some bShift =>
          dsimp only; by_cases hLe : bShift ≤ maxQuantBiasShift
          · rw [ite_f (Nat.not_lt_of_ge hLe)]; dsimp only; rw [hMapEq (fun o s => Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp bShift)]
          · rw [ite_t (Nat.lt_of_not_ge hLe)]
    · rw [Bool.eq_false_iff.mpr hScOk, Bool.not_false, ite_bt, ite_bt]

private theorem evalNeConvQuantInt_scales_congr {kh kw pt pl scalePexp : Nat} {wKind : UInt32} {act : ConvActDesc} {inD outD : TensorDims}
    {tx : Tensor UInt16 inD} {codes : Array UInt8} {s1 storedScales : Array UInt16} {zeroPoints? : Option (Array UInt8)}
    {forcedBiasShift? : Option Nat} {bWords? : Option (Array UInt16)}
    (hOutCPos : 0 < outD.c) (hScSz : storedScales.size = 1 ∨ storedScales.size = outD.c)
    (hBiasOk : neConvQuantBiasOk (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) outD.c bWords? = true)
    (hs1Sz : s1.size = outD.c)
    (hs1Eq : ∀ oc < outD.c, (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD oc 0x3c00) = (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00)) :
    evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind codes s1 scalePexp zeroPoints? forcedBiasShift?) bWords? act tx =
    evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) bWords? act tx := by
  unfold evalNeConvQuantTensor; dsimp only
  have hPxEq : ∀ (bFlag : Bool) (bShift : Nat) (bFn : Nat → UInt16),
      some (fun (ch : Fin outD.c) (r : Fin outD.h) (col : Fin outD.w) => act.eval
        (evalNeConvQuantIntPixel inD.h inD.w inD.c kh kw pt pl wKind zeroPoints?.isSome bFlag scalePexp bShift false
          (fun ci y x => if hc : ci < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          (fun oc ci tp => codes.getD ((oc * inD.c + ci) * (kh * kw) + tp) 0)
          (fun oc => match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD oc 0)
          (fun oc => if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD oc 0x3c00) bFn ch.val r.val col.val)) =
      some (fun (ch : Fin outD.c) (r : Fin outD.h) (col : Fin outD.w) => act.eval
        (evalNeConvQuantIntPixel inD.h inD.w inD.c kh kw pt pl wKind zeroPoints?.isSome bFlag scalePexp bShift false
          (fun ci y x => if hc : ci < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          (fun oc ci tp => codes.getD ((oc * inD.c + ci) * (kh * kw) + tp) 0)
          (fun oc => match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD oc 0)
          (fun oc => if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) bFn ch.val r.val col.val)) := fun _ _ _ => by
    apply congrArg some; funext ch r col
    exact congrArg act.eval (evalNeConvQuantIntPixel_congr (fun _ => rfl) (hs1Eq ch.val ch.isLt) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ _ => rfl))
  cases hbi : bWords? with
  | none => exact hPxEq false 0 (fun _ => 0x0000)
  | some bWords =>
    have hbLen : bWords.size = outD.c := by rw [hbi] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk; exact beq_iff_eq.mp (band_l (band_l hBiasOk))
    dsimp only
    rw [foldQuantBiasesExact_of_scales_eq (hbLen.symm ▸ hOutCPos) (Or.inr (hs1Sz.trans hbLen.symm))
      (hScSz.elim Or.inl (fun hE => Or.inr (hE.trans hbLen.symm))) (fun i hi => hs1Eq i (hbLen ▸ hi))]
    cases Vane.Quant.foldQuantBiasesExact storedScales scalePexp bWords forcedBiasShift? with
    | error _ => rfl
    | ok bf => exact hPxEq true bf.1 (fun oc => bf.2.getD oc 0x0000)

private theorem evalCoreConvQuantOutTensor_int_eq {kh kw pt pl scalePexp : Nat} {wKind : UInt32} {act : ConvActDesc}
    {inD outD : TensorDims} {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar} {codes : Array UInt8}
    {storedScales : Array UInt16} {zeroPoints? : Option (Array UInt8)} {forcedBiasShift? : Option Nat} {bWords? : Option (Array UInt16)}
    (hPos : 0 < outD.c ∧ 0 < inD.c ∧ 0 < kh ∧ 0 < kw)
    (hQW : (QuantConvWeights.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?).Valid outD.c inD.c (kh * kw))
    (hWSh : w.shape = [outD.c, inD.c, kh, kw])
    (hWData : ∀ (i : Fin (shapeProd w.shape)), w.data i = deqWeightAt inD.c kh kw (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) i.val)
    (hBiasOk : neConvQuantBiasOk (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) outD.c bWords? = true)
    (hActSup : act.quantSupported false = true) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) bWords? act tx := by
  have hNW : shapeProd w.shape = outD.c * inD.c * (kh * kw) := by rw [hWSh]; simp only [shapeProd, Nat.mul_one, Nat.mul_assoc]
  have hInnerPos : 0 < inD.c * (kh * kw) := Nat.mul_pos hPos.2.1 (Nat.mul_pos hPos.2.2.1 hPos.2.2.2)
  have hNWPos : 0 < shapeProd w.shape := by rw [hNW]; exact Nat.mul_pos (Nat.mul_pos hPos.1 hPos.2.1) (Nat.mul_pos hPos.2.2.1 hPos.2.2.2)
  have hSkipB : ∀ (x : Option (Tensor UInt16 outD)),
      (if !(match (generalizing := false) bWords? with | none => true | some bs => bs.all f16IsFinite) then none else x) = x := fun x => by
    cases hb : bWords? with
    | none => rfl | some bs => rw [hb] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk; simp only [band_r (band_l hBiasOk), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold evalCoreConvQuantOutTensor?; dsimp only; refine (hSkipB _).trans ?_; rw [dite_t hNWPos]
  rcases hQW with ⟨hWK, hCodesSz, hScSz, hScFin, hPexpLe, hZpSz, hFbsLe⟩
  have hStrideEq : inD.c * kh * kw = inD.c * (kh * kw) := Nat.mul_assoc _ _ _
  have hStrideNe0 : (inD.c * kh * kw == 0) = false := beq_false_of_ne (Nat.ne_of_gt (hStrideEq.symm ▸ hInnerPos))
  have hDivEq : ∀ oc j, j < inD.c * (kh * kw) → (oc * (inD.c * (kh * kw)) + j) / (inD.c * kh * kw) = oc := fun oc j hj => by
    rw [hStrideEq, Nat.mul_comm oc (inD.c * (kh * kw)), Nat.add_comm, Nat.add_mul_div_left _ _ hInnerPos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hBaseDiv : ∀ oc, (oc * (inD.c * (kh * kw))) / (inD.c * kh * kw) = oc := fun oc => by have h := hDivEq oc 0 hInnerPos; rw [Nat.add_zero] at h; exact h
  have hBaseLtOf : ∀ oc < outD.c, oc * (inD.c * (kh * kw)) < shapeProd w.shape := fun oc hoc => by rw [hNW, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hoc hInnerPos
  dsimp only [deqWeightAt] at hWData
  have h0 := hWData ⟨0, hNWPos⟩; simp only [hStrideNe0, Bool.false_eq_true, ↓reduceIte, Nat.zero_div] at h0; rw [h0]; dsimp only
  have hScAtFin : ∀ oc < outD.c, let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
      (f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true := by
    intro oc hoc; rw [Array.all_eq_true] at hScFin
    by_cases h1 : storedScales.size = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, Nat.zero_lt_one, ↓reduceDIte]; exact hScFin 0 (h1.symm ▸ Nat.zero_lt_one)
    · have hocS : oc < storedScales.size := (hScSz.resolve_left h1).symm ▸ hoc
      simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Array.getD, hocS, ↓reduceDIte]; exact hScFin oc hocS
  refine (ite_f ?_).trans ?_
  · intro hBad
    simp only [hActSup, Bool.not_true, Bool.or_false, Bool.not_eq_true', hWK, hPexpLe, decide_true, Bool.true_and, Bool.and_eq_false_iff, List.all_eq_false] at hBad
    rcases hBad with hFbsBad | ⟨oc, hoc, hOcBad⟩
    · cases hF : forcedBiasShift? with
      | none => rw [hF] at hFbsBad; cases hFbsBad
      | some fbs => rw [hF] at hFbsBad; dsimp only at hFbsBad; rw [decide_eq_true (hFbsLe fbs hF)] at hFbsBad; cases hFbsBad
    · rw [List.mem_range] at hoc; have hBaseLt := hBaseLtOf oc hoc
      simp only [hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv] at hOcBad
      have hZpSome : (Option.map (fun zps => zps.getD oc 0) zeroPoints?).isSome = (Option.map (fun zps => zps.getD 0 0) zeroPoints?).isSome := by cases zeroPoints? <;> rfl
      have hFinOc := hScAtFin oc hoc; dsimp only at hFinOc
      simp only [beq_self_eq_true, hFinOc, hZpSome, Bool.true_and, Bool.and_true] at hOcBad
      apply hOcBad; rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
      have hAddLt : oc * (inD.c * (kh * kw)) + j < shapeProd w.shape := by rw [hNW, Nat.mul_assoc]; exact mul_add_lt_mul hoc hj
      simp only [hAddLt, ↓reduceDIte, hWData ⟨_, hAddLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hDivEq oc j hj, beq_self_eq_true, Bool.and_self]
  let scalesRec : Array UInt16 := Array.ofFn (n := outD.c) fun oc =>
    let baseIdx := oc.val * (inD.c * (kh * kw))
    if hi : baseIdx < shapeProd w.shape then match w.data ⟨baseIdx, hi⟩ with | .deqInt _ _ _ sc _ _ => sc | _ => 0x3c00 else 0x3c00
  have hScRecEq : ∀ oc < outD.c, (if scalesRec.size == 1 then scalesRec.getD 0 0x3c00 else scalesRec.getD oc 0x3c00) =
      (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) := by
    intro oc hoc; have hBaseLt := hBaseLtOf oc hoc
    have hAt : scalesRec.getD oc 0x3c00 = (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) := by
      have hSzR : oc < scalesRec.size := by rw [Array.size_ofFn]; exact hoc
      simp only [Array.getD, hSzR, ↓reduceDIte]; change scalesRec[oc]'hSzR = _; dsimp only [scalesRec]
      simp only [Array.getElem_ofFn, hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv]
    by_cases h1 : outD.c = 1
    · have hoc0 := Nat.lt_one_iff.mp (h1 ▸ hoc); subst hoc0; rw [show scalesRec.size = 1 by rw [Array.size_ofFn, h1], beq_self_eq_true, ite_bt, hAt]
    · rw [beq_false_of_ne (show scalesRec.size ≠ 1 by rw [Array.size_ofFn]; exact h1), ite_bf, hAt]
  refine (congrArg (fun qw => evalNeConvQuantTensor inD outD kh kw pt pl qw bWords? act tx) ?_).trans
    (evalNeConvQuantInt_scales_congr hPos.1 hScSz hBiasOk Array.size_ofFn hScRecEq)
  congr 1
  · apply Array.ext
    · rw [Array.size_ofFn, hCodesSz]
    · intro i hi1 hi2; rw [Array.size_ofFn] at hi1; have hiW : i < shapeProd w.shape := hNW.symm ▸ hi1
      simp only [Array.getElem_ofFn, hiW, ↓reduceDIte, hWData ⟨i, hiW⟩, Array.getD, hi2]; rfl
  · cases hzp : zeroPoints? with
    | none => rfl
    | some zps =>
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.some.injEq]
      apply Array.ext
      · rw [Array.size_ofFn, hZpSz zps hzp]
      · intro oc hoc1 hoc2; rw [Array.size_ofFn] at hoc1; have hBaseLt := hBaseLtOf oc hoc1
        simp only [Array.getElem_ofFn, hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv, hzp, Option.map_some, Array.getD, hoc2]; rfl

theorem evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor {kh kw pt pl : Nat} {act : ConvActDesc} {inD outD : TensorDims}
    {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar} {qWeights : QuantConvWeights} {bWords? : Option (Array UInt16)}
    (hPos : 0 < outD.c ∧ 0 < inD.c ∧ 0 < kh ∧ 0 < kw) (hQW : qWeights.Valid outD.c inD.c (kh * kw))
    (hWSh : w.shape = [outD.c, inD.c, kh, kw])
    (hWData : ∀ (i : Fin (shapeProd w.shape)), w.data i = deqWeightAt inD.c kh kw qWeights i.val)
    (hBiasOk : neConvQuantBiasOk qWeights outD.c bWords? = true) (hActSup : act.quantSupported qWeights.isPalette = true) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      evalNeConvQuantTensor inD outD kh kw pt pl qWeights bWords? act tx := by
  cases qWeights with
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? => exact evalCoreConvQuantOutTensor_int_eq hPos hQW hWSh hWData hBiasOk hActSup
  | pal wWidth pal codes =>
    have hNW : shapeProd w.shape = outD.c * inD.c * (kh * kw) := by rw [hWSh]; simp only [shapeProd, Nat.mul_one, Nat.mul_assoc]
    have hNWPos : 0 < shapeProd w.shape := by rw [hNW]; exact Nat.mul_pos (Nat.mul_pos hPos.1 hPos.2.1) (Nat.mul_pos hPos.2.2.1 hPos.2.2.2)
    have hSkipB : ∀ (x : Option (Tensor UInt16 outD)),
        (if !(match (generalizing := false) bWords? with | none => true | some bs => bs.all f16IsFinite) then none else x) = x := fun x => by
      cases hb : bWords? with
      | none => rfl | some bs => rw [hb] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk; simp only [band_r (band_l hBiasOk), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold evalCoreConvQuantOutTensor? evalNeConvQuantTensor; dsimp only; refine (hSkipB _).trans ?_; rw [dite_t hNWPos]
    dsimp only [deqWeightAt] at hWData; rcases hQW with ⟨hWW, hPalSz, hPalFin, hCodesSz, hCodesLt⟩
    rw [hWData ⟨0, hNWPos⟩]; dsimp only
    have hFmtV : (Vane.Quant.QuantFormat.pal wWidth).isValid = true := by rcases hWW with rfl | rfl | rfl | rfl | rfl <;> rfl
    dsimp only [QuantConvWeights.isPalette] at hActSup
    refine (ite_f ?_).trans ?_
    · intro hBad; simp only [hActSup, Bool.not_true, Bool.or_false, Bool.not_eq_true', hFmtV, Bool.true_and, List.all_eq_false] at hBad
      rcases hBad with ⟨i, hi, hBadI⟩; rw [List.mem_range] at hi
      simp only [hi, ↓reduceDIte, hWData ⟨i, hi⟩, beq_self_eq_true, Bool.true_and] at hBadI
      have hiC : i < codes.size := hCodesSz.symm ▸ hNW ▸ hi; rw [Array.all_eq_true] at hCodesLt hPalFin
      have hLt : (codes[i]'hiC).toNat < pal.size := of_decide_eq_true (hCodesLt i hiC)
      rw [show codes.getD i 0 = codes[i]'hiC by simp only [Array.getD, hiC, ↓reduceDIte]; rfl] at hBadI
      rw [show pal.getD (codes[i]'hiC).toNat 0x0000 = pal[(codes[i]'hiC).toNat]'hLt by simp only [Array.getD, hLt, ↓reduceDIte]; rfl] at hBadI
      exact False.elim (hBadI (hPalFin _ hLt))
    apply congrArg some; funext ch r col; apply congrArg act.eval
    refine evalNeConvPixel_congr rfl (fun ci hci tp htp _ => ?_) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl)
    have hlt : (ch.val * inD.c + ci) * (kh * kw) + tp < shapeProd w.shape := by rw [hWSh]; exact conv_weight_idx_lt ch.isLt hci htp
    simp only [hlt, ↓reduceDIte, hWData ⟨_, hlt⟩]

theorem extractQuantConvWeights?_valid {q : Vane.Quant.QuantWeightSpec} {cout cin taps : Nat} {qw : QuantConvWeights}
    (h : extractQuantConvWeights? q cout cin taps = some qw) : qw.Valid cout cin taps := by
  unfold extractQuantConvWeights? at h; obtain ⟨hV, h⟩ := option_ite_none_some h
  have hFmtV : q.format.isValid = true := eq_true_of_not_eq_false (bor_l hV)
  have hSz : q.codes.size = cout * cin * taps := eq_of_bne_false (bor_r hV)
  by_cases hPal : q.format.isPalette = true
  · rw [ite_t hPal] at h; obtain ⟨hCond, h⟩ := option_ite_some_none h; cases Option.some.inj h
    obtain ⟨_, hPalSzSh, hPalFin, hCodesLt⟩ := band4 hCond; have hPalSzSh := beq_iff_eq.mp hPalSzSh
    have hWW : q.format.wWidth = 1 ∨ q.format.wWidth = 2 ∨ q.format.wWidth = 4 ∨ q.format.wWidth = 6 ∨ q.format.wWidth = 8 := by
      cases hf : q.format with
      | int8 | uint8 | int4 | uint4 => rw [hf] at hPal; cases hPal
      | pal b =>
        simp only [hf, Vane.Quant.QuantFormat.isValid, Bool.or_eq_true, beq_iff_eq] at hFmtV
        dsimp only [Vane.Quant.QuantFormat.wWidth]
        rcases hFmtV with (((h1 | h2) | h4) | h6) | h8
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h4))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h8)))
    refine ⟨hWW, hPalSzSh, hPalFin, hSz, ?_⟩; rw [Array.all_eq_true] at hCodesLt ⊢; intro i hi; rw [hPalSzSh]; exact hCodesLt i hi
  · rw [ite_f hPal] at h; obtain ⟨hInt, h⟩ := option_ite_some_none h
    obtain ⟨hCond, h⟩ := option_ite_some_none h; cases Option.some.inj h; unfold quantIntValidCond at hCond
    obtain ⟨h2, hScFin, hFbs, hZp⟩ := band4 (band_l hCond)
    have hScSz : q.storedScales.size = 1 ∨ q.storedScales.size = cout := by
      have hScSzB := band_r h2; simp only [Bool.or_eq_true, beq_iff_eq] at hScSzB; exact hScSzB
    have hWK : isIntegerWeightKind q.format.wKind = true := by
      cases hf : q.format with | int8 | uint8 | int4 | uint4 => rfl | pal _ => rw [hf] at hInt; cases hInt
    have hNormSz : (match q.format with | .int4 | .uint4 => q.codes.data.map (· &&& 0x0f) | _ => q.codes.data).size = cout * cin * taps := by
      have hD : q.codes.data.size = cout * cin * taps := hSz; cases q.format <;> simp only [Array.size_map] <;> exact hD
    exact ⟨hWK, hNormSz, hScSz, hScFin, of_decide_eq_true (band_r (band_l h2)),
      (fun zps hz => by rw [hz] at hZp; exact beq_iff_eq.mp (band_l hZp)),
      (fun fbs hf => by rw [hf] at hFbs; exact of_decide_eq_true hFbs)⟩

private theorem extractCoreQuantConst_step {ctx : StepCtx} {res : CoreExtractResult}
    {q : Vane.Quant.QuantWeightSpec}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv)
    (hOutLt : outId < ctx.synthBase)
    (hPre : StepPre ctx)
    (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .const (.quant q), ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res)
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .const (.quant q), ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    QuantStepPost ctx qEnv qEnv' res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hext1⟩ := fresh_guard_some ctx.sEnv ctx.constEnv ctx.mat outId hext; clear hext
  obtain ⟨hCond, hext2⟩ := option_ite_none_some hext1; clear hext1
  have hInNil : ins = [] := array_toList_nil_of_isEmpty (eq_true_of_not_eq_false (bor_l (bor_l hCond)))
  have hPosDims : outTy.hasPositiveDims = true := eq_true_of_not_eq_false (bor_r (bor_l hCond))
  have hDtF : (outTy.dtype != DType.ofQuantFormat q.format) = false := bor_r hCond
  clear hCond; subst hInNil
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext2
  rcases outShL with _ | ⟨cout, _ | ⟨cin, _ | ⟨kh, _ | ⟨kw, _ | _⟩⟩⟩⟩ <;> try cases hext2
  dsimp only at hext2
  cases hQW : extractQuantConvWeights? q cout cin (kh * kw) with
  | none => rw [hQW] at hext2; cases hext2
  | some qWeights =>
    rw [hQW] at hext2; cases hext2
    unfold evalNode at hev
    simp only [lookupAll, List.map_cons, List.map_nil] at hev
    rw [show coreFp16QuantSem.evalOp (.const (.quant q)) [] [{ shape := ⟨[cout, cin, kh, kw]⟩, dtype := outDt }] =
        (if !TensorType.hasPositiveDims { shape := ⟨[cout, cin, kh, kw]⟩, dtype := outDt } ||
            outDt != DType.ofQuantFormat q.format then none
         else match extractQuantConvWeights? q cout cin (kh * kw) with
           | some qw => some [quantWeightsToTensorVal cout cin kh kw qw]
           | none => none) from rfl] at hev
    simp only [hPosDims, Bool.not_true, hDtF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hQW,
      shapesMatch, show (quantWeightsToTensorVal cout cin kh kw qWeights).shape = [cout, cin, kh, kw] from rfl,
      beq_self_eq_true, Bool.and_self, bindOutputs, Option.some.injEq] at hev
    subst hev
    have hPos4 : 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw := by
      unfold TensorType.hasPositiveDims at hPosDims
      rw [Array.all_eq_true] at hPosDims
      exact ⟨of_decide_eq_true (hPosDims 0 (Nat.zero_lt_succ 3)),
        of_decide_eq_true (hPosDims 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2))),
        of_decide_eq_true (hPosDims 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))),
        of_decide_eq_true (hPosDims 3 (Nat.lt_succ_self 3))⟩
    exact finishQuantEnvOnly hcEnv hPre hqtyped hOutLt hfreshS hfreshC hfreshQ
      ⟨cout, cin, kh, kw, rfl, hPos4.1, hPos4.2.1, hPos4.2.2.1, hPos4.2.2.2,
        extractQuantConvWeights?_valid hQW, envSet_self ..⟩

private theorem extractCoreDequantize_step {ctx : StepCtx} {res : CoreExtractResult} {fmt : Vane.Quant.QuantFormat}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hOutLt : outId < ctx.synthBase) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId ⟨name, .dequantize fmt, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res)
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .dequantize fmt, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') : QuantStepPost ctx qEnv qEnv' res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hext1⟩ := fresh_guard_some ctx.sEnv ctx.constEnv ctx.mat outId hext; clear hext
  obtain ⟨hDtF, hext⟩ := option_ite_none_some hext1; clear hext1
  rcases ins with _ | ⟨qId, _ | _⟩ <;> try cases hext
  dsimp only at hext; revert hext
  cases hQLu : lookupCoreQuant ctx.mat.qEnv qId with
  | none => intro hext; cases hext
  | some qEntry =>
    rcases qEntry with ⟨isDeqQ, qShape, qWeights⟩
    cases isDeqQ with
    | true => intro hext; cases hext
    | false =>
      intro hext; obtain ⟨hCond, hext'⟩ := option_ite_some_none hext; clear hext; cases hext'
      obtain ⟨hShEq, hFmtV, hMatchFmt⟩ := band3 hCond; clear hCond
      have hShEq : qShape = outTy.shape.toList := beq_iff_eq.mp hShEq
      obtain ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, hQInEnv⟩ := hqtyped qId false qShape qWeights hQLu
      dsimp only at hQInEnv
      have hIsQ : isQuantTensorOfFormat fmt (quantWeightsToTensorVal cout cin kh kw qWeights) = true := by
        unfold isQuantTensorOfFormat; rw [hFmtV, Bool.true_and, List.all_eq_true]
        intro i hi; rw [List.mem_range] at hi; rw [dite_t hi]; dsimp only [quantWeightsToTensorVal]
        cases qWeights <;> exact hMatchFmt
      let deqVal : TensorVal CoreQuantScalar := ⟨[cout, cin, kh, kw], fun idx =>
        match (quantWeightsToTensorVal cout cin kh kw qWeights).data idx with
        | .quantPal wWidth c v => .deqPal wWidth c v | .quantInt wKind c zp? sc pexp fbs? => .deqInt wKind c zp? sc pexp fbs? | other => other⟩
      unfold evalNode at hev; simp only [lookupAll, List.map_cons, List.map_nil] at hev; rw [hQInEnv] at hev; dsimp only at hev
      rw [show coreFp16QuantSem.evalOp (.dequantize fmt) [quantWeightsToTensorVal cout cin kh kw qWeights] [outTy] =
          evalCoreDeqVal fmt (quantWeightsToTensorVal cout cin kh kw qWeights) outTy from rfl] at hev
      unfold evalCoreDeqVal at hev
      simp only [hDtF, hIsQ, show (quantWeightsToTensorVal cout cin kh kw qWeights).shape = [cout, cin, kh, kw] from rfl, ← hShEq, hQSh,
        bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, shapesMatch, beq_self_eq_true, Bool.and_self, bindOutputs, Option.some.injEq] at hev
      rw [hev.symm]
      refine finishQuantEnvOnly hcEnv hPre hqtyped hOutLt hfreshS hfreshC hfreshQ ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, deqVal, envSet_self .., rfl, fun i => ?_⟩
      dsimp only [deqVal, quantWeightsToTensorVal, deqWeightAt]
      cases qWeights with
      | pal _ _ _ => rfl
      | int _ _ _ _ _ _ => have hStr : cin * (kh * kw) = cin * kh * kw := (Nat.mul_assoc _ _ _).symm; simp only [hStr]

private theorem extractCoreQuantConv_finish {ctx : StepCtx} {kh kw sh sw pt pl : Nat} {pads : Array Nat} {groups : Nat}
    {act : Conv.ConvActivation} {actDesc : ConvActDesc} {xId : ValueId} {qWeights : QuantConvWeights}
    {twVal : TensorVal CoreQuantScalar} {bWords? : Option (Array UInt16)} {tbVal? : Option (TensorVal UInt16)}
    {outVals : List (TensorVal CoreQuantScalar)} {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims} (hcEnv : ctx.cEnv = unliftFp16Env qEnv)
    (hOutLt : outId < ctx.synthBase) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hfreshS : lookupLogicalShape ctx.sEnv outId = none) (hfreshC : lookupCoreConst ctx.constEnv outId = none)
    (hfreshQ : lookupCoreQuant ctx.mat.qEnv outId = none) (hFp16 : outTy.dtype = .fp16)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hGrp1 : groups = 1) (hShEq1 : sh = 1) (hSwEq1 : sw = 1) (hKwKh : (!((kh == 1 && kw == 1) || (kh == 3 && kw == 3))) = false)
    (hActExt : extractConvAct? act = some actDesc) (hActSupT : actDesc.quantSupported qWeights.isPalette = true)
    (hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false)
    (hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 = some (pt, pl, false))
    (hPosW : 0 < outDims.c ∧ 0 < inDims.c ∧ 0 < kh ∧ 0 < kw) (hQWV : qWeights.Valid outDims.c inDims.c (kh * kw))
    (htwSh : twVal.shape = [outDims.c, inDims.c, kh, kw])
    (htwData : ∀ i : Fin (shapeProd twVal.shape), twVal.data i = deqWeightAt inDims.c kh kw qWeights i.val)
    (hRXSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv xId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hBRel : match bWords?, tbVal? with
      | none, none => True | some bWords, some tbVal => tbVal.shape = [outDims.c] ∧ bWords.size = outDims.c ∧ ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000 | _, _ => False)
    (hbOk : neConvQuantBiasOk qWeights outDims.c bWords? = true)
    (hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some outVals)
    (hBind : (if shapesMatch [(outId, outTy)] outVals then some (bindOutputs qEnv [(outId, outTy)] outVals) else none) = some qEnv') :
    QuantStepPost ctx qEnv qEnv'
      ([.neConvQuant (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc],
       (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) := by
  have hEvEq : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy =
      (evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bWords? actDesc (tensorValToTensorLogical inDims txVal htxLog)).map
        fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT)] := by
    unfold evalCoreConvQuantVal
    simp only [bne_fp16_false hFp16, hGrp1, hShEq1, hSwEq1, bne_self_eq_false, hKwKh, hPairTx, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have hRed := eq_of_opt3_dep htxLog hOutLog hActExt (fun o1 ho1 o2 ho2 o3 =>
      match (generalizing := false) hIn : o1, hOut : o2, o3 with
      | some inD, some outD, some actD =>
        match checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
        | some (pt', pl', false) =>
          if twVal.shape == [outD.c, inD.c, kh, kw] && (match (generalizing := false) tbVal? with | none => true | some b => b.shape == [outD.c]) then
            let bW? : Option (Array UInt16) := tbVal?.map fun (b : TensorVal UInt16) => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
            (evalCoreConvQuantOutTensor? kh kw pt' pl' actD inD outD (tensorValToTensorLogical inD txVal (ho1.trans hIn)) twVal bW?).map
              fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outD (ho2.trans hOut) outT)]
          else none
        | _ => none
      | _, _, _ => none)
    refine hRed.trans ?_; dsimp only; rw [hGeom]; dsimp only
    cases bWords? <;> cases tbVal? <;> try exact False.elim hBRel
    · simp only [htwSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_none]
      rw [evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor hPosW hQWV htwSh htwData hbOk hActSupT]
    · simp only [htwSh, beq_iff_eq.mpr hBRel.1, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_some]
      rw [bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2, evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor hPosW hQWV htwSh htwData hbOk hActSupT]
  rw [hEvEq] at hEvV
  cases hET : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bWords? actDesc (tensorValToTensorLogical inDims txVal htxLog) with
  | none => rw [hET] at hEvV; cases hEvV
  | some outT =>
    rw [hET] at hEvV; dsimp only [Option.map_some] at hEvV; cases Option.some.inj hEvV
    simp only [shapesMatch, liftFp16Tensor, tensorToTensorValLogical, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, Option.some.injEq] at hBind
    let tyVal : TensorVal UInt16 := tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT
    have hUnl' : unliftFp16Env qEnv' = Env.set (unliftFp16Env qEnv) outId tyVal := by rw [← hBind]; exact unliftFp16Env_set_lift qEnv outId tyVal
    have hQTyped' : CoreQuantEnvTyped ctx.mat.qEnv qEnv' := coreQuantEnvTyped_of_agree hqtyped fun v _ _ _ hlu => by
      rw [← hBind]; exact envSet_ne qEnv (fun hEq => by subst hEq; rw [hfreshQ] at hlu; cases hlu) _
    have hPost := finishSingle1In (.neConvQuant (resolveAlias ctx.aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc)
      hPre hOutLt hfreshS hfreshC rfl houtPos hOutLog hRXSh rfl rfl
      ⟨rxVal, tyVal, hrxLog, hOutLog, by rw [envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS _ rxLog inDims hRXSh]; exact hrxEnv,
        envSet_self .., by rw [show tensorValToTensorLogical inDims rxVal hrxLog = tensorValToTensorLogical inDims txVal htxLog by funext ch r col; exact hRXPix ch r col, hET]
                           exact congrArg some (tensorValToTensorLogical_tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT).symm⟩
    have hCore := hPost.core; rw [hcEnv, ← hUnl'] at hCore; exact ⟨hQTyped', hCore⟩

private theorem evalNode_quantConv_step
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {act : Conv.ConvActivation}
    {xId wId : ValueId} {bId? : Option ValueId}
    {txVal : TensorVal UInt16} {twVal : TensorVal CoreQuantScalar} {tbVal? : Option (TensorVal UInt16)}
    (htxQ : qEnv xId = some (liftFp16Tensor txVal)) (htwEnv : qEnv wId = some twVal)
    (htwUnlNone : unliftFp16Tensor? twVal = none)
    (hbQ : match bId?, tbVal? with
      | none, none => True | some bId, some tbVal => qEnv bId = some (liftFp16Tensor tbVal) | _, _ => False)
    (hev : evalNode coreFp16QuantSem qEnv
      ⟨name, .conv kh kw sh sw pads groups bId?.isSome act,
        ⟨bId?.elim [xId, wId] (fun bId => [xId, wId, bId])⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    ∃ outVals,
      evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some outVals ∧
      (if shapesMatch [(outId, outTy)] outVals then some (bindOutputs qEnv [(outId, outTy)] outVals) else none) = some qEnv' := by
  unfold evalNode at hev
  cases bId? <;> cases tbVal? <;> try exact False.elim hbQ
  · simp only [Option.elim, lookupAll, htxQ, htwEnv, List.map_cons, List.map_nil, Option.isSome] at hev
    rw [show coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups false act) [liftFp16Tensor txVal, twVal] [outTy] =
        match unliftFp16Tensor? (liftFp16Tensor txVal) with
        | none => none
        | some xF16 => match unliftFp16Tensor? twVal with
          | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 none outTy).map (·.map liftFp16Tensor)
          | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 twVal none outTy from rfl,
      unliftFp16Tensor_lift, htwUnlNone] at hev
    dsimp only at hev
    cases hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal none outTy with
    | none => rw [hEvV] at hev; cases hev
    | some outVals => rw [hEvV] at hev; exact ⟨outVals, rfl, hev⟩
  · simp only [Option.elim, lookupAll, htxQ, htwEnv, hbQ, List.map_cons, List.map_nil, Option.isSome] at hev
    rw [show coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups true act) [liftFp16Tensor txVal, twVal, liftFp16Tensor _] [outTy] =
        match unliftFp16Tensor? (liftFp16Tensor txVal), unliftFp16Tensor? (liftFp16Tensor _) with
        | some xF16, some bF16 => match unliftFp16Tensor? twVal with
          | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 (some bF16) outTy).map (·.map liftFp16Tensor)
          | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 twVal (some bF16) outTy
        | _, _ => none from rfl,
      unliftFp16Tensor_lift, unliftFp16Tensor_lift, htwUnlNone] at hev
    dsimp only at hev
    cases hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal (some _) outTy with
    | none => rw [hEvV] at hev; cases hev
    | some outVals => rw [hEvV] at hev; exact ⟨outVals, rfl, hev⟩

private theorem extractCoreQuantConv_step {ctx : StepCtx} {res : CoreExtractResult}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation} {xId wId : ValueId} {rIn : List ValueId}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hOutLt : outId < ctx.synthBase) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hwConstNone : lookupCoreConst ctx.constEnv wId = none)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨xId :: wId :: rIn⟩, ⟨[(outId, outTy)]⟩⟩ = some res)
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨xId :: wId :: rIn⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    QuantStepPost ctx qEnv qEnv' res := by
  rcases extractCoreConv_unpack hext with ⟨hfreshS, hfreshC, hfreshQ, hFp16, outDims, hOutLog, houtPos, xId', wId', bId?, hInsEq, rfl, inLog, inDims, hxSh, actDesc, hActExt, arm⟩
  rcases arm with ⟨_, _, hwLu, _, _, _, _, _, _, _, _, _⟩ |
    ⟨_, wShape, qWeights, hQLu, hGrp1, hShEq1, hSwEq1, hKwKh, hActSupT, hPairOk, hWShEq, pt, pl, hGeom, bWords?, hBiasInfo, hbOk, rfl⟩
  · have hwEq : wId = wId' := by cases bId? <;> (dsimp only [Option.elim] at hInsEq; exact (List.cons.inj (List.cons.inj hInsEq).2).1)
    rw [← hwEq, hwConstNone] at hwLu; cases hwLu
  · have hEq : xId = xId' ∧ wId = wId' ∧ rIn = bId?.elim [] (fun b => [b]) := by
      cases bId? <;> (dsimp only [Option.elim] at hInsEq; injection hInsEq with hx ht; injection ht with hw hr; exact ⟨hx, hw, hr⟩)
    rcases hEq with ⟨rfl, rfl, rfl⟩
    obtain ⟨coutW, cinW, khW, kwW, hQShW, hcoW, hciW, hkhW, hkwW, hQWV, twVal, htwEnv, htwSh, htwData⟩ := hqtyped wId true wShape qWeights hQLu
    have hDimEq4 : [coutW, cinW, khW, kwW] = [outDims.c, inDims.c, kh, kw] := hQShW.symm.trans hWShEq
    injection hDimEq4 with hCeq hTail1; injection hTail1 with hCieq hTail2; injection hTail2 with hKheq hTail3; injection hTail3 with hKweq _
    subst coutW cinW khW kwW
    obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ := resolve_in_val hPre hxSh
    have htxQ : qEnv xId = some (liftFp16Tensor txVal) := unliftFp16Env_eq_some_inv (hcEnv ▸ htxEnv)
    have htwUnlNone : unliftFp16Tensor? twVal = none := by
      have hNWPos : 0 < shapeProd twVal.shape := by rw [htwSh]; simp only [shapeProd, Nat.mul_one]; exact Nat.mul_pos hcoW (Nat.mul_pos hciW (Nat.mul_pos hkhW hkwW))
      unfold unliftFp16Tensor?
      have hNotAll : isAllFp16Tensor twVal = false := by
        unfold isAllFp16Tensor; rw [List.all_eq_false]; refine ⟨0, List.mem_range.mpr hNWPos, ?_⟩
        simp only [hNWPos, ↓reduceDIte, htwData ⟨0, hNWPos⟩]; cases qWeights <;> exact Bool.false_ne_true
      rw [hNotAll]; rfl
    have hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false := htxSh.symm ▸ hPairOk
    cases bId? with
    | none =>
      cases bWords? with
      | some _ => exact False.elim hBiasInfo
      | none =>
        obtain ⟨outVals, hEvV, hBind⟩ := evalNode_quantConv_step (bId? := none) (tbVal? := none) htxQ htwEnv htwUnlNone trivial hev
        exact extractCoreQuantConv_finish (bWords? := none) (tbVal? := none) hcEnv hOutLt hPre hqtyped hfreshS hfreshC hfreshQ hFp16 hOutLog houtPos
          hGrp1 hShEq1 hSwEq1 hKwKh hActExt hActSupT hPairTx hGeom ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData hRXSh hrxEnv hRXPix trivial rfl hEvV hBind
    | some bId =>
      cases bWords? with
      | none => exact False.elim hBiasInfo
      | some bWords =>
        obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.constTyped bId [outDims.c] bWords hBiasInfo
        have htbQ : qEnv bId = some (liftFp16Tensor tbVal) := unliftFp16Env_eq_some_inv (hcEnv ▸ htbEnv)
        obtain ⟨outVals, hEvV, hBind⟩ := evalNode_quantConv_step (bId? := some bId) (tbVal? := some tbVal) htxQ htwEnv htwUnlNone htbQ hev
        exact extractCoreQuantConv_finish (bWords? := some bWords) (tbVal? := some tbVal) hcEnv hOutLt hPre hqtyped hfreshS hfreshC hfreshQ hFp16 hOutLog houtPos
          hGrp1 hShEq1 hSwEq1 hKwKh hActExt hActSupT hPairTx hGeom ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData hRXSh hrxEnv hRXPix
          ⟨htbSh, by rw [hbSz, shapeProd_1d_eq], htbData⟩ hbOk hEvV hBind

private theorem extractCoreDagNode_quant_step {ctx : StepCtx} {res : CoreExtractResult} {nd : IRNode CoreOp}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hNdLt : maxGraphNodeValueId nd < ctx.synthBase) (hPre : StepPre ctx)
    (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId nd = some res)
    (hev : evalNode coreFp16QuantSem qEnv nd = some qEnv') : QuantStepPost ctx qEnv qEnv' res := by
  rcases nd with ⟨name, op, ⟨ins⟩, ⟨outs⟩⟩
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hext
  have hOutLt : outId < ctx.synthBase := Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (List.mem_cons_self ..)) hNdLt
  by_cases hQConst : ∃ q, op = .const (.quant q)
  · rcases hQConst with ⟨q, rfl⟩; exact extractCoreQuantConst_step hcEnv hOutLt hPre hqtyped hext hev
  by_cases hDeq : ∃ fmt, op = .dequantize fmt
  · rcases hDeq with ⟨fmt, rfl⟩; exact extractCoreDequantize_step hcEnv hOutLt hPre hqtyped hext hev
  by_cases hQConv : ∃ kh kw sh sw pads groups hasBias act xId wId r,
      op = .conv kh kw sh sw pads groups hasBias act ∧ ins = xId :: wId :: r ∧ lookupCoreConst ctx.constEnv wId = none
  · rcases hQConv with ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, rIn, rfl, rfl, hwNone⟩
    exact extractCoreQuantConv_step hcEnv hOutLt hPre hqtyped hwNone hext hev
  have hNotQConst : ∀ q, op ≠ .const (.quant q) := fun q h => hQConst ⟨q, h⟩
  have hNotDeq : ∀ fmt, op ≠ .dequantize fmt := fun fmt h => hDeq ⟨fmt, h⟩
  have hNotQConv : ∀ kh kw sh sw pads groups hasBias act, op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, ins = xId :: wId :: r → (lookupCoreConst ctx.constEnv wId).isSome = true := by
    intro kh kw sh sw pads groups hasBias act hOp xId wId r hIn
    cases hw : lookupCoreConst ctx.constEnv wId with
    | some _ => rfl | none => exact absurd ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, r, hOp, hIn, hw⟩ hQConv
  obtain ⟨hfreshQ, hInsMem⟩ := extractCoreDagNode_inputs_fp16 hNotQConst hNotDeq hNotQConv hext
  have hInsFp16 : ∀ v ∈ ins, (unliftFp16Env qEnv v).isSome = true := fun v hv => by
    rcases hInsMem v hv with hS | hC
    · cases hl : lookupLogicalShape ctx.sEnv v with
      | none => rw [hl] at hS; cases hS | some p => obtain ⟨_, htv, _, _⟩ := hPre.envTyped v p.1 p.2 hl; exact isSome_of_eq_some (hcEnv ▸ htv)
    · cases hl : lookupCoreConst ctx.constEnv v with
      | none => rw [hl] at hC; cases hC | some p => obtain ⟨_, _, htv, _, _⟩ := hPre.constTyped v p.1 p.2 hl; exact isSome_of_eq_some (hcEnv ▸ htv)
  obtain ⟨hevF16, hPresQEnv⟩ := evalNode_quant_to_fp16 hNotQConst hNotDeq hInsFp16 hev
  obtain ⟨hQEnvEq, hRest⟩ := extractCoreDagNode_step hNdLt hPre hNotQConst hNotDeq hNotQConv hext (hcEnv.symm ▸ hevF16)
  have hQTyped' : CoreQuantEnvTyped res.2.2.2.2.1.qEnv qEnv' := by
    rw [hQEnvEq]
    exact coreQuantEnvTyped_of_agree hqtyped fun v _ _ _ hlu => hPresQEnv v (by
      simp only [IRNode.outputIds, List.map_cons, List.map_nil, List.mem_singleton]
      intro hEq; subst hEq; rw [hfreshQ] at hlu; cases hlu)
  rw [hcEnv] at hRest; exact ⟨hQTyped', hRest⟩

-- ============================================================================
-- 5. Multi-Node Quantized CoreIR Extraction Soundness (Public Theorem)
-- ============================================================================

end StepProofs

theorem evalCoreNodes_quant_satisfies :
    ∀ {allowLogical : Bool} {synthBase nextSynthId nextSynthIdFinal : ValueId}
      {sEnv sEnvFinal : CoreShapeEnv} {constEnv constEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode} {qEnv qEnvFinal : Env CoreQuantScalar} {cEnvExt : Env UInt16},
      synthBase ≤ nextSynthId →
      (∀ nd ∈ rawNodes, maxGraphNodeValueId nd < synthBase) →
      (∀ p ∈ sEnv, p.1 < synthBase) →
      (∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) →
      CoreEnvTyped sEnv (unliftFp16Env qEnv) →
      CoreConstEnvTyped constEnv (unliftFp16Env qEnv) →
      CoreQuantEnvTyped mat.qEnv qEnv →
      CoreAliasEnvValid sEnv aEnv (unliftFp16Env qEnv) →
      CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat →
      (∀ v < synthBase, cEnvExt v = unliftFp16Env qEnv v) →
      extractCoreDagNodes allowLogical sEnv constEnv aEnv mat nextSynthId rawNodes =
        some (cNodes, sEnvFinal, constEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      evalNodes coreFp16QuantSem qEnv rawNodes = some qEnvFinal →
      ∃ cEnvExtFinal : Env UInt16,
        nextSynthId ≤ nextSynthIdFinal ∧
        (∀ p ∈ sEnvFinal, p.1 < synthBase) ∧
        CoreEnvTyped sEnvFinal (unliftFp16Env qEnvFinal) ∧
        CoreAliasEnvValid sEnvFinal aEnvFinal (unliftFp16Env qEnvFinal) ∧
        (∀ v < synthBase, cEnvExtFinal v = unliftFp16Env qEnvFinal v) ∧
        (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
          unliftFp16Env qEnvFinal v = unliftFp16Env qEnv v) ∧
        (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v) ∧
        CoreMatStateValid synthBase nextSynthIdFinal sEnvFinal constEnvFinal cEnvExtFinal matFinal ∧
        (∀ cn ∈ cNodes, CoreNodeSatisfied cEnvExtFinal cn ∧ cn.outId < nextSynthIdFinal ∧
          ∀ v ∈ cn.inIds, v < nextSynthIdFinal) := by
  intro allowLogical synthBase nextSynthId nextSynthIdFinal sEnv sEnvFinal
    constEnv constEnvFinal aEnv aEnvFinal mat matFinal rawNodes
  induction rawNodes generalizing nextSynthId sEnv constEnv aEnv mat with
  | nil =>
    intro cNodes qEnv qEnvFinal cEnvExt _ _ hShapeLt _ htyped _ _ hAliasValid hMatValid hExtAgree hext hev
    cases hext; cases hev
    exact ⟨cEnvExt, Nat.le_refl _, hShapeLt, htyped, hAliasValid, hExtAgree,
      (fun _ _ _ _ => rfl), (fun _ _ _ => rfl), hMatValid, (fun _ hm => by cases hm)⟩
  | cons nd rest ih =>
    intro cNodes qEnv qEnvFinal cEnvExt hBaseLe hNdsLt hShapeLt hall htyped hctyped hqtyped
      hAliasValid hMatValid hExtAgree hext hev
    unfold extractCoreDagNodes at hext
    cases h1 : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd with
    | none => rw [h1] at hext; cases hext
    | some sext1 =>
      rcases sext1 with ⟨cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'⟩
      rw [h1] at hext; dsimp only at hext
      cases h2 : extractCoreDagNodes allowLogical sEnv' constEnv' aEnv' mat' nextSynthId' rest with
      | none => rw [h2] at hext; cases hext
      | some sext2 =>
        rcases sext2 with ⟨cRest, sEnvF, constEnvF, aEnvF, matF, nextSynthF⟩
        rw [h2] at hext
        rcases Prod.mk.inj (Option.some.inj hext) with ⟨rfl, hEq1⟩
        rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
        rcases Prod.mk.inj hEq3 with ⟨rfl, hEq4⟩
        rcases Prod.mk.inj hEq4 with ⟨rfl, rfl⟩
        clear hext
        unfold evalNodes at hev
        cases hev1 : evalNode coreFp16QuantSem qEnv nd with
        | none => rw [hev1] at hev; cases hev
        | some qEnv' =>
          rw [hev1] at hev; dsimp only at hev
          obtain ⟨hqtyped', ⟨cEnvExt', hNextLe1, hShapeLt', hall', htyped', hctyped', hAliasValid',
            hMatValid', hAgree', hPresS1, hPresSynth1, hPresShape1, hSat1⟩⟩ :=
            extractCoreDagNode_quant_step (ctx := ⟨synthBase, nextSynthId, sEnv, constEnv, aEnv, mat, unliftFp16Env qEnv, cEnvExt⟩)
              rfl (hNdsLt nd (List.mem_cons_self ..))
              ⟨hBaseLe, hShapeLt, hall, htyped, hctyped, hAliasValid, hMatValid, hExtAgree⟩
              hqtyped h1 hev1
          obtain ⟨cEnvExtFinal, hNextLe2, hShapeLtF, htypedF, hAliasF, hAgreeFinal, hPresS2, hPresSynth2, hMatValidF, hSatRest⟩ :=
            ih (Nat.le_trans hBaseLe hNextLe1) (fun m hm => hNdsLt m (List.mem_cons_of_mem _ hm))
              hShapeLt' hall' htyped' hctyped' hqtyped' hAliasValid' hMatValid' hAgree' h2 hev
          refine ⟨cEnvExtFinal, Nat.le_trans hNextLe1 hNextLe2, hShapeLtF, htypedF, hAliasF,
            hAgreeFinal,
            (fun v logSh d hlv => (hPresS2 v logSh d (hPresShape1 v logSh d hlv)).trans (hPresS1 v logSh d hlv)),
            (fun v hlo hhi => (hPresSynth2 v hlo (Nat.lt_of_lt_of_le hhi hNextLe1)).trans (hPresSynth1 v hlo hhi)),
            hMatValidF,
            ?_⟩
          intro cn0 hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · obtain ⟨hsat0, houtLt, houtShape, hinProps⟩ := hSat1 cn0 hm1
            have hAgreeVal : ∀ v, v < nextSynthId' → (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true) →
                cEnvExtFinal v = cEnvExt' v := by
              intro v hvLt hvSh
              by_cases hlt : v < synthBase
              · rw [hAgreeFinal v hlt, hAgree' v hlt]
                have hs := hvSh hlt
                cases hlv : lookupLogicalShape sEnv' v with
                | none => rw [hlv] at hs; cases hs
                | some entry => exact hPresS2 v entry.1 entry.2 hlv
              · exact hPresSynth2 v (Nat.le_of_not_lt hlt) hvLt
            exact ⟨coreNodeSatisfied_of_agree hsat0
                (hAgreeVal cn0.outId houtLt houtShape)
                (fun v hv => have hP := hinProps v hv; hAgreeVal v hP.1 hP.2),
              Nat.lt_of_lt_of_le houtLt hNextLe2,
              fun v hv => Nat.lt_of_lt_of_le (hinProps v hv).1 hNextLe2⟩
          · exact hSatRest cn0 hm2

end Vane.Proofs
