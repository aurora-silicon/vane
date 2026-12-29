module

import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.ProofHelpers
public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.CoreToHwx.Common.DagInvariants
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

public section

/-!
# Guard, Option, Shape, and Index Helpers (`Vane.Proofs.CoreToHwx.Extract.Helpers`)

Split from `Vane.Proofs.CoreToHwx.Extract`.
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

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a with | true => rfl | false => cases h
theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a with | true => exact h | false => cases h
theorem bor_l {a b : Bool} (h : (a || b) = false) : a = false := by cases a with | false => rfl | true => cases h
theorem bor_r {a b : Bool} (h : (a || b) = false) : b = false := by cases a with | false => exact h | true => cases h
inductive And3 (p1 p2 p3 : Prop) : Prop where | mk (a : p1) (b : p2) (c : p3)
inductive And4 (p1 p2 p3 p4 : Prop) : Prop where | mk (a : p1) (b : p2) (c : p3) (d : p4)
theorem band3 {a b c : Bool} (h : (a && b && c) = true) : And3 (a = true) (b = true) (c = true) :=
  ⟨band_l (band_l h), band_r (band_l h), band_r h⟩
theorem band4 {a b c d : Bool} (h : (a && b && c && d) = true) : And4 (a = true) (b = true) (c = true) (d = true) :=
  ⟨band_l (band_l (band_l h)), band_r (band_l (band_l h)), band_r (band_l h), band_r h⟩
theorem bor4 {a b c d : Bool} (h : (a || b || c || d) = false) : And4 (a = false) (b = false) (c = false) (d = false) :=
  ⟨bor_l (bor_l (bor_l h)), bor_r (bor_l (bor_l h)), bor_r (bor_l h), bor_r h⟩
theorem snd1_qEnv_of_some {α β : Type} {a1 a2 : α} {m1 m2 : CoreMatState} {b1 b2 : β}
    (h : some (a1, m1, b1) = some (a2, m2, b2)) (hq : m1.qEnv = m2.qEnv → m2.qEnv = m1.qEnv) : m2.qEnv = m1.qEnv :=
  hq (congrArg CoreMatState.qEnv (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).1)
theorem ite_t {p : Prop} [h : Decidable p] {α : Type} {a b : α} (hp : p) : (if p then a else b) = a := by
  cases h with | isTrue _ => rfl | isFalse hn => exact absurd hp hn
theorem ite_f {p : Prop} [h : Decidable p] {α : Type} {a b : α} (hp : ¬ p) : (if p then a else b) = b := by
  cases h with | isTrue ht => exact absurd ht hp | isFalse _ => rfl
theorem dite_t {p : Prop} [h : Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (hp : p) : (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hn => exact absurd hp hn
theorem dite_f {p : Prop} [h : Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (hp : ¬ p) : (if h' : p then a h' else b h') = b hp := by
  cases h with | isTrue ht => exact absurd ht hp | isFalse _ => rfl
theorem ite_bt {α : Type} {a b : α} : (if true = true then a else b) = a := rfl
theorem ite_bf {α : Type} {a b : α} : (if false = true then a else b) = b := rfl
theorem eq_true_of_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by cases b with | true => rfl | false => cases h
theorem eq_none_of_isSome_false {α : Type} {o : Option α} (h : o.isSome = false) : o = none := by cases o with | none => rfl | some _ => cases h
theorem isSome_of_eq_some {α : Type} {o : Option α} {a : α} (h : o = some a) : o.isSome = true := h ▸ rfl
theorem ite_prop_some_none {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α}
    (h : (if p then x else none) = some y) : p ∧ x = some y := by
  by_cases hp : p
  · rw [ite_t hp] at h; exact ⟨hp, h⟩
  · rw [ite_f hp] at h; cases h
theorem opt_guard_t {α : Type} {c : Bool} {a : Option α} {y : α} (h : (if c = true then a else none) = some y) : a = some y := by
  cases c with | true => exact h | false => cases h
theorem opt_guard_f {α : Type} {c : Bool} {a : Option α} {y : α} (h : (if c = true then none else a) = some y) : a = some y := by
  cases c with | false => exact h | true => cases h
theorem option_ite_elim {α : Type} {c : Bool} {t e : Option α} {res : α} (h : (if c = true then t else e) = some res) :
    (c = true ∧ t = some res) ∨ (c = false ∧ e = some res) := by
  cases c with | true => exact Or.inl ⟨rfl, h⟩ | false => exact Or.inr ⟨rfl, h⟩
theorem eq_of_opt_dep {α β : Type} {x : Option α} {a : α} (hx : x = some a) (P : (o : Option α) → x = o → β) :
    P x rfl = P (some a) hx := by cases hx; rfl
theorem eq_of_opt2_dep {α₁ α₂ β : Type} {x1 : Option α₁} {x2 : Option α₂} {a1 : α₁} {a2 : α₂}
    (h1 : x1 = some a1) (h2 : x2 = some a2) (P : (o1 : Option α₁) → (o2 : Option α₂) → x2 = o2 → β) :
    P x1 x2 rfl = P (some a1) (some a2) h2 := by cases h1; cases h2; rfl
theorem eq_of_opt3_dep {α₁ α₂ α₃ β : Type} {x1 : Option α₁} {x2 : Option α₂} {x3 : Option α₃} {a1 : α₁} {a2 : α₂} {a3 : α₃}
    (h1 : x1 = some a1) (h2 : x2 = some a2) (h3 : x3 = some a3)
    (P : (o1 : Option α₁) → x1 = o1 → (o2 : Option α₂) → x2 = o2 → (o3 : Option α₃) → β) :
    P x1 rfl x2 rfl x3 = P (some a1) h1 (some a2) h2 (some a3) := by cases h1; cases h2; cases h3; rfl
theorem dtype_eq_fp16_of_bne_false {dt : DType} (h : (dt != .fp16) = false) : dt = .fp16 := by cases dt <;> first | rfl | cases h
theorem bne_fp16_false {dt : DType} (h : dt = .fp16) : (dt != .fp16) = false := by rw [h]; rfl
theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => by have ht : (a != b) = true := bne_iff_ne.mpr hne; rw [ht] at h; cases h
theorem tensorDims_eq_of_bne_false {a b : TensorDims} (h : (a != b) = false) : a = b :=
  tensorDims_eq_of_not_bne_c2a (fun ht => Bool.noConfusion (h.symm.trans ht))
theorem envSet_self {α : Type} (env : Env α) (k : ValueId) (v : TensorVal α) : Env.set env k v k = some v := by
  dsimp only [Env.set]; rw [beq_self_eq_true, ite_bt]
theorem envSet_ne {α : Type} (env : Env α) {k v : ValueId} (h : v ≠ k) (x : TensorVal α) : Env.set env k x v = env v := by
  dsimp only [Env.set]; rw [beq_false_of_ne h]; rfl
theorem lookupLogicalShape_head_isSome (outId : ValueId) (outLog : List Nat) (outDims : TensorDims) (sEnv : CoreShapeEnv) :
    (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) outId).isSome = true := by
  dsimp only [lookupLogicalShape]; rw [beq_self_eq_true]; rfl
theorem array_toList_nil_of_isEmpty {α : Type} {a : Array α} (h : a.isEmpty = true) : a.toList = [] := by
  rcases a with ⟨l⟩; cases l with | nil => rfl | cons _ _ => cases h
theorem nat_add_le_of_sub_one_lt {a b c : Nat} (hb : 0 < b) (h : a + (b - 1) < c) : a + b ≤ c := by
  cases b with | zero => cases hb | succ _ => exact h
theorem nat_add_lt_of_lt_sub {a b c d : Nat} (hba : a < b) (hbc : b ≤ c) (hd : d < b - a) : a + d < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd a) (by rw [Nat.add_sub_cancel' (Nat.le_of_lt hba)]; exact hbc)
theorem outDims?_to_logicalToDims {allowLogical : Bool} {sh : Array Nat} {outDims : TensorDims}
    (h : (if allowLogical then logicalToDims? sh.toList else parseDims4D? sh) = some outDims) : logicalToDims? sh.toList = some outDims := by
  cases allowLogical with
  | true => exact h
  | false => obtain ⟨hSh, hPos⟩ := parseDims4D_props h; rw [hSh]; exact logicalToDims_of_4D hPos
theorem logicalToDims_3d_inv {h0 m0 k0 : Nat} {d : TensorDims} (h : logicalToDims? [h0, m0, k0] = some d) :
    d = { c := h0 * m0, h := 1, w := k0 } ∧ 0 < h0 ∧ 0 < m0 ∧ 0 < k0 := by
  have h1 : (if h0 > 0 && m0 > 0 && k0 > 0 then some { c := h0 * m0, h := 1, w := k0 } else none) = some d := by
    rcases h0 with _ | _ | _ <;> exact h
  obtain ⟨hp, hEq⟩ := option_ite_some_none h1
  obtain ⟨h1, h2, h3⟩ := band3 hp
  exact ⟨(Option.some.inj hEq).symm, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩

inductive LogicalToDimsCases (sh : List Nat) (d : TensorDims) : Prop where
  | d4 (c h0 w0 : Nat) (hSh : sh = [1, c, h0, w0]) (hD : d = { c := c, h := h0, w := w0 }) (hc : 0 < c) (hh : 0 < h0) (hw : 0 < w0)
  | d3 (h0 m0 k0 : Nat) (hSh : sh = [h0, m0, k0]) (hD : d = { c := h0 * m0, h := 1, w := k0 }) (hh : 0 < h0) (hm : 0 < m0) (hk : 0 < k0)
  | d2 (c : Nat) (hSh : sh = [1, c]) (hD : d = { c := c, h := 1, w := 1 }) (hc : 0 < c)

theorem logicalToDims_cases {sh : List Nat} {d : TensorDims}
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

inductive SameRankDimsCases (sh1 sh2 : List Nat) (d1 d2 : TensorDims) : Prop where
  | d4 (c1 h1 w1 c2 h2 w2 : Nat)
      (hSh1 : sh1 = [1, c1, h1, w1]) (hSh2 : sh2 = [1, c2, h2, w2])
      (hD1 : d1 = { c := c1, h := h1, w := w1 }) (hD2 : d2 = { c := c2, h := h2, w := w2 })
  | d3 (h1 m1 k1 h2 m2 k2 : Nat)
      (hSh1 : sh1 = [h1, m1, k1]) (hSh2 : sh2 = [h2, m2, k2])
      (hD1 : d1 = { c := h1 * m1, h := 1, w := k1 }) (hD2 : d2 = { c := h2 * m2, h := 1, w := k2 })
      (hh1 : 0 < h1) (hm1 : 0 < m1) (hk1 : 0 < k1) (hm2 : 0 < m2)
  | d2 (c1 c2 : Nat) (hSh1 : sh1 = [1, c1]) (hSh2 : sh2 = [1, c2])
      (hD1 : d1 = { c := c1, h := 1, w := 1 }) (hD2 : d2 = { c := c2, h := 1, w := 1 })

theorem sameRankDims_cases {sh1 sh2 : List Nat} {d1 d2 : TensorDims}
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

theorem logicalToDims_of_len4 {sh : List Nat} {d : TensorDims}
    (hLen : sh.length = 4) (hLog : logicalToDims? sh = some d) : sh = [1, d.c, d.h, d.w] := by
  rcases logicalToDims_cases hLog with ⟨c, h0, w0, rfl, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _, _⟩ | ⟨_, rfl, _, _⟩ <;> try cases hLen
  rfl

theorem parseDims4D?_of_len4 {sh : Array Nat} {d : TensorDims}
    (hLen : sh.toList.length = 4) (hLog : logicalToDims? sh.toList = some d) : parseDims4D? sh = some d := by
  have h4 := logicalToDims_of_len4 hLen hLog
  have hLog4 : logicalToDims? [1, d.c, d.h, d.w] = some d := h4 ▸ hLog
  unfold parseDims4D?; rw [h4]; exact hLog4

structure FreshGuard {α : Type}
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState) (outId : ValueId) (x : Option α) (res : α) : Prop where
  freshS : lookupLogicalShape sEnv outId = none
  freshC : lookupCoreConst constEnv outId = none
  freshQ : lookupCoreQuant mat.qEnv outId = none
  cont : x = some res

theorem fresh_guard_some {α : Type}
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState) (outId : ValueId) {x : Option α} {res : α}
    (h : (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none else x) = some res) :
    FreshGuard sEnv constEnv mat outId x res := by
  obtain ⟨hf, hx⟩ := option_ite_none_some h
  exact ⟨eq_none_of_isSome_false (bor_l (bor_l hf)),
    eq_none_of_isSome_false (bor_r (bor_l hf)),
    eq_none_of_isSome_false (bor_r hf), hx⟩

inductive ListLen2 {α : Type} (l : List α) : Prop where | mk (a b : α) (eq : l = [a, b])
inductive ListLen3 {α : Type} (l : List α) : Prop where | mk (a b c : α) (eq : l = [a, b, c])
inductive ListLen4 {α : Type} (l : List α) : Prop where | mk (a b c d : α) (eq : l = [a, b, c, d])
theorem list_len_2 {α : Type} {l : List α} (h : l.length = 2) : ListLen2 l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases h
  exact ⟨a, b, rfl⟩
theorem list_len_3 {α : Type} {l : List α} (h : l.length = 3) : ListLen3 l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> try cases h
  exact ⟨a, b, c, rfl⟩
theorem list_len_4 {α : Type} {l : List α} (h : l.length = 4) : ListLen4 l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases h
  exact ⟨a, b, c, d, rfl⟩

inductive Fp16Guard {α : Type} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState)
    (outId : ValueId) (outTy : TensorType) (f : TensorDims → Option α) (res : α) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (fp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (outLog : logicalToDims? outTy.shape.toList = some outDims)
      (outPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (cont : f outDims = some res)

theorem fp16_guard_some {α : Type} {allowLogical : Bool} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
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

inductive MatchSingleIn {α : Type} (sEnv : CoreShapeEnv) (ins : List ValueId)
    (f : ValueId → List Nat → TensorDims → Option α) (res : α) : Prop where
  | mk (inId : ValueId) (inLog : List Nat) (inDims : TensorDims) (insEq : ins = [inId])
      (inSh : lookupLogicalShape sEnv inId = some (inLog, inDims)) (cont : f inId inLog inDims = some res)

theorem match_single_in_some {α : Type} {sEnv : CoreShapeEnv} {ins : List ValueId}
    {f : ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (match ins with
          | [inId] => match lookupLogicalShape sEnv inId with | some (inLog, inDims) => f inId inLog inDims | none => none
          | _ => none) = some res) : MatchSingleIn sEnv ins f res := by
  rcases ins with _ | ⟨inId, _ | _⟩ <;> try cases h
  dsimp only at h
  cases hl : lookupLogicalShape sEnv inId with
  | none => rw [hl] at h; cases h
  | some p => rcases p with ⟨inLog, inDims⟩; rw [hl] at h; exact ⟨inId, inLog, inDims, rfl, hl, h⟩

inductive Fp16SingleIn {α : Type} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (mat : CoreMatState)
    (outId : ValueId) (outTy : TensorType) (ins : List ValueId)
    (f : TensorDims → ValueId → List Nat → TensorDims → Option α) (res : α) : Prop where
  | mk (freshS : lookupLogicalShape sEnv outId = none) (freshC : lookupCoreConst constEnv outId = none)
      (freshQ : lookupCoreQuant mat.qEnv outId = none) (fp16 : outTy.dtype = .fp16)
      (outDims : TensorDims) (inId : ValueId) (inLog : List Nat) (inDims : TensorDims)
      (outLog : logicalToDims? outTy.shape.toList = some outDims) (outPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
      (insEq : ins = [inId]) (inSh : lookupLogicalShape sEnv inId = some (inLog, inDims)) (cont : f outDims inId inLog inDims = some res)

theorem fp16_single_in_some {α : Type} {allowLogical : Bool} (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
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

theorem fp16_single_in_inputs {α : Type} {allowLogical : Bool} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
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

theorem lookupAll_singleton {α : Type} {env : Env α} {a : ValueId} {va : TensorVal α} {vs : List (TensorVal α)}
    (hlu : lookupAll env [a] = some vs) (ha : env a = some va) : vs = [va] := by
  simp only [lookupAll, ha, Option.some.injEq] at hlu; exact hlu.symm
theorem lookupAll_pair {α : Type} {env : Env α} {a b : ValueId} {va vb : TensorVal α} {vs : List (TensorVal α)}
    (hlu : lookupAll env [a, b] = some vs) (ha : env a = some va) (hb : env b = some vb) : vs = [va, vb] := by
  simp only [lookupAll, ha, hb, Option.some.injEq] at hlu; exact hlu.symm
theorem lookupAll_triple {α : Type} {env : Env α} {a b c : ValueId} {va vb vc : TensorVal α} {vs : List (TensorVal α)}
    (hlu : lookupAll env [a, b, c] = some vs) (ha : env a = some va) (hb : env b = some vb) (hc : env c = some vc) : vs = [va, vb, vc] := by
  simp only [lookupAll, ha, hb, hc, Option.some.injEq] at hlu; exact hlu.symm

theorem ceilDiv_sub_one_mul_lt {a b s : Nat} (hs : 0 < s) (hab : a < b) : (ceilDiv (b - a) s - 1) * s < b - a := by
  unfold ceilDiv; rw [beq_false_of_ne (Nat.ne_of_gt hs), ite_bf]
  have hbaPos : 0 < b - a := Nat.sub_pos_of_lt hab
  have h1 : s ≤ b - a + s - 1 := Nat.le_sub_of_add_le (Nat.add_comm s 1 ▸ Nat.add_le_add_right hbaPos s)
  have hPos : 1 ≤ (b - a + s - 1) / s := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.one_mul]; exact h1)
  refine Nat.lt_of_add_lt_add_right (n := s) ?_; rw [pred_mul_add hPos]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ s) (Nat.sub_lt (Nat.add_pos_left hbaPos s) Nat.zero_lt_one)

theorem slice_step_bound_lt {c0 c1 inC outC s : Nat} (hs : 1 ≤ s) (hc01 : c0 < c1) (hc1 : c1 ≤ inC)
    (hout : outC = ceilDiv (c1 - c0) s) : c0 + (outC - 1) * (if outC == 1 then 1 else s) < inC := by
  by_cases h1 : outC = 1
  · simp only [h1, beq_self_eq_true, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact Nat.lt_of_lt_of_le hc01 hc1
  · rw [beq_false_of_ne h1, ite_bf, hout]; exact nat_add_lt_of_lt_sub hc01 hc1 (ceilDiv_sub_one_mul_lt hs hc01)

theorem slice_elem_lt {c0 i outC step inC : Nat} (hi : i < outC) (hB : c0 + (outC - 1) * step < inC) : c0 + i * step < inC :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.le_sub_one_of_lt hi)) c0) hB

theorem slice_mul_step_eq {i outC s : Nat} (hi : i < outC) : i * s = i * (if outC == 1 then 1 else s) := by
  by_cases h1 : outC = 1
  · have hi0 : i = 0 := Nat.lt_one_iff.mp (h1 ▸ hi); rw [hi0, Nat.zero_mul, Nat.zero_mul]
  · rw [beq_false_of_ne h1]; rfl

theorem ceilDiv_one_eq {n : Nat} : ceilDiv n 1 = n := by
  unfold ceilDiv; simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one]

theorem bias_ofFn_eq {n : Nat} {tbVal : TensorVal UInt16} {bWords : Array UInt16}
    (htbSh : tbVal.shape = [n]) (hbSz : bWords.size = n)
    (htbData : ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000) :
    (Array.ofFn (n := n) fun i => if hi : i.val < shapeProd tbVal.shape then tbVal.data ⟨i.val, hi⟩ else 0x0000) = bWords := by
  apply Array.ext
  · rw [Array.size_ofFn, hbSz]
  · intro i hi1 hi2; rw [Array.size_ofFn] at hi1
    have hiSh : i < shapeProd tbVal.shape := by rw [htbSh, shapeProd_1d_eq]; exact hi1
    simp only [Array.getElem_ofFn, hiSh, ↓reduceDIte, htbData ⟨i, hiSh⟩, Array.getD, hi2]; rfl

theorem conv_pixel_eq {kh kw sh sw pt pl : Nat} {isDw : Bool}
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

theorem phaseConv_lane_lt {outC hx vy c py px : Nat}
    (hc : c < outC) (hpy : py < vy) (hpx : px < hx) :
    (c * vy + py) * hx + px < outC * (hx * vy) := by
  have h1 : c * vy + py < outC * vy :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpy _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right vy hc)
  have h2 : (c * vy + py) * hx + px < (outC * vy) * hx :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpx _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right hx h1)
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2

theorem phaseConv_pixel_eq {kh kw sh sw pt pl hx vy : Nat} {isDw edgePad : Bool}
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

theorem unliftFp16Env_eq_some_inv {qEnv : Env CoreQuantScalar} {v : ValueId} {t : TensorVal UInt16}
    (h : unliftFp16Env qEnv v = some t) : qEnv v = some (liftFp16Tensor t) := by
  unfold unliftFp16Env at h
  cases hq : qEnv v with
  | none => rw [hq] at h; cases h
  | some qv => rw [hq] at h; dsimp only [Option.bind] at h; exact congrArg some (liftFp16Tensor_of_unlift h)

-- Arm-abstracting pattern-match inversion helpers (prevent match_k explosion)

theorem match_slice_4d {α : Type}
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

theorem match_slice_3d {α : Type}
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

theorem match_slice_2d {α : Type}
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

theorem match_transpose_3d {α : Type}
    {f2 f4 : Option α} {f3 : Nat → Nat → Nat → Nat → Nat → Nat → Option α}
    {h0 r0 c0 hO rO cO : Nat} {res : α}
    (h : (match [h0, r0, c0], [hO, rO, cO] with
      | [1, _], [1, _] => f2
      | [h0, r0, c0], [hO, rO, cO] => f3 h0 r0 c0 hO rO cO
      | [1, _, _, _], [1, _, _, _] => f4
      | _, _ => none) = some res) :
    f3 h0 r0 c0 hO rO cO = some res := by
  rcases h0 with _ | _ | _ <;> exact h

theorem match_concat_3d {α : Type}
    {f4 : Option α} {f3 : Nat → Nat → Nat → Option α} {f2 : Nat → Option α}
    {a0 a1 a2 : Nat} {res : α}
    (h : (match [a0, a1, a2] with
      | [1, _, _, _] => f4
      | [hO, mO, kO] => f3 hO mO kO
      | [1, cO] => f2 cO
      | _ => none) = some res) :
    f3 a0 a1 a2 = some res := by
  rcases a0 with _ | _ | _ <;> exact h


end Vane.Proofs
