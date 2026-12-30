module

import Vane.Spec.VaneMachine
import ProofLib.Core.Dfrac

/-!
# Vane Separation-Logic Resource Algebra (`Vane.Proofs.Elf.Core.VaneSep.RA`)

Iris-free discrete resource algebra (`DfracExt`, `ByteCell`, `VaneRes`) over `Arm64.Memory`
and exclusive `VaneDeviceState`, plus pure `BitVec 64` offset lemmas (zero `bv_addr`).
-/

namespace Vane.Proofs.Elf.Core.VaneSep

open AsmCore
open Arm64
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Spec.Drivers.AneH17
open AtomSep

-- ============================================================================
-- 1. Pure BitVec 64 Offset Lemmas (Zero `bv_addr`)
-- ============================================================================

private theorem bv64_sub_add_eq_sub_sub (a b c : BitVec 64) :
    a - (b + c) = (a - b) - c := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
      ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg]

private theorem bv64_add_one_add_ofNat (a : BitVec 64) (i : Nat) :
    a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm]

private theorem bv64_add_ofNat_sub_self (a dst : BitVec 64) :
    dst + BitVec.ofNat 64 (a - dst).toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem bv64_sub_add_ofNat_toNat (a addr : BitVec 64) (n : Nat)
    (hn : n ≤ 2 ^ 64) :
    (a - (addr + BitVec.ofNat 64 n)).toNat =
      if (a - addr).toNat ≥ n then (a - addr).toNat - n
      else (a - addr).toNat + (2 ^ 64 - n) := by
  rw [bv64_sub_add_eq_sub_sub]
  have hlt : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
  by_cases h0 : n = 2 ^ 64
  · subst h0
    have hzero : BitVec.ofNat 64 (2 ^ 64) = 0#64 := rfl
    rw [hzero, BitVec.sub_zero, Nat.sub_self, Nat.add_zero]
    split <;> omega
  · have hnLt : n < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]
    split <;> omega

-- ============================================================================
-- 2. Extended Fractional Permissions (`DfracExt`) & Byte Cells (`ByteCell`)
-- ============================================================================

private theorem qp_add_val (a b : Qp) : (a + b).val = a.val + b.val := rfl

private theorem qp_full_val : Qp.full.val = (1 : Rat) := rfl

/-- Extended fractional permission supporting `own q`, persistent `discarded needRead`
    (`needRead = true` for `IpmLogic.ptsTo _ .discarded` requiring `canRead`; `needRead = false`
    for pure `read8` observations without permission checks), and `both q needRead`. -/
private inductive DfracExt where
  | own (q : Qp)
  | discarded (needRead : Bool)
  | both (q : Qp) (needRead : Bool)
  deriving DecidableEq

private def DfracExt.ofDfrac : Dfrac → DfracExt
  | .own q => .own q
  | .discarded => .discarded true

private def DfracExt.op : DfracExt → DfracExt → DfracExt
  | .own q1, .own q2 => .own (q1 + q2)
  | .own q, .discarded r => .both q r
  | .discarded r, .own q => .both q r
  | .discarded r1, .discarded r2 => .discarded (r1 || r2)
  | .both q1 r1, .own q2 => .both (q1 + q2) r1
  | .own q1, .both q2 r2 => .both (q1 + q2) r2
  | .both q r1, .discarded r2 => .both q (r1 || r2)
  | .discarded r1, .both q r2 => .both q (r1 || r2)
  | .both q1 r1, .both q2 r2 => .both (q1 + q2) (r1 || r2)

private def DfracExt.valid : DfracExt → Prop
  | .own q => q.val ≤ 1
  | .discarded _ => True
  | .both q _ => q.val < 1

private theorem DfracExt.op_assoc (a b c : DfracExt) :
    (a.op b).op c = a.op (b.op c) := by
  cases a <;> cases b <;> cases c <;>
    simp only [DfracExt.op, Qp.add_assoc, Bool.or_assoc]

private theorem DfracExt.op_comm (a b : DfracExt) : a.op b = b.op a := by
  cases a <;> cases b <;>
    simp only [DfracExt.op, Qp.add_comm, Bool.or_comm]

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h1 (Rat.le_trans (Rat.le_of_lt h2) hca)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca)

private theorem rat_le_of_add_le {a b c : Rat} (hb : 0 < b) (h : a + b ≤ c) : a ≤ c := by
  have h1 : a < a + b := by simpa [Rat.add_zero] using (Rat.add_lt_add_left (c := a)).mpr hb
  exact Rat.le_trans (Rat.le_of_lt h1) h

private theorem rat_lt_of_add_le {a b c : Rat} (hb : 0 < b) (h : a + b ≤ c) : a < c := by
  have h1 : a < a + b := by simpa [Rat.add_zero] using (Rat.add_lt_add_left (c := a)).mpr hb
  exact rat_lt_of_lt_of_le h1 h

private theorem rat_lt_of_add_lt {a b c : Rat} (hb : 0 < b) (h : a + b < c) : a < c := by
  have h1 : a < a + b := by simpa [Rat.add_zero] using (Rat.add_lt_add_left (c := a)).mpr hb
  exact rat_lt_trans h1 h

private theorem rat_not_one_add_le_one {b : Rat} (hb : 0 < b) (h : (1 : Rat) + b ≤ 1) : False := by
  have h1 : (1 : Rat) < 1 + b := by simpa [Rat.add_zero] using (Rat.add_lt_add_left (c := (1 : Rat))).mpr hb
  exact Rat.not_le.mpr h1 h

private theorem DfracExt.valid_op_l (a b : DfracExt) (h : (a.op b).valid) : a.valid := by
  cases a with
  | discarded _ => trivial
  | own q1 =>
    cases b with
    | own q2 =>
      simp only [DfracExt.op, DfracExt.valid, qp_add_val] at h ⊢
      exact rat_le_of_add_le q2.pos h
    | discarded _ =>
      simp only [DfracExt.op, DfracExt.valid] at h ⊢
      exact Rat.le_of_lt h
    | both q2 _ =>
      simp only [DfracExt.op, DfracExt.valid, qp_add_val] at h ⊢
      exact Rat.le_of_lt (rat_lt_of_add_lt q2.pos h)
  | both q1 _ =>
    cases b with
    | own q2 =>
      simp only [DfracExt.op, DfracExt.valid, qp_add_val] at h ⊢
      exact rat_lt_of_add_lt q2.pos h
    | discarded _ => exact h
    | both q2 _ =>
      simp only [DfracExt.op, DfracExt.valid, qp_add_val] at h ⊢
      exact rat_lt_of_add_lt q2.pos h

private inductive ByteCell where
  | empty
  | init (d : DfracExt) (b : BitVec 8)
  | uninit
  | invalid
  deriving DecidableEq

private def ByteCell.op : ByteCell → ByteCell → ByteCell
  | .empty, y => y
  | x, .empty => x
  | .init d1 b1, .init d2 b2 => if b1 = b2 then .init (d1.op d2) b1 else .invalid
  | _, _ => .invalid

private def ByteCell.valid : ByteCell → Prop
  | .empty => True
  | .init d _ => d.valid
  | .uninit => True
  | .invalid => False

private def ByteCell.core : ByteCell → ByteCell
  | .init (.discarded r) b => .init (.discarded r) b
  | .init (.both _ r) b => .init (.discarded r) b
  | _ => .empty

private theorem ByteCell.op_assoc (a b c : ByteCell) :
    (a.op b).op c = a.op (b.op c) := by
  cases a with
  | empty => cases b <;> cases c <;> rfl
  | uninit =>
    cases b with
    | empty => cases c <;> rfl
    | init d2 b2 =>
      cases c with
      | init d3 b3 => by_cases h : b2 = b3 <;> simp [ByteCell.op, h]
      | _ => rfl
    | _ => cases c <;> rfl
  | invalid =>
    cases b with
    | empty => cases c <;> rfl
    | init d2 b2 =>
      cases c with
      | init d3 b3 => by_cases h : b2 = b3 <;> simp [ByteCell.op, h]
      | _ => rfl
    | _ => cases c <;> rfl
  | init d1 b1 =>
    cases b with
    | empty => cases c <;> rfl
    | uninit => cases c <;> rfl
    | invalid => cases c <;> rfl
    | init d2 b2 =>
      cases c with
      | empty => by_cases h : b1 = b2 <;> simp [ByteCell.op, h]
      | uninit => by_cases h : b1 = b2 <;> simp [ByteCell.op, h]
      | invalid => by_cases h : b1 = b2 <;> simp [ByteCell.op, h]
      | init d3 b3 =>
        simp only [ByteCell.op]
        by_cases h12 : b1 = b2
        · subst h12
          by_cases h13 : b1 = b3
          · subst h13; simp [DfracExt.op_assoc]
          · simp [h13]
        · by_cases h23 : b2 = b3
          · subst h23; simp [h12]
          · simp [h12, h23]

private theorem ByteCell.op_comm (a b : ByteCell) : a.op b = b.op a := by
  cases a <;> cases b <;> simp only [ByteCell.op]
  case init.init d1 b1 d2 b2 =>
    by_cases h : b1 = b2
    · subst h; simp [DfracExt.op_comm]
    · have h' : b2 ≠ b1 := fun e => h e.symm
      simp [h, h']

private theorem ByteCell.op_empty_l (a : ByteCell) : ByteCell.empty.op a = a := by
  cases a <;> rfl

private theorem ByteCell.core_op (a : ByteCell) : a.core.op a = a := by
  cases a with
  | empty => rfl
  | uninit => rfl
  | invalid => rfl
  | init d b => cases d <;> simp [ByteCell.core, ByteCell.op, DfracExt.op]

private theorem ByteCell.core_idemp (a : ByteCell) : a.core.core = a.core := by
  cases a with
  | init d b => cases d <;> rfl
  | _ => rfl

private theorem ByteCell.valid_op_l (a b : ByteCell) (h : (a.op b).valid) : a.valid := by
  cases a with
  | empty => trivial
  | uninit => trivial
  | invalid => cases b <;> exact h
  | init d1 b1 =>
    cases b with
    | empty => exact h
    | init d2 b2 =>
      simp only [ByteCell.op] at h
      split at h
      · exact DfracExt.valid_op_l d1 d2 h
      · exact False.elim h
    | uninit => exact False.elim h
    | invalid => exact False.elim h

private theorem ByteCell.core_hom_valid (a b : ByteCell) (h : (a.op b).valid) :
    (a.op b).core = a.core.op b.core := by
  cases a with
  | empty => simp [ByteCell.op, ByteCell.core]
  | uninit => cases b <;> first | rfl | exact False.elim h
  | invalid => cases b <;> exact False.elim h
  | init d1 b1 =>
    cases b with
    | empty => cases d1 <;> rfl
    | uninit => exact False.elim h
    | invalid => exact False.elim h
    | init d2 b2 =>
      simp only [ByteCell.op] at h ⊢
      split at h
      · rename_i heq; subst heq
        cases d1 <;> cases d2 <;> simp [DfracExt.op, ByteCell.core]
      · exact False.elim h

private theorem ByteCell.core_sub_idemp (a b : ByteCell) (h : (a.op b).valid)
    (hc : (a.op b).core = a.op b) : a.core = a ∧ b.core = b := by
  cases a with
  | empty =>
    simp only [ByteCell.op_empty_l] at hc
    exact ⟨rfl, hc⟩
  | uninit =>
    cases b with
    | empty => simp [ByteCell.op, ByteCell.core] at hc
    | _ => exact False.elim h
  | invalid => cases b <;> exact False.elim h
  | init d1 b1 =>
    cases b with
    | empty =>
      simp only [ByteCell.op] at hc
      exact ⟨hc, rfl⟩
    | uninit => exact False.elim h
    | invalid => exact False.elim h
    | init d2 b2 =>
      simp only [ByteCell.op] at h hc
      split at h
      · rename_i heq; subst heq
        simp only [↓reduceIte] at hc
        cases d1 <;> cases d2 <;> simp [DfracExt.op, ByteCell.core] at hc ⊢
      · exact False.elim h

private theorem ByteCell.valid_core (a : ByteCell) (h : a.valid) : a.core.valid := by
  have h1 : (a.core.op a).valid := by rw [ByteCell.core_op]; exact h
  exact ByteCell.valid_op_l a.core a h1

-- ============================================================================
-- 3. `VaneRes` Product RA & Concrete Satisfaction (`cellSatisfiesMem`)
-- ============================================================================

private def devExclOp : Option (Option VaneDeviceState) → Option (Option VaneDeviceState) →
    Option (Option VaneDeviceState)
  | none, y => y
  | x, none => x
  | some _, some _ => some none

private structure VaneRes where
  mem : BitVec 64 → ByteCell
  dev : Option (Option VaneDeviceState)

private theorem VaneRes.ext {a b : VaneRes} (hm : a.mem = b.mem) (hd : a.dev = b.dev) : a = b := by
  cases a; cases b; cases hm; cases hd; rfl

private def VaneRes.unit : VaneRes := ⟨fun _ => .empty, none⟩

private def VaneRes.op (a b : VaneRes) : VaneRes :=
  ⟨fun addr => (a.mem addr).op (b.mem addr), devExclOp a.dev b.dev⟩

private def VaneRes.valid (r : VaneRes) : Prop :=
  (∀ addr, (r.mem addr).valid) ∧ r.dev ≠ some none

private def VaneRes.core (r : VaneRes) : VaneRes :=
  ⟨fun addr => (r.mem addr).core, none⟩

private theorem VaneRes.op_assoc (a b c : VaneRes) : (a.op b).op c = a.op (b.op c) := by
  cases a; cases b; cases c
  apply VaneRes.ext
  · funext addr; exact ByteCell.op_assoc _ _ _
  · rename_i da _ db _ dc; cases da <;> cases db <;> cases dc <;> rfl

private theorem VaneRes.op_comm (a b : VaneRes) : a.op b = b.op a := by
  cases a; cases b
  apply VaneRes.ext
  · funext addr; exact ByteCell.op_comm _ _
  · rename_i da _ db; cases da <;> cases db <;> rfl

private theorem VaneRes.op_unit_l (a : VaneRes) : VaneRes.unit.op a = a := by
  cases a
  apply VaneRes.ext
  · funext addr; exact ByteCell.op_empty_l _
  · rename_i da; cases da <;> rfl

private theorem VaneRes.op_unit_r (a : VaneRes) : a.op VaneRes.unit = a := by
  rw [VaneRes.op_comm, VaneRes.op_unit_l]

private theorem VaneRes.op_ac_swap (a b c : VaneRes) :
    (a.op b).op c = b.op (a.op c) := by
  rw [VaneRes.op_comm a b, VaneRes.op_assoc]

private theorem VaneRes.unit_valid : VaneRes.unit.valid :=
  ⟨fun _ => trivial, by intro h; cases h⟩

private theorem VaneRes.valid_op_l {a b : VaneRes} (h : (a.op b).valid) : a.valid := by
  refine ⟨fun addr => ByteCell.valid_op_l _ _ (h.1 addr), ?_⟩
  cases a with | mk ma da =>
  cases b with | mk mb db =>
  cases da with
  | none => intro h'; cases h'
  | some oa =>
    cases oa with
    | none =>
      have hd := h.2
      simp only [VaneRes.op] at hd
      cases db <;> exact absurd rfl hd
    | some _ => intro h'; cases h'

private theorem VaneRes.valid_op_r {a b : VaneRes} (h : (a.op b).valid) : b.valid :=
  VaneRes.valid_op_l (VaneRes.op_comm a b ▸ h)

private theorem VaneRes.core_op (a : VaneRes) : a.core.op a = a := by
  cases a
  apply VaneRes.ext
  · funext addr; exact ByteCell.core_op _
  · rename_i da; cases da <;> rfl

private theorem VaneRes.core_idemp (a : VaneRes) : a.core.core = a.core := by
  apply VaneRes.ext
  · funext addr; exact ByteCell.core_idemp _
  · rfl

private theorem VaneRes.valid_core {a : VaneRes} (h : a.valid) : a.core.valid :=
  ⟨fun addr => ByteCell.valid_core _ (h.1 addr), by intro h'; cases h'⟩

private theorem VaneRes.core_hom_valid {a b : VaneRes} (h : (a.op b).valid) :
    (a.op b).core = a.core.op b.core := by
  apply VaneRes.ext
  · funext addr; exact ByteCell.core_hom_valid _ _ (h.1 addr)
  · rfl

private theorem VaneRes.core_sub_idemp {a b : VaneRes} (h : (a.op b).valid)
    (hc : (a.op b).core = a.op b) : a.core = a ∧ b.core = b := by
  have hm : ∀ addr, (a.mem addr).core = a.mem addr ∧ (b.mem addr).core = b.mem addr := fun addr =>
    ByteCell.core_sub_idemp _ _ (h.1 addr) (congrFun (congrArg VaneRes.mem hc) addr)
  have hdev : devExclOp a.dev b.dev = none := (congrArg VaneRes.dev hc).symm
  have haDev : a.dev = none := by
    cases ha : a.dev <;> cases hb : b.dev <;> simp [devExclOp, ha, hb] at hdev ⊢
  have hbDev : b.dev = none := by
    cases ha : a.dev <;> cases hb : b.dev <;> simp [devExclOp, ha, hb] at hdev ⊢
  exact ⟨VaneRes.ext (funext fun addr => (hm addr).1) haDev.symm,
         VaneRes.ext (funext fun addr => (hm addr).2) hbDev.symm⟩

private def mkPtsToRes (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : VaneRes :=
  ⟨fun a =>
    let off := (a - addr).toNat
    if h : off < bs.length then .init (DfracExt.ofDfrac dq) (bs[off]'h) else .empty,
   none⟩

private def mkPtsToUninitRes (addr : BitVec 64) (n : Nat) : VaneRes :=
  ⟨fun a =>
    let off := (a - addr).toNat
    if off < n then .uninit else .empty,
   none⟩

private def mkObsOutsideRes (dst : BitVec 64) (n : Nat) (m0 : Arm64.Memory) : VaneRes :=
  ⟨fun a =>
    if (a - dst).toNat < n then .empty else .init (.discarded false) (m0.read8 a),
   none⟩

private def mkObsBytesRes (addr : BitVec 64) (bs : List (BitVec 8)) : VaneRes :=
  ⟨fun a =>
    let off := (a - addr).toNat
    if h : off < bs.length then .init (.discarded false) (bs[off]'h) else .empty,
   none⟩

private theorem mkObsBytesRes_nil (addr : BitVec 64) :
    mkObsBytesRes addr [] = VaneRes.unit := by
  apply VaneRes.ext
  · funext a; simp [mkObsBytesRes, VaneRes.unit]
  · rfl

private theorem mkObsBytesRes_append (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    mkObsBytesRes addr (bs1 ++ bs2) =
      (mkObsBytesRes addr bs1).op (mkObsBytesRes (addr + BitVec.ofNat 64 bs1.length) bs2) := by
  apply VaneRes.ext
  · funext a
    simp only [VaneRes.op, mkObsBytesRes, List.length_append]
    rw [bv64_sub_add_ofNat_toNat a addr bs1.length (by omega)]
    by_cases h1 : (a - addr).toNat < bs1.length
    · have hge : ¬ ((a - addr).toNat ≥ bs1.length) := by omega
      have h2 : ¬ ((a - addr).toNat + (2 ^ 64 - bs1.length) < bs2.length) := by omega
      have h12 : (a - addr).toNat < bs1.length + bs2.length := by omega
      simp only [h12, ↓reduceDIte, h1, hge, ↓reduceIte, h2, ByteCell.op]
      congr 1
      exact List.getElem_append_left h1
    · have hge : (a - addr).toNat ≥ bs1.length := by omega
      simp only [h1, ↓reduceDIte, hge, ↓reduceIte, ByteCell.op]
      by_cases h2 : (a - addr).toNat - bs1.length < bs2.length
      · have h12 : (a - addr).toNat < bs1.length + bs2.length := by omega
        simp only [h12, ↓reduceDIte, h2]
        congr 1
        exact List.getElem_append_right hge
      · have h12 : ¬ ((a - addr).toNat < bs1.length + bs2.length) := by omega
        simp only [h12, ↓reduceDIte, h2]
  · rfl

private theorem mkPtsToRes_nil (addr : BitVec 64) (dq : Dfrac) :
    mkPtsToRes addr dq [] = VaneRes.unit := by
  apply VaneRes.ext
  · funext a; simp [mkPtsToRes, VaneRes.unit]
  · rfl

private theorem mkPtsToUninitRes_zero (addr : BitVec 64) :
    mkPtsToUninitRes addr 0 = VaneRes.unit := by
  apply VaneRes.ext
  · funext a; simp [mkPtsToUninitRes, VaneRes.unit]
  · rfl

private theorem mkPtsToRes_append (addr : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    mkPtsToRes addr dq (bs1 ++ bs2) =
      (mkPtsToRes addr dq bs1).op (mkPtsToRes (addr + BitVec.ofNat 64 bs1.length) dq bs2) := by
  apply VaneRes.ext
  · funext a
    simp only [VaneRes.op, mkPtsToRes, List.length_append]
    rw [bv64_sub_add_ofNat_toNat a addr bs1.length (by omega)]
    by_cases h1 : (a - addr).toNat < bs1.length
    · have hge : ¬ ((a - addr).toNat ≥ bs1.length) := by omega
      have h2 : ¬ ((a - addr).toNat + (2 ^ 64 - bs1.length) < bs2.length) := by omega
      have h12 : (a - addr).toNat < bs1.length + bs2.length := by omega
      simp only [h12, ↓reduceDIte, h1, hge, ↓reduceIte, h2, ByteCell.op]
      congr 1
      exact List.getElem_append_left h1
    · have hge : (a - addr).toNat ≥ bs1.length := by omega
      simp only [h1, ↓reduceDIte, hge, ↓reduceIte, ByteCell.op]
      by_cases h2 : (a - addr).toNat - bs1.length < bs2.length
      · have h12 : (a - addr).toNat < bs1.length + bs2.length := by omega
        simp only [h12, ↓reduceDIte, h2]
        congr 1
        exact List.getElem_append_right hge
      · have h12 : ¬ ((a - addr).toNat < bs1.length + bs2.length) := by omega
        simp only [h12, ↓reduceDIte, h2]
  · rfl

private theorem mkPtsToUninitRes_add (addr : BitVec 64) (n m : Nat)
    (hlen : n + m ≤ 2 ^ 64) :
    mkPtsToUninitRes addr (n + m) =
      (mkPtsToUninitRes addr n).op (mkPtsToUninitRes (addr + BitVec.ofNat 64 n) m) := by
  apply VaneRes.ext
  · funext a
    simp only [VaneRes.op, mkPtsToUninitRes]
    rw [bv64_sub_add_ofNat_toNat a addr n (by omega)]
    by_cases h1 : (a - addr).toNat < n
    · have hge : ¬ ((a - addr).toNat ≥ n) := by omega
      have h2 : ¬ ((a - addr).toNat + (2 ^ 64 - n) < m) := by omega
      have h12 : (a - addr).toNat < n + m := by omega
      simp only [h12, ↓reduceIte, h1, hge, h2, ByteCell.op]
    · have hge : (a - addr).toNat ≥ n := by omega
      simp only [h1, ↓reduceIte, hge, ByteCell.op]
      by_cases h2 : (a - addr).toNat - n < m
      · have h12 : (a - addr).toNat < n + m := by omega
        simp only [h12, ↓reduceIte, h2]
      · have h12 : ¬ ((a - addr).toNat < n + m) := by omega
        simp only [h12, ↓reduceIte, h2]
  · rfl

private theorem mkPtsToRes_discarded_core (addr : BitVec 64) (bs : List (BitVec 8)) :
    (mkPtsToRes addr .discarded bs).core = mkPtsToRes addr .discarded bs := by
  apply VaneRes.ext
  · funext a
    simp only [VaneRes.core, mkPtsToRes, DfracExt.ofDfrac]
    split <;> rfl
  · rfl

private def cellSatisfiesMem (c : ByteCell) (m : Arm64.Memory) (a : BitVec 64) : Prop :=
  match c with
  | .empty => True
  | .init (.own _) b => m.read8 a = b ∧ m.canRead a 1 = true ∧ m.canWrite a 1 = true
  | .init (.discarded r) b => m.read8 a = b ∧ (r = true → m.canRead a 1 = true)
  | .init (.both _ _) b => m.read8 a = b ∧ m.canRead a 1 = true ∧ m.canWrite a 1 = true
  | .uninit => m.canWrite a 1 = true
  | .invalid => False

private def resSatisfiesState (r : VaneRes) (s : VaneState) : Prop :=
  r.valid ∧
  (∀ a : BitVec 64, cellSatisfiesMem (r.mem a) s.cpu.mem a) ∧
  (∀ d : VaneDeviceState, r.dev = some (some d) → s.dev = d)

private theorem cellSatisfiesMem_op_l {c1 c2 : ByteCell} {m : Arm64.Memory} {a : BitVec 64}
    (h : cellSatisfiesMem (c1.op c2) m a) : cellSatisfiesMem c1 m a := by
  cases c1 with
  | empty => trivial
  | invalid => cases c2 <;> exact h
  | uninit =>
    cases c2 with
    | empty => exact h
    | _ => exact False.elim h
  | init d1 b1 =>
    cases c2 with
    | empty => exact h
    | uninit => exact False.elim h
    | invalid => exact False.elim h
    | init d2 b2 =>
      simp only [ByteCell.op] at h
      split at h
      · cases d1 with
        | own _ =>
          cases d2 <;> simp only [DfracExt.op, cellSatisfiesMem] at h ⊢ <;> exact h
        | both _ _ =>
          cases d2 <;> simp only [DfracExt.op, cellSatisfiesMem] at h ⊢ <;> exact h
        | discarded r1 =>
          cases d2 with
          | own _ =>
            simp only [DfracExt.op, cellSatisfiesMem] at h ⊢
            exact ⟨h.1, fun _ => h.2.1⟩
          | both _ _ =>
            simp only [DfracExt.op, cellSatisfiesMem] at h ⊢
            exact ⟨h.1, fun _ => h.2.1⟩
          | discarded r2 =>
            simp only [DfracExt.op, cellSatisfiesMem] at h ⊢
            exact ⟨h.1, fun hr1 => h.2 (by simp [hr1])⟩
      · exact False.elim h

end Vane.Proofs.Elf.Core.VaneSep
