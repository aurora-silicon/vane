module

import all Vane.Proofs.Elf.Core.VaneSep.RA
import ProofLib.IPM.Core
import ProofLib.Sep.Tree

/-!
# Vane Separation-Logic Carrier & `IpmLogic` / `SepAlgebra` (`Vane.Proofs.Elf.Core.VaneSep.Model`)

Defines `VaneSepProp`, `instIpmLogicVaneSepProp`, `rawPtsTo`, `rawUninit`, `obsOutside`, `devOwn`,
the adequacy relation `VaneSepProp.holds`, seals `VaneSepProp.Entails` (`@[irreducible]`), and
registers `vaneSepAlgebra` via `registerSepOps` (`sep_frame` / `sep_perm`).
-/

namespace Vane.Proofs.Elf.Core.VaneSep

open AsmCore
open Arm64
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Spec.Drivers.AneH17
open AtomSep
open AtomSep.IPM

-- ============================================================================
-- 1. `VaneSepProp` Carrier & Primitives
-- ============================================================================

private structure VaneSepProp where
  pred : VaneRes → Prop
  valid : ∀ r, pred r → r.valid
  mono : ∀ r f, pred r → (r.op f).valid → pred (r.op f)

private theorem VaneSepProp.ext {P Q : VaneSepProp} (h : ∀ r, P.pred r ↔ Q.pred r) : P = Q := by
  cases P; cases Q; congr; funext r; exact propext (h r)

private def VaneSepProp.Entails (P Q : VaneSepProp) : Prop :=
  ∀ r, P.pred r → Q.pred r

private def VaneSepProp.emp : VaneSepProp where
  pred r := r.valid
  valid _ h := h
  mono _ _ _ h := h

private def VaneSepProp.pure (φ : Prop) : VaneSepProp where
  pred r := r.valid ∧ φ
  valid _ h := h.1
  mono _ _ h hv := ⟨hv, h.2⟩

private def VaneSepProp.sepConj (P Q : VaneSepProp) : VaneSepProp where
  pred r := r.valid ∧ ∃ r1 r2, r = r1.op r2 ∧ P.pred r1 ∧ Q.pred r2
  valid _ h := h.1
  mono r f h hv := by
    rcases h with ⟨_, r1, r2, rfl, hp, hq⟩
    refine ⟨hv, r1, r2.op f, VaneRes.op_assoc r1 r2 f, hp, Q.mono r2 f hq ?_⟩
    rw [VaneRes.op_assoc] at hv
    exact VaneRes.valid_op_r hv

private def VaneSepProp.sepImp (P Q : VaneSepProp) : VaneSepProp where
  pred r := r.valid ∧ ∀ r1, (r.op r1).valid → P.pred r1 → Q.pred (r.op r1)
  valid _ h := h.1
  mono r f h hv := by
    refine ⟨hv, fun r1 hv1 hp1 => ?_⟩
    rw [VaneRes.op_assoc] at hv1 ⊢
    have hp' : P.pred (f.op r1) := by
      have h1 := P.mono r1 f hp1 (by rw [VaneRes.op_comm]; exact VaneRes.valid_op_r hv1)
      rwa [VaneRes.op_comm] at h1
    exact h.2 (f.op r1) hv1 hp'

private def VaneSepProp.sepAnd (P Q : VaneSepProp) : VaneSepProp where
  pred r := P.pred r ∧ Q.pred r
  valid r h := P.valid r h.1
  mono r f h hv := ⟨P.mono r f h.1 hv, Q.mono r f h.2 hv⟩

private def VaneSepProp.sepOr (P Q : VaneSepProp) : VaneSepProp where
  pred r := P.pred r ∨ Q.pred r
  valid r h := h.elim (P.valid r) (Q.valid r)
  mono r f h hv := h.elim (fun h1 => Or.inl (P.mono r f h1 hv)) (fun h2 => Or.inr (Q.mono r f h2 hv))

private def VaneSepProp.pers (P : VaneSepProp) : VaneSepProp where
  pred r := r.valid ∧ P.pred r.core
  valid _ h := h.1
  mono r f h hv := by
    refine ⟨hv, ?_⟩
    rw [VaneRes.core_hom_valid hv]
    exact P.mono r.core f.core h.2 (VaneRes.core_hom_valid hv ▸ VaneRes.valid_core hv)

private def VaneSepProp.bupd (P : VaneSepProp) : VaneSepProp where
  pred r := r.valid ∧ ∀ f, (r.op f).valid → ∃ r', (r'.op f).valid ∧ P.pred r'
  valid _ h := h.1
  mono r f h hv := by
    refine ⟨hv, fun f2 hv2 => ?_⟩
    rw [VaneRes.op_assoc] at hv2
    rcases h.2 (f.op f2) hv2 with ⟨r', hv', hp'⟩
    refine ⟨r'.op f, ?_, P.mono r' f hp' (VaneRes.valid_op_l (VaneRes.op_assoc r' f f2 ▸ hv'))⟩
    rwa [VaneRes.op_assoc]

private def VaneSepProp.sepExistsT {α : Type} (Φ : α → VaneSepProp) : VaneSepProp where
  pred r := ∃ x, (Φ x).pred r
  valid r := fun ⟨x, hx⟩ => (Φ x).valid r hx
  mono r f := fun ⟨x, hx⟩ hv => ⟨x, (Φ x).mono r f hx hv⟩

private def VaneSepProp.sepForallT {α : Type} (Φ : α → VaneSepProp) : VaneSepProp where
  pred r := r.valid ∧ ∀ x, (Φ x).pred r
  valid _ h := h.1
  mono r f h hv := ⟨hv, fun x => (Φ x).mono r f (h.2 x) hv⟩

private def VaneSepProp.Persistent (P : VaneSepProp) : Prop :=
  ∀ r, P.pred r → P.pred r.core

/-- User-VA-bounded byte-slice ownership (`IpmLogic.ptsTo`). -/
private def VaneSepProp.ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : VaneSepProp where
  pred r := r.valid ∧ bs.length ≤ 2 ^ 64 ∧ (bs ≠ [] → addr.toNat + bs.length ≤ USER_VA_LIMIT) ∧
    ∃ f, r = (mkPtsToRes addr dq bs).op f
  valid _ h := h.1
  mono r g h hv := by
    rcases h with ⟨_, hlen, hva, f, rfl⟩
    exact ⟨hv, hlen, hva, f.op g, VaneRes.op_assoc _ _ _⟩

/-- User-VA-bounded uninitialized writable byte-slice ownership (`IpmLogic.ptsToUninit`). -/
private def VaneSepProp.ptsToUninit (addr : BitVec 64) (n : Nat) : VaneSepProp where
  pred r := r.valid ∧ n ≤ 2 ^ 64 ∧ (0 < n → addr.toNat + n ≤ USER_VA_LIMIT) ∧
    ∃ f, r = (mkPtsToUninitRes addr n).op f
  valid _ h := h.1
  mono r g h hv := by
    rcases h with ⟨_, hlen, hva, f, rfl⟩
    exact ⟨hv, hlen, hva, f.op g, VaneRes.op_assoc _ _ _⟩

/-- Raw 64-bit byte-slice ownership (no `USER_VA_LIMIT` bound; for universal leaf specs). -/
private def rawPtsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : VaneSepProp where
  pred r := r.valid ∧ bs.length ≤ 2 ^ 64 ∧ ∃ f, r = (mkPtsToRes addr dq bs).op f
  valid _ h := h.1
  mono r g h hv := by
    rcases h with ⟨_, hlen, f, rfl⟩
    exact ⟨hv, hlen, f.op g, VaneRes.op_assoc _ _ _⟩

/-- Raw 64-bit uninitialized writable byte-slice ownership (no `USER_VA_LIMIT` bound). -/
private def rawUninit (addr : BitVec 64) (n : Nat) : VaneSepProp where
  pred r := r.valid ∧ n ≤ 2 ^ 64 ∧ ∃ f, r = (mkPtsToUninitRes addr n).op f
  valid _ h := h.1
  mono r g h hv := by
    rcases h with ⟨_, hlen, f, rfl⟩
    exact ⟨hv, hlen, f.op g, VaneRes.op_assoc _ _ _⟩

/-- Persistent `read8` snapshot of all addresses outside `[dst, dst + n)`. -/
private def obsOutside (dst : BitVec 64) (n : Nat) (m0 : Arm64.Memory) : VaneSepProp where
  pred r := r.valid ∧ ∃ f, r = (mkObsOutsideRes dst n m0).op f
  valid _ h := h.1
  mono r g h hv := by
    rcases h with ⟨_, f, rfl⟩
    exact ⟨hv, f.op g, VaneRes.op_assoc _ _ _⟩

/-- Persistent `read8` byte-slice observation (no `canRead` or `USER_VA_LIMIT` requirement;
    produced by writing into `rawUninit`). -/
private def rawObs (addr : BitVec 64) (bs : List (BitVec 8)) : VaneSepProp where
  pred r := r.valid ∧ bs.length ≤ 2 ^ 64 ∧ ∃ f, r = (mkObsBytesRes addr bs).op f
  valid _ h := h.1
  mono r g h hv := by
    rcases h with ⟨_, hlen, f, rfl⟩
    exact ⟨hv, hlen, f.op g, VaneRes.op_assoc _ _ _⟩

/-- Exclusive ownership of `VaneDeviceState` (`s.dev = d`). -/
private def devOwn (d : VaneDeviceState) : VaneSepProp where
  pred r := r.valid ∧ r.dev = some (some d)
  valid _ h := h.1
  mono r f h hv := by
    refine ⟨hv, ?_⟩
    have hd := hv.2
    simp only [VaneRes.op, h.2] at hd ⊢
    cases hf : f.dev with
    | none => rfl
    | some _ => simp only [devExclOp, hf] at hd; exact absurd rfl hd

-- ============================================================================
-- 2. `AtomSep.IPM.IpmLogic VaneSepProp` Instance
-- ============================================================================

private theorem ptsTo_append_va_iff {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    ((bs1 ++ bs2 ≠ [] → addr.toNat + (bs1 ++ bs2).length ≤ USER_VA_LIMIT)) ↔
    ((bs1 ≠ [] → addr.toNat + bs1.length ≤ USER_VA_LIMIT) ∧
     (bs2 ≠ [] → (addr + BitVec.ofNat 64 bs1.length).toNat + bs2.length ≤ USER_VA_LIMIT)) := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  simp only [List.length_append]
  constructor
  · intro h
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hne : bs1 ++ bs2 ≠ [] := by intro e; exact h1 (List.append_eq_nil_iff.mp e).1
      have := h hne; omega
    · have hne : bs1 ++ bs2 ≠ [] := by intro e; exact h2 (List.append_eq_nil_iff.mp e).2
      have htot := h hne
      have hadd : (addr + BitVec.ofNat 64 bs1.length).toNat = addr.toNat + bs1.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs1.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : addr.toNat + bs1.length < 2 ^ 64)]
      omega
  · rintro ⟨h1, h2⟩ hne
    cases bs1 with
    | nil =>
      rw [List.length_nil, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h2
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at h2 hne ⊢
      exact h2 hne
    | cons b1 r1 =>
      cases bs2 with
      | nil =>
        simp only [List.length_nil, Nat.add_zero]
        exact h1 (List.cons_ne_nil _ _)
      | cons b2 r2 =>
        have h1' := h1 (List.cons_ne_nil _ _)
        have h2' := h2 (List.cons_ne_nil _ _)
        have hadd : (addr + BitVec.ofNat 64 (b1 :: r1).length).toNat =
            addr.toNat + (b1 :: r1).length := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : (b1 :: r1).length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : addr.toNat + (b1 :: r1).length < 2 ^ 64)]
        omega

private theorem ptsToUninit_add_va_iff {addr : BitVec 64} {n m : Nat}
    (hlen : n + m ≤ 2 ^ 64) :
    (0 < n + m → addr.toNat + (n + m) ≤ USER_VA_LIMIT) ↔
    ((0 < n → addr.toNat + n ≤ USER_VA_LIMIT) ∧
     (0 < m → (addr + BitVec.ofNat 64 n).toNat + m ≤ USER_VA_LIMIT)) := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  constructor
  · intro h
    refine ⟨fun hn => by have := h (by omega); omega, fun hm => ?_⟩
    have htot := h (by omega)
    have hadd : (addr + BitVec.ofNat 64 n).toNat = addr.toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : addr.toNat + n < 2 ^ 64)]
    omega
  · rintro ⟨h1, h2⟩ hpos
    by_cases hn : n = 0
    · subst hn
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h2
      simp only [Nat.zero_add] at h2 hpos ⊢
      exact h2 hpos
    · by_cases hm : m = 0
      · subst hm; simp only [Nat.add_zero]; exact h1 (by omega)
      · have h1' := h1 (by omega)
        have h2' := h2 (by omega)
        have hadd : (addr + BitVec.ofNat 64 n).toNat = addr.toNat + n := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : addr.toNat + n < 2 ^ 64)]
        omega

private instance instIpmLogicVaneSepProp : IpmLogic VaneSepProp where
  Entails := VaneSepProp.Entails
  emp := VaneSepProp.emp
  pure := VaneSepProp.pure
  sepConj := VaneSepProp.sepConj
  sepImp := VaneSepProp.sepImp
  sepAnd := VaneSepProp.sepAnd
  sepOr := VaneSepProp.sepOr
  pers := VaneSepProp.pers
  bupd := VaneSepProp.bupd
  sepExistsT := VaneSepProp.sepExistsT
  sepForallT := VaneSepProp.sepForallT
  Persistent := VaneSepProp.Persistent
  ptsTo := VaneSepProp.ptsTo
  ptsToUninit := VaneSepProp.ptsToUninit
  vaLimit := USER_VA_LIMIT
  vaLimit_lt := by decide
  entails_refl _ _ h := h
  entails_trans h1 h2 r hr := h2 r (h1 r hr)
  entails_antisymm h1 h2 := VaneSepProp.ext fun r => ⟨h1 r, h2 r⟩
  sepConj_assoc P Q R := VaneSepProp.ext fun r => by
    constructor
    · rintro ⟨hv, r12, r3, rfl, ⟨_, r1, r2, rfl, hp, hq⟩, hr⟩
      refine ⟨hv, r1, r2.op r3, VaneRes.op_assoc r1 r2 r3, hp, ?_, r2, r3, rfl, hq, hr⟩
      exact VaneRes.valid_op_r (VaneRes.op_assoc r1 r2 r3 ▸ hv)
    · rintro ⟨hv, r1, r23, rfl, hp, _, r2, r3, rfl, hq, hr⟩
      refine ⟨hv, r1.op r2, r3, (VaneRes.op_assoc r1 r2 r3).symm, ⟨?_, r1, r2, rfl, hp, hq⟩, hr⟩
      exact VaneRes.valid_op_l ((VaneRes.op_assoc r1 r2 r3).symm ▸ hv)
  sepConj_comm P Q := VaneSepProp.ext fun r => by
    constructor <;> (rintro ⟨hv, r1, r2, rfl, hp, hq⟩; exact ⟨hv, r2, r1, VaneRes.op_comm r1 r2, hq, hp⟩)
  emp_sepConj P := VaneSepProp.ext fun r => by
    constructor
    · rintro ⟨hv, r1, r2, rfl, _, hp⟩
      rw [VaneRes.op_comm] at hv ⊢
      exact P.mono r2 r1 hp hv
    · intro hp
      exact ⟨P.valid r hp, VaneRes.unit, r, (VaneRes.op_unit_l r).symm, VaneRes.unit_valid, hp⟩
  sepConj_mono h1 h2 r := by
    rintro ⟨hv, r1, r2, rfl, hp, hq⟩
    exact ⟨hv, r1, r2, rfl, h1 r1 hp, h2 r2 hq⟩
  sepConj_elim_left P Q r := by
    rintro ⟨hv, r1, r2, rfl, hp, _⟩
    exact P.mono r1 r2 hp hv
  pure_true := VaneSepProp.ext fun r => ⟨fun h => h.1, fun hv => ⟨hv, trivial⟩⟩
  pure_intro {P _} hφ r hr := ⟨P.valid r hr, hφ⟩
  pure_elim {_ _} h r hr := h hr.2 r hr.1
  pure_sepConj_elim_left {_ P _} h r := by
    rintro ⟨hv, r1, r2, rfl, ⟨_, hφ⟩, hp⟩
    have h2 : P.pred (r1.op r2) := by
      have h1 := P.mono r2 r1 hp (VaneRes.op_comm r1 r2 ▸ hv)
      rwa [VaneRes.op_comm] at h1
    exact h hφ (r1.op r2) h2
  pure_sepConj_intro_left {_ P _} hφ h r hr :=
    ⟨P.valid r hr, VaneRes.unit, r, (VaneRes.op_unit_l r).symm, ⟨VaneRes.unit_valid, hφ⟩, h r hr⟩
  assert_pure_left {P _} h r hr :=
    ⟨P.valid r hr, VaneRes.unit, r, (VaneRes.op_unit_l r).symm, ⟨VaneRes.unit_valid, (h r hr).2⟩, hr⟩
  sepImp_intro {P _ _} h r hr :=
    ⟨P.valid r hr, fun r1 hv hp1 => h _ ⟨hv, r, r1, rfl, hr, hp1⟩⟩
  sepImp_elim h r := by
    rintro ⟨hv, r1, r2, rfl, hp, hq⟩
    exact (h r1 hp).2 r2 hv hq
  sepAnd_intro h1 h2 r hr := ⟨h1 r hr, h2 r hr⟩
  sepAnd_elim_left _ _ _ h := h.1
  sepAnd_elim_right _ _ _ h := h.2
  sepOr_intro_left _ _ _ h := Or.inl h
  sepOr_intro_right _ _ _ h := Or.inr h
  sepOr_elim h1 h2 r h := h.elim (h1 r) (h2 r)
  sepOr_sepConj_left P Q R := VaneSepProp.ext fun r => by
    constructor
    · rintro ⟨hv, r1, r2, rfl, h1 | h2, hr⟩
      · exact Or.inl ⟨hv, r1, r2, rfl, h1, hr⟩
      · exact Or.inr ⟨hv, r1, r2, rfl, h2, hr⟩
    · rintro (⟨hv, r1, r2, rfl, h1, hr⟩ | ⟨hv, r1, r2, rfl, h2, hr⟩)
      · exact ⟨hv, r1, r2, rfl, Or.inl h1, hr⟩
      · exact ⟨hv, r1, r2, rfl, Or.inr h2, hr⟩
  sepOr_sepConj_right P Q R := VaneSepProp.ext fun r => by
    constructor
    · rintro ⟨hv, r1, r2, rfl, hp, h1 | h2⟩
      · exact Or.inl ⟨hv, r1, r2, rfl, hp, h1⟩
      · exact Or.inr ⟨hv, r1, r2, rfl, hp, h2⟩
    · rintro (⟨hv, r1, r2, rfl, hp, h1⟩ | ⟨hv, r1, r2, rfl, hp, h2⟩)
      · exact ⟨hv, r1, r2, rfl, hp, Or.inl h1⟩
      · exact ⟨hv, r1, r2, rfl, hp, Or.inr h2⟩
  sepExistsT_intro _ x _ hx := ⟨x, hx⟩
  sepExistsT_elim h _ := fun ⟨x, hx⟩ => h x _ hx
  sepExistsT_sepConj_left Φ Q := VaneSepProp.ext fun r => by
    constructor
    · rintro ⟨hv, r1, r2, rfl, ⟨x, hx⟩, hq⟩; exact ⟨x, hv, r1, r2, rfl, hx, hq⟩
    · rintro ⟨x, hv, r1, r2, rfl, hx, hq⟩; exact ⟨hv, r1, r2, rfl, ⟨x, hx⟩, hq⟩
  sepForallT_intro {_ P _} h r hr := ⟨P.valid r hr, fun x => h x r hr⟩
  sepForallT_elim _ x _ h := h.2 x
  pers_elim P r h := by
    have h1 := P.mono r.core r h.2 (by rw [VaneRes.core_op]; exact h.1)
    rwa [VaneRes.core_op] at h1
  pers_mono h r hr := ⟨hr.1, h r.core hr.2⟩
  pers_idem P := VaneSepProp.ext fun r => by
    simp only [VaneSepProp.pers, VaneRes.core_idemp]
    exact ⟨fun ⟨hv, _, hp⟩ => ⟨hv, hp⟩, fun ⟨hv, hp⟩ => ⟨hv, VaneRes.valid_core hv, hp⟩⟩
  pers_emp := VaneSepProp.ext fun r => by
    simp only [VaneSepProp.pers, VaneSepProp.emp]
    exact ⟨fun h => h.1, fun hv => ⟨hv, VaneRes.valid_core hv⟩⟩
  pers_pure φ := VaneSepProp.ext fun r => by
    simp only [VaneSepProp.pers, VaneSepProp.pure]
    exact ⟨fun ⟨hv, _, hφ⟩ => ⟨hv, hφ⟩, fun ⟨hv, hφ⟩ => ⟨hv, VaneRes.valid_core hv, hφ⟩⟩
  pers_sepConj P Q := VaneSepProp.ext fun r => by
    constructor
    · rintro ⟨hv, hcv, r1, r2, hcr, hp, hq⟩
      have hsub := VaneRes.core_sub_idemp (hcr ▸ hcv) (by rw [← hcr, VaneRes.core_idemp])
      have hv' : (r1.op (r2.op r)).valid := by
        rw [← VaneRes.op_assoc, ← hcr, VaneRes.core_op]; exact hv
      have hvr : (r2.op r).valid := VaneRes.valid_op_r hv'
      have hvCore : (r2.op r.core).valid := by
        rw [← hsub.2, ← VaneRes.core_hom_valid hvr]
        exact VaneRes.valid_core hvr
      refine ⟨hv, r1, r2.op r, ?_, ⟨VaneRes.valid_op_l (hcr ▸ hcv), hsub.1.symm ▸ hp⟩, hvr, ?_⟩
      · rw [← VaneRes.op_assoc, ← hcr, VaneRes.core_op]
      · rw [VaneRes.core_hom_valid hvr, hsub.2]
        exact Q.mono r2 r.core hq hvCore
    · rintro ⟨hv, r1, r2, rfl, ⟨_, hp⟩, ⟨_, hq⟩⟩
      refine ⟨hv, VaneRes.valid_core hv, r1.core, r2.core, VaneRes.core_hom_valid hv, hp, hq⟩
  pers_dup_box P := VaneSepProp.ext fun r => by
    constructor
    · rintro ⟨hv, hp⟩
      exact ⟨hv, r.core, r, (VaneRes.core_op r).symm,
        ⟨VaneRes.valid_core hv, by rwa [VaneRes.core_idemp]⟩, ⟨hv, hp⟩⟩
    · rintro ⟨hv, r1, r2, rfl, ⟨_, hp⟩, _⟩
      refine ⟨hv, ?_⟩
      rw [VaneRes.core_hom_valid hv]
      exact P.mono r1.core r2.core hp (VaneRes.core_hom_valid hv ▸ VaneRes.valid_core hv)
  pers_eq_self P hP := VaneSepProp.ext fun r => by
    constructor
    · intro ⟨hv, hpc⟩
      have h1 := P.mono r.core r hpc (by rw [VaneRes.core_op]; exact hv)
      rwa [VaneRes.core_op] at h1
    · intro hp; exact ⟨P.valid r hp, hP r hp⟩
  persistent_of_pers_eq P heq r hp := by
    have h : P.pred r → (VaneSepProp.pers P).pred r := by rw [heq]; exact id
    exact (h hp).2
  bupd_intro P r hr := ⟨P.valid r hr, fun f hv => ⟨r, hv, hr⟩⟩
  bupd_mono h r hr := ⟨hr.1, fun f hv => by
    rcases hr.2 f hv with ⟨r', hv', hp'⟩; exact ⟨r', hv', h r' hp'⟩⟩
  bupd_idemp P r hr := ⟨hr.1, fun f hv => by
    rcases hr.2 f hv with ⟨r1, hv1, _, hb1⟩
    exact hb1 f hv1⟩
  bupd_frame_r P R r := by
    rintro ⟨hv, r1, r2, rfl, ⟨_, hb1⟩, hr2⟩
    refine ⟨hv, fun f hvf => ?_⟩
    rw [VaneRes.op_assoc] at hvf
    rcases hb1 (r2.op f) hvf with ⟨r1', hv1', hp1'⟩
    rw [← VaneRes.op_assoc] at hv1'
    exact ⟨r1'.op r2, hv1', VaneRes.valid_op_l hv1', r1', r2, rfl, hp1', hr2⟩
  bupd_sepConj P Q r := by
    rintro ⟨hv, r1, r2, rfl, ⟨_, hb1⟩, ⟨_, hb2⟩⟩
    refine ⟨hv, fun f hvf => ?_⟩
    rw [VaneRes.op_assoc] at hvf
    rcases hb1 (r2.op f) hvf with ⟨r1', hv1', hp1'⟩
    have hvf2 : (r2.op (r1'.op f)).valid := by
      rw [← VaneRes.op_assoc, VaneRes.op_comm r2 r1', VaneRes.op_assoc]; exact hv1'
    rcases hb2 (r1'.op f) hvf2 with ⟨r2', hv2', hq2'⟩
    have hvf3 : ((r1'.op r2').op f).valid := by
      rw [VaneRes.op_ac_swap]; exact hv2'
    exact ⟨r1'.op r2', hvf3, VaneRes.valid_op_l hvf3, r1', r2', rfl, hp1', hq2'⟩
  ptsTo_nil addr dq := VaneSepProp.ext fun r => by
    simp only [VaneSepProp.ptsTo, VaneSepProp.emp, List.length_nil, mkPtsToRes_nil, VaneRes.op_unit_l]
    constructor
    · exact fun h => h.1
    · intro hv; exact ⟨hv, by omega, fun h => absurd rfl h, r, rfl⟩
  ptsTo_append {addr dq bs1 bs2} hlen := VaneSepProp.ext fun r => by
    have hvaIff := ptsTo_append_va_iff (addr := addr) hlen
    have hres := mkPtsToRes_append addr dq bs1 bs2 hlen
    constructor
    · rintro ⟨hv, _, hva, f, rfl⟩
      rw [hres] at hv ⊢
      have ⟨hva1, hva2⟩ := hvaIff.mp hva
      let h1 := mkPtsToRes addr dq bs1
      let h2 := mkPtsToRes (addr + BitVec.ofNat 64 bs1.length) dq bs2
      have h1v : h1.valid := VaneRes.valid_op_l (VaneRes.valid_op_l hv)
      have h2fv : (h2.op f).valid := VaneRes.valid_op_r (VaneRes.op_assoc h1 h2 f ▸ hv)
      exact ⟨hv, h1, h2.op f, VaneRes.op_assoc h1 h2 f,
        ⟨h1v, by omega, hva1, VaneRes.unit, (VaneRes.op_unit_r h1).symm⟩,
        ⟨h2fv, by omega, hva2, f, rfl⟩⟩
    · rintro ⟨hv, r1, r2, rfl, ⟨_, _, hva1, f1, rfl⟩, ⟨_, _, hva2, f2, rfl⟩⟩
      have hva := hvaIff.mpr ⟨hva1, hva2⟩
      refine ⟨hv, by rw [List.length_append]; exact hlen, hva, f1.op f2, ?_⟩
      rw [hres, VaneRes.op_assoc, ← VaneRes.op_assoc f1, VaneRes.op_comm f1,
          VaneRes.op_assoc, ← VaneRes.op_assoc]
  ptsTo_length_le _ _ _ _ h := ⟨h.1, h.2.1⟩
  ptsToUninit_zero addr := VaneSepProp.ext fun r => by
    simp only [VaneSepProp.ptsToUninit, VaneSepProp.emp, mkPtsToUninitRes_zero, VaneRes.op_unit_l]
    constructor
    · exact fun h => h.1
    · intro hv; exact ⟨hv, by omega, fun h => by omega, r, rfl⟩
  ptsToUninit_add {addr n m} hlen := VaneSepProp.ext fun r => by
    have hvaIff := ptsToUninit_add_va_iff (addr := addr) hlen
    have hres := mkPtsToUninitRes_add addr n m hlen
    constructor
    · rintro ⟨hv, _, hva, f, rfl⟩
      rw [hres] at hv ⊢
      have ⟨hva1, hva2⟩ := hvaIff.mp hva
      let h1 := mkPtsToUninitRes addr n
      let h2 := mkPtsToUninitRes (addr + BitVec.ofNat 64 n) m
      have h1v : h1.valid := VaneRes.valid_op_l (VaneRes.valid_op_l hv)
      have h2fv : (h2.op f).valid := VaneRes.valid_op_r (VaneRes.op_assoc h1 h2 f ▸ hv)
      exact ⟨hv, h1, h2.op f, VaneRes.op_assoc h1 h2 f,
        ⟨h1v, by omega, hva1, VaneRes.unit, (VaneRes.op_unit_r h1).symm⟩,
        ⟨h2fv, by omega, hva2, f, rfl⟩⟩
    · rintro ⟨hv, r1, r2, rfl, ⟨_, _, hva1, f1, rfl⟩, ⟨_, _, hva2, f2, rfl⟩⟩
      have hva := hvaIff.mpr ⟨hva1, hva2⟩
      refine ⟨hv, hlen, hva, f1.op f2, ?_⟩
      rw [hres, VaneRes.op_assoc, ← VaneRes.op_assoc f1, VaneRes.op_comm f1,
          VaneRes.op_assoc, ← VaneRes.op_assoc]
  ptsToUninit_length_le _ _ _ h := ⟨h.1, h.2.1⟩
  ptsTo_va_bound hne _ h := ⟨h.1, h.2.2.1 hne⟩
  ptsToUninit_va_bound hpos _ h := ⟨h.1, h.2.2.1 hpos⟩
  ptsTo_uninit_of_full addr bs r := by
    rintro ⟨hv, hlen, hva, f, rfl⟩
    refine ⟨hv, fun g hvg => ?_⟩
    have hvalidFg : (((mkPtsToUninitRes addr bs.length).op f).op g).valid := by
      refine ⟨fun a => ?_, hvg.2⟩
      have hcell := hvg.1 a
      simp only [VaneRes.op, mkPtsToRes, mkPtsToUninitRes, DfracExt.ofDfrac] at hcell ⊢
      split
      · rename_i hlt
        simp only [hlt, ↓reduceDIte] at hcell
        rw [ByteCell.op_assoc] at hcell ⊢
        cases hx : (f.mem a).op (g.mem a) with
        | empty => trivial
        | uninit => rw [hx] at hcell; exact False.elim hcell
        | invalid => rw [hx] at hcell; exact False.elim hcell
        | init d2 b2 =>
          rw [hx] at hcell; simp only [ByteCell.op] at hcell
          split at hcell
          · cases d2 with
            | own q2 =>
              simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_add_val, qp_full_val] at hcell
              exact rat_not_one_add_le_one q2.pos hcell
            | discarded _ =>
              simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_full_val] at hcell
              exact Rat.lt_irrefl hcell
            | both q2 _ =>
              simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_add_val, qp_full_val] at hcell
              exact rat_not_one_add_le_one q2.pos (Rat.le_of_lt hcell)
          · exact False.elim hcell
      · rename_i hge; simp only [hge, ↓reduceDIte] at hcell; exact hcell
    exact ⟨(mkPtsToUninitRes addr bs.length).op f, hvalidFg,
      VaneRes.valid_op_l hvalidFg, hlen,
      fun hpos => hva (fun e => by rw [e, List.length_nil] at hpos; exact Nat.lt_irrefl 0 hpos), f, rfl⟩
  ptsTo_persist addr dq bs r := by
    rintro ⟨hv, hlen, hva, f, rfl⟩
    refine ⟨hv, fun g hvg => ?_⟩
    have hvalidFg : (((mkPtsToRes addr .discarded bs).op f).op g).valid := by
      refine ⟨fun a => ?_, hvg.2⟩
      have hcell := hvg.1 a
      simp only [VaneRes.op, mkPtsToRes, DfracExt.ofDfrac] at hcell ⊢
      split
      · rename_i hlt
        simp only [hlt, ↓reduceDIte] at hcell
        rw [ByteCell.op_assoc] at hcell ⊢
        cases hx : (f.mem a).op (g.mem a) with
        | empty => trivial
        | uninit => rw [hx] at hcell; exact False.elim hcell
        | invalid => rw [hx] at hcell; exact False.elim hcell
        | init d2 b2 =>
          rw [hx] at hcell
          simp only [ByteCell.op] at hcell ⊢
          split at hcell
          · rename_i heq; simp only [heq, ↓reduceIte]
            cases dq with
            | discarded => exact hcell
            | own q1 =>
              cases d2 with
              | discarded _ => trivial
              | own q2 =>
                simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_add_val] at hcell ⊢
                rw [Rat.add_comm] at hcell
                exact rat_lt_of_add_le q1.pos hcell
              | both q2 _ =>
                simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_add_val] at hcell ⊢
                rw [Rat.add_comm] at hcell
                exact rat_lt_of_add_lt q1.pos hcell
          · exact False.elim hcell
      · rename_i hge; simp only [hge, ↓reduceDIte] at hcell; exact hcell
    exact ⟨(mkPtsToRes addr .discarded bs).op f, hvalidFg,
      VaneRes.valid_op_l hvalidFg, hlen, hva, f, rfl⟩
  ptsTo_discarded_pers addr bs r := by
    rintro ⟨hv, hlen, hva, f, rfl⟩
    refine ⟨VaneRes.valid_core hv, hlen, hva, f.core, ?_⟩
    rw [VaneRes.core_hom_valid hv, mkPtsToRes_discarded_core]

-- ============================================================================
-- 3. Raw Slice Structural Rules & Adequacy Bridge (`holds` / `holds_entails`)
-- ============================================================================

private theorem rawPtsTo_append {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    rawPtsTo addr dq (bs1 ++ bs2) =
      IpmLogic.sepConj (rawPtsTo addr dq bs1)
        (rawPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2) :=
  VaneSepProp.ext fun r => by
    have hres := mkPtsToRes_append addr dq bs1 bs2 hlen
    constructor
    · rintro ⟨hv, _, f, rfl⟩
      rw [hres] at hv ⊢
      let h1 := mkPtsToRes addr dq bs1
      let h2 := mkPtsToRes (addr + BitVec.ofNat 64 bs1.length) dq bs2
      have h1v : h1.valid := VaneRes.valid_op_l (VaneRes.valid_op_l hv)
      have h2fv : (h2.op f).valid := VaneRes.valid_op_r (VaneRes.op_assoc h1 h2 f ▸ hv)
      exact ⟨hv, h1, h2.op f, VaneRes.op_assoc h1 h2 f,
        ⟨h1v, by omega, VaneRes.unit, (VaneRes.op_unit_r h1).symm⟩,
        ⟨h2fv, by omega, f, rfl⟩⟩
    · rintro ⟨hv, r1, r2, rfl, ⟨_, _, f1, rfl⟩, ⟨_, _, f2, rfl⟩⟩
      refine ⟨hv, by rw [List.length_append]; exact hlen, f1.op f2, ?_⟩
      rw [hres, VaneRes.op_assoc, ← VaneRes.op_assoc f1, VaneRes.op_comm f1,
          VaneRes.op_assoc, ← VaneRes.op_assoc]

private theorem rawUninit_add {addr : BitVec 64} {n m : Nat} (hlen : n + m ≤ 2 ^ 64) :
    rawUninit addr (n + m) =
      IpmLogic.sepConj (rawUninit addr n) (rawUninit (addr + BitVec.ofNat 64 n) m) :=
  VaneSepProp.ext fun r => by
    have hres := mkPtsToUninitRes_add addr n m hlen
    constructor
    · rintro ⟨hv, _, f, rfl⟩
      rw [hres] at hv ⊢
      let h1 := mkPtsToUninitRes addr n
      let h2 := mkPtsToUninitRes (addr + BitVec.ofNat 64 n) m
      have h1v : h1.valid := VaneRes.valid_op_l (VaneRes.valid_op_l hv)
      have h2fv : (h2.op f).valid := VaneRes.valid_op_r (VaneRes.op_assoc h1 h2 f ▸ hv)
      exact ⟨hv, h1, h2.op f, VaneRes.op_assoc h1 h2 f,
        ⟨h1v, by omega, VaneRes.unit, (VaneRes.op_unit_r h1).symm⟩,
        ⟨h2fv, by omega, f, rfl⟩⟩
    · rintro ⟨hv, r1, r2, rfl, ⟨_, _, f1, rfl⟩, ⟨_, _, f2, rfl⟩⟩
      refine ⟨hv, hlen, f1.op f2, ?_⟩
      rw [hres, VaneRes.op_assoc, ← VaneRes.op_assoc f1, VaneRes.op_comm f1,
          VaneRes.op_assoc, ← VaneRes.op_assoc]

private theorem rawUninit_zero (addr : BitVec 64) :
    rawUninit addr 0 = IpmLogic.emp :=
  VaneSepProp.ext fun r => by
    simp only [rawUninit, IpmLogic.emp, VaneSepProp.emp, mkPtsToUninitRes_zero, VaneRes.op_unit_l]
    exact ⟨fun h => h.1, fun hv => ⟨hv, by omega, r, rfl⟩⟩

private theorem rawObs_nil (addr : BitVec 64) :
    rawObs addr [] = IpmLogic.emp :=
  VaneSepProp.ext fun r => by
    simp only [rawObs, IpmLogic.emp, VaneSepProp.emp, List.length_nil, mkObsBytesRes_nil, VaneRes.op_unit_l]
    exact ⟨fun h => h.1, fun hv => ⟨hv, by omega, r, rfl⟩⟩

private theorem rawObs_append {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    rawObs addr (bs1 ++ bs2) =
      IpmLogic.sepConj (rawObs addr bs1)
        (rawObs (addr + BitVec.ofNat 64 bs1.length) bs2) :=
  VaneSepProp.ext fun r => by
    have hres := mkObsBytesRes_append addr bs1 bs2 hlen
    constructor
    · rintro ⟨hv, _, f, rfl⟩
      rw [hres] at hv ⊢
      let h1 := mkObsBytesRes addr bs1
      let h2 := mkObsBytesRes (addr + BitVec.ofNat 64 bs1.length) bs2
      have h1v : h1.valid := VaneRes.valid_op_l (VaneRes.valid_op_l hv)
      have h2fv : (h2.op f).valid := VaneRes.valid_op_r (VaneRes.op_assoc h1 h2 f ▸ hv)
      exact ⟨hv, h1, h2.op f, VaneRes.op_assoc h1 h2 f,
        ⟨h1v, by omega, VaneRes.unit, (VaneRes.op_unit_r h1).symm⟩,
        ⟨h2fv, by omega, f, rfl⟩⟩
    · rintro ⟨hv, r1, r2, rfl, ⟨_, _, f1, rfl⟩, ⟨_, _, f2, rfl⟩⟩
      refine ⟨hv, by rw [List.length_append]; exact hlen, f1.op f2, ?_⟩
      rw [hres, VaneRes.op_assoc, ← VaneRes.op_assoc f1, VaneRes.op_comm f1,
          VaneRes.op_assoc, ← VaneRes.op_assoc]

private theorem rawPtsTo_of_ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    IpmLogic.Entails (Prop_ := VaneSepProp)
      (IpmLogic.ptsTo addr dq bs) (rawPtsTo addr dq bs) := fun _ h =>
  ⟨h.1, h.2.1, h.2.2.2⟩

private def VaneSepProp.holds (P : VaneSepProp) (s : VaneState) : Prop :=
  ∃ r, P.pred r ∧ resSatisfiesState r s

private theorem holds_entails {P Q : VaneSepProp} {s : VaneState}
    (hs : P.holds s) (h : IpmLogic.Entails P Q) : Q.holds s := by
  change VaneSepProp.Entails P Q at h
  rcases hs with ⟨r, hp, hsat⟩
  exact ⟨r, h r hp, hsat⟩

-- Seal `VaneSepProp.Entails` after defining the model & adequacy bridge so IPM tactics
-- (`ipm have ... by ...`, `ipm frame`, etc.) never WHNF-unfold `Entails P Q` into `∀ r, ...`.
attribute [irreducible] VaneSepProp.Entails

-- ============================================================================
-- 4. `SepAlgebra` Registration (`sep_frame` / `sep_perm`)
-- ============================================================================

private class VanePersistent (P : VaneSepProp) : Prop where
  pers : P.Persistent

private def vaneSepAlgebra : SepAlgebra where
  Prop_ := VaneSepProp
  Entails := VaneSepProp.Entails
  emp := VaneSepProp.emp
  pure := VaneSepProp.pure
  sepConj := VaneSepProp.sepConj
  bupd := VaneSepProp.bupd
  Persistent := VanePersistent
  entails_refl := instIpmLogicVaneSepProp.entails_refl
  entails_trans := instIpmLogicVaneSepProp.entails_trans
  entails_antisymm := instIpmLogicVaneSepProp.entails_antisymm
  sepConj_assoc := instIpmLogicVaneSepProp.sepConj_assoc
  sepConj_comm := instIpmLogicVaneSepProp.sepConj_comm
  emp_sepConj := instIpmLogicVaneSepProp.emp_sepConj
  sepConj_mono := instIpmLogicVaneSepProp.sepConj_mono
  sepConj_elim_left := instIpmLogicVaneSepProp.sepConj_elim_left
  pure_true := instIpmLogicVaneSepProp.pure_true
  pure_false_elim P Q := instIpmLogicVaneSepProp.pure_sepConj_elim_left fun h => False.elim h
  pure_sepConj_elim_left := instIpmLogicVaneSepProp.pure_sepConj_elim_left
  pure_sepConj_intro_left := instIpmLogicVaneSepProp.pure_sepConj_intro_left
  pers_dup_left C P hC := by
    have hdup : C = VaneSepProp.sepConj C C := by
      have h := instIpmLogicVaneSepProp.pers_dup_box C
      rwa [instIpmLogicVaneSepProp.pers_eq_self C hC.pers] at h
    have hassoc : VaneSepProp.sepConj (VaneSepProp.sepConj C C) P =
        VaneSepProp.sepConj C (VaneSepProp.sepConj C P) :=
      instIpmLogicVaneSepProp.sepConj_assoc C C P
    rw [← hassoc, ← hdup]
  bupd_intro := instIpmLogicVaneSepProp.bupd_intro
  bupd_mono := instIpmLogicVaneSepProp.bupd_mono
  bupd_idemp := instIpmLogicVaneSepProp.bupd_idemp
  bupd_frame_r := instIpmLogicVaneSepProp.bupd_frame_r

run_meta do
  registerSepOps (SepOpsNames.ofAlgebra
    ``vaneSepAlgebra ``VaneSepProp ``VaneSepProp.emp ``VaneSepProp.sepConj
    ``VaneSepProp.Entails ``VaneSepProp.pure ``VaneSepProp.bupd ``VanePersistent)

end Vane.Proofs.Elf.Core.VaneSep
