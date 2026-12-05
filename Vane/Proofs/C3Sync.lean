module

public import Vane.Binary
public import Vane.TaskStream
public import Vane.Register
public import Vane.Reach
public import Vane.Alloc
public import Vane.Verify
public import Vane.IR.Graph
public import Vane.IR.Validate
public import Vane.Machine.Types
public import Vane.Backend.SyncAndEmit
public import Vane.Proofs.Verify

@[expose] public section

namespace Vane.Proofs.C3Sync

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Reach
open Vane.Alloc
open Vane.Verify
open Vane.IR
open Vane.Machine
open Vane.Backend.SyncAndEmit

-- ============================================================================
-- Pillar 3: L4 Synchronization Soundness (S1–S5 & Buffer Donation Barriers)
-- ============================================================================

/-- Transitive closure of `stepHB` (definitionally identical to `Vane.Proofs.HappensBefore`). -/
abbrev HB (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  Relation.TransGen (fun a b => stepHB fps a b = true) k i

/-- Transitive closure of `stepHBL` (definitionally identical to `Vane.Proofs.HappensBeforeL2`). -/
abbrev HBL (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  Relation.TransGen (fun a b => stepHBL fps a b = true) k i

private theorem engine_beq_iff (a b : Engine) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem engine_beq_self (a : Engine) : (a == a) = true := by
  cases a <;> rfl

private theorem dramPort_beq_iff (a b : DramAccessPort) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem dramPort_beq_false_of_ne {a b : DramAccessPort} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

private theorem l2Role_beq_iff (a b : L2AccessRole) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

-- ============================================================================
-- 3A. Program-Order Chains & Wait-Bit Happens-Before Theorems
-- ============================================================================

/-- `vLatestEngBefore` always returns an index strictly less than `i` whose engine matches `eng`. -/
theorem vLatestEngBefore_spec (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ i j, vLatestEngBefore fps eng i = some j →
      j < i ∧ j < fps.size ∧ fps[j]!.engine = eng := by
  intro i
  induction i with
  | zero => intro j h; cases h
  | succ m ih =>
    intro j h
    unfold vLatestEngBefore at h
    cases hGet : fps[m]? with
    | none =>
      simp only [hGet] at h
      obtain ⟨h1, h2, h3⟩ := ih j h
      exact ⟨by omega, h2, h3⟩
    | some fp =>
      simp only [hGet] at h
      split at h
      · rename_i hEng
        simp only [Option.some.injEq] at h
        subst h
        rw [Array.getElem?_eq_some_iff] at hGet
        obtain ⟨hm, hEq⟩ := hGet
        refine ⟨Nat.lt_succ_self _, hm, ?_⟩
        rw [getElem!_pos fps m hm, hEq]
        exact (engine_beq_iff _ _).mp hEng
      · obtain ⟨h1, h2, h3⟩ := ih j h
        exact ⟨by omega, h2, h3⟩

/-- If there is any task `k < i` with engine `eng`, then `vLatestEngBefore fps eng i = some j`
    for some `j` with `k ≤ j < i`, `j < fps.size`, and `fps[j]!.engine = eng`. -/
theorem vLatestEngBefore_ge_of_mem (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ i k, k < i → k < fps.size → fps[k]!.engine = eng →
      ∃ j, vLatestEngBefore fps eng i = some j ∧ k ≤ j ∧ j < i ∧ j < fps.size ∧ fps[j]!.engine = eng := by
  intro i
  induction i with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk hkSz hkEng
    unfold vLatestEngBefore
    by_cases hkm : k = m
    · subst hkm
      have hGet : fps[k]? = some fps[k] := Array.getElem?_eq_getElem hkSz
      rw [hGet]
      have hEngEq : fps[k].engine = eng := by
        simpa [getElem!_pos fps k hkSz] using hkEng
      have hEngB : (fps[k].engine == eng) = true := (engine_beq_iff _ _).mpr hEngEq
      simp only [hEngB, ↓reduceIte]
      exact ⟨k, rfl, Nat.le_refl _, Nat.lt_succ_self _, hkSz, hkEng⟩
    · have hkLt : k < m := by omega
      cases hGet : fps[m]? with
      | none =>
        obtain ⟨j, hj, hkj, hjm, hjSz, hjEng⟩ := ih k hkLt hkSz hkEng
        exact ⟨j, hj, hkj, by omega, hjSz, hjEng⟩
      | some fp =>
        by_cases hEng : (fp.engine == eng) = true
        · simp only [hEng, ↓reduceIte]
          rw [Array.getElem?_eq_some_iff] at hGet
          obtain ⟨hmSz, hEq⟩ := hGet
          refine ⟨m, rfl, Nat.le_of_lt hkLt, Nat.lt_succ_self _, hmSz, ?_⟩
          rw [getElem!_pos fps m hmSz, hEq]
          exact (engine_beq_iff _ _).mp hEng
        · have hEngF : (fp.engine == eng) = false := by cases hb : (fp.engine == eng) <;> simp_all
          simp only [hEngF, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨j, hj, hkj, hjm, hjSz, hjEng⟩ := ih k hkLt hkSz hkEng
          exact ⟨j, hj, hkj, by omega, hjSz, hjEng⟩

private theorem stepHB_imp_stepHBL_local (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHB fps j i = true) : stepHBL fps j i = true := by
  have hlt : j < i ∧ i < fps.size := by
    unfold stepHB at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
                 Classical.not_not] at hc
      exact hc
  unfold stepHBL
  have hnot : (!(decide (j < i) && decide (i < fps.size))) = false := by simp [hlt.1, hlt.2]
  rw [hnot]; simp [h]

/-- Whole-task `HB` implies L2-level `HBL`. -/
theorem hb_imp_hbl (fps : Array VerifiedTaskFootprint) {k i : Nat} (h : HB fps k i) : HBL fps k i := by
  induction h with
  | single hs => exact Relation.TransGen.single (stepHB_imp_stepHBL_local fps _ _ hs)
  | tail _ hs ih => exact Relation.TransGen.tail ih (stepHB_imp_stepHBL_local fps _ _ hs)

/-- PE L2 program-order chain: for ANY two PE tasks `k < j < fps.size`, `HBL fps k j` holds unconditionally! -/
theorem pe_l2_programOrder_chain (fps : Array VerifiedTaskFootprint) :
    ∀ j k, k < j → j < fps.size →
      fps[k]!.engine = .pe → fps[j]!.engine = .pe → HBL fps k j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro k hkj hjSz hkPe hjPe
    obtain ⟨p, hpEq, hkp, hpj, hpSz, hpPe⟩ :=
      vLatestEngBefore_ge_of_mem fps .pe j k hkj (Nat.lt_trans hkj hjSz) hkPe
    have hStep : stepHBL fps p j = true := by
      unfold stepHBL
      have hnot : (!(decide (p < j) && decide (j < fps.size))) = false := by simp [hpj, hjSz]
      rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpo : (fps[j]!.engine == Engine.pe && vLatestEngBefore fps Engine.pe j == some p) = true := by
        rw [hjPe, hpEq, engine_beq_self]; simp
      simp [hpo]
    by_cases hEq : k = p
    · subst hEq
      exact Relation.TransGen.single hStep
    · have hkpLt : k < p := by omega
      exact Relation.TransGen.tail (ih p hpj k hkpLt hpSz hkPe hpPe) hStep

/-- NE L2 program-order chain: for ANY two NE tasks `k < j < fps.size`, `HBL fps k j` holds unconditionally! -/
theorem ne_l2_programOrder_chain (fps : Array VerifiedTaskFootprint) :
    ∀ j k, k < j → j < fps.size →
      fps[k]!.engine = .ne → fps[j]!.engine = .ne → HBL fps k j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro k hkj hjSz hkNe hjNe
    obtain ⟨p, hpEq, hkp, hpj, hpSz, hpNe⟩ :=
      vLatestEngBefore_ge_of_mem fps .ne j k hkj (Nat.lt_trans hkj hjSz) hkNe
    have hStep : stepHBL fps p j = true := by
      unfold stepHBL
      have hnot : (!(decide (p < j) && decide (j < fps.size))) = false := by simp [hpj, hjSz]
      rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpo : (fps[j]!.engine == Engine.ne && vLatestEngBefore fps Engine.ne j == some p) = true := by
        rw [hjNe, hpEq, engine_beq_self]; simp
      simp [hpo]
    by_cases hEq : k = p
    · subst hEq
      exact Relation.TransGen.single hStep
    · have hkpLt : k < p := by omega
      exact Relation.TransGen.tail (ih p hpj k hkpLt hpSz hkNe hpNe) hStep

/-- Setting `0x4104` `src1WaitNe5` establishes a direct whole-task `HB` edge
    from EVERY earlier NE task `k < i`. -/
theorem waitNe5_implies_hb_all_prior_ne (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size) (hkNe : fps[k]!.engine = .ne)
    (hw5 : fps[i]!.sync.src1WaitNe5 = true) :
    HB fps k i := by
  apply Relation.TransGen.single
  unfold stepHB
  have hnot : (!(decide (k < i) && decide (i < fps.size))) = false := by simp [hki, hiSz]
  rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hw : (fps[k]!.engine == Engine.ne && fps[i]!.sync.src1WaitNe5) = true := by
    rw [hkNe, engine_beq_self, hw5]; rfl
  simp [hw]

/-- Setting `0x4104` `src1WaitPe22` establishes a direct whole-task `HB` edge from the latest earlier PE task. -/
theorem waitPe22_implies_hb_latest_pe (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (hiSz : i < fps.size) (hLat : vLatestEngBefore fps .pe i = some j)
    (hw22 : fps[i]!.sync.src1WaitPe22 = true) :
    HB fps j i := by
  obtain ⟨hji, _, hjPe⟩ := vLatestEngBefore_spec fps .pe i j hLat
  apply Relation.TransGen.single
  unfold stepHB
  have hnot : (!(decide (j < i) && decide (i < fps.size))) = false := by simp [hji, hiSz]
  rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hw : (fps[j]!.engine == Engine.pe && vLatestEngBefore fps Engine.pe i == some j &&
      fps[i]!.sync.src1WaitPe22) = true := by
    rw [hjPe, hLat, engine_beq_self, hw22]; simp
  simp [hw]

/-- Transitive PE `bit 22` chain: if every PE task `p` with `k < p ≤ j` sets `0x4104` `src1WaitPe22`,
    then `HB fps k j` holds for any two PE tasks `k < j < fps.size`. -/
theorem pe_waitPe22_chain_hb (fps : Array VerifiedTaskFootprint) :
    ∀ j k, k < j → j < fps.size →
      fps[k]!.engine = .pe → fps[j]!.engine = .pe →
      (∀ p, k < p → p ≤ j → fps[p]!.engine = .pe → fps[p]!.sync.src1WaitPe22 = true) →
      HB fps k j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro k hkj hjSz hkPe hjPe hChain
    obtain ⟨p, hpEq, hkp, hpj, hpSz, hpPe⟩ :=
      vLatestEngBefore_ge_of_mem fps .pe j k hkj (Nat.lt_trans hkj hjSz) hkPe
    have hStep : HB fps p j :=
      waitPe22_implies_hb_latest_pe fps p j hjSz hpEq (hChain j hkj (Nat.le_refl j) hjPe)
    by_cases hEq : k = p
    · subst hEq; exact hStep
    · have hkpLt : k < p := by omega
      have hPrev : HB fps k p := ih p hpj k hkpLt hpSz hkPe hpPe
        (fun q hkq hqp hqPe => hChain q hkq (Nat.le_trans hqp (Nat.le_of_lt hpj)) hqPe)
      exact Relation.TransGen.trans hPrev hStep

/-- Setting `0x4104` `src1WaitPe22` on task `i` plus chaining `0x4104` `src1WaitPe22` across
    intermediate PE tasks `k < p < i` establishes whole-task `HB fps k i` from ANY earlier PE task `k < i`. -/
theorem waitPe22_chain_implies_hb_prior_pe (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size) (hkPe : fps[k]!.engine = .pe)
    (hw22 : fps[i]!.sync.src1WaitPe22 = true)
    (hChain : ∀ p, k < p → p < i → fps[p]!.engine = .pe → fps[p]!.sync.src1WaitPe22 = true) :
    HB fps k i := by
  obtain ⟨p, hpEq, hkp, hpi, hpSz, hpPe⟩ :=
    vLatestEngBefore_ge_of_mem fps .pe i k hki (Nat.lt_trans hki hiSz) hkPe
  have hStep : HB fps p i := waitPe22_implies_hb_latest_pe fps p i hiSz hpEq hw22
  by_cases hEq : k = p
  · subst hEq; exact hStep
  · have hkpLt : k < p := by omega
    have hPrev : HB fps k p := pe_waitPe22_chain_hb fps p k hkpLt hpSz hkPe hpPe
      (fun q hkq hqp hqPe => hChain q hkq (Nat.lt_of_le_of_lt hqp hpi) hqPe)
    exact Relation.TransGen.trans hPrev hStep

/-- Setting `0x4104` `src1WaitNe5` also establishes L2-level `HBL` from EVERY earlier NE task `k < i`. -/
theorem waitNe5_implies_hbl_all_prior_ne (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size) (hkNe : fps[k]!.engine = .ne)
    (hw5 : fps[i]!.sync.src1WaitNe5 = true) :
    HBL fps k i :=
  hb_imp_hbl fps (waitNe5_implies_hb_all_prior_ne fps k i hki hiSz hkNe hw5)

/-- Setting `0x4104` `src1WaitPe22` establishes L2-level `HBL` from EVERY earlier PE task `k < i`
    (via PE L2 program-order chain to `latestPe` + `wPe`). -/
theorem waitPe22_implies_hbl_all_prior_pe (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size) (hkPe : fps[k]!.engine = .pe)
    (hw22 : fps[i]!.sync.src1WaitPe22 = true) :
    HBL fps k i := by
  obtain ⟨p, hpEq, hkp, hpi, hpSz, hpPe⟩ :=
    vLatestEngBefore_ge_of_mem fps .pe i k hki (Nat.lt_trans hki hiSz) hkPe
  have hStep : HBL fps p i := hb_imp_hbl fps (waitPe22_implies_hb_latest_pe fps p i hiSz hpEq hw22)
  by_cases hEq : k = p
  · subst hEq; exact hStep
  · have hkpLt : k < p := by omega
    exact Relation.TransGen.trans (pe_l2_programOrder_chain fps p k hkpLt hpSz hkPe hpPe) hStep

-- ============================================================================
-- 3B. Monotonicity & Redundant-Handoff Cleanup Soundness
-- ============================================================================

/-- Partial order on `TaskSyncInfo` adding whole-task wait bits while preserving DMA ports and dep fields. -/
structure SyncWaitLe (s1 s2 : TaskSyncInfo) : Prop where
  waitNe5 : s1.src1WaitNe5 = true → s2.src1WaitNe5 = true
  waitPe22 : s1.src1WaitPe22 = true → s2.src1WaitPe22 = true
  src2WaitNe5 : s1.src2WaitNe5 = true → s2.src2WaitNe5 = true
  src2WaitPe22 : s1.src2WaitPe22 = true → s2.src2WaitPe22 = true
  sameDma1 : s1.hasSrc1Dma = s2.hasSrc1Dma
  sameKind1 : s1.src1DepKind = s2.src1DepKind
  sameDist1 : s1.src1DepDist = s2.src1DepDist

/-- Adding whole-task wait bits is monotone with respect to `stepHB`! -/
theorem stepHB_mono_waitBits (fps1 fps2 : Array VerifiedTaskFootprint)
    (hSz : fps1.size = fps2.size)
    (hSame : ∀ m (hm : m < fps1.size),
      fps1[m].engine = (fps2[m]'(hSz ▸ hm)).engine ∧
      fps1[m].isNeCompute = (fps2[m]'(hSz ▸ hm)).isNeCompute ∧
      fps1[m].dramAccesses = (fps2[m]'(hSz ▸ hm)).dramAccesses ∧
      SyncWaitLe fps1[m].sync (fps2[m]'(hSz ▸ hm)).sync) :
    ∀ j i, stepHB fps1 j i = true → stepHB fps2 j i = true := by
  have hLat : ∀ eng m, m ≤ fps1.size → vLatestEngBefore fps1 eng m = vLatestEngBefore fps2 eng m := by
    intro eng m
    induction m with
    | zero => intro _; rfl
    | succ r ihr =>
      intro hr
      have hrLt : r < fps1.size := by omega
      unfold vLatestEngBefore
      rw [Array.getElem?_eq_getElem hrLt, Array.getElem?_eq_getElem (hSz ▸ hrLt)]
      dsimp only
      have he := (hSame r hrLt).1
      rw [he, ihr (Nat.le_of_lt hrLt)]
  intro j i h
  unfold stepHB at h ⊢
  by_cases hlt : j < i ∧ i < fps1.size
  · have hlt2 : j < i ∧ i < fps2.size := ⟨hlt.1, hSz ▸ hlt.2⟩
    have hn1 : (!(decide (j < i) && decide (i < fps1.size))) = false := by simp [hlt.1, hlt.2]
    have hn2 : (!(decide (j < i) && decide (i < fps2.size))) = false := by simp [hlt2.1, hlt2.2]
    rw [hn1] at h; rw [hn2]
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hjLt : j < fps1.size := Nat.lt_trans hlt.1 hlt.2
    have hSj := hSame j hjLt
    have hSi := hSame i hlt.2
    have hj1 : fps1[j]! = fps1[j] := getElem!_pos fps1 j hjLt
    have hj2 : fps2[j]! = fps2[j]'(hSz ▸ hjLt) := getElem!_pos fps2 j (hSz ▸ hjLt)
    have hi1 : fps1[i]! = fps1[i] := getElem!_pos fps1 i hlt.2
    have hi2 : fps2[i]! = fps2[i]'(hSz ▸ hlt.2) := getElem!_pos fps2 i (hSz ▸ hlt.2)
    rw [hj1, hi1] at h
    rw [hj2, hi2, ← hLat .pe i (Nat.le_of_lt hlt.2)]
    rw [← hSj.1]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with ⟨hNe, hw5⟩ | ⟨⟨hPe, hLp⟩, hw22⟩
    · left; exact ⟨hNe, hSi.2.2.2.waitNe5 hw5⟩
    · right; exact ⟨⟨hPe, hLp⟩, hSi.2.2.2.waitPe22 hw22⟩
  · have hn1 : (!(decide (j < i) && decide (i < fps1.size))) = true := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : j < i
      · right; intro h2; exact hlt ⟨h1, h2⟩
      · left; exact h1
    rw [hn1] at h; cases h

/-- Apply `cleanupRedundantHandoffs` to every footprint in `fps`. -/
def cleanupFootprints (fps : Array VerifiedTaskFootprint) : Array VerifiedTaskFootprint :=
  fps.map fun fp => { fp with sync := cleanupRedundantHandoffs fp.sync }

/-- `cleanupRedundantHandoffs` preserves `stepHB` identically (since `stepHB` does not depend on handoff bits). -/
theorem cleanupFootprints_preserves_stepHB (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHB (cleanupFootprints fps) j i = stepHB fps j i := by
  have hSz : (cleanupFootprints fps).size = fps.size := Array.size_map
  have hLat : ∀ eng m, vLatestEngBefore (cleanupFootprints fps) eng m = vLatestEngBefore fps eng m := by
    intro eng m
    induction m with
    | zero => rfl
    | succ r ihr =>
      unfold vLatestEngBefore
      by_cases hr : r < fps.size
      · rw [Array.getElem?_eq_getElem (hSz ▸ hr), Array.getElem?_eq_getElem hr]
        dsimp only
        rw [ihr]
        simp [cleanupFootprints]
      · have h1 : (cleanupFootprints fps)[r]? = none := Array.getElem?_eq_none (by omega)
        have h2 : fps[r]? = none := Array.getElem?_eq_none (by omega)
        rw [h1, h2, ihr]
  unfold stepHB
  rw [hSz]
  by_cases hlt : j < i ∧ i < fps.size
  · have hn : (!(decide (j < i) && decide (i < fps.size))) = false := by simp [hlt.1, hlt.2]
    rw [hn]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hj : j < fps.size := Nat.lt_trans hlt.1 hlt.2
    rw [getElem!_pos (cleanupFootprints fps) j (hSz ▸ hj),
        getElem!_pos (cleanupFootprints fps) i (hSz ▸ hlt.2),
        getElem!_pos fps j hj, getElem!_pos fps i hlt.2]
    rw [hLat .pe i]
    simp [cleanupFootprints, cleanupRedundantHandoffs]
  · have hn : (!(decide (j < i) && decide (i < fps.size))) = true := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : j < i
      · right; intro h2; exact hlt ⟨h1, h2⟩
      · left; exact h1
    simp [hn]

/-- `cleanupRedundantHandoffs` preserves `stepHBL` identically. -/
theorem cleanupFootprints_preserves_stepHBL (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHBL (cleanupFootprints fps) j i = stepHBL fps j i := by
  have hSz : (cleanupFootprints fps).size = fps.size := Array.size_map
  have hLat : ∀ eng m, vLatestEngBefore (cleanupFootprints fps) eng m = vLatestEngBefore fps eng m := by
    intro eng m
    induction m with
    | zero => rfl
    | succ r ihr =>
      unfold vLatestEngBefore
      by_cases hr : r < fps.size
      · rw [Array.getElem?_eq_getElem (hSz ▸ hr), Array.getElem?_eq_getElem hr]
        dsimp only
        rw [ihr]
        simp [cleanupFootprints]
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega), ihr]
  unfold stepHBL
  rw [hSz, cleanupFootprints_preserves_stepHB]
  by_cases hlt : j < i ∧ i < fps.size
  · have hn : (!(decide (j < i) && decide (i < fps.size))) = false := by simp [hlt.1, hlt.2]
    rw [hn]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [getElem!_pos (cleanupFootprints fps) i (hSz ▸ hlt.2), getElem!_pos fps i hlt.2,
        hLat .ne i, hLat .pe i]
    simp [cleanupFootprints]
  · have hn : (!(decide (j < i) && decide (i < fps.size))) = true := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : j < i
      · right; intro h2; exact hlt ⟨h1, h2⟩
      · left; exact h1
    simp [hn]

/-- `cleanupRedundantHandoffs` preserves `HB` and `HBL` relations identically! -/
theorem cleanupFootprints_preserves_hb_hbl (fps : Array VerifiedTaskFootprint) (k i : Nat) :
    (HB (cleanupFootprints fps) k i ↔ HB fps k i) ∧
    (HBL (cleanupFootprints fps) k i ↔ HBL fps k i) := by
  have hHB : (fun a b => stepHB (cleanupFootprints fps) a b = true) = (fun a b => stepHB fps a b = true) := by
    funext a b; rw [cleanupFootprints_preserves_stepHB]
  have hHBL : (fun a b => stepHBL (cleanupFootprints fps) a b = true) = (fun a b => stepHBL fps a b = true) := by
    funext a b; rw [cleanupFootprints_preserves_stepHBL]
  exact ⟨by unfold HB; rw [hHB], by unfold HBL; rw [hHBL]⟩

/-- `cleanupRedundantHandoffs` preserves `buildHBReachTables` identically! -/
theorem cleanupFootprints_preserves_buildHBReachTables (fps : Array VerifiedTaskFootprint) :
    buildHBReachTables (cleanupFootprints fps) = buildHBReachTables fps := by
  have hSz : (cleanupFootprints fps).size = fps.size := Array.size_map
  have hEng : ∀ i (hi : i < fps.size), ((cleanupFootprints fps)[i]'(hSz ▸ hi)).engine = fps[i].engine := by
    intro i hi; simp [cleanupFootprints]
  have hLatAux : ∀ rem i lastNe lastPe neArr peArr,
      rem = fps.size - i → i ≤ fps.size →
      vLatestEngArraysAux (cleanupFootprints fps) (cleanupFootprints fps).size i lastNe lastPe neArr peArr =
      vLatestEngArraysAux fps fps.size i lastNe lastPe neArr peArr := by
    intro rem
    induction rem with
    | zero =>
      intro i lastNe lastPe neArr peArr hrem hi
      have hiEq : i = fps.size := by omega
      subst hiEq
      unfold vLatestEngArraysAux
      rw [hSz]
      simp only [Nat.lt_irrefl, ↓reduceDIte]
    | succ r ihr =>
      intro i lastNe lastPe neArr peArr hrem hi
      have hlt : i < fps.size := by omega
      unfold vLatestEngArraysAux
      rw [hSz]
      simp only [hlt, ↓reduceDIte]
      rw [Array.getElem?_eq_getElem (hSz ▸ hlt), Array.getElem?_eq_getElem hlt]
      dsimp only
      have he : ((cleanupFootprints fps)[i]'(hSz ▸ hlt)).engine = fps[i].engine := hEng i hlt
      rw [he]
      cases fps[i].engine with
      | ne =>
        simpa [hSz] using ihr (i + 1) (some i) lastPe (neArr.push lastNe) (peArr.push lastPe) (by omega) (by omega)
      | pe =>
        simpa [hSz] using ihr (i + 1) lastNe (some i) (neArr.push lastNe) (peArr.push lastPe) (by omega) (by omega)
  have hLatEq : vLatestEngArrays (cleanupFootprints fps) = vLatestEngArrays fps := by
    unfold vLatestEngArrays
    have hE : (Array.mkEmpty (cleanupFootprints fps).size : Array (Option Nat)) = Array.mkEmpty fps.size := by rw [hSz]
    rw [hE]
    exact hLatAux fps.size 0 none none _ _ (by omega) (Nat.zero_le _)
  unfold buildHBReachTables
  rw [hLatEq, hSz]
  have hMatEq :
      (Array.ofFn (n := fps.size) fun iFin =>
        let i := iFin.val
        let ti := (cleanupFootprints fps)[i]!
        let latestPe := (vLatestEngArrays fps).2[i]!
        Array.ofFn (n := i) fun jFin =>
          let j := jFin.val
          let tj := (cleanupFootprints fps)[j]!
          let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
          let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
          w5 || wPe) =
      (Array.ofFn (n := fps.size) fun iFin =>
        let i := iFin.val
        let ti := fps[i]!
        let latestPe := (vLatestEngArrays fps).2[i]!
        Array.ofFn (n := i) fun jFin =>
          let j := jFin.val
          let tj := fps[j]!
          let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
          let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
          w5 || wPe) := by
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < fps.size
    · simp only [Array.getElem?_ofFn, hi, ↓reduceDIte]
      congr 1
      apply Array.ext_getElem?
      intro j
      by_cases hj : j < i
      · simp only [Array.getElem?_ofFn, hj, ↓reduceDIte]
        have hjSz : j < fps.size := Nat.lt_trans hj hi
        rw [getElem!_pos (cleanupFootprints fps) j (hSz ▸ hjSz),
            getElem!_pos (cleanupFootprints fps) i (hSz ▸ hi),
            getElem!_pos fps j hjSz, getElem!_pos fps i hi]
        simp [cleanupFootprints, cleanupRedundantHandoffs]
      · simp [hj]
    · simp [hi]
  dsimp only
  rw [hMatEq]
  have hHblMatEq :
      (Array.ofFn (n := fps.size) fun iFin =>
        let i := iFin.val
        let ti := (cleanupFootprints fps)[i]!
        let latestNe := (vLatestEngArrays fps).1[i]!
        let latestPe := (vLatestEngArrays fps).2[i]!
        let hbRow := (Array.ofFn (n := fps.size) fun iFin =>
          let i := iFin.val
          let ti := fps[i]!
          let latestPe := (vLatestEngArrays fps).2[i]!
          Array.ofFn (n := i) fun jFin =>
            let j := jFin.val
            let tj := fps[j]!
            let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
            let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
            w5 || wPe)[i]!
        Array.ofFn (n := i) fun jFin =>
          let j := jFin.val
          hbRow[j]! || (ti.engine == .ne && latestNe == some j) || (ti.engine == .pe && latestPe == some j)) =
      (Array.ofFn (n := fps.size) fun iFin =>
        let i := iFin.val
        let ti := fps[i]!
        let latestNe := (vLatestEngArrays fps).1[i]!
        let latestPe := (vLatestEngArrays fps).2[i]!
        let hbRow := (Array.ofFn (n := fps.size) fun iFin =>
          let i := iFin.val
          let ti := fps[i]!
          let latestPe := (vLatestEngArrays fps).2[i]!
          Array.ofFn (n := i) fun jFin =>
            let j := jFin.val
            let tj := fps[j]!
            let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
            let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
            w5 || wPe)[i]!
        Array.ofFn (n := i) fun jFin =>
          let j := jFin.val
          hbRow[j]! || (ti.engine == .ne && latestNe == some j) || (ti.engine == .pe && latestPe == some j)) := by
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < fps.size
    · simp only [Array.getElem?_ofFn, hi, ↓reduceDIte]
      congr 1
      apply Array.ext_getElem?
      intro j
      by_cases hj : j < i
      · simp only [Array.getElem?_ofFn, hj, ↓reduceDIte]
        rw [getElem!_pos (cleanupFootprints fps) i (hSz ▸ hi), getElem!_pos fps i hi]
        simp [cleanupFootprints]
      · simp [hj]
    · simp [hi]
  rw [hHblMatEq]

-- ============================================================================
-- 3C. Real `syncStateConverged` → S1–S5 & Donation Soundness (Zero Shadow Structs)
-- ============================================================================

/-- `syncAllLt p n = true` iff `p i = true` for every `i < n`. -/
theorem syncAllLt_iff (p : Nat → Bool) (n : Nat) :
    syncAllLt p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [syncAllLt]
  | succ m ih =>
    simp only [syncAllLt, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hPrev, hM⟩ i hi
      by_cases hEq : i = m
      · subst hEq; exact hM
      · exact hPrev i (by omega)
    · intro hAll
      exact ⟨fun i hi => hAll i (by omega), hAll m (Nat.lt_succ_self _)⟩

/-- `syncDramWantDepKind` ALWAYS chooses legal hardware `depKind ∈ {1, 2}`. -/
theorem syncDramWantDepKind_one_or_two
    (pre : Array PreparedEmitTask) (ti : VerifiedTaskFootprint) (i : Nat) (b : VerifiedDramAccess) :
    let dk := syncDramWantDepKind pre ti i b
    dk = 1 ∨ dk = 2 := by
  unfold syncDramWantDepKind
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

/-- Real `syncDramPairSatisfied` (checked inside `computeSynchronization`) implies
    `Vane.Verify.vDramPairOrdered = true` under the exact footprint port invariants:
    - `.kernel` reads are non-writes (`a.isWrite = true` on conflict) with a recorded `extProducerTask`,
    - NE `.src1Dma` reads are non-writes (`a.isWrite = true` on conflict) with `hasSrc1Dma = true`. -/
theorem syncDramPairSatisfied_implies_vDramPairOrdered
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPe : Option Nat)
    (k i : Nat) (a b : VerifiedDramAccess)
    (hSat : syncDramPairSatisfied pre fps hbTbl latestPe k i a b = true)
    (hKern : b.port = .kernel → a.isWrite = true ∧ fps[i]!.extProducerTask.isSome = true)
    (hNeSrc1 : fps[i]!.engine = .ne → b.port = .src1Dma →
      a.isWrite = true ∧ fps[i]!.sync.hasSrc1Dma = true) :
    vDramPairOrdered fps hbTbl latestPe k i a b = true := by
  unfold syncDramPairSatisfied at hSat
  unfold vDramPairOrdered
  by_cases hK : b.port = .kernel
  · have hKb : (b.port == .kernel) = true := (dramPort_beq_iff _ _).mpr hK
    simp only [hKb, ↓reduceIte] at hSat ⊢
    obtain ⟨hAW, hExtSome⟩ := hKern hK
    rw [hAW]; simp only [Bool.true_and]
    cases hExt : fps[i]!.extProducerTask with
    | none => rw [hExt] at hExtSome; cases hExtSome
    | some p => rw [hExt] at hSat; exact hSat
  · have hKf : (b.port == .kernel) = false := dramPort_beq_false_of_ne hK
    simp only [hKf, Bool.false_eq_true, ↓reduceIte] at hSat ⊢
    by_cases hNeS1 : fps[i]!.engine = .ne ∧ b.port = .src1Dma
    · have hCond : (fps[i]!.engine == .ne && b.port == .src1Dma) = true := by
        rw [(engine_beq_iff _ _).mpr hNeS1.1, (dramPort_beq_iff _ _).mpr hNeS1.2]; rfl
      simp only [hCond, ↓reduceIte] at hSat ⊢
      obtain ⟨hAW, hDma⟩ := hNeSrc1 hNeS1.1 hNeS1.2
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSat
      rw [hAW]; simp only [Bool.true_and, Bool.or_eq_true]
      rcases hSat.2 with hHb | ⟨⟨⟨hDkEq, hDist0⟩, hRaw⟩, hHbEq⟩
      · exact Or.inl hHb
      · right
        have hDk := syncDramWantDepKind_one_or_two pre fps[i]! i b
        have hDk12 : (fps[i]!.sync.src1DepKind == 1 || fps[i]!.sync.src1DepKind == 2) = true := by
          rw [hDkEq]
          rcases hDk with h1 | h1 <;> simp [h1]
        unfold vDramRawKind
        dsimp only
        rw [hDma, hDk12, hDist0, hRaw]
        simpa using hHbEq
    · have hCondF : (fps[i]!.engine == .ne && b.port == .src1Dma) = false := by
        cases h1 : (fps[i]!.engine == .ne) with
        | false => rfl
        | true =>
          cases h2 : (b.port == .src1Dma) with
          | false => rfl
          | true => exact absurd ⟨(engine_beq_iff _ _).mp h1, (dramPort_beq_iff _ _).mp h2⟩ hNeS1
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hSat ⊢
      exact hSat

/-- Real `syncL2PairSatisfied` (checked inside `computeSynchronization`) is definitionally
    identical to `Vane.Verify.vL2PairOrdered`! -/
theorem syncL2PairSatisfied_eq_vL2PairOrdered
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat) (a b : VerifiedL2Access) :
    syncL2PairSatisfied fps hbTbl hblTbl latestNe latestPe k i a b =
    vL2PairOrdered fps hbTbl hblTbl latestNe latestPe k i a b :=
  rfl

/-- S1/S2 DRAM & BAR 3 race-freedom directly from `syncStateConverged` (the real fixpoint
    termination predicate of `computeSynchronization`): every conflicting DRAM/scratch pair
    `(a, b)` on `k < i` satisfies `Vane.Verify.vDramPairOrdered = true`! -/
theorem syncStateConverged_s1_s2_dram_ordered
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.dramAccesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.dramAccesses.size)
    (hRes : (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.resource =
            (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource)
    (hW : (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite = true ∨
          (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite = true)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.hi = true)
    (hKern : (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.port = .kernel →
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite = true ∧
      (buildSyncFootprints pre syncs)[i]!.extProducerTask.isSome = true)
    (hNeSrc1 : (buildSyncFootprints pre syncs)[i]!.engine = .ne →
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.port = .src1Dma →
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite = true ∧
      (buildSyncFootprints pre syncs)[i]!.sync.hasSrc1Dma = true) :
    let fps := buildSyncFootprints pre syncs
    vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i
      fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true := by
  unfold syncStateConverged at hConv
  dsimp only at hConv
  simp only [Bool.and_eq_true] at hConv
  have hTasks := (syncAllLt_iff _ _).mp hConv.1
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := by simp [buildSyncFootprints]
  have hiOk := hTasks i (hSz ▸ hi)
  have hiNe0 : (i == 0) = false := by simp; omega
  rw [hiNe0] at hiOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hiOk
  have hkOk := ((syncAllLt_iff _ _).mp hiOk) k hk
  simp only [Bool.and_eq_true] at hkOk
  have hiaOk := ((syncAllLt_iff _ _).mp hkOk.1.1) ia hia
  have hibOk := ((syncAllLt_iff _ _).mp hiaOk) ib hib
  have hResB : ((buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.resource ==
                (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource) = true := by
    rw [hRes]
    cases (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource with
    | surface idx nm => show (idx == idx && nm == nm) = true; simp
    | scratch => rfl
    | kernel => rfl
  have hWb : ((buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite ||
              (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite) = true := by
    rcases hW with h1 | h1 <;> simp [h1]
  rw [hResB, hWb, hOv] at hibOk
  simp only [and_self, ↓reduceIte] at hibOk
  exact syncDramPairSatisfied_implies_vDramPairOrdered pre (buildSyncFootprints pre syncs)
    (buildHBReachTables (buildSyncFootprints pre syncs)).1
    (vLatestEngArrays (buildSyncFootprints pre syncs)).2[i]! k i _ _ hibOk hKern hNeSrc1

/-- S1/S2 DRAM WAR/WAW happens-before directly from `syncStateConverged` (NO port preconditions):
    for any DRAM WAR or WAW conflict (`b.isWrite = true`, `b.port = .resDma`),
    `reachB (buildHBReachTables fps).1 k i = true` holds directly! -/
theorem syncStateConverged_s1_s2_dram_war_waw_hb
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.dramAccesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.dramAccesses.size)
    (hRes : (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.resource =
            (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource)
    (hBW : (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite = true)
    (hPort : (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.port = .resDma)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).1 k i = true := by
  have hOrd := syncStateConverged_s1_s2_dram_ordered pre donations syncs hConv i hi k hk ia hia ib hib
    hRes (Or.inr hBW) hOv
    (fun h => by rw [hPort] at h; cases h)
    (fun _ h => by rw [hPort] at h; cases h)
  dsimp only at hOrd
  unfold vDramPairOrdered at hOrd
  rw [hPort, hBW] at hOrd
  have h1 : (DramAccessPort.resDma == DramAccessPort.kernel) = false := rfl
  have h2 : (DramAccessPort.resDma == DramAccessPort.src1Dma) = false := rfl
  have h3 : (DramAccessPort.resDma == DramAccessPort.src2Dma) = false := rfl
  simp only [h1, h2, h3, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOrd
  exact hOrd

/-- S3/S4 L2 race-freedom directly from `syncStateConverged`: EVERY conflicting L2 access pair
    `(a, b)` on `k < i` satisfies `Vane.Verify.vL2PairOrdered = true`! -/
theorem syncStateConverged_s3_s4_l2_ordered
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.l2Accesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.l2Accesses.size)
    (hW : (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.isWrite = true ∨
          (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite = true)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    vL2PairOrdered fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i
      fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! = true := by
  unfold syncStateConverged at hConv
  dsimp only at hConv
  simp only [Bool.and_eq_true] at hConv
  have hTasks := (syncAllLt_iff _ _).mp hConv.1
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := by simp [buildSyncFootprints]
  have hiOk := hTasks i (hSz ▸ hi)
  have hiNe0 : (i == 0) = false := by simp; omega
  rw [hiNe0] at hiOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hiOk
  have hkOk := ((syncAllLt_iff _ _).mp hiOk) k hk
  simp only [Bool.and_eq_true] at hkOk
  have hiaOk := ((syncAllLt_iff _ _).mp hkOk.1.2) ia hia
  have hibOk := ((syncAllLt_iff _ _).mp hiaOk) ib hib
  have hWb : ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.isWrite ||
              (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite) = true := by
    rcases hW with h1 | h1 <;> simp [h1]
  rw [hWb, hOv] at hibOk
  simp only [and_self, ↓reduceIte] at hibOk
  exact hibOk

private theorem anyLt_mono (p q : Nat → Bool) (h : ∀ j, p j = true → q j = true) :
    ∀ m, anyLt p m = true → anyLt q m = true := by
  intro m
  induction m with
  | zero => intro hf; cases hf
  | succ r ih =>
    intro hr
    simp only [anyLt, Bool.or_eq_true] at hr ⊢
    rcases hr with h1 | h2
    · exact Or.inl (ih h1)
    · exact Or.inr (h r h2)

private theorem reachTableAux_size_local (step : Nat → Nat → Bool) (n : Nat) :
    ∀ m, (reachTableAux step n m).size = m := by
  intro m
  induction m with
  | zero => rfl
  | succ r ih => simp [reachTableAux, ih]

private theorem reachTableAux_mono (step1 step2 : Nat → Nat → Bool) (n : Nat)
    (hMono : ∀ a b, step1 a b = true → step2 a b = true) :
    ∀ m i k, reachB (reachTableAux step1 n m) k i = true →
      reachB (reachTableAux step2 n m) k i = true := by
  intro m
  induction m with
  | zero => intro i k h; simp [reachTableAux, reachB] at h
  | succ r ih =>
    intro i k h
    unfold reachTableAux at h ⊢
    unfold reachB at h ⊢
    have hSz1 : (reachTableAux step1 n r).size = r := reachTableAux_size_local step1 n r
    have hSz2 : (reachTableAux step2 n r).size = r := reachTableAux_size_local step2 n r
    by_cases hir : i < r
    · have h1 : i < (reachTableAux step1 n r).size := by omega
      have h2 : i < (reachTableAux step2 n r).size := by omega
      rw [Array.getElem?_push_lt h1] at h
      rw [Array.getElem?_push_lt h2]
      have h' : reachB (reachTableAux step1 n r) k i = true := by
        unfold reachB
        rw [Array.getElem?_eq_getElem h1]
        exact h
      have hres := ih i k h'
      unfold reachB at hres
      rw [Array.getElem?_eq_getElem h2] at hres
      exact hres
    · by_cases hiEq : i = r
      · subst hiEq
        simp only [Array.getElem?_push, hSz1, hSz2, ↓reduceIte] at h ⊢
        by_cases hkn : k < n
        · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hkn, ↓reduceDIte,
                     Option.getD_some, Bool.or_eq_true] at h ⊢
          rcases h with h1 | h2
          · exact Or.inl (hMono k i h1)
          · right
            refine anyLt_mono _ _ (fun j hj => ?_) i h2
            simp only [Bool.and_eq_true] at hj ⊢
            refine ⟨hMono j i hj.1, ?_⟩
            simpa [reachB, Array.getD_eq_getD_getElem?] using
              ih j k (by simpa [reachB, Array.getD_eq_getD_getElem?] using hj.2)
        · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hkn, ↓reduceDIte,
                     Option.getD_none] at h
          cases h
      · have hNe : i ≠ (reachTableAux step1 n r).size := by omega
        have hGe : (reachTableAux step1 n r).size ≤ i := by omega
        simp only [Array.getElem?_push, hNe, ↓reduceIte, Array.getElem?_eq_none hGe] at h
        cases h

/-- Monotonicity of `buildHBReachTables`: whole-task `HB` reachability implies L2 `HBL` reachability. -/
theorem buildHBReachTables_hb_imp_hbl (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (h : reachB (buildHBReachTables fps).1 k i = true) :
    reachB (buildHBReachTables fps).2 k i = true := by
  unfold buildHBReachTables at h ⊢
  dsimp only at h ⊢
  refine reachTableAux_mono _ _ fps.size (fun a b hab => ?_) fps.size i k h
  by_cases hlt : a < b ∧ b < fps.size
  · have hcond : (decide (a < b) && decide (b < fps.size)) = true := by simp [hlt.1, hlt.2]
    simp only [hcond, ↓reduceIte] at hab ⊢
    rw [getElem!_pos _ b (by rw [Array.size_ofFn]; exact hlt.2), Array.getElem_ofFn,
        getElem!_pos _ a (by rw [Array.size_ofFn]; exact hlt.1), Array.getElem_ofFn]
    simp only [Bool.or_eq_true]
    exact Or.inl (Or.inl hab)
  · have hcond : (decide (a < b) && decide (b < fps.size)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : a < b
      · right; intro h2; exact hlt ⟨h1, h2⟩
      · left; exact h1
    simp [hcond] at hab

/-- S3/S4 rolling cascade L2 slot-reuse WAR/WAW happens-before directly from `syncStateConverged`:
    whenever task `i` writes an L2-resident slot (`b.role = .resL2`, `b.isWrite = true`)
    overlapping an earlier task `k`'s L2 access `a`, `reachB (buildHBReachTables fps).2 k i = true`! -/
theorem syncStateConverged_s3_s4_l2_slot_reuse_hbl
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.l2Accesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.l2Accesses.size)
    (hResL2 : (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.role = .resL2)
    (hBW : (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite = true)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).2 k i = true := by
  have hOrd := syncStateConverged_s3_s4_l2_ordered pre donations syncs hConv i hi k hk ia hia ib hib
    (Or.inr hBW) hOv
  dsimp only at hOrd
  unfold vL2PairOrdered at hOrd
  rw [hResL2] at hOrd
  have hF1 : (L2AccessRole.resL2 == L2AccessRole.src2Stage) = false := rfl
  have hF2 : (L2AccessRole.resL2 == L2AccessRole.src2L2) = false := rfl
  have hF3 : (L2AccessRole.resL2 == L2AccessRole.src1Stage) = false := rfl
  have hF4 : (L2AccessRole.resL2 == L2AccessRole.src1L2) = false := rfl
  simp only [hF1, hF2, hF3, hF4, Bool.or_self, Bool.and_false, Bool.false_and,
             Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hOrd
  cases hARes : ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.role == L2AccessRole.resStage) with
  | true =>
    rw [hARes] at hOrd
    simp only [↓reduceIte] at hOrd
    exact buildHBReachTables_hb_imp_hbl _ k i hOrd
  | false =>
    rw [hARes] at hOrd
    simp only [Bool.false_eq_true, ↓reduceIte] at hOrd
    exact hOrd

/-- Donation barrier soundness directly from `syncStateConverged`: EVERY active `BufferDonation`
    in `donations` satisfies `reachB (buildHBReachTables fps).1 d.lastReadTask d.firstWriteTask = true`! -/
theorem syncStateConverged_donation_hb
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (di : Nat) (hdi : di < donations.size)
    (hOrd : donations[di].lastReadTask < donations[di].firstWriteTask)
    (hBound : donations[di].firstWriteTask < pre.size) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).1 donations[di].lastReadTask donations[di].firstWriteTask = true := by
  unfold syncStateConverged at hConv
  dsimp only at hConv
  simp only [Bool.and_eq_true] at hConv
  have hDons := (syncAllLt_iff _ _).mp hConv.2 di hdi
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := by simp [buildSyncFootprints]
  rw [getElem!_pos donations di hdi, hSz] at hDons
  simp only [hBound, hOrd, decide_true, and_self, ↓reduceIte, syncDonationSatisfied] at hDons
  exact hDons

/-- All-pairs donation barrier soundness directly from `syncStateConverged`:
    every `(k, i)` with `k < i < pre.size` and `syncDonationPairConflict donations fps[k]! fps[i]! = true`
    satisfies `reachB (buildHBReachTables fps).1 k i = true` and `HB fps k i`! -/
theorem syncStateConverged_donation_all_pairs_ordered
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (hConf : syncDonationPairConflict donations
      (buildSyncFootprints pre syncs)[k]! (buildSyncFootprints pre syncs)[i]! = true) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).1 k i = true ∧ HB fps k i := by
  unfold syncStateConverged at hConv
  dsimp only at hConv
  simp only [Bool.and_eq_true] at hConv
  have hTasks := (syncAllLt_iff _ _).mp hConv.1
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := by simp [buildSyncFootprints]
  have hiOk := hTasks i (hSz ▸ hi)
  have hiNe0 : (i == 0) = false := by simp; omega
  rw [hiNe0] at hiOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hiOk
  have hkOk := ((syncAllLt_iff _ _).mp hiOk) k hk
  simp only [Bool.and_eq_true] at hkOk
  have hDon := hkOk.2
  rw [hConf] at hDon
  simp only [↓reduceIte] at hDon
  exact ⟨hDon, (Vane.Proofs.buildHBReachTables_hb_iff (buildSyncFootprints pre syncs) k i (hSz ▸ hi)).mp hDon⟩

-- ============================================================================
-- 3D. S5 BAR 3 Coverage, No Uninitialized Reads, liveL2Mask & Monotone Progress
-- ============================================================================

private theorem sweepCover_ge_init (ivs : List (Nat × Nat)) (cur : Nat) :
    cur ≤ sweepCover ivs cur := by
  induction ivs generalizing cur with
  | nil => exact Nat.le_refl _
  | cons iv rest ih =>
    simp only [sweepCover]
    split
    · exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    · exact Nat.le_refl _

private theorem mem_insertInterval (x y : Nat × Nat) (xs : List (Nat × Nat)) :
    x ∈ insertInterval y xs ↔ x = y ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertInterval]
  | cons hd tl ih =>
    unfold insertInterval
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | rfl | hmem <;> simp [*]
      · intro h; rcases h with rfl | rfl | hmem <;> simp [*]

private theorem mem_sortIntervals (x : Nat × Nat) (xs : List (Nat × Nat)) :
    x ∈ sortIntervals xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortIntervals]
  | cons hd tl ih =>
    simp only [sortIntervals, mem_insertInterval, ih, List.mem_cons]

private theorem insertInterval_sorted (y : Nat × Nat) (xs : List (Nat × Nat))
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertInterval y xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => simp [insertInterval]
  | cons hd tl ih =>
    have ⟨hHd, hTl⟩ := List.pairwise_cons.mp hs
    unfold insertInterval
    split
    · rename_i hle
      apply List.Pairwise.cons
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hle
        · exact Nat.le_trans hle (hHd z hmem)
      · exact hs
    · rename_i hgt
      apply List.Pairwise.cons
      · intro z hz
        rw [mem_insertInterval] at hz
        rcases hz with rfl | hmem
        · omega
        · exact hHd z hmem
      · exact ih hTl

private theorem sortIntervals_sorted (xs : List (Nat × Nat)) :
    (sortIntervals xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih => exact insertInterval_sorted hd (sortIntervals tl) ih

private theorem sweepCover_ge_of_mem_sorted (ivs : List (Nat × Nat))
    (hs : ivs.Pairwise (fun a b => a.1 ≤ b.1)) (wLo wHi cur : Nat)
    (hMem : (wLo, wHi) ∈ ivs) (hLo : wLo ≤ cur) : wHi ≤ sweepCover ivs cur := by
  induction ivs generalizing cur with
  | nil => cases hMem
  | cons iv rest ih =>
    have ⟨hHd, hRest⟩ := List.pairwise_cons.mp hs
    simp only [sweepCover]
    rcases List.mem_cons.mp hMem with rfl | htl
    · simp only [hLo, ↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right _ _) (sweepCover_ge_init rest _)
    · have hivLe : iv.1 ≤ cur := Nat.le_trans (hHd (wLo, wHi) htl) hLo
      simp only [hivLe, ↓reduceIte]
      exact ih hRest (max cur iv.2) htl (Nat.le_trans hLo (Nat.le_max_left _ _))

/-- S5 BAR 3 dense coverage soundness: if ANY prior dense scratch write `[wLo, wHi)` covers
    the read interval `[lo, hi)` (`wLo ≤ lo ∧ hi ≤ wHi`), then `Vane.Verify.intervalsCover`
    returns `true`! -/
theorem dense_writer_covers_scratch_read (ivs : List (Nat × Nat)) (wLo wHi lo hi : Nat)
    (hMem : (wLo, wHi) ∈ ivs) (hLo : wLo ≤ lo) (hHi : hi ≤ wHi) :
    intervalsCover ivs lo hi = true := by
  unfold intervalsCover
  split
  · rfl
  · simp only [decide_eq_true_eq]
    have hInSorted : (wLo, wHi) ∈ sortIntervals ivs := (mem_sortIntervals _ _).mpr hMem
    exact Nat.le_trans hHi (sweepCover_ge_of_mem_sorted (sortIntervals ivs) (sortIntervals_sorted ivs) wLo wHi lo hInSorted hLo)

/-- No uninitialized reads in any `WellFormed` SSA graph: every input `v` of node `j` is EITHER
    a graph input surface (`v ∈ g.inputIds`) OR an output of a strictly earlier node `i < j`! -/
theorem no_uninitialized_ssa_reads {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    (j : Nat) (hj : j < g.nodes.size) (v : ValueId) (hv : v ∈ g.nodes[j].inputs.toList) :
    v ∈ g.inputIds ∨ ∃ i : Nat, ∃ hi : i < j, v ∈ (g.nodes[i]'(Nat.lt_trans hi hj)).outputIds := by
  have hDef := hwf.defBeforeUse j hj v hv
  unfold SSAGraph.allDefinedIdsBefore at hDef
  rcases List.mem_append.mp hDef with hIn | hNd
  · exact Or.inl hIn
  · right
    rw [List.mem_flatMap] at hNd
    obtain ⟨nd, hnd, hvNd⟩ := hNd
    rw [List.mem_iff_getElem] at hnd
    obtain ⟨i, hiLen, hndEq⟩ := hnd
    have hiTake : i < j := by
      simp only [List.length_take, Array.length_toList] at hiLen
      omega
    have hEqNd : g.nodes[i]'(Nat.lt_trans hiTake hj) = nd := by
      rw [← hndEq, List.getElem_take]
      rfl
    exact ⟨i, hiTake, hEqNd ▸ hvNd⟩

/-- `header[7]` (`liveL2Mask`) bitmask computation is order-independent (associative, commutative,
    idempotent under bitwise OR) and depends solely on the set of live L2 ranges at task `t`. -/
theorem l2BlockMask_foldl_or_set_invariant (rs1 rs2 : List Range)
    (hSame : ∀ r, r ∈ rs1 ↔ r ∈ rs2) :
    rs1.foldl (fun acc r => acc ||| l2BlockMask r.base r.hi) (0 : UInt32) =
    rs2.foldl (fun acc r => acc ||| l2BlockMask r.base r.hi) (0 : UInt32) := by
  have hBitFold : ∀ (rs : List Range) (init : UInt32) (b : Nat) (hb : b < 32),
      (rs.foldl (fun acc r => acc ||| l2BlockMask r.base r.hi) init).toBitVec[b] =
      (init.toBitVec[b] || rs.any (fun r => (l2BlockMask r.base r.hi).toBitVec[b])) := by
    intro rs
    induction rs with
    | nil => intro init b hb; simp
    | cons r rest ih =>
      intro init b hb
      simp only [List.foldl_cons, List.any_cons]
      rw [ih (init ||| l2BlockMask r.base r.hi) b hb]
      simp [UInt32.toBitVec_or, BitVec.getElem_or, Bool.or_assoc]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro b hb
  rw [hBitFold rs1 0 b hb, hBitFold rs2 0 b hb]
  simp only [UInt32.toBitVec_ofNat, BitVec.getElem_zero, Bool.false_or]
  cases h1 : rs1.any (fun r => (l2BlockMask r.base r.hi).toBitVec[b]) with
  | true =>
    rw [List.any_eq_true] at h1
    obtain ⟨r, hr1, hbit⟩ := h1
    symm
    rw [List.any_eq_true]
    exact ⟨r, (hSame r).mp hr1, hbit⟩
  | false =>
    symm
    rw [List.any_eq_false]
    intro r hr2
    have hr1 := (hSame r).mpr hr2
    rw [List.any_eq_false] at h1
    exact h1 r hr1

/-- Number of set whole-task wait bits on a `TaskSyncInfo` (monotone progress measure in `[0, 4]`). -/
def syncWaitMeasure (s : TaskSyncInfo) : Nat :=
  (if s.src1WaitNe5 then 1 else 0) +
  (if s.src1WaitPe22 then 1 else 0) +
  (if s.src2WaitNe5 then 1 else 0) +
  (if s.src2WaitPe22 then 1 else 0)

/-- Every `TaskSyncInfo` has at most 4 whole-task wait bits. -/
theorem syncWaitMeasure_le_4 (s : TaskSyncInfo) : syncWaitMeasure s ≤ 4 := by
  unfold syncWaitMeasure
  cases s.src1WaitNe5 <;> cases s.src1WaitPe22 <;> cases s.src2WaitNe5 <;> cases s.src2WaitPe22 <;> decide

/-- `syncSetSrc1Wait` (called directly by `syncStep`) is monotone in `SyncWaitLe` (preserving
    all prior `stepHB` edges), strictly increases `syncWaitMeasure` by `+1` whenever it reports
    `changed = true`, and leaves `s` unchanged when `changed = false`. -/
theorem syncSetSrc1Wait_monotone_progress (s : TaskSyncInfo) (eng : Engine) :
    let (s', ch) := syncSetSrc1Wait s eng
    SyncWaitLe s s' ∧
    (ch = true → syncWaitMeasure s' = syncWaitMeasure s + 1) ∧
    (ch = false → s' = s) := by
  cases eng with
  | ne =>
    unfold syncSetSrc1Wait
    cases h : s.src1WaitNe5 with
    | false =>
      dsimp only
      refine ⟨⟨(fun h1 => by rw [h] at h1; cases h1), id, id, id, rfl, rfl, rfl⟩, ?_, (fun hc => by cases hc)⟩
      intro _
      unfold syncWaitMeasure
      simp [h]; omega
    | true =>
      dsimp only
      exact ⟨⟨id, id, id, id, rfl, rfl, rfl⟩, (fun hc => by cases hc), (fun _ => rfl)⟩
  | pe =>
    unfold syncSetSrc1Wait
    cases h : s.src1WaitPe22 with
    | false =>
      dsimp only
      refine ⟨⟨id, (fun h1 => by rw [h] at h1; cases h1), id, id, rfl, rfl, rfl⟩, ?_, (fun hc => by cases hc)⟩
      intro _
      unfold syncWaitMeasure
      simp [h]; omega
    | true =>
      dsimp only
      exact ⟨⟨id, id, id, id, rfl, rfl, rfl⟩, (fun hc => by cases hc), (fun _ => rfl)⟩

/-- `syncSetSrc2Wait` (called directly by `syncStep`) is monotone in `SyncWaitLe`, strictly
    increases `syncWaitMeasure` by `+1` whenever `changed = true`, and is identity otherwise. -/
theorem syncSetSrc2Wait_monotone_progress (s : TaskSyncInfo) (eng : Engine) :
    let (s', ch) := syncSetSrc2Wait s eng
    SyncWaitLe s s' ∧
    (ch = true → syncWaitMeasure s' = syncWaitMeasure s + 1) ∧
    (ch = false → s' = s) := by
  cases eng with
  | ne =>
    unfold syncSetSrc2Wait
    cases h : s.src2WaitNe5 with
    | false =>
      dsimp only
      refine ⟨⟨id, id, (fun h1 => by rw [h] at h1; cases h1), id, rfl, rfl, rfl⟩, ?_, (fun hc => by cases hc)⟩
      intro _
      unfold syncWaitMeasure
      simp [h]; omega
    | true =>
      dsimp only
      exact ⟨⟨id, id, id, id, rfl, rfl, rfl⟩, (fun hc => by cases hc), (fun _ => rfl)⟩
  | pe =>
    unfold syncSetSrc2Wait
    cases h : s.src2WaitPe22 with
    | false =>
      dsimp only
      refine ⟨⟨id, id, id, (fun h1 => by rw [h] at h1; cases h1), rfl, rfl, rfl⟩, ?_, (fun hc => by cases hc)⟩
      intro _
      unfold syncWaitMeasure
      simp [h]
    | true =>
      dsimp only
      exact ⟨⟨id, id, id, id, rfl, rfl, rfl⟩, (fun hc => by cases hc), (fun _ => rfl)⟩

/-- Total whole-task wait-bit measure across an `n`-task `syncs` array is bounded by `4 * n`. -/
theorem syncs_totalWaitMeasure_le_4n (syncs : Array TaskSyncInfo) :
    syncs.toList.foldl (fun acc s => acc + syncWaitMeasure s) 0 ≤ 4 * syncs.size := by
  have hList : ∀ (l : List TaskSyncInfo) (init : Nat),
      l.foldl (fun acc s => acc + syncWaitMeasure s) init ≤ init + 4 * l.length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (init + syncWaitMeasure hd)
      have h2 := syncWaitMeasure_le_4 hd
      omega
  simpa using hList syncs.toList 0

-- ============================================================================
-- 3E. Sync-Pass Completeness (`computeSynchronization` Convergence & S5 Corollary)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Array `set!`, `buildSyncFootprints`, and `vLatestEngArrays` helpers
-- ----------------------------------------------------------------------------

private theorem barResource_beq_eq {a b : BarResource} (h : (a == b) = true) : a = b := by
  cases a with
  | surface i1 s1 =>
    cases b with
    | surface i2 s2 =>
      change ((i1 == i2) && (s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, h.2]
    | scratch => cases h
    | kernel => cases h
  | scratch => cases b <;> first | rfl | cases h
  | kernel => cases b <;> first | rfl | cases h

private theorem range_0_toList (n : Nat) :
    List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
  simp [Std.Legacy.Range.size]

private theorem range_1_toList (n : Nat) :
    List.range' [1:n].start [1:n].size [1:n].step = List.range' 1 (n - 1) 1 := by
  simp [Std.Legacy.Range.size]

private theorem array_size_set! {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!]

private theorem array_getElem!_set!_self {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  have hi' : i < (a.set! i v).size := by rw [array_size_set!]; exact hi
  rw [getElem!_pos (a.set! i v) i hi']
  simp [Array.set!]

private theorem array_getElem!_set!_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hne : j ≠ i) : (a.set! i v)[j]! = a[j]! := by
  change (a.setIfInBounds i v)[j]! = a[j]!
  by_cases hj : j < a.size
  · have hj' : j < (a.setIfInBounds i v).size := by rw [Array.size_setIfInBounds]; exact hj
    rw [getElem!_pos (a.setIfInBounds i v) j hj', getElem!_pos a j hj, Array.getElem_setIfInBounds]
    simp [Ne.symm hne]
    exact hj
  · have hj' : ¬ j < (a.setIfInBounds i v).size := by rw [Array.size_setIfInBounds]; exact hj
    rw [getElem!_neg (a.setIfInBounds i v) j hj', getElem!_neg a j hj]

private theorem buildSyncFootprints_size (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) :
    (buildSyncFootprints pre syncs).size = pre.size := by
  simp [buildSyncFootprints]

private theorem buildSyncFootprints_getElem! (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo)
    (i : Nat) (hi : i < pre.size) :
    (buildSyncFootprints pre syncs)[i]! = {
      taskIndex := i
      kind := taskKindOf pre[i]!.task
      engine := pre[i]!.task.engine
      isNeCompute := pre[i]!.task.isNeCompute
      isMultiBatch := pre[i]!.task.isMultiBatch
      extProducerTask := pre[i]!.extProducerTask?
      l2Accesses := pre[i]!.l2Accesses
      dramAccesses := pre[i]!.dramAccesses
      sync := syncs[i]!
    } := by
  have hSz : i < (buildSyncFootprints pre syncs).size := by rw [buildSyncFootprints_size]; exact hi
  rw [getElem!_pos (buildSyncFootprints pre syncs) i hSz]
  simp only [buildSyncFootprints, Array.getElem_ofFn]

private theorem vLatestEngArraysAux_spec_local
    (fps : Array VerifiedTaskFootprint) (n : Nat) :
    ∀ rem i lastNe lastPe neArr peArr,
      rem = n - i → i ≤ n →
      neArr.size = i → peArr.size = i →
      lastNe = vLatestEngBefore fps .ne i →
      lastPe = vLatestEngBefore fps .pe i →
      (∀ j < i, neArr[j]! = vLatestEngBefore fps .ne j) →
      (∀ j < i, peArr[j]! = vLatestEngBefore fps .pe j) →
      let res := vLatestEngArraysAux fps n i lastNe lastPe neArr peArr
      res.1.size = n ∧ res.2.size = n ∧
      (∀ j < n, res.1[j]! = vLatestEngBefore fps .ne j) ∧
      (∀ j < n, res.2[j]! = vLatestEngBefore fps .pe j) := by
  intro rem
  induction rem with
  | zero =>
    intro i lastNe lastPe neArr peArr hrem hiLe hneSz hpeSz _ _ hnePre hpePre
    have hiEq : i = n := by omega
    subst hiEq
    unfold vLatestEngArraysAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hneSz, hpeSz, hnePre, hpePre⟩
  | succ r ih =>
    intro i lastNe lastPe neArr peArr hrem hiLe hneSz hpeSz hlastNe hlastPe hnePre hpePre
    have hlt : i < n := by omega
    unfold vLatestEngArraysAux
    simp only [hlt, ↓reduceDIte]
    have hnePre' : ∀ j < i + 1, (neArr.push lastNe)[j]! = vLatestEngBefore fps .ne j := by
      intro j hj
      by_cases hji : j < i
      · have h1 : j < (neArr.push lastNe).size := by rw [Array.size_push]; omega
        have h2 : j < neArr.size := by omega
        rw [getElem!_pos (neArr.push lastNe) j h1, Array.getElem_push_lt h2,
            ← getElem!_pos neArr j h2]
        exact hnePre j hji
      · have hjEq : j = i := by omega
        subst j
        have h1 : i < (neArr.push lastNe).size := by rw [Array.size_push]; omega
        rw [getElem!_pos (neArr.push lastNe) i h1]
        have hgetPush : (neArr.push lastNe)[i] = lastNe := by simp [Array.getElem_push, hneSz]
        rw [hgetPush, hlastNe]
    have hpePre' : ∀ j < i + 1, (peArr.push lastPe)[j]! = vLatestEngBefore fps .pe j := by
      intro j hj
      by_cases hji : j < i
      · have h1 : j < (peArr.push lastPe).size := by rw [Array.size_push]; omega
        have h2 : j < peArr.size := by omega
        rw [getElem!_pos (peArr.push lastPe) j h1, Array.getElem_push_lt h2,
            ← getElem!_pos peArr j h2]
        exact hpePre j hji
      · have hjEq : j = i := by omega
        subst j
        have h1 : i < (peArr.push lastPe).size := by rw [Array.size_push]; omega
        rw [getElem!_pos (peArr.push lastPe) i h1]
        have hgetPush : (peArr.push lastPe)[i] = lastPe := by simp [Array.getElem_push, hpeSz]
        rw [hgetPush, hlastPe]
    have hnextEq :
        (match fps[i]? with
         | some fp => match fp.engine with | .ne => (some i, lastPe) | .pe => (lastNe, some i)
         | none => (lastNe, lastPe)) =
        (vLatestEngBefore fps .ne (i + 1), vLatestEngBefore fps .pe (i + 1)) := by
      unfold vLatestEngBefore
      cases hget : fps[i]? with
      | none => simp [hlastNe, hlastPe]
      | some fp =>
        cases heng : fp.engine with
        | ne =>
          simp [heng, hlastPe, show (Engine.ne == Engine.ne) = true from rfl,
                show (Engine.ne == Engine.pe) = false from rfl]
        | pe =>
          simp [heng, hlastNe, show (Engine.pe == Engine.pe) = true from rfl,
                show (Engine.pe == Engine.ne) = false from rfl]
    exact ih (i + 1) _ _ (neArr.push lastNe) (peArr.push lastPe)
      (by omega) (by omega) (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega)
      (congrArg Prod.fst hnextEq) (congrArg Prod.snd hnextEq) hnePre' hpePre'

private theorem vLatestEngArrays_spec_local (fps : Array VerifiedTaskFootprint) :
    (vLatestEngArrays fps).1.size = fps.size ∧
    (vLatestEngArrays fps).2.size = fps.size ∧
    (∀ i < fps.size, (vLatestEngArrays fps).1[i]! = vLatestEngBefore fps .ne i) ∧
    (∀ i < fps.size, (vLatestEngArrays fps).2[i]! = vLatestEngBefore fps .pe i) := by
  unfold vLatestEngArrays
  exact vLatestEngArraysAux_spec_local fps fps.size fps.size 0 none none
    (Array.mkEmpty fps.size) (Array.mkEmpty fps.size)
    (by omega) (by omega) (by simp) (by simp) rfl rfl
    (fun j hj => by omega) (fun j hj => by omega)

private theorem cleanupFootprints_preserves_vLatestEngArrays (fps : Array VerifiedTaskFootprint) :
    vLatestEngArrays (cleanupFootprints fps) = vLatestEngArrays fps := by
  have hSz : (cleanupFootprints fps).size = fps.size := Array.size_map
  have hLat : ∀ eng m, vLatestEngBefore (cleanupFootprints fps) eng m = vLatestEngBefore fps eng m := by
    intro eng m
    induction m with
    | zero => rfl
    | succ r ih =>
      unfold vLatestEngBefore
      by_cases hr : r < fps.size
      · rw [Array.getElem?_eq_getElem (hSz ▸ hr), Array.getElem?_eq_getElem hr]
        dsimp only
        rw [ih]
        simp [cleanupFootprints]
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega), ih]
  obtain ⟨h1a, h2a, h3a, h4a⟩ := vLatestEngArrays_spec_local (cleanupFootprints fps)
  obtain ⟨h1b, h2b, h3b, h4b⟩ := vLatestEngArrays_spec_local fps
  apply Prod.ext
  · apply Array.ext
    · omega
    · intro i hi1 hi2
      rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2, h3a i (by omega), h3b i (by omega), hLat]
  · apply Array.ext
    · omega
    · intro i hi1 hi2
      rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2, h4a i (by omega), h4b i (by omega), hLat]

-- ----------------------------------------------------------------------------
-- Generic `Id` `forIn` reasoning lemmas
-- ----------------------------------------------------------------------------

private theorem forIn_id_list_inv {α β : Type} (P : β → Prop)
    (f : α → β → Id (ForInStep β)) :
    ∀ (xs : List α) (init : β),
      P init →
      (∀ x ∈ xs, ∀ a, P a → match (f x a : ForInStep β) with | .done b => P b | .yield b => P b) →
      P (forIn (m := Id) xs init f)
  | [], init, hInit, _ => by rw [List.forIn_nil]; exact hInit
  | x :: xs, init, hInit, hStep => by
    rw [List.forIn_cons]
    have hfx := hStep x List.mem_cons_self init hInit
    cases h : (f x init : ForInStep β) with
    | done b =>
      rw [h] at hfx
      exact hfx
    | yield b =>
      rw [h] at hfx
      exact forIn_id_list_inv P f xs b hfx (fun y hy => hStep y (List.mem_cons_of_mem _ hy))

private theorem forIn_id_range_inv {β : Type} (P : β → Prop)
    (r : Std.Legacy.Range) (f : Nat → β → Id (ForInStep β)) (init : β)
    (hInit : P init)
    (hStep : ∀ i ∈ List.range' r.start ((r.stop - r.start + r.step - 1) / r.step) r.step,
      ∀ a, P a → match (f i a : ForInStep β) with | .done b => P b | .yield b => P b) :
    P (forIn (m := Id) r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_id_list_inv P f _ init hInit hStep

private theorem forIn_id_array_inv {α β : Type} (P : β → Prop)
    (arr : Array α) (f : α → β → Id (ForInStep β)) (init : β)
    (hInit : P init)
    (hStep : ∀ x ∈ arr.toList, ∀ a, P a →
      match (f x a : ForInStep β) with | .done b => P b | .yield b => P b) :
    P (forIn (m := Id) arr init f) := by
  rw [← Array.forIn_toList]
  exact forIn_id_list_inv P f arr.toList init hInit hStep

/-- Generic specification for a `(state, changed)` transition preserving `P`, monotone in `R` and `M`,
    strictly increasing `M` when `changed` transitions `false → true`, and identity when `changed` stays `false`. -/
private def MonoStep {β : Type} (P : β → Prop) (R : β → β → Prop) (M : β → Nat)
    (g : β × Bool → β × Bool) : Prop :=
  ∀ s ch, P s →
    let res := g (s, ch)
    P res.1 ∧ R s res.1 ∧ M s ≤ M res.1 ∧
    (ch = true → res.2 = true) ∧
    (ch = false → res.2 = true → M s + 1 ≤ M res.1) ∧
    (ch = false → res.2 = false → res.1 = s)

private theorem monoStep_comp {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    (hTrans : ∀ a b c, R a b → R b c → R a c)
    {g1 g2 : β × Bool → β × Bool}
    (h1 : MonoStep P R M g1) (h2 : MonoStep P R M g2) :
    MonoStep P R M (fun st => g2 (g1 st)) := by
  intro s ch hPs
  obtain ⟨hP1, hR1, hM1, hS1, hInc1, hId1⟩ := h1 s ch hPs
  rcases hG1 : g1 (s, ch) with ⟨s1, ch1⟩
  rw [hG1] at hP1 hR1 hM1 hS1 hInc1 hId1
  dsimp only at hP1 hR1 hM1 hS1 hInc1 hId1
  obtain ⟨hP2, hR2, hM2, hS2, hInc2, hId2⟩ := h2 s1 ch1 hP1
  dsimp only
  rw [hG1]
  refine ⟨hP2, hTrans _ _ _ hR1 hR2, Nat.le_trans hM1 hM2, ?_, ?_, ?_⟩
  · intro hT; exact hS2 (hS1 hT)
  · intro hF hT2
    cases ch1 with
    | true => exact Nat.le_trans (hInc1 hF rfl) hM2
    | false =>
      have hInc2' := hInc2 rfl hT2
      omega
  · intro hF hF2
    cases ch1 with
    | true => exact absurd (hS2 rfl) (by rw [hF2]; decide)
    | false =>
      have hEq2 := hId2 rfl hF2
      have hEq1 := hId1 hF rfl
      exact hEq2.trans hEq1

private theorem monoStep_comp_false_imp {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    {g1 g2 : β × Bool → β × Bool}
    (h1 : MonoStep P R M g1) (h2 : MonoStep P R M g2)
    {s : β} (hPs : P s)
    (hFalse : (g2 (g1 (s, false))).2 = false) :
    (g1 (s, false)).2 = false ∧ (g2 (s, false)).2 = false := by
  obtain ⟨hP1, _, _, _, _, hId1⟩ := h1 s false hPs
  rcases hG1 : g1 (s, false) with ⟨s1, ch1⟩
  rw [hG1] at hP1 hId1 hFalse
  dsimp only at hP1 hId1
  obtain ⟨_, _, _, hS2, _, _⟩ := h2 s1 ch1 hP1
  cases ch1 with
  | true => exact absurd (hS2 rfl) (by rw [hFalse]; decide)
  | false =>
    have hEq1 : s1 = s := hId1 rfl rfl
    subst hEq1
    exact ⟨rfl, hFalse⟩

private theorem forIn_id_list_mono_step {α β : Type}
    (P : β → Prop) (R : β → β → Prop) (M : β → Nat)
    (hRefl : ∀ a, R a a) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (f : α → β × Bool → Id (ForInStep (β × Bool)))
    (g : α → β × Bool → β × Bool) :
    ∀ (xs : List α),
      (∀ x ∈ xs, ∀ st, (f x st : ForInStep (β × Bool)) = ForInStep.yield (g x st)) →
      (∀ x ∈ xs, MonoStep P R M (g x)) →
      MonoStep P R M (fun st => forIn (m := Id) xs st f) ∧
      (∀ s, P s →
        (forIn (m := Id) xs (s, false) f).2 = false →
        ∀ x ∈ xs, (g x (s, false)).2 = false)
  | [], _, _ => by
    constructor
    · intro s ch hPs
      dsimp only
      rw [List.forIn_nil]
      exact ⟨hPs, hRefl s, Nat.le_refl _, id, (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩
    · intro _ _ _ _ hx; cases hx
  | x :: rest, hYield, hAll => by
    have hxY := hYield x List.mem_cons_self
    have hx := hAll x List.mem_cons_self
    have ⟨ihMono, ihWit⟩ :=
      forIn_id_list_mono_step P R M hRefl hTrans f g rest
        (fun y hy => hYield y (List.mem_cons_of_mem _ hy))
        (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
    have hEqFun :
        (fun st => forIn (m := Id) (x :: rest) st f) =
        (fun st => (fun st' => forIn (m := Id) rest st' f) (g x st)) := by
      funext st
      rw [List.forIn_cons]
      dsimp only [bind, pure]
      rw [hxY st]
    constructor
    · rw [hEqFun]
      exact monoStep_comp hTrans hx ihMono
    · intro s hPs hFalse y hy
      have hFalse' : ((fun st' => forIn (m := Id) rest st' f) (g x (s, false))).2 = false := by
        have := congrArg (fun fn => (fn (s, false)).2) hEqFun
        exact this.symm.trans hFalse
      have ⟨hC1, hC2⟩ := monoStep_comp_false_imp hx ihMono hPs hFalse'
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact hC1
      · exact ihWit s hPs hC2 y hrest

private theorem forIn_id_fixpoint_converges {β : Type}
    (P : β → Prop) (M : β → Nat) (bound : Nat)
    (conv : β → Bool) (step : β → β × Bool)
    (hBound : ∀ s, P s → M s ≤ bound)
    (hStep : ∀ s, P s → conv s = false →
      let (s', ch) := step s
      P s' ∧ ch = true ∧ M s + 1 ≤ M s') :
    ∀ (k start : Nat) (s : β),
      P s → bound - M s < k →
      let res := forIn (m := Id) (List.range' start k 1) s (fun _ s =>
        if conv s = true then pure (ForInStep.done s)
        else
          let p := step s
          if (!p.2) = true then pure (ForInStep.done p.1)
          else pure (ForInStep.yield p.1))
      P res ∧ conv res = true := by
  intro k
  induction k with
  | zero => intro start s _ hlt; omega
  | succ k' ih =>
    intro start s hPs hlt
    dsimp only
    rw [List.range'_succ, List.forIn_cons]
    cases hConv : conv s with
    | true =>
      exact ⟨hPs, hConv⟩
    | false =>
      have hSt := hStep s hPs hConv
      dsimp only at hSt
      obtain ⟨hPs', hCh, hInc⟩ := hSt
      have hNotCh : (!(step s).2) = false := by simp [hCh]
      dsimp only [bind, pure]
      simp only [hNotCh, Bool.false_eq_true, ↓reduceIte]
      have hMsLe := hBound s hPs
      have hMs'Le := hBound (step s).1 hPs'
      exact ih (start + 1) (step s).1 hPs' (by omega)

-- ----------------------------------------------------------------------------
-- `SyncPreValid`, `SyncLoopInv`, `SyncStepMono`, and `syncProgressMeasure`
-- ----------------------------------------------------------------------------

/-- Target `src1DepKind` (`1` for multi-batch scratch coherence, else `2`) on a task `i` DRAM read `b`,
    determined purely from `pre` (matching `syncDramWantDepKind`). -/
def preDramWantDepKind (pre : Array PreparedEmitTask) (i : Nat) (b : VerifiedDramAccess) : Nat :=
  if b.resource == .scratch then
    if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
  else 2

/-- Clean, minimal, non-vacuous structural preconditions on `(pre, donations)` capturing only
    true structural invariants of `buildPreparedEmitTasks` (no tautological or convergence-assuming
    hypotheses):
    1. `kernelProducerValid`: every overlapping DRAM conflict `(a, b)` on `k < i` with `b.port = .kernel`
       has `a.isWrite = true` and a recorded dynamic producer `pre[i]!.extProducerTask? = some p` with `k ≤ p < i`.
    2. `neSrc1WantDepKindConsistent`: on any NE task `i`, all `.src1Dma` accesses agree on `preDramWantDepKind`.
    3. `neSrc1ReadOnly`: on any NE task `i`, every `.src1Dma` access is a read (`b.isWrite = false`) and
       `pre[i]!.hasSrc1Dma = true`.
    4. `src2OnlyOnPe`: every `.src2Dma` access belongs to a PE task (`pre[i]!.task.engine = .pe`). -/
structure SyncPreValid (pre : Array PreparedEmitTask) (_donations : Array BufferDonation) : Prop where
  kernelProducerValid :
    ∀ (i : Nat), i < pre.size →
    ∀ (k : Nat), k < i →
    ∀ (a : VerifiedDramAccess), a ∈ pre[k]!.dramAccesses.toList →
    ∀ (b : VerifiedDramAccess), b ∈ pre[i]!.dramAccesses.toList →
      a.resource = b.resource →
      (a.isWrite = true ∨ b.isWrite = true) →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
      b.port = .kernel →
      a.isWrite = true ∧ ∃ p, pre[i]!.extProducerTask? = some p ∧ k ≤ p ∧ p < i
  neSrc1WantDepKindConsistent :
    ∀ (i : Nat), i < pre.size →
      pre[i]!.task.engine = .ne →
      ∀ (b1 b2 : VerifiedDramAccess),
        b1 ∈ pre[i]!.dramAccesses.toList →
        b2 ∈ pre[i]!.dramAccesses.toList →
        b1.port = .src1Dma →
        b2.port = .src1Dma →
        preDramWantDepKind pre i b1 = preDramWantDepKind pre i b2
  neSrc1ReadOnly :
    ∀ (i : Nat), i < pre.size →
      pre[i]!.task.engine = .ne →
      ∀ (b : VerifiedDramAccess), b ∈ pre[i]!.dramAccesses.toList →
        b.port = .src1Dma →
        b.isWrite = false ∧ pre[i]!.hasSrc1Dma = true
  src2OnlyOnPe :
    ∀ (i : Nat), i < pre.size →
      ∀ (b : VerifiedDramAccess), b ∈ pre[i]!.dramAccesses.toList →
        b.port = .src2Dma →
        pre[i]!.task.engine = .pe

/-- Canonical target `src1DepKind` for task `i` (used in the monotone progress measure):
    the `preDramWantDepKind` of the first `.src1Dma` access of `pre[i]!`, or `0` if none. -/
def taskWantDepKind (pre : Array PreparedEmitTask) (i : Nat) : Nat :=
  match pre[i]!.dramAccesses.find? (fun b => b.port == .src1Dma) with
  | some b => preDramWantDepKind pre i b
  | none => 0

/-- Per-task `src1DepKind` / `src1DepDist` progress measure in `[0, 2]`:
    `0` when `src1DepKind ≠ wantDk`, `1` when `src1DepKind = wantDk ∧ src1DepDist ≠ 0`,
    and `2` when `src1DepKind = wantDk ∧ src1DepDist = 0`. -/
def syncDepMeasure (wantDk : Nat) (s : TaskSyncInfo) : Nat :=
  if s.src1DepKind == wantDk then
    if s.src1DepDist == 0 then 2 else 1
  else 0

/-- Per-task combined progress measure in `[0, 6]` (4 wait bits + up to 2 dep-field points). -/
def syncTaskMeasure (pre : Array PreparedEmitTask) (i : Nat) (s : TaskSyncInfo) : Nat :=
  syncWaitMeasure s + syncDepMeasure (taskWantDepKind pre i) s

/-- Recursive prefix sum of `syncTaskMeasure` over `0 .. k - 1`. -/
def syncProgressMeasureAux (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) : Nat → Nat
  | 0 => 0
  | k + 1 => syncProgressMeasureAux pre syncs k + syncTaskMeasure pre k syncs[k]!

/-- Total monotone progress measure across all tasks `0 .. pre.size - 1`, bounded by `6 * pre.size`. -/
def syncProgressMeasure (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) : Nat :=
  syncProgressMeasureAux pre syncs pre.size

theorem syncDepMeasure_le_2 (wantDk : Nat) (s : TaskSyncInfo) : syncDepMeasure wantDk s ≤ 2 := by
  unfold syncDepMeasure
  split
  · split <;> omega
  · omega

theorem syncTaskMeasure_le_6 (pre : Array PreparedEmitTask) (i : Nat) (s : TaskSyncInfo) :
    syncTaskMeasure pre i s ≤ 6 := by
  unfold syncTaskMeasure
  have h1 := syncWaitMeasure_le_4 s
  have h2 := syncDepMeasure_le_2 (taskWantDepKind pre i) s
  omega

/-- Every `syncs` array has total progress measure at most `6 * pre.size`. -/
theorem syncProgressMeasure_le_6n (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) :
    syncProgressMeasure pre syncs ≤ 6 * pre.size := by
  have hAux : ∀ k, syncProgressMeasureAux pre syncs k ≤ 6 * k := by
    intro k
    induction k with
    | zero => simp [syncProgressMeasureAux]
    | succ m ih =>
      simp only [syncProgressMeasureAux]
      have hm := syncTaskMeasure_le_6 pre m syncs[m]!
      omega
  exact hAux pre.size

private theorem syncProgressMeasureAux_set!_eq
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo)
    (idx : Nat) (s' : TaskSyncInfo) (hIdxSz : idx < syncs.size) :
    ∀ k,
      (idx < k →
        syncProgressMeasureAux pre (syncs.set! idx s') k + syncTaskMeasure pre idx syncs[idx]! =
        syncProgressMeasureAux pre syncs k + syncTaskMeasure pre idx s') ∧
      (k ≤ idx →
        syncProgressMeasureAux pre (syncs.set! idx s') k =
        syncProgressMeasureAux pre syncs k) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun h => by omega, fun _ => rfl⟩
  | succ m ih =>
    simp only [syncProgressMeasureAux]
    constructor
    · intro hlt
      by_cases hEq : idx = m
      · subst hEq
        rw [ih.2 (Nat.le_refl _), array_getElem!_set!_self syncs idx s' hIdxSz]
        omega
      · have hltm : idx < m := by omega
        have hne : m ≠ idx := by omega
        rw [array_getElem!_set!_ne syncs idx m s' hne]
        have := ih.1 hltm
        omega
    · intro hle
      have hne : m ≠ idx := by omega
      rw [ih.2 (by omega), array_getElem!_set!_ne syncs idx m s' hne]

private theorem syncProgressMeasure_set!_eq
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo)
    (idx : Nat) (s' : TaskSyncInfo) (hIdxPre : idx < pre.size) (hIdxSz : idx < syncs.size) :
    syncProgressMeasure pre (syncs.set! idx s') + syncTaskMeasure pre idx syncs[idx]! =
    syncProgressMeasure pre syncs + syncTaskMeasure pre idx s' :=
  (syncProgressMeasureAux_set!_eq pre syncs idx s' hIdxSz pre.size).1 hIdxPre

private theorem syncDramWantDepKind_eq_preDramWantDepKind
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo)
    (i : Nat) (hi : i < pre.size) (b : VerifiedDramAccess) :
    syncDramWantDepKind pre (buildSyncFootprints pre syncs)[i]! i b = preDramWantDepKind pre i b := by
  rw [buildSyncFootprints_getElem! pre syncs i hi]
  rfl

private theorem preDramWantDepKind_eq_taskWantDepKind
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hValid : SyncPreValid pre donations)
    (i : Nat) (hi : i < pre.size) (hNe : pre[i]!.task.engine = .ne)
    (b : VerifiedDramAccess) (hbMem : b ∈ pre[i]!.dramAccesses.toList) (hbPort : b.port = .src1Dma) :
    preDramWantDepKind pre i b = taskWantDepKind pre i := by
  unfold taskWantDepKind
  cases hFind : pre[i]!.dramAccesses.find? (fun x => x.port == .src1Dma) with
  | none =>
    have hL : pre[i]!.dramAccesses.toList.find? (fun x => x.port == .src1Dma) = none := by
      simpa [Array.find?_toList] using hFind
    have hAll := List.find?_eq_none.mp hL b hbMem
    rw [hbPort] at hAll
    exact absurd (dramPort_beq_iff .src1Dma .src1Dma |>.mpr rfl) (by simpa using hAll)
  | some b0 =>
    have hL : pre[i]!.dramAccesses.toList.find? (fun x => x.port == .src1Dma) = some b0 := by
      simpa [Array.find?_toList] using hFind
    have hb0Mem : b0 ∈ pre[i]!.dramAccesses.toList := List.mem_of_find?_eq_some hL
    have hb0Port : b0.port = .src1Dma :=
      (dramPort_beq_iff b0.port .src1Dma).mp (List.find?_some (p := fun x : VerifiedDramAccess => x.port == .src1Dma) hL)
    exact hValid.neSrc1WantDepKindConsistent i hi hNe b b0 hbMem hb0Mem hbPort hb0Port

/-- Loop invariant maintained from Phase 2 through every `syncStep` iteration and cleanup
    in `computeSynchronization`. -/
structure SyncLoopInv (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) : Prop where
  sizeEq : syncs.size = pre.size
  hasSrc1 : ∀ i < pre.size, syncs[i]!.hasSrc1Dma = pre[i]!.hasSrc1Dma
  hasSrc2 : ∀ i < pre.size, syncs[i]!.hasSrc2Dma = pre[i]!.hasSrc2Dma
  noSrc2HandoffNe : ∀ i < pre.size, syncs[i]!.src2HandoffNe = false
  peScratchSeeded :
    ∀ i < pre.size, pre[i]!.task.engine = .pe →
    ∀ k < i,
    ∀ a ∈ pre[k]!.dramAccesses.toList,
    ∀ b ∈ pre[i]!.dramAccesses.toList,
      a.resource = .scratch → b.resource = .scratch →
      a.isWrite = true → b.isWrite = false →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
      (b.port = .src1Dma → syncs[i]!.src1DepKind = 1 ∨ syncs[i]!.src1DepKind = 2) ∧
      (b.port = .src2Dma → syncs[i]!.src2DepKind = 1 ∨ syncs[i]!.src2DepKind = 2)

/-- Monotone transition relation preserved by every `syncStep` sub-operation:
    preserves array size, DMA port flags, `src2HandoffNe`, `src2DepKind`, PE `src1DepKind`,
    monotonically grows all 4 wait bits, and monotonically grows NE `syncDepMeasure`. -/
structure SyncStepMono (pre : Array PreparedEmitTask) (s1 s2 : Array TaskSyncInfo) : Prop where
  sizeEq : s2.size = s1.size
  hasSrc1 : ∀ i < pre.size, s2[i]!.hasSrc1Dma = s1[i]!.hasSrc1Dma
  hasSrc2 : ∀ i < pre.size, s2[i]!.hasSrc2Dma = s1[i]!.hasSrc2Dma
  src2HandoffNe : ∀ i < pre.size, s2[i]!.src2HandoffNe = s1[i]!.src2HandoffNe
  src2DepKind : ∀ i < pre.size, s2[i]!.src2DepKind = s1[i]!.src2DepKind
  peSrc1DepKind : ∀ i < pre.size, pre[i]!.task.engine = .pe → s2[i]!.src1DepKind = s1[i]!.src1DepKind
  waitNe5 : ∀ i < pre.size, s1[i]!.src1WaitNe5 = true → s2[i]!.src1WaitNe5 = true
  waitPe22 : ∀ i < pre.size, s1[i]!.src1WaitPe22 = true → s2[i]!.src1WaitPe22 = true
  src2WaitNe5 : ∀ i < pre.size, s1[i]!.src2WaitNe5 = true → s2[i]!.src2WaitNe5 = true
  src2WaitPe22 : ∀ i < pre.size, s1[i]!.src2WaitPe22 = true → s2[i]!.src2WaitPe22 = true
  depMono : ∀ i < pre.size,
    syncDepMeasure (taskWantDepKind pre i) s1[i]! ≤ syncDepMeasure (taskWantDepKind pre i) s2[i]!

private theorem SyncStepMono.refl (pre : Array PreparedEmitTask) (s : Array TaskSyncInfo) :
    SyncStepMono pre s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
   fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ => Nat.le_refl _⟩

private theorem SyncStepMono.trans {pre : Array PreparedEmitTask} {s1 s2 s3 : Array TaskSyncInfo}
    (h12 : SyncStepMono pre s1 s2) (h23 : SyncStepMono pre s2 s3) :
    SyncStepMono pre s1 s3 :=
  ⟨h23.sizeEq.trans h12.sizeEq,
   fun i hi => (h23.hasSrc1 i hi).trans (h12.hasSrc1 i hi),
   fun i hi => (h23.hasSrc2 i hi).trans (h12.hasSrc2 i hi),
   fun i hi => (h23.src2HandoffNe i hi).trans (h12.src2HandoffNe i hi),
   fun i hi => (h23.src2DepKind i hi).trans (h12.src2DepKind i hi),
   fun i hi hpe => (h23.peSrc1DepKind i hi hpe).trans (h12.peSrc1DepKind i hi hpe),
   fun i hi h => h23.waitNe5 i hi (h12.waitNe5 i hi h),
   fun i hi h => h23.waitPe22 i hi (h12.waitPe22 i hi h),
   fun i hi h => h23.src2WaitNe5 i hi (h12.src2WaitNe5 i hi h),
   fun i hi h => h23.src2WaitPe22 i hi (h12.src2WaitPe22 i hi h),
   fun i hi => Nat.le_trans (h12.depMono i hi) (h23.depMono i hi)⟩

private theorem SyncStepMono.preserves_inv {pre : Array PreparedEmitTask} {s1 s2 : Array TaskSyncInfo}
    (hMono : SyncStepMono pre s1 s2) (hInv : SyncLoopInv pre s1) : SyncLoopInv pre s2 :=
  ⟨hMono.sizeEq.trans hInv.sizeEq,
   fun i hi => (hMono.hasSrc1 i hi).trans (hInv.hasSrc1 i hi),
   fun i hi => (hMono.hasSrc2 i hi).trans (hInv.hasSrc2 i hi),
   fun i hi => (hMono.src2HandoffNe i hi).trans (hInv.noSrc2HandoffNe i hi),
   fun i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv => by
     have h := hInv.peScratchSeeded i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv
     rw [hMono.peSrc1DepKind i hi hpe, hMono.src2DepKind i hi]
     exact h⟩

-- ----------------------------------------------------------------------------
-- Atomic update specs for `syncStep`
-- ----------------------------------------------------------------------------

private theorem setSrc1Wait_monoStep (pre : Array PreparedEmitTask) (idx : Nat) (hIdx : idx < pre.size)
    (eng : Engine) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        let p := syncSetSrc1Wait st.1[idx]! eng
        if p.2 = true then (st.1.set! idx p.1, true) else st) := by
  intro s ch hInv
  have hIdxSz : idx < s.size := by rw [hInv.sizeEq]; exact hIdx
  dsimp only
  cases eng with
  | ne =>
    unfold syncSetSrc1Wait
    cases hW : s[idx]!.src1WaitNe5 with
    | true =>
      have hRes : (if (if (!true) = true then ({ s[idx]! with src1WaitNe5 := true, src1HandoffNe := false }, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!true) = true then ({ s[idx]! with src1WaitNe5 := true, src1HandoffNe := false }, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s, ch) := rfl
      rw [hRes]
      exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
        (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩
    | false =>
      let sNew : TaskSyncInfo := { s[idx]! with src1WaitNe5 := true, src1HandoffNe := false }
      have hRes : (if (if (!false) = true then (sNew, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!false) = true then (sNew, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s.set! idx sNew, true) := rfl
      rw [hRes]
      dsimp only
      have hMono : SyncStepMono pre s (s.set! idx sNew) := by
        refine ⟨array_size_set! _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact Nat.le_refl _
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact Nat.le_refl _
      have hMeasEq := syncProgressMeasure_set!_eq pre s idx sNew hIdx hIdxSz
      have hTaskInc : syncTaskMeasure pre idx sNew = syncTaskMeasure pre idx s[idx]! + 1 := by
        unfold syncTaskMeasure syncWaitMeasure syncDepMeasure
        simp [sNew, hW]; omega
      exact ⟨hMono.preserves_inv hInv, hMono, by omega, (fun _ => rfl), (fun _ _ => by omega),
        (fun _ hf => by cases hf)⟩
  | pe =>
    unfold syncSetSrc1Wait
    cases hW : s[idx]!.src1WaitPe22 with
    | true =>
      have hRes : (if (if (!true) = true then ({ s[idx]! with src1WaitPe22 := true, src1HandoffPe := false }, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!true) = true then ({ s[idx]! with src1WaitPe22 := true, src1HandoffPe := false }, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s, ch) := rfl
      rw [hRes]
      exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
        (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩
    | false =>
      let sNew : TaskSyncInfo := { s[idx]! with src1WaitPe22 := true, src1HandoffPe := false }
      have hRes : (if (if (!false) = true then (sNew, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!false) = true then (sNew, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s.set! idx sNew, true) := rfl
      rw [hRes]
      dsimp only
      have hMono : SyncStepMono pre s (s.set! idx sNew) := by
        refine ⟨array_size_set! _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact Nat.le_refl _
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact Nat.le_refl _
      have hMeasEq := syncProgressMeasure_set!_eq pre s idx sNew hIdx hIdxSz
      have hTaskInc : syncTaskMeasure pre idx sNew = syncTaskMeasure pre idx s[idx]! + 1 := by
        unfold syncTaskMeasure syncWaitMeasure syncDepMeasure
        simp [sNew, hW]; omega
      exact ⟨hMono.preserves_inv hInv, hMono, by omega, (fun _ => rfl), (fun _ _ => by omega),
        (fun _ hf => by cases hf)⟩

private theorem setSrc2Wait_monoStep (pre : Array PreparedEmitTask) (idx : Nat) (hIdx : idx < pre.size)
    (eng : Engine) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        let p := syncSetSrc2Wait st.1[idx]! eng
        if p.2 = true then (st.1.set! idx p.1, true) else st) := by
  intro s ch hInv
  have hIdxSz : idx < s.size := by rw [hInv.sizeEq]; exact hIdx
  dsimp only
  cases eng with
  | ne =>
    unfold syncSetSrc2Wait
    cases hW : s[idx]!.src2WaitNe5 with
    | true =>
      have hRes : (if (if (!true) = true then ({ s[idx]! with src2WaitNe5 := true }, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!true) = true then ({ s[idx]! with src2WaitNe5 := true }, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s, ch) := rfl
      rw [hRes]
      exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
        (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩
    | false =>
      let sNew : TaskSyncInfo := { s[idx]! with src2WaitNe5 := true }
      have hRes : (if (if (!false) = true then (sNew, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!false) = true then (sNew, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s.set! idx sNew, true) := rfl
      rw [hRes]
      dsimp only
      have hMono : SyncStepMono pre s (s.set! idx sNew) := by
        refine ⟨array_size_set! _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact Nat.le_refl _
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact Nat.le_refl _
      have hMeasEq := syncProgressMeasure_set!_eq pre s idx sNew hIdx hIdxSz
      have hTaskInc : syncTaskMeasure pre idx sNew = syncTaskMeasure pre idx s[idx]! + 1 := by
        unfold syncTaskMeasure syncWaitMeasure syncDepMeasure
        simp [sNew, hW]; omega
      exact ⟨hMono.preserves_inv hInv, hMono, by omega, (fun _ => rfl), (fun _ _ => by omega),
        (fun _ hf => by cases hf)⟩
  | pe =>
    unfold syncSetSrc2Wait
    cases hW : s[idx]!.src2WaitPe22 with
    | true =>
      have hRes : (if (if (!true) = true then ({ s[idx]! with src2WaitPe22 := true }, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!true) = true then ({ s[idx]! with src2WaitPe22 := true }, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s, ch) := rfl
      rw [hRes]
      exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
        (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩
    | false =>
      let sNew : TaskSyncInfo := { s[idx]! with src2WaitPe22 := true }
      have hRes : (if (if (!false) = true then (sNew, true) else (s[idx]!, false)).2 = true then
          (s.set! idx (if (!false) = true then (sNew, true) else (s[idx]!, false)).1, true)
        else (s, ch)) = (s.set! idx sNew, true) := rfl
      rw [hRes]
      dsimp only
      have hMono : SyncStepMono pre s (s.set! idx sNew) := by
        refine ⟨array_size_set! _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact h
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _ h; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact h
        · intro i _; by_cases hEq : i = idx
          · subst hEq; rw [array_getElem!_set!_self s i sNew hIdxSz]; exact Nat.le_refl _
          · rw [array_getElem!_set!_ne s idx i sNew hEq]; exact Nat.le_refl _
      have hMeasEq := syncProgressMeasure_set!_eq pre s idx sNew hIdx hIdxSz
      have hTaskInc : syncTaskMeasure pre idx sNew = syncTaskMeasure pre idx s[idx]! + 1 := by
        unfold syncTaskMeasure syncWaitMeasure syncDepMeasure
        simp [sNew, hW]; omega
      exact ⟨hMono.preserves_inv hInv, hMono, by omega, (fun _ => rfl), (fun _ _ => by omega),
        (fun _ hf => by cases hf)⟩

private theorem setNeDepZero_monoStep (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (hNe : pre[i]!.task.engine = .ne) (wantDk : Nat) (hWant : wantDk = taskWantDepKind pre i) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        if (st.1[i]!.src1DepKind != wantDk || st.1[i]!.src1DepDist != 0) = true then
          (st.1.set! i { st.1[i]! with src1DepKind := wantDk, src1DepDist := 0 }, true)
        else st) := by
  intro s ch hInv
  have hiSz : i < s.size := by rw [hInv.sizeEq]; exact hi
  dsimp only
  split
  · rename_i hCond
    dsimp only
    let sNew : TaskSyncInfo := { s[i]! with src1DepKind := wantDk, src1DepDist := 0 }
    change SyncLoopInv pre (s.set! i sNew) ∧ SyncStepMono pre s (s.set! i sNew) ∧
      syncProgressMeasure pre s ≤ syncProgressMeasure pre (s.set! i sNew) ∧
      (ch = true → true = true) ∧
      (ch = false → true = true → syncProgressMeasure pre s + 1 ≤ syncProgressMeasure pre (s.set! i sNew)) ∧
      (ch = false → true = false → s.set! i sNew = s)
    have hDepBefore : syncDepMeasure (taskWantDepKind pre i) s[i]! ≤ 1 := by
      unfold syncDepMeasure
      rw [← hWant]
      simp only [Bool.or_eq_true, bne_iff_ne] at hCond
      by_cases h1 : s[i]!.src1DepKind = wantDk
      · have h2 : s[i]!.src1DepDist ≠ 0 := by rcases hCond with hne | hne; exact absurd h1 hne; exact hne
        have h2b : (s[i]!.src1DepDist == 0) = false := by simp [h2]
        simp [h1, h2b]
      · have h1b : (s[i]!.src1DepKind == wantDk) = false := by simp [h1]
        simp [h1b]
    have hDepAfter : syncDepMeasure (taskWantDepKind pre i) sNew = 2 := by
      unfold syncDepMeasure
      simp [sNew, hWant]
    have hMono : SyncStepMono pre s (s.set! i sNew) := by
      refine ⟨array_size_set! _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _ hpe; by_cases hEq : j = i
        · subst hEq; rw [hNe] at hpe; cases hpe
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; omega
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact Nat.le_refl _
    have hMeasEq := syncProgressMeasure_set!_eq pre s i sNew hi hiSz
    have hWaitSame : syncWaitMeasure sNew = syncWaitMeasure s[i]! := rfl
    have hTaskInc : syncTaskMeasure pre i s[i]! + 1 ≤ syncTaskMeasure pre i sNew := by
      unfold syncTaskMeasure; rw [hWaitSame]; omega
    exact ⟨hMono.preserves_inv hInv, hMono, by omega, (fun _ => rfl), (fun _ _ => by omega),
      (fun _ hf => by cases hf)⟩
  · exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
      (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩

private theorem setNeDepDist_monoStep (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (hNe : pre[i]!.task.engine = .ne) (wantDk dist : Nat) (hWant : wantDk = taskWantDepKind pre i) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        if (st.1[i]!.src1DepKind != wantDk) = true then
          (st.1.set! i { st.1[i]! with src1DepKind := wantDk, src1DepDist := dist }, true)
        else st) := by
  intro s ch hInv
  have hiSz : i < s.size := by rw [hInv.sizeEq]; exact hi
  dsimp only
  split
  · rename_i hCond
    dsimp only
    let sNew : TaskSyncInfo := { s[i]! with src1DepKind := wantDk, src1DepDist := dist }
    change SyncLoopInv pre (s.set! i sNew) ∧ SyncStepMono pre s (s.set! i sNew) ∧
      syncProgressMeasure pre s ≤ syncProgressMeasure pre (s.set! i sNew) ∧
      (ch = true → true = true) ∧
      (ch = false → true = true → syncProgressMeasure pre s + 1 ≤ syncProgressMeasure pre (s.set! i sNew)) ∧
      (ch = false → true = false → s.set! i sNew = s)
    have hNeDk : s[i]!.src1DepKind ≠ wantDk := by simpa [bne_iff_ne] using hCond
    have hDepBefore : syncDepMeasure (taskWantDepKind pre i) s[i]! = 0 := by
      unfold syncDepMeasure
      rw [← hWant]
      have hb : (s[i]!.src1DepKind == wantDk) = false := by simp [hNeDk]
      simp [hb]
    have hDepAfter : 1 ≤ syncDepMeasure (taskWantDepKind pre i) sNew := by
      unfold syncDepMeasure
      rw [← hWant]
      simp only [sNew, beq_self_eq_true, ↓reduceIte]
      split <;> omega
    have hMono : SyncStepMono pre s (s.set! i sNew) := by
      refine ⟨array_size_set! _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _ hpe; by_cases hEq : j = i
        · subst hEq; rw [hNe] at hpe; cases hpe
        · rw [array_getElem!_set!_ne s i j sNew hEq]
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _ h; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; exact h
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact h
      · intro j _; by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self s j sNew hiSz]; omega
        · rw [array_getElem!_set!_ne s i j sNew hEq]; exact Nat.le_refl _
    have hMeasEq := syncProgressMeasure_set!_eq pre s i sNew hi hiSz
    have hWaitSame : syncWaitMeasure sNew = syncWaitMeasure s[i]! := rfl
    have hTaskInc : syncTaskMeasure pre i s[i]! + 1 ≤ syncTaskMeasure pre i sNew := by
      unfold syncTaskMeasure; rw [hWaitSame]; omega
    exact ⟨hMono.preserves_inv hInv, hMono, by omega, (fun _ => rfl), (fun _ _ => by omega),
      (fun _ hf => by cases hf)⟩
  · exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
      (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩

-- ----------------------------------------------------------------------------
-- `cascadePeChain` monotonicity & progress
-- ----------------------------------------------------------------------------

/-- Standalone form of the local `cascadePeChain` loop inside `syncStep`. -/
private def cascadePeChainLoop
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (k : Nat) (s0 : Array TaskSyncInfo) (ch0 : Bool) (cur0 : Option Nat) (steps : List Nat) :
    Array TaskSyncInfo × Bool × Option Nat :=
  forIn (m := Id) steps (s0, ch0, cur0) fun _ st =>
    match st.2.2 with
    | some cur =>
      if k < cur && !hbEq k cur then
        if (syncSetSrc1Wait st.1[cur]! .pe).2 then
          pure (ForInStep.yield (st.1.set! cur (syncSetSrc1Wait st.1[cur]! .pe).1, true, latestPeArr[cur]!))
        else
          pure (ForInStep.yield (st.1, st.2.1, latestPeArr[cur]!))
      else
        pure (ForInStep.done st)
    | none => pure (ForInStep.done st)

private theorem cascadePeChainLoop_mono
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k : Nat) :
    ∀ (steps : List Nat) (s0 : Array TaskSyncInfo) (ch0 : Bool) (cur0 : Option Nat),
      SyncLoopInv pre s0 →
      (∀ cur, cur0 = some cur → cur < pre.size) →
      let res := cascadePeChainLoop hbEq latestPeArr k s0 ch0 cur0 steps
      SyncLoopInv pre res.1 ∧
      SyncStepMono pre s0 res.1 ∧
      syncProgressMeasure pre s0 ≤ syncProgressMeasure pre res.1 ∧
      (ch0 = true → res.2.1 = true) ∧
      (ch0 = false → res.2.1 = true → syncProgressMeasure pre s0 + 1 ≤ syncProgressMeasure pre res.1) ∧
      (ch0 = false → res.2.1 = false → res.1 = s0)
  | [], s0, ch0, cur0, hInv, _ => by
    dsimp only [cascadePeChainLoop]
    rw [List.forIn_nil]
    exact ⟨hInv, SyncStepMono.refl pre s0, Nat.le_refl _, id,
      (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩
  | _ :: rest, s0, ch0, cur0, hInv, hCurLt => by
    dsimp only [cascadePeChainLoop]
    rw [List.forIn_cons]
    cases cur0 with
    | none =>
      exact ⟨hInv, SyncStepMono.refl pre s0, Nat.le_refl _, id,
        (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩
    | some cur =>
      have hcurSz : cur < pre.size := hCurLt cur rfl
      by_cases hCond : (decide (k < cur) && !hbEq k cur) = true
      · simp only [hCond, ↓reduceIte]
        have hStep := setSrc1Wait_monoStep pre cur hcurSz .pe s0 ch0 hInv
        dsimp only at hStep
        have hNextCur : ∀ c, latestPeArr[cur]! = some c → c < pre.size := by
          intro c hc
          rw [hLat cur hcurSz] at hc
          have hSpec := vLatestEngBefore_spec fps .pe cur c hc
          omega
        cases hC : (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [hC, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          obtain ⟨hInv1, hMono1, hMeas1, _, hInc1, _⟩ := hStep
          have ih := cascadePeChainLoop_mono pre fps hbEq latestPeArr hLat k rest
            (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1) true latestPeArr[cur]! hInv1 hNextCur
          obtain ⟨hInv2, hMono2, hMeas2, hStick2, _, _⟩ := ih
          have hT2 := hStick2 rfl
          dsimp only [cascadePeChainLoop, bind, pure] at hT2
          exact ⟨hInv2, hMono1.trans hMono2, Nat.le_trans hMeas1 hMeas2,
            fun _ => hT2,
            fun hF _ => Nat.le_trans (hInc1 hF trivial) hMeas2,
            fun _ hF2 => absurd hT2 (by rw [hF2]; decide)⟩
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          exact cascadePeChainLoop_mono pre fps hbEq latestPeArr hLat k rest
            s0 ch0 latestPeArr[cur]! hInv hNextCur
      · have hCondF : (decide (k < cur) && !hbEq k cur) = false := by
          cases hb : (decide (k < cur) && !hbEq k cur) <;> simp_all
        simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hInv, SyncStepMono.refl pre s0, Nat.le_refl _, id,
          (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩

private theorem cascadePeChainLoop_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k : Nat) (hkLt : k < pre.size) (hkPe : pre[k]!.task.engine = .pe) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    ∀ (m start cur : Nat),
      k < cur → cur < pre.size → cur ≤ m →
      hbEq k cur = false →
      (cascadePeChainLoop hbEq latestPeArr k initSyncs false (some cur)
        (List.range' start m 1)).2.1 = true := by
  intro fps hbTbl latestPeArr hbEq m
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  have hkFpsPe : fps[k]!.engine = .pe := by
    rw [buildSyncFootprints_getElem! pre initSyncs k hkLt]; exact hkPe
  induction m with
  | zero => intro _ cur hkc _ hcm _; omega
  | succ m' ih =>
    intro start cur hkc hcurLt hcm hNotHb
    dsimp only [cascadePeChainLoop]
    rw [List.range'_succ, List.forIn_cons]
    have hCond : (decide (k < cur) && !hbEq k cur) = true := by simp [hkc, hNotHb]
    simp only [hCond, ↓reduceIte]
    cases hW : initSyncs[cur]!.src1WaitPe22 with
    | false =>
      have hSet : syncSetSrc1Wait initSyncs[cur]! .pe =
          ({ initSyncs[cur]! with src1WaitPe22 := true, src1HandoffPe := false }, true) := by
        simp [syncSetSrc1Wait, hW]
      simp only [hSet, ↓reduceIte]
      have hStep := setSrc1Wait_monoStep pre cur hcurLt .pe initSyncs false hInv
      simp only [hSet, ↓reduceIte] at hStep
      have hNextCur : ∀ c, latestPeArr[cur]! = some c → c < pre.size := by
        intro c hc
        rw [hLat cur (hFpsSz ▸ hcurLt)] at hc
        have := vLatestEngBefore_spec fps .pe cur c hc
        omega
      have hMono := cascadePeChainLoop_mono pre fps hbEq latestPeArr
        (fun t ht => hLat t (hFpsSz ▸ ht)) k (List.range' (start + 1) m' 1)
        (initSyncs.set! cur { initSyncs[cur]! with src1WaitPe22 := true, src1HandoffPe := false })
        true latestPeArr[cur]! hStep.1 hNextCur
      exact hMono.2.2.2.1 rfl
    | true =>
      have hSet : syncSetSrc1Wait initSyncs[cur]! .pe = (initSyncs[cur]!, false) := by
        simp [syncSetSrc1Wait, hW]
      simp only [hSet, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpCur, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe cur k hkc (hFpsSz ▸ hkLt) hkFpsPe
      have hLatCur : latestPeArr[cur]! = some p := by
        rw [hLat cur (hFpsSz ▸ hcurLt), hpEq]
      rw [hLatCur]
      have hCurW22 : fps[cur]!.sync.src1WaitPe22 = true := by
        rw [buildSyncFootprints_getElem! pre initSyncs cur hcurLt]; exact hW
      have hHbStep : HB fps p cur :=
        waitPe22_implies_hb_latest_pe fps p cur (hFpsSz ▸ hcurLt) hpEq hCurW22
      have hNotHbP : hbEq k p = false := by
        cases hP : hbEq k p with
        | false => rfl
        | true =>
          have hHbCur : HB fps k cur := by
            simp only [hbEq, Bool.or_eq_true, beq_iff_eq] at hP
            rcases hP with rfl | hReachP
            · exact hHbStep
            · exact Relation.TransGen.trans
                ((Vane.Proofs.buildHBReachTables_hb_iff fps k p hpSz).mp hReachP) hHbStep
          have hReachCur : reachB hbTbl k cur = true :=
            (Vane.Proofs.buildHBReachTables_hb_iff fps k cur (hFpsSz ▸ hcurLt)).mpr hHbCur
          have : hbEq k cur = true := by simp [hbEq, hReachCur]
          rw [this] at hNotHb; cases hNotHb
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; simp [hbEq] at hNotHbP
        · omega
      exact ih (start + 1) p hkLtP (hFpsSz ▸ hpSz) (by omega) hNotHbP

private theorem src1Wait_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k target : Nat) (hkt : k < target) (htLt : target < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    let eng := fps[k]!.engine
    reachB hbTbl k target = false →
    let p1 := syncSetSrc1Wait initSyncs[target]! eng
    let st1 := if p1.2 = true then (initSyncs.set! target p1.1, true) else (initSyncs, false)
    let res :=
      if (eng == .pe) = true then
        let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[target]!
          (List.range' 0 pre.size 1)
        if cRes.2.1 = true then (cRes.1, true) else st1
      else st1
    res.2 = true := by
  intro fps hbTbl latestPeArr hbEq eng hNotReach
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hkLt : k < pre.size := Nat.lt_trans hkt htLt
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  cases hEng : fps[k]!.engine with
  | ne =>
    have hEngNe : eng = .ne := hEng
    simp only [hEngNe, show (Engine.ne == Engine.pe) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases hW5 : initSyncs[target]!.src1WaitNe5 with
    | false =>
      simp [syncSetSrc1Wait, hW5]
    | true =>
      have hTargetW5 : fps[target]!.sync.src1WaitNe5 = true := by
        rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW5
      have hHb : HB fps k target :=
        waitNe5_implies_hb_all_prior_ne fps k target hkt (hFpsSz ▸ htLt) hEng hTargetW5
      have hR : reachB hbTbl k target = true :=
        (Vane.Proofs.buildHBReachTables_hb_iff fps k target (hFpsSz ▸ htLt)).mpr hHb
      rw [hR] at hNotReach; cases hNotReach
  | pe =>
    have hEngPe : eng = .pe := hEng
    have hkPrePe : pre[k]!.task.engine = .pe := by
      rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at hEng; exact hEng
    simp only [hEngPe, show (Engine.pe == Engine.pe) = true from rfl, ↓reduceIte]
    cases hW22 : initSyncs[target]!.src1WaitPe22 with
    | false =>
      have hP1 : syncSetSrc1Wait initSyncs[target]! .pe =
          ({ initSyncs[target]! with src1WaitPe22 := true, src1HandoffPe := false }, true) := by
        simp [syncSetSrc1Wait, hW22]
      simp only [hP1, ↓reduceIte]
      split <;> rfl
    | true =>
      have hP1 : syncSetSrc1Wait initSyncs[target]! .pe = (initSyncs[target]!, false) := by
        simp [syncSetSrc1Wait, hW22]
      simp only [hP1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpT, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe target k hkt (hFpsSz ▸ hkLt) hEng
      have hLatT : latestPeArr[target]! = some p := by
        rw [hLat target (hFpsSz ▸ htLt), hpEq]
      have hTargetW22 : fps[target]!.sync.src1WaitPe22 = true := by
        rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW22
      have hHbStep : HB fps p target :=
        waitPe22_implies_hb_latest_pe fps p target (hFpsSz ▸ htLt) hpEq hTargetW22
      have hNotHbP : hbEq k p = false := by
        cases hP : hbEq k p with
        | false => rfl
        | true =>
          have hHbT : HB fps k target := by
            simp only [hbEq, Bool.or_eq_true, beq_iff_eq] at hP
            rcases hP with rfl | hReachP
            · exact hHbStep
            · exact Relation.TransGen.trans
                ((Vane.Proofs.buildHBReachTables_hb_iff fps k p hpSz).mp hReachP) hHbStep
          have hRT : reachB hbTbl k target = true :=
            (Vane.Proofs.buildHBReachTables_hb_iff fps k target (hFpsSz ▸ htLt)).mpr hHbT
          rw [hRT] at hNotReach; cases hNotReach
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; simp [hbEq] at hNotHbP
        · omega
      rw [hLatT]
      have hProg := cascadePeChainLoop_progress pre initSyncs hInv k hkLt hkPrePe
        pre.size 0 p hkLtP (hFpsSz ▸ hpSz) (by omega) hNotHbP
      rw [hProg]; rfl

private theorem src1Wait_vSrc1_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k i : Nat) (hki : k < i) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    let eng := fps[k]!.engine
    vSrc1Wait5 fps hbEq k i = false →
    vSrc1Wait22 fps[i]! hbEq latestPeArr[i]! k = false →
    let p1 := syncSetSrc1Wait initSyncs[i]! eng
    let st1 := if p1.2 = true then (initSyncs.set! i p1.1, true) else (initSyncs, false)
    let res :=
      if (eng == .pe) = true then
        let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[i]!
          (List.range' 0 pre.size 1)
        if cRes.2.1 = true then (cRes.1, true) else st1
      else st1
    res.2 = true := by
  intro fps hbTbl latestPeArr hbEq eng hNoW5 hNoW22
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hkLt : k < pre.size := Nat.lt_trans hki hiLt
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  cases hEng : fps[k]!.engine with
  | ne =>
    have hEngNe : eng = .ne := hEng
    simp only [hEngNe, show (Engine.ne == Engine.pe) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases hW5 : initSyncs[i]!.src1WaitNe5 with
    | false => simp [syncSetSrc1Wait, hW5]
    | true =>
      have hiW5 : fps[i]!.sync.src1WaitNe5 = true := by
        rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hW5
      unfold vSrc1Wait5 at hNoW5
      simp [hiW5, hEng, engine_beq_self] at hNoW5
  | pe =>
    have hEngPe : eng = .pe := hEng
    have hkPrePe : pre[k]!.task.engine = .pe := by
      rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at hEng; exact hEng
    simp only [hEngPe, show (Engine.pe == Engine.pe) = true from rfl, ↓reduceIte]
    cases hW22 : initSyncs[i]!.src1WaitPe22 with
    | false =>
      have hP1 : syncSetSrc1Wait initSyncs[i]! .pe =
          ({ initSyncs[i]! with src1WaitPe22 := true, src1HandoffPe := false }, true) := by
        simp [syncSetSrc1Wait, hW22]
      simp only [hP1, ↓reduceIte]
      split <;> rfl
    | true =>
      have hP1 : syncSetSrc1Wait initSyncs[i]! .pe = (initSyncs[i]!, false) := by
        simp [syncSetSrc1Wait, hW22]
      simp only [hP1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpI, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe i k hki (hFpsSz ▸ hkLt) hEng
      have hLatI : latestPeArr[i]! = some p := by
        rw [hLat i (hFpsSz ▸ hiLt), hpEq]
      have hiW22 : fps[i]!.sync.src1WaitPe22 = true := by
        rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hW22
      unfold vSrc1Wait22 at hNoW22
      rw [hiW22, hLatI] at hNoW22
      simp only [Bool.true_and] at hNoW22
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; simp [hbEq] at hNoW22
        · omega
      rw [hLatI]
      have hProg := cascadePeChainLoop_progress pre initSyncs hInv k hkLt hkPrePe
        pre.size 0 p hkLtP (hFpsSz ▸ hpSz) (by omega) hNoW22
      rw [hProg]; rfl

private theorem src2Wait_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k i : Nat) (hki : k < i) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    let eng := fps[k]!.engine
    vSrc2Wait5 fps hbEq k i = false →
    vSrc2Wait22 fps[i]! hbEq latestPeArr[i]! k = false →
    let p1 := syncSetSrc2Wait initSyncs[i]! eng
    let st1 := if p1.2 = true then (initSyncs.set! i p1.1, true) else (initSyncs, false)
    let res :=
      if (eng == .pe) = true then
        let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[i]!
          (List.range' 0 pre.size 1)
        if cRes.2.1 = true then (cRes.1, true) else st1
      else st1
    res.2 = true := by
  intro fps hbTbl latestPeArr hbEq eng hNoW5 hNoW22
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hkLt : k < pre.size := Nat.lt_trans hki hiLt
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  cases hEng : fps[k]!.engine with
  | ne =>
    have hEngNe : eng = .ne := hEng
    simp only [hEngNe, show (Engine.ne == Engine.pe) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases hW5 : initSyncs[i]!.src2WaitNe5 with
    | false => simp [syncSetSrc2Wait, hW5]
    | true =>
      have hiW5 : fps[i]!.sync.src2WaitNe5 = true := by
        rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hW5
      unfold vSrc2Wait5 at hNoW5
      simp [hiW5, hEng, engine_beq_self] at hNoW5
  | pe =>
    have hEngPe : eng = .pe := hEng
    have hkPrePe : pre[k]!.task.engine = .pe := by
      rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at hEng; exact hEng
    simp only [hEngPe, show (Engine.pe == Engine.pe) = true from rfl, ↓reduceIte]
    cases hW22 : initSyncs[i]!.src2WaitPe22 with
    | false =>
      have hP1 : syncSetSrc2Wait initSyncs[i]! .pe =
          ({ initSyncs[i]! with src2WaitPe22 := true }, true) := by
        simp [syncSetSrc2Wait, hW22]
      simp only [hP1, ↓reduceIte]
      split <;> rfl
    | true =>
      have hP1 : syncSetSrc2Wait initSyncs[i]! .pe = (initSyncs[i]!, false) := by
        simp [syncSetSrc2Wait, hW22]
      simp only [hP1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpI, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe i k hki (hFpsSz ▸ hkLt) hEng
      have hLatI : latestPeArr[i]! = some p := by
        rw [hLat i (hFpsSz ▸ hiLt), hpEq]
      have hiW22 : fps[i]!.sync.src2WaitPe22 = true := by
        rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hW22
      unfold vSrc2Wait22 at hNoW22
      rw [hiW22, hLatI] at hNoW22
      simp only [Bool.true_and] at hNoW22
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; simp [hbEq] at hNoW22
        · omega
      rw [hLatI]
      have hProg := cascadePeChainLoop_progress pre initSyncs hInv k hkLt hkPrePe
        pre.size 0 p hkLtP (hFpsSz ▸ hpSz) (by omega) hNoW22
      rw [hProg]; rfl

private theorem cascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k target : Nat) (htarget : target < pre.size) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        let cRes := cascadePeChainLoop hbEq latestPeArr k st.1 false latestPeArr[target]!
          (List.range' 0 pre.size 1)
        if cRes.2.1 = true then (cRes.1, true) else st) := by
  intro s ch hInv
  dsimp only
  have hInitCur : ∀ c, latestPeArr[target]! = some c → c < pre.size := by
    intro c hc
    rw [hLat target htarget] at hc
    have := vLatestEngBefore_spec fps .pe target c hc
    omega
  have hC := cascadePeChainLoop_mono pre fps hbEq latestPeArr hLat k
    (List.range' 0 pre.size 1) s false latestPeArr[target]! hInv hInitCur
  obtain ⟨hInv', hMono', hMeas', _, hInc', _⟩ := hC
  cases hB : (cascadePeChainLoop hbEq latestPeArr k s false latestPeArr[target]!
      (List.range' 0 pre.size 1)).2.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
      (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => trivial)⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨hInv', hMono', hMeas', (fun _ => trivial), (fun _ _ => hInc' rfl hB),
      (fun _ hf => by cases hf)⟩

private theorem src1WaitWithCascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        let p1 := syncSetSrc1Wait st.1[target]! eng
        let st1 := if p1.2 = true then (st.1.set! target p1.1, true) else st
        if (eng == .pe) = true then
          let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[target]!
            (List.range' 0 pre.size 1)
          if cRes.2.1 = true then (cRes.1, true) else st1
        else st1) := by
  have h1 := setSrc1Wait_monoStep pre target htarget eng
  cases eng with
  | ne =>
    simpa [show (Engine.ne == Engine.pe) = false from rfl] using h1
  | pe =>
    simpa [show (Engine.pe == Engine.pe) = true from rfl] using
      monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans) h1
        (cascade_monoStep pre fps hbEq latestPeArr hLat k target htarget)

private theorem src2WaitWithCascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        let p1 := syncSetSrc2Wait st.1[target]! eng
        let st1 := if p1.2 = true then (st.1.set! target p1.1, true) else st
        if (eng == .pe) = true then
          let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[target]!
            (List.range' 0 pre.size 1)
          if cRes.2.1 = true then (cRes.1, true) else st1
        else st1) := by
  have h1 := setSrc2Wait_monoStep pre target htarget eng
  cases eng with
  | ne =>
    simpa [show (Engine.ne == Engine.pe) = false from rfl] using h1
  | pe =>
    simpa [show (Engine.pe == Engine.pe) = true from rfl] using
      monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans) h1
        (cascade_monoStep pre fps hbEq latestPeArr hLat k target htarget)

private theorem id_monoStep (pre : Array PreparedEmitTask) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) id := by
  intro s ch hInv
  exact ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id,
    (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩

-- ----------------------------------------------------------------------------
-- `syncStep` monotonicity, invariant preservation, and progress
-- ----------------------------------------------------------------------------

/-- Pure leaf transition for a single DRAM access pair `(a, b)` in `syncStep`. -/
private def syncDramPairStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i k : Nat) (a b : VerifiedDramAccess) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let hbEq := fun x y => x == y || reachB hbTbl x y
  if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b then
      if b.port == .kernel then
        match fps[i]!.extProducerTask with
        | some p =>
          if k < p then
            let p1 := syncSetSrc1Wait st.1[p]! fps[k]!.engine
            let st1 := if p1.2 then (st.1.set! p p1.1, true) else st
            if fps[k]!.engine == .pe then
              let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[p]! (List.range' 0 pre.size 1)
              if cRes.2.1 then (cRes.1, true) else st1
            else st1
          else st
        | none => st
      else if fps[i]!.engine == .ne && b.port == .src1Dma then
        let wantDepKind := syncDramWantDepKind pre fps[i]! i b
        if vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! then
          let st1 :=
            if st.1[i]!.src1DepKind != wantDepKind || st.1[i]!.src1DepDist != 0 then
              (st.1.set! i { st.1[i]! with src1DepKind := wantDepKind, src1DepDist := 0 }, true)
            else st
          if !hbEq k (i - 1) then
            let p1 := syncSetSrc1Wait st1.1[i - 1]! fps[k]!.engine
            let st2 := if p1.2 then (st1.1.set! (i - 1) p1.1, true) else st1
            if fps[k]!.engine == .pe then
              let cRes := cascadePeChainLoop hbEq latestPeArr k st2.1 false latestPeArr[i - 1]! (List.range' 0 pre.size 1)
              if cRes.2.1 then (cRes.1, true) else st2
            else st2
          else st1
        else
          let st1 :=
            if st.1[i]!.src1DepKind != wantDepKind then
              let j := if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
              (st.1.set! i { st.1[i]! with src1DepKind := wantDepKind, src1DepDist := min 15 (i - j - 1) }, true)
            else st
          let p1 := syncSetSrc1Wait st1.1[i]! fps[k]!.engine
          let st2 := if p1.2 then (st1.1.set! i p1.1, true) else st1
          if fps[k]!.engine == .pe then
            let cRes := cascadePeChainLoop hbEq latestPeArr k st2.1 false latestPeArr[i]! (List.range' 0 pre.size 1)
            if cRes.2.1 then (cRes.1, true) else st2
          else st2
      else if fps[i]!.engine == .pe && b.port == .src2Dma then
        let p1 := syncSetSrc2Wait st.1[i]! fps[k]!.engine
        let st1 := if p1.2 then (st.1.set! i p1.1, true) else st
        if fps[k]!.engine == .pe then
          let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[i]! (List.range' 0 pre.size 1)
          if cRes.2.1 then (cRes.1, true) else st1
        else st1
      else
        let p1 := syncSetSrc1Wait st.1[i]! fps[k]!.engine
        let st1 := if p1.2 then (st.1.set! i p1.1, true) else st
        if fps[k]!.engine == .pe then
          let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[i]! (List.range' 0 pre.size 1)
          if cRes.2.1 then (cRes.1, true) else st1
        else st1
    else st
  else st

/-- Pure leaf transition for a single L2 access pair `(a, b)` in `syncStep`. -/
private def syncL2PairStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl hblTbl : Array (Array Bool)) (latestNeArr latestPeArr : Array (Option Nat))
    (i k : Nat) (a b : VerifiedL2Access) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let hbEq := fun x y => x == y || reachB hbTbl x y
  if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncL2PairSatisfied fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a b then
      if fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
        let p1 := syncSetSrc2Wait st.1[i]! fps[k]!.engine
        let st1 := if p1.2 then (st.1.set! i p1.1, true) else st
        if fps[k]!.engine == .pe then
          let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[i]! (List.range' 0 pre.size 1)
          if cRes.2.1 then (cRes.1, true) else st1
        else st1
      else
        let p1 := syncSetSrc1Wait st.1[i]! fps[k]!.engine
        let st1 := if p1.2 then (st.1.set! i p1.1, true) else st
        if fps[k]!.engine == .pe then
          let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[i]! (List.range' 0 pre.size 1)
          if cRes.2.1 then (cRes.1, true) else st1
        else st1
    else st
  else st

/-- Pure leaf transition for a single `BufferDonation` in `syncStep`. -/
private def syncDonationStep
    (pre : Array PreparedEmitTask)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i : Nat) (d : BufferDonation) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let hbEq := fun x y => x == y || reachB hbTbl x y
  if d.firstWriteTask == i && d.lastReadTask < i then
    if !syncDonationSatisfied hbTbl d then
      let eng := pre[d.lastReadTask]!.task.engine
      let p1 := syncSetSrc1Wait st.1[i]! eng
      let st1 := if p1.2 then (st.1.set! i p1.1, true) else st
      if eng == .pe then
        let cRes := cascadePeChainLoop hbEq latestPeArr d.lastReadTask st1.1 false latestPeArr[i]! (List.range' 0 pre.size 1)
        if cRes.2.1 then (cRes.1, true) else st1
      else st1
    else st
  else st

/-- Pure leaf transition for a single all-pairs `BufferDonation` conflict `(k, i)` in `syncStep`. -/
private def syncDonationPairStep
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i k : Nat) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let hbEq := fun x y => x == y || reachB hbTbl x y
  if syncDonationPairConflict donations fps[k]! fps[i]! then
    if !reachB hbTbl k i then
      let eng := fps[k]!.engine
      let p1 := syncSetSrc1Wait st.1[i]! eng
      let st1 := if p1.2 then (st.1.set! i p1.1, true) else st
      if eng == .pe then
        let cRes := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[i]! (List.range' 0 pre.size 1)
        if cRes.2.1 then (cRes.1, true) else st1
      else st1
    else st
  else st

private theorem syncDramPairStep_monoStep
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) (hValid : SyncPreValid pre donations)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedDramAccess)
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (syncDramPairStep pre fps hbTbl latestPeArr i k a b) := by
  intro fps hbTbl latestPeArr
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hkLt : k < pre.size := Nat.lt_trans hki hiLt
  have hLatPe : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t :=
    fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t (hFpsSz ▸ ht)
  let hbEq := fun x y => x == y || reachB hbTbl x y
  unfold syncDramPairStep
  dsimp only
  by_cases hConf : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true
  · simp only [hConf, ↓reduceIte]
    by_cases hUnsat : (!syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b) = true
    · simp only [hUnsat, ↓reduceIte]
      by_cases hK : (b.port == .kernel) = true
      · simp only [hK, ↓reduceIte]
        have haPre : a ∈ pre[k]!.dramAccesses.toList := by
          rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at haMem; exact haMem
        have hbPre : b ∈ pre[i]!.dramAccesses.toList := by
          rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
        obtain ⟨_, p, hpEq, _, hpLt⟩ := hValid.kernelProducerValid i hiLt k hki a haPre b hbPre
          (barResource_beq_eq hConf.1.1) hConf.1.2 hConf.2 ((dramPort_beq_iff _ _).mp hK)
        have hpFps : fps[i]!.extProducerTask = some p := by
          rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hpEq
        rw [hpFps]
        by_cases hkp : k < p
        · simp only [hkp, ↓reduceIte]
          exact src1WaitWithCascade_monoStep pre fps hbEq latestPeArr hLatPe k p (Nat.lt_trans hpLt hiLt) fps[k]!.engine
        · simp only [hkp, ↓reduceIte]; exact id_monoStep pre
      · simp only [hK, Bool.false_eq_true, ↓reduceIte]
        by_cases hNeS1 : (fps[i]!.engine == .ne && b.port == .src1Dma) = true
        · simp only [hNeS1, ↓reduceIte]
          simp only [Bool.and_eq_true] at hNeS1
          have hiNe : pre[i]!.task.engine = .ne := by
            rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeS1
            exact (engine_beq_iff _ _).mp hNeS1.1
          have hbPre : b ∈ pre[i]!.dramAccesses.toList := by
            rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
          have hWantEq : syncDramWantDepKind pre fps[i]! i b = taskWantDepKind pre i := by
            rw [syncDramWantDepKind_eq_preDramWantDepKind pre initSyncs i hiLt b]
            exact preDramWantDepKind_eq_taskWantDepKind pre donations hValid i hiLt hiNe b hbPre
              ((dramPort_beq_iff _ _).mp hNeS1.2)
          by_cases hRaw : vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true
          · simp only [hRaw, ↓reduceIte]
            have hDep0 := setNeDepZero_monoStep pre i hiLt hiNe _ hWantEq
            by_cases hNoHb : (!hbEq k (i - 1)) = true
            · have hNoHb' : (!(k == i - 1 || reachB hbTbl k (i - 1))) = true := hNoHb
              simp only [hNoHb', ↓reduceIte]
              exact monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans) hDep0
                (src1WaitWithCascade_monoStep pre fps hbEq latestPeArr hLatPe k (i - 1) (by omega) fps[k]!.engine)
            · have hNoHb' : (!(k == i - 1 || reachB hbTbl k (i - 1))) = false := by
                cases hc : (!(k == i - 1 || reachB hbTbl k (i - 1))) <;> simp_all [hbEq]
              simp only [hNoHb', Bool.false_eq_true, ↓reduceIte]
              exact hDep0
          · simp only [hRaw, Bool.false_eq_true, ↓reduceIte]
            let j := if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
            exact monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans)
              (setNeDepDist_monoStep pre i hiLt hiNe _ (min 15 (i - j - 1)) hWantEq)
              (src1WaitWithCascade_monoStep pre fps hbEq latestPeArr hLatPe k i hiLt fps[k]!.engine)
        · simp only [hNeS1, Bool.false_eq_true, ↓reduceIte]
          by_cases hPeS2 : (fps[i]!.engine == .pe && b.port == .src2Dma) = true
          · simp only [hPeS2, ↓reduceIte]
            exact src2WaitWithCascade_monoStep pre fps hbEq latestPeArr hLatPe k i hiLt fps[k]!.engine
          · simp only [hPeS2, Bool.false_eq_true, ↓reduceIte]
            exact src1WaitWithCascade_monoStep pre fps hbEq latestPeArr hLatPe k i hiLt fps[k]!.engine
    · simp only [hUnsat, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre
  · simp only [hConf, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre

private theorem syncL2PairStep_monoStep
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (i k : Nat) (hiLt : i < pre.size)
    (a b : VerifiedL2Access) :
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b) := by
  intro fps tbls lats
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLatPe : ∀ t < pre.size, lats.2[t]! = vLatestEngBefore fps .pe t :=
    fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t (hFpsSz ▸ ht)
  let hbEq := fun x y => x == y || reachB tbls.1 x y
  unfold syncL2PairStep
  dsimp only
  by_cases hConf : ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true
  · simp only [hConf, ↓reduceIte]
    by_cases hUnsat : (!syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b) = true
    · simp only [hUnsat, ↓reduceIte]
      by_cases hPeS2 : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = true
      · simp only [hPeS2, ↓reduceIte]
        exact src2WaitWithCascade_monoStep pre fps hbEq lats.2 hLatPe k i hiLt fps[k]!.engine
      · simp only [hPeS2, Bool.false_eq_true, ↓reduceIte]
        exact src1WaitWithCascade_monoStep pre fps hbEq lats.2 hLatPe k i hiLt fps[k]!.engine
    · simp only [hUnsat, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre
  · simp only [hConf, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre

private theorem syncDonationStep_monoStep
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (i : Nat) (hiLt : i < pre.size) (d : BufferDonation) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (syncDonationStep pre hbTbl latestPeArr i d) := by
  intro fps hbTbl latestPeArr
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLatPe : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t :=
    fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t (hFpsSz ▸ ht)
  let hbEq := fun x y => x == y || reachB hbTbl x y
  unfold syncDonationStep
  dsimp only
  by_cases hAct : (d.firstWriteTask == i && decide (d.lastReadTask < i)) = true
  · simp only [hAct, ↓reduceIte]
    by_cases hUnsat : (!syncDonationSatisfied hbTbl d) = true
    · simp only [hUnsat, ↓reduceIte]
      exact src1WaitWithCascade_monoStep pre fps hbEq latestPeArr hLatPe d.lastReadTask i hiLt
        pre[d.lastReadTask]!.task.engine
    · simp only [hUnsat, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre

private theorem syncDonationPairStep_monoStep
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (initSyncs : Array TaskSyncInfo)
    (i k : Nat) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (syncDonationPairStep pre donations fps hbTbl latestPeArr i k) := by
  intro fps hbTbl latestPeArr
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLatPe : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t :=
    fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t (hFpsSz ▸ ht)
  let hbEq := fun x y => x == y || reachB hbTbl x y
  unfold syncDonationPairStep
  dsimp only
  by_cases hConf : syncDonationPairConflict donations fps[k]! fps[i]! = true
  · simp only [hConf, ↓reduceIte]
    by_cases hUnsat : (!reachB hbTbl k i) = true
    · simp only [hUnsat, ↓reduceIte]
      exact src1WaitWithCascade_monoStep pre fps hbEq latestPeArr hLatPe k i hiLt fps[k]!.engine
    · simp only [hUnsat, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre
  · simp only [hConf, Bool.false_eq_true, ↓reduceIte]; exact id_monoStep pre

private theorem syncDramPairStep_progress
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations) (hInv : SyncLoopInv pre initSyncs)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedDramAccess)
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList)
    (hConf : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true)
    (hUnsat : syncDramPairSatisfied pre (buildSyncFootprints pre initSyncs)
      (buildHBReachTables (buildSyncFootprints pre initSyncs)).1
      (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2[i]! k i a b = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDramPairStep pre fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i k a b
      (initSyncs, false)).2 = true := by
  intro fps
  let hbTbl := (buildHBReachTables fps).1
  let latestPeArr := (vLatestEngArrays fps).2
  let hbEq := fun x y => x == y || reachB hbTbl x y
  have hkLt : k < pre.size := Nat.lt_trans hki hiLt
  unfold syncDramPairStep
  dsimp only
  have hUnsat' : syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat']
  simp only [Bool.not_false, ↓reduceIte]
  unfold syncDramPairSatisfied at hUnsat'
  dsimp only at hUnsat'
  by_cases hK : (b.port == .kernel) = true
  · simp only [hK, ↓reduceIte] at hUnsat' ⊢
    have haPre : a ∈ pre[k]!.dramAccesses.toList := by
      rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at haMem; exact haMem
    have hbPre : b ∈ pre[i]!.dramAccesses.toList := by
      rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
    obtain ⟨_, p, hpEq, hkpLe, hpLt⟩ := hValid.kernelProducerValid i hiLt k hki a haPre b hbPre
      (barResource_beq_eq hConf.1.1) hConf.1.2 hConf.2 ((dramPort_beq_iff _ _).mp hK)
    have hpFps : fps[i]!.extProducerTask = some p := by
      rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hpEq
    rw [hpFps] at hUnsat' ⊢
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnsat'
    have hkp : k < p := by omega
    simp only [hkp, ↓reduceIte]
    exact src1Wait_or_cascade_progress pre initSyncs hInv k p hkp (Nat.lt_trans hpLt hiLt) hUnsat'.2
  · simp only [hK, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
    by_cases hNeS1 : (fps[i]!.engine == .ne && b.port == .src1Dma) = true
    · simp only [hNeS1, ↓reduceIte] at hUnsat' ⊢
      let wantDepKind := syncDramWantDepKind pre fps[i]! i b
      have hiSync : fps[i]!.sync = initSyncs[i]! := by
        rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
      by_cases hRaw : vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true
      · simp only [hRaw, ↓reduceIte] at hUnsat' ⊢
        by_cases hDepNeed : (initSyncs[i]!.src1DepKind != wantDepKind || initSyncs[i]!.src1DepDist != 0) = true
        · have hDepNeed' : (initSyncs[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b ||
              initSyncs[i]!.src1DepDist != 0) = true := hDepNeed
          simp only [hDepNeed', ↓reduceIte]
          by_cases hNoHb : (!(k == i - 1 || reachB (buildHBReachTables fps).1 k (i - 1))) = true
          · simp only [hNoHb, ↓reduceIte]
            have hMono := src1WaitWithCascade_monoStep pre fps hbEq latestPeArr
              (fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t ((buildSyncFootprints_size pre initSyncs) ▸ ht))
              k (i - 1) (by omega) fps[k]!.engine
            have hDep0 := setNeDepZero_monoStep pre i hiLt
              (by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeS1
                  simp only [Bool.and_eq_true] at hNeS1; exact (engine_beq_iff _ _).mp hNeS1.1)
              wantDepKind
              (by dsimp only [wantDepKind]
                  rw [syncDramWantDepKind_eq_preDramWantDepKind pre initSyncs i hiLt b]
                  simp only [Bool.and_eq_true] at hNeS1
                  have hiNe : pre[i]!.task.engine = .ne := by
                    rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeS1
                    exact (engine_beq_iff _ _).mp hNeS1.1
                  have hbPre : b ∈ pre[i]!.dramAccesses.toList := by
                    rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
                  exact preDramWantDepKind_eq_taskWantDepKind pre donations hValid i hiLt hiNe b hbPre
                    ((dramPort_beq_iff _ _).mp hNeS1.2))
            have hInv1 := (hDep0 initSyncs false hInv).1
            dsimp only at hInv1
            rw [hDepNeed] at hInv1
            simp only [↓reduceIte] at hInv1
            exact (hMono _ true hInv1).2.2.2.1 rfl
          · have hNoHbF : (!(k == i - 1 || reachB (buildHBReachTables fps).1 k (i - 1))) = false := by
              cases hc : (!(k == i - 1 || reachB (buildHBReachTables fps).1 k (i - 1))) <;> simp_all
            simp only [hNoHbF, Bool.false_eq_true, ↓reduceIte]
        · have hDepNeedF : (initSyncs[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b ||
              initSyncs[i]!.src1DepDist != 0) = false := by
            cases hc : (initSyncs[i]!.src1DepKind != wantDepKind || initSyncs[i]!.src1DepDist != 0) <;> simp_all [wantDepKind]
          simp only [hDepNeedF, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDepNeedF
          have hDkEq : fps[i]!.sync.src1DepKind = wantDepKind := by rw [hiSync]; exact hDepNeedF.1
          have hDist0 : fps[i]!.sync.src1DepDist = 0 := by rw [hiSync]; exact hDepNeedF.2
          have hDepOk : (if (b.resource == .scratch && a.isWrite && !b.isWrite) = true then
              fps[i]!.sync.src1DepKind == syncDramWantDepKind pre fps[i]! i b else true) = true := by
            split <;> simp [hDkEq, wantDepKind]
          rw [hDepOk] at hUnsat'
          have hDkB : (fps[i]!.sync.src1DepKind == syncDramWantDepKind pre fps[i]! i b) = true := by
            simp [hDkEq, wantDepKind]
          have hDistB : (fps[i]!.sync.src1DepDist == 0) = true := by simp [hDist0]
          rw [hDkB, hDistB] at hUnsat'
          simp only [Bool.true_and, Bool.or_eq_false_iff] at hUnsat'
          have hReachF : reachB (buildHBReachTables fps).1 k (i - 1) = false := hUnsat'.2.2
          have hNotHb : (!(k == i - 1 || reachB (buildHBReachTables fps).1 k (i - 1))) = true := by
            simp [hUnsat'.2.1, hReachF]
          simp only [hNotHb, ↓reduceIte]
          have hNe : k ≠ i - 1 := beq_eq_false_iff_ne.mp hUnsat'.2.1
          exact src1Wait_or_cascade_progress pre initSyncs hInv k (i - 1) (by omega) (by omega) hReachF
      · simp only [hRaw, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
        by_cases hDepNeed : (initSyncs[i]!.src1DepKind != wantDepKind) = true
        · have hDepNeed' : (initSyncs[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b) = true := hDepNeed
          simp only [hDepNeed', ↓reduceIte]
          have hMono := src1WaitWithCascade_monoStep pre fps hbEq latestPeArr
            (fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t ((buildSyncFootprints_size pre initSyncs) ▸ ht))
            k i hiLt fps[k]!.engine
          have hDepD := setNeDepDist_monoStep pre i hiLt
            (by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeS1
                simp only [Bool.and_eq_true] at hNeS1; exact (engine_beq_iff _ _).mp hNeS1.1)
            wantDepKind (min 15 (i - (if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k) - 1))
            (by dsimp only [wantDepKind]
                rw [syncDramWantDepKind_eq_preDramWantDepKind pre initSyncs i hiLt b]
                simp only [Bool.and_eq_true] at hNeS1
                have hiNe : pre[i]!.task.engine = .ne := by
                  rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeS1
                  exact (engine_beq_iff _ _).mp hNeS1.1
                have hbPre : b ∈ pre[i]!.dramAccesses.toList := by
                  rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
                exact preDramWantDepKind_eq_taskWantDepKind pre donations hValid i hiLt hiNe b hbPre
                  ((dramPort_beq_iff _ _).mp hNeS1.2))
          have hInv1 := (hDepD initSyncs false hInv).1
          dsimp only at hInv1
          rw [hDepNeed] at hInv1
          simp only [↓reduceIte] at hInv1
          exact (hMono _ true hInv1).2.2.2.1 rfl
        · have hDepNeedF : (initSyncs[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b) = false := by
            cases hc : (initSyncs[i]!.src1DepKind != wantDepKind) <;> simp_all [wantDepKind]
          simp only [hDepNeedF, Bool.false_eq_true, ↓reduceIte]
          have hDkEq : fps[i]!.sync.src1DepKind = wantDepKind := by
            rw [hiSync]; simpa [bne_eq_false_iff_eq] using hDepNeedF
          have hDepOk : (if (b.resource == .scratch && a.isWrite && !b.isWrite) = true then
              fps[i]!.sync.src1DepKind == syncDramWantDepKind pre fps[i]! i b else true) = true := by
            split <;> simp [hDkEq, wantDepKind]
          rw [hDepOk] at hUnsat'
          simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_false, Bool.false_and] at hUnsat'
          exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.1
    · simp only [hNeS1, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
      by_cases hPeS2 : (fps[i]!.engine == .pe && b.port == .src2Dma) = true
      · simp only [hPeS2, ↓reduceIte] at hUnsat' ⊢
        simp only [Bool.or_eq_false_iff] at hUnsat'
        exact src2Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.2 hUnsat'.1.2
      · simp only [hPeS2, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
        have hNotHb : reachB hbTbl k i = false := by
          split at hUnsat'
          · simp only [Bool.or_eq_false_iff] at hUnsat'; exact hUnsat'.1
          · exact hUnsat'
        exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hNotHb

private theorem syncL2PairStep_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedL2Access)
    (hConf : ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true)
    (hUnsat : syncL2PairSatisfied (buildSyncFootprints pre initSyncs)
      (buildHBReachTables (buildSyncFootprints pre initSyncs)).1
      (buildHBReachTables (buildSyncFootprints pre initSyncs)).2
      (vLatestEngArrays (buildSyncFootprints pre initSyncs)).1[i]!
      (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2[i]! k i a b = false) :
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (initSyncs, false)).2 = true := by
  intro fps tbls lats
  unfold syncL2PairStep
  dsimp only
  have hUnsat' : syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat']
  simp only [Bool.not_false, ↓reduceIte]
  unfold syncL2PairSatisfied vL2PairOrdered at hUnsat'
  dsimp only at hUnsat'
  by_cases hPeS2 : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = true
  · simp only [hPeS2, ↓reduceIte] at hUnsat' ⊢
    simp only [Bool.or_eq_false_iff] at hUnsat'
    exact src2Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.1.1.2 hUnsat'.1.1.1
  · simp only [hPeS2, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
    by_cases hStg : (b.role == .src1Stage && a.role == .resStage) = true
    · simp only [hStg, ↓reduceIte] at hUnsat'
      simp only [Bool.or_eq_false_iff] at hUnsat'
      exact src1Wait_vSrc1_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.1 hUnsat'.2
    · simp only [hStg, Bool.false_eq_true, ↓reduceIte] at hUnsat'
      by_cases hARes : (a.role == .resStage) = true
      · simp only [hARes, ↓reduceIte] at hUnsat'
        exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'
      · simp only [hARes, Bool.false_eq_true, ↓reduceIte] at hUnsat'
        simp only [Bool.or_eq_false_iff] at hUnsat'
        have hNotHb : reachB tbls.1 k i = false := by
          cases hR : reachB tbls.1 k i with
          | false => rfl
          | true =>
            have hHbl := buildHBReachTables_hb_imp_hbl fps k i hR
            rw [hHbl] at hUnsat'
            cases hUnsat'.1.1
        exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hNotHb

private theorem syncDonationStep_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (i : Nat) (hiLt : i < pre.size) (d : BufferDonation)
    (hFirst : d.firstWriteTask = i) (hOrd : d.lastReadTask < i)
    (hUnsat : syncDonationSatisfied (buildHBReachTables (buildSyncFootprints pre initSyncs)).1 d = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDonationStep pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i d
      (initSyncs, false)).2 = true := by
  intro fps
  unfold syncDonationStep
  dsimp only
  have hAct : (d.firstWriteTask == i && decide (d.lastReadTask < i)) = true := by
    simp [hFirst, hOrd]
  have hUnsat' : syncDonationSatisfied (buildHBReachTables fps).1 d = false := hUnsat
  rw [hAct, hUnsat']
  simp only [Bool.not_false, ↓reduceIte]
  unfold syncDonationSatisfied at hUnsat'
  rw [hFirst] at hUnsat'
  have hEngEq : pre[d.lastReadTask]!.task.engine = fps[d.lastReadTask]!.engine := by
    rw [buildSyncFootprints_getElem! pre initSyncs d.lastReadTask (Nat.lt_trans hOrd hiLt)]
  rw [hEngEq]
  exact src1Wait_or_cascade_progress pre initSyncs hInv d.lastReadTask i hOrd hiLt hUnsat'

private theorem syncDonationPairStep_progress
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (hConf : syncDonationPairConflict donations
      (buildSyncFootprints pre initSyncs)[k]! (buildSyncFootprints pre initSyncs)[i]! = true)
    (hUnsat : reachB (buildHBReachTables (buildSyncFootprints pre initSyncs)).1 k i = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDonationPairStep pre donations fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i k
      (initSyncs, false)).2 = true := by
  intro fps
  unfold syncDonationPairStep
  dsimp only
  have hConf' : syncDonationPairConflict donations fps[k]! fps[i]! = true := hConf
  have hUnsat' : reachB (buildHBReachTables fps).1 k i = false := hUnsat
  rw [hConf', hUnsat']
  simp only [Bool.not_false, ↓reduceIte]
  exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'

private theorem syncStep_cascade_abstract
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (hCasc : ∀ s0 k target, casc s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1))
    (s0 : Array TaskSyncInfo) (ch0 : Bool) (k target : Nat) (eng : Engine)
    (p : TaskSyncInfo × Bool) :
    (if p.2 = true then
      if (eng == .pe) = true then
        if (casc (s0.set! target p.1) k target).2 = true then
          ForInStep.yield ((casc (s0.set! target p.1) k target).1, true)
        else ForInStep.yield (s0.set! target p.1, true)
      else ForInStep.yield (s0.set! target p.1, true)
    else
      if (eng == .pe) = true then
        if (casc s0 k target).2 = true then
          ForInStep.yield ((casc s0 k target).1, true)
        else ForInStep.yield (s0, ch0)
      else ForInStep.yield (s0, ch0)) =
    ForInStep.yield (
      let hbEq := fun a b => a == b || reachB hbTbl a b
      let st1 := if p.2 = true then (s0.set! target p.1, true) else (s0, ch0)
      if (eng == .pe) = true then
        let c := cascadePeChainLoop hbEq latestPeArr k st1.1 false latestPeArr[target]! (List.range' 0 pre.size 1)
        if c.2.1 = true then (c.1, true) else st1
      else st1) := by
  cases p.2 <;> cases (eng == .pe) <;> simp only [Bool.false_eq_true, ↓reduceIte, hCasc]
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k (s0.set! target p.1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl

private theorem syncStep_dramInner_eq
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (hCasc : ∀ s0 k target, casc s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1))
    (i k : Nat) (a b : VerifiedDramAccess) (st3 : Array TaskSyncInfo × Bool) :
    let hbEq := fun x y => x == y || reachB hbTbl x y
    let runCas := fun (s0 : Array TaskSyncInfo) (ch0 : Bool) (k0 target : Nat) (eng : Engine) (p : TaskSyncInfo × Bool) =>
      if p.2 = true then
        if (eng == .pe) = true then
          if (casc (s0.set! target p.1) k0 target).2 = true then
            ForInStep.yield ((casc (s0.set! target p.1) k0 target).1, true)
          else ForInStep.yield (s0.set! target p.1, true)
        else ForInStep.yield (s0.set! target p.1, true)
      else
        if (eng == .pe) = true then
          if (casc s0 k0 target).2 = true then
            ForInStep.yield ((casc s0 k0 target).1, true)
          else ForInStep.yield (s0, ch0)
        else ForInStep.yield (s0, ch0)
    (if (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true then
      if (!syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b) = true then
        if (b.port == .kernel) = true then
          if let some p := fps[i]!.extProducerTask then
            if k < p then runCas st3.1 st3.2 k p fps[k]!.engine (syncSetSrc1Wait st3.1[p]! fps[k]!.engine)
            else ForInStep.yield st3
          else ForInStep.yield st3
        else if (fps[i]!.engine == .ne && b.port == .src1Dma) = true then
          let wantKind := syncDramWantDepKind pre fps[i]! i b
          if vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true then
            let cur := st3.1[i]!
            if (cur.src1DepKind != wantKind || cur.src1DepDist != 0) = true then
              let s1 := st3.1.set! i { cur with src1DepKind := wantKind, src1DepDist := 0 }
              if (!hbEq k (i - 1)) = true then
                runCas s1 true k (i - 1) fps[k]!.engine (syncSetSrc1Wait s1[i - 1]! fps[k]!.engine)
              else ForInStep.yield (s1, true)
            else
              if (!hbEq k (i - 1)) = true then
                runCas st3.1 st3.2 k (i - 1) fps[k]!.engine (syncSetSrc1Wait st3.1[i - 1]! fps[k]!.engine)
              else ForInStep.yield st3
          else
            let cur := st3.1[i]!
            if (cur.src1DepKind != wantKind) = true then
              let j := if (b.resource == .scratch) = true then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
              let dist := min 15 (i - j - 1)
              let s1 := st3.1.set! i { cur with src1DepKind := wantKind, src1DepDist := dist }
              runCas s1 true k i fps[k]!.engine (syncSetSrc1Wait s1[i]! fps[k]!.engine)
            else
              runCas st3.1 st3.2 k i fps[k]!.engine (syncSetSrc1Wait st3.1[i]! fps[k]!.engine)
        else if (fps[i]!.engine == .pe && b.port == .src2Dma) = true then
          runCas st3.1 st3.2 k i fps[k]!.engine (syncSetSrc2Wait st3.1[i]! fps[k]!.engine)
        else
          runCas st3.1 st3.2 k i fps[k]!.engine (syncSetSrc1Wait st3.1[i]! fps[k]!.engine)
      else ForInStep.yield st3
    else ForInStep.yield st3) =
    ForInStep.yield (syncDramPairStep pre fps hbTbl latestPeArr i k a b st3) := by
  intro hbEq runCas
  have hCas := fun s0 ch0 k0 target eng p => syncStep_cascade_abstract pre hbTbl latestPeArr casc hCasc s0 ch0 k0 target eng p
  dsimp only [syncDramPairStep]
  cases (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi)
  · rfl
  · simp only [↓reduceIte]
    cases (!syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b)
    · rfl
    · simp only [↓reduceIte]
      cases (b.port == .kernel)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (fps[i]!.engine == .ne && b.port == .src1Dma)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (fps[i]!.engine == .pe && b.port == .src2Dma)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hCas st3.1 st3.2 k i _ _
          · simp only [↓reduceIte]; exact hCas st3.1 st3.2 k i _ _
        · simp only [↓reduceIte]
          cases vSrc1DramReadsFromWrite fps[i - 1]! fps[i]!
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (st3.1[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hCas st3.1 st3.2 k i _ _
            · simp only [↓reduceIte]; exact hCas _ true k i _ _
          · simp only [↓reduceIte]
            cases (st3.1[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b || st3.1[i]!.src1DepDist != 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (!hbEq k (i - 1))
              · rfl
              · simp only [↓reduceIte]; exact hCas st3.1 st3.2 k (i - 1) _ _
            · simp only [↓reduceIte]
              cases (!hbEq k (i - 1))
              · rfl
              · simp only [↓reduceIte]; exact hCas _ true k (i - 1) _ _
      · simp only [↓reduceIte]
        cases fps[i]!.extProducerTask with
        | none => rfl
        | some p =>
          by_cases hkp : k < p
          · simp only [hkp, ↓reduceIte]; exact hCas st3.1 st3.2 k p _ _
          · simp only [hkp, ↓reduceIte]

private theorem syncStep_l2Inner_eq
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl hblTbl : Array (Array Bool)) (latestNeArr latestPeArr : Array (Option Nat))
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (hCasc : ∀ s0 k target, casc s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1))
    (i k : Nat) (a b : VerifiedL2Access) (st3 : Array TaskSyncInfo × Bool) :
    let runCas := fun (s0 : Array TaskSyncInfo) (ch0 : Bool) (k0 target : Nat) (eng : Engine) (p : TaskSyncInfo × Bool) =>
      if p.2 = true then
        if (eng == .pe) = true then
          if (casc (s0.set! target p.1) k0 target).2 = true then
            ForInStep.yield ((casc (s0.set! target p.1) k0 target).1, true)
          else ForInStep.yield (s0.set! target p.1, true)
        else ForInStep.yield (s0.set! target p.1, true)
      else
        if (eng == .pe) = true then
          if (casc s0 k0 target).2 = true then
            ForInStep.yield ((casc s0 k0 target).1, true)
          else ForInStep.yield (s0, ch0)
        else ForInStep.yield (s0, ch0)
    (if ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true then
      if (!syncL2PairSatisfied fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a b) = true then
        if (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = true then
          runCas st3.1 st3.2 k i fps[k]!.engine (syncSetSrc2Wait st3.1[i]! fps[k]!.engine)
        else
          runCas st3.1 st3.2 k i fps[k]!.engine (syncSetSrc1Wait st3.1[i]! fps[k]!.engine)
      else ForInStep.yield st3
    else ForInStep.yield st3) =
    ForInStep.yield (syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b st3) := by
  intro runCas
  dsimp only [syncL2PairStep]
  cases ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi)
  · rfl
  · simp only [↓reduceIte]
    cases (!syncL2PairSatisfied fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a b)
    · rfl
    · simp only [↓reduceIte]
      cases (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2))
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact syncStep_cascade_abstract pre hbTbl latestPeArr casc hCasc st3.1 st3.2 k i _ _
      · simp only [↓reduceIte]; exact syncStep_cascade_abstract pre hbTbl latestPeArr casc hCasc st3.1 st3.2 k i _ _

private theorem syncStep_donPairInner_eq
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (fps : Array VerifiedTaskFootprint) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (hCasc : ∀ s0 k target, casc s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1))
    (i k : Nat) (st2 : Array TaskSyncInfo × Bool) :
    (if syncDonationPairConflict donations fps[k]! fps[i]! = true then
      if (!reachB hbTbl k i) = true then
        let p := syncSetSrc1Wait st2.1[i]! fps[k]!.engine
        if p.2 = true then
          if (fps[k]!.engine == .pe) = true then
            if (casc (st2.1.set! i p.1) k i).2 = true then ForInStep.yield ((casc (st2.1.set! i p.1) k i).1, true)
            else ForInStep.yield (st2.1.set! i p.1, true)
          else ForInStep.yield (st2.1.set! i p.1, true)
        else
          if (fps[k]!.engine == .pe) = true then
            if (casc st2.1 k i).2 = true then ForInStep.yield ((casc st2.1 k i).1, true)
            else ForInStep.yield (st2.1, st2.2)
          else ForInStep.yield (st2.1, st2.2)
      else ForInStep.yield st2
    else ForInStep.yield st2) =
    ForInStep.yield (syncDonationPairStep pre donations fps hbTbl latestPeArr i k st2) := by
  dsimp only [syncDonationPairStep]
  cases syncDonationPairConflict donations fps[k]! fps[i]!
  · rfl
  · simp only [↓reduceIte]
    cases (!reachB hbTbl k i)
    · rfl
    · simp only [↓reduceIte]
      exact syncStep_cascade_abstract pre hbTbl latestPeArr casc hCasc st2.1 st2.2 k i _ _

private theorem syncStep_donInner_eq
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (hCasc : ∀ s0 k target, casc s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1))
    (i : Nat) (d : BufferDonation) (st1 : Array TaskSyncInfo × Bool) :
    (if (d.firstWriteTask == i && decide (d.lastReadTask < i)) = true then
      if (!syncDonationSatisfied hbTbl d) = true then
        let eng := pre[d.lastReadTask]!.task.engine
        let p := syncSetSrc1Wait st1.1[i]! eng
        if p.2 = true then
          if (eng == .pe) = true then
            if (casc (st1.1.set! i p.1) d.lastReadTask i).2 = true then
              ForInStep.yield ((casc (st1.1.set! i p.1) d.lastReadTask i).1, true)
            else ForInStep.yield (st1.1.set! i p.1, true)
          else ForInStep.yield (st1.1.set! i p.1, true)
        else
          if (eng == .pe) = true then
            if (casc st1.1 d.lastReadTask i).2 = true then
              ForInStep.yield ((casc st1.1 d.lastReadTask i).1, true)
            else ForInStep.yield (st1.1, st1.2)
          else ForInStep.yield (st1.1, st1.2)
      else ForInStep.yield st1
    else ForInStep.yield st1) =
    ForInStep.yield (syncDonationStep pre hbTbl latestPeArr i d st1) := by
  dsimp only [syncDonationStep]
  cases (d.firstWriteTask == i && decide (d.lastReadTask < i))
  · rfl
  · simp only [↓reduceIte]
    cases (!syncDonationSatisfied hbTbl d)
    · rfl
    · simp only [↓reduceIte]
      exact syncStep_cascade_abstract pre hbTbl latestPeArr casc hCasc st1.1 st1.2 d.lastReadTask i _ _

private theorem syncStep_body_eq
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (fps : Array VerifiedTaskFootprint)
    (hbTbl hblTbl : Array (Array Bool))
    (latestNeArr latestPeArr : Array (Option Nat))
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (hCasc : ∀ s0 k target, casc s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1)) :
    let gDramB := fun i k a st =>
      forIn (m := Id) fps[i]!.dramAccesses.toList st (fun b st3 =>
        pure (ForInStep.yield (syncDramPairStep pre fps hbTbl latestPeArr i k a b st3)))
    let gDram := fun i k st =>
      forIn (m := Id) fps[k]!.dramAccesses.toList st (fun a st2 =>
        pure (ForInStep.yield (gDramB i k a st2)))
    let gL2B := fun i k a st =>
      forIn (m := Id) fps[i]!.l2Accesses.toList st (fun b st3 =>
        pure (ForInStep.yield (syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b st3)))
    let gL2 := fun i k st =>
      forIn (m := Id) fps[k]!.l2Accesses.toList st (fun a st2 =>
        pure (ForInStep.yield (gL2B i k a st2)))
    let gK := fun i st =>
      forIn (m := Id) (List.range' 0 i 1) st (fun k st1 =>
        pure (ForInStep.yield
          (syncDonationPairStep pre donations fps hbTbl latestPeArr i k (gL2 i k (gDram i k st1)))))
    let gDon := fun i st =>
      forIn (m := Id) donations.toList st (fun d st1 =>
        pure (ForInStep.yield (syncDonationStep pre hbTbl latestPeArr i d st1)))
    let gOuter := fun i st => gDon i (gK i st)
    (Id.run do
      let n := pre.size
      let mut syncs := initSyncs
      let hbEq := fun a b => a == b || reachB hbTbl a b
      let mut changed := false
      for i in [1 : n] do
        let ti := fps[i]!
        let latestNe := latestNeArr[i]!
        let latestPe := latestPeArr[i]!
        for k in [:i] do
          let tk := fps[k]!
          for a in tk.dramAccesses do
            for b in ti.dramAccesses do
              if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
                if !syncDramPairSatisfied pre fps hbTbl latestPe k i a b then
                  if b.port == .kernel then
                    if let some p := ti.extProducerTask then
                      if k < p then
                        let (s', ch) := syncSetSrc1Wait syncs[p]! tk.engine
                        if ch then syncs := syncs.set! p s'; changed := true
                        if tk.engine == .pe then
                          let (s2, ch2) := casc syncs k p
                          if ch2 then syncs := s2; changed := true
                  else if ti.engine == .ne && b.port == .src1Dma then
                    let wantDepKind := syncDramWantDepKind pre ti i b
                    if vSrc1DramReadsFromWrite fps[i - 1]! ti then
                      if syncs[i]!.src1DepKind != wantDepKind || syncs[i]!.src1DepDist != 0 then
                        syncs := syncs.set! i { syncs[i]! with src1DepKind := wantDepKind, src1DepDist := 0 }; changed := true
                      if !hbEq k (i - 1) then
                        let prev := i - 1
                        let (s', ch) := syncSetSrc1Wait syncs[prev]! tk.engine
                        if ch then syncs := syncs.set! prev s'; changed := true
                        if tk.engine == .pe then
                          let (s2, ch2) := casc syncs k prev
                          if ch2 then syncs := s2; changed := true
                    else
                      if syncs[i]!.src1DepKind != wantDepKind then
                        let j := if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
                        let dist := min 15 (i - j - 1)
                        syncs := syncs.set! i { syncs[i]! with src1DepKind := wantDepKind, src1DepDist := dist }; changed := true
                      let (s', ch) := syncSetSrc1Wait syncs[i]! tk.engine
                      if ch then syncs := syncs.set! i s'; changed := true
                      if tk.engine == .pe then
                        let (s2, ch2) := casc syncs k i
                        if ch2 then syncs := s2; changed := true
                  else if ti.engine == .pe && b.port == .src2Dma then
                    let (s', ch) := syncSetSrc2Wait syncs[i]! tk.engine
                    if ch then syncs := syncs.set! i s'; changed := true
                    if tk.engine == .pe then
                      let (s2, ch2) := casc syncs k i
                      if ch2 then syncs := s2; changed := true
                  else
                    let (s', ch) := syncSetSrc1Wait syncs[i]! tk.engine
                    if ch then syncs := syncs.set! i s'; changed := true
                    if tk.engine == .pe then
                      let (s2, ch2) := casc syncs k i
                      if ch2 then syncs := s2; changed := true
          for a in tk.l2Accesses do
            for b in ti.l2Accesses do
              if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
                if !syncL2PairSatisfied fps hbTbl hblTbl latestNe latestPe k i a b then
                  if ti.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
                    let (s', ch) := syncSetSrc2Wait syncs[i]! tk.engine
                    if ch then syncs := syncs.set! i s'; changed := true
                    if tk.engine == .pe then
                      let (s2, ch2) := casc syncs k i
                      if ch2 then syncs := s2; changed := true
                  else
                    let (s', ch) := syncSetSrc1Wait syncs[i]! tk.engine
                    if ch then syncs := syncs.set! i s'; changed := true
                    if tk.engine == .pe then
                      let (s2, ch2) := casc syncs k i
                      if ch2 then syncs := s2; changed := true
          if syncDonationPairConflict donations tk ti then
            if !reachB hbTbl k i then
              let (s', ch) := syncSetSrc1Wait syncs[i]! tk.engine
              if ch then syncs := syncs.set! i s'; changed := true
              if tk.engine == .pe then
                let (s2, ch2) := casc syncs k i
                if ch2 then syncs := s2; changed := true
        for d in donations do
          if d.firstWriteTask == i && d.lastReadTask < i then
            if !syncDonationSatisfied hbTbl d then
              let eng := pre[d.lastReadTask]!.task.engine
              let (s', ch) := syncSetSrc1Wait syncs[i]! eng
              if ch then syncs := syncs.set! i s'; changed := true
              if eng == .pe then
                let (s2, ch2) := casc syncs d.lastReadTask i
                if ch2 then syncs := s2; changed := true
      return (syncs, changed)) =
    forIn (m := Id) (List.range' 1 (pre.size - 1) 1) (initSyncs, false)
      (fun i st => pure (ForInStep.yield (gOuter i st))) := by
  intro gDramB gDram gL2B gL2 gK gDon gOuter
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range' (r := [1 : pre.size]), range_1_toList, Prod.eta]
  apply congrArg (forIn (m := Id) (List.range' 1 (pre.size - 1) 1) (initSyncs, false))
  funext i st
  dsimp only [gOuter, gK, gDon, gDram, gDramB, gL2, gL2B, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range' (r := [:i]), range_0_toList]
  simp only [← Array.forIn_toList, Prod.eta]
  apply congrArg ForInStep.yield
  refine (congrArg (fun f => forIn (m := Id) donations.toList _ f)
    (funext fun d => funext fun st1 => syncStep_donInner_eq pre hbTbl latestPeArr casc hCasc i d st1)).trans ?_
  apply congrArg (fun s => forIn (m := Id) donations.toList s _)
  apply congrArg (forIn (m := Id) (List.range' 0 i 1) st)
  funext k st1
  refine (syncStep_donPairInner_eq pre donations fps hbTbl latestPeArr casc hCasc i k _).trans ?_
  apply congrArg (fun x => ForInStep.yield (syncDonationPairStep pre donations fps hbTbl latestPeArr i k x))
  refine (congrArg (fun f => forIn (m := Id) fps[k]!.l2Accesses.toList _ f)
    (funext fun a => funext fun st2 =>
      congrArg ForInStep.yield
        (congrArg (forIn (m := Id) fps[i]!.l2Accesses.toList st2)
          (funext fun b => funext fun st3 => syncStep_l2Inner_eq pre fps hbTbl hblTbl latestNeArr latestPeArr casc hCasc i k a b st3)))).trans ?_
  apply congrArg (fun s => forIn (m := Id) fps[k]!.l2Accesses.toList s _)
  apply congrArg (forIn (m := Id) fps[k]!.dramAccesses.toList st1)
  funext a st2
  apply congrArg ForInStep.yield
  apply congrArg (forIn (m := Id) fps[i]!.dramAccesses.toList st2)
  funext b st3
  exact syncStep_dramInner_eq pre fps hbTbl latestPeArr casc hCasc i k a b st3

private theorem syncStep_eq_loop
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) :
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    let hbTbl := tbls.1
    let hblTbl := tbls.2
    let latestNeArr := lats.1
    let latestPeArr := lats.2
    let gDramB := fun i k a st =>
      forIn (m := Id) fps[i]!.dramAccesses.toList st (fun b st3 =>
        pure (ForInStep.yield (syncDramPairStep pre fps hbTbl latestPeArr i k a b st3)))
    let gDram := fun i k st =>
      forIn (m := Id) fps[k]!.dramAccesses.toList st (fun a st2 =>
        pure (ForInStep.yield (gDramB i k a st2)))
    let gL2B := fun i k a st =>
      forIn (m := Id) fps[i]!.l2Accesses.toList st (fun b st3 =>
        pure (ForInStep.yield (syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b st3)))
    let gL2 := fun i k st =>
      forIn (m := Id) fps[k]!.l2Accesses.toList st (fun a st2 =>
        pure (ForInStep.yield (gL2B i k a st2)))
    let gK := fun i st =>
      forIn (m := Id) (List.range' 0 i 1) st (fun k st1 =>
        pure (ForInStep.yield
          (syncDonationPairStep pre donations fps hbTbl latestPeArr i k (gL2 i k (gDram i k st1)))))
    let gDon := fun i st =>
      forIn (m := Id) donations.toList st (fun d st1 =>
        pure (ForInStep.yield (syncDonationStep pre hbTbl latestPeArr i d st1)))
    let gOuter := fun i st => gDon i (gK i st)
    syncStep pre donations initSyncs =
      forIn (m := Id) (List.range' 1 (pre.size - 1) 1) (initSyncs, false)
        (fun i st => pure (ForInStep.yield (gOuter i st))) := by
  intro fps tbls lats hbTbl hblTbl latestNeArr latestPeArr gDramB gDram gL2B gL2 gK gDon gOuter
  let casc0 : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool := fun s0 k target => Id.run do
    let mut s := s0
    let mut ch := false
    let mut cur? := latestPeArr[target]!
    for _ in [:pre.size] do
      match cur? with
      | some cur =>
        if k < cur && !(k == cur || reachB hbTbl k cur) then
          let (s', c) := syncSetSrc1Wait s[cur]! .pe
          if c then s := s.set! cur s'; ch := true
          cur? := latestPeArr[cur]!
        else break
      | none => break
    return (s, ch)
  have hCasc0 : ∀ s0 k target, casc0 s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1) := by
    intro s0 k target
    dsimp only [casc0, Id.run, bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range' (r := [:pre.size]), range_0_toList]
    rfl
  exact syncStep_body_eq pre donations initSyncs fps hbTbl hblTbl latestNeArr latestPeArr casc0 hCasc0

/-- Core analysis of `syncStep`: simultaneously establishes monotonicity/invariant preservation AND
    extracts per-element witness equations when `changed = false`. -/
private theorem syncStep_core
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs) :
    let (nextSyncs, changed) := syncStep pre donations initSyncs
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    SyncLoopInv pre nextSyncs ∧
    SyncStepMono pre initSyncs nextSyncs ∧
    syncProgressMeasure pre initSyncs ≤ syncProgressMeasure pre nextSyncs ∧
    (changed = true → syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre nextSyncs) ∧
    (changed = false →
      nextSyncs = initSyncs ∧
      (∀ i, 1 ≤ i → i < pre.size → ∀ k < i,
        (∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
          (syncDramPairStep pre fps tbls.1 lats.2 i k a b (initSyncs, false)).2 = false) ∧
        (∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
          (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (initSyncs, false)).2 = false) ∧
        (syncDonationPairStep pre donations fps tbls.1 lats.2 i k (initSyncs, false)).2 = false) ∧
      (∀ i, 1 ≤ i → i < pre.size → ∀ d ∈ donations.toList,
        (syncDonationStep pre tbls.1 lats.2 i d (initSyncs, false)).2 = false)) := by
  let fps := buildSyncFootprints pre initSyncs
  let tbls := buildHBReachTables fps
  let lats := vLatestEngArrays fps
  let hbTbl := tbls.1
  let hblTbl := tbls.2
  let latestNeArr := lats.1
  let latestPeArr := lats.2
  -- Define nested pure step functions matching `syncStep`'s 4 loops
  let gDramB := fun i k a st =>
    forIn (m := Id) fps[i]!.dramAccesses.toList st (fun b st3 =>
      pure (ForInStep.yield (syncDramPairStep pre fps hbTbl latestPeArr i k a b st3)))
  let gDram := fun i k st =>
    forIn (m := Id) fps[k]!.dramAccesses.toList st (fun a st2 =>
      pure (ForInStep.yield (gDramB i k a st2)))
  let gL2B := fun i k a st =>
    forIn (m := Id) fps[i]!.l2Accesses.toList st (fun b st3 =>
      pure (ForInStep.yield (syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b st3)))
  let gL2 := fun i k st =>
    forIn (m := Id) fps[k]!.l2Accesses.toList st (fun a st2 =>
      pure (ForInStep.yield (gL2B i k a st2)))
  let gK := fun i st =>
    forIn (m := Id) (List.range' 0 i 1) st (fun k st1 =>
      pure (ForInStep.yield
        (syncDonationPairStep pre donations fps hbTbl latestPeArr i k (gL2 i k (gDram i k st1)))))
  let gDon := fun i st =>
    forIn (m := Id) donations.toList st (fun d st1 =>
      pure (ForInStep.yield (syncDonationStep pre hbTbl latestPeArr i d st1)))
  let gOuter := fun i st => gDon i (gK i st)
  have hEq : syncStep pre donations initSyncs =
      forIn (m := Id) (List.range' 1 (pre.size - 1) 1) (initSyncs, false)
        (fun i st => pure (ForInStep.yield (gOuter i st))) :=
    syncStep_eq_loop pre donations initSyncs
  -- Prove MonoStep for gDram, gL2, gK, gDon, gOuter
  have hDramMono : ∀ i, 1 ≤ i → i < pre.size → ∀ k < i,
      MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (gDram i k) ∧
      (∀ s, SyncLoopInv pre s → (gDram i k (s, false)).2 = false →
        ∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
          (syncDramPairStep pre fps hbTbl latestPeArr i k a b (s, false)).2 = false) := by
    intro i _ hiLt k hki
    have hA : ∀ a ∈ fps[k]!.dramAccesses.toList,
        MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (gDramB i k a) ∧
        (∀ s, SyncLoopInv pre s → (gDramB i k a (s, false)).2 = false →
          ∀ b ∈ fps[i]!.dramAccesses.toList,
            (syncDramPairStep pre fps hbTbl latestPeArr i k a b (s, false)).2 = false) := by
      intro a ha
      exact forIn_id_list_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
        (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) _ _ fps[i]!.dramAccesses.toList
        (fun _ _ _ => rfl)
        (fun b hb => syncDramPairStep_monoStep pre donations initSyncs hValid i k hki hiLt a b ha hb)
    have hOuterA := forIn_id_list_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) _ _ fps[k]!.dramAccesses.toList
      (fun _ _ _ => rfl)
      (fun a ha => (hA a ha).1)
    exact ⟨hOuterA.1, fun s hs hF a ha b hb => (hA a ha).2 s hs (hOuterA.2 s hs hF a ha) b hb⟩
  have hL2Mono : ∀ i, 1 ≤ i → i < pre.size → ∀ k < i,
      MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (gL2 i k) ∧
      (∀ s, SyncLoopInv pre s → (gL2 i k (s, false)).2 = false →
        ∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
          (syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b (s, false)).2 = false) := by
    intro i _ hiLt k _
    have hA : ∀ a ∈ fps[k]!.l2Accesses.toList,
        MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (gL2B i k a) ∧
        (∀ s, SyncLoopInv pre s → (gL2B i k a (s, false)).2 = false →
          ∀ b ∈ fps[i]!.l2Accesses.toList,
            (syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b (s, false)).2 = false) := by
      intro a _
      exact forIn_id_list_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
        (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) _ _ fps[i]!.l2Accesses.toList
        (fun _ _ _ => rfl)
        (fun b _ => syncL2PairStep_monoStep pre initSyncs i k hiLt a b)
    have hOuterA := forIn_id_list_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) _ _ fps[k]!.l2Accesses.toList
      (fun _ _ _ => rfl)
      (fun a ha => (hA a ha).1)
    exact ⟨hOuterA.1, fun s hs hF a ha b hb => (hA a ha).2 s hs (hOuterA.2 s hs hF a ha) b hb⟩
  have hKMono : ∀ i, 1 ≤ i → i < pre.size →
      MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (gK i) ∧
      (∀ s, SyncLoopInv pre s → (gK i (s, false)).2 = false →
        ∀ k < i,
          (∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
            (syncDramPairStep pre fps hbTbl latestPeArr i k a b (s, false)).2 = false) ∧
          (∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
            (syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b (s, false)).2 = false) ∧
          (syncDonationPairStep pre donations fps hbTbl latestPeArr i k (s, false)).2 = false) := by
    intro i hi1 hiLt
    have hLoop := forIn_id_list_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) _ _ (List.range' 0 i 1)
      (fun _ _ _ => rfl)
      (fun k hk => by
        have hki : k < i := by rw [List.mem_range'] at hk; omega
        exact monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans)
          (monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans)
            (hDramMono i hi1 hiLt k hki).1 (hL2Mono i hi1 hiLt k hki).1)
          (syncDonationPairStep_monoStep pre donations initSyncs i k hiLt))
    refine ⟨hLoop.1, fun s hs hF k hki => ?_⟩
    have hkMem : k ∈ List.range' 0 i 1 := by rw [List.mem_range']; exact ⟨k, hki, by omega⟩
    have hAll3 := hLoop.2 s hs hF k hkMem
    have hDL := monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans)
      (hDramMono i hi1 hiLt k hki).1 (hL2Mono i hi1 hiLt k hki).1
    have ⟨hFDL, hFDP⟩ := monoStep_comp_false_imp hDL
      (syncDonationPairStep_monoStep pre donations initSyncs i k hiLt) hs hAll3
    have ⟨hFD, hFL⟩ := monoStep_comp_false_imp (hDramMono i hi1 hiLt k hki).1
      (hL2Mono i hi1 hiLt k hki).1 hs hFDL
    exact ⟨(hDramMono i hi1 hiLt k hki).2 s hs hFD, (hL2Mono i hi1 hiLt k hki).2 s hs hFL, hFDP⟩
  have hDonMono : ∀ i, 1 ≤ i → i < pre.size →
      MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (gDon i) ∧
      (∀ s, SyncLoopInv pre s → (gDon i (s, false)).2 = false →
        ∀ d ∈ donations.toList, (syncDonationStep pre hbTbl latestPeArr i d (s, false)).2 = false) := by
    intro i _ hiLt
    exact forIn_id_list_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) _ _ donations.toList
      (fun _ _ _ => rfl)
      (fun d _ => syncDonationStep_monoStep pre initSyncs i hiLt d)
  have hAll := forIn_id_list_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
    (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) _ _ (List.range' 1 (pre.size - 1) 1)
    (fun _ _ _ => rfl)
    (fun i hi => by
      have hiB : 1 ≤ i ∧ i < pre.size := by rw [List.mem_range'] at hi; omega
      exact monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans)
        (hKMono i hiB.1 hiB.2).1 (hDonMono i hiB.1 hiB.2).1)
  rw [hEq]
  obtain ⟨hInv', hMono', hMeas', _, hInc', hId'⟩ := hAll.1 initSyncs false hInv
  refine ⟨hInv', hMono', hMeas', hInc' rfl, fun hF => ⟨hId' rfl hF, ?_, ?_⟩⟩
  · intro i hi1 hiLt k hki
    have hiMem : i ∈ List.range' 1 (pre.size - 1) 1 := by
      rw [List.mem_range']; exact ⟨i - 1, by omega, by omega⟩
    have hOutF := hAll.2 initSyncs hInv hF i hiMem
    have ⟨hFK, _⟩ := monoStep_comp_false_imp (hKMono i hi1 hiLt).1 (hDonMono i hi1 hiLt).1 hInv hOutF
    exact (hKMono i hi1 hiLt).2 initSyncs hInv hFK k hki
  · intro i hi1 hiLt d hd
    have hiMem : i ∈ List.range' 1 (pre.size - 1) 1 := by
      rw [List.mem_range']; exact ⟨i - 1, by omega, by omega⟩
    have hOutF := hAll.2 initSyncs hInv hF i hiMem
    have ⟨_, hFDon⟩ := monoStep_comp_false_imp (hKMono i hi1 hiLt).1 (hDonMono i hi1 hiLt).1 hInv hOutF
    exact (hDonMono i hi1 hiLt).2 initSyncs hInv hFDon d hd

/-- `syncStep` preserves `SyncLoopInv` (size, `hasSrc1Dma`, `hasSrc2Dma`, `src2HandoffNe = false`,
    PE scratch coherence), satisfies `SyncStepMono` (wait-bit & NE dep monotonicity), never decreases
    `syncProgressMeasure`, and strictly increases `syncProgressMeasure` by at least `+1` whenever
    `changed = true`. -/
theorem syncStep_mono
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs) :
    let (nextSyncs, changed) := syncStep pre donations initSyncs
    SyncLoopInv pre nextSyncs ∧
    SyncStepMono pre initSyncs nextSyncs ∧
    syncProgressMeasure pre initSyncs ≤ syncProgressMeasure pre nextSyncs ∧
    (changed = true → syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre nextSyncs) ∧
    (changed = false → nextSyncs = initSyncs) := by
  have h := syncStep_core pre donations initSyncs hValid hInv
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hf => (h.2.2.2.2 hf).1⟩

private theorem syncAllLt_false_exists (p : Nat → Bool) :
    ∀ n, syncAllLt p n = false → ∃ i < n, p i = false := by
  intro n
  induction n with
  | zero => intro h; simp [syncAllLt] at h
  | succ m ih =>
    intro h
    simp only [syncAllLt, Bool.and_eq_false_iff] at h
    rcases h with hPrev | hM
    · obtain ⟨i, hi, hp⟩ := ih hPrev
      exact ⟨i, by omega, hp⟩
    · exact ⟨m, Nat.lt_succ_self m, hM⟩

/-- Progress theorem for `syncStep`: whenever `SyncPreValid pre donations`, `SyncLoopInv pre initSyncs`,
    and `syncStateConverged pre donations initSyncs = false`, `syncStep pre donations initSyncs`
    is GUARANTEED to return `(nextSyncs, true)` with `SyncLoopInv pre nextSyncs` and
    `syncProgressMeasure pre nextSyncs ≥ syncProgressMeasure pre initSyncs + 1`. -/
theorem syncStep_progress
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs)
    (hNotConv : syncStateConverged pre donations initSyncs = false) :
    let (nextSyncs, changed) := syncStep pre donations initSyncs
    SyncLoopInv pre nextSyncs ∧
    changed = true ∧
    syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre nextSyncs := by
  have hCore := syncStep_core pre donations initSyncs hValid hInv
  dsimp only at hCore ⊢
  suffices hCh : (syncStep pre donations initSyncs).2 = true by
    exact ⟨hCore.1, hCh, hCore.2.2.2.1 hCh⟩
  cases hC : (syncStep pre donations initSyncs).2 with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨_, hWitK, hWitD⟩ := hCore.2.2.2.2 hC
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
    unfold syncStateConverged at hNotConv
    dsimp only at hNotConv
    simp only [Bool.and_eq_false_iff] at hNotConv
    rcases hNotConv with hTasksF | hDonsF
    · obtain ⟨i, hiSz, hiF⟩ := syncAllLt_false_exists _ fps.size hTasksF
      have hiLt : i < pre.size := hFpsSz ▸ hiSz
      have hiPos : 1 ≤ i := by
        cases i with
        | zero => simp at hiF
        | succ _ => omega
      have hiNe0 : (i == 0) = false := by simp; omega
      simp only [hiNe0, Bool.false_eq_true, ↓reduceIte] at hiF
      obtain ⟨k, hki, hkF⟩ := syncAllLt_false_exists _ i hiF
      simp only [Bool.and_eq_false_iff] at hkF
      rcases hkF with (hDramF | hL2F) | hDonPairF
      · obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.dramAccesses.size hDramF
        obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.dramAccesses.size hiaF
        have hConf : (fps[k]!.dramAccesses[ia]!.resource == fps[i]!.dramAccesses[ib]!.resource &&
            (fps[k]!.dramAccesses[ia]!.isWrite || fps[i]!.dramAccesses[ib]!.isWrite) &&
            vIntervalsOverlap fps[k]!.dramAccesses[ia]!.lo fps[k]!.dramAccesses[ia]!.hi
              fps[i]!.dramAccesses[ib]!.lo fps[i]!.dramAccesses[ib]!.hi) = true := by
          cases hCond : (fps[k]!.dramAccesses[ia]!.resource == fps[i]!.dramAccesses[ib]!.resource &&
              (fps[k]!.dramAccesses[ia]!.isWrite || fps[i]!.dramAccesses[ib]!.isWrite) &&
              vIntervalsOverlap fps[k]!.dramAccesses[ia]!.lo fps[k]!.dramAccesses[ia]!.hi
                fps[i]!.dramAccesses[ib]!.lo fps[i]!.dramAccesses[ib]!.hi) with
          | true => rfl
          | false => rw [hCond] at hibF; cases hibF
        rw [hConf] at hibF
        simp only [↓reduceIte] at hibF
        have haMem : fps[k]!.dramAccesses[ia]! ∈ fps[k]!.dramAccesses.toList := by
          rw [getElem!_pos _ ia hia]; exact Array.getElem_mem_toList hia
        have hbMem : fps[i]!.dramAccesses[ib]! ∈ fps[i]!.dramAccesses.toList := by
          rw [getElem!_pos _ ib hib]; exact Array.getElem_mem_toList hib
        have hT := syncDramPairStep_progress pre donations initSyncs hValid hInv i k hki hiLt
          fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! haMem hbMem hConf hibF
        have hF := (hWitK i hiPos hiLt k hki).1 _ haMem _ hbMem
        rw [hT] at hF; cases hF
      · obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.l2Accesses.size hL2F
        obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.l2Accesses.size hiaF
        have hConf : ((fps[k]!.l2Accesses[ia]!.isWrite || fps[i]!.l2Accesses[ib]!.isWrite) &&
            vIntervalsOverlap fps[k]!.l2Accesses[ia]!.lo fps[k]!.l2Accesses[ia]!.hi
              fps[i]!.l2Accesses[ib]!.lo fps[i]!.l2Accesses[ib]!.hi) = true := by
          cases hCond : ((fps[k]!.l2Accesses[ia]!.isWrite || fps[i]!.l2Accesses[ib]!.isWrite) &&
              vIntervalsOverlap fps[k]!.l2Accesses[ia]!.lo fps[k]!.l2Accesses[ia]!.hi
                fps[i]!.l2Accesses[ib]!.lo fps[i]!.l2Accesses[ib]!.hi) with
          | true => rfl
          | false => rw [hCond] at hibF; cases hibF
        rw [hConf] at hibF
        simp only [↓reduceIte] at hibF
        have haMem : fps[k]!.l2Accesses[ia]! ∈ fps[k]!.l2Accesses.toList := by
          rw [getElem!_pos _ ia hia]; exact Array.getElem_mem_toList hia
        have hbMem : fps[i]!.l2Accesses[ib]! ∈ fps[i]!.l2Accesses.toList := by
          rw [getElem!_pos _ ib hib]; exact Array.getElem_mem_toList hib
        have hT := syncL2PairStep_progress pre initSyncs hInv i k hki hiLt
          fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! hConf hibF
        have hF := (hWitK i hiPos hiLt k hki).2.1 _ haMem _ hbMem
        rw [hT] at hF; cases hF
      · have hConf : syncDonationPairConflict donations fps[k]! fps[i]! = true := by
          cases hC' : syncDonationPairConflict donations fps[k]! fps[i]! with
          | true => rfl
          | false => rw [hC'] at hDonPairF; cases hDonPairF
        rw [hConf] at hDonPairF
        simp only [↓reduceIte] at hDonPairF
        have hT := syncDonationPairStep_progress pre donations initSyncs hInv i k hki hiLt hConf hDonPairF
        have hF := (hWitK i hiPos hiLt k hki).2.2
        rw [hT] at hF; cases hF
    · obtain ⟨di, hdi, hdiF⟩ := syncAllLt_false_exists _ donations.size hDonsF
      have hCond : (decide (donations[di]!.firstWriteTask < fps.size) &&
          decide (donations[di]!.lastReadTask < donations[di]!.firstWriteTask)) = true := by
        cases hB : (decide (donations[di]!.firstWriteTask < fps.size) &&
            decide (donations[di]!.lastReadTask < donations[di]!.firstWriteTask)) with
        | true => rfl
        | false => rw [hB] at hdiF; cases hdiF
      rw [hCond] at hdiF
      simp only [↓reduceIte] at hdiF
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      have hiLt : donations[di]!.firstWriteTask < pre.size := hFpsSz ▸ hCond.1
      have hiPos : 1 ≤ donations[di]!.firstWriteTask := by omega
      have hdMem : donations[di]! ∈ donations.toList := by
        rw [getElem!_pos _ di hdi]; exact Array.getElem_mem_toList hdi
      have hT := syncDonationStep_progress pre initSyncs hInv donations[di]!.firstWriteTask hiLt
        donations[di]! rfl hCond.2 hdiF
      have hF := hWitD donations[di]!.firstWriteTask hiPos hiLt donations[di]! hdMem
      rw [hT] at hF; cases hF

-- ----------------------------------------------------------------------------
-- `cleanupRedundantHandoffs` preserves `syncStateConverged`
-- ----------------------------------------------------------------------------

private theorem buildSyncFootprints_map_cleanup
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) (hSz : syncs.size = pre.size) :
    buildSyncFootprints pre (syncs.map cleanupRedundantHandoffs) =
    cleanupFootprints (buildSyncFootprints pre syncs) := by
  apply Array.ext
  · simp [buildSyncFootprints, cleanupFootprints]
  · intro i hi1 hi2
    have hiPre : i < pre.size := by simpa [buildSyncFootprints] using hi1
    have hiSync : i < syncs.size := by rw [hSz]; exact hiPre
    have hiMap : i < (syncs.map cleanupRedundantHandoffs).size := by rw [Array.size_map]; exact hiSync
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    rw [buildSyncFootprints_getElem! pre (syncs.map cleanupRedundantHandoffs) i hiPre]
    rw [getElem!_pos (cleanupFootprints (buildSyncFootprints pre syncs)) i hi2]
    simp only [cleanupFootprints, Array.getElem_map]
    rw [← getElem!_pos (buildSyncFootprints pre syncs) i (by rw [buildSyncFootprints_size]; exact hiPre)]
    rw [buildSyncFootprints_getElem! pre syncs i hiPre]
    rw [getElem!_pos (syncs.map cleanupRedundantHandoffs) i hiMap, Array.getElem_map,
        ← getElem!_pos syncs i hiSync]

/-- `cleanupRedundantHandoffs` preserves `syncStateConverged pre donations syncs = true`
    whenever `syncs.size = pre.size` and `src2HandoffNe = false` on all tasks (which holds
    throughout `computeSynchronization` because Phase 1 never sets `src2HandoffNe`). -/
theorem cleanupRedundantHandoffs_preserves_syncStateConverged
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hSz : syncs.size = pre.size)
    (hNoS2Ho : ∀ i < pre.size, syncs[i]!.src2HandoffNe = false)
    (hConv : syncStateConverged pre donations syncs = true) :
    syncStateConverged pre donations (syncs.map cleanupRedundantHandoffs) = true := by
  let fps := buildSyncFootprints pre syncs
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre syncs
  have hFpsMap : buildSyncFootprints pre (syncs.map cleanupRedundantHandoffs) = cleanupFootprints fps :=
    buildSyncFootprints_map_cleanup pre syncs hSz
  have hTblEq := cleanupFootprints_preserves_buildHBReachTables fps
  have hLatEq := cleanupFootprints_preserves_vLatestEngArrays fps
  have hCleanSz : (cleanupFootprints fps).size = fps.size := Array.size_map
  have hCleanGet : ∀ j (hj : j < fps.size),
      (cleanupFootprints fps)[j]! = { fps[j]! with sync := cleanupRedundantHandoffs fps[j]!.sync } := by
    intro j hj
    rw [getElem!_pos (cleanupFootprints fps) j (hCleanSz ▸ hj)]
    simp only [cleanupFootprints, Array.getElem_map]
    rw [← getElem!_pos fps j hj]
  unfold syncStateConverged at hConv ⊢
  dsimp only at hConv ⊢
  rw [hFpsMap, hTblEq, hLatEq]
  simp only [Bool.and_eq_true] at hConv ⊢
  refine ⟨?_, ?_⟩
  · rw [syncAllLt_iff]
    have hOld := (syncAllLt_iff _ _).mp hConv.1
    intro i hiClean
    have hiFps : i < fps.size := hCleanSz ▸ hiClean
    have hiPre : i < pre.size := hFpsSz ▸ hiFps
    have hiOld := hOld i hiFps
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hiNe0 : (i == 0) = false := by simp [hi0]
      simp only [hiNe0, Bool.false_eq_true, ↓reduceIte] at hiOld ⊢
      rw [syncAllLt_iff]
      have hkOldAll := (syncAllLt_iff _ _).mp hiOld
      intro k hki
      have hkFps : k < fps.size := Nat.lt_trans hki hiFps
      have hkOld := hkOldAll k hki
      simp only [Bool.and_eq_true] at hkOld ⊢
      rw [hCleanGet k hkFps, hCleanGet i hiFps]
      dsimp only
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- DRAM pairs: `syncDramPairSatisfied` is invariant under `cleanupRedundantHandoffs`
        rw [syncAllLt_iff]
        have hiaOld := (syncAllLt_iff _ _).mp hkOld.1.1
        intro ia hia
        rw [syncAllLt_iff]
        have hibOld := (syncAllLt_iff _ _).mp (hiaOld ia hia)
        intro ib hib
        have hPair := hibOld ib hib
        split
        · split at hPair
          · unfold syncDramPairSatisfied at hPair ⊢
            rw [hCleanGet i hiFps, hCleanGet (i - 1) (by omega)]
            have hRawEq : vSrc1DramReadsFromWrite
                { fps[i - 1]! with sync := cleanupRedundantHandoffs fps[i - 1]!.sync }
                { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync } =
                vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! := rfl
            have hS2KEq : vSrc2Kind (cleanupFootprints fps)
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i =
                vSrc2Kind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i := by
              unfold vSrc2Kind
              rw [hCleanGet i hiFps, hCleanGet (i - 1) (by omega)]
              rfl
            have hS2W22Eq : vSrc2Wait22
                { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync }
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
                (vLatestEngArrays fps).2[i]! k =
                vSrc2Wait22 fps[i]!
                  (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
                  (vLatestEngArrays fps).2[i]! k := rfl
            have hS2W5Eq : vSrc2Wait5 (cleanupFootprints fps)
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i =
                vSrc2Wait5 fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i := by
              unfold vSrc2Wait5
              rw [hCleanGet i hiFps, hCleanGet k hkFps]
              have hAny : anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne &&
                    (k == j || reachB (buildHBReachTables fps).1 k j)) i =
                  anyLt (fun j => fps[j]!.engine == .ne &&
                    (k == j || reachB (buildHBReachTables fps).1 k j)) i := by
                have hAux : ∀ m, m ≤ fps.size →
                    anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne &&
                      (k == j || reachB (buildHBReachTables fps).1 k j)) m =
                    anyLt (fun j => fps[j]!.engine == .ne &&
                      (k == j || reachB (buildHBReachTables fps).1 k j)) m := by
                  intro m
                  induction m with
                  | zero => intro _; rfl
                  | succ r ihr =>
                    intro hr
                    simp only [anyLt, ihr (by omega)]
                    rw [hCleanGet r (by omega)]
                exact hAux i (Nat.le_of_lt hiFps)
              dsimp only [cleanupRedundantHandoffs]
              rw [hAny]
            have hRawKEq : vDramRawKind (cleanupFootprints fps)
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i =
                vDramRawKind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i := by
              unfold vDramRawKind
              rw [hCleanGet i hiFps, hCleanGet (i - 1) (by omega)]
              rfl
            dsimp only at hPair ⊢
            rw [hS2KEq, hS2W22Eq, hS2W5Eq, hRawKEq, hRawEq]
            exact hPair
          · contradiction
        · rfl
      · -- L2 pairs: cleared handoff bits are dominated by `src1WaitNe5` / `src1WaitPe22` → `HBL`
        rw [syncAllLt_iff]
        have hiaOld := (syncAllLt_iff _ _).mp hkOld.1.2
        intro ia hia
        rw [syncAllLt_iff]
        have hibOld := (syncAllLt_iff _ _).mp (hiaOld ia hia)
        intro ib hib
        have hPair := hibOld ib hib
        split
        · split at hPair
          · have hPair : syncL2PairSatisfied fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
                (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i
                fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! = true := hPair
            unfold syncL2PairSatisfied vL2PairOrdered at hPair ⊢
            rw [hCleanGet i hiFps]
            dsimp only at hPair ⊢
            have hNoS2 : fps[i]!.sync.src2HandoffNe = false := by
              rw [buildSyncFootprints_getElem! pre syncs i hiPre]; exact hNoS2Ho i hiPre
            have hS2W22Eq : vSrc2Wait22
                { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync }
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
                (vLatestEngArrays fps).2[i]! k =
                vSrc2Wait22 fps[i]! (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
                  (vLatestEngArrays fps).2[i]! k := rfl
            have hS2W5Eq : vSrc2Wait5 (cleanupFootprints fps)
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i =
                vSrc2Wait5 fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i := by
              unfold vSrc2Wait5
              rw [hCleanGet i hiFps, hCleanGet k hkFps]
              have hAux : ∀ m, m ≤ fps.size →
                  anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne &&
                    (k == j || reachB (buildHBReachTables fps).1 k j)) m =
                  anyLt (fun j => fps[j]!.engine == .ne &&
                    (k == j || reachB (buildHBReachTables fps).1 k j)) m := by
                intro m
                induction m with
                | zero => intro _; rfl
                | succ r ihr =>
                  intro hr; simp only [anyLt, ihr (by omega)]; rw [hCleanGet r (by omega)]
              dsimp only [cleanupRedundantHandoffs]
              rw [hAux i (Nat.le_of_lt hiFps)]
            have hS2KEq : vSrc2Kind (cleanupFootprints fps)
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i =
                vSrc2Kind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i := by
              unfold vSrc2Kind
              rw [hCleanGet i hiFps, hCleanGet (i - 1) (by omega)]
              rfl
            have hS1W5Eq : vSrc1Wait5 (cleanupFootprints fps)
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i =
                vSrc1Wait5 fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i := by
              unfold vSrc1Wait5
              rw [hCleanGet i hiFps, hCleanGet k hkFps]
              have hAux : ∀ m, m ≤ fps.size →
                  anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne &&
                    (k == j || reachB (buildHBReachTables fps).1 k j)) m =
                  anyLt (fun j => fps[j]!.engine == .ne &&
                    (k == j || reachB (buildHBReachTables fps).1 k j)) m := by
                intro m
                induction m with
                | zero => intro _; rfl
                | succ r ihr =>
                  intro hr; simp only [anyLt, ihr (by omega)]; rw [hCleanGet r (by omega)]
              dsimp only [cleanupRedundantHandoffs]
              rw [hAux i (Nat.le_of_lt hiFps)]
            have hS1W22Eq : vSrc1Wait22
                { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync }
                (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
                (vLatestEngArrays fps).2[i]! k =
                vSrc1Wait22 fps[i]! (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
                  (vLatestEngArrays fps).2[i]! k := rfl
            rw [hS2W22Eq, hS2W5Eq, hS2KEq, hS1W5Eq, hS1W22Eq]
            by_cases hB1 : (fps[i]!.engine == .pe &&
                (fps[i]!.l2Accesses[ib]!.role == .src2Stage || fps[i]!.l2Accesses[ib]!.role == .src2L2)) = true
            · simp only [hB1, ↓reduceIte] at hPair ⊢
              simp only [Bool.or_eq_true] at hPair ⊢
              rcases hPair with hRest | hHo2
              · exact Or.inl hRest
              · simp only [Bool.and_eq_true, Bool.or_eq_true] at hHo2
                have hS2Role : fps[i]!.l2Accesses[ib]!.role = .src2L2 := (l2Role_beq_iff _ _).mp hHo2.1
                rw [hS2Role, hNoS2] at hHo2
                simp [show (L2AccessRole.src2L2 == L2AccessRole.src1L2) = false from rfl] at hHo2
            · simp only [hB1, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
              by_cases hB2 : (fps[i]!.l2Accesses[ib]!.role == .src1Stage &&
                  fps[k]!.l2Accesses[ia]!.role == .resStage) = true
              · simp only [hB2, ↓reduceIte] at hPair ⊢; exact hPair
              · simp only [hB2, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
                by_cases hB3 : (fps[k]!.l2Accesses[ia]!.role == .resStage) = true
                · simp only [hB3, ↓reduceIte] at hPair ⊢; exact hPair
                · simp only [hB3, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
                  simp only [Bool.or_eq_true] at hPair ⊢
                  rcases hPair with (hHbl | hHo2) | hHo3
                  · exact Or.inl (Or.inl hHbl)
                  · cases hW5 : fps[i]!.sync.src1WaitNe5 with
                    | false =>
                      left; right
                      simpa only [cleanupRedundantHandoffs, hW5, Bool.not_false, Bool.and_true,
                        hNoS2, Bool.false_and] using hHo2
                    | true =>
                      left; left
                      simp only [Bool.and_eq_true] at hHo2
                      have hLatNe := (vLatestEngArrays_spec_local fps).2.2.1 i hiFps
                      cases hLN : (vLatestEngArrays fps).1[i]! with
                      | none => rw [hLN] at hHo2; cases hHo2.2
                      | some j =>
                        rw [hLN] at hHo2
                        have hSpec := vLatestEngBefore_spec fps .ne i j (hLatNe ▸ hLN)
                        have hHblJI : HBL fps j i :=
                          waitNe5_implies_hbl_all_prior_ne fps j i hSpec.1 hiFps hSpec.2.2 hW5
                        have hHblKI : HBL fps k i := by
                          simp only [Bool.or_eq_true, beq_iff_eq] at hHo2
                          rcases hHo2.2 with rfl | hReachJ
                          · exact hHblJI
                          · exact Relation.TransGen.trans
                              ((Vane.Proofs.buildHBReachTables_hbl_iff fps k j hSpec.2.1).mp hReachJ) hHblJI
                        exact (Vane.Proofs.buildHBReachTables_hbl_iff fps k i hiFps).mpr hHblKI
                  · cases hW22 : fps[i]!.sync.src1WaitPe22 with
                    | false =>
                      right
                      simpa only [cleanupRedundantHandoffs, hW22, Bool.not_false, Bool.and_true] using hHo3
                    | true =>
                      left; left
                      simp only [Bool.and_eq_true] at hHo3
                      have hLatPe := (vLatestEngArrays_spec_local fps).2.2.2 i hiFps
                      cases hLP : (vLatestEngArrays fps).2[i]! with
                      | none => rw [hLP] at hHo3; cases hHo3.2
                      | some j =>
                        rw [hLP] at hHo3
                        have hSpec := vLatestEngBefore_spec fps .pe i j (hLatPe ▸ hLP)
                        have hHblJI : HBL fps j i :=
                          waitPe22_implies_hbl_all_prior_pe fps j i hSpec.1 hiFps hSpec.2.2 hW22
                        have hHblKI : HBL fps k i := by
                          simp only [Bool.or_eq_true, beq_iff_eq] at hHo3
                          rcases hHo3.2 with rfl | hReachJ
                          · exact hHblJI
                          · exact Relation.TransGen.trans
                              ((Vane.Proofs.buildHBReachTables_hbl_iff fps k j hSpec.2.1).mp hReachJ) hHblJI
                        exact (Vane.Proofs.buildHBReachTables_hbl_iff fps k i hiFps).mpr hHblKI
          · contradiction
        · rfl
      · -- All-pairs BufferDonation conflicts: `syncDonationPairConflict` and `hbTbl` are invariant
        exact hkOld.2
  · simpa only [hCleanSz] using hConv.2

-- ----------------------------------------------------------------------------
-- Phase 1, Phase 2, Phase 4 & Main Completeness Theorem
-- ----------------------------------------------------------------------------

private theorem forIn_id_list_append_yield {α β : Type} (g : α → β → β) :
    ∀ (xs ys : List α) (init : β),
      forIn (m := Id) (xs ++ ys) init (fun x s => pure (ForInStep.yield (g x s))) =
      forIn (m := Id) ys (forIn (m := Id) xs init (fun x s => pure (ForInStep.yield (g x s))))
        (fun x s => pure (ForInStep.yield (g x s)))
  | [], ys, init => by rw [List.nil_append, List.forIn_nil]; rfl
  | x :: xs, ys, init => by
    simp only [List.cons_append, List.forIn_cons]
    exact forIn_id_list_append_yield g xs ys (g x init)

private theorem latestScratchWriterBefore_isSome
    (pre : Array PreparedEmitTask) (i k lo hi : Nat) (hki : k < i)
    (a : VerifiedDramAccess) (haMem : a ∈ pre[k]!.dramAccesses.toList)
    (hRes : a.resource = .scratch) (hW : a.isWrite = true)
    (hOv : vIntervalsOverlap a.lo a.hi lo hi = true) :
    (latestScratchWriterBefore pre i lo hi).isSome = true := by
  unfold latestScratchWriterBefore
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
  have hInnerPres : ∀ (j : Nat) (xs : List VerifiedDramAccess) (init : Option Nat),
      init.isSome = true →
      (forIn (m := Id) xs init fun x r =>
        if (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi) = true then
          pure (ForInStep.yield (some j))
        else pure (ForInStep.yield r)).isSome = true := by
    intro j xs
    induction xs with
    | nil => intro init h; rw [List.forIn_nil]; exact h
    | cons hd tl ih =>
      intro init h
      rw [List.forIn_cons]
      dsimp only [bind, pure]
      by_cases hc : (hd.resource == .scratch && hd.isWrite && intervalsOverlap hd.lo hd.hi lo hi) = true
      · simp only [hc, ↓reduceIte]; exact ih (some j) rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ih init h
  have hInnerHit : ∀ (j : Nat) (xs : List VerifiedDramAccess) (init : Option Nat),
      a ∈ xs →
      (forIn (m := Id) xs init fun x r =>
        if (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi) = true then
          pure (ForInStep.yield (some j))
        else pure (ForInStep.yield r)).isSome = true := by
    intro j xs
    induction xs with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro init hMem
      rw [List.forIn_cons]
      dsimp only [bind, pure]
      rcases List.mem_cons.mp hMem with rfl | hTl
      · have hCond : (a.resource == .scratch && a.isWrite && intervalsOverlap a.lo a.hi lo hi) = true := by
          rw [hRes, hW]
          simpa [show (BarResource.scratch == BarResource.scratch) = true from rfl,
            intervalsOverlap, vIntervalsOverlap] using hOv
        simp only [hCond, ↓reduceIte]
        exact hInnerPres j tl (some j) rfl
      · by_cases hc : (hd.resource == .scratch && hd.isWrite && intervalsOverlap hd.lo hd.hi lo hi) = true
        · simp only [hc, ↓reduceIte]; exact hInnerPres j tl (some j) rfl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ih init hTl
  have hOuterPres : ∀ (js : List Nat) (init : Option Nat),
      init.isSome = true →
      (forIn (m := Id) js init fun j r =>
        pure (ForInStep.yield (forIn (m := Id) pre[j]!.dramAccesses r fun x r2 =>
          if (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi) = true then
            pure (ForInStep.yield (some j))
          else pure (ForInStep.yield r2)))).isSome = true := by
    intro js
    induction js with
    | nil => intro init h; rw [List.forIn_nil]; exact h
    | cons j tl ih =>
      intro init h
      rw [List.forIn_cons]
      dsimp only [bind, pure]
      rw [← Array.forIn_toList]
      exact ih _ (hInnerPres j pre[j]!.dramAccesses.toList init h)
  have hOuterHit : ∀ (js : List Nat) (init : Option Nat),
      k ∈ js →
      (forIn (m := Id) js init fun j r =>
        pure (ForInStep.yield (forIn (m := Id) pre[j]!.dramAccesses r fun x r2 =>
          if (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi) = true then
            pure (ForInStep.yield (some j))
          else pure (ForInStep.yield r2)))).isSome = true := by
    intro js
    induction js with
    | nil => intro _ h; cases h
    | cons j tl ih =>
      intro init hMem
      rw [List.forIn_cons]
      dsimp only [bind, pure]
      rw [← Array.forIn_toList]
      rcases List.mem_cons.mp hMem with rfl | hTl
      · exact hOuterPres tl _ (hInnerHit k pre[k]!.dramAccesses.toList init haMem)
      · exact ih _ hTl
  exact hOuterHit (List.range' 0 i 1) none (by rw [List.mem_range']; exact ⟨k, hki, by omega⟩)

private theorem cleanupLoop_eq_map (n : Nat) (syncs : Array TaskSyncInfo) (hSz : syncs.size = n) :
    forIn (m := Id) [:n] syncs (fun i s =>
      pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
    syncs.map cleanupRedundantHandoffs := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
  have hAux : ∀ (k : Nat), k ≤ n →
      let res : Array TaskSyncInfo := forIn (m := Id) (List.range' 0 k 1) syncs (fun i s =>
        pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!))))
      res.size = n ∧
      ∀ j < n, res[j]! = if j < k then cleanupRedundantHandoffs syncs[j]! else syncs[j]! := by
    intro k
    induction k with
    | zero =>
      intro _
      dsimp only
      rw [List.range'_zero, List.forIn_nil]
      dsimp only [pure]
      exact ⟨hSz, fun j _ => by simp⟩
    | succ m ih =>
      intro hm
      have hRange : List.range' 0 (m + 1) 1 = List.range' 0 m 1 ++ [m] := by
        simpa [Nat.zero_add, Nat.mul_one] using List.range'_concat (s := 0) (n := m) (step := 1)
      dsimp only
      rw [hRange, forIn_id_list_append_yield (fun i (s : Array TaskSyncInfo) => s.set! i (cleanupRedundantHandoffs s[i]!)),
          List.forIn_cons]
      dsimp only [bind, pure]
      rw [List.forIn_nil]
      dsimp only [bind, pure]
      obtain ⟨hSzM, hGetM⟩ := ih (by omega)
      dsimp only [bind, pure] at hSzM hGetM
      refine ⟨by rw [array_size_set!]; exact hSzM, fun j hj => ?_⟩
      by_cases hEq : j = m
      · subst hEq
        rw [array_getElem!_set!_self _ j _ (by omega), hGetM j hj]
        simp
      · rw [array_getElem!_set!_ne _ m j _ hEq, hGetM j hj]
        by_cases hjm : j < m
        · have : j < m + 1 := by omega
          simp [hjm, this]
        · have : ¬ j < m + 1 := by omega
          simp [hjm, this]
  obtain ⟨hSzN, hGetN⟩ := hAux n (Nat.le_refl n)
  apply Array.ext
  · change (forIn (m := Id) (List.range' 0 n 1) syncs _).size = (syncs.map cleanupRedundantHandoffs).size
    rw [hSzN, Array.size_map, hSz]
  · intro j hj1 _
    have hjn : j < n := by omega
    rw [← getElem!_pos _ j hj1, hGetN j hjn]
    simp only [hjn, ↓reduceIte]
    rw [Array.getElem_map, ← getElem!_pos syncs j (by omega)]

/-- Combined completeness & loop-invariant theorem for `computeSynchronization`:
    for ANY `pre` and `donations` satisfying `SyncPreValid pre donations`,
    `computeSynchronization pre donations` satisfies BOTH `SyncLoopInv` and
    `syncStateConverged pre donations (computeSynchronization pre donations) = true`. -/
theorem computeSynchronization_complete_with_inv
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hValid : SyncPreValid pre donations) :
    let syncs := computeSynchronization pre donations
    SyncLoopInv pre syncs ∧ syncStateConverged pre donations syncs = true := by
  let n := pre.size
  let s0 : Array TaskSyncInfo := Array.ofFn (n := n) fun i => {
    hasSrc1Dma := pre[i.val]!.hasSrc1Dma
    hasSrc2Dma := pre[i.val]!.hasSrc2Dma
  }
  -- Base invariant preserved by Phase 1
  let BaseInv : Array TaskSyncInfo → Prop := fun s =>
    s.size = n ∧
    (∀ i < n, s[i]!.hasSrc1Dma = pre[i]!.hasSrc1Dma) ∧
    (∀ i < n, s[i]!.hasSrc2Dma = pre[i]!.hasSrc2Dma) ∧
    (∀ i < n, s[i]!.src2HandoffNe = false)
  have hBase0 : BaseInv s0 := by
    refine ⟨by simp [s0], ?_, ?_, ?_⟩
    all_goals
      intro i hi
      rw [getElem!_pos s0 i (by simp [s0]; exact hi)]
      simp [s0]
  -- Phase 1 preserves BaseInv
  let s1 : Array TaskSyncInfo := forIn (m := Id) [1 : n] s0 fun i syncs =>
    match pre[i]!.src1Storage with
    | .l2 _ _ =>
      let isBcastSrc1 : Bool := match pre[i]!.task.tilePlan with
        | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims
        | _ => false
      match pre[i]!.src1L2Producer? with
      | some prod =>
        let prodEng := pre[prod]!.task.engine
        if isBcastSrc1 then
          if prodEng == .ne then pure (ForInStep.yield (syncs.set! i { syncs[i]! with src1WaitNe5 := true }))
          else pure (ForInStep.yield (syncs.set! i { syncs[i]! with src1WaitPe22 := true }))
        else if prodEng == .ne && latestEngineBefore pre .ne i == some prod then
          pure (ForInStep.yield (syncs.set! i { syncs[i]! with src1HandoffNe := true }))
        else if prodEng == .pe && latestEngineBefore pre .pe i == some prod then
          pure (ForInStep.yield (syncs.set! i { syncs[i]! with src1HandoffPe := true }))
        else pure (ForInStep.yield syncs)
      | none => pure (ForInStep.yield syncs)
    | _ => pure (ForInStep.yield syncs)
  have hBase1 : BaseInv s1 := by
    apply forIn_id_range_inv BaseInv [1 : n] _ s0 hBase0
    intro i _ a ⟨hSzA, hS1A, hS2A, hHoA⟩
    have hSetPres : ∀ (v : TaskSyncInfo),
        v.hasSrc1Dma = a[i]!.hasSrc1Dma →
        v.hasSrc2Dma = a[i]!.hasSrc2Dma →
        v.src2HandoffNe = a[i]!.src2HandoffNe →
        BaseInv (a.set! i v) := by
      intro v h1 h2 h3
      refine ⟨by rw [array_size_set!]; exact hSzA, ?_, ?_, ?_⟩
      all_goals
        intro j hj
        by_cases hEq : j = i
        · subst hEq; rw [array_getElem!_set!_self a j v (by omega)]
          first | exact h1.trans (hS1A j hj) | exact h2.trans (hS2A j hj) | exact h3.trans (hHoA j hj)
        · rw [array_getElem!_set!_ne a i j v hEq]
          first | exact hS1A j hj | exact hS2A j hj | exact hHoA j hj
    cases pre[i]!.src1Storage with
    | surface _ _ _ _ _ _ => exact ⟨hSzA, hS1A, hS2A, hHoA⟩
    | dramScratch _ _ => exact ⟨hSzA, hS1A, hS2A, hHoA⟩
    | l2 _ _ =>
      cases pre[i]!.src1L2Producer? with
      | none => exact ⟨hSzA, hS1A, hS2A, hHoA⟩
      | some prod =>
        dsimp only
        by_cases hBc : (match pre[i]!.task.tilePlan with
            | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims | _ => false) = true
        · simp only [hBc, ↓reduceIte]
          by_cases hEng : (pre[prod]!.task.engine == .ne) = true
          · simp only [hEng, ↓reduceIte]; exact hSetPres _ rfl rfl rfl
          · simp only [hEng, Bool.false_eq_true, ↓reduceIte]; exact hSetPres _ rfl rfl rfl
        · simp only [hBc, Bool.false_eq_true, ↓reduceIte]
          by_cases hNeHo : (pre[prod]!.task.engine == .ne && latestEngineBefore pre .ne i == some prod) = true
          · simp only [hNeHo, ↓reduceIte]; exact hSetPres _ rfl rfl rfl
          · simp only [hNeHo, Bool.false_eq_true, ↓reduceIte]
            by_cases hPeHo : (pre[prod]!.task.engine == .pe && latestEngineBefore pre .pe i == some prod) = true
            · simp only [hPeHo, ↓reduceIte]; exact hSetPres _ rfl rfl rfl
            · simp only [hPeHo, Bool.false_eq_true, ↓reduceIte]; exact ⟨hSzA, hS1A, hS2A, hHoA⟩
  -- Phase 2 establishes full `SyncLoopInv`
  let phase2Inner : Nat → List VerifiedDramAccess → Array TaskSyncInfo → Array TaskSyncInfo :=
    fun i bs syncs =>
      forIn (m := Id) bs syncs fun b s =>
      if b.resource == .scratch && !b.isWrite then
        match latestScratchWriterBefore pre i b.lo b.hi with
        | some j =>
          let depKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
          let dist := min 15 (i - j - 1)
          if b.port == .src1Dma then
            pure (ForInStep.yield (s.set! i { s[i]! with src1DepKind := depKind, src1DepDist := dist }))
          else if b.port == .src2Dma then
            pure (ForInStep.yield (s.set! i { s[i]! with src2DepKind := depKind, src2DepDist := dist }))
          else pure (ForInStep.yield s)
        | none => pure (ForInStep.yield s)
      else pure (ForInStep.yield s)
  have hP2InnerSpec : ∀ (i : Nat), i < n → ∀ (bs : List VerifiedDramAccess) (s : Array TaskSyncInfo),
      BaseInv s →
      let res := phase2Inner i bs s
      BaseInv res ∧
      (∀ j, j ≠ i → res[j]! = s[j]!) ∧
      ((s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
      ((s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2) ∧
      (∀ b ∈ bs, b.resource = .scratch → b.isWrite = false →
        (latestScratchWriterBefore pre i b.lo b.hi).isSome = true →
        (b.port = .src1Dma → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
        (b.port = .src2Dma → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2)) := by
    intro i hi bs
    induction bs with
    | nil =>
      intro s hB
      dsimp only [phase2Inner]
      rw [List.forIn_nil]
      exact ⟨hB, fun _ _ => rfl, id, id, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro s hB
      dsimp only [phase2Inner]
      rw [List.forIn_cons]
      dsimp only [bind, pure]
      have hStepOne : ∀ (s1 : Array TaskSyncInfo),
          BaseInv s1 →
          (∀ j, j ≠ i → s1[j]! = s[j]!) →
          ((s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → s1[i]!.src1DepKind = 1 ∨ s1[i]!.src1DepKind = 2) →
          ((s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → s1[i]!.src2DepKind = 1 ∨ s1[i]!.src2DepKind = 2) →
          (hd.resource = .scratch → hd.isWrite = false →
            (latestScratchWriterBefore pre i hd.lo hd.hi).isSome = true →
            (hd.port = .src1Dma → s1[i]!.src1DepKind = 1 ∨ s1[i]!.src1DepKind = 2) ∧
            (hd.port = .src2Dma → s1[i]!.src2DepKind = 1 ∨ s1[i]!.src2DepKind = 2)) →
          let res := phase2Inner i tl s1
          BaseInv res ∧
          (∀ j, j ≠ i → res[j]! = s[j]!) ∧
          ((s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
          ((s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2) ∧
          (∀ b ∈ hd :: tl, b.resource = .scratch → b.isWrite = false →
            (latestScratchWriterBefore pre i b.lo b.hi).isSome = true →
            (b.port = .src1Dma → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
            (b.port = .src2Dma → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2)) := by
        intro s1 hB1 hNe1 hP1 hP2 hHd
        obtain ⟨hB2, hNe2, hP1', hP2', hTl⟩ := ih s1 hB1
        refine ⟨hB2, fun j hj => (hNe2 j hj).trans (hNe1 j hj), fun h => hP1' (hP1 h), fun h => hP2' (hP2 h),
          fun b hb hR hW hSome => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hmem
        · have ⟨h1, h2⟩ := hHd hR hW hSome
          exact ⟨fun hp => hP1' (h1 hp), fun hp => hP2' (h2 hp)⟩
        · exact hTl b hmem hR hW hSome
      have hBaseSet : ∀ (v : TaskSyncInfo),
          v.hasSrc1Dma = s[i]!.hasSrc1Dma → v.hasSrc2Dma = s[i]!.hasSrc2Dma →
          v.src2HandoffNe = s[i]!.src2HandoffNe → BaseInv (s.set! i v) := by
        intro v h1 h2 h3
        refine ⟨by rw [array_size_set!]; exact hB.1, ?_, ?_, ?_⟩
        all_goals
          intro j hj
          by_cases hEq : j = i
          · subst hEq; rw [array_getElem!_set!_self s j v (by rw [hB.1]; exact hi)]
            first | exact h1.trans (hB.2.1 j hj) | exact h2.trans (hB.2.2.1 j hj) | exact h3.trans (hB.2.2.2 j hj)
          · rw [array_getElem!_set!_ne s i j v hEq]
            first | exact hB.2.1 j hj | exact hB.2.2.1 j hj | exact hB.2.2.2 j hj
      by_cases hSc : (hd.resource == .scratch && !hd.isWrite) = true
      · simp only [hSc, ↓reduceIte]
        cases hLat : latestScratchWriterBefore pre i hd.lo hd.hi with
        | none =>
          exact hStepOne s hB (fun _ _ => rfl) id id (fun _ _ hSome => by rw [hLat] at hSome; cases hSome)
        | some j =>
          dsimp only
          have hDk12 : (if (pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i hd.lo hd.hi) = true then 1 else 2) = 1 ∨
              (if (pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i hd.lo hd.hi) = true then 1 else 2) = 2 := by
            split <;> simp
          by_cases hP1 : (hd.port == .src1Dma) = true
          · simp only [hP1, ↓reduceIte]
            let v : TaskSyncInfo := { s[i]! with
              src1DepKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i hd.lo hd.hi then 1 else 2,
              src1DepDist := min 15 (i - j - 1) }
            apply hStepOne (s.set! i v) (hBaseSet v rfl rfl rfl) (fun j hj => array_getElem!_set!_ne s i j v hj)
            · intro _; rw [array_getElem!_set!_self s i v (by rw [hB.1]; exact hi)]; exact hDk12
            · intro h; rw [array_getElem!_set!_self s i v (by rw [hB.1]; exact hi)]; exact h
            · intro _ _ _
              exact ⟨(fun _ => by rw [array_getElem!_set!_self s i v (by rw [hB.1]; exact hi)]; exact hDk12),
                (fun hp2 => by rw [hp2] at hP1; cases hP1)⟩
          · simp only [hP1, Bool.false_eq_true, ↓reduceIte]
            by_cases hP2 : (hd.port == .src2Dma) = true
            · simp only [hP2, ↓reduceIte]
              let v : TaskSyncInfo := { s[i]! with
                src2DepKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i hd.lo hd.hi then 1 else 2,
                src2DepDist := min 15 (i - j - 1) }
              apply hStepOne (s.set! i v) (hBaseSet v rfl rfl rfl) (fun j hj => array_getElem!_set!_ne s i j v hj)
              · intro h; rw [array_getElem!_set!_self s i v (by rw [hB.1]; exact hi)]; exact h
              · intro _; rw [array_getElem!_set!_self s i v (by rw [hB.1]; exact hi)]; exact hDk12
              · intro _ _ _
                exact ⟨(fun hp1 => by rw [hp1] at hP2; cases hP2),
                  (fun _ => by rw [array_getElem!_set!_self s i v (by rw [hB.1]; exact hi)]; exact hDk12)⟩
            · simp only [hP2, Bool.false_eq_true, ↓reduceIte]
              exact hStepOne s hB (fun _ _ => rfl) id id (fun _ _ _ =>
                ⟨(fun hp1 => by rw [hp1] at hP1; exact absurd (dramPort_beq_iff .src1Dma .src1Dma |>.mpr rfl) hP1),
                 (fun hp2 => by rw [hp2] at hP2; exact absurd (dramPort_beq_iff .src2Dma .src2Dma |>.mpr rfl) hP2)⟩)
      · simp only [hSc, Bool.false_eq_true, ↓reduceIte]
        exact hStepOne s hB (fun _ _ => rfl) id id (fun hR hW _ => by
          rw [hR, hW] at hSc
          exact absurd (show (BarResource.scratch == BarResource.scratch && !false) = true from rfl) hSc)
  let s2 : Array TaskSyncInfo := forIn (m := Id) [1 : n] s1 fun i syncs =>
    if pre[i]!.task.engine == .pe then
      pure (ForInStep.yield (forIn (m := Id) pre[i]!.dramAccesses syncs fun b s =>
        if b.resource == .scratch && !b.isWrite then
          match latestScratchWriterBefore pre i b.lo b.hi with
          | some j =>
            let depKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
            let dist := min 15 (i - j - 1)
            if b.port == .src1Dma then
              pure (ForInStep.yield (s.set! i { s[i]! with src1DepKind := depKind, src1DepDist := dist }))
            else if b.port == .src2Dma then
              pure (ForInStep.yield (s.set! i { s[i]! with src2DepKind := depKind, src2DepDist := dist }))
            else pure (ForInStep.yield s)
          | none => pure (ForInStep.yield s)
        else pure (ForInStep.yield s)))
    else pure (ForInStep.yield syncs)
  have hInv2 : SyncLoopInv pre s2 := by
    let p2Step : Nat → Array TaskSyncInfo → Array TaskSyncInfo := fun i syncs =>
      if pre[i]!.task.engine == .pe then phase2Inner i pre[i]!.dramAccesses.toList syncs else syncs
    have hP2List : ∀ (m : Nat), m ≤ n - 1 →
        let res : Array TaskSyncInfo :=
          forIn (m := Id) (List.range' 1 m 1) s1 (fun i syncs => pure (ForInStep.yield (p2Step i syncs)))
        BaseInv res ∧
        ∀ i, 1 ≤ i → i < 1 + m → pre[i]!.task.engine = .pe →
          ∀ k < i, ∀ a ∈ pre[k]!.dramAccesses.toList, ∀ b ∈ pre[i]!.dramAccesses.toList,
            a.resource = .scratch → b.resource = .scratch →
            a.isWrite = true → b.isWrite = false →
            vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
            (b.port = .src1Dma → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
            (b.port = .src2Dma → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2) := by
      intro m
      induction m with
      | zero =>
        intro _
        dsimp only
        rw [List.range'_zero, List.forIn_nil]
        exact ⟨hBase1, fun i hi1 hiLt => by omega⟩
      | succ r ih =>
        intro hr
        have hRange : List.range' 1 (r + 1) 1 = List.range' 1 r 1 ++ [1 + r] := by
          simpa [Nat.mul_one] using List.range'_concat (s := 1) (n := r) (step := 1)
        dsimp only
        rw [hRange, forIn_id_list_append_yield p2Step, List.forIn_cons]
        dsimp only [bind, pure]
        rw [List.forIn_nil]
        dsimp only [bind, pure, p2Step]
        obtain ⟨hBr, hSeedR⟩ := ih (by omega)
        dsimp only [bind, pure, p2Step] at hBr hSeedR
        have hIdxLt : 1 + r < n := by omega
        by_cases hPe : (pre[1 + r]!.task.engine == .pe) = true
        · simp only [hPe, ↓reduceIte]
          obtain ⟨hB', hNe', _, _, hHit'⟩ := hP2InnerSpec (1 + r) hIdxLt pre[1 + r]!.dramAccesses.toList _ hBr
          refine ⟨hB', fun i hi1 hiLt hiPe k hki a ha b hb hRa hRb hAW hBW hOv => ?_⟩
          by_cases hEq : i = 1 + r
          · subst hEq
            have hSome := latestScratchWriterBefore_isSome pre (1 + r) k b.lo b.hi hki a ha hRa hAW hOv
            exact hHit' b hb hRb hBW hSome
          · rw [hNe' i hEq]
            exact hSeedR i hi1 (by omega) hiPe k hki a ha b hb hRa hRb hAW hBW hOv
        · simp only [hPe, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hBr, fun i hi1 hiLt hiPe k hki a ha b hb hRa hRb hAW hBW hOv => ?_⟩
          by_cases hEq : i = 1 + r
          · subst hEq; rw [hiPe] at hPe; exact absurd (engine_beq_self .pe) hPe
          · exact hSeedR i hi1 (by omega) hiPe k hki a ha b hb hRa hRb hAW hBW hOv
    have hS2Eq : s2 = forIn (m := Id) (List.range' 1 (n - 1) 1) s1
        (fun i syncs => pure (ForInStep.yield (p2Step i syncs))) := by
      dsimp only [s2, p2Step, phase2Inner]
      rw [Std.Legacy.Range.forIn_eq_forIn_range', range_1_toList]
      congr 1; funext i syncs
      by_cases hPe : (pre[i]!.task.engine == .pe) = true
      · simp only [hPe, ↓reduceIte, ← Array.forIn_toList]
      · simp only [hPe, Bool.false_eq_true, ↓reduceIte]
    rw [hS2Eq]
    obtain ⟨hB2, hSeed2⟩ := hP2List (n - 1) (Nat.le_refl _)
    refine ⟨hB2.1, hB2.2.1, hB2.2.2.1, hB2.2.2.2,
      fun i hi hiPe k hki a ha b hb hRa hRb hAW hBW hOv => ?_⟩
    exact hSeed2 i (by omega) (by omega) hiPe k hki a ha b hb hRa hRb hAW hBW hOv
  -- Phase 3: fixpoint loop converges in ≤ 6 * n < 8 * n + 2 iterations
  let s3 : Array TaskSyncInfo := forIn (m := Id) [:8 * n + 2] s2 fun _ syncs =>
    if syncStateConverged pre donations syncs = true then pure (ForInStep.done syncs)
    else
      let p := syncStep pre donations syncs
      if (!p.2) = true then pure (ForInStep.done p.1)
      else pure (ForInStep.yield p.1)
  have hConv3 : SyncLoopInv pre s3 ∧ syncStateConverged pre donations s3 = true := by
    dsimp only [s3]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
    exact forIn_id_fixpoint_converges (SyncLoopInv pre) (syncProgressMeasure pre) (6 * n)
      (syncStateConverged pre donations) (syncStep pre donations)
      (fun s _ => syncProgressMeasure_le_6n pre s)
      (fun s hI hNC => syncStep_progress pre donations s hValid hI hNC)
      (8 * n + 2) 0 s2 hInv2 (by omega)
  -- Phase 4: cleanupRedundantHandoffs preserves SyncLoopInv and syncStateConverged
  have hCleanupEq :
      forIn (m := Id) [:n] s3 (fun i s => pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
      s3.map cleanupRedundantHandoffs :=
    cleanupLoop_eq_map n s3 hConv3.1.sizeEq
  have hInv4 : SyncLoopInv pre (s3.map cleanupRedundantHandoffs) := by
    have hMapGet : ∀ i < n, (s3.map cleanupRedundantHandoffs)[i]! = cleanupRedundantHandoffs s3[i]! := by
      intro i hi
      have hiS : i < s3.size := by rw [hConv3.1.sizeEq]; exact hi
      rw [getElem!_pos _ i (by rw [Array.size_map]; exact hiS), Array.getElem_map, ← getElem!_pos s3 i hiS]
    refine ⟨by rw [Array.size_map]; exact hConv3.1.sizeEq,
      fun i hi => by rw [hMapGet i hi]; exact hConv3.1.hasSrc1 i hi,
      fun i hi => by rw [hMapGet i hi]; exact hConv3.1.hasSrc2 i hi,
      fun i hi => by rw [hMapGet i hi]; simp [cleanupRedundantHandoffs, hConv3.1.noSrc2HandoffNe i hi],
      fun i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv => ?_⟩
    rw [hMapGet i hi]
    exact hConv3.1.peScratchSeeded i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv
  have hConv4 : syncStateConverged pre donations (s3.map cleanupRedundantHandoffs) = true :=
    cleanupRedundantHandoffs_preserves_syncStateConverged pre donations s3
      hConv3.1.sizeEq hConv3.1.noSrc2HandoffNe hConv3.2
  have hCompEq : computeSynchronization pre donations = s3.map cleanupRedundantHandoffs := by
    rw [← hCleanupEq]
    unfold computeSynchronization
    dsimp only [Id.run, s3, s2, s1, bind, pure]
    congr 1
    congr 1
    congr 1
    · congr 1; funext i syncs
      cases pre[i]!.src1Storage <;> cases pre[i]!.src1L2Producer? <;> rfl
    · funext i syncs
      by_cases hPe : (pre[i]!.task.engine == .pe) = true
      · simp only [hPe, ↓reduceIte]
        congr 1; congr 1; funext b s
        split
        · cases latestScratchWriterBefore pre i b.lo b.hi <;> rfl
        · rfl
      · simp only [hPe, Bool.false_eq_true, ↓reduceIte]
  dsimp only
  rw [hCompEq]
  exact ⟨hInv4, hConv4⟩

/-- **Main sync-pass completeness theorem**: for ANY well-formed task ordering `pre`
    (arbitrary unbounded `N`, arbitrary NE/PE interleaving) and `donations` satisfying
    `SyncPreValid pre donations`, `computeSynchronization pre donations` is GUARANTEED
    to converge (`syncStateConverged pre donations (computeSynchronization pre donations) = true`). -/
theorem computeSynchronization_complete
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hValid : SyncPreValid pre donations) :
    syncStateConverged pre donations (computeSynchronization pre donations) = true :=
  (computeSynchronization_complete_with_inv pre donations hValid).2

-- ----------------------------------------------------------------------------
-- Direct S5 Verifier Corollary (`verifyPairwiseHazards = .ok ()`)
-- ----------------------------------------------------------------------------

private theorem checkRange_eq_ok (lo hi : Nat) (f : Nat → Except String Unit)
    (h : ∀ i, lo ≤ i → i < hi → f i = .ok ()) :
    checkRange lo hi f = .ok () := by
  have hAux : ∀ d lo, d = hi - lo → (∀ i, lo ≤ i → i < hi → f i = .ok ()) → checkRange lo hi f = .ok () := by
    intro d
    induction d with
    | zero =>
      intro lo hd _
      unfold checkRange
      have hNotLt : ¬ lo < hi := by omega
      simp [hNotLt]
    | succ r ih =>
      intro lo hd hF
      have hLt : lo < hi := by omega
      unfold checkRange
      simp only [hLt, ↓reduceDIte]
      rw [hF lo (Nat.le_refl lo) hLt]
      exact ih (lo + 1) (by omega) (fun i h1 h2 => hF i (by omega) h2)
  exact hAux (hi - lo) lo rfl h

private theorem except_bind_eq_ok {a : Except String Unit} {f : Unit → Except String Unit}
    (h1 : a = .ok ()) (h2 : f () = .ok ()) : (a >>= f) = .ok () := by
  rw [h1]; exact h2

/-- **Direct S5 verifier completeness corollary**: for ANY `(pre, donations)` satisfying
    `SyncPreValid pre donations`, the footprints emitted by `computeSynchronization pre donations`
    are GUARANTEED to pass `Vane.Verify.verifyPairwiseHazards = .ok ()` (covering all L2 hazards,
    all DRAM hazards, and all BAR 3 scratch coherence `depKind ∈ {1, 2}` checks across both NE and PE). -/
theorem computeSynchronization_verifyPairwiseHazards
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hValid : SyncPreValid pre donations) :
    let fps := buildSyncFootprints pre (computeSynchronization pre donations)
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    verifyPairwiseHazards fps tbls.1 tbls.2 lats.1 lats.2 = .ok () := by
  intro fps tbls lats
  obtain ⟨hInv, hConv⟩ := computeSynchronization_complete_with_inv pre donations hValid
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre (computeSynchronization pre donations)
  unfold verifyPairwiseHazards
  apply checkRange_eq_ok
  intro i hi1 hiSz
  have hiPre : i < pre.size := hFpsSz ▸ hiSz
  apply checkRange_eq_ok
  intro k _ hki
  have hkPre : k < pre.size := Nat.lt_trans hki hiPre
  apply except_bind_eq_ok
  · -- A. L2 pairwise hazard checks
    apply checkRange_eq_ok
    intro ia _ hia
    apply checkRange_eq_ok
    intro ib _ hib
    by_cases hConf : ((fps[k]!.l2Accesses[ia]!.isWrite || fps[i]!.l2Accesses[ib]!.isWrite) &&
        vIntervalsOverlap fps[k]!.l2Accesses[ia]!.lo fps[k]!.l2Accesses[ia]!.hi
          fps[i]!.l2Accesses[ib]!.lo fps[i]!.l2Accesses[ib]!.hi) = true
    · simp only [hConf, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
      have hOrd : vL2PairOrdered fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i
          fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! = true :=
        syncStateConverged_s3_s4_l2_ordered pre donations (computeSynchronization pre donations)
          hConv i hiPre k hki ia hia ib hib hConf.1 hConf.2
      rw [hOrd]
      rfl
    · simp only [hConf, Bool.false_eq_true, ↓reduceIte]
  · -- B. DRAM pairwise hazard + BAR 3 scratch coherence checks
    apply checkRange_eq_ok
    intro ia _ hia
    apply checkRange_eq_ok
    intro ib _ hib
    by_cases hConf : (fps[k]!.dramAccesses[ia]!.resource == fps[i]!.dramAccesses[ib]!.resource &&
        (fps[k]!.dramAccesses[ia]!.isWrite || fps[i]!.dramAccesses[ib]!.isWrite) &&
        vIntervalsOverlap fps[k]!.dramAccesses[ia]!.lo fps[k]!.dramAccesses[ia]!.hi
          fps[i]!.dramAccesses[ib]!.lo fps[i]!.dramAccesses[ib]!.hi) = true
    · simp only [hConf, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
      have hResEq : fps[k]!.dramAccesses[ia]!.resource = fps[i]!.dramAccesses[ib]!.resource :=
        barResource_beq_eq hConf.1.1
      have hDramK : fps[k]!.dramAccesses = pre[k]!.dramAccesses :=
        congrArg VerifiedTaskFootprint.dramAccesses (buildSyncFootprints_getElem! pre _ k hkPre)
      have hDramI : fps[i]!.dramAccesses = pre[i]!.dramAccesses :=
        congrArg VerifiedTaskFootprint.dramAccesses (buildSyncFootprints_getElem! pre _ i hiPre)
      have haMem : fps[k]!.dramAccesses[ia]! ∈ pre[k]!.dramAccesses.toList := by
        rw [← hDramK, getElem!_pos _ ia hia]; exact Array.getElem_mem_toList hia
      have hbMem : fps[i]!.dramAccesses[ib]! ∈ pre[i]!.dramAccesses.toList := by
        rw [← hDramI, getElem!_pos _ ib hib]; exact Array.getElem_mem_toList hib
      have hKern : fps[i]!.dramAccesses[ib]!.port = .kernel →
          fps[k]!.dramAccesses[ia]!.isWrite = true ∧ fps[i]!.extProducerTask.isSome = true := by
        intro hP
        obtain ⟨hAW, p, hpEq, _, _⟩ := hValid.kernelProducerValid i hiPre k hki
          fps[k]!.dramAccesses[ia]! haMem fps[i]!.dramAccesses[ib]! hbMem
          hResEq hConf.1.2 hConf.2 hP
        refine ⟨hAW, ?_⟩
        rw [buildSyncFootprints_getElem! pre _ i hiPre]
        simp [hpEq]
      have hNeSrc1 : fps[i]!.engine = .ne → fps[i]!.dramAccesses[ib]!.port = .src1Dma →
          fps[k]!.dramAccesses[ia]!.isWrite = true ∧ fps[i]!.sync.hasSrc1Dma = true := by
        intro hEng hP
        have hPreNe : pre[i]!.task.engine = .ne := by
          rw [buildSyncFootprints_getElem! pre _ i hiPre] at hEng; exact hEng
        obtain ⟨hBW, hHas1⟩ := hValid.neSrc1ReadOnly i hiPre hPreNe fps[i]!.dramAccesses[ib]! hbMem hP
        have hAW : fps[k]!.dramAccesses[ia]!.isWrite = true := by
          rcases hConf.1.2 with h1 | h2
          · exact h1
          · rw [hBW] at h2; cases h2
        refine ⟨hAW, ?_⟩
        rw [buildSyncFootprints_getElem! pre _ i hiPre]
        exact (hInv.hasSrc1 i hiPre).trans hHas1
      have hOrd : vDramPairOrdered fps tbls.1 lats.2[i]! k i
          fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true :=
        syncStateConverged_s1_s2_dram_ordered pre donations (computeSynchronization pre donations)
          hConv i hiPre k hki ia hia ib hib hResEq hConf.1.2 hConf.2 hKern hNeSrc1
      rw [hOrd]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hScRaw : (fps[k]!.dramAccesses[ia]!.resource == .scratch &&
          fps[k]!.dramAccesses[ia]!.isWrite && !fps[i]!.dramAccesses[ib]!.isWrite) = true
      · simp only [hScRaw, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hScRaw
        have hResA : fps[k]!.dramAccesses[ia]!.resource = .scratch := barResource_beq_eq hScRaw.1.1
        have hResB : fps[i]!.dramAccesses[ib]!.resource = .scratch := hResEq.symm.trans hResA
        by_cases hP1 : (fps[i]!.dramAccesses[ib]!.port == .src1Dma) = true
        · simp only [hP1, Bool.true_and]
          have hPort1 : fps[i]!.dramAccesses[ib]!.port = .src1Dma := (dramPort_beq_iff _ _).mp hP1
          have hDk12 : fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2 := by
            cases hEng : pre[i]!.task.engine with
            | pe =>
              have hSeed := (hInv.peScratchSeeded i hiPre hEng k hki
                fps[k]!.dramAccesses[ia]! haMem fps[i]!.dramAccesses[ib]! hbMem
                hResA hResB hScRaw.1.2 hScRaw.2 hConf.2).1 hPort1
              rw [buildSyncFootprints_getElem! pre _ i hiPre]
              exact hSeed
            | ne =>
              have hConv' := hConv
              unfold syncStateConverged at hConv'
              dsimp only at hConv'
              simp only [Bool.and_eq_true] at hConv'
              have hiOk := (syncAllLt_iff _ _).mp hConv'.1 i hiSz
              have hiNe0 : (i == 0) = false := by simp; omega
              simp only [hiNe0, Bool.false_eq_true, ↓reduceIte] at hiOk
              have hkOk := ((syncAllLt_iff _ _).mp hiOk) k hki
              simp only [Bool.and_eq_true] at hkOk
              have hiaOk := ((syncAllLt_iff _ _).mp hkOk.1.1) ia hia
              have hibOk := ((syncAllLt_iff _ _).mp hiaOk) ib hib
              have hConfB : (fps[k]!.dramAccesses[ia]!.resource == fps[i]!.dramAccesses[ib]!.resource &&
                  (fps[k]!.dramAccesses[ia]!.isWrite || fps[i]!.dramAccesses[ib]!.isWrite) &&
                  vIntervalsOverlap fps[k]!.dramAccesses[ia]!.lo fps[k]!.dramAccesses[ia]!.hi
                    fps[i]!.dramAccesses[ib]!.lo fps[i]!.dramAccesses[ib]!.hi) = true := by
                rw [hResEq, hScRaw.1.2, hConf.2]
                have hRefl : (fps[i]!.dramAccesses[ib]!.resource == fps[i]!.dramAccesses[ib]!.resource) = true := by
                  rw [hResB]; rfl
                simp [hRefl]
              split at hibOk
              · have hibOk' : syncDramPairSatisfied pre fps tbls.1 lats.2[i]! k i
                    fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true := hibOk
                unfold syncDramPairSatisfied at hibOk'
                dsimp only at hibOk'
                have hFpsEng : fps[i]!.engine = .ne := by
                  rw [buildSyncFootprints_getElem! pre _ i hiPre]; exact hEng
                rw [hPort1, hFpsEng, hResB, hScRaw.1.2, hScRaw.2] at hibOk'
                simp only [show (DramAccessPort.src1Dma == DramAccessPort.kernel) = false from rfl,
                  show (Engine.ne == Engine.ne) = true from rfl,
                  show (DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
                  show (BarResource.scratch == BarResource.scratch) = true from rfl,
                  Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.not_false,
                  Bool.and_eq_true, beq_iff_eq] at hibOk'
                rw [hibOk'.1]
                exact syncDramWantDepKind_one_or_two pre fps[i]! i fps[i]!.dramAccesses[ib]!
              · exact absurd (by simp only [Bool.and_eq_true] at hConfB; exact hConfB) ‹_›
          have hDkB : (!(fps[i]!.sync.src1DepKind == 1 || fps[i]!.sync.src1DepKind == 2)) = false := by
            rcases hDk12 with h1 | h2
            · simp [h1]
            · simp [h2]
          simp only [hDkB, Bool.false_eq_true, ↓reduceIte]
          have hNotP2 : (fps[i]!.dramAccesses[ib]!.port == .src2Dma) = false := by
            rw [hPort1]; rfl
          simp only [hNotP2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · simp only [hP1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hP2 : (fps[i]!.dramAccesses[ib]!.port == .src2Dma) = true
          · simp only [hP2, Bool.true_and]
            have hPort2 : fps[i]!.dramAccesses[ib]!.port = .src2Dma := (dramPort_beq_iff _ _).mp hP2
            have hPe := hValid.src2OnlyOnPe i hiPre fps[i]!.dramAccesses[ib]! hbMem hPort2
            have hSeed := (hInv.peScratchSeeded i hiPre hPe k hki
              fps[k]!.dramAccesses[ia]! haMem fps[i]!.dramAccesses[ib]! hbMem
              hResA hResB hScRaw.1.2 hScRaw.2 hConf.2).2 hPort2
            have hDk12 : fps[i]!.sync.src2DepKind = 1 ∨ fps[i]!.sync.src2DepKind = 2 := by
              rw [buildSyncFootprints_getElem! pre _ i hiPre]; exact hSeed
            have hDkB : (!(fps[i]!.sync.src2DepKind == 1 || fps[i]!.sync.src2DepKind == 2)) = false := by
              rcases hDk12 with h1 | h2
              · simp [h1]
              · simp [h2]
            simp only [hDkB, Bool.false_eq_true, ↓reduceIte]
          · simp only [hP2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [hScRaw, Bool.false_eq_true, ↓reduceIte]
    · simp only [hConf, Bool.false_eq_true, ↓reduceIte]

end Vane.Proofs.C3Sync
