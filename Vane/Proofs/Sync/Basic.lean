module

import all Vane.Verify
public import Vane.Reach
public import Vane.Verify
import Vane.Proofs.Verify.Basic

public section

namespace Vane.Proofs.Sync

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Reach
open Vane.Verify

-- ============================================================================
-- Pillar 3: L4 Synchronization Soundness (S1–S5 & Buffer Donation Barriers)
-- ============================================================================

/-- Transitive closure of `stepHB` (definitionally identical to `Vane.Proofs.HappensBefore`). -/
abbrev HB (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  Relation.TransGen (fun a b => stepHB fps a b = true) k i

/-- Transitive closure of `stepHBL` (definitionally identical to `Vane.Proofs.HappensBeforeL2`). -/
abbrev HBL (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  Relation.TransGen (fun a b => stepHBL fps a b = true) k i

-- ----------------------------------------------------------------------------
-- Private BEq, Bool, Range, and Array helpers
-- ----------------------------------------------------------------------------

theorem engine_beq_eq {a b : Engine} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem engine_beq_self (a : Engine) : (a == a) = true := by cases a <;> rfl

theorem dramPort_beq_eq {a b : DramAccessPort} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem l2Role_beq_eq {a b : L2AccessRole} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem barResource_beq_eq {a b : BarResource} (h : (a == b) = true) : a = b := by
  cases a with
  | surface i1 s1 =>
    cases b with
    | surface i2 s2 =>
      change ((i1 == i2) && (s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    | scratch | kernel => cases h
  | scratch => cases b <;> first | rfl | cases h
  | kernel => cases b <;> first | rfl | cases h

theorem barResource_beq_self (r : BarResource) : (r == r) = true := by
  cases r with
  | surface idx nm =>
    show (idx == idx && nm == nm) = true
    rw [beq_self_eq_true, beq_self_eq_true]; rfl
  | scratch | kernel => rfl

theorem not_lt_and_lt_eq_false {j i n : Nat} (h1 : j < i) (h2 : i < n) :
    (!(decide (j < i) && decide (i < n))) = false := by
  rw [decide_eq_true h1, decide_eq_true h2]; rfl

theorem not_lt_and_lt_eq_true {j i n : Nat} (h : ¬ (j < i ∧ i < n)) :
    (!(decide (j < i) && decide (i < n))) = true := by
  by_cases h1 : j < i
  · rw [decide_eq_true h1, decide_eq_false (fun h2 => h ⟨h1, h2⟩)]; rfl
  · rw [decide_eq_false h1]; rfl

theorem bool_ite_t {α : Sort _} {a b : α} : (if true = true then a else b) = a := rfl
theorem bool_ite_f {α : Sort _} {a b : α} : (if false = true then a else b) = b := rfl

theorem array_ofFn_congr {α : Type} {n : Nat} {f g : Fin n → α}
    (h : ∀ i, f i = g i) : Array.ofFn f = Array.ofFn g := congrArg Array.ofFn (funext h)

private theorem array_getElem!_push_spec {α : Type} [Inhabited α] (a : Array α) (v : α) (n : Nat)
    (hSz : a.size = n) (P : Nat → α → Prop)
    (hPre : ∀ j < n, P j a[j]!) (hCur : P n v) :
    ∀ j < n + 1, P j (a.push v)[j]! := fun j hj => by
  have h1 : j < (a.push v).size := by rw [Array.size_push, hSz]; exact hj
  rw [getElem!_pos (a.push v) j h1]
  by_cases hjn : j < n
  · have h2 : j < a.size := hSz ▸ hjn
    rw [Array.getElem_push_lt h2, ← getElem!_pos a j h2]
    exact hPre j hjn
  · cases Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.not_lt.mp hjn)
    cases hSz; rw [Array.getElem_push_eq]; exact hCur

theorem anyLt_congr (p q : Nat → Bool) :
    ∀ m, (∀ j < m, p j = q j) → anyLt p m = anyLt q m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    simp only [anyLt, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h r (Nat.lt_succ_self r)]

-- ============================================================================
-- 3A. Program-Order Chains & Wait-Bit Happens-Before Theorems
-- ============================================================================

/-- `vLatestEngBefore` always returns an index strictly less than `i` whose engine matches `eng`. -/
theorem vLatestEngBefore_spec (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ i j, vLatestEngBefore fps eng i = some j →
      j < i ∧ j < fps.size ∧ fps[j]!.engine = eng := by
  intro i
  induction i with
  | zero => intro _ h; cases h
  | succ m ih =>
    intro j h
    unfold vLatestEngBefore at h
    cases hGet : fps[m]? with
    | none =>
      rw [hGet] at h; obtain ⟨h1, h2, h3⟩ := ih j h; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    | some fp =>
      rw [hGet] at h; dsimp only at h
      cases hEng : (fp.engine == eng) with
      | true =>
        rw [hEng] at h; cases h
        obtain ⟨hm, hEq⟩ := Array.getElem?_eq_some_iff.mp hGet
        exact ⟨Nat.lt_succ_self _, hm, by rw [getElem!_pos fps m hm, hEq]; exact engine_beq_eq hEng⟩
      | false =>
        rw [hEng] at h; obtain ⟨h1, h2, h3⟩ := ih j h; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

/-- If there is any task `k < i` with engine `eng`, then `vLatestEngBefore fps eng i = some j`
    for some `j` with `k ≤ j < i`, `j < fps.size`, and `fps[j]!.engine = eng`. -/
theorem vLatestEngBefore_ge_of_mem (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ i k, k < i → k < fps.size → fps[k]!.engine = eng →
      ∃ j, vLatestEngBefore fps eng i = some j ∧ k ≤ j ∧ j < i ∧ j < fps.size ∧ fps[j]!.engine = eng := by
  intro i
  induction i with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    intro k hk hkSz hkEng
    unfold vLatestEngBefore
    by_cases hkm : k = m
    · subst hkm
      rw [Array.getElem?_eq_getElem hkSz]
      have hEngEq : fps[k].engine = eng := by rw [← getElem!_pos fps k hkSz]; exact hkEng
      simp only [hEngEq, engine_beq_self, ↓reduceIte]
      exact ⟨k, rfl, Nat.le_refl _, Nat.lt_succ_self _, hkSz, hkEng⟩
    · have hkLt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      cases hGet : fps[m]? with
      | none => obtain ⟨j, hj, hkj, hjm, hjSz, hjEng⟩ := ih k hkLt hkSz hkEng; exact ⟨j, hj, hkj, Nat.lt_succ_of_lt hjm, hjSz, hjEng⟩
      | some fp =>
        dsimp only
        cases hEng : (fp.engine == eng) with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hmSz, hEq⟩ := Array.getElem?_eq_some_iff.mp hGet
          exact ⟨m, rfl, Nat.le_of_lt hkLt, Nat.lt_succ_self _, hmSz, by rw [getElem!_pos fps m hmSz, hEq]; exact engine_beq_eq hEng⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨j, hj, hkj, hjm, hjSz, hjEng⟩ := ih k hkLt hkSz hkEng
          exact ⟨j, hj, hkj, Nat.lt_succ_of_lt hjm, hjSz, hjEng⟩

theorem vLatestEngBefore_congr (fps1 fps2 : Array VerifiedTaskFootprint)
    (hSz : fps1.size = fps2.size)
    (hEng : ∀ m (hm : m < fps1.size), fps1[m].engine = (fps2[m]'(hSz ▸ hm)).engine)
    (eng : Engine) : ∀ m, vLatestEngBefore fps1 eng m = vLatestEngBefore fps2 eng m := by
  intro m
  induction m with
  | zero => rfl
  | succ r ih =>
    unfold vLatestEngBefore
    by_cases hr : r < fps1.size
    · rw [Array.getElem?_eq_getElem hr, Array.getElem?_eq_getElem (hSz ▸ hr)]
      dsimp only
      rw [hEng r hr, ih]
    · rw [Array.getElem?_eq_none (Nat.not_lt.mp hr),
          Array.getElem?_eq_none (Nat.not_lt.mp (hSz ▸ hr)), ih]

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
    cases Nat.le_antisymm hiLe (Nat.sub_eq_zero_iff_le.mp hrem.symm)
    unfold vLatestEngArraysAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hneSz, hpeSz, hnePre, hpePre⟩
  | succ r ih =>
    intro i lastNe lastPe neArr peArr hrem hiLe hneSz hpeSz hlastNe hlastPe hnePre hpePre
    have hlt : i < n := Nat.lt_of_sub_ne_zero (hrem ▸ Nat.succ_ne_zero r)
    unfold vLatestEngArraysAux
    simp only [hlt, ↓reduceDIte]
    have hnePre' := array_getElem!_push_spec neArr lastNe i hneSz
      (fun j x => x = vLatestEngBefore fps .ne j) hnePre hlastNe
    have hpePre' := array_getElem!_push_spec peArr lastPe i hpeSz
      (fun j x => x = vLatestEngBefore fps .pe j) hpePre hlastPe
    have hnextEq :
        (match fps[i]? with
         | some fp => match fp.engine with | .ne => (some i, lastPe) | .pe => (lastNe, some i)
         | none => (lastNe, lastPe)) =
        (vLatestEngBefore fps .ne (i + 1), vLatestEngBefore fps .pe (i + 1)) := by
      unfold vLatestEngBefore
      cases hget : fps[i]? with
      | none => rw [hlastNe, hlastPe]
      | some fp =>
        cases heng : fp.engine <;>
          simp only [heng, hlastNe, hlastPe,
            show (Engine.ne == Engine.ne) = true from rfl,
            show (Engine.ne == Engine.pe) = false from rfl,
            show (Engine.pe == Engine.pe) = true from rfl,
            show (Engine.pe == Engine.ne) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
    exact ih (i + 1) _ _ (neArr.push lastNe) (peArr.push lastPe)
      (by rw [Nat.sub_succ, ← hrem]; rfl) hlt
      (by rw [Array.size_push, hneSz]) (by rw [Array.size_push, hpeSz])
      (congrArg Prod.fst hnextEq) (congrArg Prod.snd hnextEq) hnePre' hpePre'

theorem vLatestEngArrays_spec_local (fps : Array VerifiedTaskFootprint) :
    (vLatestEngArrays fps).1.size = fps.size ∧
    (vLatestEngArrays fps).2.size = fps.size ∧
    (∀ i < fps.size, (vLatestEngArrays fps).1[i]! = vLatestEngBefore fps .ne i) ∧
    (∀ i < fps.size, (vLatestEngArrays fps).2[i]! = vLatestEngBefore fps .pe i) :=
  vLatestEngArraysAux_spec_local fps fps.size fps.size 0 none none
    (Array.mkEmpty fps.size) (Array.mkEmpty fps.size)
    (Nat.sub_zero _).symm (Nat.zero_le _) Array.size_empty Array.size_empty rfl rfl
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- Whole-task `HB` implies L2-level `HBL`. -/
theorem hb_imp_hbl (fps : Array VerifiedTaskFootprint) {k i : Nat} (h : HB fps k i) : HBL fps k i :=
  Vane.Proofs.happensBefore_imp_l2 fps h

private theorem latestEng_transGen_step {R : Nat → Nat → Prop}
    (fps : Array VerifiedTaskFootprint) (eng : Engine) {k i : Nat}
    (hki : k < i) (hiSz : i < fps.size) (hkEng : fps[k]!.engine = eng)
    (hStep : ∀ p, vLatestEngBefore fps eng i = some p → p < i → p < fps.size → fps[p]!.engine = eng → Relation.TransGen R p i)
    (hPrev : ∀ p, k < p → p < i → p < fps.size → fps[p]!.engine = eng → Relation.TransGen R k p) :
    Relation.TransGen R k i := by
  obtain ⟨p, hpEq, hkp, hpi, hpSz, hpEng⟩ :=
    vLatestEngBefore_ge_of_mem fps eng i k hki (Nat.lt_trans hki hiSz) hkEng
  by_cases hEq : k = p
  · subst hEq; exact hStep k hpEq hpi hpSz hpEng
  · exact Relation.TransGen.trans (hPrev p (Nat.lt_of_le_of_ne hkp hEq) hpi hpSz hpEng) (hStep p hpEq hpi hpSz hpEng)

/-- PE L2 program-order chain: for ANY two PE tasks `k < j < fps.size`, `HBL fps k j` holds unconditionally! -/
theorem pe_l2_programOrder_chain (fps : Array VerifiedTaskFootprint) :
    ∀ j k, k < j → j < fps.size →
      fps[k]!.engine = .pe → fps[j]!.engine = .pe → HBL fps k j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro k hkj hjSz hkEng hjEng
    refine latestEng_transGen_step fps .pe hkj hjSz hkEng (fun p hpEq hpj _ _ => ?_)
      (fun p hkp hpj hpSz hpEng => ih p hpj k hkp hpSz hkEng hpEng)
    apply Relation.TransGen.single; unfold stepHBL
    rw [not_lt_and_lt_eq_false hpj hjSz]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [hjEng, hpEq, engine_beq_self, beq_self_eq_true, Bool.and_self, Bool.or_true]

/-- Setting `0x4104` `src1WaitNe5` establishes a direct whole-task `HB` edge
    from EVERY earlier NE task `k < i`. -/
theorem waitNe5_implies_hb_all_prior_ne (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size) (hkNe : fps[k]!.engine = .ne)
    (hw5 : fps[i]!.sync.src1WaitNe5 = true) :
    HB fps k i := by
  apply Relation.TransGen.single
  unfold stepHB
  rw [not_lt_and_lt_eq_false hki hiSz]
  simp only [Bool.false_eq_true, ↓reduceIte, hkNe, engine_beq_self, hw5, Bool.and_self, Bool.true_or]

/-- Setting `0x4104` `src1WaitPe22` establishes a direct whole-task `HB` edge from the latest earlier PE task. -/
theorem waitPe22_implies_hb_latest_pe (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (hiSz : i < fps.size) (hLat : vLatestEngBefore fps .pe i = some j)
    (hw22 : fps[i]!.sync.src1WaitPe22 = true) :
    HB fps j i := by
  obtain ⟨hji, _, hjPe⟩ := vLatestEngBefore_spec fps .pe i j hLat
  apply Relation.TransGen.single
  unfold stepHB
  rw [not_lt_and_lt_eq_false hji hiSz]
  simp only [Bool.false_eq_true, ↓reduceIte, hjPe, hLat, engine_beq_self, beq_self_eq_true, hw22,
    Bool.and_self, Bool.or_true]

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
    exact latestEng_transGen_step fps .pe hkj hjSz hkPe
      (fun p hpEq _ _ _ => waitPe22_implies_hb_latest_pe fps p j hjSz hpEq (hChain j hkj (Nat.le_refl j) hjPe))
      (fun p hkp hpj hpSz hpPe => ih p hpj k hkp hpSz hkPe hpPe
        (fun q hkq hqp hqPe => hChain q hkq (Nat.le_trans hqp (Nat.le_of_lt hpj)) hqPe))

/-- Setting `0x4104` `src1WaitPe22` on task `i` plus chaining `0x4104` `src1WaitPe22` across
    intermediate PE tasks `k < p < i` establishes whole-task `HB fps k i` from ANY earlier PE task `k < i`. -/
theorem waitPe22_chain_implies_hb_prior_pe (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size) (hkPe : fps[k]!.engine = .pe)
    (hw22 : fps[i]!.sync.src1WaitPe22 = true)
    (hChain : ∀ p, k < p → p < i → fps[p]!.engine = .pe → fps[p]!.sync.src1WaitPe22 = true) :
    HB fps k i :=
  latestEng_transGen_step fps .pe hki hiSz hkPe
    (fun p hpEq _ _ _ => waitPe22_implies_hb_latest_pe fps p i hiSz hpEq hw22)
    (fun p hkp hpi hpSz hpPe => pe_waitPe22_chain_hb fps p k hkp hpSz hkPe hpPe
      (fun q hkq hqp hqPe => hChain q hkq (Nat.lt_of_le_of_lt hqp hpi) hqPe))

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
    HBL fps k i :=
  latestEng_transGen_step fps .pe hki hiSz hkPe
    (fun p hpEq _ _ _ => hb_imp_hbl fps (waitPe22_implies_hb_latest_pe fps p i hiSz hpEq hw22))
    (fun p hkp _ hpSz hpPe => pe_l2_programOrder_chain fps p k hkp hpSz hkPe hpPe)

-- SyncWaitLe (moved from 3B; shared by Cleanup, Coverage and 3E)

/-- Partial order on `TaskSyncInfo` adding whole-task wait bits while preserving DMA ports and dep fields. -/
structure SyncWaitLe (s1 s2 : TaskSyncInfo) : Prop where
  waitNe5 : s1.src1WaitNe5 = true → s2.src1WaitNe5 = true
  waitPe22 : s1.src1WaitPe22 = true → s2.src1WaitPe22 = true
  src2WaitNe5 : s1.src2WaitNe5 = true → s2.src2WaitNe5 = true
  src2WaitPe22 : s1.src2WaitPe22 = true → s2.src2WaitPe22 = true
  sameDma1 : s1.hasSrc1Dma = s2.hasSrc1Dma
  sameKind1 : s1.src1DepKind = s2.src1DepKind
  sameDist1 : s1.src1DepDist = s2.src1DepDist

end Vane.Proofs.Sync
