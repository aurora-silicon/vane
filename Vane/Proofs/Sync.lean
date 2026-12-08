module

public import Vane.IR.Validate
public import Vane.Backend.SyncAndEmit
import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.Alloc
import Vane.Proofs.DmaView
import Vane.Proofs.ProofHelpers
import Vane.Proofs.Verify
public import Vane.Reach

public section

namespace Vane.Proofs.Sync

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

-- ----------------------------------------------------------------------------
-- Private BEq, Bool, Range, and Array helpers
-- ----------------------------------------------------------------------------

private theorem engine_beq_iff (a b : Engine) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide
private theorem engine_beq_self (a : Engine) : (a == a) = true := by cases a <;> rfl
private theorem dramPort_beq_iff (a b : DramAccessPort) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide
private theorem l2Role_beq_iff (a b : L2AccessRole) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide

private theorem barResource_beq_eq {a b : BarResource} (h : (a == b) = true) : a = b := by
  cases a with
  | surface i1 s1 =>
    cases b with
    | surface i2 s2 =>
      change ((i1 == i2) && (s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    | scratch | kernel => cases h
  | scratch => cases b <;> first | rfl | cases h
  | kernel => cases b <;> first | rfl | cases h

private theorem barResource_beq_self (r : BarResource) : (r == r) = true := by
  cases r with
  | surface idx nm => show (idx == idx && nm == nm) = true; simp
  | scratch | kernel => rfl

private theorem not_lt_and_lt_eq_false {j i n : Nat} (h1 : j < i) (h2 : i < n) :
    (!(decide (j < i) && decide (i < n))) = false := by simp [h1, h2]

private theorem not_lt_and_lt_eq_true {j i n : Nat} (h : ¬ (j < i ∧ i < n)) :
    (!(decide (j < i) && decide (i < n))) = true := by
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases h1 : j < i
  · exact Or.inr fun h2 => h ⟨h1, h2⟩
  · exact Or.inl h1

private theorem array_ofFn_congr {α : Type} {n : Nat} {f g : Fin n → α}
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
    simpa [Array.getElem_push, hSz] using hCur

private theorem anyLt_congr (p q : Nat → Bool) :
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
      simp only [hGet] at h; obtain ⟨h1, h2, h3⟩ := ih j h; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    | some fp =>
      simp only [hGet] at h
      cases hEng : (fp.engine == eng) with
      | true =>
        simp only [hEng, ↓reduceIte, Option.some.injEq] at h; subst h
        obtain ⟨hm, hEq⟩ := Array.getElem?_eq_some_iff.mp hGet
        exact ⟨Nat.lt_succ_self _, hm, by rw [getElem!_pos fps m hm, hEq]; exact (engine_beq_iff _ _).mp hEng⟩
      | false =>
        simp only [hEng, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h1, h2, h3⟩ := ih j h; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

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
      have hEngEq : fps[k].engine = eng := by simpa [getElem!_pos fps k hkSz] using hkEng
      simp only [(engine_beq_iff _ _).mpr hEngEq, ↓reduceIte]
      exact ⟨k, rfl, Nat.le_refl _, Nat.lt_succ_self _, hkSz, hkEng⟩
    · have hkLt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      cases hGet : fps[m]? with
      | none => obtain ⟨j, hj, hkj, hjm, hjSz, hjEng⟩ := ih k hkLt hkSz hkEng; exact ⟨j, hj, hkj, Nat.lt_succ_of_lt hjm, hjSz, hjEng⟩
      | some fp =>
        cases hEng : (fp.engine == eng) with
        | true =>
          simp only [hEng, ↓reduceIte]
          obtain ⟨hmSz, hEq⟩ := Array.getElem?_eq_some_iff.mp hGet
          exact ⟨m, rfl, Nat.le_of_lt hkLt, Nat.lt_succ_self _, hmSz, by rw [getElem!_pos fps m hmSz, hEq]; exact (engine_beq_iff _ _).mp hEng⟩
        | false =>
          simp only [hEng, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨j, hj, hkj, hjm, hjSz, hjEng⟩ := ih k hkLt hkSz hkEng
          exact ⟨j, hj, hkj, Nat.lt_succ_of_lt hjm, hjSz, hjEng⟩

private theorem vLatestEngBefore_congr (fps1 fps2 : Array VerifiedTaskFootprint)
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
      | none => simp [hlastNe, hlastPe]
      | some fp =>
        cases heng : fp.engine <;>
          simp [heng, hlastNe, hlastPe,
            show (Engine.ne == Engine.ne) = true from rfl,
            show (Engine.ne == Engine.pe) = false from rfl,
            show (Engine.pe == Engine.pe) = true from rfl,
            show (Engine.pe == Engine.ne) = false from rfl]
    exact ih (i + 1) _ _ (neArr.push lastNe) (peArr.push lastPe)
      (by rw [Nat.sub_succ, ← hrem]; rfl) hlt
      (by rw [Array.size_push, hneSz]) (by rw [Array.size_push, hpeSz])
      (congrArg Prod.fst hnextEq) (congrArg Prod.snd hnextEq) hnePre' hpePre'

private theorem vLatestEngArrays_spec_local (fps : Array VerifiedTaskFootprint) :
    (vLatestEngArrays fps).1.size = fps.size ∧
    (vLatestEngArrays fps).2.size = fps.size ∧
    (∀ i < fps.size, (vLatestEngArrays fps).1[i]! = vLatestEngBefore fps .ne i) ∧
    (∀ i < fps.size, (vLatestEngArrays fps).2[i]! = vLatestEngBefore fps .pe i) :=
  vLatestEngArraysAux_spec_local fps fps.size fps.size 0 none none
    (Array.mkEmpty fps.size) (Array.mkEmpty fps.size)
    (Nat.sub_zero _).symm (Nat.zero_le _) (by simp) (by simp) rfl rfl
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- Whole-task `HB` implies L2-level `HBL`. -/
theorem hb_imp_hbl (fps : Array VerifiedTaskFootprint) {k i : Nat} (h : HB fps k i) : HBL fps k i :=
  Vane.Proofs.happensBefore_imp_l2 fps h

private theorem eng_l2_programOrder_chain (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ j k, k < j → j < fps.size →
      fps[k]!.engine = eng → fps[j]!.engine = eng → HBL fps k j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro k hkj hjSz hkEng hjEng
    obtain ⟨p, hpEq, hkp, hpj, hpSz, hpEng⟩ :=
      vLatestEngBefore_ge_of_mem fps eng j k hkj (Nat.lt_trans hkj hjSz) hkEng
    have hStep : stepHBL fps p j = true := by
      unfold stepHBL
      rw [not_lt_and_lt_eq_false hpj hjSz]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases eng <;> simp [hjEng, hpEq, engine_beq_self]
    by_cases hEq : k = p
    · subst hEq; exact Relation.TransGen.single hStep
    · exact Relation.TransGen.tail (ih p hpj k (Nat.lt_of_le_of_ne hkp hEq) hpSz hkEng hpEng) hStep

/-- PE L2 program-order chain: for ANY two PE tasks `k < j < fps.size`, `HBL fps k j` holds unconditionally! -/
theorem pe_l2_programOrder_chain (fps : Array VerifiedTaskFootprint) :
    ∀ j k, k < j → j < fps.size →
      fps[k]!.engine = .pe → fps[j]!.engine = .pe → HBL fps k j :=
  eng_l2_programOrder_chain fps .pe

/-- NE L2 program-order chain: for ANY two NE tasks `k < j < fps.size`, `HBL fps k j` holds unconditionally! -/
theorem ne_l2_programOrder_chain (fps : Array VerifiedTaskFootprint) :
    ∀ j k, k < j → j < fps.size →
      fps[k]!.engine = .ne → fps[j]!.engine = .ne → HBL fps k j :=
  eng_l2_programOrder_chain fps .ne

/-- Setting `0x4104` `src1WaitNe5` establishes a direct whole-task `HB` edge
    from EVERY earlier NE task `k < i`. -/
theorem waitNe5_implies_hb_all_prior_ne (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size) (hkNe : fps[k]!.engine = .ne)
    (hw5 : fps[i]!.sync.src1WaitNe5 = true) :
    HB fps k i := by
  apply Relation.TransGen.single
  unfold stepHB
  rw [not_lt_and_lt_eq_false hki hiSz]
  simp [hkNe, engine_beq_self, hw5]

/-- Setting `0x4104` `src1WaitPe22` establishes a direct whole-task `HB` edge from the latest earlier PE task. -/
theorem waitPe22_implies_hb_latest_pe (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (hiSz : i < fps.size) (hLat : vLatestEngBefore fps .pe i = some j)
    (hw22 : fps[i]!.sync.src1WaitPe22 = true) :
    HB fps j i := by
  obtain ⟨hji, _, hjPe⟩ := vLatestEngBefore_spec fps .pe i j hLat
  apply Relation.TransGen.single
  unfold stepHB
  rw [not_lt_and_lt_eq_false hji hiSz]
  simp [hjPe, hLat, engine_beq_self, hw22]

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
    · exact Relation.TransGen.trans
        (ih p hpj k (Nat.lt_of_le_of_ne hkp hEq) hpSz hkPe hpPe
          (fun q hkq hqp hqPe => hChain q hkq (Nat.le_trans hqp (Nat.le_of_lt hpj)) hqPe))
        hStep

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
  · exact Relation.TransGen.trans
      (pe_waitPe22_chain_hb fps p k (Nat.lt_of_le_of_ne hkp hEq) hpSz hkPe hpPe
        (fun q hkq hqp hqPe => hChain q hkq (Nat.lt_of_le_of_lt hqp hpi) hqPe))
      hStep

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
  · exact Relation.TransGen.trans (pe_l2_programOrder_chain fps p k (Nat.lt_of_le_of_ne hkp hEq) hpSz hkPe hpPe) hStep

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
  have hLat := vLatestEngBefore_congr fps1 fps2 hSz (fun m hm => (hSame m hm).1) .pe
  intro j i h
  unfold stepHB at h ⊢
  by_cases hlt : j < i ∧ i < fps1.size
  · rw [not_lt_and_lt_eq_false hlt.1 hlt.2] at h
    rw [not_lt_and_lt_eq_false hlt.1 (hSz ▸ hlt.2)]
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hjLt : j < fps1.size := Nat.lt_trans hlt.1 hlt.2
    have hSj := hSame j hjLt
    have hSi := hSame i hlt.2
    rw [getElem!_pos fps1 j hjLt, getElem!_pos fps1 i hlt.2] at h
    rw [getElem!_pos fps2 j (hSz ▸ hjLt), getElem!_pos fps2 i (hSz ▸ hlt.2), ← hLat i, ← hSj.1]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with ⟨hNe, hw5⟩ | ⟨⟨hPe, hLp⟩, hw22⟩
    · exact Or.inl ⟨hNe, hSi.2.2.2.waitNe5 hw5⟩
    · exact Or.inr ⟨⟨hPe, hLp⟩, hSi.2.2.2.waitPe22 hw22⟩
  · rw [not_lt_and_lt_eq_true hlt] at h; cases h

/-- Apply `cleanupRedundantHandoffs` to every footprint in `fps`. -/
@[expose] def cleanupFootprints (fps : Array VerifiedTaskFootprint) : Array VerifiedTaskFootprint :=
  fps.map fun fp => { fp with sync := cleanupRedundantHandoffs fp.sync }

private theorem cleanupFootprints_getElem! (fps : Array VerifiedTaskFootprint) (j : Nat)
    (hj : j < fps.size) :
    (cleanupFootprints fps)[j]! = { fps[j]! with sync := cleanupRedundantHandoffs fps[j]!.sync } := by
  rw [getElem!_pos (cleanupFootprints fps) j (by rw [cleanupFootprints, Array.size_map]; exact hj)]
  simp only [cleanupFootprints, Array.getElem_map]
  rw [← getElem!_pos fps j hj]

/-- Equivalence between two footprint arrays agreeing on size and every field relevant to
    whole-task `HB`/`HBL`, reachability tables, and DRAM pair ordering (all fields except
    redundant handoff bits). Unifies all `cleanupFootprints_preserves_*` congruence proofs. -/
private structure FootprintWaitEquiv (fps1 fps2 : Array VerifiedTaskFootprint) : Prop where
  sizeEq : fps1.size = fps2.size
  engine : ∀ i < fps1.size, fps1[i]!.engine = fps2[i]!.engine
  isMultiBatch : ∀ i < fps1.size, fps1[i]!.isMultiBatch = fps2[i]!.isMultiBatch
  extProducerTask : ∀ i < fps1.size, fps1[i]!.extProducerTask = fps2[i]!.extProducerTask
  dramAccesses : ∀ i < fps1.size, fps1[i]!.dramAccesses = fps2[i]!.dramAccesses
  waitNe5 : ∀ i < fps1.size, fps1[i]!.sync.src1WaitNe5 = fps2[i]!.sync.src1WaitNe5
  waitPe22 : ∀ i < fps1.size, fps1[i]!.sync.src1WaitPe22 = fps2[i]!.sync.src1WaitPe22
  src2WaitNe5 : ∀ i < fps1.size, fps1[i]!.sync.src2WaitNe5 = fps2[i]!.sync.src2WaitNe5
  src2WaitPe22 : ∀ i < fps1.size, fps1[i]!.sync.src2WaitPe22 = fps2[i]!.sync.src2WaitPe22
  hasSrc1Dma : ∀ i < fps1.size, fps1[i]!.sync.hasSrc1Dma = fps2[i]!.sync.hasSrc1Dma
  hasSrc2Dma : ∀ i < fps1.size, fps1[i]!.sync.hasSrc2Dma = fps2[i]!.sync.hasSrc2Dma
  src1DepKind : ∀ i < fps1.size, fps1[i]!.sync.src1DepKind = fps2[i]!.sync.src1DepKind
  src1DepDist : ∀ i < fps1.size, fps1[i]!.sync.src1DepDist = fps2[i]!.sync.src1DepDist
  src2DepKind : ∀ i < fps1.size, fps1[i]!.sync.src2DepKind = fps2[i]!.sync.src2DepKind
  src2DepDist : ∀ i < fps1.size, fps1[i]!.sync.src2DepDist = fps2[i]!.sync.src2DepDist

private theorem cleanupFootprints_waitEquiv (fps : Array VerifiedTaskFootprint) :
    FootprintWaitEquiv (cleanupFootprints fps) fps := by
  have hSz : (cleanupFootprints fps).size = fps.size := Array.size_map
  refine ⟨hSz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro i hi; rw [cleanupFootprints_getElem! fps i (hSz ▸ hi)]
  all_goals unfold cleanupRedundantHandoffs; rfl

private theorem FootprintWaitEquiv.vLatestEngBefore {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (eng : Engine) (m : Nat) :
    Vane.Verify.vLatestEngBefore fps1 eng m = Vane.Verify.vLatestEngBefore fps2 eng m :=
  vLatestEngBefore_congr fps1 fps2 hEq.sizeEq
    (fun r hr => by rw [← getElem!_pos fps1 r hr, ← getElem!_pos fps2 r (hEq.sizeEq ▸ hr)]; exact hEq.engine r hr) eng m

private theorem FootprintWaitEquiv.vLatestEngArrays {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) :
    Vane.Verify.vLatestEngArrays fps1 = Vane.Verify.vLatestEngArrays fps2 := by
  obtain ⟨h1a, h2a, h3a, h4a⟩ := vLatestEngArrays_spec_local fps1
  obtain ⟨h1b, h2b, h3b, h4b⟩ := vLatestEngArrays_spec_local fps2
  apply Prod.ext
  · apply Array.ext (h1a.trans (hEq.sizeEq.trans h1b.symm))
    intro i hi1 hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
        h3a i (h1a ▸ hi1), h3b i (h1b ▸ hi2), hEq.vLatestEngBefore]
  · apply Array.ext (h2a.trans (hEq.sizeEq.trans h2b.symm))
    intro i hi1 hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
        h4a i (h2a ▸ hi1), h4b i (h2b ▸ hi2), hEq.vLatestEngBefore]

private theorem FootprintWaitEquiv.stepHB {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (j i : Nat) :
    Vane.Verify.stepHB fps1 j i = Vane.Verify.stepHB fps2 j i := by
  unfold Vane.Verify.stepHB
  rw [hEq.sizeEq]
  by_cases hlt : j < i ∧ i < fps2.size
  · have hi1 : i < fps1.size := hEq.sizeEq.symm ▸ hlt.2
    have hj1 : j < fps1.size := Nat.lt_trans hlt.1 hi1
    rw [not_lt_and_lt_eq_false hlt.1 hlt.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hEq.engine j hj1, hEq.waitNe5 i hi1, hEq.waitPe22 i hi1, hEq.vLatestEngBefore]
  · simp [not_lt_and_lt_eq_true hlt]

private theorem FootprintWaitEquiv.stepHBL {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (j i : Nat) :
    Vane.Verify.stepHBL fps1 j i = Vane.Verify.stepHBL fps2 j i := by
  unfold Vane.Verify.stepHBL
  rw [hEq.sizeEq, hEq.stepHB]
  by_cases hlt : j < i ∧ i < fps2.size
  · have hi1 : i < fps1.size := hEq.sizeEq.symm ▸ hlt.2
    rw [not_lt_and_lt_eq_false hlt.1 hlt.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hEq.engine i hi1, hEq.vLatestEngBefore, hEq.vLatestEngBefore]
  · simp [not_lt_and_lt_eq_true hlt]

private theorem FootprintWaitEquiv.buildHBReachTables {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) :
    Vane.Verify.buildHBReachTables fps1 = Vane.Verify.buildHBReachTables fps2 := by
  unfold Vane.Verify.buildHBReachTables
  rw [hEq.vLatestEngArrays, hEq.sizeEq]
  dsimp only
  let hbMatOf := fun (a : Array VerifiedTaskFootprint) =>
    Array.ofFn (n := fps2.size) fun iFin =>
      let ti := a[iFin.val]!
      let latestPe := (Vane.Verify.vLatestEngArrays fps2).2[iFin.val]!
      Array.ofFn (n := iFin.val) fun jFin =>
        let tj := a[jFin.val]!
        (tj.engine == .ne && ti.sync.src1WaitNe5) ||
        (tj.engine == .pe && latestPe == some jFin.val && ti.sync.src1WaitPe22)
  have hHbMat : hbMatOf fps1 = hbMatOf fps2 :=
    array_ofFn_congr fun iFin => array_ofFn_congr fun jFin => by
      have hi1 : iFin.val < fps1.size := hEq.sizeEq.symm ▸ iFin.isLt
      have hj1 : jFin.val < fps1.size := Nat.lt_trans jFin.isLt hi1
      dsimp only
      rw [hEq.engine jFin.val hj1, hEq.waitNe5 iFin.val hi1, hEq.waitPe22 iFin.val hi1]
  dsimp only [hbMatOf] at hHbMat
  rw [hHbMat]
  apply congrArg (Prod.mk _)
  apply congrArg (fun f => reachTableAux f fps2.size fps2.size)
  funext j i
  split
  · apply congrArg (fun a => a[i]![j]!)
    exact array_ofFn_congr fun iFin => array_ofFn_congr fun jFin => by
      rw [hEq.engine iFin.val (hEq.sizeEq.symm ▸ iFin.isLt)]
  · rfl

private theorem FootprintWaitEquiv.anyLt_ne {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (p : Nat → Bool) (i : Nat) (hi : i < fps1.size) :
    anyLt (fun j => fps1[j]!.engine == .ne && p j) i =
    anyLt (fun j => fps2[j]!.engine == .ne && p j) i :=
  anyLt_congr _ _ i fun j hj => by rw [hEq.engine j (Nat.lt_trans hj hi)]

private theorem FootprintWaitEquiv.vSrc2Wait5 {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (hbEq : Nat → Nat → Bool) (k i : Nat) (hki : k < i) (hi : i < fps1.size) :
    Vane.Verify.vSrc2Wait5 fps1 hbEq k i = Vane.Verify.vSrc2Wait5 fps2 hbEq k i := by
  unfold Vane.Verify.vSrc2Wait5; dsimp only
  rw [hEq.src2WaitNe5 i hi, hEq.engine k (Nat.lt_trans hki hi), hEq.anyLt_ne (hbEq k) i hi]

private theorem FootprintWaitEquiv.vSrc1Wait5 {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (hbEq : Nat → Nat → Bool) (k i : Nat) (hki : k < i) (hi : i < fps1.size) :
    Vane.Verify.vSrc1Wait5 fps1 hbEq k i = Vane.Verify.vSrc1Wait5 fps2 hbEq k i := by
  unfold Vane.Verify.vSrc1Wait5; dsimp only
  rw [hEq.waitNe5 i hi, hEq.engine k (Nat.lt_trans hki hi), hEq.anyLt_ne (hbEq k) i hi]

private theorem FootprintWaitEquiv.vSrc2Kind {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (hbEq : Nat → Nat → Bool) (k i : Nat) (hi : i < fps1.size) :
    Vane.Verify.vSrc2Kind fps1 hbEq k i = Vane.Verify.vSrc2Kind fps2 hbEq k i := by
  have hi1 : i - 1 < fps1.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
  unfold Vane.Verify.vSrc2Kind; dsimp only
  rw [hEq.engine (i - 1) hi1, hEq.hasSrc2Dma i hi, hEq.src2DepKind i hi, hEq.src2DepDist i hi]

private theorem FootprintWaitEquiv.syncDramPairSatisfied {fps1 fps2 : Array VerifiedTaskFootprint}
    (hEq : FootprintWaitEquiv fps1 fps2) (pre : Array PreparedEmitTask)
    (hbTbl : Array (Array Bool)) (latestPe : Option Nat)
    (k i : Nat) (hki : k < i) (hi : i < fps1.size) (a b : VerifiedDramAccess) :
    Vane.Backend.SyncAndEmit.syncDramPairSatisfied pre fps1 hbTbl latestPe k i a b =
    Vane.Backend.SyncAndEmit.syncDramPairSatisfied pre fps2 hbTbl latestPe k i a b := by
  have hi1 : i - 1 < fps1.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
  unfold Vane.Backend.SyncAndEmit.syncDramPairSatisfied syncDramWantDepKind vDramRawKind vSrc2Wait22
  unfold vSrc1DramReadsFromWrite
  dsimp only
  rw [hEq.vSrc2Kind (fun x y => x == y || reachB hbTbl x y) k i hi,
      hEq.vSrc2Wait5 (fun x y => x == y || reachB hbTbl x y) k i hki hi,
      hEq.engine i hi, hEq.extProducerTask i hi, hEq.isMultiBatch i hi,
      hEq.dramAccesses i hi, hEq.dramAccesses (i - 1) hi1,
      hEq.src1DepKind i hi, hEq.src1DepDist i hi, hEq.hasSrc1Dma i hi, hEq.src2WaitPe22 i hi]

/-- `cleanupRedundantHandoffs` preserves `stepHB` identically (since `stepHB` does not depend on handoff bits). -/
theorem cleanupFootprints_preserves_stepHB (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHB (cleanupFootprints fps) j i = stepHB fps j i :=
  (cleanupFootprints_waitEquiv fps).stepHB j i

/-- `cleanupRedundantHandoffs` preserves `stepHBL` identically. -/
theorem cleanupFootprints_preserves_stepHBL (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHBL (cleanupFootprints fps) j i = stepHBL fps j i :=
  (cleanupFootprints_waitEquiv fps).stepHBL j i

/-- `cleanupRedundantHandoffs` preserves `HB` and `HBL` relations identically! -/
theorem cleanupFootprints_preserves_hb_hbl (fps : Array VerifiedTaskFootprint) (k i : Nat) :
    (HB (cleanupFootprints fps) k i ↔ HB fps k i) ∧
    (HBL (cleanupFootprints fps) k i ↔ HBL fps k i) := by
  have hHB : (fun a b => stepHB (cleanupFootprints fps) a b = true) = (fun a b => stepHB fps a b = true) :=
    funext fun a => funext fun b => by rw [cleanupFootprints_preserves_stepHB]
  have hHBL : (fun a b => stepHBL (cleanupFootprints fps) a b = true) = (fun a b => stepHBL fps a b = true) :=
    funext fun a => funext fun b => by rw [cleanupFootprints_preserves_stepHBL]
  exact ⟨by unfold HB; rw [hHB], by unfold HBL; rw [hHBL]⟩

/-- `cleanupRedundantHandoffs` preserves `buildHBReachTables` identically! -/
theorem cleanupFootprints_preserves_buildHBReachTables (fps : Array VerifiedTaskFootprint) :
    buildHBReachTables (cleanupFootprints fps) = buildHBReachTables fps :=
  (cleanupFootprints_waitEquiv fps).buildHBReachTables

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
      · exact hPrev i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hEq)
    · intro hAll
      exact ⟨fun i hi => hAll i (Nat.lt_succ_of_lt hi), hAll m (Nat.lt_succ_self _)⟩

/-- `syncDramWantDepKind` ALWAYS chooses legal hardware `depKind ∈ {1, 2}`. -/
theorem syncDramWantDepKind_one_or_two
    (pre : Array PreparedEmitTask) (ti : VerifiedTaskFootprint) (i : Nat) (b : VerifiedDramAccess) :
    let dk := syncDramWantDepKind pre ti i b
    dk = 1 ∨ dk = 2 := by
  unfold syncDramWantDepKind
  cases (b.resource == .scratch)
  · exact Or.inr rfl
  · cases (ti.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi)
    · exact Or.inr rfl
    · exact Or.inl rfl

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
  dsimp only at hSat ⊢
  split at hSat
  · rename_i hK; rw [ite_eq_left hK]
    obtain ⟨hAW, hExtSome⟩ := hKern ((dramPort_beq_iff _ _).mp hK)
    rw [hAW]; simp only [Bool.true_and]
    cases hExt : fps[i]!.extProducerTask with
    | none => rw [hExt] at hExtSome; cases hExtSome
    | some p => rw [hExt] at hSat; exact hSat
  · rename_i hK; rw [ite_eq_right hK]
    split at hSat
    · rename_i hNeS1; rw [ite_eq_left hNeS1]
      have hNS := (Bool.and_eq_true _ _).mp hNeS1
      obtain ⟨hAW, hDma⟩ := hNeSrc1 ((engine_beq_iff _ _).mp hNS.1) ((dramPort_beq_iff _ _).mp hNS.2)
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSat
      rw [hAW]; simp only [Bool.true_and, Bool.or_eq_true]
      rcases hSat.2 with hHb | ⟨⟨⟨hDkEq, hDist0⟩, hRaw⟩, hHbEq⟩
      · exact Or.inl hHb
      · right
        have hDk12 : (fps[i]!.sync.src1DepKind == 1 || fps[i]!.sync.src1DepKind == 2) = true := by
          rw [hDkEq]; rcases syncDramWantDepKind_one_or_two pre fps[i]! i b with h1 | h1 <;> simp [h1]
        unfold vDramRawKind; dsimp only; rw [hDma, hDk12, hDist0, hRaw]; simpa using hHbEq
    · rename_i hNeS1; rw [ite_eq_right hNeS1]; exact hSat

/-- Real `syncL2PairSatisfied` (checked inside `computeSynchronization`) is definitionally
    identical to `Vane.Verify.vL2PairOrdered`! -/
theorem syncL2PairSatisfied_eq_vL2PairOrdered
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat) (a b : VerifiedL2Access) :
    syncL2PairSatisfied fps hbTbl hblTbl latestNe latestPe k i a b =
    vL2PairOrdered fps hbTbl hblTbl latestNe latestPe k i a b := by
  rfl

private theorem syncStateConverged_pair_at
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i) :
    let fps := buildSyncFootprints pre syncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    let ti := fps[i]!
    let tk := fps[k]!
    (syncAllLt (fun ia =>
      let a := tk.dramAccesses[ia]!
      syncAllLt (fun ib =>
        let b := ti.dramAccesses[ib]!
        if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          syncDramPairSatisfied pre fps tbls.1 lats.2[i]! k i a b
        else true) ti.dramAccesses.size) tk.dramAccesses.size = true) ∧
    (syncAllLt (fun ia =>
      let a := tk.l2Accesses[ia]!
      syncAllLt (fun ib =>
        let b := ti.l2Accesses[ib]!
        if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b
        else true) ti.l2Accesses.size) tk.l2Accesses.size = true) ∧
    ((if syncDonationPairConflict donations tk ti then reachB tbls.1 k i else true) = true) := by
  unfold syncStateConverged at hConv
  dsimp only at hConv
  have hConv1 := (Bool.and_eq_true _ _).mp hConv
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := by simp [buildSyncFootprints]
  have hiOk := (syncAllLt_iff _ _).mp hConv1.1 i (hSz ▸ hi)
  have hiNe0 : (i == 0) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))
  simp only [hiNe0, Bool.false_eq_true, ↓reduceIte] at hiOk
  have hkOk := (syncAllLt_iff _ _).mp hiOk k hk
  have h1 := (Bool.and_eq_true _ _).mp hkOk
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

private theorem syncStateConverged_dram_at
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
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    syncDramPairSatisfied pre fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i
      fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true := by
  have hDram := (syncStateConverged_pair_at pre donations syncs hConv i hi k hk).1
  have hibOk := (syncAllLt_iff _ _).mp ((syncAllLt_iff _ _).mp hDram ia hia) ib hib
  have hResB : ((buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.resource ==
                (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource) = true := by
    rw [hRes]; exact barResource_beq_self _
  have hWb : ((buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite ||
              (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite) = true := by
    rcases hW with h1 | h1 <;> simp [h1]
  dsimp only at hibOk
  rw [hResB, hWb, hOv] at hibOk
  simpa only [Bool.and_self, ↓reduceIte] using hibOk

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
      fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true :=
  syncDramPairSatisfied_implies_vDramPairOrdered pre (buildSyncFootprints pre syncs)
    (buildHBReachTables (buildSyncFootprints pre syncs)).1
    (vLatestEngArrays (buildSyncFootprints pre syncs)).2[i]! k i _ _
    (syncStateConverged_dram_at pre donations syncs hConv i hi k hk ia hia ib hib hRes hW hOv)
    hKern hNeSrc1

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
  simpa only [show (DramAccessPort.resDma == DramAccessPort.kernel) = false from rfl,
    show (DramAccessPort.resDma == DramAccessPort.src1Dma) = false from rfl,
    show (DramAccessPort.resDma == DramAccessPort.src2Dma) = false from rfl,
    Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hOrd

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
  have hL2 := (syncStateConverged_pair_at pre donations syncs hConv i hi k hk).2.1
  have hibOk := (syncAllLt_iff _ _).mp ((syncAllLt_iff _ _).mp hL2 ia hia) ib hib
  have hWb : ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.isWrite ||
              (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite) = true := by
    rcases hW with h1 | h1 <;> simp [h1]
  dsimp only at hibOk
  rw [hWb, hOv] at hibOk
  simp only [Bool.and_self, ↓reduceIte] at hibOk
  exact hibOk

/-- Monotonicity of `buildHBReachTables`: whole-task `HB` reachability implies L2 `HBL` reachability. -/
theorem buildHBReachTables_hb_imp_hbl (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (h : reachB (buildHBReachTables fps).1 k i = true) :
    reachB (buildHBReachTables fps).2 k i = true := by
  by_cases hi : i < fps.size
  · exact (Vane.Proofs.buildHBReachTables_hbl_iff fps k i hi).mpr
      (Vane.Proofs.happensBefore_imp_l2 fps ((Vane.Proofs.buildHBReachTables_hb_iff fps k i hi).mp h))
  · have hSz : (buildHBReachTables fps).1.size = fps.size :=
      Vane.Proofs.reachTableAux_size _ fps.size fps.size
    unfold reachB at h
    rw [Array.getElem?_eq_none (hSz ▸ Nat.not_lt.mp hi)] at h
    cases h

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
  simp only [show (L2AccessRole.resL2 == L2AccessRole.src2Stage) = false from rfl,
    show (L2AccessRole.resL2 == L2AccessRole.src2L2) = false from rfl,
    show (L2AccessRole.resL2 == L2AccessRole.src1Stage) = false from rfl,
    show (L2AccessRole.resL2 == L2AccessRole.src1L2) = false from rfl,
    Bool.or_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hOrd
  cases hARes : ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.role == L2AccessRole.resStage ||
      ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.role == L2AccessRole.resL2 &&
       (buildSyncFootprints pre syncs)[k]!.isMultiBatch)) with
  | true =>
    rw [hARes] at hOrd
    exact buildHBReachTables_hb_imp_hbl _ k i (by simpa only [↓reduceIte] using hOrd)
  | false =>
    rw [hARes] at hOrd
    simpa only [Bool.false_eq_true, ↓reduceIte] using hOrd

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
  have hDons := (syncAllLt_iff _ _).mp ((Bool.and_eq_true _ _).mp hConv).2 di hdi
  rw [getElem!_pos donations di hdi, show (buildSyncFootprints pre syncs).size = pre.size by simp [buildSyncFootprints]] at hDons
  simpa only [hBound, hOrd, decide_true, Bool.and_self, ↓reduceIte, syncDonationSatisfied] using hDons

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
  have hDon := (syncStateConverged_pair_at pre donations syncs hConv i hi k hk).2.2
  rw [hConf] at hDon
  simp only [↓reduceIte] at hDon
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := by simp [buildSyncFootprints]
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
      exact List.Pairwise.cons (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hle
        · exact Nat.le_trans hle (hHd z hmem)) hs
    · rename_i hgt
      exact List.Pairwise.cons (fun z hz => by
        rcases (mem_insertInterval y z tl).mp hz with rfl | hmem
        · exact Nat.le_of_lt (Nat.lt_of_not_ge hgt)
        · exact hHd z hmem) (ih hTl)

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
    exact Nat.le_trans hHi
      (sweepCover_ge_of_mem_sorted (sortIntervals ivs) (sortIntervals_sorted ivs) wLo wHi lo
        ((mem_sortIntervals _ _).mpr hMem) hLo)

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
    obtain ⟨nd, hnd, hvNd⟩ := List.mem_flatMap.mp hNd
    obtain ⟨i, hiLen, hndEq⟩ := List.mem_iff_getElem.mp hnd
    have hiTake : i < j :=
      Nat.lt_of_lt_of_le (by simpa only [List.length_take, Array.length_toList] using hiLen) (Nat.min_le_left _ _)
    have hEqNd : g.nodes[i]'(Nat.lt_trans hiTake hj) = nd := by rw [← hndEq, List.getElem_take]; rfl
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
    obtain ⟨r, hr1, hbit⟩ := List.any_eq_true.mp h1
    exact (List.any_eq_true.mpr ⟨r, (hSame r).mp hr1, hbit⟩).symm
  | false =>
    exact (List.any_eq_false.mpr fun r hr2 => List.any_eq_false.mp h1 r ((hSame r).mpr hr2)).symm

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

private theorem syncSetWait_of_flag (s s' : TaskSyncInfo) (flag : Bool)
    (hLe : flag = false → SyncWaitLe s s')
    (hInc : flag = false → syncWaitMeasure s' = syncWaitMeasure s + 1) :
    let (r, ch) := if !flag then (s', true) else (s, false)
    SyncWaitLe s r ∧ (ch = true → syncWaitMeasure r = syncWaitMeasure s + 1) ∧ (ch = false → r = s) := by
  cases flag
  · exact ⟨hLe rfl, fun _ => hInc rfl, (fun hc => by cases hc)⟩
  · exact ⟨⟨id, id, id, id, rfl, rfl, rfl⟩, (fun hc => by cases hc), fun _ => rfl⟩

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
    exact syncSetWait_of_flag s _ s.src1WaitNe5
      (fun h => ⟨fun h1 => absurd (h ▸ h1) (by decide), id, id, id, rfl, rfl, rfl⟩)
      (fun h => by
        simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
        rw [Nat.add_comm 1, Nat.add_right_comm _ 1, Nat.add_right_comm _ 1])
  | pe =>
    exact syncSetWait_of_flag s _ s.src1WaitPe22
      (fun h => ⟨id, fun h1 => absurd (h ▸ h1) (by decide), id, id, rfl, rfl, rfl⟩)
      (fun h => by
        simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        rw [Nat.add_right_comm _ 1, Nat.add_right_comm _ 1])

/-- `syncSetSrc2Wait` (called directly by `syncStep`) is monotone in `SyncWaitLe`, strictly
    increases `syncWaitMeasure` by `+1` whenever `changed = true`, and is identity otherwise. -/
theorem syncSetSrc2Wait_monotone_progress (s : TaskSyncInfo) (eng : Engine) :
    let (s', ch) := syncSetSrc2Wait s eng
    SyncWaitLe s s' ∧
    (ch = true → syncWaitMeasure s' = syncWaitMeasure s + 1) ∧
    (ch = false → s' = s) := by
  cases eng with
  | ne =>
    exact syncSetWait_of_flag s _ s.src2WaitNe5
      (fun h => ⟨id, id, fun h1 => absurd (h ▸ h1) (by decide), id, rfl, rfl, rfl⟩)
      (fun h => by
        simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        rw [Nat.add_right_comm _ 1])
  | pe =>
    exact syncSetWait_of_flag s _ s.src2WaitPe22
      (fun h => ⟨id, id, id, fun h1 => absurd (h ▸ h1) (by decide), rfl, rfl, rfl⟩)
      (fun h => by simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero])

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
      simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      exact Nat.le_trans (ih _) (by rw [← Nat.add_assoc, Nat.add_right_comm init _ 4]; exact Nat.add_le_add_right (Nat.add_le_add_left (syncWaitMeasure_le_4 hd) init) _)
  simpa using hList syncs.toList 0

-- ============================================================================
-- 3E. Sync-Pass Completeness (`computeSynchronization` Convergence & S5 Corollary)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Range, `buildSyncFootprints`, and generic `Id` `forIn` / `List.foldl` lemmas
-- ----------------------------------------------------------------------------

private theorem range_0_toList (n : Nat) : List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
  simp [Std.Legacy.Range.size]
private theorem range_1_toList (n : Nat) : List.range' [1:n].start [1:n].size [1:n].step = List.range' 1 (n - 1) 1 := by
  simp [Std.Legacy.Range.size]

private theorem buildSyncFootprints_size (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) :
    (buildSyncFootprints pre syncs).size = pre.size := by simp [buildSyncFootprints]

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
  rw [getElem!_pos (buildSyncFootprints pre syncs) i (by rw [buildSyncFootprints_size]; exact hi)]
  simp only [buildSyncFootprints, Array.getElem_ofFn]

private theorem forIn_id_eq_foldl {α β : Type} {xs : List α} {s1 s2 : β}
    {f : α → β → Id (ForInStep β)} {g : α → β → β}
    (hs : s1 = s2) (hf : ∀ x s, (f x s : ForInStep β) = ForInStep.yield (g x s)) :
    forIn (m := Id) xs s1 f = xs.foldl (fun s x => g x s) s2 := by
  have hAux : ∀ (l : List α) (s : β), forIn (m := Id) l s f = l.foldl (fun s x => g x s) s := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons x l ih => intro s; rw [List.forIn_cons]; dsimp only [bind, pure]; rw [hf]; exact ih (g x s)
  rw [hs]; exact hAux xs s2

private theorem foldl_inv {α β : Type} (P : β → Prop) (g : α → β → β) (xs : List α) :
    ∀ init, P init → (∀ x ∈ xs, ∀ s, P s → P (g x s)) → P (xs.foldl (fun s x => g x s) init) := by
  induction xs with
  | nil => intro init hInit _; exact hInit
  | cons x xs ih =>
    intro init hInit hStep
    exact ih (g x init) (hStep x List.mem_cons_self init hInit) (fun y hy => hStep y (List.mem_cons_of_mem _ hy))

/-- Structured result for a single `(state, changed)` monotone transition step. -/
private structure MonoStepRes {β : Type} (P : β → Prop) (R : β → β → Prop) (M : β → Nat)
    (s : β) (ch : Bool) (res : β × Bool) : Prop where
  inv : P res.1
  mono : R s res.1
  meas : M s ≤ M res.1
  stick : ch = true → res.2 = true
  inc : ch = false → res.2 = true → M s + 1 ≤ M res.1
  idEq : ch = false → res.2 = false → res.1 = s

/-- Generic specification for a `(state, changed)` transition preserving `P`, monotone in `R` and `M`,
    strictly increasing `M` when `changed` transitions `false → true`, and identity when `changed` stays `false`. -/
private def MonoStep {β : Type} (P : β → Prop) (R : β → β → Prop) (M : β → Nat)
    (g : β × Bool → β × Bool) : Prop :=
  ∀ s ch, P s → MonoStepRes P R M s ch (g (s, ch))

private theorem monoStepRes_refl {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    (hRefl : ∀ a, R a a) {s : β} {ch : Bool} (hPs : P s) :
    MonoStepRes P R M s ch (s, ch) :=
  ⟨hPs, hRefl s, Nat.le_refl _, id, (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩

private theorem monoStep_id {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    (hRefl : ∀ a, R a a) : MonoStep P R M id :=
  fun _ _ hPs => monoStepRes_refl hRefl hPs

private theorem monoStep_if_id {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    (hRefl : ∀ a, R a a) (c : Bool) {g : β × Bool → β × Bool}
    (h : c = true → MonoStep P R M g) :
    MonoStep P R M (fun st => if c = true then g st else st) := by
  cases c with
  | true => exact h rfl
  | false => exact monoStep_id hRefl

private theorem monoStep_ite {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    (c : Bool) {g1 g2 : β × Bool → β × Bool}
    (h1 : c = true → MonoStep P R M g1) (h2 : c = false → MonoStep P R M g2) :
    MonoStep P R M (fun st => if c = true then g1 st else g2 st) := by
  cases c with
  | true => exact h1 rfl
  | false => exact h2 rfl

private theorem monoStep_comp {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    (hTrans : ∀ a b c, R a b → R b c → R a c)
    {g1 g2 : β × Bool → β × Bool}
    (h1 : MonoStep P R M g1) (h2 : MonoStep P R M g2) :
    MonoStep P R M (fun st => g2 (g1 st)) := by
  intro s ch hPs
  have r1 := h1 s ch hPs
  rcases hG1 : g1 (s, ch) with ⟨s1, ch1⟩
  rw [hG1] at r1
  have r2 := h2 s1 ch1 r1.inv
  dsimp only; rw [hG1]
  refine ⟨r2.inv, hTrans _ _ _ r1.mono r2.mono, Nat.le_trans r1.meas r2.meas,
    fun hT => r2.stick (r1.stick hT), ?_, ?_⟩
  · intro hF hT2
    cases ch1 with
    | true => exact Nat.le_trans (r1.inc hF rfl) r2.meas
    | false => exact Nat.le_trans (Nat.add_le_add_right r1.meas 1) (r2.inc rfl hT2)
  · intro hF hF2
    cases ch1 with
    | true => exact absurd (r2.stick rfl) (by rw [hF2]; decide)
    | false => exact (r2.idEq rfl hF2).trans (r1.idEq hF rfl)

private theorem monoStep_comp_false_imp {β : Type} {P : β → Prop} {R : β → β → Prop} {M : β → Nat}
    {g1 g2 : β × Bool → β × Bool}
    (h1 : MonoStep P R M g1) (h2 : MonoStep P R M g2)
    {s : β} (hPs : P s)
    (hFalse : (g2 (g1 (s, false))).2 = false) :
    (g1 (s, false)).2 = false ∧ (g2 (s, false)).2 = false := by
  have r1 := h1 s false hPs
  rcases hG1 : g1 (s, false) with ⟨s1, ch1⟩
  rw [hG1] at r1 hFalse
  have r2 := h2 s1 ch1 r1.inv
  cases ch1 with
  | true => exact absurd (r2.stick rfl) (by rw [hFalse]; decide)
  | false =>
    cases r1.idEq rfl rfl
    exact ⟨rfl, hFalse⟩

private theorem foldl_mono_step {α β : Type}
    (P : β → Prop) (R : β → β → Prop) (M : β → Nat)
    (hRefl : ∀ a, R a a) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (g : α → β × Bool → β × Bool) (xs : List α)
    (hAll : ∀ x ∈ xs, MonoStep P R M (g x)) :
    MonoStep P R M (fun st => xs.foldl (fun s x => g x s) st) ∧
    (∀ s, P s → (xs.foldl (fun s x => g x s) (s, false)).2 = false →
      ∀ x ∈ xs, (g x (s, false)).2 = false) := by
  induction xs with
  | nil => exact ⟨monoStep_id hRefl, fun _ _ _ _ hx => by cases hx⟩
  | cons x rest ih =>
    have hx := hAll x List.mem_cons_self
    have ⟨ihMono, ihWit⟩ := ih fun y hy => hAll y (List.mem_cons_of_mem _ hy)
    refine ⟨monoStep_comp hTrans hx ihMono, fun s hPs hFalse y hy => ?_⟩
    have ⟨hC1, hC2⟩ := monoStep_comp_false_imp hx ihMono hPs hFalse
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact hC1
    · exact ihWit s hPs hC2 y hrest

private theorem foldl2_mono_step {α₁ α₂ β : Type}
    (P : β → Prop) (R : β → β → Prop) (M : β → Nat)
    (hRefl : ∀ a, R a a) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (xs : List α₁) (ys : List α₂) (g : α₁ → α₂ → β × Bool → β × Bool)
    (hAll : ∀ a ∈ xs, ∀ b ∈ ys, MonoStep P R M (g a b)) :
    let gOuter := fun st => xs.foldl (fun s a => ys.foldl (fun s' b => g a b s') s) st
    MonoStep P R M gOuter ∧
    (∀ s, P s → (gOuter (s, false)).2 = false →
      ∀ a ∈ xs, ∀ b ∈ ys, (g a b (s, false)).2 = false) := by
  have hIn := fun a ha => foldl_mono_step P R M hRefl hTrans (g a) ys (hAll a ha)
  have hOut := foldl_mono_step P R M hRefl hTrans
    (fun a st => ys.foldl (fun s' b => g a b s') st) xs (fun a ha => (hIn a ha).1)
  exact ⟨hOut.1, fun s hs hF a ha b hb => (hIn a ha).2 s hs (hOut.2 s hs hF a ha) b hb⟩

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
  | zero => intro _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ k' ih =>
    intro start s hPs hlt
    dsimp only
    rw [List.range'_succ, List.forIn_cons]
    cases hConv : conv s with
    | true => exact ⟨hPs, hConv⟩
    | false =>
      obtain ⟨hPs', hCh, hInc⟩ := hStep s hPs hConv
      have hNotCh : (!(step s).2) = false := by simp [hCh]
      dsimp only [bind, pure]
      simp only [hNotCh, Bool.false_eq_true, ↓reduceIte]
      exact ih (start + 1) (step s).1 hPs'
        (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hInc (hBound _ hPs')) hInc)
          (Nat.le_of_lt_succ hlt))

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
  cases (s.src1DepKind == wantDk)
  · exact Nat.zero_le _
  · cases (s.src1DepDist == 0) <;> decide

theorem syncTaskMeasure_le_6 (pre : Array PreparedEmitTask) (i : Nat) (s : TaskSyncInfo) :
    syncTaskMeasure pre i s ≤ 6 :=
  Nat.add_le_add (syncWaitMeasure_le_4 s) (syncDepMeasure_le_2 (taskWantDepKind pre i) s)

/-- Every `syncs` array has total progress measure at most `6 * pre.size`. -/
theorem syncProgressMeasure_le_6n (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) :
    syncProgressMeasure pre syncs ≤ 6 * pre.size := by
  have hAux : ∀ k, syncProgressMeasureAux pre syncs k ≤ 6 * k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      rw [syncProgressMeasureAux, Nat.mul_succ]
      exact Nat.add_le_add ih (syncTaskMeasure_le_6 pre m syncs[m]!)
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
  | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ m ih =>
    simp only [syncProgressMeasureAux]
    constructor
    · intro hlt
      by_cases hEq : idx = m
      · subst hEq
        rw [ih.2 (Nat.le_refl _), Array.getElem!_set!_self syncs idx s' hIdxSz, Nat.add_right_comm]
      · rw [Array.getElem!_set!_ne syncs idx m s' hEq, Nat.add_right_comm,
            ih.1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hEq), Nat.add_right_comm]
    · intro hle
      rw [ih.2 (Nat.le_of_succ_le hle),
          Array.getElem!_set!_ne syncs idx m s' (Nat.ne_of_gt (Nat.lt_of_succ_le hle))]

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
  rw [buildSyncFootprints_getElem! pre syncs i hi]; rfl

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
    exact absurd ((dramPort_beq_iff .src1Dma .src1Dma).mpr rfl) (by simpa using hAll)
  | some b0 =>
    have hL : pre[i]!.dramAccesses.toList.find? (fun x => x.port == .src1Dma) = some b0 := by
      simpa [Array.find?_toList] using hFind
    have hb0Port : b0.port = .src1Dma :=
      (dramPort_beq_iff b0.port .src1Dma).mp
        (List.find?_some (p := fun x : VerifiedDramAccess => x.port == .src1Dma) hL)
    exact hValid.neSrc1WantDepKindConsistent i hi hNe b b0 hbMem (List.mem_of_find?_eq_some hL) hbPort hb0Port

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

private theorem syncMono_comp {pre : Array PreparedEmitTask}
    {g1 g2 : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool}
    (h1 : MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) g1)
    (h2 : MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) g2) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (fun st => g2 (g1 st)) :=
  monoStep_comp (R := SyncStepMono pre) (fun _ _ _ => SyncStepMono.trans) h1 h2

private theorem foldl_syncMono {α : Type} (pre : Array PreparedEmitTask)
    (g : α → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool) (xs : List α)
    (hAll : ∀ x ∈ xs, MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (g x)) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st => xs.foldl (fun s x => g x s) st) ∧
    (∀ s, SyncLoopInv pre s → (xs.foldl (fun s x => g x s) (s, false)).2 = false →
      ∀ x ∈ xs, (g x (s, false)).2 = false) :=
  foldl_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
    (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) g xs hAll

private theorem foldl2_syncMono {α₁ α₂ : Type} (pre : Array PreparedEmitTask)
    (xs : List α₁) (ys : List α₂)
    (g : α₁ → α₂ → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool)
    (hAll : ∀ a ∈ xs, ∀ b ∈ ys,
      MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (g a b)) :
    let gOuter := fun st => xs.foldl (fun s a => ys.foldl (fun s' b => g a b s') s) st
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) gOuter ∧
    (∀ s, SyncLoopInv pre s → (gOuter (s, false)).2 = false →
      ∀ a ∈ xs, ∀ b ∈ ys, (g a b (s, false)).2 = false) :=
  foldl2_mono_step (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
    (SyncStepMono.refl pre) (fun _ _ _ => SyncStepMono.trans) xs ys g hAll

-- ----------------------------------------------------------------------------
-- Atomic update specs for `syncStep`
-- ----------------------------------------------------------------------------

private theorem array_set!_lift {α : Type} [Inhabited α] {s : Array α} {idx : Nat} {v : α}
    (hIdx : idx < s.size) {R : Nat → α → α → Prop}
    (hRefl : ∀ i x, R i x x) (hAt : R idx s[idx]! v) :
    ∀ i, R i s[i]! (s.set! idx v)[i]! := fun i => by
  by_cases hEq : i = idx
  · subst hEq; rw [Array.getElem!_set!_self s i v hIdx]; exact hAt
  · rw [Array.getElem!_set!_ne s idx i v (Ne.symm hEq)]; exact hRefl i s[i]!

private theorem array_set!_eq {α γ : Type} [Inhabited α] {s : Array α} {idx : Nat} {v : α}
    (hIdx : idx < s.size) (f : α → γ) (hAt : f v = f s[idx]!) :
    ∀ i : Nat, f (s.set! idx v)[i]! = f s[i]! :=
  array_set!_lift hIdx (R := fun _ a b => f b = f a) (fun _ _ => rfl) hAt

private theorem array_set!_imp {α : Type} [Inhabited α] {s : Array α} {idx : Nat} {v : α}
    (hIdx : idx < s.size) (f : α → Bool) (hAt : f s[idx]! = true → f v = true) :
    ∀ i : Nat, f s[i]! = true → f (s.set! idx v)[i]! = true :=
  array_set!_lift hIdx (R := fun _ a b => f a = true → f b = true) (fun _ _ h => h) hAt

private theorem syncStepMono_set! {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo}
    {idx : Nat} {sNew : TaskSyncInfo} (hIdxSz : idx < s.size)
    (h1 : sNew.hasSrc1Dma = s[idx]!.hasSrc1Dma)
    (h2 : sNew.hasSrc2Dma = s[idx]!.hasSrc2Dma)
    (h3 : sNew.src2HandoffNe = s[idx]!.src2HandoffNe)
    (h4 : sNew.src2DepKind = s[idx]!.src2DepKind)
    (h5 : pre[idx]!.task.engine = .pe → sNew.src1DepKind = s[idx]!.src1DepKind)
    (h6 : s[idx]!.src1WaitNe5 = true → sNew.src1WaitNe5 = true)
    (h7 : s[idx]!.src1WaitPe22 = true → sNew.src1WaitPe22 = true)
    (h8 : s[idx]!.src2WaitNe5 = true → sNew.src2WaitNe5 = true)
    (h9 : s[idx]!.src2WaitPe22 = true → sNew.src2WaitPe22 = true)
    (h10 : syncDepMeasure (taskWantDepKind pre idx) s[idx]! ≤ syncDepMeasure (taskWantDepKind pre idx) sNew) :
    SyncStepMono pre s (s.set! idx sNew) :=
  ⟨Array.size_set! _ _ _,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.hasSrc1Dma h1 i,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.hasSrc2Dma h2 i,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.src2HandoffNe h3 i,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.src2DepKind h4 i,
   fun i _ => array_set!_lift hIdxSz (R := fun j a b => pre[j]!.task.engine = .pe → b.src1DepKind = a.src1DepKind) (fun _ _ _ => rfl) h5 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src1WaitNe5 h6 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src1WaitPe22 h7 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src2WaitNe5 h8 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src2WaitPe22 h9 i,
   fun i _ => array_set!_lift hIdxSz (R := fun j a b => syncDepMeasure (taskWantDepKind pre j) a ≤ syncDepMeasure (taskWantDepKind pre j) b) (fun _ _ => Nat.le_refl _) h10 i⟩

private theorem monoStep_set_true {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo} {ch : Bool}
    {idx : Nat} {sNew : TaskSyncInfo} (hIdx : idx < pre.size) (hInv : SyncLoopInv pre s)
    (hMono : SyncStepMono pre s (s.set! idx sNew))
    (hInc : syncTaskMeasure pre idx s[idx]! + 1 ≤ syncTaskMeasure pre idx sNew) :
    MonoStepRes (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) s ch (s.set! idx sNew, true) := by
  have hMeasEq := syncProgressMeasure_set!_eq pre s idx sNew hIdx (hInv.sizeEq ▸ hIdx)
  have hStepInc : syncProgressMeasure pre s + 1 ≤ syncProgressMeasure pre (s.set! idx sNew) := by
    refine Nat.le_of_add_le_add_right (b := syncTaskMeasure pre idx s[idx]!) ?_
    rw [Nat.add_assoc, Nat.add_comm 1 (syncTaskMeasure pre idx s[idx]!), hMeasEq]
    exact Nat.add_le_add_left hInc _
  exact ⟨hMono.preserves_inv hInv, hMono, Nat.le_of_succ_le hStepInc,
    fun _ => rfl, fun _ _ => hStepInc, fun _ hf => by cases hf⟩

private theorem setWait_monoStep_of_spec (pre : Array PreparedEmitTask) (idx : Nat) (hIdx : idx < pre.size)
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool) (eng : Engine)
    (hSpec : ∀ s, let p := setter s eng
      SyncWaitLe s p.1 ∧ p.1.hasSrc2Dma = s.hasSrc2Dma ∧ p.1.src2HandoffNe = s.src2HandoffNe ∧
      p.1.src2DepKind = s.src2DepKind ∧ (p.2 = true → syncWaitMeasure p.1 = syncWaitMeasure s + 1)) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st => let p := setter st.1[idx]! eng; if p.2 = true then (st.1.set! idx p.1, true) else st) := by
  intro s ch hInv
  have hIdxSz : idx < s.size := hInv.sizeEq ▸ hIdx
  obtain ⟨hLe, hS2, hHo2, hDk2, hWInc⟩ := hSpec s[idx]!
  dsimp only
  cases hCh : (setter s[idx]! eng).2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact monoStepRes_refl (SyncStepMono.refl pre) hInv
  | true =>
    simp only [↓reduceIte]
    have hDepEq : syncDepMeasure (taskWantDepKind pre idx) (setter s[idx]! eng).1 =
        syncDepMeasure (taskWantDepKind pre idx) s[idx]! := by
      unfold syncDepMeasure; rw [← hLe.sameKind1, ← hLe.sameDist1]
    have hMono := syncStepMono_set! (pre := pre) (sNew := (setter s[idx]! eng).1) hIdxSz
      hLe.sameDma1.symm hS2 hHo2 hDk2 (fun _ => hLe.sameKind1.symm)
      hLe.waitNe5 hLe.waitPe22 hLe.src2WaitNe5 hLe.src2WaitPe22 (Nat.le_of_eq hDepEq.symm)
    have hInc : syncTaskMeasure pre idx s[idx]! + 1 ≤ syncTaskMeasure pre idx (setter s[idx]! eng).1 := by
      unfold syncTaskMeasure; rw [hDepEq, hWInc hCh, Nat.add_right_comm]; exact Nat.le_refl _
    exact monoStep_set_true hIdx hInv hMono hInc

private theorem setSrc1Wait_monoStep (pre : Array PreparedEmitTask) (idx : Nat) (hIdx : idx < pre.size)
    (eng : Engine) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st => let p := syncSetSrc1Wait st.1[idx]! eng; if p.2 = true then (st.1.set! idx p.1, true) else st) :=
  setWait_monoStep_of_spec pre idx hIdx syncSetSrc1Wait eng fun s => by
    have ⟨hLe, hInc, _⟩ := syncSetSrc1Wait_monotone_progress s eng
    have hPres : (syncSetSrc1Wait s eng).1.hasSrc2Dma = s.hasSrc2Dma ∧
        (syncSetSrc1Wait s eng).1.src2HandoffNe = s.src2HandoffNe ∧
        (syncSetSrc1Wait s eng).1.src2DepKind = s.src2DepKind := by
      cases eng <;> unfold syncSetSrc1Wait <;> dsimp only
      · cases s.src1WaitNe5 <;> exact ⟨rfl, rfl, rfl⟩
      · cases s.src1WaitPe22 <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨hLe, hPres.1, hPres.2.1, hPres.2.2, hInc⟩

private theorem setSrc2Wait_monoStep (pre : Array PreparedEmitTask) (idx : Nat) (hIdx : idx < pre.size)
    (eng : Engine) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st => let p := syncSetSrc2Wait st.1[idx]! eng; if p.2 = true then (st.1.set! idx p.1, true) else st) :=
  setWait_monoStep_of_spec pre idx hIdx syncSetSrc2Wait eng fun s => by
    have ⟨hLe, hInc, _⟩ := syncSetSrc2Wait_monotone_progress s eng
    have hPres : (syncSetSrc2Wait s eng).1.hasSrc2Dma = s.hasSrc2Dma ∧
        (syncSetSrc2Wait s eng).1.src2HandoffNe = s.src2HandoffNe ∧
        (syncSetSrc2Wait s eng).1.src2DepKind = s.src2DepKind := by
      cases eng <;> unfold syncSetSrc2Wait <;> dsimp only
      · cases s.src2WaitNe5 <;> exact ⟨rfl, rfl, rfl⟩
      · cases s.src2WaitPe22 <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨hLe, hPres.1, hPres.2.1, hPres.2.2, hInc⟩

private theorem setNeDep_monoStep (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (hNe : pre[i]!.task.engine = .ne) (wantDk dist : Nat) (cond : TaskSyncInfo → Bool)
    (hIncDep : ∀ s : TaskSyncInfo, cond s = true →
      syncDepMeasure (taskWantDepKind pre i) s + 1 ≤
      syncDepMeasure (taskWantDepKind pre i) { s with src1DepKind := wantDk, src1DepDist := dist }) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st =>
        if cond st.1[i]! = true then
          (st.1.set! i { st.1[i]! with src1DepKind := wantDk, src1DepDist := dist }, true)
        else st) := by
  intro s ch hInv
  dsimp only
  cases hCond : cond s[i]! with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact monoStepRes_refl (SyncStepMono.refl pre) hInv
  | true =>
    simp only [↓reduceIte]
    have hD := hIncDep s[i]! hCond
    have hMono := syncStepMono_set! (pre := pre)
      (sNew := { s[i]! with src1DepKind := wantDk, src1DepDist := dist }) (hInv.sizeEq ▸ hi)
      rfl rfl rfl rfl (fun hpe => by rw [hNe] at hpe; cases hpe) id id id id (Nat.le_of_succ_le hD)
    exact monoStep_set_true hi hInv hMono
      (by unfold syncTaskMeasure; rw [Nat.add_assoc]; exact Nat.add_le_add_left hD _)

-- ----------------------------------------------------------------------------
-- `cascadePeChain` and unified `applyWaitAndCascade` monotonicity & progress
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

/-- Unified wait-bit + PE cascade transition used at every leaf of `syncStep`. -/
private def applyWaitAndCascade
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (eng : Engine) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let p1 := setter st.1[target]! eng
  let st1 := if p1.2 then (st.1.set! target p1.1, true) else st
  if eng == .pe then
    let cRes := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b)
      latestPeArr k st1.1 false latestPeArr[target]! (List.range' 0 pre.size 1)
    if cRes.2.1 then (cRes.1, true) else st1
  else st1

private theorem cascadePeChainLoop_mono
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k : Nat) (steps : List Nat) :
    ∀ (s0 : Array TaskSyncInfo) (ch0 : Bool) (cur0 : Option Nat),
      SyncLoopInv pre s0 →
      (∀ cur, cur0 = some cur → cur < pre.size) →
      let res := cascadePeChainLoop hbEq latestPeArr k s0 ch0 cur0 steps
      MonoStepRes (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) s0 ch0 (res.1, res.2.1) := by
  induction steps with
  | nil =>
    intro s0 ch0 cur0 hInv _
    dsimp only [cascadePeChainLoop]; rw [List.forIn_nil]
    exact monoStepRes_refl (SyncStepMono.refl pre) hInv
  | cons _ rest ih =>
    intro s0 ch0 cur0 hInv hCurLt
    dsimp only [cascadePeChainLoop]; rw [List.forIn_cons]
    cases cur0 with
    | none => exact monoStepRes_refl (SyncStepMono.refl pre) hInv
    | some cur =>
      have hcurSz : cur < pre.size := hCurLt cur rfl
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact monoStepRes_refl (SyncStepMono.refl pre) hInv
      | true =>
        simp only [hCond, ↓reduceIte]
        have hStep := setSrc1Wait_monoStep pre cur hcurSz .pe s0 ch0 hInv
        dsimp only at hStep
        have hNextCur : ∀ c, latestPeArr[cur]! = some c → c < pre.size := fun c hc => by
          rw [hLat cur hcurSz] at hc
          exact Nat.lt_trans (vLatestEngBefore_spec fps .pe cur c hc).1 hcurSz
        cases hC : (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [hC, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          have h2 := ih (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1) true latestPeArr[cur]! hStep.inv hNextCur
          have hT2 := h2.stick rfl
          dsimp only [cascadePeChainLoop, bind, pure] at hT2
          exact ⟨h2.inv, hStep.mono.trans h2.mono, Nat.le_trans hStep.meas h2.meas,
            fun _ => hT2, fun hF _ => Nat.le_trans (hStep.inc hF rfl) h2.meas,
            fun _ hF2 => absurd hT2 (by dsimp only at hF2; rw [hF2]; decide)⟩
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          exact ih s0 ch0 latestPeArr[cur]! hInv hNextCur

private theorem reachB_of_hbEq_hb (fps : Array VerifiedTaskFootprint) {k p t : Nat}
    (hpSz : p < fps.size) (htSz : t < fps.size)
    (hKp : (k == p || reachB (buildHBReachTables fps).1 k p) = true) (hPt : HB fps p t) :
    reachB (buildHBReachTables fps).1 k t = true :=
  (Vane.Proofs.buildHBReachTables_hb_iff fps k t htSz).mpr <|
    ((Bool.or_eq_true _ _).mp hKp).elim
      (fun hEq => beq_iff_eq.mp hEq ▸ hPt)
      (fun hR => Relation.TransGen.trans ((Vane.Proofs.buildHBReachTables_hb_iff fps k p hpSz).mp hR) hPt)

private theorem cascadePeChainLoop_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k : Nat) (hkLt : k < pre.size) (hkPe : pre[k]!.task.engine = .pe) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    ∀ (m start cur : Nat),
      k < cur → cur < pre.size → cur ≤ m → hbEq k cur = false →
      (cascadePeChainLoop hbEq latestPeArr k initSyncs false (some cur)
        (List.range' start m 1)).2.1 = true := by
  intro fps hbTbl latestPeArr hbEq m
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  have hkFpsPe : fps[k]!.engine = .pe := by rw [buildSyncFootprints_getElem! pre initSyncs k hkLt]; exact hkPe
  induction m with
  | zero => intro _ cur hkc _ hcm _; exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) hkc) (Nat.not_lt.mpr hcm)
  | succ m' ih =>
    intro start cur hkc hcurLt hcm hNotHb
    dsimp only [cascadePeChainLoop]
    rw [List.range'_succ, List.forIn_cons]
    simp only [show (decide (k < cur) && !hbEq k cur) = true by simp [hkc, hNotHb], ↓reduceIte]
    cases hW : initSyncs[cur]!.src1WaitPe22 with
    | false =>
      have hSet : syncSetSrc1Wait initSyncs[cur]! .pe =
          ({ initSyncs[cur]! with src1WaitPe22 := true, src1HandoffPe := false }, true) := by simp [syncSetSrc1Wait, hW]
      simp only [hSet, ↓reduceIte]
      have hStep := setSrc1Wait_monoStep pre cur hcurLt .pe initSyncs false hInv
      simp only [hSet, ↓reduceIte] at hStep
      exact (cascadePeChainLoop_mono pre fps hbEq latestPeArr (fun t ht => hLat t (hFpsSz ▸ ht)) k
        (List.range' (start + 1) m' 1) _ true latestPeArr[cur]! hStep.inv
        (fun c hc => by rw [hLat cur (hFpsSz ▸ hcurLt)] at hc; exact Nat.lt_trans (vLatestEngBefore_spec fps .pe cur c hc).1 hcurLt)).stick rfl
    | true =>
      simp only [show syncSetSrc1Wait initSyncs[cur]! .pe = (initSyncs[cur]!, false) by simp [syncSetSrc1Wait, hW],
        Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpCur, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe cur k hkc (hFpsSz ▸ hkLt) hkFpsPe
      rw [show latestPeArr[cur]! = some p by rw [hLat cur (hFpsSz ▸ hcurLt), hpEq]]
      have hHbStep : HB fps p cur := waitPe22_implies_hb_latest_pe fps p cur (hFpsSz ▸ hcurLt) hpEq
        (by rw [buildSyncFootprints_getElem! pre initSyncs cur hcurLt]; exact hW)
      have hNotHbP : hbEq k p = false := by
        cases hP : hbEq k p with
        | false => rfl
        | true =>
          have hR : reachB hbTbl k cur = true := reachB_of_hbEq_hb fps hpSz (hFpsSz ▸ hcurLt) hP hHbStep
          have : hbEq k cur = true := by simp [hbEq, hR]
          rw [this] at hNotHb; cases hNotHb
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; simp [hbEq] at hNotHbP
        · exact Nat.lt_of_le_of_ne hkp hEq
      exact ih (start + 1) p hkLtP (hFpsSz ▸ hpSz) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hpCur hcm)) hNotHbP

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
  have hInitCur : ∀ c, latestPeArr[target]! = some c → c < pre.size := fun c hc => by
    rw [hLat target htarget] at hc
    exact Nat.lt_trans (vLatestEngBefore_spec fps .pe target c hc).1 htarget
  have hC :=
    cascadePeChainLoop_mono pre fps hbEq latestPeArr hLat k
      (List.range' 0 pre.size 1) s false latestPeArr[target]! hInv hInitCur
  cases hB : (cascadePeChainLoop hbEq latestPeArr k s false latestPeArr[target]!
      (List.range' 0 pre.size 1)).2.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact monoStepRes_refl (SyncStepMono.refl pre) hInv
  | true =>
    simp only [↓reduceIte]
    exact ⟨hC.inv, hC.mono, hC.meas, (fun _ => rfl), (fun _ _ => hC.inc rfl hB),
      (fun _ hf => by cases hf)⟩

private theorem applyWaitAndCascade_snd_true
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (eng : Engine) (s : Array TaskSyncInfo) :
    (applyWaitAndCascade pre hbTbl latestPeArr setter k target eng (s, true)).2 = true := by
  unfold applyWaitAndCascade; dsimp only
  cases (setter s[target]! eng).2 <;> cases (eng == .pe) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | rfl | (split <;> rfl)

private theorem applyWaitAndCascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine)
    (hSet : MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (fun st => let p := setter st.1[target]! eng; if p.2 = true then (st.1.set! target p.1, true) else st)) :
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (applyWaitAndCascade pre hbTbl latestPeArr setter k target eng) := by
  unfold applyWaitAndCascade
  cases eng with
  | ne => simpa [show (Engine.ne == Engine.pe) = false from rfl] using hSet
  | pe =>
    simpa [show (Engine.pe == Engine.pe) = true from rfl] using
      syncMono_comp hSet
        (cascade_monoStep pre fps (fun a b => a == b || reachB hbTbl a b) latestPeArr hLat k target htarget)

private theorem applyWaitAndCascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (hkt : k < target) (htLt : target < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    (fps[k]!.engine = .ne → (setter initSyncs[target]! .ne).2 = true) →
    (fps[k]!.engine = .pe → (setter initSyncs[target]! .pe).2 = false →
      ∀ p, vLatestEngBefore fps .pe target = some p → k ≤ p → p < target → p < fps.size →
        hbEq k p = false) →
    (applyWaitAndCascade pre hbTbl latestPeArr setter k target fps[k]!.engine (initSyncs, false)).2 = true := by
  intro fps hbTbl latestPeArr hbEq hNeTrue hPeNotHb
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hkLt : k < pre.size := Nat.lt_trans hkt htLt
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  unfold applyWaitAndCascade
  dsimp only
  cases hEng : fps[k]!.engine with
  | ne =>
    simp only [show (Engine.ne == Engine.pe) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hNeTrue hEng]
  | pe =>
    have hkPrePe : pre[k]!.task.engine = .pe := by
      rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at hEng; exact hEng
    simp only [show (Engine.pe == Engine.pe) = true from rfl, ↓reduceIte]
    cases hP1 : (setter initSyncs[target]! .pe).2 with
    | true => simp only [↓reduceIte]; split <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpT, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe target k hkt (hFpsSz ▸ hkLt) hEng
      have hNotHbP := hPeNotHb hEng hP1 p hpEq hkp hpT hpSz
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; simp [hbEq] at hNotHbP
        · exact Nat.lt_of_le_of_ne hkp hEq
      rw [show latestPeArr[target]! = some p by rw [hLat target (hFpsSz ▸ htLt), hpEq]]
      have hProg := cascadePeChainLoop_progress pre initSyncs hInv k hkLt hkPrePe
        pre.size 0 p hkLtP (hFpsSz ▸ hpSz) (Nat.le_of_lt (hFpsSz ▸ hpSz)) hNotHbP
      rw [hProg]; rfl

private theorem src1Wait_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k target : Nat) (hkt : k < target) (htLt : target < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    reachB (buildHBReachTables fps).1 k target = false →
    (applyWaitAndCascade pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2 syncSetSrc1Wait k target fps[k]!.engine (initSyncs, false)).2 = true := by
  intro fps hNotReach
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  refine applyWaitAndCascade_progress pre initSyncs hInv syncSetSrc1Wait k target hkt htLt ?_ ?_
  · intro hEng
    cases hW5 : initSyncs[target]!.src1WaitNe5 with
    | false => simp [syncSetSrc1Wait, hW5]
    | true =>
      have hR := (Vane.Proofs.buildHBReachTables_hb_iff fps k target (hFpsSz ▸ htLt)).mpr
        (waitNe5_implies_hb_all_prior_ne fps k target hkt (hFpsSz ▸ htLt) hEng
          (by rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW5))
      rw [hR] at hNotReach; cases hNotReach
  · intro _ hP1 p hpEq _ _ hpSz
    have hW22 : initSyncs[target]!.src1WaitPe22 = true := by
      cases hW : initSyncs[target]!.src1WaitPe22 with | true => rfl | false => simp [syncSetSrc1Wait, hW] at hP1
    have hHbStep := waitPe22_implies_hb_latest_pe fps p target (hFpsSz ▸ htLt) hpEq
      (by rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW22)
    cases hP : (k == p || reachB (buildHBReachTables fps).1 k p) with
    | false => exact hP
    | true => rw [reachB_of_hbEq_hb fps hpSz (hFpsSz ▸ htLt) hP hHbStep] at hNotReach; cases hNotReach

private theorem vWait_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (w5Field w22Field : TaskSyncInfo → Bool)
    (hSetNe : ∀ s, w5Field s = false → (setter s .ne).2 = true)
    (hSetPe : ∀ s, (setter s .pe).2 = false → w22Field s = true)
    (k i : Nat) (hki : k < i) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    (w5Field fps[i]!.sync && (fps[k]!.engine == .ne || anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) i)) = false →
    (w22Field fps[i]!.sync && match latestPeArr[i]! with | some lp => hbEq k lp | none => false) = false →
    (applyWaitAndCascade pre hbTbl latestPeArr setter k i fps[k]!.engine (initSyncs, false)).2 = true := by
  intro fps hbTbl latestPeArr hbEq hNoW5 hNoW22
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
  refine applyWaitAndCascade_progress pre initSyncs hInv setter k i hki hiLt ?_ ?_
  · intro hEng
    cases hW5 : w5Field initSyncs[i]! with
    | false => exact hSetNe _ hW5
    | true => rw [hiSync, hW5, hEng, engine_beq_self] at hNoW5; cases hNoW5
  · intro _ hP1 p hpEq _ _ _
    have hLatI : latestPeArr[i]! = some p := by
      rw [(vLatestEngArrays_spec_local fps).2.2.2 i (hFpsSz ▸ hiLt), hpEq]
    rw [hiSync, hSetPe _ hP1, hLatI] at hNoW22
    simpa only [Bool.true_and] using hNoW22

private theorem src1Wait_vSrc1_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (k i : Nat) (hki : k < i) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    vSrc1Wait5 fps hbEq k i = false →
    vSrc1Wait22 fps[i]! hbEq latestPeArr[i]! k = false →
    (applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine (initSyncs, false)).2 = true :=
  vWait_or_cascade_progress pre initSyncs hInv syncSetSrc1Wait
    TaskSyncInfo.src1WaitNe5 TaskSyncInfo.src1WaitPe22
    (fun s h => by simp [syncSetSrc1Wait, h])
    (fun s h => by cases hw : s.src1WaitPe22 with | true => rfl | false => simp [syncSetSrc1Wait, hw] at h)
    k i hki hiLt

private theorem src2Wait_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (k i : Nat) (hki : k < i) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    vSrc2Wait5 fps hbEq k i = false →
    vSrc2Wait22 fps[i]! hbEq latestPeArr[i]! k = false →
    (applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc2Wait k i fps[k]!.engine (initSyncs, false)).2 = true :=
  vWait_or_cascade_progress pre initSyncs hInv syncSetSrc2Wait
    TaskSyncInfo.src2WaitNe5 TaskSyncInfo.src2WaitPe22
    (fun s h => by simp [syncSetSrc2Wait, h])
    (fun s h => by cases hw : s.src2WaitPe22 with | true => rfl | false => simp [syncSetSrc2Wait, hw] at h)
    k i hki hiLt

-- ----------------------------------------------------------------------------
-- `syncStep` pure leaf transitions, monotonicity, equivalence, and progress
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
          if k < p then applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k p fps[k]!.engine st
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
            applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine st1
          else st1
        else
          let st1 :=
            if st.1[i]!.src1DepKind != wantDepKind then
              let j := if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
              (st.1.set! i { st.1[i]! with src1DepKind := wantDepKind, src1DepDist := min 15 (i - j - 1) }, true)
            else st
          applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st1
      else if fps[i]!.engine == .pe && b.port == .src2Dma then
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc2Wait k i fps[k]!.engine st
      else
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st
    else st
  else st

/-- Pure leaf transition for a single L2 access pair `(a, b)` in `syncStep`. -/
private def syncL2PairStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl hblTbl : Array (Array Bool)) (latestNeArr latestPeArr : Array (Option Nat))
    (i k : Nat) (a b : VerifiedL2Access) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncL2PairSatisfied fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a b then
      if fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc2Wait k i fps[k]!.engine st
      else
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st
    else st
  else st

/-- Pure leaf transition for a single `BufferDonation` in `syncStep`. -/
private def syncDonationStep
    (pre : Array PreparedEmitTask)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i : Nat) (d : BufferDonation) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  if d.firstWriteTask == i && d.lastReadTask < i then
    if !syncDonationSatisfied hbTbl d then
      applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait d.lastReadTask i pre[d.lastReadTask]!.task.engine st
    else st
  else st

/-- Pure leaf transition for a single all-pairs `BufferDonation` conflict `(k, i)` in `syncStep`. -/
private def syncDonationPairStep
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i k : Nat) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  if syncDonationPairConflict donations fps[k]! fps[i]! then
    if !reachB hbTbl k i then
      applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st
    else st
  else st

/-- Structured `List.foldl` form of `syncStep` built from the pure leaf transitions. -/
private def syncStepLoop
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) : Array TaskSyncInfo × Bool :=
  let fps := buildSyncFootprints pre initSyncs
  let (hbTbl, hblTbl) := buildHBReachTables fps
  let (latestNeArr, latestPeArr) := vLatestEngArrays fps
  (List.range' 1 (pre.size - 1) 1).foldl (fun st i =>
    let stK := (List.range' 0 i 1).foldl (fun st1 k =>
      let stD := fps[k]!.dramAccesses.toList.foldl (fun st2 a =>
        fps[i]!.dramAccesses.toList.foldl (fun st3 b =>
          syncDramPairStep pre fps hbTbl latestPeArr i k a b st3) st2) st1
      let stL := fps[k]!.l2Accesses.toList.foldl (fun st2 a =>
        fps[i]!.l2Accesses.toList.foldl (fun st3 b =>
          syncL2PairStep pre fps hbTbl hblTbl latestNeArr latestPeArr i k a b st3) st2) stD
      syncDonationPairStep pre donations fps hbTbl latestPeArr i k stL) st
    donations.toList.foldl (fun st1 d =>
      syncDonationStep pre hbTbl latestPeArr i d st1) stK) (initSyncs, false)

private theorem applySrc1Wait_monoStep (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine) :
    let fps := buildSyncFootprints pre initSyncs
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (applyWaitAndCascade pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2 syncSetSrc1Wait k target eng) :=
  applyWaitAndCascade_monoStep pre _ _ _
    (fun t ht => (vLatestEngArrays_spec_local _).2.2.2 t (buildSyncFootprints_size pre initSyncs ▸ ht))
    syncSetSrc1Wait k target htarget eng (setSrc1Wait_monoStep pre target htarget eng)

private theorem applySrc2Wait_monoStep (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine) :
    let fps := buildSyncFootprints pre initSyncs
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (applyWaitAndCascade pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2 syncSetSrc2Wait k target eng) :=
  applyWaitAndCascade_monoStep pre _ _ _
    (fun t ht => (vLatestEngArrays_spec_local _).2.2.2 t (buildSyncFootprints_size pre initSyncs ▸ ht))
    syncSetSrc2Wait k target htarget eng (setSrc2Wait_monoStep pre target htarget eng)

private theorem syncDramPairStep_monoStep
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) (hValid : SyncPreValid pre donations)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedDramAccess)
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList) :
    let fps := buildSyncFootprints pre initSyncs
    MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (syncDramPairStep pre fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i k a b) := by
  intro fps
  have hkLt : k < pre.size := Nat.lt_trans hki hiLt
  unfold syncDramPairStep; dsimp only
  apply monoStep_if_id (SyncStepMono.refl pre); intro hConf
  apply monoStep_if_id (SyncStepMono.refl pre); intro _
  apply monoStep_ite
  · intro hK
    have haPre : a ∈ pre[k]!.dramAccesses.toList := by rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at haMem; exact haMem
    have hbPre : b ∈ pre[i]!.dramAccesses.toList := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
    obtain ⟨_, p, hpEq, _, hpLt⟩ := hValid.kernelProducerValid i hiLt k hki a haPre b hbPre
      (barResource_beq_eq hConf.1.1) hConf.1.2 hConf.2 ((dramPort_beq_iff _ _).mp hK)
    rw [show fps[i]!.extProducerTask = some p by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hpEq]
    by_cases hkp : k < p
    · simp only [hkp, ↓reduceIte]; exact applySrc1Wait_monoStep pre initSyncs k p (Nat.lt_trans hpLt hiLt) fps[k]!.engine
    · simp only [hkp, ↓reduceIte]; exact monoStep_id (SyncStepMono.refl pre)
  · intro _
    apply monoStep_ite
    · intro hNeS1
      simp only [Bool.and_eq_true] at hNeS1
      have hiNe : pre[i]!.task.engine = .ne := by
        rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeS1; exact (engine_beq_iff _ _).mp hNeS1.1
      have hbPre : b ∈ pre[i]!.dramAccesses.toList := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
      have hWantEq : syncDramWantDepKind pre fps[i]! i b = taskWantDepKind pre i := by
        rw [syncDramWantDepKind_eq_preDramWantDepKind pre initSyncs i hiLt b]
        exact preDramWantDepKind_eq_taskWantDepKind pre donations hValid i hiLt hiNe b hbPre ((dramPort_beq_iff _ _).mp hNeS1.2)
      apply monoStep_ite
      · intro _
        have hDep0 := setNeDep_monoStep pre i hiLt hiNe (syncDramWantDepKind pre fps[i]! i b) 0
          (fun s => s.src1DepKind != syncDramWantDepKind pre fps[i]! i b || s.src1DepDist != 0) fun s hCond => by
            unfold syncDepMeasure; rw [← hWantEq]
            simp only [Bool.or_eq_true, bne_iff_ne] at hCond
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases h1 : s.src1DepKind = syncDramWantDepKind pre fps[i]! i b
            · simp [h1, hCond.elim (fun hne => absurd h1 hne) id]
            · simp [h1]
        cases (!(k == i - 1 || reachB (buildHBReachTables fps).1 k (i - 1))) with
        | true => exact syncMono_comp hDep0 (applySrc1Wait_monoStep pre initSyncs k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
        | false => exact hDep0
      · intro _
        let j := if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
        have hDepD := setNeDep_monoStep pre i hiLt hiNe (syncDramWantDepKind pre fps[i]! i b) (min 15 (i - j - 1))
          (fun s => s.src1DepKind != syncDramWantDepKind pre fps[i]! i b) fun s hCond => by
            unfold syncDepMeasure; rw [← hWantEq]
            have hNeDk : s.src1DepKind ≠ syncDramWantDepKind pre fps[i]! i b := by simpa [bne_iff_ne] using hCond
            simp only [beq_eq_false_iff_ne.mpr hNeDk, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            cases (min 15 (i - j - 1) == 0) <;> decide
        exact syncMono_comp hDepD (applySrc1Wait_monoStep pre initSyncs k i hiLt fps[k]!.engine)
    · intro _
      exact monoStep_ite _
        (fun _ => applySrc2Wait_monoStep pre initSyncs k i hiLt fps[k]!.engine)
        (fun _ => applySrc1Wait_monoStep pre initSyncs k i hiLt fps[k]!.engine)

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
  have hkLt : k < pre.size := Nat.lt_trans hki hiLt
  unfold syncDramPairStep; dsimp only
  have hUnsat' : syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat']; simp only [Bool.not_false, ↓reduceIte]
  unfold syncDramPairSatisfied at hUnsat'; dsimp only at hUnsat'
  cases hK : (b.port == .kernel) with
  | true =>
    simp only [hK, ↓reduceIte] at hUnsat' ⊢
    have haPre : a ∈ pre[k]!.dramAccesses.toList := by rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at haMem; exact haMem
    have hbPre : b ∈ pre[i]!.dramAccesses.toList := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
    obtain ⟨_, p, hpEq, hkpLe, hpLt⟩ := hValid.kernelProducerValid i hiLt k hki a haPre b hbPre
      (barResource_beq_eq hConf.1.1) hConf.1.2 hConf.2 ((dramPort_beq_iff _ _).mp hK)
    rw [show fps[i]!.extProducerTask = some p by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hpEq] at hUnsat' ⊢
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnsat'
    have hkp : k < p := Nat.lt_of_le_of_ne hkpLe hUnsat'.1
    simp only [hkp, ↓reduceIte]
    exact src1Wait_or_cascade_progress pre initSyncs hInv k p hkp (Nat.lt_trans hpLt hiLt) hUnsat'.2
  | false =>
    simp only [hK, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
    cases hNeS1 : (fps[i]!.engine == .ne && b.port == .src1Dma) with
    | true =>
      simp only [hNeS1, ↓reduceIte] at hUnsat' ⊢
      let wantDepKind := syncDramWantDepKind pre fps[i]! i b
      have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
      have mkDepOk : fps[i]!.sync.src1DepKind = wantDepKind →
          (if (b.resource == .scratch && a.isWrite && !b.isWrite) = true then
            fps[i]!.sync.src1DepKind == wantDepKind else true) = true := fun hDk => by split <;> simp [hDk]
      cases hRaw : vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! with
      | true =>
        simp only [hRaw, ↓reduceIte] at hUnsat' ⊢
        cases hDepNeed : (initSyncs[i]!.src1DepKind != wantDepKind || initSyncs[i]!.src1DepDist != 0) with
        | true =>
          simp only [↓reduceIte]
          cases (!(k == i - 1 || reachB hbTbl k (i - 1))) with
          | false => rfl
          | true => exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDepNeed
          have hDkEq : fps[i]!.sync.src1DepKind = wantDepKind := by rw [hiSync]; exact hDepNeed.1
          rw [mkDepOk hDkEq, show (fps[i]!.sync.src1DepKind == wantDepKind) = true by simp [hDkEq],
              show (fps[i]!.sync.src1DepDist == 0) = true by simp [hiSync, hDepNeed.2]] at hUnsat'
          simp only [Bool.true_and, Bool.or_eq_false_iff] at hUnsat'
          have hReachF : reachB (buildHBReachTables fps).1 k (i - 1) = false := hUnsat'.2.2
          have hNotHb : (!(k == i - 1 || reachB (buildHBReachTables fps).1 k (i - 1))) = true := by simp [hUnsat'.2.1, hReachF]
          simp only [hNotHb, ↓reduceIte]
          exact src1Wait_or_cascade_progress pre initSyncs hInv k (i - 1)
            (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hki) (beq_eq_false_iff_ne.mp hUnsat'.2.1))
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) hReachF
      | false =>
        simp only [hRaw, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
        cases hDepNeed : (initSyncs[i]!.src1DepKind != wantDepKind) with
        | true =>
          simp only [↓reduceIte]
          exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [mkDepOk (by rw [hiSync]; simpa [bne_eq_false_iff_eq] using hDepNeed)] at hUnsat'
          simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_false, Bool.false_and] at hUnsat'
          exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.1
    | false =>
      simp only [hNeS1, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
      cases hPeS2 : (fps[i]!.engine == .pe && b.port == .src2Dma) with
      | true =>
        simp only [hPeS2, ↓reduceIte] at hUnsat' ⊢; simp only [Bool.or_eq_false_iff] at hUnsat'
        exact src2Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.2 hUnsat'.1.2
      | false =>
        simp only [hPeS2, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
        have hNotHb : reachB hbTbl k i = false := by
          split at hUnsat'
          · exact (Bool.or_eq_false_iff.mp hUnsat').1
          · exact hUnsat'
        exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hNotHb

private theorem syncL2PairStep_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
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
  have hUnsat' : syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat']; simp only [Bool.not_false, ↓reduceIte]
  unfold syncL2PairSatisfied vL2PairOrdered at hUnsat'; dsimp only at hUnsat'
  cases hPeS2 : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) with
  | true =>
    simp only [hPeS2, ↓reduceIte] at hUnsat' ⊢; simp only [Bool.or_eq_false_iff] at hUnsat'
    exact src2Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.1.1.2 hUnsat'.1.1.1
  | false =>
    simp only [hPeS2, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
    cases hStg : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
    | true =>
      simp only [hStg, ↓reduceIte] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
      exact src1Wait_vSrc1_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.1 hUnsat'.2
    | false =>
      simp only [hStg, Bool.false_eq_true, ↓reduceIte] at hUnsat'
      cases hARes : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) with
      | true =>
        simp only [hARes, ↓reduceIte] at hUnsat'
        exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'
      | false =>
        simp only [hARes, Bool.false_eq_true, ↓reduceIte] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
        have hNotHb : reachB tbls.1 k i = false := by
          cases hR : reachB tbls.1 k i with
          | false => rfl
          | true => rw [buildHBReachTables_hb_imp_hbl fps k i hR] at hUnsat'; cases hUnsat'.1.1
        exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hNotHb

private theorem syncDonationStep_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i : Nat) (hiLt : i < pre.size) (d : BufferDonation)
    (hFirst : d.firstWriteTask = i) (hOrd : d.lastReadTask < i)
    (hUnsat : syncDonationSatisfied (buildHBReachTables (buildSyncFootprints pre initSyncs)).1 d = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDonationStep pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i d
      (initSyncs, false)).2 = true := by
  intro fps
  unfold syncDonationStep
  have hUnsat' : syncDonationSatisfied (buildHBReachTables fps).1 d = false := hUnsat
  rw [show (d.firstWriteTask == i && decide (d.lastReadTask < i)) = true by simp [hFirst, hOrd], hUnsat']
  simp only [Bool.not_false, ↓reduceIte]
  unfold syncDonationSatisfied at hUnsat'; rw [hFirst] at hUnsat'
  rw [show pre[d.lastReadTask]!.task.engine = fps[d.lastReadTask]!.engine by
    rw [buildSyncFootprints_getElem! pre initSyncs d.lastReadTask (Nat.lt_trans hOrd hiLt)]]
  exact src1Wait_or_cascade_progress pre initSyncs hInv d.lastReadTask i hOrd hiLt hUnsat'

private theorem syncDonationPairStep_progress
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (hConf : syncDonationPairConflict donations
      (buildSyncFootprints pre initSyncs)[k]! (buildSyncFootprints pre initSyncs)[i]! = true)
    (hUnsat : reachB (buildHBReachTables (buildSyncFootprints pre initSyncs)).1 k i = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDonationPairStep pre donations fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i k
      (initSyncs, false)).2 = true := by
  intro fps
  unfold syncDonationPairStep
  have hConf' : syncDonationPairConflict donations fps[k]! fps[i]! = true := hConf
  have hUnsat' : reachB (buildHBReachTables fps).1 k i = false := hUnsat
  rw [hConf', hUnsat']; simp only [Bool.not_false, ↓reduceIte]
  exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'

private def runCasYield
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (s0 : Array TaskSyncInfo) (ch0 : Bool) (k target : Nat) (eng : Engine) (p : TaskSyncInfo × Bool) :
    ForInStep (Array TaskSyncInfo × Bool) :=
  if p.2 = true then
    if (eng == .pe) = true then
      if (casc (s0.set! target p.1) k target).2 = true then ForInStep.yield ((casc (s0.set! target p.1) k target).1, true)
      else ForInStep.yield (s0.set! target p.1, true)
    else ForInStep.yield (s0.set! target p.1, true)
  else
    if (eng == .pe) = true then
      if (casc s0 k target).2 = true then ForInStep.yield ((casc s0 k target).1, true)
      else ForInStep.yield (s0, ch0)
    else ForInStep.yield (s0, ch0)

private theorem syncStep_cascade_abstract
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool)
    (hCasc : ∀ s0 k target, casc s0 k target =
      let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
      (c.1, c.2.1))
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (s0 : Array TaskSyncInfo) (ch0 : Bool) (k target : Nat) (eng : Engine) :
    runCasYield casc s0 ch0 k target eng (setter s0[target]! eng) =
    ForInStep.yield (applyWaitAndCascade pre hbTbl latestPeArr setter k target eng (s0, ch0)) := by
  unfold runCasYield applyWaitAndCascade
  dsimp only
  cases (setter s0[target]! eng).2 <;> cases (eng == .pe) <;> simp only [Bool.false_eq_true, ↓reduceIte, hCasc]
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k (s0.set! target (setter s0[target]! eng).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl

private theorem syncStep_eq_loop
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) :
    syncStep pre donations initSyncs = syncStepLoop pre donations initSyncs := by
  let fps := buildSyncFootprints pre initSyncs
  let hbTbl := (buildHBReachTables fps).1
  let latestPeArr := (vLatestEngArrays fps).2
  let casc : Array TaskSyncInfo → Nat → Nat → Array TaskSyncInfo × Bool := fun s0 k target =>
    let c := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s0 false latestPeArr[target]! (List.range' 0 pre.size 1)
    (c.1, c.2.1)
  have hCas := fun setter s0 ch0 k target eng =>
    syncStep_cascade_abstract pre hbTbl latestPeArr casc (fun _ _ _ => rfl) setter s0 ch0 k target eng
  unfold syncStep syncStepLoop
  dsimp -zeta only [Id.run, bind, pure]
  simp -zeta only [Std.Legacy.Range.forIn_eq_forIn_range', ← Array.forIn_toList,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  dsimp only
  apply forIn_id_eq_foldl rfl; intro i st
  apply congrArg ForInStep.yield
  apply forIn_id_eq_foldl
  · apply forIn_id_eq_foldl rfl; intro k st1
    have hDP : ∀ stL,
        (if syncDonationPairConflict donations fps[k]! fps[i]! = true then
          if (!reachB hbTbl k i) = true then
            runCasYield casc stL.1 stL.2 k i fps[k]!.engine (syncSetSrc1Wait stL.1[i]! fps[k]!.engine)
          else ForInStep.yield stL
        else ForInStep.yield stL) =
        ForInStep.yield (syncDonationPairStep pre donations fps hbTbl latestPeArr i k stL) := by
      intro stL; unfold syncDonationPairStep
      cases syncDonationPairConflict donations fps[k]! fps[i]!
      · rfl
      · cases (!reachB hbTbl k i)
        · rfl
        · exact hCas syncSetSrc1Wait stL.1 stL.2 k i _
    refine (hDP _).trans ?_
    apply congrArg (fun x => ForInStep.yield (syncDonationPairStep pre donations fps hbTbl latestPeArr i k x))
    apply forIn_id_eq_foldl
    · apply forIn_id_eq_foldl rfl; intro a st2
      apply congrArg ForInStep.yield
      apply forIn_id_eq_foldl rfl; intro b st3
      unfold syncDramPairStep; dsimp only
      cases (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi)
      · rfl
      · cases (!syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b)
        · rfl
        · cases (b.port == .kernel)
          · cases (fps[i]!.engine == .ne && b.port == .src1Dma)
            · cases (fps[i]!.engine == .pe && b.port == .src2Dma)
              · exact hCas syncSetSrc1Wait st3.1 st3.2 k i _
              · exact hCas syncSetSrc2Wait st3.1 st3.2 k i _
            · cases vSrc1DramReadsFromWrite fps[i - 1]! fps[i]!
              · cases (st3.1[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b)
                · exact hCas syncSetSrc1Wait st3.1 st3.2 k i _
                · exact hCas syncSetSrc1Wait _ true k i _
              · cases (st3.1[i]!.src1DepKind != syncDramWantDepKind pre fps[i]! i b || st3.1[i]!.src1DepDist != 0)
                · cases (!(k == i - 1 || reachB hbTbl k (i - 1)))
                  · rfl
                  · exact hCas syncSetSrc1Wait st3.1 st3.2 k (i - 1) _
                · cases (!(k == i - 1 || reachB hbTbl k (i - 1)))
                  · rfl
                  · exact hCas syncSetSrc1Wait _ true k (i - 1) _
          · cases fps[i]!.extProducerTask with
            | none => rfl
            | some p =>
              by_cases hkp : k < p
              · simp only [hkp, ↓reduceIte]; exact hCas syncSetSrc1Wait st3.1 st3.2 k p _
              · simp only [hkp, ↓reduceIte]
    · intro a st2
      apply congrArg ForInStep.yield
      apply forIn_id_eq_foldl rfl; intro b st3
      unfold syncL2PairStep
      cases ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi)
      · rfl
      · cases (!syncL2PairSatisfied fps hbTbl (buildHBReachTables fps).2 (vLatestEngArrays fps).1[i]! latestPeArr[i]! k i a b)
        · rfl
        · cases (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2))
          · exact hCas syncSetSrc1Wait st3.1 st3.2 k i _
          · exact hCas syncSetSrc2Wait st3.1 st3.2 k i _
  · intro d st1
    unfold syncDonationStep
    cases (d.firstWriteTask == i && decide (d.lastReadTask < i))
    · rfl
    · cases (!syncDonationSatisfied hbTbl d)
      · rfl
      · exact hCas syncSetSrc1Wait st1.1 st1.2 d.lastReadTask i _

/-- Structured result of `syncStep_core` (avoids repeated nested-conjunction projections). -/
private structure SyncStepCoreRes
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) : Prop where
  inv : SyncLoopInv pre (syncStep pre donations initSyncs).1
  mono : SyncStepMono pre initSyncs (syncStep pre donations initSyncs).1
  meas : syncProgressMeasure pre initSyncs ≤ syncProgressMeasure pre (syncStep pre donations initSyncs).1
  inc : (syncStep pre donations initSyncs).2 = true →
    syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre (syncStep pre donations initSyncs).1
  idEq : (syncStep pre donations initSyncs).2 = false →
    (syncStep pre donations initSyncs).1 = initSyncs
  witK : (syncStep pre donations initSyncs).2 = false →
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    ∀ i, 1 ≤ i → i < pre.size → ∀ k < i,
      (∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
        (syncDramPairStep pre fps tbls.1 lats.2 i k a b (initSyncs, false)).2 = false) ∧
      (∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
        (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (initSyncs, false)).2 = false) ∧
      (syncDonationPairStep pre donations fps tbls.1 lats.2 i k (initSyncs, false)).2 = false
  witD : (syncStep pre donations initSyncs).2 = false →
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    ∀ i, 1 ≤ i → i < pre.size → ∀ d ∈ donations.toList,
      (syncDonationStep pre tbls.1 lats.2 i d (initSyncs, false)).2 = false

/-- Core analysis of `syncStep`: simultaneously establishes monotonicity/invariant preservation AND
    extracts per-element witness equations when `changed = false`. -/
private theorem syncStep_core
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs) :
    SyncStepCoreRes pre donations initSyncs := by
  let fps := buildSyncFootprints pre initSyncs
  let tbls := buildHBReachTables fps
  let lats := vLatestEngArrays fps
  let gDram := fun (i k : Nat) st =>
    fps[k]!.dramAccesses.toList.foldl (fun st2 a =>
      fps[i]!.dramAccesses.toList.foldl (fun st3 b =>
        syncDramPairStep pre fps tbls.1 lats.2 i k a b st3) st2) st
  let gL2 := fun (i k : Nat) st =>
    fps[k]!.l2Accesses.toList.foldl (fun st2 a =>
      fps[i]!.l2Accesses.toList.foldl (fun st3 b =>
        syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b st3) st2) st
  let gK := fun (i : Nat) st =>
    (List.range' 0 i 1).foldl (fun st1 k =>
      syncDonationPairStep pre donations fps tbls.1 lats.2 i k (gL2 i k (gDram i k st1))) st
  let gDon := fun (i : Nat) st =>
    donations.toList.foldl (fun st1 d => syncDonationStep pre tbls.1 lats.2 i d st1) st
  have hDramMono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) k (hki : k < i) =>
    foldl2_syncMono pre fps[k]!.dramAccesses.toList fps[i]!.dramAccesses.toList
      (syncDramPairStep pre fps tbls.1 lats.2 i k)
      (fun a ha b hb => syncDramPairStep_monoStep pre donations initSyncs hValid i k hki hiLt a b ha hb)
  have hL2Mono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) k (_ : k < i) =>
    foldl2_syncMono pre fps[k]!.l2Accesses.toList fps[i]!.l2Accesses.toList
      (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k) fun a _ b _ => by
        unfold syncL2PairStep
        exact monoStep_if_id (SyncStepMono.refl pre) _ fun _ =>
          monoStep_if_id (SyncStepMono.refl pre) _ fun _ =>
            monoStep_ite _
              (fun _ => applySrc2Wait_monoStep pre initSyncs k i hiLt fps[k]!.engine)
              (fun _ => applySrc1Wait_monoStep pre initSyncs k i hiLt fps[k]!.engine)
  have hDPMono := fun i (hiLt : i < pre.size) k => by
    show MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre)
      (syncDonationPairStep pre donations fps tbls.1 lats.2 i k)
    unfold syncDonationPairStep
    exact monoStep_if_id (SyncStepMono.refl pre) _ fun _ =>
      monoStep_if_id (SyncStepMono.refl pre) _ fun _ =>
        applySrc1Wait_monoStep pre initSyncs k i hiLt fps[k]!.engine
  have hKMono : ∀ i (hi1 : 1 ≤ i) (hiLt : i < pre.size),
      MonoStep (SyncLoopInv pre) (SyncStepMono pre) (syncProgressMeasure pre) (gK i) ∧
      (∀ s, SyncLoopInv pre s → (gK i (s, false)).2 = false →
        ∀ k < i,
          (∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
            (syncDramPairStep pre fps tbls.1 lats.2 i k a b (s, false)).2 = false) ∧
          (∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
            (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (s, false)).2 = false) ∧
          (syncDonationPairStep pre donations fps tbls.1 lats.2 i k (s, false)).2 = false) := by
    intro i hi1 hiLt
    have hLoop := foldl_syncMono pre
      (fun k st => syncDonationPairStep pre donations fps tbls.1 lats.2 i k (gL2 i k (gDram i k st)))
      (List.range' 0 i 1) fun k hk => by
        have hki : k < i := by simpa [Nat.zero_add] using (List.mem_range'_1.mp hk).2
        exact syncMono_comp (syncMono_comp (hDramMono i hi1 hiLt k hki).1 (hL2Mono i hi1 hiLt k hki).1) (hDPMono i hiLt k)
    refine ⟨hLoop.1, fun s hs hF k hki => ?_⟩
    have hAll3 := hLoop.2 s hs hF k (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hki⟩)
    have hDL := syncMono_comp (hDramMono i hi1 hiLt k hki).1 (hL2Mono i hi1 hiLt k hki).1
    have ⟨hFDL, hFDP⟩ := monoStep_comp_false_imp hDL (hDPMono i hiLt k) hs hAll3
    have ⟨hFD, hFL⟩ := monoStep_comp_false_imp (hDramMono i hi1 hiLt k hki).1 (hL2Mono i hi1 hiLt k hki).1 hs hFDL
    exact ⟨(hDramMono i hi1 hiLt k hki).2 s hs hFD, (hL2Mono i hi1 hiLt k hki).2 s hs hFL, hFDP⟩
  have hDonMono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) =>
    foldl_syncMono pre (syncDonationStep pre tbls.1 lats.2 i) donations.toList fun d _ => by
      unfold syncDonationStep
      exact monoStep_if_id (SyncStepMono.refl pre) _ fun _ =>
        monoStep_if_id (SyncStepMono.refl pre) _ fun _ =>
          applySrc1Wait_monoStep pre initSyncs d.lastReadTask i hiLt pre[d.lastReadTask]!.task.engine
  have hAll := foldl_syncMono pre (fun i st => gDon i (gK i st)) (List.range' 1 (pre.size - 1) 1) fun i hi => by
    obtain ⟨hi1, hi2⟩ := List.mem_range'_1.mp hi
    have hiLt : i < pre.size :=
      Nat.lt_of_lt_of_le hi2 (by
        cases h : pre.size with
        | zero => exact absurd hi1 (Nat.not_le.mpr (by simpa [h] using hi2))
        | succ m => rw [Nat.add_sub_cancel, Nat.add_comm]; exact Nat.le_refl _)
    exact syncMono_comp (hKMono i hi1 hiLt).1 (hDonMono i hi1 hiLt).1
  have hRes := hAll.1 initSyncs false hInv
  have hEq : syncStep pre donations initSyncs =
      (List.range' 1 (pre.size - 1) 1).foldl (fun st i => gDon i (gK i st)) (initSyncs, false) :=
    syncStep_eq_loop pre donations initSyncs
  dsimp only at hRes
  rw [← hEq] at hRes
  have hMemRange : ∀ i, 1 ≤ i → i < pre.size → i ∈ List.range' 1 (pre.size - 1) 1 := fun i hi1 hiLt =>
    List.mem_range'_1.mpr ⟨hi1, by rw [Nat.add_sub_cancel' (Nat.le_trans hi1 (Nat.le_of_lt hiLt))]; exact hiLt⟩
  refine ⟨hRes.inv, hRes.mono, hRes.meas, fun hT => hRes.inc rfl hT, fun hF => hRes.idEq rfl hF, ?_, ?_⟩
  · intro hF; dsimp only; intro i hi1 hiLt k hki
    have hOutF := hAll.2 initSyncs hInv (by rw [← hEq]; exact hF) i (hMemRange i hi1 hiLt)
    exact (hKMono i hi1 hiLt).2 initSyncs hInv
      (monoStep_comp_false_imp (hKMono i hi1 hiLt).1 (hDonMono i hi1 hiLt).1 hInv hOutF).1 k hki
  · intro hF; dsimp only; intro i hi1 hiLt d hd
    have hOutF := hAll.2 initSyncs hInv (by rw [← hEq]; exact hF) i (hMemRange i hi1 hiLt)
    exact (hDonMono i hi1 hiLt).2 initSyncs hInv
      (monoStep_comp_false_imp (hKMono i hi1 hiLt).1 (hDonMono i hi1 hiLt).1 hInv hOutF).2 d hd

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
    (changed = false → nextSyncs = initSyncs) :=
  let h := syncStep_core pre donations initSyncs hValid hInv
  ⟨h.inv, h.mono, h.meas, h.inc, h.idEq⟩

private theorem syncAllLt_false_exists (p : Nat → Bool) :
    ∀ n, syncAllLt p n = false → ∃ i < n, p i = false := by
  intro n
  induction n with
  | zero => intro h; cases h
  | succ m ih =>
    intro h
    rcases Bool.and_eq_false_iff.mp h with hPrev | hM
    · obtain ⟨i, hi, hp⟩ := ih hPrev; exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · exact ⟨m, Nat.lt_succ_self m, hM⟩

private theorem bool_ite_true_eq_false {c b : Bool} (h : (if c = true then b else true) = false) :
    c = true ∧ b = false := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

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
  dsimp only
  suffices hCh : (syncStep pre donations initSyncs).2 = true by
    exact ⟨hCore.inv, hCh, hCore.inc hCh⟩
  cases hC : (syncStep pre donations initSyncs).2 with
  | true => rfl
  | false =>
    exfalso
    have hWitK := hCore.witK hC
    have hWitD := hCore.witD hC
    let fps := buildSyncFootprints pre initSyncs
    have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
    unfold syncStateConverged at hNotConv; dsimp only at hNotConv
    rcases Bool.and_eq_false_iff.mp hNotConv with hTasksF | hDonsF
    · obtain ⟨i, hiSz, hiF⟩ := syncAllLt_false_exists _ fps.size hTasksF
      have hiLt : i < pre.size := hFpsSz ▸ hiSz
      have hiPos : 1 ≤ i := by cases i with | zero => cases hiF | succ _ => exact Nat.succ_pos _
      simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hiPos), Bool.false_eq_true, ↓reduceIte] at hiF
      obtain ⟨k, hki, hkF⟩ := syncAllLt_false_exists _ i hiF
      rcases Bool.and_eq_false_iff.mp hkF with hDLF | hDonPairF
      · rcases Bool.and_eq_false_iff.mp hDLF with hDramF | hL2F
        · obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.dramAccesses.size hDramF
          obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.dramAccesses.size hiaF
          obtain ⟨hConf, hibF⟩ := bool_ite_true_eq_false hibF
          have haMem := getElem!_pos fps[k]!.dramAccesses ia hia ▸ Array.getElem_mem_toList hia
          have hbMem := getElem!_pos fps[i]!.dramAccesses ib hib ▸ Array.getElem_mem_toList hib
          have hT := syncDramPairStep_progress pre donations initSyncs hValid hInv i k hki hiLt _ _ haMem hbMem hConf hibF
          have hF := (hWitK i hiPos hiLt k hki).1 _ haMem _ hbMem
          rw [hT] at hF; cases hF
        · obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.l2Accesses.size hL2F
          obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.l2Accesses.size hiaF
          obtain ⟨hConf, hibF⟩ := bool_ite_true_eq_false hibF
          have hT := syncL2PairStep_progress pre initSyncs hInv i k hki hiLt _ _ hConf hibF
          have hF := (hWitK i hiPos hiLt k hki).2.1 _ (getElem!_pos fps[k]!.l2Accesses ia hia ▸ Array.getElem_mem_toList hia)
            _ (getElem!_pos fps[i]!.l2Accesses ib hib ▸ Array.getElem_mem_toList hib)
          rw [hT] at hF; cases hF
      · obtain ⟨hConf, hDonPairF⟩ := bool_ite_true_eq_false hDonPairF
        have hT := syncDonationPairStep_progress pre donations initSyncs hInv i k hki hiLt hConf hDonPairF
        have hF := (hWitK i hiPos hiLt k hki).2.2
        rw [hT] at hF; cases hF
    · obtain ⟨di, hdi, hdiF⟩ := syncAllLt_false_exists _ donations.size hDonsF
      obtain ⟨hCond, hdiF⟩ := bool_ite_true_eq_false hdiF
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      have hiLt : donations[di]!.firstWriteTask < pre.size := hFpsSz ▸ hCond.1
      have hT := syncDonationStep_progress pre initSyncs hInv donations[di]!.firstWriteTask hiLt donations[di]! rfl hCond.2 hdiF
      have hF := hWitD donations[di]!.firstWriteTask (Nat.lt_of_le_of_lt (Nat.zero_le _) hCond.2) hiLt _ (getElem!_pos donations di hdi ▸ Array.getElem_mem_toList hdi)
      rw [hT] at hF; cases hF

-- ----------------------------------------------------------------------------
-- `cleanupRedundantHandoffs` preserves `syncStateConverged`
-- ----------------------------------------------------------------------------

private theorem buildSyncFootprints_map_cleanup
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) (hSz : syncs.size = pre.size) :
    buildSyncFootprints pre (syncs.map cleanupRedundantHandoffs) =
    cleanupFootprints (buildSyncFootprints pre syncs) := by
  apply Array.ext (by simp [buildSyncFootprints, cleanupFootprints])
  intro i hi1 hi2
  have hiPre : i < pre.size := by simpa [buildSyncFootprints] using hi1
  have hiSync : i < syncs.size := hSz ▸ hiPre
  rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
      buildSyncFootprints_getElem! pre (syncs.map cleanupRedundantHandoffs) i hiPre,
      cleanupFootprints_getElem! (buildSyncFootprints pre syncs) i (by rw [buildSyncFootprints_size]; exact hiPre),
      buildSyncFootprints_getElem! pre syncs i hiPre,
      getElem!_pos (syncs.map cleanupRedundantHandoffs) i (by rw [Array.size_map]; exact hiSync),
      Array.getElem_map, ← getElem!_pos syncs i hiSync]

private theorem hbl_reach_of_latest_and_wait (fps : Array VerifiedTaskFootprint)
    (eng : Engine) (k i : Nat) (hi : i < fps.size)
    (latOpt : Option Nat)
    (hMatch : (match latOpt with | some j => k == j || reachB (buildHBReachTables fps).2 k j | none => false) = true)
    (hLat : latOpt = vLatestEngBefore fps eng i)
    (hEdge : ∀ j, j < i → j < fps.size → fps[j]!.engine = eng → HBL fps j i) :
    reachB (buildHBReachTables fps).2 k i = true := by
  cases latOpt with
  | none => cases hMatch
  | some j =>
    obtain ⟨hji, hjSz, hjEng⟩ := vLatestEngBefore_spec fps eng i j hLat.symm
    have hHblJI := hEdge j hji hjSz hjEng
    have hHblKI : HBL fps k i := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hMatch
      rcases hMatch with rfl | hReachJ
      · exact hHblJI
      · exact Relation.TransGen.trans ((Vane.Proofs.buildHBReachTables_hbl_iff fps k j hjSz).mp hReachJ) hHblJI
    exact (Vane.Proofs.buildHBReachTables_hbl_iff fps k i hi).mpr hHblKI

private theorem cleanupFootprints_preserves_syncL2PairSatisfied
    (fps : Array VerifiedTaskFootprint)
    (k i : Nat) (hki : k < i) (hi : i < fps.size)
    (hNoS2 : fps[i]!.sync.src2HandoffNe = false)
    (a b : VerifiedL2Access)
    (hPair : syncL2PairSatisfied fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i a b = true) :
    syncL2PairSatisfied (cleanupFootprints fps) (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i a b = true := by
  have hEquiv := cleanupFootprints_waitEquiv fps
  have hiC : i < (cleanupFootprints fps).size := hEquiv.sizeEq.symm ▸ hi
  unfold syncL2PairSatisfied vL2PairOrdered at hPair ⊢
  rw [cleanupFootprints_getElem! fps i hi, cleanupFootprints_getElem! fps k (Nat.lt_trans hki hi)]
  dsimp only at hPair ⊢
  let hbEq := fun x y => x == y || reachB (buildHBReachTables fps).1 x y
  rw [hEquiv.vSrc2Wait5 hbEq k i hki hiC,
      hEquiv.vSrc2Kind hbEq k i hiC,
      hEquiv.vSrc1Wait5 hbEq k i hki hiC]
  split at hPair
  · rename_i hB1; rw [ite_eq_left hB1]
    rcases (Bool.or_eq_true _ _).mp hPair with hRest | hHo2
    · exact (Bool.or_eq_true _ _).mpr (Or.inl hRest)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hHo2
      rw [(l2Role_beq_iff _ _).mp hHo2.1, hNoS2] at hHo2
      simp [show (L2AccessRole.src2L2 == L2AccessRole.src1L2) = false from rfl] at hHo2
  · rename_i hB1; rw [ite_eq_right hB1]
    split at hPair
    · rename_i hB2; rw [ite_eq_left hB2]; exact hPair
    · rename_i hB2; rw [ite_eq_right hB2]
      split at hPair
      · rename_i hB3; rw [ite_eq_left hB3]; exact hPair
      · rename_i hB3; rw [ite_eq_right hB3]
        simp only [Bool.or_eq_true] at hPair ⊢
        rcases hPair with (hHbl | hHo2) | hHo3
        · exact Or.inl (Or.inl hHbl)
        · cases hW5 : fps[i]!.sync.src1WaitNe5 with
          | false =>
            exact Or.inl (Or.inr (by simpa only [cleanupRedundantHandoffs, hW5, Bool.not_false, Bool.and_true, hNoS2, Bool.false_and] using hHo2))
          | true =>
            exact Or.inl (Or.inl (hbl_reach_of_latest_and_wait fps .ne k i hi (vLatestEngArrays fps).1[i]!
              ((Bool.and_eq_true _ _).mp hHo2).2 ((vLatestEngArrays_spec_local fps).2.2.1 i hi)
              (fun j hji _ hjNe => waitNe5_implies_hbl_all_prior_ne fps j i hji hi hjNe hW5)))
        · cases hW22 : fps[i]!.sync.src1WaitPe22 with
          | false =>
            exact Or.inr (by simpa only [cleanupRedundantHandoffs, hW22, Bool.not_false, Bool.and_true] using hHo3)
          | true =>
            exact Or.inl (Or.inl (hbl_reach_of_latest_and_wait fps .pe k i hi (vLatestEngArrays fps).2[i]!
              ((Bool.and_eq_true _ _).mp hHo3).2 ((vLatestEngArrays_spec_local fps).2.2.2 i hi)
              (fun j hji _ hjPe => waitPe22_implies_hbl_all_prior_pe fps j i hji hi hjPe hW22)))

private theorem syncAllLt_imp {p q : Nat → Bool} {n : Nat}
    (hp : syncAllLt p n = true) (h : ∀ i < n, p i = true → q i = true) :
    syncAllLt q n = true :=
  (syncAllLt_iff q n).mpr fun i hi => h i hi ((syncAllLt_iff p n).mp hp i hi)

private theorem bool_ite_imp {c b1 b2 : Bool}
    (h1 : (if c = true then b1 else true) = true) (h : c = true → b1 = true → b2 = true) :
    (if c = true then b2 else true) = true := by
  cases c with
  | false => rfl
  | true => exact h rfl h1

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
  have hEquiv := cleanupFootprints_waitEquiv fps
  have hCleanSz : (cleanupFootprints fps).size = fps.size := hEquiv.sizeEq
  unfold syncStateConverged at hConv ⊢
  dsimp only at hConv ⊢
  rw [buildSyncFootprints_map_cleanup pre syncs hSz,
      hEquiv.buildHBReachTables, hEquiv.vLatestEngArrays, hCleanSz]
  obtain ⟨hConvTasks, hConvDons⟩ := (Bool.and_eq_true _ _).mp hConv
  refine (Bool.and_eq_true _ _).mpr ⟨?_, hConvDons⟩
  refine syncAllLt_imp hConvTasks fun i hiFps hiOld => ?_
  have hiPre : i < pre.size := hFpsSz ▸ hiFps
  cases hI0 : (i == 0) with
  | true => rfl
  | false =>
    simp only [hI0, Bool.false_eq_true, ↓reduceIte] at hiOld ⊢
    refine syncAllLt_imp hiOld fun k hki hkOld => ?_
    have hkFps : k < fps.size := Nat.lt_trans hki hiFps
    obtain ⟨hDL, hDon⟩ := (Bool.and_eq_true _ _).mp hkOld
    obtain ⟨hDramOld, hL2Old⟩ := (Bool.and_eq_true _ _).mp hDL
    rw [cleanupFootprints_getElem! fps k hkFps, cleanupFootprints_getElem! fps i hiFps]
    dsimp only
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, hDon⟩
    · refine syncAllLt_imp hDramOld fun ia _ hia => syncAllLt_imp hia fun ib _ hPair =>
        bool_ite_imp hPair fun _ hSat => ?_
      rw [hEquiv.syncDramPairSatisfied pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i hki (hCleanSz.symm ▸ hiFps)]; exact hSat
    · refine syncAllLt_imp hL2Old fun ia _ hia => syncAllLt_imp hia fun ib _ hPair =>
        bool_ite_imp hPair fun _ hSat => ?_
      have hNoS2 : fps[i]!.sync.src2HandoffNe = false := by
        rw [buildSyncFootprints_getElem! pre syncs i hiPre]; exact hNoS2Ho i hiPre
      exact cleanupFootprints_preserves_syncL2PairSatisfied fps k i hki hiFps hNoS2 _ _ hSat

-- ----------------------------------------------------------------------------
-- Phase 1, Phase 2, Phase 4 & Main Completeness Theorem
-- ----------------------------------------------------------------------------

private theorem foldl_option_isSome {α β : Type}
    (step : α → Option β → Option β)
    (hPres : ∀ x o, o.isSome = true → (step x o).isSome = true) (xs : List α) :
    ∀ (o : Option β),
      (o.isSome = true ∨ ∃ x ∈ xs, ∀ o', (step x o').isSome = true) →
      (xs.foldl (fun r x => step x r) o).isSome = true := by
  induction xs with
  | nil =>
    intro o h
    rcases h with hSome | ⟨_, hx, _⟩
    · exact hSome
    · cases hx
  | cons hd tl ih =>
    intro o h
    apply ih (step hd o)
    rcases h with hSome | ⟨x, hx, hHit⟩
    · exact Or.inl (hPres hd o hSome)
    · rcases List.mem_cons.mp hx with rfl | hTl
      · exact Or.inl (hHit o)
      · exact Or.inr ⟨x, hTl, hHit⟩

private theorem latestScratchWriterBefore_isSome
    (pre : Array PreparedEmitTask) (i k lo hi : Nat) (hki : k < i)
    (a : VerifiedDramAccess) (haMem : a ∈ pre[k]!.dramAccesses.toList)
    (hRes : a.resource = .scratch) (hW : a.isWrite = true)
    (hOv : vIntervalsOverlap a.lo a.hi lo hi = true) :
    (latestScratchWriterBefore pre i lo hi).isSome = true := by
  let innerStep := fun (j : Nat) (x : VerifiedDramAccess) (r : Option Nat) =>
    if x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi then some j else r
  have hInnerPres : ∀ j x o, o.isSome = true → (innerStep j x o).isSome = true := fun j x o h => by
    dsimp only [innerStep]; split
    · rfl
    · exact h
  let outerStep := fun (j : Nat) (r : Option Nat) =>
    pre[j]!.dramAccesses.toList.foldl (fun r2 x => innerStep j x r2) r
  unfold latestScratchWriterBefore
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
  rw [forIn_id_eq_foldl (g := outerStep) rfl fun j r => by
    apply congrArg ForInStep.yield
    rw [← Array.forIn_toList]
    exact forIn_id_eq_foldl rfl fun x r2 => by dsimp only [innerStep]; split <;> rfl]
  refine foldl_option_isSome outerStep
    (fun j o h => foldl_option_isSome (innerStep j) (hInnerPres j) _ o (Or.inl h))
    (List.range' 0 i 1) none (Or.inr ⟨k, List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hki⟩, fun o' => ?_⟩)
  refine foldl_option_isSome (innerStep k) (hInnerPres k) pre[k]!.dramAccesses.toList o' (Or.inr ⟨a, haMem, fun _ => ?_⟩)
  have hCond : (a.resource == .scratch && a.isWrite && intervalsOverlap a.lo a.hi lo hi) = true := by
    rw [hRes, hW]
    simpa [show (BarResource.scratch == BarResource.scratch) = true from rfl,
      intervalsOverlap, vIntervalsOverlap] using hOv
  dsimp only [innerStep]; rw [hCond]; rfl

private theorem cleanupLoop_eq_map (n : Nat) (syncs : Array TaskSyncInfo) (hSz : syncs.size = n) :
    forIn (m := Id) [:n] syncs (fun i s =>
      pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
    syncs.map cleanupRedundantHandoffs := by
  let g := fun (i : Nat) (s : Array TaskSyncInfo) => s.set! i (cleanupRedundantHandoffs s[i]!)
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
  have hFold :
      forIn (m := Id) (List.range' 0 n 1) syncs (fun i s =>
        pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
      (List.range' 0 n 1).foldl (fun s i => g i s) syncs :=
    forIn_id_eq_foldl rfl (fun _ _ => rfl)
  rw [hFold]
  have hAux : ∀ (k : Nat), k ≤ n →
      let res := (List.range' 0 k 1).foldl (fun s i => g i s) syncs
      res.size = n ∧
      ∀ j < n, res[j]! = if j < k then cleanupRedundantHandoffs syncs[j]! else syncs[j]! := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hSz, fun _ _ => by simp⟩
    | succ m ih =>
      intro hm
      have hRange : List.range' 0 (m + 1) 1 = List.range' 0 m 1 ++ [m] := by
        simpa [Nat.zero_add, Nat.mul_one] using List.range'_concat (s := 0) (n := m) (step := 1)
      dsimp only
      rw [hRange, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hSzM, hGetM⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨by rw [Array.size_set!]; exact hSzM, fun j hj => ?_⟩
      by_cases hEq : j = m
      · subst hEq; rw [Array.getElem!_set!_self _ j _ (hSzM.symm ▸ hj), hGetM j hj]; simp
      · rw [Array.getElem!_set!_ne _ m j _ (Ne.symm hEq), hGetM j hj]
        by_cases hjm : j < m
        · simp [hjm, Nat.lt_succ_of_lt hjm]
        · have hNotSucc : ¬ j < m + 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hjm) (Ne.symm hEq)))
          simp [hjm, hNotSucc]
  obtain ⟨hSzN, hGetN⟩ := hAux n (Nat.le_refl n)
  apply Array.ext
  · rw [hSzN, Array.size_map, hSz]
  · intro j hj1 _
    have hjn : j < n := hSzN ▸ hj1
    rw [← getElem!_pos _ j hj1, hGetN j hjn]
    simp only [hjn, ↓reduceIte]
    rw [Array.getElem_map, ← getElem!_pos syncs j (hSz.symm ▸ hjn)]

private structure SyncBaseInv (pre : Array PreparedEmitTask) (s : Array TaskSyncInfo) : Prop where
  sizeEq : s.size = pre.size
  hasSrc1 : ∀ i < pre.size, s[i]!.hasSrc1Dma = pre[i]!.hasSrc1Dma
  hasSrc2 : ∀ i < pre.size, s[i]!.hasSrc2Dma = pre[i]!.hasSrc2Dma
  noSrc2Ho : ∀ i < pre.size, s[i]!.src2HandoffNe = false

private theorem syncBaseInv_set! {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo}
    {i : Nat} {v : TaskSyncInfo} (hB : SyncBaseInv pre s) (hi : i < pre.size)
    (h1 : v.hasSrc1Dma = s[i]!.hasSrc1Dma) (h2 : v.hasSrc2Dma = s[i]!.hasSrc2Dma)
    (h3 : v.src2HandoffNe = s[i]!.src2HandoffNe) :
    SyncBaseInv pre (s.set! i v) :=
  let hiS : i < s.size := hB.sizeEq ▸ hi
  ⟨by rw [Array.size_set!]; exact hB.sizeEq,
   fun j hj => (array_set!_eq hiS TaskSyncInfo.hasSrc1Dma h1 j).trans (hB.hasSrc1 j hj),
   fun j hj => (array_set!_eq hiS TaskSyncInfo.hasSrc2Dma h2 j).trans (hB.hasSrc2 j hj),
   fun j hj => (array_set!_eq hiS TaskSyncInfo.src2HandoffNe h3 j).trans (hB.noSrc2Ho j hj)⟩

private def syncPhase2Step (pre : Array PreparedEmitTask) (i : Nat)
    (b : VerifiedDramAccess) (s : Array TaskSyncInfo) : Array TaskSyncInfo :=
  if b.resource == .scratch && !b.isWrite then
    match latestScratchWriterBefore pre i b.lo b.hi with
    | some j =>
      let depKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
      let dist := min 15 (i - j - 1)
      if b.port == .src1Dma then
        s.set! i { s[i]! with src1DepKind := depKind, src1DepDist := dist }
      else if b.port == .src2Dma then
        s.set! i { s[i]! with src2DepKind := depKind, src2DepDist := dist }
      else s
    | none => s
  else s

private def syncPhase2Inner (pre : Array PreparedEmitTask) (i : Nat)
    (bs : List VerifiedDramAccess) (syncs : Array TaskSyncInfo) : Array TaskSyncInfo :=
  bs.foldl (fun s b => syncPhase2Step pre i b s) syncs

private structure Phase2InnerRes (pre : Array PreparedEmitTask) (i : Nat)
    (bs : List VerifiedDramAccess) (s res : Array TaskSyncInfo) : Prop where
  base : SyncBaseInv pre res
  neEq : ∀ j, j ≠ i → res[j]! = s[j]!
  pres1 : (s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2
  pres2 : (s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2
  seeded : ∀ b ∈ bs, b.resource = .scratch → b.isWrite = false →
    (latestScratchWriterBefore pre i b.lo b.hi).isSome = true →
    (b.port = .src1Dma → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
    (b.port = .src2Dma → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2)

private theorem syncPhase2Step_spec (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (b : VerifiedDramAccess) (s : Array TaskSyncInfo) (hB : SyncBaseInv pre s) :
    Phase2InnerRes pre i [b] s (syncPhase2Step pre i b s) := by
  unfold syncPhase2Step
  cases hSc : (b.resource == .scratch && !b.isWrite) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' hR hW _ => by cases List.mem_singleton.mp hb'; rw [hR, hW] at hSc; cases hSc⟩
  | true =>
    simp only [↓reduceIte]
    cases hLat : latestScratchWriterBefore pre i b.lo b.hi with
    | none =>
      exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' _ _ hSome => by cases List.mem_singleton.mp hb'; rw [hLat] at hSome; cases hSome⟩
    | some j =>
      dsimp only
      let dk := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
      have hDk12 : dk = 1 ∨ dk = 2 := by dsimp only [dk]; split <;> simp
      cases hP1 : (b.port == .src1Dma) with
      | true =>
        simp only [↓reduceIte]
        have hSelf := Array.getElem!_set!_self s i { s[i]! with src1DepKind := dk, src1DepDist := min 15 (i - j - 1) } (hB.sizeEq ▸ hi)
        exact ⟨syncBaseInv_set! hB hi rfl rfl rfl, fun j hj => Array.getElem!_set!_ne s i j _ (Ne.symm hj),
          fun _ => by rw [hSelf]; exact hDk12, fun h => by rw [hSelf]; exact h,
          fun b' hb' _ _ _ => by cases List.mem_singleton.mp hb'; exact ⟨fun _ => by rw [hSelf]; exact hDk12, fun hp2 => by rw [hp2] at hP1; cases hP1⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hP2 : (b.port == .src2Dma) with
        | true =>
          simp only [↓reduceIte]
          have hSelf := Array.getElem!_set!_self s i { s[i]! with src2DepKind := dk, src2DepDist := min 15 (i - j - 1) } (hB.sizeEq ▸ hi)
          exact ⟨syncBaseInv_set! hB hi rfl rfl rfl, fun j hj => Array.getElem!_set!_ne s i j _ (Ne.symm hj),
            fun h => by rw [hSelf]; exact h, fun _ => by rw [hSelf]; exact hDk12,
            fun b' hb' _ _ _ => by cases List.mem_singleton.mp hb'; exact ⟨(fun hp1 => by rw [hp1] at hP2; cases hP2), fun _ => by rw [hSelf]; exact hDk12⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' _ _ _ => by
            cases List.mem_singleton.mp hb'; exact ⟨(fun hp1 => by rw [hp1] at hP1; cases hP1), (fun hp2 => by rw [hp2] at hP2; cases hP2)⟩⟩

private theorem syncPhase2Inner_spec (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (bs : List VerifiedDramAccess) :
    ∀ (s : Array TaskSyncInfo), SyncBaseInv pre s →
      Phase2InnerRes pre i bs s (syncPhase2Inner pre i bs s) := by
  induction bs with
  | nil => intro s hB; exact ⟨hB, fun _ _ => rfl, id, id, fun _ h => by cases h⟩
  | cons hd tl ih =>
    intro s hB
    have r1 := syncPhase2Step_spec pre i hi hd s hB
    have r2 := ih (syncPhase2Step pre i hd s) r1.base
    refine ⟨r2.base, fun j hj => (r2.neEq j hj).trans (r1.neEq j hj),
      fun h => r2.pres1 (r1.pres1 h), fun h => r2.pres2 (r1.pres2 h), fun b hb hR hW hSome => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hmem
    · have ⟨h1, h2⟩ := r1.seeded b List.mem_cons_self hR hW hSome
      exact ⟨fun hp => r2.pres1 (h1 hp), fun hp => r2.pres2 (h2 hp)⟩
    · exact r2.seeded b hmem hR hW hSome

private theorem syncPhase2_establishes_loopInv (pre : Array PreparedEmitTask) (s1 : Array TaskSyncInfo)
    (hBase1 : SyncBaseInv pre s1) :
    let p2Step := fun i syncs =>
      if pre[i]!.task.engine == .pe then syncPhase2Inner pre i pre[i]!.dramAccesses.toList syncs else syncs
    SyncLoopInv pre ((List.range' 1 (pre.size - 1) 1).foldl (fun syncs i => p2Step i syncs) s1) := by
  intro p2Step
  have hP2List : ∀ (m : Nat), m ≤ pre.size - 1 →
      let res := (List.range' 1 m 1).foldl (fun syncs i => p2Step i syncs) s1
      SyncBaseInv pre res ∧
      ∀ i, 1 ≤ i → i < 1 + m → pre[i]!.task.engine = .pe →
        ∀ k < i, ∀ a ∈ pre[k]!.dramAccesses.toList, ∀ b ∈ pre[i]!.dramAccesses.toList,
          a.resource = .scratch → b.resource = .scratch → a.isWrite = true → b.isWrite = false →
          vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
          (b.port = .src1Dma → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
          (b.port = .src2Dma → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hBase1, fun _ hi1 hiLt => absurd hiLt (Nat.not_lt.mpr hi1)⟩
    | succ r ih =>
      intro hr
      have hRange : List.range' 1 (r + 1) 1 = List.range' 1 r 1 ++ [1 + r] := by
        simpa [Nat.mul_one] using List.range'_concat (s := 1) (n := r) (step := 1)
      dsimp only
      rw [hRange, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hBr, hSeedR⟩ := ih (Nat.le_of_succ_le hr)
      have hIdxLt : 1 + r < pre.size := by
        cases h : pre.size with | zero => simp [h] at hr | succ p => rw [h] at hr; rw [Nat.add_comm 1 r]; exact Nat.lt_succ_of_le hr
      dsimp only [p2Step]
      cases hPe : (pre[1 + r]!.task.engine == .pe) with
      | true =>
        simp only [↓reduceIte]
        have rIn := syncPhase2Inner_spec pre (1 + r) hIdxLt pre[1 + r]!.dramAccesses.toList _ hBr
        refine ⟨rIn.base, fun i hi1 hiLt hiPe k hki a ha b hb hRa hRb hAW hBW hOv => ?_⟩
        by_cases hEq : i = 1 + r
        · subst hEq; exact rIn.seeded b hb hRb hBW (latestScratchWriterBefore_isSome pre (1 + r) k b.lo b.hi hki a ha hRa hAW hOv)
        · rw [rIn.neEq i hEq]; exact hSeedR i hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hiLt) hEq) hiPe k hki a ha b hb hRa hRb hAW hBW hOv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hBr, fun i hi1 hiLt hiPe k hki a ha b hb hRa hRb hAW hBW hOv => ?_⟩
        by_cases hEq : i = 1 + r
        · subst hEq; rw [hiPe] at hPe; cases hPe
        · exact hSeedR i hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hiLt) hEq) hiPe k hki a ha b hb hRa hRb hAW hBW hOv
  obtain ⟨hB2, hSeed2⟩ := hP2List (pre.size - 1) (Nat.le_refl _)
  exact ⟨hB2.sizeEq, hB2.hasSrc1, hB2.hasSrc2, hB2.noSrc2Ho,
    fun i hi hiPe k hki a ha b hb hRa hRb hAW hBW hOv =>
      have hi1 : 1 ≤ i := Nat.lt_of_le_of_lt (Nat.zero_le _) hki
      hSeed2 i hi1 (by rw [Nat.add_sub_cancel' (Nat.le_trans hi1 (Nat.le_of_lt hi))]; exact hi) hiPe k hki a ha b hb hRa hRb hAW hBW hOv⟩

private def syncPhase1Step (pre : Array PreparedEmitTask) (i : Nat) (syncs : Array TaskSyncInfo) :
    Array TaskSyncInfo :=
  match pre[i]!.src1Storage with
  | .l2 _ _ =>
    let isBcastSrc1 : Bool := match pre[i]!.task.tilePlan with
      | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims
      | _ => false
    match pre[i]!.src1L2Producer? with
    | some prod =>
      let prodEng := pre[prod]!.task.engine
      if isBcastSrc1 || pre[prod]!.task.isMultiBatch then
        if prodEng == .ne then syncs.set! i { syncs[i]! with src1WaitNe5 := true }
        else syncs.set! i { syncs[i]! with src1WaitPe22 := true }
      else if prodEng == .ne && latestEngineBefore pre .ne i == some prod then
        syncs.set! i { syncs[i]! with src1HandoffNe := true }
      else if prodEng == .pe && latestEngineBefore pre .pe i == some prod then
        syncs.set! i { syncs[i]! with src1HandoffPe := true }
      else syncs
    | none => syncs
  | _ => syncs

private theorem syncPhase1Step_preserves_baseInv (pre : Array PreparedEmitTask) (i : Nat)
    (hi : i < pre.size) (s : Array TaskSyncInfo) (hB : SyncBaseInv pre s) :
    SyncBaseInv pre (syncPhase1Step pre i s) := by
  unfold syncPhase1Step
  cases pre[i]!.src1Storage with
  | surface _ _ _ _ _ _ | dramScratch _ _ => exact hB
  | l2 _ _ =>
    cases pre[i]!.src1L2Producer? with
    | none => exact hB
    | some prod =>
      dsimp only
      cases ((match pre[i]!.task.tilePlan with
        | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims
        | _ => false) || pre[prod]!.task.isMultiBatch)
      · cases (pre[prod]!.task.engine == .ne && latestEngineBefore pre .ne i == some prod)
        · cases (pre[prod]!.task.engine == .pe && latestEngineBefore pre .pe i == some prod)
          · exact hB
          · exact syncBaseInv_set! hB hi rfl rfl rfl
        · exact syncBaseInv_set! hB hi rfl rfl rfl
      · cases (pre[prod]!.task.engine == .ne) <;> exact syncBaseInv_set! hB hi rfl rfl rfl

private theorem cleanupMap_preserves_loopInv (pre : Array PreparedEmitTask)
    (s : Array TaskSyncInfo) (hInv : SyncLoopInv pre s) :
    SyncLoopInv pre (s.map cleanupRedundantHandoffs) := by
  have hMapGet : ∀ i < pre.size, (s.map cleanupRedundantHandoffs)[i]! = cleanupRedundantHandoffs s[i]! := by
    intro i hi
    have hiS : i < s.size := hInv.sizeEq ▸ hi
    rw [getElem!_pos _ i (by rw [Array.size_map]; exact hiS), Array.getElem_map, ← getElem!_pos s i hiS]
  exact ⟨by rw [Array.size_map]; exact hInv.sizeEq,
    fun i hi => by rw [hMapGet i hi]; exact hInv.hasSrc1 i hi,
    fun i hi => by rw [hMapGet i hi]; exact hInv.hasSrc2 i hi,
    fun i hi => by rw [hMapGet i hi]; simp [cleanupRedundantHandoffs, hInv.noSrc2HandoffNe i hi],
    fun i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv => by
      rw [hMapGet i hi]; exact hInv.peScratchSeeded i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv⟩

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
  have hBase0 : SyncBaseInv pre s0 := by
    refine ⟨by simp [s0, n], ?_, ?_, ?_⟩
    all_goals intro i hi; rw [getElem!_pos s0 i (by simp [s0]; exact hi)]; simp [s0]
  let s1 : Array TaskSyncInfo := (List.range' 1 (n - 1) 1).foldl (fun syncs i => syncPhase1Step pre i syncs) s0
  have hBase1 : SyncBaseInv pre s1 :=
    foldl_inv (SyncBaseInv pre) (syncPhase1Step pre) (List.range' 1 (n - 1) 1) s0 hBase0 fun i hi a hBa => by
      obtain ⟨hi1, hi2⟩ := List.mem_range'_1.mp hi
      have hiLt : i < pre.size := by
        cases h : pre.size with
        | zero => exact absurd hi1 (Nat.not_le.mpr (by simpa [n, h] using hi2))
        | succ m => rw [Nat.add_comm] at hi2; simpa [n, h] using hi2
      exact syncPhase1Step_preserves_baseInv pre i hiLt a hBa
  let s2 : Array TaskSyncInfo := (List.range' 1 (n - 1) 1).foldl
    (fun syncs i => if pre[i]!.task.engine == .pe then syncPhase2Inner pre i pre[i]!.dramAccesses.toList syncs else syncs) s1
  have hInv2 : SyncLoopInv pre s2 := syncPhase2_establishes_loopInv pre s1 hBase1
  let s3 : Array TaskSyncInfo := forIn (m := Id) [:8 * n + 2] s2 fun _ syncs =>
    if syncStateConverged pre donations syncs = true then pure (ForInStep.done syncs)
    else
      let p := syncStep pre donations syncs
      if (!p.2) = true then pure (ForInStep.done p.1)
      else pure (ForInStep.yield p.1)
  have hConv3 : SyncLoopInv pre s3 ∧ syncStateConverged pre donations s3 = true := by
    dsimp only [s3]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
    have hBoundLt : 6 * n - syncProgressMeasure pre s2 < 8 * n + 2 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.lt_succ_of_le (Nat.le_trans (Nat.mul_le_mul_right n (by decide : 6 ≤ 8)) (Nat.le_succ _)))
    exact forIn_id_fixpoint_converges (SyncLoopInv pre) (syncProgressMeasure pre) (6 * n)
      (syncStateConverged pre donations) (syncStep pre donations)
      (fun s _ => syncProgressMeasure_le_6n pre s)
      (fun s hI hNC => syncStep_progress pre donations s hValid hI hNC)
      (8 * n + 2) 0 s2 hInv2 hBoundLt
  have hInv4 := cleanupMap_preserves_loopInv pre s3 hConv3.1
  have hConv4 := cleanupRedundantHandoffs_preserves_syncStateConverged pre donations s3
    hConv3.1.sizeEq hConv3.1.noSrc2HandoffNe hConv3.2
  have hCompEq : computeSynchronization pre donations = s3.map cleanupRedundantHandoffs := by
    rw [← cleanupLoop_eq_map n s3 hConv3.1.sizeEq]
    unfold computeSynchronization
    dsimp only [Id.run, s3, s2, s1, syncPhase1Step, syncPhase2Inner, syncPhase2Step, bind, pure]
    apply congrArg (fun x => forIn (m := Id) [:n] x _)
    apply congrArg (fun x => forIn (m := Id) [:8 * n + 2] x _)
    rw [Std.Legacy.Range.forIn_eq_forIn_range' (r := [1 : n]), range_1_toList]
    apply forIn_id_eq_foldl
    · rw [Std.Legacy.Range.forIn_eq_forIn_range' (r := [1 : n]), range_1_toList]
      apply forIn_id_eq_foldl rfl; intro i syncs
      cases pre[i]!.src1Storage with
      | surface _ _ _ _ _ _ | dramScratch _ _ => rfl
      | l2 _ _ =>
        cases pre[i]!.src1L2Producer? with
        | none => rfl
        | some prod =>
          dsimp only
          have hIte4 : ∀ (c1 c2 c3 c4 : Bool) (a b c d e : Array TaskSyncInfo),
              (if c1 = true then (if c2 = true then ForInStep.yield a else ForInStep.yield b)
               else if c3 = true then ForInStep.yield c
               else if c4 = true then ForInStep.yield d
               else ForInStep.yield e) =
              ForInStep.yield (if c1 = true then (if c2 = true then a else b)
               else if c3 = true then c
               else if c4 = true then d
               else e) := by
            intro c1 c2 c3 c4 a b c d e
            cases c1
            · cases c3
              · cases c4 <;> rfl
              · rfl
            · cases c2 <;> rfl
          cases pre[i]!.task.tilePlan <;> exact hIte4 _ _ _ _ _ _ _ _ _
    · intro i syncs
      cases (pre[i]!.task.engine == .pe) with
      | false => rfl
      | true =>
        apply congrArg ForInStep.yield
        rw [← Array.forIn_toList]
        apply forIn_id_eq_foldl rfl; intro b s
        cases (b.resource == .scratch && !b.isWrite) with
        | false => rfl
        | true =>
          cases latestScratchWriterBefore pre i b.lo b.hi with
          | none => rfl
          | some j =>
            dsimp only
            cases (b.port == .src1Dma) with
            | true => rfl
            | false => cases (b.port == .src2Dma) <;> rfl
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
      intro lo hd _; unfold checkRange
      simp [Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hd.symm)]
    | succ r ih =>
      intro lo hd hF
      have hLt : lo < hi := Nat.lt_of_sub_ne_zero (hd ▸ Nat.succ_ne_zero r)
      unfold checkRange
      simp only [hLt, ↓reduceDIte]
      rw [hF lo (Nat.le_refl lo) hLt]
      exact ih (lo + 1) (by rw [Nat.sub_succ, ← hd]; rfl) (fun i h1 h2 => hF i (Nat.le_of_succ_le h1) h2)
  exact hAux (hi - lo) lo rfl h

private theorem bool_ite_except_ok {c : Bool} {e : Except String Unit}
    (h : c = true → e = .ok ()) : (if c = true then e else .ok ()) = .ok () := by
  cases c with
  | false => rfl
  | true => exact h rfl

private theorem depKind_not_one_or_two_false {dk : Nat} (h : dk = 1 ∨ dk = 2) :
    (!(dk == 1 || dk == 2)) = false := by
  rcases h with rfl | rfl <;> rfl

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
  apply checkRange_eq_ok; intro i hi1 hiSz
  have hiPre : i < pre.size := hFpsSz ▸ hiSz
  apply checkRange_eq_ok; intro k _ hki
  have hkPre : k < pre.size := Nat.lt_trans hki hiPre
  apply ProofHelpers.except_bind_eq_ok
  · -- A. L2 pairwise hazard checks
    apply checkRange_eq_ok; intro ia _ hia
    apply checkRange_eq_ok; intro ib _ hib
    refine bool_ite_except_ok fun hConf => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
    rw [syncStateConverged_s3_s4_l2_ordered pre donations (computeSynchronization pre donations)
      hConv i hiPre k hki ia hia ib hib hConf.1 hConf.2]
    rfl
  · -- B. DRAM pairwise hazard + BAR 3 scratch coherence checks
    apply checkRange_eq_ok; intro ia _ hia
    apply checkRange_eq_ok; intro ib _ hib
    refine bool_ite_except_ok fun hConf => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
    let a := fps[k]!.dramAccesses[ia]!
    let b := fps[i]!.dramAccesses[ib]!
    have hResEq := barResource_beq_eq hConf.1.1
    have hDramK : fps[k]!.dramAccesses = pre[k]!.dramAccesses :=
      congrArg VerifiedTaskFootprint.dramAccesses (buildSyncFootprints_getElem! pre _ k hkPre)
    have hDramI : fps[i]!.dramAccesses = pre[i]!.dramAccesses :=
      congrArg VerifiedTaskFootprint.dramAccesses (buildSyncFootprints_getElem! pre _ i hiPre)
    have haMem : a ∈ pre[k]!.dramAccesses.toList := by
      rw [← hDramK]; dsimp only [a]; rw [getElem!_pos fps[k]!.dramAccesses ia hia]; exact Array.getElem_mem_toList hia
    have hbMem : b ∈ pre[i]!.dramAccesses.toList := by
      rw [← hDramI]; dsimp only [b]; rw [getElem!_pos fps[i]!.dramAccesses ib hib]; exact Array.getElem_mem_toList hib
    have hKern : b.port = .kernel → a.isWrite = true ∧ fps[i]!.extProducerTask.isSome = true := fun hP => by
      obtain ⟨hAW, _, hpEq, _, _⟩ := hValid.kernelProducerValid i hiPre k hki a haMem b hbMem hResEq hConf.1.2 hConf.2 hP
      exact ⟨hAW, by rw [buildSyncFootprints_getElem! pre _ i hiPre]; simp [hpEq]⟩
    have hNeSrc1 : fps[i]!.engine = .ne → b.port = .src1Dma → a.isWrite = true ∧ fps[i]!.sync.hasSrc1Dma = true := by
      intro hEng hP
      have hPreNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre _ i hiPre] at hEng; exact hEng
      obtain ⟨hBW, hHas1⟩ := hValid.neSrc1ReadOnly i hiPre hPreNe b hbMem hP
      exact ⟨hConf.1.2.elim id (fun h2 => by rw [hBW] at h2; cases h2),
        by rw [buildSyncFootprints_getElem! pre _ i hiPre]; exact (hInv.hasSrc1 i hiPre).trans hHas1⟩
    rw [syncStateConverged_s1_s2_dram_ordered pre donations (computeSynchronization pre donations)
      hConv i hiPre k hki ia hia ib hib hResEq hConf.1.2 hConf.2 hKern hNeSrc1]
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bool_ite_except_ok fun hScRaw => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hScRaw
    have hResA := barResource_beq_eq hScRaw.1.1
    have hResB : b.resource = .scratch := hResEq.symm.trans hResA
    have hCk1 : (b.port == .src1Dma && !(fps[i]!.sync.src1DepKind == 1 || fps[i]!.sync.src1DepKind == 2)) = false := by
      cases hP1 : (b.port == .src1Dma) with
      | false => rfl
      | true =>
        have hPort1 := (dramPort_beq_iff _ _).mp hP1
        refine depKind_not_one_or_two_false ?_
        cases hEng : pre[i]!.task.engine with
        | pe =>
          rw [buildSyncFootprints_getElem! pre _ i hiPre]
          exact (hInv.peScratchSeeded i hiPre hEng k hki a haMem b hbMem hResA hResB hScRaw.1.2 hScRaw.2 hConf.2).1 hPort1
        | ne =>
          have hSat := syncStateConverged_dram_at pre donations (computeSynchronization pre donations)
            hConv i hiPre k hki ia hia ib hib hResEq (Or.inl hScRaw.1.2) hConf.2
          dsimp only at hSat; unfold syncDramPairSatisfied at hSat; dsimp only at hSat
          have hFpsEng : fps[i]!.engine = .ne := by rw [buildSyncFootprints_getElem! pre _ i hiPre]; exact hEng
          change (if (b.port == .kernel) = true then _ else _) = true at hSat
          rw [hPort1, hFpsEng, hResB, hScRaw.1.2, hScRaw.2] at hSat
          simp only [show (DramAccessPort.src1Dma == DramAccessPort.kernel) = false from rfl,
            show (Engine.ne == Engine.ne) = true from rfl,
            show (DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
            show (BarResource.scratch == BarResource.scratch) = true from rfl,
            Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.not_false, Bool.and_eq_true, beq_iff_eq] at hSat
          rw [hSat.1]; exact syncDramWantDepKind_one_or_two pre fps[i]! i b
    have hCk2 : (b.port == .src2Dma && !(fps[i]!.sync.src2DepKind == 1 || fps[i]!.sync.src2DepKind == 2)) = false := by
      cases hP2 : (b.port == .src2Dma) with
      | false => rfl
      | true =>
        have hPort2 := (dramPort_beq_iff _ _).mp hP2
        have hPe := hValid.src2OnlyOnPe i hiPre b hbMem hPort2
        refine depKind_not_one_or_two_false ?_
        rw [buildSyncFootprints_getElem! pre _ i hiPre]
        exact (hInv.peScratchSeeded i hiPre hPe k hki a haMem b hbMem hResA hResB hScRaw.1.2 hScRaw.2 hConf.2).2 hPort2
    change (if (b.port == .src1Dma && _) = true then _ else if (b.port == .src2Dma && _) = true then _ else _) = Except.ok ()
    rw [hCk1, hCk2]; rfl

end Vane.Proofs.Sync
