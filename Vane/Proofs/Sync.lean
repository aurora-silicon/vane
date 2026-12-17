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

private theorem engine_beq_eq {a b : Engine} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem engine_beq_self (a : Engine) : (a == a) = true := by cases a <;> rfl

private theorem dramPort_beq_eq {a b : DramAccessPort} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem l2Role_beq_eq {a b : L2AccessRole} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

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
  | surface idx nm =>
    show (idx == idx && nm == nm) = true
    rw [beq_self_eq_true, beq_self_eq_true]; rfl
  | scratch | kernel => rfl

private theorem not_lt_and_lt_eq_false {j i n : Nat} (h1 : j < i) (h2 : i < n) :
    (!(decide (j < i) && decide (i < n))) = false := by
  rw [decide_eq_true h1, decide_eq_true h2]; rfl

private theorem not_lt_and_lt_eq_true {j i n : Nat} (h : ¬ (j < i ∧ i < n)) :
    (!(decide (j < i) && decide (i < n))) = true := by
  by_cases h1 : j < i
  · rw [decide_eq_true h1, decide_eq_false (fun h2 => h ⟨h1, h2⟩)]; rfl
  · rw [decide_eq_false h1]; rfl

private theorem bool_ite_t {α : Sort _} {a b : α} : (if true = true then a else b) = a := rfl
private theorem bool_ite_f {α : Sort _} {a b : α} : (if false = true then a else b) = b := rfl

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
    cases hSz; rw [Array.getElem_push_eq]; exact hCur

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

private theorem vLatestEngArrays_spec_local (fps : Array VerifiedTaskFootprint) :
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

private theorem cleanupFootprints_size (fps : Array VerifiedTaskFootprint) :
    (cleanupFootprints fps).size = fps.size := Array.size_map

private theorem cleanupFootprints_getElem! (fps : Array VerifiedTaskFootprint) (j : Nat)
    (hj : j < fps.size) :
    (cleanupFootprints fps)[j]! = { fps[j]! with sync := cleanupRedundantHandoffs fps[j]!.sync } := by
  rw [getElem!_pos (cleanupFootprints fps) j (by rw [cleanupFootprints_size]; exact hj)]
  simp only [cleanupFootprints, Array.getElem_map]
  rw [← getElem!_pos fps j hj]

private theorem cleanupFootprints_vLatestEngBefore (fps : Array VerifiedTaskFootprint) (eng : Engine) (m : Nat) :
    vLatestEngBefore (cleanupFootprints fps) eng m = vLatestEngBefore fps eng m :=
  vLatestEngBefore_congr (cleanupFootprints fps) fps (cleanupFootprints_size fps)
    (fun r hr => by simp only [cleanupFootprints, Array.getElem_map]) eng m

private theorem cleanupFootprints_vLatestEngArrays (fps : Array VerifiedTaskFootprint) :
    vLatestEngArrays (cleanupFootprints fps) = vLatestEngArrays fps := by
  obtain ⟨h1a, h2a, h3a, h4a⟩ := vLatestEngArrays_spec_local (cleanupFootprints fps)
  obtain ⟨h1b, h2b, h3b, h4b⟩ := vLatestEngArrays_spec_local fps
  have hSz := cleanupFootprints_size fps
  have mkExt : ∀ {a b : Array (Option Nat)} (eng : Engine),
      a.size = (cleanupFootprints fps).size → b.size = fps.size →
      (∀ i < (cleanupFootprints fps).size, a[i]! = vLatestEngBefore (cleanupFootprints fps) eng i) →
      (∀ i < fps.size, b[i]! = vLatestEngBefore fps eng i) → a = b := fun eng ha hb hga hgb =>
    Array.ext (ha.trans (hSz.trans hb.symm)) fun i hi1 hi2 => by
      rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
          hga i (ha ▸ hi1), hgb i (hb ▸ hi2), cleanupFootprints_vLatestEngBefore]
  exact Prod.ext (mkExt .ne h1a h1b h3a h3b) (mkExt .pe h2a h2b h4a h4b)

private theorem cleanupFootprints_vSrcWait5 (fps : Array VerifiedTaskFootprint)
    (p : Nat → Bool) (w5 : TaskSyncInfo → Bool)
    (hw5 : ∀ s, w5 (cleanupRedundantHandoffs s) = w5 s)
    (k i : Nat) (hki : k < i) (hi : i < fps.size) :
    (w5 (cleanupFootprints fps)[i]!.sync &&
      ((cleanupFootprints fps)[k]!.engine == .ne ||
       anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne && p j) i)) =
    (w5 fps[i]!.sync &&
      (fps[k]!.engine == .ne || anyLt (fun j => fps[j]!.engine == .ne && p j) i)) := by
  rw [cleanupFootprints_getElem! fps i hi, cleanupFootprints_getElem! fps k (Nat.lt_trans hki hi),
      anyLt_congr _ _ i (fun j hj => by rw [cleanupFootprints_getElem! fps j (Nat.lt_trans hj hi)]), hw5]

private theorem cleanupFootprints_vSrc2Kind (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (k i : Nat) (hi : i < fps.size) :
    vSrc2Kind (cleanupFootprints fps) hbEq k i = vSrc2Kind fps hbEq k i := by
  unfold vSrc2Kind; dsimp only
  rw [cleanupFootprints_getElem! fps i hi,
      cleanupFootprints_getElem! fps (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]; rfl

private theorem cleanupFootprints_syncDramPairSatisfied (pre : Array PreparedEmitTask)
    (fps : Array VerifiedTaskFootprint) (hbTbl : Array (Array Bool)) (latestPe : Option Nat)
    (k i : Nat) (hki : k < i) (hi : i < fps.size) (a b : VerifiedDramAccess) :
    syncDramPairSatisfied pre (cleanupFootprints fps) hbTbl latestPe k i a b =
    syncDramPairSatisfied pre fps hbTbl latestPe k i a b := by
  unfold syncDramPairSatisfied syncDramWantDepKind vDramRawKind vSrc2Wait22 vSrc2Wait5 vSrc1DramReadsFromWrite
  dsimp only
  rw [cleanupFootprints_vSrc2Kind fps _ k i hi,
      cleanupFootprints_vSrcWait5 fps (fun j => k == j || reachB hbTbl k j) TaskSyncInfo.src2WaitNe5 (fun _ => rfl) k i hki hi,
      cleanupFootprints_getElem! fps i hi,
      cleanupFootprints_getElem! fps (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]; rfl

/-- `cleanupRedundantHandoffs` preserves `stepHB` identically (since `stepHB` does not depend on handoff bits). -/
theorem cleanupFootprints_preserves_stepHB (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHB (cleanupFootprints fps) j i = stepHB fps j i := by
  unfold stepHB; rw [cleanupFootprints_size]
  by_cases hlt : j < i ∧ i < fps.size
  · rw [not_lt_and_lt_eq_false hlt.1 hlt.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cleanupFootprints_getElem! fps j (Nat.lt_trans hlt.1 hlt.2),
        cleanupFootprints_getElem! fps i hlt.2, cleanupFootprints_vLatestEngBefore]; rfl
  · rw [not_lt_and_lt_eq_true hlt]; rfl

/-- `cleanupRedundantHandoffs` preserves `stepHBL` identically. -/
theorem cleanupFootprints_preserves_stepHBL (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHBL (cleanupFootprints fps) j i = stepHBL fps j i := by
  unfold stepHBL; rw [cleanupFootprints_size, cleanupFootprints_preserves_stepHB]
  by_cases hlt : j < i ∧ i < fps.size
  · rw [not_lt_and_lt_eq_false hlt.1 hlt.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cleanupFootprints_getElem! fps i hlt.2, cleanupFootprints_vLatestEngBefore]
  · rw [not_lt_and_lt_eq_true hlt]; rfl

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
    buildHBReachTables (cleanupFootprints fps) = buildHBReachTables fps := by
  unfold buildHBReachTables
  rw [cleanupFootprints_vLatestEngArrays, cleanupFootprints_size]
  dsimp only
  let hbMatOf := fun (a : Array VerifiedTaskFootprint) =>
    Array.ofFn (n := fps.size) fun iFin =>
      let ti := a[iFin.val]!
      let latestPe := (vLatestEngArrays fps).2[iFin.val]!
      Array.ofFn (n := iFin.val) fun jFin =>
        let tj := a[jFin.val]!
        (tj.engine == .ne && ti.sync.src1WaitNe5) ||
        (tj.engine == .pe && latestPe == some jFin.val && ti.sync.src1WaitPe22)
  have hHbMat : hbMatOf (cleanupFootprints fps) = hbMatOf fps :=
    array_ofFn_congr fun iFin => array_ofFn_congr fun jFin => by
      dsimp only
      rw [cleanupFootprints_getElem! fps jFin.val (Nat.lt_trans jFin.isLt iFin.isLt),
          cleanupFootprints_getElem! fps iFin.val iFin.isLt]; rfl
  dsimp only [hbMatOf] at hHbMat
  rw [hHbMat]
  apply congrArg (Prod.mk _)
  apply congrArg (fun hblMat =>
    reachTableAux (fun j i => if j < i && i < fps.size then hblMat[i]![j]! else false) fps.size fps.size)
  exact array_ofFn_congr fun iFin => array_ofFn_congr fun jFin => by
    rw [cleanupFootprints_getElem! fps iFin.val iFin.isLt]

-- ============================================================================
-- 3C. Real `syncStateConverged` → S1–S5 & Donation Soundness (Zero Shadow Structs)
-- ============================================================================

/-- `syncAllLt p n = true` iff `p i = true` for every `i < n`. -/
theorem syncAllLt_iff (p : Nat → Bool) (n : Nat) :
    syncAllLt p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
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
  cases (ti.engine == .ne && ti.isNeCompute)
  · cases (b.resource == .scratch)
    · exact Or.inr rfl
    · cases (ti.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi)
      · exact Or.inr rfl
      · exact Or.inl rfl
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
  cases hK : (b.port == .kernel) with
  | true =>
    rw [bool_ite_t]; rw [hK, bool_ite_t] at hSat
    obtain ⟨hAW, hExtSome⟩ := hKern (dramPort_beq_eq hK)
    rw [hAW, Bool.true_and]
    cases hExt : fps[i]!.extProducerTask with
    | none => rw [hExt] at hExtSome; cases hExtSome
    | some _ => rw [hExt] at hSat; exact hSat
  | false =>
    rw [bool_ite_f]; rw [hK, bool_ite_f] at hSat
    cases hNeComp : (fps[i]!.engine == .ne && fps[i]!.isNeCompute && b.port == .src1Dma) with
    | true =>
      rw [bool_ite_t]; rw [hNeComp, bool_ite_t] at hSat
      have hNC := (Bool.and_eq_true _ _).mp hNeComp
      have hNC1 := (Bool.and_eq_true _ _).mp hNC.1
      obtain ⟨hAW, hDma⟩ := hNeSrc1 (engine_beq_eq hNC1.1) (dramPort_beq_eq hNC.2)
      unfold vNeComputeSrc1Barrier; dsimp only
      rw [hAW, hNC1.1, hNC1.2, hDma]
      simpa only [Bool.true_and] using hSat
    | false =>
      rw [bool_ite_f]; rw [hNeComp, bool_ite_f] at hSat
      cases hNeS1 : (fps[i]!.engine == .ne && b.port == .src1Dma) with
      | true =>
        rw [bool_ite_t]; rw [hNeS1, bool_ite_t] at hSat
        have hNS := (Bool.and_eq_true _ _).mp hNeS1
        have hNotComp : (fps[i]!.engine == .ne && fps[i]!.isNeCompute) = false := by
          cases hC : fps[i]!.isNeCompute with
          | false => rw [Bool.and_false]
          | true => rw [hNS.1, hC, hNS.2] at hNeComp; cases hNeComp
        obtain ⟨hAW, hDma⟩ := hNeSrc1 (engine_beq_eq hNS.1) (dramPort_beq_eq hNS.2)
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSat
        rw [hAW, Bool.true_and, Bool.or_eq_true]
        rcases hSat.2 with hHb | ⟨⟨⟨hDkEq, hDist0⟩, hRaw⟩, hHbEq⟩
        · exact Or.inl hHb
        · right
          have hDk12 : (fps[i]!.sync.src1DepKind == 1 || fps[i]!.sync.src1DepKind == 2) = true := by
            rw [hDkEq]; rcases syncDramWantDepKind_one_or_two pre fps[i]! i b with h1 | h1 <;> (rw [h1]; rfl)
          unfold vDramRawKind; dsimp only; rw [hNotComp, hDma, hDk12, hDist0, hRaw]
          simp only [Bool.not_false, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.or_eq_true, beq_iff_eq]; exact hHbEq
      | false =>
        rw [bool_ite_f]; rw [hNeS1, bool_ite_f] at hSat
        cases hPeS2 : (fps[i]!.engine == .pe && b.port == .src2Dma) with
        | true => rw [bool_ite_t]; rw [hPeS2, bool_ite_t] at hSat; exact hSat
        | false =>
          rw [bool_ite_f]; rw [hPeS2, bool_ite_f] at hSat
          cases hNeNonRes : (fps[i]!.engine == .ne && fps[i]!.isNeCompute && fps[i]!.sync.hasSrc1Dma && b.port != .resDma) with
          | true =>
            rw [bool_ite_t]; rw [hNeNonRes, bool_ite_t] at hSat
            have hNN := (Bool.and_eq_true _ _).mp hNeNonRes
            have hNN1 := (Bool.and_eq_true _ _).mp hNN.1
            have hNN2 := (Bool.and_eq_true _ _).mp hNN1.1
            unfold vNeComputeSrc1Barrier; dsimp only
            rw [hNN2.1, hNN2.2, hNN1.2]
            simpa only [Bool.true_and] using hSat
          | false =>
            rw [bool_ite_f]; rw [hNeNonRes, bool_ite_f] at hSat
            exact hSat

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
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := Array.size_ofFn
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
              (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite) = true :=
    (Bool.or_eq_true _ _).mpr hW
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
    show (DramAccessPort.resDma != DramAccessPort.resDma) = false from rfl,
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
              (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite) = true :=
    (Bool.or_eq_true _ _).mpr hW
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
    show (L2AccessRole.resL2 != L2AccessRole.resL2) = false from rfl,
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
  rw [getElem!_pos donations di hdi, show (buildSyncFootprints pre syncs).size = pre.size from Array.size_ofFn] at hDons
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
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := Array.size_ofFn
  exact ⟨hDon, (Vane.Proofs.buildHBReachTables_hb_iff (buildSyncFootprints pre syncs) k i (hSz ▸ hi)).mp hDon⟩

-- ============================================================================
-- 3D. S5 BAR 3 Coverage, No Uninitialized Reads, liveL2Mask & Monotone Progress
-- ============================================================================

private theorem sweepCover_ge_init (ivs : List (Nat × Nat)) (cur : Nat) :
    cur ≤ sweepCover ivs cur := by
  induction ivs generalizing cur with
  | nil => exact Nat.le_refl _
  | cons iv rest ih =>
    unfold sweepCover
    by_cases hle : iv.1 ≤ cur
    · rw [ite_eq_left hle]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    · rw [ite_eq_right hle]; exact Nat.le_refl _

private theorem insertInterval_sorted (y : Nat × Nat) (xs : List (Nat × Nat))
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertInterval y xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons hd tl ih =>
    obtain ⟨hHd, hTl⟩ := List.pairwise_cons.mp hs
    unfold insertInterval
    by_cases hle : y.1 ≤ hd.1
    · rw [ite_eq_left hle]
      exact List.Pairwise.cons (fun z hz =>
        (List.mem_cons.mp hz).elim (· ▸ hle) (fun hmem => Nat.le_trans hle (hHd z hmem))) hs
    · rw [ite_eq_right hle]
      exact List.Pairwise.cons (fun z hz =>
        ((mem_insertInterval y z tl).mp hz).elim (· ▸ Nat.le_of_lt (Nat.lt_of_not_ge hle)) (hHd z)) (ih hTl)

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
    obtain ⟨hHd, hRest⟩ := List.pairwise_cons.mp hs
    unfold sweepCover
    rcases List.mem_cons.mp hMem with rfl | htl
    · rw [ite_eq_left hLo]
      exact Nat.le_trans (Nat.le_max_right _ _) (sweepCover_ge_init rest _)
    · have hivLe : iv.1 ≤ cur := Nat.le_trans (hHd (wLo, wHi) htl) hLo
      rw [ite_eq_left hivLe]
      exact ih hRest (max cur iv.2) htl (Nat.le_trans hLo (Nat.le_max_left _ _))

/-- S5 BAR 3 dense coverage soundness: if ANY prior dense scratch write `[wLo, wHi)` covers
    the read interval `[lo, hi)` (`wLo ≤ lo ∧ hi ≤ wHi`), then `Vane.Verify.intervalsCover`
    returns `true`! -/
theorem dense_writer_covers_scratch_read (ivs : List (Nat × Nat)) (wLo wHi lo hi : Nat)
    (hMem : (wLo, wHi) ∈ ivs) (hLo : wLo ≤ lo) (hHi : hi ≤ wHi) :
    intervalsCover ivs lo hi = true := by
  unfold intervalsCover
  by_cases hle : hi ≤ lo
  · rw [ite_eq_left hle]
  · rw [ite_eq_right hle, decide_eq_true_eq]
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
    | nil => intro init b _; exact (Bool.or_false _).symm
    | cons r rest ih =>
      intro init b hb
      simp only [List.foldl_cons, List.any_cons]
      rw [ih (init ||| l2BlockMask r.base r.hi) b hb, UInt32.toBitVec_or, BitVec.getElem_or, Bool.or_assoc]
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

private theorem bool_ite_1_0_le_1 (b : Bool) : (if b = true then 1 else 0) ≤ 1 := by
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

/-- Every `TaskSyncInfo` has at most 4 whole-task wait bits. -/
theorem syncWaitMeasure_le_4 (s : TaskSyncInfo) : syncWaitMeasure s ≤ 4 :=
  Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (bool_ite_1_0_le_1 _) (bool_ite_1_0_le_1 _)) (bool_ite_1_0_le_1 _))
    (bool_ite_1_0_le_1 _)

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
    exact syncSetWait_of_flag s _ s.src1WaitNe5 (fun _ => ⟨fun _ => rfl, id, id, id, rfl, rfl, rfl⟩) (fun h => by
      simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      rw [Nat.add_comm 1, Nat.add_right_comm _ 1, Nat.add_right_comm _ 1])
  | pe =>
    exact syncSetWait_of_flag s _ s.src1WaitPe22 (fun _ => ⟨id, fun _ => rfl, id, id, rfl, rfl, rfl⟩) (fun h => by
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
    exact syncSetWait_of_flag s _ s.src2WaitNe5 (fun _ => ⟨id, id, fun _ => rfl, id, rfl, rfl, rfl⟩) (fun h => by
      simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]; rw [Nat.add_right_comm _ 1])
  | pe =>
    exact syncSetWait_of_flag s _ s.src2WaitPe22 (fun _ => ⟨id, id, id, fun _ => rfl, rfl, rfl, rfl⟩) (fun h => by
      simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero])

/-- Total whole-task wait-bit measure across an `n`-task `syncs` array is bounded by `4 * n`. -/
theorem syncs_totalWaitMeasure_le_4n (syncs : Array TaskSyncInfo) :
    syncs.toList.foldl (fun acc s => acc + syncWaitMeasure s) 0 ≤ 4 * syncs.size := by
  have hList : ∀ (l : List TaskSyncInfo) (init : Nat),
      l.foldl (fun acc s => acc + syncWaitMeasure s) init ≤ init + 4 * l.length := by
    intro l
    induction l with
    | nil => intro init; exact Nat.le_refl _
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      exact Nat.le_trans (ih _) (by rw [← Nat.add_assoc, Nat.add_right_comm init _ 4]; exact Nat.add_le_add_right (Nat.add_le_add_left (syncWaitMeasure_le_4 hd) init) _)
  simpa only [Nat.zero_add, Array.length_toList] using hList syncs.toList 0

-- ============================================================================
-- 3E. Sync-Pass Completeness (`computeSynchronization` Convergence & S5 Corollary)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Range, `buildSyncFootprints`, and generic `Id` `forIn` / `List.foldl` lemmas
-- ----------------------------------------------------------------------------

private theorem range_0_toList (n : Nat) : List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]

private theorem buildSyncFootprints_size (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) :
    (buildSyncFootprints pre syncs).size = pre.size := Array.size_ofFn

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

private theorem forIn_range_id_eq_foldl {β : Type} {start stop : Nat} {s1 s2 : β}
    {f : Nat → β → Id (ForInStep β)} {g : Nat → β → β}
    (hs : s1 = s2) (hf : ∀ i s, (f i s : ForInStep β) = ForInStep.yield (g i s)) :
    forIn (m := Id) [start:stop] s1 f = (List.range' start (stop - start) 1).foldl (fun s i => g i s) s2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  exact forIn_id_eq_foldl hs hf

private theorem forIn_range0_id_eq_foldl {β : Type} {stop : Nat} {s1 s2 : β}
    {f : Nat → β → Id (ForInStep β)} {g : Nat → β → β}
    (hs : s1 = s2) (hf : ∀ i s, (f i s : ForInStep β) = ForInStep.yield (g i s)) :
    forIn (m := Id) [:stop] s1 f = (List.range' 0 stop 1).foldl (fun s i => g i s) s2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
  exact forIn_id_eq_foldl hs hf

private theorem forIn_array_id_eq_foldl {α β : Type} {arr : Array α} {s1 s2 : β}
    {f : α → β → Id (ForInStep β)} {g : α → β → β}
    (hs : s1 = s2) (hf : ∀ x s, (f x s : ForInStep β) = ForInStep.yield (g x s)) :
    forIn (m := Id) arr s1 f = arr.toList.foldl (fun s x => g x s) s2 := by
  rw [← Array.forIn_toList]
  exact forIn_id_eq_foldl hs hf

private theorem foldl_inv {α β : Type} (P : β → Prop) (g : α → β → β) (xs : List α) :
    ∀ init, P init → (∀ x ∈ xs, ∀ s, P s → P (g x s)) → P (xs.foldl (fun s x => g x s) init) := by
  induction xs with
  | nil => intro init hInit _; exact hInit
  | cons x xs ih =>
    intro init hInit hStep
    exact ih (g x init) (hStep x List.mem_cons_self init hInit) (fun y hy => hStep y (List.mem_cons_of_mem _ hy))

private theorem mem_range'_1_sub_1_lt {n i : Nat} (hi : i ∈ List.range' 1 (n - 1) 1) :
    1 ≤ i ∧ i < n := by
  obtain ⟨hi1, hi2⟩ := List.mem_range'_1.mp hi
  refine ⟨hi1, ?_⟩
  cases h : n with
  | zero => rw [h] at hi2; exact absurd hi1 (Nat.not_le.mpr hi2)
  | succ m => rw [h, Nat.add_sub_cancel, Nat.add_comm] at hi2; exact hi2

private theorem foldl_range'_succ_snoc {β : Type} (s m : Nat) (f : β → Nat → β) (init : β) :
    (List.range' s (m + 1) 1).foldl f init = f ((List.range' s m 1).foldl f init) (s + m) := by
  rw [show List.range' s (m + 1) 1 = List.range' s m 1 ++ [s + m] by
    simpa only [Nat.one_mul] using List.range'_concat (s := s) (n := m) (step := 1),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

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
      have hNotCh : (!(step s).2) = false := by rw [hCh]; rfl
      dsimp only [bind, pure]
      simp only [hNotCh, Bool.false_eq_true, ↓reduceIte]
      exact ih (start + 1) (step s).1 hPs'
        (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hInc (hBound _ hPs')) hInc)
          (Nat.le_of_lt_succ hlt))

-- ----------------------------------------------------------------------------
-- `SyncPreValid`, `SyncLoopInv`, `SyncStepMono`, and `syncProgressMeasure`
-- ----------------------------------------------------------------------------

/-- Target `src1DepKind` (`1` for NE compute or multi-batch scratch coherence, else `2`) on a task `i` DRAM read `b`,
    determined purely from `pre` (matching `syncDramWantDepKind`). -/
def preDramWantDepKind (pre : Array PreparedEmitTask) (i : Nat) (b : VerifiedDramAccess) : Nat :=
  if pre[i]!.task.engine == .ne && pre[i]!.task.isNeCompute then 1
  else if b.resource == .scratch then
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
    `1` for NE compute tasks, else the `preDramWantDepKind` of the first `.src1Dma` access of `pre[i]!`, or `0` if none. -/
def taskWantDepKind (pre : Array PreparedEmitTask) (i : Nat) : Nat :=
  if pre[i]!.task.engine == .ne && pre[i]!.task.isNeCompute then 1
  else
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
  · cases (s.src1DepDist == 0)
    · exact Nat.le_succ 1
    · exact Nat.le_refl 2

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
  unfold taskWantDepKind preDramWantDepKind
  cases hComp : (pre[i]!.task.engine == .ne && pre[i]!.task.isNeCompute) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hFind : pre[i]!.dramAccesses.find? (fun x => x.port == .src1Dma) with
    | none =>
      have hL : pre[i]!.dramAccesses.toList.find? (fun x => x.port == .src1Dma) = none := by
        rw [Array.find?_toList]; exact hFind
      have hAll := List.find?_eq_none.mp hL b hbMem
      rw [hbPort] at hAll
      exact absurd (rfl : (DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true) (by exact hAll)
    | some b0 =>
      have hL : pre[i]!.dramAccesses.toList.find? (fun x => x.port == .src1Dma) = some b0 := by
        rw [Array.find?_toList]; exact hFind
      have hb0Port : b0.port = .src1Dma :=
        dramPort_beq_eq (List.find?_some (p := fun x : VerifiedDramAccess => x.port == .src1Dma) hL)
      have hEq := hValid.neSrc1WantDepKindConsistent i hi hNe b b0 hbMem (List.mem_of_find?_eq_some hL) hbPort hb0Port
      unfold preDramWantDepKind at hEq
      simpa only [hComp, Bool.false_eq_true, ↓reduceIte] using hEq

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

/-- Structured result for a single `(syncs, changed)` monotone transition step. -/
private def MonoStepRes (pre : Array PreparedEmitTask)
    (s : Array TaskSyncInfo) (ch : Bool) (res : Array TaskSyncInfo × Bool) : Prop :=
  SyncLoopInv pre res.1 ∧
  SyncStepMono pre s res.1 ∧
  syncProgressMeasure pre s ≤ syncProgressMeasure pre res.1 ∧
  (ch = true → res.2 = true) ∧
  (ch = false → res.2 = true → syncProgressMeasure pre s + 1 ≤ syncProgressMeasure pre res.1) ∧
  (ch = false → res.2 = false → res.1 = s)

/-- Specification for a `(syncs, changed)` transition preserving `SyncLoopInv`, monotone in
    `SyncStepMono` and `syncProgressMeasure`, strictly increasing on `false → true`, and identity otherwise. -/
private def MonoStep (pre : Array PreparedEmitTask) (g : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool) : Prop :=
  ∀ s ch, SyncLoopInv pre s → MonoStepRes pre s ch (g (s, ch))

private theorem monoStepRes_refl {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo} {ch : Bool}
    (hInv : SyncLoopInv pre s) : MonoStepRes pre s ch (s, ch) :=
  ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id, (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩

private theorem monoStep_id (pre : Array PreparedEmitTask) : MonoStep pre id :=
  fun _ _ hInv => monoStepRes_refl hInv

private theorem monoStep_if_id {pre : Array PreparedEmitTask} (c : Bool)
    {g : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool} (h : c = true → MonoStep pre g) :
    MonoStep pre (fun st => if c = true then g st else st) := by
  cases c with | true => exact h rfl | false => exact monoStep_id pre

private theorem monoStep_ite {pre : Array PreparedEmitTask} (c : Bool)
    {g1 g2 : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool}
    (h1 : c = true → MonoStep pre g1) (h2 : c = false → MonoStep pre g2) :
    MonoStep pre (fun st => if c = true then g1 st else g2 st) := by
  cases c with | true => exact h1 rfl | false => exact h2 rfl

/-- Specification for a `SyncStepState` transition preserving `SyncLoopInv`, monotone in
    `SyncStepMono` and `syncProgressMeasure`, strictly increasing on `false → true`, and
    leaving the entire `SyncStepState` (including `fps`/`hbTbl`/`hblTbl`) untouched when
    `changed` remains `false`. -/
private def MonoStepSt (pre : Array PreparedEmitTask) (g : SyncStepState → SyncStepState) : Prop :=
  ∀ st, SyncLoopInv pre st.syncs →
    MonoStepRes pre st.syncs st.changed ((g st).syncs, (g st).changed) ∧
    (st.changed = false → (g st).changed = false → g st = st)

private theorem monoStepSt_id (pre : Array PreparedEmitTask) : MonoStepSt pre id :=
  fun _ hInv => ⟨monoStepRes_refl hInv, fun _ _ => rfl⟩

private theorem monoStepSt_if_id {pre : Array PreparedEmitTask} (c : Bool)
    {g : SyncStepState → SyncStepState} (h : c = true → MonoStepSt pre g) :
    MonoStepSt pre (fun st => if c = true then g st else st) := by
  cases c with | true => exact h rfl | false => exact monoStepSt_id pre

private theorem monoStepSt_ite {pre : Array PreparedEmitTask} (c : Bool)
    {g1 g2 : SyncStepState → SyncStepState}
    (h1 : c = true → MonoStepSt pre g1) (h2 : c = false → MonoStepSt pre g2) :
    MonoStepSt pre (fun st => if c = true then g1 st else g2 st) := by
  cases c with | true => exact h1 rfl | false => exact h2 rfl

private theorem monoStepSt_ite_st {pre : Array PreparedEmitTask}
    (c : SyncStepState → Bool) {g1 g2 : SyncStepState → SyncStepState}
    (h1 : MonoStepSt pre g1) (h2 : MonoStepSt pre g2) :
    MonoStepSt pre (fun st => if c st = true then g1 st else g2 st) := fun st hInv => by
  cases h : c st with
  | true => simp only [h, ↓reduceIte]; exact h1 st hInv
  | false => simp only [h, Bool.false_eq_true, ↓reduceIte]; exact h2 st hInv

private theorem monoStepSt_if_st_id {pre : Array PreparedEmitTask}
    (c : SyncStepState → Bool) {g : SyncStepState → SyncStepState}
    (h : MonoStepSt pre g) :
    MonoStepSt pre (fun st => if c st = true then g st else st) :=
  monoStepSt_ite_st c h (monoStepSt_id pre)

private theorem syncMonoSt_comp {pre : Array PreparedEmitTask}
    {g1 g2 : SyncStepState → SyncStepState}
    (h1 : MonoStepSt pre g1) (h2 : MonoStepSt pre g2) : MonoStepSt pre (fun st => g2 (g1 st)) := by
  intro st hInv
  obtain ⟨r1, hEq1⟩ := h1 st hInv
  obtain ⟨r2, hEq2⟩ := h2 (g1 st) r1.1
  refine ⟨⟨r2.1, r1.2.1.trans r2.2.1, Nat.le_trans r1.2.2.1 r2.2.2.1,
    fun hT => r2.2.2.2.1 (r1.2.2.2.1 hT), ?_, ?_⟩, ?_⟩
  · intro hF hT2
    cases hC1 : (g1 st).changed with
    | true => exact Nat.le_trans (r1.2.2.2.2.1 hF hC1) r2.2.2.1
    | false => exact Nat.le_trans (Nat.add_le_add_right r1.2.2.1 1) (r2.2.2.2.2.1 hC1 hT2)
  · intro hF hF2
    cases hC1 : (g1 st).changed with
    | true => have hT := r2.2.2.2.1 hC1; rw [hF2] at hT; cases hT
    | false => exact (r2.2.2.2.2.2 hC1 hF2).trans (r1.2.2.2.2.2 hF hC1)
  · intro hF hF2
    cases hC1 : (g1 st).changed with
    | true => have hT := r2.2.2.2.1 hC1; rw [hF2] at hT; cases hT
    | false => exact (hEq2 hC1 hF2).trans (hEq1 hF hC1)

private theorem monoStepSt_comp_false_imp {pre : Array PreparedEmitTask}
    {g1 g2 : SyncStepState → SyncStepState}
    (h1 : MonoStepSt pre g1) (h2 : MonoStepSt pre g2) {st : SyncStepState}
    (hInv : SyncLoopInv pre st.syncs) (hStF : st.changed = false)
    (hFalse : (g2 (g1 st)).changed = false) :
    (g1 st).changed = false ∧ (g2 st).changed = false := by
  obtain ⟨r1, hEq1⟩ := h1 st hInv
  obtain ⟨r2, _⟩ := h2 (g1 st) r1.1
  cases hC1 : (g1 st).changed with
  | true => have hT := r2.2.2.2.1 hC1; rw [hFalse] at hT; cases hT
  | false => rw [hEq1 hStF hC1] at hFalse; exact ⟨rfl, hFalse⟩

private theorem foldl_syncMonoSt {α : Type} (pre : Array PreparedEmitTask)
    (g : α → SyncStepState → SyncStepState) (xs : List α)
    (hAll : ∀ x ∈ xs, MonoStepSt pre (g x)) :
    MonoStepSt pre (fun st => xs.foldl (fun s x => g x s) st) ∧
    (∀ st, SyncLoopInv pre st.syncs → st.changed = false →
      (xs.foldl (fun s x => g x s) st).changed = false →
      ∀ x ∈ xs, (g x st).changed = false) := by
  induction xs with
  | nil => exact ⟨monoStepSt_id pre, fun _ _ _ _ _ hx => by cases hx⟩
  | cons x rest ih =>
    have hx := hAll x List.mem_cons_self
    obtain ⟨ihMono, ihWit⟩ := ih fun y hy => hAll y (List.mem_cons_of_mem _ hy)
    refine ⟨syncMonoSt_comp hx ihMono, fun st hInv hStF hFalse y hy => ?_⟩
    obtain ⟨hC1, hC2⟩ := monoStepSt_comp_false_imp hx ihMono hInv hStF hFalse
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact hC1
    · exact ihWit st hInv hStF hC2 y hrest

private theorem foldl2_syncMonoSt {α₁ α₂ : Type} (pre : Array PreparedEmitTask)
    (xs : List α₁) (ys : List α₂)
    (g : α₁ → α₂ → SyncStepState → SyncStepState)
    (hAll : ∀ a ∈ xs, ∀ b ∈ ys, MonoStepSt pre (g a b)) :
    let gOuter := fun st => xs.foldl (fun s a => ys.foldl (fun s' b => g a b s') s) st
    MonoStepSt pre gOuter ∧
    (∀ st, SyncLoopInv pre st.syncs → st.changed = false → (gOuter st).changed = false →
      ∀ a ∈ xs, ∀ b ∈ ys, (g a b st).changed = false) := by
  have hIn := fun a ha => foldl_syncMonoSt pre (g a) ys (hAll a ha)
  have hOut := foldl_syncMonoSt pre (fun a st => ys.foldl (fun s' b => g a b s') st) xs (fun a ha => (hIn a ha).1)
  exact ⟨hOut.1, fun st hs hStF hF a ha b hb => (hIn a ha).2 st hs hStF (hOut.2 st hs hStF hF a ha) b hb⟩

private theorem syncMono_comp {pre : Array PreparedEmitTask}
    {g1 g2 : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool}
    (h1 : MonoStep pre g1) (h2 : MonoStep pre g2) : MonoStep pre (fun st => g2 (g1 st)) := by
  intro s ch hInv
  have r1 := h1 s ch hInv
  rcases hG1 : g1 (s, ch) with ⟨s1, ch1⟩; rw [hG1] at r1
  have r2 := h2 s1 ch1 r1.1
  dsimp only; rw [hG1]
  refine ⟨r2.1, r1.2.1.trans r2.2.1, Nat.le_trans r1.2.2.1 r2.2.2.1,
    fun hT => r2.2.2.2.1 (r1.2.2.2.1 hT), ?_, ?_⟩
  · intro hF hT2
    cases ch1 with
    | true => exact Nat.le_trans (r1.2.2.2.2.1 hF rfl) r2.2.2.1
    | false => exact Nat.le_trans (Nat.add_le_add_right r1.2.2.1 1) (r2.2.2.2.2.1 rfl hT2)
  · intro hF hF2
    cases ch1 with
    | true => have hT := r2.2.2.2.1 rfl; rw [hF2] at hT; cases hT
    | false => exact (r2.2.2.2.2.2 rfl hF2).trans (r1.2.2.2.2.2 hF rfl)

private theorem monoStep_comp_false_imp {pre : Array PreparedEmitTask}
    {g1 g2 : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool}
    (h1 : MonoStep pre g1) (h2 : MonoStep pre g2) {s : Array TaskSyncInfo} (hInv : SyncLoopInv pre s)
    (hFalse : (g2 (g1 (s, false))).2 = false) :
    (g1 (s, false)).2 = false ∧ (g2 (s, false)).2 = false := by
  have r1 := h1 s false hInv
  rcases hG1 : g1 (s, false) with ⟨s1, ch1⟩; rw [hG1] at r1 hFalse
  have r2 := h2 s1 ch1 r1.1
  cases ch1 with
  | true => have hT := r2.2.2.2.1 rfl; rw [hFalse] at hT; cases hT
  | false => cases r1.2.2.2.2.2 rfl rfl; exact ⟨rfl, hFalse⟩

private theorem foldl_syncMono {α : Type} (pre : Array PreparedEmitTask)
    (g : α → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool) (xs : List α)
    (hAll : ∀ x ∈ xs, MonoStep pre (g x)) :
    MonoStep pre (fun st => xs.foldl (fun s x => g x s) st) ∧
    (∀ s, SyncLoopInv pre s → (xs.foldl (fun s x => g x s) (s, false)).2 = false →
      ∀ x ∈ xs, (g x (s, false)).2 = false) := by
  induction xs with
  | nil => exact ⟨monoStep_id pre, fun _ _ _ _ hx => by cases hx⟩
  | cons x rest ih =>
    have hx := hAll x List.mem_cons_self
    obtain ⟨ihMono, ihWit⟩ := ih fun y hy => hAll y (List.mem_cons_of_mem _ hy)
    refine ⟨syncMono_comp hx ihMono, fun s hInv hFalse y hy => ?_⟩
    obtain ⟨hC1, hC2⟩ := monoStep_comp_false_imp hx ihMono hInv hFalse
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact hC1
    · exact ihWit s hInv hC2 y hrest

private theorem foldl2_syncMono {α₁ α₂ : Type} (pre : Array PreparedEmitTask)
    (xs : List α₁) (ys : List α₂)
    (g : α₁ → α₂ → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool)
    (hAll : ∀ a ∈ xs, ∀ b ∈ ys, MonoStep pre (g a b)) :
    let gOuter := fun st => xs.foldl (fun s a => ys.foldl (fun s' b => g a b s') s) st
    MonoStep pre gOuter ∧
    (∀ s, SyncLoopInv pre s → (gOuter (s, false)).2 = false →
      ∀ a ∈ xs, ∀ b ∈ ys, (g a b (s, false)).2 = false) := by
  have hIn := fun a ha => foldl_syncMono pre (g a) ys (hAll a ha)
  have hOut := foldl_syncMono pre (fun a st => ys.foldl (fun s' b => g a b s') st) xs (fun a ha => (hIn a ha).1)
  exact ⟨hOut.1, fun s hs hF a ha b hb => (hIn a ha).2 s hs (hOut.2 s hs hF a ha) b hb⟩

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
    MonoStepRes pre s ch (s.set! idx sNew, true) := by
  have hMeasEq := syncProgressMeasure_set!_eq pre s idx sNew hIdx (hInv.sizeEq ▸ hIdx)
  have hStepInc : syncProgressMeasure pre s + 1 ≤ syncProgressMeasure pre (s.set! idx sNew) := by
    refine Nat.le_of_add_le_add_right (b := syncTaskMeasure pre idx s[idx]!) ?_
    rw [Nat.add_assoc, Nat.add_comm 1 (syncTaskMeasure pre idx s[idx]!), hMeasEq]
    exact Nat.add_le_add_left hInc _
  exact ⟨hMono.preserves_inv hInv, hMono, Nat.le_of_succ_le hStepInc,
    fun _ => rfl, fun _ _ => hStepInc, fun _ hf => by cases hf⟩

private def srcWaitSetter : Bool → TaskSyncInfo → Engine → TaskSyncInfo × Bool
  | false => syncSetSrc1Wait
  | true => syncSetSrc2Wait

private def srcWait5Field : Bool → TaskSyncInfo → Bool
  | false => TaskSyncInfo.src1WaitNe5
  | true => TaskSyncInfo.src2WaitNe5

private def srcWait22Field : Bool → TaskSyncInfo → Bool
  | false => TaskSyncInfo.src1WaitPe22
  | true => TaskSyncInfo.src2WaitPe22

private theorem setSrcWait_monoStep (isSrc2 : Bool) (pre : Array PreparedEmitTask) (idx : Nat)
    (hIdx : idx < pre.size) (eng : Engine) :
    MonoStep pre (fun st =>
      let p := srcWaitSetter isSrc2 st.1[idx]! eng
      if p.2 = true then (st.1.set! idx p.1, true) else st) := by
  intro s ch hInv
  have hIdxSz : idx < s.size := hInv.sizeEq ▸ hIdx
  have hSpec : let p := srcWaitSetter isSrc2 s[idx]! eng
      SyncWaitLe s[idx]! p.1 ∧ p.1.hasSrc2Dma = s[idx]!.hasSrc2Dma ∧
      p.1.src2HandoffNe = s[idx]!.src2HandoffNe ∧ p.1.src2DepKind = s[idx]!.src2DepKind ∧
      (p.2 = true → syncWaitMeasure p.1 = syncWaitMeasure s[idx]! + 1) := by
    cases isSrc2
    · obtain ⟨hLe, hInc, _⟩ := syncSetSrc1Wait_monotone_progress s[idx]! eng
      have hP : (syncSetSrc1Wait s[idx]! eng).1.hasSrc2Dma = s[idx]!.hasSrc2Dma ∧
          (syncSetSrc1Wait s[idx]! eng).1.src2HandoffNe = s[idx]!.src2HandoffNe ∧
          (syncSetSrc1Wait s[idx]! eng).1.src2DepKind = s[idx]!.src2DepKind := by
        cases eng <;> unfold syncSetSrc1Wait <;> dsimp only <;>
          first | (cases s[idx]!.src1WaitNe5 <;> exact ⟨rfl, rfl, rfl⟩) | (cases s[idx]!.src1WaitPe22 <;> exact ⟨rfl, rfl, rfl⟩)
      exact ⟨hLe, hP.1, hP.2.1, hP.2.2, hInc⟩
    · obtain ⟨hLe, hInc, _⟩ := syncSetSrc2Wait_monotone_progress s[idx]! eng
      have hP : (syncSetSrc2Wait s[idx]! eng).1.hasSrc2Dma = s[idx]!.hasSrc2Dma ∧
          (syncSetSrc2Wait s[idx]! eng).1.src2HandoffNe = s[idx]!.src2HandoffNe ∧
          (syncSetSrc2Wait s[idx]! eng).1.src2DepKind = s[idx]!.src2DepKind := by
        cases eng <;> unfold syncSetSrc2Wait <;> dsimp only <;>
          first | (cases s[idx]!.src2WaitNe5 <;> exact ⟨rfl, rfl, rfl⟩) | (cases s[idx]!.src2WaitPe22 <;> exact ⟨rfl, rfl, rfl⟩)
      exact ⟨hLe, hP.1, hP.2.1, hP.2.2, hInc⟩
  obtain ⟨hLe, hS2, hHo2, hDk2, hWInc⟩ := hSpec
  dsimp only
  cases hCh : (srcWaitSetter isSrc2 s[idx]! eng).2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact monoStepRes_refl hInv
  | true =>
    simp only [↓reduceIte]
    have hDepEq : syncDepMeasure (taskWantDepKind pre idx) (srcWaitSetter isSrc2 s[idx]! eng).1 =
        syncDepMeasure (taskWantDepKind pre idx) s[idx]! := by
      unfold syncDepMeasure; rw [← hLe.sameKind1, ← hLe.sameDist1]
    have hMono := syncStepMono_set! (pre := pre) (sNew := (srcWaitSetter isSrc2 s[idx]! eng).1) hIdxSz
      hLe.sameDma1.symm hS2 hHo2 hDk2 (fun _ => hLe.sameKind1.symm)
      hLe.waitNe5 hLe.waitPe22 hLe.src2WaitNe5 hLe.src2WaitPe22 (Nat.le_of_eq hDepEq.symm)
    have hInc : syncTaskMeasure pre idx s[idx]! + 1 ≤ syncTaskMeasure pre idx (srcWaitSetter isSrc2 s[idx]! eng).1 := by
      unfold syncTaskMeasure; rw [hDepEq, hWInc hCh, Nat.add_right_comm]; exact Nat.le_refl _
    exact monoStep_set_true hIdx hInv hMono hInc

private theorem setNeDep_monoStep (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (hNe : pre[i]!.task.engine = .ne) (wantDk dist : Nat) (cond : TaskSyncInfo → Bool)
    (hIncDep : ∀ s : TaskSyncInfo, cond s = true →
      syncDepMeasure (taskWantDepKind pre i) s + 1 ≤
      syncDepMeasure (taskWantDepKind pre i) { s with src1DepKind := wantDk, src1DepDist := dist }) :
    MonoStep pre (fun st =>
        if cond st.1[i]! = true then
          (st.1.set! i { st.1[i]! with src1DepKind := wantDk, src1DepDist := dist }, true)
        else st) := by
  intro s ch hInv
  dsimp only
  cases hCond : cond s[i]! with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact monoStepRes_refl hInv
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
      MonoStepRes pre s0 ch0 (res.1, res.2.1) := by
  induction steps with
  | nil =>
    intro s0 ch0 cur0 hInv _
    dsimp only [cascadePeChainLoop]; rw [List.forIn_nil]
    exact monoStepRes_refl hInv
  | cons _ rest ih =>
    intro s0 ch0 cur0 hInv hCurLt
    dsimp only [cascadePeChainLoop]; rw [List.forIn_cons]
    cases cur0 with
    | none => exact monoStepRes_refl hInv
    | some cur =>
      have hcurSz : cur < pre.size := hCurLt cur rfl
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact monoStepRes_refl hInv
      | true =>
        simp only [hCond, ↓reduceIte]
        have hStep := setSrcWait_monoStep false pre cur hcurSz .pe s0 ch0 hInv
        dsimp only [srcWaitSetter] at hStep
        have hNextCur : ∀ c, latestPeArr[cur]! = some c → c < pre.size := fun c hc => by
          rw [hLat cur hcurSz] at hc
          exact Nat.lt_trans (vLatestEngBefore_spec fps .pe cur c hc).1 hcurSz
        cases hC : (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [hC, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          have h2 := ih (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1) true latestPeArr[cur]! hStep.1 hNextCur
          have hT2 := h2.2.2.2.1 rfl
          dsimp only [cascadePeChainLoop, bind, pure] at hT2
          exact ⟨h2.1, hStep.2.1.trans h2.2.1, Nat.le_trans hStep.2.2.1 h2.2.2.1,
            fun _ => hT2, fun hF _ => Nat.le_trans (hStep.2.2.2.2.1 hF rfl) h2.2.2.1,
            fun _ hF2 => by dsimp only at hF2; rw [hF2] at hT2; cases hT2⟩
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
    have hGuard : (decide (k < cur) && !hbEq k cur) = true := by rw [decide_eq_true hkc, hNotHb]; rfl
    simp only [hGuard, ↓reduceIte]
    cases hW : initSyncs[cur]!.src1WaitPe22 with
    | false =>
      have hSet : syncSetSrc1Wait initSyncs[cur]! .pe =
          ({ initSyncs[cur]! with src1WaitPe22 := true, src1HandoffPe := false }, true) := by
        unfold syncSetSrc1Wait; rw [hW]; rfl
      simp only [hSet, ↓reduceIte]
      have hStep := setSrcWait_monoStep false pre cur hcurLt .pe initSyncs false hInv
      dsimp only [srcWaitSetter] at hStep
      simp only [hSet, ↓reduceIte] at hStep
      exact (cascadePeChainLoop_mono pre fps hbEq latestPeArr (fun t ht => hLat t (hFpsSz ▸ ht)) k
        (List.range' (start + 1) m' 1) _ true latestPeArr[cur]! hStep.1
        (fun c hc => by rw [hLat cur (hFpsSz ▸ hcurLt)] at hc; exact Nat.lt_trans (vLatestEngBefore_spec fps .pe cur c hc).1 hcurLt)).2.2.2.1 rfl
    | true =>
      have hSet : syncSetSrc1Wait initSyncs[cur]! .pe = (initSyncs[cur]!, false) := by
        unfold syncSetSrc1Wait; rw [hW]; rfl
      simp only [hSet, Bool.false_eq_true, ↓reduceIte]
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
          have hT : hbEq k cur = true := by dsimp only [hbEq]; rw [hR, Bool.or_true]
          rw [hT] at hNotHb; cases hNotHb
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; dsimp only [hbEq] at hNotHbP; rw [beq_self_eq_true, Bool.true_or] at hNotHbP; cases hNotHbP
        · exact Nat.lt_of_le_of_ne hkp hEq
      exact ih (start + 1) p hkLtP (hFpsSz ▸ hpSz) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hpCur hcm)) hNotHbP

private theorem cascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k target : Nat) (htarget : target < pre.size) :
    MonoStep pre (fun st =>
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
    exact monoStepRes_refl hInv
  | true =>
    simp only [↓reduceIte]
    exact ⟨hC.1, hC.2.1, hC.2.2.1, (fun _ => rfl), (fun _ _ => hC.2.2.2.2.1 rfl hB),
      (fun _ hf => by cases hf)⟩

private theorem applyWaitAndCascade_snd_true
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (eng : Engine) (s : Array TaskSyncInfo) :
    (applyWaitAndCascade pre hbTbl latestPeArr setter k target eng (s, true)).2 = true := by
  unfold applyWaitAndCascade; dsimp only
  cases (setter s[target]! eng).2 <;> cases (eng == .pe) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k (s.set! target (setter s[target]! eng).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl

private theorem applyWaitAndCascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine)
    (hSet : MonoStep pre
      (fun st => let p := setter st.1[target]! eng; if p.2 = true then (st.1.set! target p.1, true) else st)) :
    MonoStep pre (applyWaitAndCascade pre hbTbl latestPeArr setter k target eng) := by
  unfold applyWaitAndCascade
  cases eng with
  | ne => exact hSet
  | pe =>
    exact syncMono_comp hSet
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
    | true =>
      simp only [↓reduceIte]
      cases (cascadePeChainLoop hbEq latestPeArr k (initSyncs.set! target (setter initSyncs[target]! .pe).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpT, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe target k hkt (hFpsSz ▸ hkLt) hEng
      have hNotHbP := hPeNotHb hEng hP1 p hpEq hkp hpT hpSz
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; dsimp only [hbEq] at hNotHbP; rw [beq_self_eq_true, Bool.true_or] at hNotHbP; cases hNotHbP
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
    | false => unfold syncSetSrc1Wait; rw [hW5]; rfl
    | true =>
      have hR := (Vane.Proofs.buildHBReachTables_hb_iff fps k target (hFpsSz ▸ htLt)).mpr
        (waitNe5_implies_hb_all_prior_ne fps k target hkt (hFpsSz ▸ htLt) hEng
          (by rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW5))
      rw [hR] at hNotReach; cases hNotReach
  · intro _ hP1 p hpEq _ _ hpSz
    have hW22 : initSyncs[target]!.src1WaitPe22 = true := by
      cases hW : initSyncs[target]!.src1WaitPe22 with
      | true => rfl
      | false => unfold syncSetSrc1Wait at hP1; rw [hW] at hP1; cases hP1
    have hHbStep := waitPe22_implies_hb_latest_pe fps p target (hFpsSz ▸ htLt) hpEq
      (by rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW22)
    cases hP : (k == p || reachB (buildHBReachTables fps).1 k p) with
    | false => exact hP
    | true => rw [reachB_of_hbEq_hb fps hpSz (hFpsSz ▸ htLt) hP hHbStep] at hNotReach; cases hNotReach

private theorem vSrcWait_or_cascade_progress (isSrc2 : Bool)
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (k i : Nat) (hki : k < i) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    (srcWait5Field isSrc2 fps[i]!.sync &&
      (fps[k]!.engine == .ne || anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) i)) = false →
    (srcWait22Field isSrc2 fps[i]!.sync && match latestPeArr[i]! with | some lp => hbEq k lp | none => false) = false →
    (applyWaitAndCascade pre hbTbl latestPeArr (srcWaitSetter isSrc2) k i fps[k]!.engine (initSyncs, false)).2 = true := by
  intro fps hbTbl latestPeArr hbEq hNoW5 hNoW22
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
  refine applyWaitAndCascade_progress pre initSyncs hInv (srcWaitSetter isSrc2) k i hki hiLt ?_ ?_
  · intro hEng
    cases isSrc2 <;> dsimp only [srcWaitSetter, srcWait5Field] at hNoW5 ⊢
    · cases hW5 : initSyncs[i]!.src1WaitNe5 with
      | false => unfold syncSetSrc1Wait; rw [hW5]; rfl
      | true => rw [hiSync, hW5, hEng, engine_beq_self] at hNoW5; cases hNoW5
    · cases hW5 : initSyncs[i]!.src2WaitNe5 with
      | false => unfold syncSetSrc2Wait; rw [hW5]; rfl
      | true => rw [hiSync, hW5, hEng, engine_beq_self] at hNoW5; cases hNoW5
  · intro _ hP1 p hpEq _ _ _
    have hLatI : latestPeArr[i]! = some p := by
      rw [(vLatestEngArrays_spec_local fps).2.2.2 i (hFpsSz ▸ hiLt), hpEq]
    have hW22 : srcWait22Field isSrc2 initSyncs[i]! = true := by
      cases isSrc2 <;> dsimp only [srcWaitSetter, srcWait22Field] at hP1 ⊢
      · cases hw : initSyncs[i]!.src1WaitPe22 with
        | true => rfl | false => unfold syncSetSrc1Wait at hP1; rw [hw] at hP1; cases hP1
      · cases hw : initSyncs[i]!.src2WaitPe22 with
        | true => rfl | false => unfold syncSetSrc2Wait at hP1; rw [hw] at hP1; cases hP1
    rw [hiSync, hW22, hLatI] at hNoW22
    simpa only [Bool.true_and] using hNoW22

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
      else if fps[i]!.engine == .ne && fps[i]!.isNeCompute &&
              (b.port == .src1Dma || (fps[i]!.sync.hasSrc1Dma && b.port != .resDma)) then
        let st1 :=
          if st.1[i]!.src1DepKind != 1 || st.1[i]!.src1DepDist != 0 then
            (st.1.set! i { st.1[i]! with src1DepKind := 1, src1DepDist := 0 }, true)
          else st
        if !hbEq k (i - 1) then
          applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine st1
        else
          applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st1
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
  let hbEq := fun x y => x == y || reachB hbTbl x y
  if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncL2PairSatisfied fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a b then
      if fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc2Wait k i fps[k]!.engine st
      else if fps[i]!.engine == .ne && fps[i]!.isNeCompute && fps[i]!.sync.hasSrc1Dma &&
              b.role != .resStage && b.role != .resL2 then
        let st1 :=
          if st.1[i]!.src1DepKind != 1 || st.1[i]!.src1DepDist != 0 then
            (st.1.set! i { st.1[i]! with src1DepKind := 1, src1DepDist := 0 }, true)
          else st
        let st2 :=
          if !hbEq k (i - 1) then
            applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine st1
          else st1
        let resNeedsR := a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)
        if b.role == .src1Stage && resNeedsR then
          applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st2
        else st2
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

private theorem kernelProducer_of_fps_mem
    {pre : Array PreparedEmitTask} {donations : Array BufferDonation} {initSyncs : Array TaskSyncInfo}
    (hValid : SyncPreValid pre donations) {i k : Nat} (hki : k < i) (hiLt : i < pre.size)
    {a b : VerifiedDramAccess}
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList)
    (hConf : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true)
    (hK : (b.port == .kernel) = true) :
    a.isWrite = true ∧ ∃ p, (buildSyncFootprints pre initSyncs)[i]!.extProducerTask = some p ∧ k ≤ p ∧ p < i := by
  have haPre : a ∈ pre[k]!.dramAccesses.toList := by
    rw [buildSyncFootprints_getElem! pre initSyncs k (Nat.lt_trans hki hiLt)] at haMem; exact haMem
  have hbPre : b ∈ pre[i]!.dramAccesses.toList := by
    rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
  obtain ⟨hAW, p, hpEq, hkp, hpLt⟩ := hValid.kernelProducerValid i hiLt k hki a haPre b hbPre
    (barResource_beq_eq hConf.1.1) hConf.1.2 hConf.2 (dramPort_beq_eq hK)
  exact ⟨hAW, p, by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hpEq, hkp, hpLt⟩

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
  have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
  unfold syncDramPairStep; dsimp only
  have hUnsat' : syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat', Bool.not_false, bool_ite_t, bool_ite_t]
  unfold syncDramPairSatisfied at hUnsat'; dsimp only at hUnsat'
  cases hK : (b.port == .kernel) with
  | true =>
    rw [bool_ite_t]; rw [hK, bool_ite_t] at hUnsat'
    obtain ⟨_, p, hpEq, hkpLe, hpLt⟩ := kernelProducer_of_fps_mem hValid hki hiLt haMem hbMem hConf hK
    rw [hpEq] at hUnsat' ⊢
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnsat'
    have hkp : k < p := Nat.lt_of_le_of_ne hkpLe hUnsat'.1
    dsimp only; rw [ite_eq_left hkp]
    exact src1Wait_or_cascade_progress pre initSyncs hInv k p hkp (Nat.lt_trans hpLt hiLt) hUnsat'.2
  | false =>
    rw [bool_ite_f]; rw [hK, bool_ite_f] at hUnsat'
    cases hNeComp : (fps[i]!.engine == .ne && fps[i]!.isNeCompute &&
        (b.port == .src1Dma || (fps[i]!.sync.hasSrc1Dma && b.port != .resDma))) with
    | true =>
      rw [bool_ite_t]
      have hNC := (Bool.and_eq_true _ _).mp hNeComp
      have hNC1 := (Bool.and_eq_true _ _).mp hNC.1
      have hSatFalse : (fps[i]!.sync.src1DepKind == 1 && fps[i]!.sync.src1DepDist == 0 &&
          (k == i - 1 || reachB hbTbl k (i - 1))) = false := by
        cases hS1 : (b.port == .src1Dma) with
        | true =>
          rw [show (fps[i]!.engine == .ne && fps[i]!.isNeCompute && b.port == .src1Dma) = true by
            rw [hNC1.1, hNC1.2, hS1]; rfl, bool_ite_t] at hUnsat'
          exact hUnsat'
        | false =>
          have hS1' : (fps[i]!.sync.hasSrc1Dma && b.port != .resDma) = true := by
            rw [hS1, Bool.false_or] at hNC; exact hNC.2
          have hNotPe : (fps[i]!.engine == .pe) = false := by rw [engine_beq_eq hNC1.1]; rfl
          rw [show (fps[i]!.engine == .ne && fps[i]!.isNeCompute && b.port == .src1Dma) = false by rw [hS1, Bool.and_false],
              bool_ite_f,
              show (fps[i]!.engine == .ne && b.port == .src1Dma) = false by rw [hS1, Bool.and_false],
              bool_ite_f,
              show (fps[i]!.engine == .pe && b.port == .src2Dma) = false by rw [hNotPe, Bool.false_and],
              bool_ite_f,
              show (fps[i]!.engine == .ne && fps[i]!.isNeCompute && fps[i]!.sync.hasSrc1Dma && b.port != .resDma) = true by
                have h2 := (Bool.and_eq_true _ _).mp hS1'
                rw [hNC1.1, hNC1.2, h2.1, h2.2]; rfl,
              bool_ite_t] at hUnsat'
          exact hUnsat'
      cases hDepNeed : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
      | true =>
        rw [bool_ite_t]
        cases (!(k == i - 1 || reachB hbTbl k (i - 1))) with
        | true => exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine _
        | false => exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine _
      | false =>
        rw [bool_ite_f]
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDepNeed
        rw [show (fps[i]!.sync.src1DepKind == 1) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.1),
            show (fps[i]!.sync.src1DepDist == 0) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.2),
            Bool.true_and, Bool.true_and] at hSatFalse
        simp only [Bool.or_eq_false_iff] at hSatFalse
        have hNotHb : (!(k == i - 1 || reachB hbTbl k (i - 1))) = true := by
          rw [hSatFalse.1, hSatFalse.2]; rfl
        rw [hNotHb, bool_ite_t]
        exact src1Wait_or_cascade_progress pre initSyncs hInv k (i - 1)
          (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hki) (beq_eq_false_iff_ne.mp hSatFalse.1))
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) hSatFalse.2
    | false =>
      rw [bool_ite_f]
      have hNeCompS1F : (fps[i]!.engine == .ne && fps[i]!.isNeCompute && b.port == .src1Dma) = false := by
        cases h1 : (fps[i]!.engine == .ne && fps[i]!.isNeCompute) with
        | false => rw [Bool.false_and]
        | true => cases h2 : (b.port == .src1Dma) with
          | false => rfl
          | true => rw [h1, h2] at hNeComp; cases hNeComp
      rw [hNeCompS1F, bool_ite_f] at hUnsat'
      cases hNeS1 : (fps[i]!.engine == .ne && b.port == .src1Dma) with
      | true =>
        rw [bool_ite_t]; rw [hNeS1, bool_ite_t] at hUnsat'
        let wantDepKind := syncDramWantDepKind pre fps[i]! i b
        have mkDepOk : fps[i]!.sync.src1DepKind = wantDepKind →
            (if (b.resource == .scratch && a.isWrite && !b.isWrite) = true then
              fps[i]!.sync.src1DepKind == wantDepKind else true) = true := fun hDk => by
          cases (b.resource == .scratch && a.isWrite && !b.isWrite)
          · rfl
          · exact beq_iff_eq.mpr hDk
        cases hRaw : vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! with
        | true =>
          rw [bool_ite_t]; rw [hRaw] at hUnsat'
          cases hDepNeed : (initSyncs[i]!.src1DepKind != wantDepKind || initSyncs[i]!.src1DepDist != 0) with
          | true =>
            rw [bool_ite_t]
            cases (!(k == i - 1 || reachB hbTbl k (i - 1))) with
            | false => rfl
            | true => exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine _
          | false =>
            rw [bool_ite_f]
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDepNeed
            have hDkEq : fps[i]!.sync.src1DepKind = wantDepKind := by rw [hiSync]; exact hDepNeed.1
            rw [mkDepOk hDkEq, beq_iff_eq.mpr hDkEq,
                show (fps[i]!.sync.src1DepDist == 0) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.2)] at hUnsat'
            simp only [Bool.true_and, Bool.or_eq_false_iff] at hUnsat'
            have hReachF : reachB (buildHBReachTables fps).1 k (i - 1) = false := hUnsat'.2.2
            have hNotHb : (!(k == i - 1 || reachB (buildHBReachTables fps).1 k (i - 1))) = true := by
              rw [hUnsat'.2.1, hReachF]; rfl
            rw [hNotHb, bool_ite_t]
            exact src1Wait_or_cascade_progress pre initSyncs hInv k (i - 1)
              (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hki) (beq_eq_false_iff_ne.mp hUnsat'.2.1))
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) hReachF
        | false =>
          rw [bool_ite_f]; rw [hRaw] at hUnsat'
          cases hDepNeed : (initSyncs[i]!.src1DepKind != wantDepKind) with
          | true =>
            rw [bool_ite_t]
            exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine _
          | false =>
            rw [bool_ite_f]
            rw [mkDepOk (by rw [hiSync]; exact bne_eq_false_iff_eq.mp hDepNeed)] at hUnsat'
            simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_false, Bool.false_and] at hUnsat'
            exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'.1
      | false =>
        rw [bool_ite_f]; rw [hNeS1, bool_ite_f] at hUnsat'
        cases hPeS2 : (fps[i]!.engine == .pe && b.port == .src2Dma) with
        | true =>
          rw [bool_ite_t]; rw [hPeS2, bool_ite_t] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
          exact vSrcWait_or_cascade_progress true pre initSyncs hInv k i hki hiLt hUnsat'.2 hUnsat'.1.2
        | false =>
          rw [bool_ite_f]; rw [hPeS2, bool_ite_f] at hUnsat'
          have hNeNonResF : (fps[i]!.engine == .ne && fps[i]!.isNeCompute && fps[i]!.sync.hasSrc1Dma && b.port != .resDma) = false := by
            cases h1 : (fps[i]!.engine == .ne && fps[i]!.isNeCompute) with
            | false => rw [Bool.false_and, Bool.false_and]
            | true => cases h2 : (fps[i]!.sync.hasSrc1Dma && b.port != .resDma) with
              | false =>
                cases h3 : fps[i]!.sync.hasSrc1Dma with
                | false => rw [Bool.and_false, Bool.false_and]
                | true => rw [h3, Bool.true_and] at h2; rw [h2, Bool.and_false]
              | true => rw [h1, h2, Bool.or_true] at hNeComp; cases hNeComp
          rw [hNeNonResF, bool_ite_f] at hUnsat'
          have hNotHb : reachB hbTbl k i = false := by
            cases hWr : (a.isWrite && !b.isWrite) with
            | true => rw [hWr] at hUnsat'; exact (Bool.or_eq_false_iff.mp hUnsat').1
            | false => rw [hWr] at hUnsat'; exact hUnsat'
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
  have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
  unfold syncL2PairStep; dsimp only
  have hUnsat' : syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat', Bool.not_false, bool_ite_t, bool_ite_t]
  unfold syncL2PairSatisfied vL2PairOrdered at hUnsat'; dsimp only at hUnsat'
  cases hPeS2 : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) with
  | true =>
    rw [bool_ite_t]; rw [hPeS2, bool_ite_t] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
    exact vSrcWait_or_cascade_progress true pre initSyncs hInv k i hki hiLt hUnsat'.1.2 hUnsat'.1.1
  | false =>
    rw [bool_ite_f]; rw [hPeS2, bool_ite_f] at hUnsat'
    cases hNeCompL2 : (fps[i]!.engine == .ne && fps[i]!.isNeCompute && fps[i]!.sync.hasSrc1Dma &&
        b.role != .resStage && b.role != .resL2) with
    | true =>
      rw [bool_ite_t]; rw [hNeCompL2, bool_ite_t] at hUnsat'
      have hNC := (Bool.and_eq_true _ _).mp hNeCompL2
      have hNC1 := (Bool.and_eq_true _ _).mp hNC.1
      have hNC2 := (Bool.and_eq_true _ _).mp hNC1.1
      have hNC3 := (Bool.and_eq_true _ _).mp hNC2.1
      have hBarEq : vNeComputeSrc1Barrier fps (fun x y => x == y || reachB tbls.1 x y) k i =
          (fps[i]!.sync.src1DepKind == 1 && fps[i]!.sync.src1DepDist == 0 && (k == i - 1 || reachB tbls.1 k (i - 1))) := by
        unfold vNeComputeSrc1Barrier; dsimp only; rw [hNC3.1, hNC3.2, hNC2.2]; simp only [Bool.true_and]
      rw [hBarEq] at hUnsat'
      clear hBarEq
      cases hDepNeed : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
      | true =>
        rw [bool_ite_t]
        have hS2 : (if (!(k == i - 1 || reachB tbls.1 k (i - 1))) = true then
            applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine
              (initSyncs.set! i { initSyncs[i]! with src1DepKind := 1, src1DepDist := 0 }, true)
            else (initSyncs.set! i { initSyncs[i]! with src1DepKind := 1, src1DepDist := 0 }, true)).2 = true := by
          cases (!(k == i - 1 || reachB tbls.1 k (i - 1))) with
          | false => rfl
          | true => exact applyWaitAndCascade_snd_true pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine _
        cases (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
        | false => exact hS2
        | true =>
          have hPair : ∀ p : Array TaskSyncInfo × Bool, p.2 = true →
              (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine p).2 = true := by
            intro ⟨s, b0⟩ hb0; subst hb0
            exact applyWaitAndCascade_snd_true pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine s
          exact hPair _ hS2
      | false =>
        rw [bool_ite_f]
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDepNeed
        rw [show (fps[i]!.sync.src1DepKind == 1) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.1),
            show (fps[i]!.sync.src1DepDist == 0) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.2),
            Bool.true_and, Bool.true_and] at hUnsat'
        by_cases hHbPrev : (k == i - 1 || reachB tbls.1 k (i - 1)) = true
        · simp only [hHbPrev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
          by_cases hStg : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true
          · simp only [hStg, ↓reduceIte, Bool.and_true] at hUnsat' ⊢
            simp only [Bool.or_eq_false_iff] at hUnsat'
            exact vSrcWait_or_cascade_progress false pre initSyncs hInv k i hki hiLt hUnsat'.1 hUnsat'.2
          · have hStgF : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = false :=
              Bool.eq_false_iff.mpr hStg
            simp only [hStgF, Bool.false_eq_true, ↓reduceIte] at hUnsat'; cases hUnsat'
        · have hHbPrevF : (k == i - 1 || reachB tbls.1 k (i - 1)) = false := Bool.eq_false_iff.mpr hHbPrev
          simp only [hHbPrevF, Bool.not_false, ↓reduceIte]
          simp only [Bool.or_eq_false_iff] at hHbPrevF
          have hS2 : (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine
              (initSyncs, false)).2 = true :=
            src1Wait_or_cascade_progress pre initSyncs hInv k (i - 1)
              (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hki) (beq_eq_false_iff_ne.mp hHbPrevF.1))
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) hHbPrevF.2
          cases (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
          | false => exact hS2
          | true =>
            have hPair : ∀ p : Array TaskSyncInfo × Bool, p.2 = true →
                (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine p).2 = true := by
              intro ⟨s, b0⟩ hb0; subst hb0
              exact applyWaitAndCascade_snd_true pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine s
            exact hPair _ hS2
    | false =>
      rw [bool_ite_f]; rw [hNeCompL2, bool_ite_f] at hUnsat'
      cases hStg : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
      | true =>
        rw [hStg, bool_ite_t] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
        exact vSrcWait_or_cascade_progress false pre initSyncs hInv k i hki hiLt hUnsat'.1 hUnsat'.2
      | false =>
        rw [hStg, bool_ite_f] at hUnsat'
        cases hARes : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) with
        | true =>
          rw [hARes, bool_ite_t] at hUnsat'
          exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'
        | false =>
          rw [hARes, bool_ite_f] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
          have hNotHb : reachB tbls.1 k i = false := by
            cases hR : reachB tbls.1 k i with
            | false => rfl
            | true => rw [buildHBReachTables_hb_imp_hbl fps k i hR] at hUnsat'; cases hUnsat'.1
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
  have hCond : (d.firstWriteTask == i && decide (d.lastReadTask < i)) = true := by
    rw [beq_iff_eq.mpr hFirst, decide_eq_true hOrd]; rfl
  rw [hCond, hUnsat']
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

private theorem ite_yield_id {β : Type} {c : Bool} {t : ForInStep β} {a b : β}
    (h : c = true → t = ForInStep.yield a) :
    (if c = true then t else ForInStep.yield b) = ForInStep.yield (if c = true then a else b) := by
  cases c with | false => rfl | true => exact h rfl

private theorem ite_yield_both {β : Type} {c : Bool} {t e : ForInStep β} {a b : β}
    (ht : c = true → t = ForInStep.yield a) (he : c = false → e = ForInStep.yield b) :
    (if c = true then t else e) = ForInStep.yield (if c = true then a else b) := by
  cases c with | false => exact he rfl | true => exact ht rfl

private def cascadeStLoop
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat)
    (s0 : Array TaskSyncInfo) (fps0 : Array VerifiedTaskFootprint)
    (ch0 dirty0 : Bool) (cur0 : Option Nat) (steps : List Nat) :
    Array TaskSyncInfo × Array VerifiedTaskFootprint × Bool × Bool × Option Nat :=
  forIn (m := Id) steps (s0, fps0, ch0, dirty0, cur0) fun _ st =>
    match st.2.2.2.2 with
    | some cur =>
      if k < cur && !hbEq k cur then
        let (sc, c) := syncSetSrc1Wait st.1[cur]! .pe
        if c then
          pure (ForInStep.yield (st.1.set! cur sc, st.2.1.set! cur { st.2.1[cur]! with sync := sc }, true, true, latestPeArr[cur]!))
        else
          pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2.1, latestPeArr[cur]!))
      else
        pure (ForInStep.done st)
    | none => pure (ForInStep.done st)

private theorem cascadeStLoop_mono
    (pre : Array PreparedEmitTask) (fpsRef : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fpsRef .pe t)
    (k : Nat) (steps : List Nat) :
    ∀ (s0 : Array TaskSyncInfo) (fps0 : Array VerifiedTaskFootprint)
      (ch0 dirty0 : Bool) (cur0 : Option Nat),
      SyncLoopInv pre s0 →
      (∀ cur, cur0 = some cur → cur < pre.size) →
      let res := cascadeStLoop hbEq latestPeArr k s0 fps0 ch0 dirty0 cur0 steps
      MonoStepRes pre s0 ch0 (res.1, res.2.2.1) ∧
      (ch0 = false → res.2.2.1 = false → res.1 = s0 ∧ res.2.1 = fps0 ∧ res.2.2.2.1 = dirty0) := by
  induction steps with
  | nil =>
    intro s0 fps0 ch0 dirty0 cur0 hInv _
    dsimp only [cascadeStLoop]; rw [List.forIn_nil]
    exact ⟨monoStepRes_refl hInv, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | cons _ rest ih =>
    intro s0 fps0 ch0 dirty0 cur0 hInv hCurLt
    dsimp only [cascadeStLoop]; rw [List.forIn_cons]
    cases cur0 with
    | none => exact ⟨monoStepRes_refl hInv, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    | some cur =>
      have hcurSz : cur < pre.size := hCurLt cur rfl
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨monoStepRes_refl hInv, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
      | true =>
        simp only [hCond, ↓reduceIte]
        have hStep := setSrcWait_monoStep false pre cur hcurSz .pe s0 ch0 hInv
        dsimp only [srcWaitSetter] at hStep
        have hNextCur : ∀ c, latestPeArr[cur]! = some c → c < pre.size := fun c hc => by
          rw [hLat cur hcurSz] at hc
          exact Nat.lt_trans (vLatestEngBefore_spec fpsRef .pe cur c hc).1 hcurSz
        cases hC : (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [hC, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          have h2 := ih (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1)
            (fps0.set! cur { fps0[cur]! with sync := (syncSetSrc1Wait s0[cur]! .pe).1 })
            true true latestPeArr[cur]! hStep.1 hNextCur
          have hT2 := h2.1.2.2.2.1 rfl
          refine ⟨⟨h2.1.1, hStep.2.1.trans h2.1.2.1, Nat.le_trans hStep.2.2.1 h2.1.2.2.1,
            fun _ => hT2, fun hF _ => Nat.le_trans (hStep.2.2.2.2.1 hF rfl) h2.1.2.2.1,
            fun _ hF2 => by cases hT2.symm.trans hF2⟩,
            fun _ hF2 => by cases hT2.symm.trans hF2⟩
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          exact ih s0 fps0 ch0 dirty0 latestPeArr[cur]! hInv hNextCur

private theorem cascadeStLoop_eq_cascadePeChainLoop
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat) (steps : List Nat) :
    ∀ (s0 : Array TaskSyncInfo) (fps0 : Array VerifiedTaskFootprint)
      (ch0 dirty0 : Bool) (cur0 : Option Nat),
      let rSt := cascadeStLoop hbEq latestPeArr k s0 fps0 ch0 dirty0 cur0 steps
      let rOld := cascadePeChainLoop hbEq latestPeArr k s0 ch0 cur0 steps
      rSt.1 = rOld.1 ∧ rSt.2.2.1 = rOld.2.1 := by
  induction steps with
  | nil =>
    intro s0 fps0 ch0 dirty0 cur0
    dsimp only [cascadeStLoop, cascadePeChainLoop]
    rw [List.forIn_nil, List.forIn_nil]
    exact ⟨rfl, rfl⟩
  | cons _ rest ih =>
    intro s0 fps0 ch0 dirty0 cur0
    dsimp only [cascadeStLoop, cascadePeChainLoop]
    rw [List.forIn_cons, List.forIn_cons]
    cases cur0 with
    | none => exact ⟨rfl, rfl⟩
    | some cur =>
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      | true =>
        simp only [hCond, ↓reduceIte]
        cases (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [↓reduceIte]
          exact ih _ _ true true latestPeArr[cur]!
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih s0 fps0 ch0 dirty0 latestPeArr[cur]!

private theorem syncStateApplyWait_eq_loop
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (isSrc2 : Bool) (k target : Nat) (eng : Engine) (st : SyncStepState) :
    let (s', ch) := srcWaitSetter isSrc2 st.syncs[target]! eng
    let syncs1 := if ch then st.syncs.set! target s' else st.syncs
    let fps1 := if ch then st.fps.set! target { st.fps[target]! with sync := s' } else st.fps
    let ch1 := if ch then true else st.changed
    let dirty1 := if ch && !isSrc2 then true else false
    let res :=
      if eng == .pe then
        let c := cascadeStLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k
          syncs1 fps1 ch1 dirty1 latestPeArr[target]! (List.range' 0 pre.size 1)
        (c.1, c.2.1, c.2.2.1, c.2.2.2.1)
      else (syncs1, fps1, ch1, dirty1)
    let (hbTbl', hblTbl') :=
      if res.2.2.2 then rebuildHBReachTablesFast pre latestPeArr res.1
      else (st.hbTbl, st.hblTbl)
    syncStateApplyWait pre latestPeArr isSrc2 k target eng st =
      { syncs := res.1, fps := res.2.1, hbTbl := hbTbl', hblTbl := hblTbl', changed := res.2.2.1 } := by
  have hSz : [:pre.size].size = pre.size := by simp [Std.Legacy.Range.size]
  unfold syncStateApplyWait
  dsimp only [Id.run, bind, pure]
  cases isSrc2 with
  | false =>
    simp only [srcWaitSetter, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    rcases Bool.eq_false_or_eq_true (syncSetSrc1Wait st.syncs[target]! eng).2 with hCh | hCh <;>
    rcases Bool.eq_false_or_eq_true (eng == .pe) with hPe | hPe <;>
      (simp only [hCh, hPe, Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte,
        Std.Legacy.Range.forIn_eq_forIn_range', hSz, cascadeStLoop]; try rfl)
  | true =>
    simp only [srcWaitSetter, Bool.not_true, ↓reduceIte]
    rcases Bool.eq_false_or_eq_true (syncSetSrc2Wait st.syncs[target]! eng).2 with hCh | hCh <;>
    rcases Bool.eq_false_or_eq_true (eng == .pe) with hPe | hPe <;>
      (simp only [hCh, hPe, Bool.false_eq_true, Bool.and_false, ↓reduceIte,
        Std.Legacy.Range.forIn_eq_forIn_range', hSz, cascadeStLoop]; try rfl)

private theorem syncStateApplyWait_monoSt
    (isSrc2 : Bool) (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine) :
    let fpsRef := buildSyncFootprints pre initSyncs
    MonoStepSt pre (syncStateApplyWait pre (vLatestEngArrays fpsRef).2 isSrc2 k target eng) := by
  intro fpsRef st hInv
  have hFpsSz : fpsRef.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLat : ∀ t < pre.size, (vLatestEngArrays fpsRef).2[t]! = vLatestEngBefore fpsRef .pe t :=
    fun t ht => (vLatestEngArrays_spec_local fpsRef).2.2.2 t (hFpsSz ▸ ht)
  have hNextCur : ∀ c, (vLatestEngArrays fpsRef).2[target]! = some c → c < pre.size := fun c hc => by
    rw [hLat target htarget] at hc
    exact Nat.lt_trans (vLatestEngBefore_spec fpsRef .pe target c hc).1 htarget
  have hBranchFalse : ∀ (hSet : MonoStepRes pre st.syncs st.changed (st.syncs, st.changed)),
      let res :=
        if (eng == .pe) = true then
          let c := cascadeStLoop (fun a b => a == b || reachB st.hbTbl a b) (vLatestEngArrays fpsRef).2 k
            st.syncs st.fps st.changed false (vLatestEngArrays fpsRef).2[target]! (List.range' 0 pre.size 1)
          (c.1, c.2.1, c.2.2.1, c.2.2.2.1)
        else (st.syncs, st.fps, st.changed, false)
      let st' : SyncStepState :=
        let (hbTbl', hblTbl') :=
          if res.2.2.2 then rebuildHBReachTablesFast pre (vLatestEngArrays fpsRef).2 res.1
          else (st.hbTbl, st.hblTbl)
        { syncs := res.1, fps := res.2.1, hbTbl := hbTbl', hblTbl := hblTbl', changed := res.2.2.1 }
      MonoStepRes pre st.syncs st.changed (st'.syncs, st'.changed) ∧
        (st.changed = false → st'.changed = false → st' = st) := fun hSet => by
    cases (eng == .pe) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hSet, fun _ _ => trivial⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hC, hCEq⟩ := cascadeStLoop_mono pre fpsRef (fun a b => a == b || reachB st.hbTbl a b)
        (vLatestEngArrays fpsRef).2 hLat k (List.range' 0 pre.size 1)
        st.syncs st.fps st.changed false (vLatestEngArrays fpsRef).2[target]! hInv hNextCur
      refine ⟨hC, fun hStF hResF => ?_⟩
      obtain ⟨hS, hFps, hDirty⟩ := hCEq hStF hResF
      rcases st with ⟨s, fp, hb, hbl, ch⟩
      dsimp only at hStF hS hFps hDirty hResF ⊢
      subst hStF
      rw [hDirty]; simp only [Bool.false_eq_true, ↓reduceIte, hS, hFps, hResF]
  have hBranchTrue : ∀ (s' : TaskSyncInfo) (dirty1 : Bool)
      (hSet : MonoStepRes pre st.syncs st.changed (st.syncs.set! target s', true)),
      let s1 := st.syncs.set! target s'
      let fps1 := st.fps.set! target { st.fps[target]! with sync := s' }
      let res :=
        if (eng == .pe) = true then
          let c := cascadeStLoop (fun a b => a == b || reachB st.hbTbl a b) (vLatestEngArrays fpsRef).2 k
            s1 fps1 true dirty1 (vLatestEngArrays fpsRef).2[target]! (List.range' 0 pre.size 1)
          (c.1, c.2.1, c.2.2.1, c.2.2.2.1)
        else (s1, fps1, true, dirty1)
      let st' : SyncStepState :=
        let (hbTbl', hblTbl') :=
          if res.2.2.2 then rebuildHBReachTablesFast pre (vLatestEngArrays fpsRef).2 res.1
          else (st.hbTbl, st.hblTbl)
        { syncs := res.1, fps := res.2.1, hbTbl := hbTbl', hblTbl := hblTbl', changed := res.2.2.1 }
      MonoStepRes pre st.syncs st.changed (st'.syncs, st'.changed) ∧
        (st.changed = false → st'.changed = false → st' = st) := fun s' dirty1 hSet => by
    cases (eng == .pe) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hSet, fun _ hF => by cases hF⟩
    | true =>
      simp only [↓reduceIte]
      have hC := (cascadeStLoop_mono pre fpsRef (fun a b => a == b || reachB st.hbTbl a b)
        (vLatestEngArrays fpsRef).2 hLat k (List.range' 0 pre.size 1)
        (st.syncs.set! target s') (st.fps.set! target { st.fps[target]! with sync := s' })
        true dirty1 (vLatestEngArrays fpsRef).2[target]! hSet.1 hNextCur).1
      have hT := hC.2.2.2.1 rfl
      refine ⟨⟨hC.1, hSet.2.1.trans hC.2.1, Nat.le_trans hSet.2.2.1 hC.2.2.1,
        fun _ => hT, fun hF _ => Nat.le_trans (hSet.2.2.2.2.1 hF rfl) hC.2.2.1,
        fun _ hF2 => by rw [hF2] at hT; cases hT⟩,
        fun _ hF2 => by rw [hF2] at hT; cases hT⟩
  rw [syncStateApplyWait_eq_loop]
  have hSet := setSrcWait_monoStep isSrc2 pre target htarget eng st.syncs st.changed hInv
  cases isSrc2 with
  | false =>
    dsimp only [srcWaitSetter] at hSet ⊢
    cases hCh : (syncSetSrc1Wait st.syncs[target]! eng).2 with
    | false =>
      simp only [hCh, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hSet ⊢
      exact hBranchFalse hSet
    | true =>
      simp only [hCh, Bool.not_false, Bool.true_and, ↓reduceIte] at hSet ⊢
      exact hBranchTrue (syncSetSrc1Wait st.syncs[target]! eng).1 true hSet
  | true =>
    dsimp only [srcWaitSetter] at hSet ⊢
    cases hCh : (syncSetSrc2Wait st.syncs[target]! eng).2 with
    | false =>
      simp only [hCh, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hSet ⊢
      exact hBranchFalse hSet
    | true =>
      simp only [hCh, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hSet ⊢
      exact hBranchTrue (syncSetSrc2Wait st.syncs[target]! eng).1 false hSet

private theorem cascadePeChainLoop_true_const
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat) :
    ∀ (m : List Nat) (s : Array TaskSyncInfo) (c : Option Nat),
      (cascadePeChainLoop hbEq latestPeArr k s true c m).2.1 = true := by
  intro m
  induction m with
  | nil => intro _ _; dsimp only [cascadePeChainLoop]; rw [List.forIn_nil]; rfl
  | cons _ r ihr =>
    intro s c; dsimp only [cascadePeChainLoop]; rw [List.forIn_cons]
    cases c with
    | none => rfl
    | some cur' =>
      cases hCond : (decide (k < cur') && !hbEq k cur') with
      | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte]; rfl
      | true =>
        simp only [hCond, ↓reduceIte]
        cases (syncSetSrc1Wait s[cur']! .pe).2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ihr _ _

private theorem cascadePeChainLoop_ch_shift
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat) :
    ∀ (l : List Nat) (s0 : Array TaskSyncInfo) (ch0 : Bool) (cur0 : Option Nat),
      (cascadePeChainLoop hbEq latestPeArr k s0 ch0 cur0 l).2.1 =
      (if (cascadePeChainLoop hbEq latestPeArr k s0 false cur0 l).2.1 then true else ch0) := by
  intro l
  induction l with
  | nil =>
    intro _ ch0 _
    simp only [cascadePeChainLoop, List.forIn_nil, pure, Bool.false_eq_true, ↓reduceIte]
  | cons _ rest ih =>
    intro s0 ch0 cur0
    simp only [cascadePeChainLoop, List.forIn_cons]
    cases cur0 with
    | none => simp only [bind, pure, Bool.false_eq_true, ↓reduceIte]
    | some cur =>
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte, bind, pure]
      | true =>
        simp only [hCond, ↓reduceIte]
        cases (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [↓reduceIte]
          have hT : (cascadePeChainLoop hbEq latestPeArr k
              (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1) true latestPeArr[cur]! rest).2.1 = true :=
            cascadePeChainLoop_true_const hbEq latestPeArr k rest _ _
          dsimp only [cascadePeChainLoop, bind, pure] at hT ⊢
          simp only [hT, ↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih s0 ch0 latestPeArr[cur]!

private theorem syncStateApplyWait_changed_eq
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (isSrc2 : Bool) (k target : Nat) (eng : Engine) (st : SyncStepState) :
    (syncStateApplyWait pre latestPeArr isSrc2 k target eng st).changed =
    (applyWaitAndCascade pre st.hbTbl latestPeArr (srcWaitSetter isSrc2) k target eng (st.syncs, st.changed)).2 := by
  rw [syncStateApplyWait_eq_loop]
  unfold applyWaitAndCascade
  cases isSrc2 with
  | false =>
    dsimp only [srcWaitSetter]
    cases (syncSetSrc1Wait st.syncs[target]! eng).2 <;> cases (eng == .pe) <;>
      simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, Bool.false_and, ↓reduceIte]
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1) st.syncs st.fps st.changed false latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_ch_shift]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k st.syncs false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1)
        (st.syncs.set! target (syncSetSrc1Wait st.syncs[target]! eng).1)
        (st.fps.set! target { st.fps[target]! with sync := (syncSetSrc1Wait st.syncs[target]! eng).1 })
        true true latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_true_const]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k
        (st.syncs.set! target (syncSetSrc1Wait st.syncs[target]! eng).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
  | true =>
    dsimp only [srcWaitSetter]
    cases (syncSetSrc2Wait st.syncs[target]! eng).2 <;> cases (eng == .pe) <;>
      simp only [Bool.false_eq_true, Bool.not_true, Bool.true_and, Bool.false_and, ↓reduceIte]
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1) st.syncs st.fps st.changed false latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_ch_shift]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k st.syncs false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1)
        (st.syncs.set! target (syncSetSrc2Wait st.syncs[target]! eng).1)
        (st.fps.set! target { st.fps[target]! with sync := (syncSetSrc2Wait st.syncs[target]! eng).1 })
        true false latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_true_const]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k
        (st.syncs.set! target (syncSetSrc2Wait st.syncs[target]! eng).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl

private theorem syncStateSetDep_monoSt
    (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (hiNe : pre[i]!.task.engine = .ne) (newKind newDist : Nat)
    (cond : TaskSyncInfo → Bool)
    (hStrict : ∀ s, cond s = true →
      syncDepMeasure (taskWantDepKind pre i) s + 1 ≤
      syncDepMeasure (taskWantDepKind pre i) { s with src1DepKind := newKind, src1DepDist := newDist }) :
    MonoStepSt pre (fun st =>
      if cond st.syncs[i]! = true then syncStateSetDep st i newKind newDist else st) := by
  have hBase := setNeDep_monoStep pre i hi hiNe newKind newDist cond hStrict
  intro st hInv
  have r := hBase st.syncs st.changed hInv
  cases hC : cond st.syncs[i]! with
  | false =>
    simp only [hC, Bool.false_eq_true, ↓reduceIte] at r ⊢
    exact ⟨r, fun _ _ => trivial⟩
  | true =>
    simp only [hC, ↓reduceIte] at r ⊢
    exact ⟨r, fun _ hF => by cases hF⟩

private theorem setNeCompDep_monoSt (pre : Array PreparedEmitTask) (i : Nat) (hiLt : i < pre.size)
    (hiNe : pre[i]!.task.engine = .ne) (hiComp : pre[i]!.task.isNeCompute = true) :
    MonoStepSt pre (fun st =>
      if (st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0) = true then
        syncStateSetDep st i 1 0
      else st) :=
  syncStateSetDep_monoSt pre i hiLt hiNe 1 0
    (fun s => s.src1DepKind != 1 || s.src1DepDist != 0) fun s hCond => by
      have hWant1 : taskWantDepKind pre i = 1 := by
        unfold taskWantDepKind; rw [hiNe, hiComp]; rfl
      unfold syncDepMeasure; rw [hWant1]
      simp only [Bool.or_eq_true, bne_iff_ne] at hCond
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases h1 : s.src1DepKind = 1
      · have h2 : s.src1DepDist ≠ 0 := hCond.elim (fun hne => absurd h1 hne) id
        rw [beq_iff_eq.mpr h1, beq_eq_false_iff_ne.mpr h2]; exact Nat.le_refl 2
      · rw [beq_eq_false_iff_ne.mpr h1]; exact Nat.le_succ 1

/-- Pure `SyncStepState` leaf transition for a single DRAM access pair `(a, b)` in `syncStep`. -/
private def syncDramPairStepSt
    (pre : Array PreparedEmitTask) (initFps : Array VerifiedTaskFootprint)
    (latestPeArr : Array (Option Nat)) (i k : Nat) (a b : VerifiedDramAccess)
    (st : SyncStepState) : SyncStepState :=
  let ti0 := initFps[i]!
  let tk0 := initFps[k]!
  let latestPe := latestPeArr[i]!
  if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncDramPairSatisfied pre st.fps st.hbTbl latestPe k i a b then
      if b.port == .kernel then
        match ti0.extProducerTask with
        | some p =>
          if k < p then syncStateApplyWait pre latestPeArr false k p tk0.engine st
          else st
        | none => st
      else if ti0.engine == .ne && ti0.isNeCompute &&
              (b.port == .src1Dma || (ti0.sync.hasSrc1Dma && b.port != .resDma)) then
        let st1 :=
          if st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0 then
            syncStateSetDep st i 1 0
          else st
        if !(k == i - 1 || reachB st1.hbTbl k (i - 1)) then
          syncStateApplyWait pre latestPeArr false k (i - 1) tk0.engine st1
        else
          syncStateApplyWait pre latestPeArr false k i tk0.engine st1
      else if ti0.engine == .ne && b.port == .src1Dma then
        let wantDepKind := syncDramWantDepKind pre ti0 i b
        if vSrc1DramReadsFromWrite initFps[i - 1]! ti0 then
          let st1 :=
            if st.syncs[i]!.src1DepKind != wantDepKind || st.syncs[i]!.src1DepDist != 0 then
              syncStateSetDep st i wantDepKind 0
            else st
          if !(k == i - 1 || reachB st1.hbTbl k (i - 1)) then
            syncStateApplyWait pre latestPeArr false k (i - 1) tk0.engine st1
          else st1
        else
          let st1 :=
            if st.syncs[i]!.src1DepKind != wantDepKind then
              let j := if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
              let dist := min 15 (i - j - 1)
              syncStateSetDep st i wantDepKind dist
            else st
          syncStateApplyWait pre latestPeArr false k i tk0.engine st1
      else if ti0.engine == .pe && b.port == .src2Dma then
        syncStateApplyWait pre latestPeArr true k i tk0.engine st
      else
        syncStateApplyWait pre latestPeArr false k i tk0.engine st
    else st
  else st

/-- Pure `SyncStepState` leaf transition for a single L2 access pair `(a, b)` in `syncStep`. -/
private def syncL2PairStepSt
    (pre : Array PreparedEmitTask) (initFps : Array VerifiedTaskFootprint)
    (latestNeArr latestPeArr : Array (Option Nat)) (i k : Nat) (a b : VerifiedL2Access)
    (st : SyncStepState) : SyncStepState :=
  let ti0 := initFps[i]!
  let tk0 := initFps[k]!
  let latestNe := latestNeArr[i]!
  let latestPe := latestPeArr[i]!
  if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncL2PairSatisfied st.fps st.hbTbl st.hblTbl latestNe latestPe k i a b then
      if ti0.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
        syncStateApplyWait pre latestPeArr true k i tk0.engine st
      else if ti0.engine == .ne && ti0.isNeCompute && ti0.sync.hasSrc1Dma &&
              b.role != .resStage && b.role != .resL2 then
        let st1 :=
          if st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0 then
            syncStateSetDep st i 1 0
          else st
        let st2 :=
          if !(k == i - 1 || reachB st1.hbTbl k (i - 1)) then
            syncStateApplyWait pre latestPeArr false k (i - 1) tk0.engine st1
          else st1
        let resNeedsR := a.role == .resStage || (a.role == .resL2 && tk0.isMultiBatch)
        if b.role == .src1Stage && resNeedsR then
          syncStateApplyWait pre latestPeArr false k i tk0.engine st2
        else st2
      else
        syncStateApplyWait pre latestPeArr false k i tk0.engine st
    else st
  else st

/-- Pure `SyncStepState` leaf transition for a single all-pairs `BufferDonation` conflict `(k, i)`. -/
private def syncDonationPairStepSt
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initFps : Array VerifiedTaskFootprint) (latestPeArr : Array (Option Nat))
    (i k : Nat) (st : SyncStepState) : SyncStepState :=
  if syncDonationPairConflict donations initFps[k]! initFps[i]! then
    if !reachB st.hbTbl k i then
      syncStateApplyWait pre latestPeArr false k i initFps[k]!.engine st
    else st
  else st

/-- Pure `SyncStepState` leaf transition for a single `BufferDonation`. -/
private def syncDonationStepSt
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (i : Nat) (d : BufferDonation) (st : SyncStepState) : SyncStepState :=
  if d.firstWriteTask == i && d.lastReadTask < i then
    if !syncDonationSatisfied st.hbTbl d then
      syncStateApplyWait pre latestPeArr false d.lastReadTask i pre[d.lastReadTask]!.task.engine st
    else st
  else st

/-- Structured `List.foldl` form of `syncStep` on live `SyncStepState`. -/
private def syncStepLoopSt
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) : SyncStepState :=
  let initFps := buildSyncFootprints pre initSyncs
  let (initHbTbl, initHblTbl) := buildHBReachTables initFps
  let (latestNeArr, latestPeArr) := vLatestEngArrays initFps
  let st0 : SyncStepState := {
    syncs := initSyncs, fps := initFps, hbTbl := initHbTbl, hblTbl := initHblTbl, changed := false
  }
  (List.range' 1 (pre.size - 1) 1).foldl (fun st i =>
    let stK := (List.range' 0 i 1).foldl (fun st1 kRev =>
      let k := i - 1 - kRev
      let stD := initFps[k]!.dramAccesses.toList.foldl (fun st2 a =>
        initFps[i]!.dramAccesses.toList.foldl (fun st3 b =>
          syncDramPairStepSt pre initFps latestPeArr i k a b st3) st2) st1
      let stL := initFps[k]!.l2Accesses.toList.foldl (fun st2 a =>
        initFps[i]!.l2Accesses.toList.foldl (fun st3 b =>
          syncL2PairStepSt pre initFps latestNeArr latestPeArr i k a b st3) st2) stD
      syncDonationPairStepSt pre donations initFps latestPeArr i k stL) st
    donations.toList.foldl (fun st1 d =>
      syncDonationStepSt pre latestPeArr i d st1) stK) st0

private theorem syncStep_eq_loop
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) :
    syncStep pre donations initSyncs =
      let st := syncStepLoopSt pre donations initSyncs
      (st.syncs, st.changed) := by
  unfold syncStep syncStepLoopSt
  dsimp only [Id.run, bind, pure]
  refine congrArg (fun st : SyncStepState => (st.syncs, st.changed)) ?_
  refine forIn_range_id_eq_foldl rfl fun i st => congrArg ForInStep.yield ?_
  refine forIn_array_id_eq_foldl ?_ fun d st1 => ?_
  · refine forIn_range0_id_eq_foldl rfl fun kRev st1 => ?_
    let k := i - 1 - kRev
    have hDP : ∀ stL,
        (if syncDonationPairConflict donations (buildSyncFootprints pre initSyncs)[k]! (buildSyncFootprints pre initSyncs)[i]! = true then
          if (!reachB stL.hbTbl k i) = true then
            ForInStep.yield (syncStateApplyWait pre (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2 false k i (buildSyncFootprints pre initSyncs)[k]!.engine stL)
          else ForInStep.yield stL
        else ForInStep.yield stL) =
        ForInStep.yield (syncDonationPairStepSt pre donations (buildSyncFootprints pre initSyncs) (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2 i k stL) :=
      fun stL => ite_yield_id fun _ => ite_yield_id fun _ => rfl
    refine (hDP _).trans (congrArg (fun x => ForInStep.yield (syncDonationPairStepSt _ _ _ _ _ _ x)) ?_)
    refine forIn_array_id_eq_foldl ?_ fun a st2 => congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun b st3 => ?_)
    · refine forIn_array_id_eq_foldl rfl fun a st2 => congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun b st3 => ?_)
      unfold syncDramPairStepSt; dsimp only
      refine ite_yield_id fun _ => ite_yield_id fun _ => ite_yield_both (fun _ => ?_) (fun _ => ?_)
      · cases (buildSyncFootprints pre initSyncs)[i]!.extProducerTask with
        | none => rfl
        | some p => dsimp only; split <;> rfl
      · refine ite_yield_both (fun _ => ?_) (fun _ => ?_)
        · cases (st3.syncs[i]!.src1DepKind != 1 || st3.syncs[i]!.src1DepDist != 0) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact ite_yield_both (fun _ => rfl) (fun _ => rfl)
        · refine ite_yield_both (fun _ => ?_) (fun _ => ?_)
          · refine ite_yield_both (fun _ => ?_) (fun _ => ?_)
            · cases (st3.syncs[i]!.src1DepKind != syncDramWantDepKind pre (buildSyncFootprints pre initSyncs)[i]! i b || st3.syncs[i]!.src1DepDist != 0) <;>
                exact ite_yield_id fun _ => rfl
            · cases (st3.syncs[i]!.src1DepKind != syncDramWantDepKind pre (buildSyncFootprints pre initSyncs)[i]! i b) <;> rfl
          · exact ite_yield_both (fun _ => rfl) (fun _ => rfl)
    · unfold syncL2PairStepSt; dsimp only
      refine ite_yield_id fun _ => ite_yield_id fun _ => ite_yield_both (fun _ => rfl)
        (fun _ => ite_yield_both (fun _ => ?_) (fun _ => rfl))
      cases (st3.syncs[i]!.src1DepKind != 1 || st3.syncs[i]!.src1DepDist != 0) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (cases (!(k == i - 1 || reachB _ k (i - 1))) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ite_yield_id fun _ => rfl)
  · unfold syncDonationStepSt
    exact ite_yield_id fun _ => ite_yield_id fun _ => rfl

private theorem syncStateApplyWait_preserves_true
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (isSrc2 : Bool) (k target : Nat) (eng : Engine) (st : SyncStepState)
    (h : st.changed = true) :
    (syncStateApplyWait pre latestPeArr isSrc2 k target eng st).changed = true := by
  rw [syncStateApplyWait_changed_eq, h]
  unfold applyWaitAndCascade; dsimp only
  cases (srcWaitSetter isSrc2 (st.syncs[target]!) eng).2 <;>
    cases (eng == .pe) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (try cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k _ false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1) <;>
    rfl

private theorem syncDramPairStepSt_monoSt
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) (hValid : SyncPreValid pre donations)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedDramAccess)
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList) :
    let fps := buildSyncFootprints pre initSyncs
    MonoStepSt pre (syncDramPairStepSt pre fps (vLatestEngArrays fps).2 i k a b) := by
  intro fps
  unfold syncDramPairStepSt; dsimp only
  refine monoStepSt_if_id _ fun hConf =>
    monoStepSt_if_st_id _ <| monoStepSt_ite _ (fun hK => ?_) (fun _ =>
      monoStepSt_ite _ (fun hNeComp => ?_) (fun _ =>
        monoStepSt_ite _ (fun hNeS1 => ?_) fun _ =>
          monoStepSt_ite _ (fun _ => syncStateApplyWait_monoSt true pre initSyncs k i hiLt fps[k]!.engine)
                           (fun _ => syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine)))
  · obtain ⟨_, p, hpEq, _, hpLt⟩ := kernelProducer_of_fps_mem hValid hki hiLt haMem hbMem hConf hK
    rw [hpEq]
    by_cases hkp : k < p
    · simp only [hkp, ↓reduceIte]; exact syncStateApplyWait_monoSt false pre initSyncs k p (Nat.lt_trans hpLt hiLt) fps[k]!.engine
    · simp only [hkp, ↓reduceIte]; exact monoStepSt_id pre
  · simp only [Bool.and_eq_true] at hNeComp
    have hiNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeComp; exact engine_beq_eq hNeComp.1.1
    have hiComp : pre[i]!.task.isNeCompute = true := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeComp; exact hNeComp.1.2
    have hDep0 := setNeCompDep_monoSt pre i hiLt hiNe hiComp
    exact syncMonoSt_comp hDep0 <| monoStepSt_ite_st (fun st => !(k == i - 1 || reachB st.hbTbl k (i - 1)))
      (syncStateApplyWait_monoSt false pre initSyncs k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
      (syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine)
  · simp only [Bool.and_eq_true] at hNeS1
    have hiNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeS1; exact engine_beq_eq hNeS1.1
    have hbPre : b ∈ pre[i]!.dramAccesses.toList := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
    have hWantEq : syncDramWantDepKind pre fps[i]! i b = taskWantDepKind pre i := by
      rw [syncDramWantDepKind_eq_preDramWantDepKind pre initSyncs i hiLt b]
      exact preDramWantDepKind_eq_taskWantDepKind pre donations hValid i hiLt hiNe b hbPre (dramPort_beq_eq hNeS1.2)
    refine monoStepSt_ite _ (fun _ => ?_) (fun _ => ?_)
    · have hDep0 := syncStateSetDep_monoSt pre i hiLt hiNe (syncDramWantDepKind pre fps[i]! i b) 0
        (fun s => s.src1DepKind != syncDramWantDepKind pre fps[i]! i b || s.src1DepDist != 0) fun s hCond => by
          unfold syncDepMeasure; rw [← hWantEq]
          simp only [Bool.or_eq_true, bne_iff_ne] at hCond
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases h1 : s.src1DepKind = syncDramWantDepKind pre fps[i]! i b
          · have h2 : s.src1DepDist ≠ 0 := hCond.elim (fun hne => absurd h1 hne) id
            rw [beq_iff_eq.mpr h1, beq_eq_false_iff_ne.mpr h2]; exact Nat.le_refl 2
          · rw [beq_eq_false_iff_ne.mpr h1]; exact Nat.le_succ 1
      exact syncMonoSt_comp hDep0 <| monoStepSt_if_st_id (fun st => !(k == i - 1 || reachB st.hbTbl k (i - 1)))
        (syncStateApplyWait_monoSt false pre initSyncs k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
    · let j := if b.resource == .scratch then (latestScratchWriterBefore pre i b.lo b.hi).getD k else k
      have hDepD := syncStateSetDep_monoSt pre i hiLt hiNe (syncDramWantDepKind pre fps[i]! i b) (min 15 (i - j - 1))
        (fun s => s.src1DepKind != syncDramWantDepKind pre fps[i]! i b) fun s hCond => by
          unfold syncDepMeasure; rw [← hWantEq]
          simp only [beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hCond), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          cases (min 15 (i - j - 1) == 0) <;> first | exact Nat.le_refl 1 | exact Nat.le_succ 1
      exact syncMonoSt_comp hDepD (syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine)

private theorem syncDramPairStepSt_false_imp_old
    (pre : Array PreparedEmitTask) (initFps : Array VerifiedTaskFootprint)
    (initHbTbl initHblTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (initSyncs : Array TaskSyncInfo) (i k : Nat) (a b : VerifiedDramAccess) :
    let st0 : SyncStepState := { syncs := initSyncs, fps := initFps, hbTbl := initHbTbl, hblTbl := initHblTbl, changed := false }
    (syncDramPairStepSt pre initFps latestPeArr i k a b st0).changed = false →
    (syncDramPairStep pre initFps initHbTbl latestPeArr i k a b (initSyncs, false)).2 = false := by
  intro st0 hF
  unfold syncDramPairStepSt at hF
  unfold syncDramPairStep
  dsimp only [st0] at hF ⊢
  cases hC : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) with
  | false => rfl
  | true =>
    simp only [hC, ↓reduceIte] at hF ⊢
    cases hSat : (!syncDramPairSatisfied pre initFps initHbTbl latestPeArr[i]! k i a b) with
    | false => rfl
    | true =>
      simp only [hSat, ↓reduceIte] at hF ⊢
      cases hK : (b.port == .kernel) with
      | true =>
        simp only [hK, ↓reduceIte] at hF ⊢
        cases hExt : initFps[i]!.extProducerTask with
        | none => rfl
        | some p =>
          simp only [hExt] at hF ⊢
          by_cases hkp : k < p
          · simp only [hkp, ↓reduceIte] at hF ⊢
            rw [syncStateApplyWait_changed_eq] at hF; exact hF
          · simp only [hkp, ↓reduceIte]
      | false =>
        simp only [hK, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hNeC : (initFps[i]!.engine == .ne && initFps[i]!.isNeCompute &&
                      (b.port == .src1Dma || (initFps[i]!.sync.hasSrc1Dma && b.port != .resDma))) with
        | true =>
          simp only [hNeC, ↓reduceIte] at hF ⊢
          cases hDep : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
          | true =>
            simp only [hDep, ↓reduceIte] at hF
            cases hHb : (!(k == i - 1 || reachB initHbTbl k (i - 1))) <;>
              simp only [syncStateSetDep, hHb, Bool.false_eq_true, ↓reduceIte] at hF <;>
              (rw [syncStateApplyWait_preserves_true _ _ _ _ _ _ _ rfl] at hF; cases hF)
          | false =>
            simp only [hDep, Bool.false_eq_true, ↓reduceIte] at hF ⊢
            cases hHb : (!(k == i - 1 || reachB initHbTbl k (i - 1))) <;>
              simp only [hHb, Bool.false_eq_true, ↓reduceIte] at hF ⊢ <;>
              (rw [syncStateApplyWait_changed_eq] at hF; exact hF)
        | false =>
          simp only [hNeC, Bool.false_eq_true, ↓reduceIte] at hF ⊢
          cases hNeS : (initFps[i]!.engine == .ne && b.port == .src1Dma) with
          | true =>
            simp only [hNeS, ↓reduceIte] at hF ⊢
            cases hRf : vSrc1DramReadsFromWrite initFps[i - 1]! initFps[i]! with
            | true =>
              simp only [hRf, ↓reduceIte] at hF ⊢
              cases hDep : (initSyncs[i]!.src1DepKind != syncDramWantDepKind pre initFps[i]! i b || initSyncs[i]!.src1DepDist != 0) with
              | true =>
                simp only [hDep, ↓reduceIte] at hF
                cases hHb : (!(k == i - 1 || reachB initHbTbl k (i - 1))) with
                | false => simp only [syncStateSetDep, hHb, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
                | true =>
                  simp only [syncStateSetDep, hHb, ↓reduceIte] at hF
                  rw [syncStateApplyWait_preserves_true _ _ _ _ _ _ _ rfl] at hF; cases hF
              | false =>
                simp only [hDep, Bool.false_eq_true, ↓reduceIte] at hF ⊢
                cases hHb : (!(k == i - 1 || reachB initHbTbl k (i - 1))) with
                | false => rfl
                | true => simp only [hHb, ↓reduceIte] at hF ⊢; rw [syncStateApplyWait_changed_eq] at hF; exact hF
            | false =>
              simp only [hRf, Bool.false_eq_true, ↓reduceIte] at hF ⊢
              cases hDep : (initSyncs[i]!.src1DepKind != syncDramWantDepKind pre initFps[i]! i b) with
              | true =>
                simp only [hDep, ↓reduceIte] at hF
                rw [syncStateApplyWait_preserves_true _ _ _ _ _ _ _ rfl] at hF; cases hF
              | false =>
                simp only [hDep, Bool.false_eq_true, ↓reduceIte] at hF ⊢
                rw [syncStateApplyWait_changed_eq] at hF; exact hF
          | false =>
            simp only [hNeS, Bool.false_eq_true, ↓reduceIte] at hF ⊢
            cases hPe : (initFps[i]!.engine == .pe && b.port == .src2Dma) <;>
              simp only [hPe, Bool.false_eq_true, ↓reduceIte] at hF ⊢ <;>
              (rw [syncStateApplyWait_changed_eq] at hF; exact hF)

private theorem syncL2PairStepSt_false_imp_old
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i k : Nat) (hiLt : i < pre.size)
    (a b : VerifiedL2Access) :
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    let st0 : SyncStepState := { syncs := initSyncs, fps := fps, hbTbl := tbls.1, hblTbl := tbls.2, changed := false }
    (syncL2PairStepSt pre fps lats.1 lats.2 i k a b st0).changed = false →
    (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (initSyncs, false)).2 = false := by
  intro fps tbls lats st0 hF
  unfold syncL2PairStepSt at hF
  unfold syncL2PairStep
  dsimp only [st0] at hF ⊢
  cases hC : ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) with
  | false => rfl
  | true =>
    simp only [hC, ↓reduceIte] at hF ⊢
    cases hSat : (!syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b) with
    | false => rfl
    | true =>
      simp only [hSat, ↓reduceIte] at hF ⊢
      cases hPe : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) with
      | true =>
        simp only [hPe, ↓reduceIte] at hF ⊢
        rw [syncStateApplyWait_changed_eq] at hF; exact hF
      | false =>
        simp only [hPe, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hNeComp : (fps[i]!.engine == .ne && fps[i]!.isNeCompute && fps[i]!.sync.hasSrc1Dma &&
                         b.role != .resStage && b.role != .resL2) with
        | false =>
          simp only [hNeComp, Bool.false_eq_true, ↓reduceIte] at hF ⊢
          rw [syncStateApplyWait_changed_eq] at hF; exact hF
        | true =>
          simp only [hNeComp, ↓reduceIte] at hF ⊢
          have hLiftTrue : ∀ (st : SyncStepState), st.changed = true →
              (if (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true then
                syncStateApplyWait pre lats.2 false k i fps[k]!.engine st
              else st).changed = true := fun st hT => by
            cases (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
            | false => exact hT
            | true => exact syncStateApplyWait_preserves_true pre lats.2 false k i fps[k]!.engine st hT
          cases hDep : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
          | true =>
            simp only [hDep, ↓reduceIte] at hF
            have hT2 : (if (!(k == i - 1 || reachB (syncStateSetDep st0 i 1 0).hbTbl k (i - 1))) = true then
                syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine (syncStateSetDep st0 i 1 0)
              else syncStateSetDep st0 i 1 0).changed = true := by
              cases (!(k == i - 1 || reachB (syncStateSetDep st0 i 1 0).hbTbl k (i - 1))) with
              | false => rfl
              | true => exact syncStateApplyWait_preserves_true pre lats.2 false k (i - 1) fps[k]!.engine (syncStateSetDep st0 i 1 0) rfl
            rw [hLiftTrue _ hT2] at hF; cases hF
          | false =>
            simp only [hDep, Bool.false_eq_true, ↓reduceIte] at hF ⊢
            cases hHb : (!(k == i - 1 || reachB tbls.1 k (i - 1))) with
            | false =>
              simp only [hHb, Bool.false_eq_true, ↓reduceIte] at hF ⊢
              cases hR : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
              | false => rfl
              | true =>
                simp only [hR, ↓reduceIte] at hF ⊢
                rw [syncStateApplyWait_changed_eq] at hF; exact hF
            | true =>
              simp only [hHb, ↓reduceIte] at hF ⊢
              have hW := syncStateApplyWait_monoSt false pre initSyncs k (i - 1)
                (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine st0 hInv
              have hPrevF : (syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine st0).changed = false := by
                cases hC : (syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine st0).changed with
                | false => rfl
                | true => rw [hLiftTrue _ hC] at hF; cases hF
              have hStEq : syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine st0 = st0 :=
                hW.2 rfl hPrevF
              have hPrevOldF : (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine (initSyncs, false)).2 = false := by
                have hChEq := syncStateApplyWait_changed_eq pre lats.2 false k (i - 1) fps[k]!.engine st0
                exact hChEq.symm.trans hPrevF
              have hEqPrev : applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine (initSyncs, false) = (initSyncs, false) := by
                have hM := applyWaitAndCascade_monoStep pre fps tbls.1 lats.2
                  (fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t (buildSyncFootprints_size pre initSyncs ▸ ht))
                  syncSetSrc1Wait k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine
                  (setSrcWait_monoStep false pre (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
                  initSyncs false hInv
                exact Prod.ext (hM.2.2.2.2.2 rfl hPrevOldF) hPrevOldF
              rw [hStEq] at hF
              rw [hEqPrev]
              cases hR : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
              | false => rfl
              | true =>
                simp only [hR, ↓reduceIte] at hF ⊢
                rw [syncStateApplyWait_changed_eq] at hF; exact hF

/-- Core analysis of `syncStep`: simultaneously establishes monotonicity/invariant preservation AND
    extracts per-element witness equations when `changed = false`. -/
private theorem syncStep_core
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs) :
    (let (nextSyncs, changed) := syncStep pre donations initSyncs
     SyncLoopInv pre nextSyncs ∧
     SyncStepMono pre initSyncs nextSyncs ∧
     syncProgressMeasure pre initSyncs ≤ syncProgressMeasure pre nextSyncs ∧
     (changed = true → syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre nextSyncs) ∧
     (changed = false → nextSyncs = initSyncs)) ∧
    ((syncStep pre donations initSyncs).2 = false →
      let fps := buildSyncFootprints pre initSyncs
      let tbls := buildHBReachTables fps
      let lats := vLatestEngArrays fps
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
  let st0 : SyncStepState := { syncs := initSyncs, fps := fps, hbTbl := tbls.1, hblTbl := tbls.2, changed := false }
  let gDram := fun (i k : Nat) st =>
    fps[k]!.dramAccesses.toList.foldl (fun st2 a =>
      fps[i]!.dramAccesses.toList.foldl (fun st3 b =>
        syncDramPairStepSt pre fps lats.2 i k a b st3) st2) st
  let gL2 := fun (i k : Nat) st =>
    fps[k]!.l2Accesses.toList.foldl (fun st2 a =>
      fps[i]!.l2Accesses.toList.foldl (fun st3 b =>
        syncL2PairStepSt pre fps lats.1 lats.2 i k a b st3) st2) st
  let gK := fun (i : Nat) st =>
    (List.range' 0 i 1).foldl (fun st1 kRev =>
      let k := i - 1 - kRev
      syncDonationPairStepSt pre donations fps lats.2 i k (gL2 i k (gDram i k st1))) st
  let gDon := fun (i : Nat) st =>
    donations.toList.foldl (fun st1 d => syncDonationStepSt pre lats.2 i d st1) st
  have hDramMono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) k (hki : k < i) =>
    foldl2_syncMonoSt pre fps[k]!.dramAccesses.toList fps[i]!.dramAccesses.toList
      (syncDramPairStepSt pre fps lats.2 i k)
      (fun a ha b hb => syncDramPairStepSt_monoSt pre donations initSyncs hValid i k hki hiLt a b ha hb)
  have hL2Mono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) k (_ : k < i) =>
    foldl2_syncMonoSt pre fps[k]!.l2Accesses.toList fps[i]!.l2Accesses.toList
      (syncL2PairStepSt pre fps lats.1 lats.2 i k) fun a _ b _ => by
        unfold syncL2PairStepSt; dsimp only
        refine monoStepSt_if_id _ fun _ =>
          monoStepSt_if_st_id _ <|
            monoStepSt_ite _
              (fun _ => syncStateApplyWait_monoSt true pre initSyncs k i hiLt fps[k]!.engine)
              (fun _ => monoStepSt_ite _ (fun hNeComp => ?_)
                (fun _ => syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine))
        simp only [Bool.and_eq_true] at hNeComp
        have hiNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeComp; exact engine_beq_eq hNeComp.1.1.1.1
        have hiComp : pre[i]!.task.isNeCompute = true := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeComp; exact hNeComp.1.1.1.2
        have hDep0 := setNeCompDep_monoSt pre i hiLt hiNe hiComp
        have hS2 := syncMonoSt_comp hDep0 <| monoStepSt_if_st_id (fun st => !(k == i - 1 || reachB st.hbTbl k (i - 1)))
          (syncStateApplyWait_monoSt false pre initSyncs k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
        exact syncMonoSt_comp hS2 <| monoStepSt_if_id _ fun _ =>
          syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine
  have hDPMono := fun i (hiLt : i < pre.size) k => by
    show MonoStepSt pre (syncDonationPairStepSt pre donations fps lats.2 i k)
    unfold syncDonationPairStepSt
    exact monoStepSt_if_id _ fun _ =>
      monoStepSt_if_st_id _
        (syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine)
  have hKMono : ∀ i (hi1 : 1 ≤ i) (hiLt : i < pre.size),
      MonoStepSt pre (gK i) ∧
      (∀ st, SyncLoopInv pre st.syncs → st.changed = false → (gK i st).changed = false →
        ∀ k < i,
          (∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
            (syncDramPairStepSt pre fps lats.2 i k a b st).changed = false) ∧
          (∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
            (syncL2PairStepSt pre fps lats.1 lats.2 i k a b st).changed = false) ∧
          (syncDonationPairStepSt pre donations fps lats.2 i k st).changed = false) := by
    intro i hi1 hiLt
    have hLoop := foldl_syncMonoSt pre
      (fun kRev st =>
        let k := i - 1 - kRev
        syncDonationPairStepSt pre donations fps lats.2 i k (gL2 i k (gDram i k st)))
      (List.range' 0 i 1) fun kRev hkRev => by
        have hkRevLt : kRev < i := Nat.zero_add i ▸ (List.mem_range'_1.mp hkRev).2
        have hki : i - 1 - kRev < i := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1) Nat.zero_lt_one)
        exact syncMonoSt_comp (syncMonoSt_comp (hDramMono i hi1 hiLt _ hki).1 (hL2Mono i hi1 hiLt _ hki).1) (hDPMono i hiLt _)
    refine ⟨hLoop.1, fun st hs hStF hF k hki => ?_⟩
    let kRev := i - 1 - k
    have hkRevLt : kRev < i := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1) Nat.zero_lt_one)
    have hkEq : i - 1 - kRev = k := by omega
    have hAll3 := hLoop.2 st hs hStF hF kRev (List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hkRevLt⟩)
    dsimp only at hAll3; rw [hkEq] at hAll3
    have hD := hDramMono i hi1 hiLt k hki
    have hL := hL2Mono i hi1 hiLt k hki
    have hDL := syncMonoSt_comp hD.1 hL.1
    obtain ⟨hFDL, hFDP⟩ := monoStepSt_comp_false_imp hDL (hDPMono i hiLt k) hs hStF hAll3
    obtain ⟨hFD, hFL⟩ := monoStepSt_comp_false_imp hD.1 hL.1 hs hStF hFDL
    exact ⟨hD.2 st hs hStF hFD, hL.2 st hs hStF hFL, hFDP⟩
  have hDonMono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) =>
    foldl_syncMonoSt pre (syncDonationStepSt pre lats.2 i) donations.toList fun d _ => by
      unfold syncDonationStepSt
      exact monoStepSt_if_id _ fun _ =>
        monoStepSt_if_st_id _
          (syncStateApplyWait_monoSt false pre initSyncs d.lastReadTask i hiLt pre[d.lastReadTask]!.task.engine)
  have hAll := foldl_syncMonoSt pre (fun i st => gDon i (gK i st)) (List.range' 1 (pre.size - 1) 1) fun i hi => by
    obtain ⟨hi1, hiLt⟩ := mem_range'_1_sub_1_lt hi
    exact syncMonoSt_comp (hKMono i hi1 hiLt).1 (hDonMono i hi1 hiLt).1
  have hEq : syncStep pre donations initSyncs =
      let st := (List.range' 1 (pre.size - 1) 1).foldl (fun st i => gDon i (gK i st)) st0
      (st.syncs, st.changed) :=
    syncStep_eq_loop pre donations initSyncs
  have hRes : MonoStepRes pre initSyncs false (syncStep pre donations initSyncs) :=
    hEq.symm ▸ (hAll.1 st0 hInv).1
  have hMemRange : ∀ i, 1 ≤ i → i < pre.size → i ∈ List.range' 1 (pre.size - 1) 1 := fun i hi1 hiLt =>
    List.mem_range'_1.mpr ⟨hi1, by rw [Nat.add_sub_cancel' (Nat.le_trans hi1 (Nat.le_of_lt hiLt))]; exact hiLt⟩
  refine ⟨⟨hRes.1, hRes.2.1, hRes.2.2.1, fun hT => hRes.2.2.2.2.1 rfl hT, fun hF => hRes.2.2.2.2.2 rfl hF⟩,
    fun hF => ⟨?_, ?_⟩⟩
  · intro i hi1 hiLt k hki
    have hFoldF : ((List.range' 1 (pre.size - 1) 1).foldl (fun st i => gDon i (gK i st)) st0).changed = false := by
      have h2 := congrArg Prod.snd hEq; dsimp only at h2; rw [← h2]; exact hF
    have hOutF := hAll.2 st0 hInv rfl hFoldF i (hMemRange i hi1 hiLt)
    have hKi := hKMono i hi1 hiLt
    obtain ⟨hDramF, hL2F, hDPF⟩ := hKi.2 st0 hInv rfl
      (monoStepSt_comp_false_imp hKi.1 (hDonMono i hi1 hiLt).1 hInv rfl hOutF).1 k hki
    refine ⟨fun a ha b hb => syncDramPairStepSt_false_imp_old pre fps tbls.1 tbls.2 lats.2 initSyncs i k a b (hDramF a ha b hb),
      fun a ha b hb => syncL2PairStepSt_false_imp_old pre initSyncs hInv i k hiLt a b (hL2F a ha b hb), ?_⟩
    unfold syncDonationPairStepSt at hDPF; unfold syncDonationPairStep; dsimp only [st0] at hDPF ⊢
    cases hConf : syncDonationPairConflict donations fps[k]! fps[i]! with
    | false => rfl
    | true =>
      simp only [hConf, ↓reduceIte] at hDPF ⊢
      cases hHb : (!reachB tbls.1 k i) with
      | false => rfl
      | true => simp only [hHb, ↓reduceIte] at hDPF ⊢; rw [syncStateApplyWait_changed_eq] at hDPF; exact hDPF
  · intro i hi1 hiLt d hd
    have hFoldF : ((List.range' 1 (pre.size - 1) 1).foldl (fun st i => gDon i (gK i st)) st0).changed = false := by
      have h2 := congrArg Prod.snd hEq; dsimp only at h2; rw [← h2]; exact hF
    have hOutF := hAll.2 st0 hInv rfl hFoldF i (hMemRange i hi1 hiLt)
    have hDi := hDonMono i hi1 hiLt
    have hDF := hDi.2 st0 hInv rfl (monoStepSt_comp_false_imp (hKMono i hi1 hiLt).1 hDi.1 hInv rfl hOutF).2 d hd
    unfold syncDonationStepSt at hDF; unfold syncDonationStep; dsimp only [st0] at hDF ⊢
    cases hMatch : (d.firstWriteTask == i && decide (d.lastReadTask < i)) with
    | false => rfl
    | true =>
      simp only [hMatch, ↓reduceIte] at hDF ⊢
      cases hSat : (!syncDonationSatisfied tbls.1 d) with
      | false => rfl
      | true => simp only [hSat, ↓reduceIte] at hDF ⊢; rw [syncStateApplyWait_changed_eq] at hDF; exact hDF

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
  (syncStep_core pre donations initSyncs hValid hInv).1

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
  obtain ⟨hMono, hWit⟩ := syncStep_core pre donations initSyncs hValid hInv
  dsimp only
  suffices hCh : (syncStep pre donations initSyncs).2 = true by
    exact ⟨hMono.1, hCh, hMono.2.2.2.1 hCh⟩
  cases hC : (syncStep pre donations initSyncs).2 with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨hWitK, hWitD⟩ := hWit hC
    clear hMono hWit hC
    unfold syncStateConverged at hNotConv
    extract_lets -underBinder +onlyGivenNames fps at hNotConv
    dsimp -zetaDelta only at hNotConv
    have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
    rcases Bool.and_eq_false_iff.mp hNotConv with hTasksF | hDonsF
    · clear hNotConv hWitD
      obtain ⟨i, hiSz, hiF⟩ := syncAllLt_false_exists _ fps.size hTasksF; clear hTasksF
      have hiLt : i < pre.size := hFpsSz ▸ hiSz
      have hiPos : 1 ≤ i := by cases i with | zero => cases hiF | succ _ => exact Nat.succ_pos _
      rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hiPos), bool_ite_f] at hiF
      obtain ⟨k, hki, hkF⟩ := syncAllLt_false_exists _ i hiF; clear hiF
      rcases Bool.and_eq_false_iff.mp hkF with hDLF | hDonPairF
      · clear hkF
        rcases Bool.and_eq_false_iff.mp hDLF with hDramF | hL2F
        · clear hDLF
          obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.dramAccesses.size hDramF; clear hDramF
          obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.dramAccesses.size hiaF; clear hiaF
          obtain ⟨hConf, hibF⟩ := bool_ite_true_eq_false hibF
          have haMem := getElem!_pos fps[k]!.dramAccesses ia hia ▸ Array.getElem_mem_toList hia
          have hbMem := getElem!_pos fps[i]!.dramAccesses ib hib ▸ Array.getElem_mem_toList hib
          have hT := syncDramPairStep_progress pre donations initSyncs hValid hInv i k hki hiLt _ _ haMem hbMem hConf hibF
          have hF := (hWitK i hiPos hiLt k hki).1 _ haMem _ hbMem
          rw [hT] at hF; cases hF
        · clear hDLF
          obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.l2Accesses.size hL2F; clear hL2F
          obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.l2Accesses.size hiaF; clear hiaF
          obtain ⟨hConf, hibF⟩ := bool_ite_true_eq_false hibF
          have hT := syncL2PairStep_progress pre initSyncs hInv i k hki hiLt _ _ hConf hibF
          have hF := (hWitK i hiPos hiLt k hki).2.1 _ (getElem!_pos fps[k]!.l2Accesses ia hia ▸ Array.getElem_mem_toList hia)
            _ (getElem!_pos fps[i]!.l2Accesses ib hib ▸ Array.getElem_mem_toList hib)
          rw [hT] at hF; cases hF
      · clear hkF
        obtain ⟨hConf, hDonPairF⟩ := bool_ite_true_eq_false hDonPairF
        have hT := syncDonationPairStep_progress pre donations initSyncs hInv i k hki hiLt hConf hDonPairF
        have hF := (hWitK i hiPos hiLt k hki).2.2
        rw [hT] at hF; cases hF
    · clear hNotConv hWitK
      obtain ⟨di, hdi, hdiF⟩ := syncAllLt_false_exists _ donations.size hDonsF; clear hDonsF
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
  apply Array.ext (by rw [buildSyncFootprints_size, cleanupFootprints_size, buildSyncFootprints_size])
  intro i hi1 hi2
  have hiPre : i < pre.size := buildSyncFootprints_size pre _ ▸ hi1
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
    (_hNoS2 : fps[i]!.sync.src2HandoffNe = false)
    (a b : VerifiedL2Access)
    (hPair : syncL2PairSatisfied fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i a b = true) :
    syncL2PairSatisfied (cleanupFootprints fps) (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i a b = true := by
  unfold syncL2PairSatisfied vL2PairOrdered vSrc2Wait5 vSrc1Wait5 vSrc1Wait22 vSrc2Wait22 vNeComputeSrc1Barrier at hPair ⊢
  dsimp only at hPair ⊢
  let hbEq := fun x y => x == y || reachB (buildHBReachTables fps).1 x y
  rw [cleanupFootprints_vSrcWait5 fps (hbEq k) TaskSyncInfo.src2WaitNe5 (fun _ => rfl) k i hki hi,
      cleanupFootprints_vSrc2Kind fps hbEq k i hi,
      cleanupFootprints_vSrcWait5 fps (hbEq k) TaskSyncInfo.src1WaitNe5 (fun _ => rfl) k i hki hi,
      cleanupFootprints_getElem! fps i hi, cleanupFootprints_getElem! fps k (Nat.lt_trans hki hi)]
  dsimp only [cleanupRedundantHandoffs]
  by_cases hB1 : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = true
  · simp only [hB1, ↓reduceIte] at hPair ⊢; exact hPair
  · have hB1F := Bool.eq_false_iff.mpr hB1
    simp only [hB1F, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
    by_cases hNC : (fps[i]!.engine == .ne && fps[i]!.isNeCompute && fps[i]!.sync.hasSrc1Dma &&
        b.role != .resStage && b.role != .resL2) = true
    · simp only [hNC, ↓reduceIte] at hPair ⊢; exact hPair
    · have hNCF := Bool.eq_false_iff.mpr hNC
      simp only [hNCF, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
      by_cases hB2 : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true
      · simp only [hB2, ↓reduceIte] at hPair ⊢; exact hPair
      · have hB2F := Bool.eq_false_iff.mpr hB2
        simp only [hB2F, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
        by_cases hB3 : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) = true
        · simp only [hB3, ↓reduceIte] at hPair ⊢; exact hPair
        · have hB3F := Bool.eq_false_iff.mpr hB3
          simp only [hB3F, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
          simp only [Bool.or_eq_true] at hPair ⊢
          rcases hPair with hHbl | hHo3
          · exact Or.inl hHbl
          · cases hW22 : fps[i]!.sync.src1WaitPe22 with
            | false =>
              exact Or.inr (by simpa only [hW22, Bool.not_false, Bool.and_true] using hHo3)
            | true =>
              exact Or.inl (hbl_reach_of_latest_and_wait fps .pe k i hi (vLatestEngArrays fps).2[i]!
                ((Bool.and_eq_true _ _).mp hHo3).2 ((vLatestEngArrays_spec_local fps).2.2.2 i hi)
                (fun j hji _ hjPe => waitPe22_implies_hbl_all_prior_pe fps j i hji hi hjPe hW22))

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
  unfold syncStateConverged at hConv ⊢
  extract_lets -underBinder +onlyGivenNames fps at hConv
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre syncs
  rw [buildSyncFootprints_map_cleanup pre syncs hSz]
  extract_lets -underBinder +onlyGivenNames fpsC
  dsimp -zetaDelta only at hConv ⊢
  rw [show buildHBReachTables fpsC = buildHBReachTables fps from cleanupFootprints_preserves_buildHBReachTables fps,
      show vLatestEngArrays fpsC = vLatestEngArrays fps from cleanupFootprints_vLatestEngArrays fps,
      show fpsC.size = fps.size from cleanupFootprints_size fps]
  obtain ⟨hConvTasks, hConvDons⟩ := (Bool.and_eq_true _ _).mp hConv
  refine (Bool.and_eq_true _ _).mpr ⟨?_, hConvDons⟩
  refine syncAllLt_imp hConvTasks fun i hiFps hiOld => ?_
  have hiPre : i < pre.size := hFpsSz ▸ hiFps
  cases hI0 : (i == 0) with
  | true => rfl
  | false =>
    rw [bool_ite_f]; rw [hI0, bool_ite_f] at hiOld
    refine syncAllLt_imp hiOld fun k hki hkOld => ?_
    have hkFps : k < fps.size := Nat.lt_trans hki hiFps
    obtain ⟨hDL, hDon⟩ := (Bool.and_eq_true _ _).mp hkOld
    obtain ⟨hDramOld, hL2Old⟩ := (Bool.and_eq_true _ _).mp hDL
    rw [show fpsC[k]! = { fps[k]! with sync := cleanupRedundantHandoffs fps[k]!.sync } from cleanupFootprints_getElem! fps k hkFps,
        show fpsC[i]! = { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync } from cleanupFootprints_getElem! fps i hiFps]
    dsimp -zetaDelta only
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, hDon⟩
    · refine syncAllLt_imp hDramOld fun ia _ hia => syncAllLt_imp hia fun ib _ hPair =>
        bool_ite_imp hPair fun _ hSat => ?_
      rw [cleanupFootprints_syncDramPairSatisfied pre fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i hki hiFps]; exact hSat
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
    dsimp only [innerStep]
    cases (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi)
    · exact h
    · rfl
  let outerStep := fun (j : Nat) (r : Option Nat) =>
    pre[j]!.dramAccesses.toList.foldl (fun r2 x => innerStep j x r2) r
  unfold latestScratchWriterBefore
  dsimp only [Id.run, bind, pure]
  rw [forIn_range0_id_eq_foldl (g := outerStep) rfl fun j r =>
    congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun x r2 => by
      dsimp only [innerStep]
      cases (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi) <;> rfl)]
  refine foldl_option_isSome outerStep
    (fun j o h => foldl_option_isSome (innerStep j) (hInnerPres j) _ o (Or.inl h))
    (List.range' 0 i 1) none (Or.inr ⟨k, List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hki⟩, fun o' => ?_⟩)
  refine foldl_option_isSome (innerStep k) (hInnerPres k) pre[k]!.dramAccesses.toList o' (Or.inr ⟨a, haMem, fun _ => ?_⟩)
  have hCond : (a.resource == .scratch && a.isWrite && intervalsOverlap a.lo a.hi lo hi) = true := by
    rw [hRes, hW]; exact hOv
  dsimp only [innerStep]; rw [hCond]; rfl

private theorem cleanupLoop_eq_map (n : Nat) (syncs : Array TaskSyncInfo) (hSz : syncs.size = n) :
    forIn (m := Id) [:n] syncs (fun i s =>
      pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
    syncs.map cleanupRedundantHandoffs := by
  let g := fun (i : Nat) (s : Array TaskSyncInfo) => s.set! i (cleanupRedundantHandoffs s[i]!)
  have hFold : forIn (m := Id) [:n] syncs (fun i s =>
      pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
      (List.range' 0 n 1).foldl (fun s i => g i s) syncs :=
    forIn_range0_id_eq_foldl (g := g) rfl (fun _ _ => rfl)
  rw [hFold]
  have hAux : ∀ (k : Nat), k ≤ n →
      let res := (List.range' 0 k 1).foldl (fun s i => g i s) syncs
      res.size = n ∧ ∀ j < n, res[j]! = if j < k then cleanupRedundantHandoffs syncs[j]! else syncs[j]! := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hSz, fun _ _ => (ite_eq_right (Nat.not_lt_zero _)).symm⟩
    | succ m ih =>
      intro hm
      dsimp only; rw [foldl_range'_succ_snoc, Nat.zero_add]
      obtain ⟨hSzM, hGetM⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨by rw [Array.size_set!]; exact hSzM, fun j hj => ?_⟩
      by_cases hEq : j = m
      · subst hEq; rw [Array.getElem!_set!_self _ j _ (hSzM.symm ▸ hj), hGetM j hj,
          ite_eq_right (Nat.lt_irrefl j), ite_eq_left (Nat.lt_succ_self j)]
      · rw [Array.getElem!_set!_ne _ m j _ (Ne.symm hEq), hGetM j hj]
        by_cases hjm : j < m
        · rw [ite_eq_left hjm, ite_eq_left (Nat.lt_succ_of_lt hjm)]
        · rw [ite_eq_right hjm, ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hjm) (Ne.symm hEq))))]
  obtain ⟨hSzN, hGetN⟩ := hAux n (Nat.le_refl n)
  apply Array.ext (by rw [hSzN, Array.size_map, hSz])
  intro j hj1 _
  have hjn : j < n := hSzN ▸ hj1
  rw [← getElem!_pos _ j hj1, hGetN j hjn, ite_eq_left hjn,
      Array.getElem_map, ← getElem!_pos syncs j (hSz.symm ▸ hjn)]

private def SyncBaseInv (pre : Array PreparedEmitTask) (s : Array TaskSyncInfo) : Prop :=
  s.size = pre.size ∧
  (∀ i < pre.size, s[i]!.hasSrc1Dma = pre[i]!.hasSrc1Dma) ∧
  (∀ i < pre.size, s[i]!.hasSrc2Dma = pre[i]!.hasSrc2Dma) ∧
  (∀ i < pre.size, s[i]!.src2HandoffNe = false)

private theorem syncBaseInv_set! {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo}
    {i : Nat} {v : TaskSyncInfo} (hB : SyncBaseInv pre s) (hi : i < pre.size)
    (h1 : v.hasSrc1Dma = s[i]!.hasSrc1Dma) (h2 : v.hasSrc2Dma = s[i]!.hasSrc2Dma)
    (h3 : v.src2HandoffNe = s[i]!.src2HandoffNe) :
    SyncBaseInv pre (s.set! i v) :=
  let hiS : i < s.size := hB.1 ▸ hi
  ⟨by rw [Array.size_set!]; exact hB.1,
   fun j hj => (array_set!_eq hiS TaskSyncInfo.hasSrc1Dma h1 j).trans (hB.2.1 j hj),
   fun j hj => (array_set!_eq hiS TaskSyncInfo.hasSrc2Dma h2 j).trans (hB.2.2.1 j hj),
   fun j hj => (array_set!_eq hiS TaskSyncInfo.src2HandoffNe h3 j).trans (hB.2.2.2 j hj)⟩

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

private def Phase2InnerRes (pre : Array PreparedEmitTask) (i : Nat)
    (bs : List VerifiedDramAccess) (s res : Array TaskSyncInfo) : Prop :=
  SyncBaseInv pre res ∧
  (∀ j, j ≠ i → res[j]! = s[j]!) ∧
  ((s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
  ((s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2) ∧
  (∀ b ∈ bs, b.resource = .scratch → b.isWrite = false →
    (latestScratchWriterBefore pre i b.lo b.hi).isSome = true →
    (b.port = .src1Dma → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
    (b.port = .src2Dma → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2))

private theorem syncPhase2Step_spec (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (b : VerifiedDramAccess) (s : Array TaskSyncInfo) (hB : SyncBaseInv pre s) :
    Phase2InnerRes pre i [b] s (syncPhase2Step pre i b s) := by
  unfold syncPhase2Step
  cases hSc : (b.resource == .scratch && !b.isWrite) with
  | false =>
    rw [bool_ite_f]
    exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' hR hW _ => by cases List.mem_singleton.mp hb'; rw [hR, hW] at hSc; cases hSc⟩
  | true =>
    rw [bool_ite_t]
    cases hLat : latestScratchWriterBefore pre i b.lo b.hi with
    | none =>
      exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' _ _ hSome => by cases List.mem_singleton.mp hb'; rw [hLat] at hSome; cases hSome⟩
    | some j =>
      dsimp only
      let dk := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
      have hDk12 : dk = 1 ∨ dk = 2 := by
        dsimp only [dk]; cases (pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi) <;>
          first | exact Or.inr rfl | exact Or.inl rfl
      cases hPort : b.port with
      | src1Dma | src2Dma =>
        have hSetRes : ∀ (v : TaskSyncInfo), SyncBaseInv pre (s.set! i v) →
            ((s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → v.src1DepKind = 1 ∨ v.src1DepKind = 2) →
            ((s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → v.src2DepKind = 1 ∨ v.src2DepKind = 2) →
            (b.port = .src1Dma → v.src1DepKind = 1 ∨ v.src1DepKind = 2) →
            (b.port = .src2Dma → v.src2DepKind = 1 ∨ v.src2DepKind = 2) →
            Phase2InnerRes pre i [b] s (s.set! i v) := fun v hv hDk1 hDk2 hB1 hB2 => by
          have hSelf := Array.getElem!_set!_self s i v (hB.1 ▸ hi)
          exact ⟨hv, fun j hj => Array.getElem!_set!_ne s i j _ (Ne.symm hj),
            fun h => by rw [hSelf]; exact hDk1 h, fun h => by rw [hSelf]; exact hDk2 h,
            fun b' hb' _ _ _ => by cases List.mem_singleton.mp hb'; exact ⟨fun hp => by rw [hSelf]; exact hB1 hp, fun hp => by rw [hSelf]; exact hB2 hp⟩⟩
        first
        | exact hSetRes _ (syncBaseInv_set! hB hi rfl rfl rfl) (fun _ => hDk12) id (fun _ => hDk12) (fun hp => by rw [hPort] at hp; cases hp)
        | exact hSetRes _ (syncBaseInv_set! hB hi rfl rfl rfl) id (fun _ => hDk12) (fun hp => by rw [hPort] at hp; cases hp) (fun _ => hDk12)
      | resDma | kernel | lut =>
        exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' _ _ _ => by
          cases List.mem_singleton.mp hb'
          exact ⟨(fun hp => by rw [hPort] at hp; cases hp), (fun hp => by rw [hPort] at hp; cases hp)⟩⟩

private theorem syncPhase2Inner_spec (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (bs : List VerifiedDramAccess) :
    ∀ (s : Array TaskSyncInfo), SyncBaseInv pre s →
      Phase2InnerRes pre i bs s (syncPhase2Inner pre i bs s) := by
  induction bs with
  | nil => intro s hB; exact ⟨hB, fun _ _ => rfl, id, id, fun _ h => by cases h⟩
  | cons hd tl ih =>
    intro s hB
    have r1 := syncPhase2Step_spec pre i hi hd s hB
    have r2 := ih (syncPhase2Step pre i hd s) r1.1
    refine ⟨r2.1, fun j hj => (r2.2.1 j hj).trans (r1.2.1 j hj),
      fun h => r2.2.2.1 (r1.2.2.1 h), fun h => r2.2.2.2.1 (r1.2.2.2.1 h), fun b hb hR hW hSome => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hmem
    · obtain ⟨h1, h2⟩ := r1.2.2.2.2 b List.mem_cons_self hR hW hSome
      exact ⟨fun hp => r2.2.2.1 (h1 hp), fun hp => r2.2.2.2.1 (h2 hp)⟩
    · exact r2.2.2.2.2 b hmem hR hW hSome

private def PeScratchSeededAt (pre : Array PreparedEmitTask) (i : Nat) (si : TaskSyncInfo) : Prop :=
  pre[i]!.task.engine = .pe →
  ∀ k < i, ∀ a ∈ pre[k]!.dramAccesses.toList, ∀ b ∈ pre[i]!.dramAccesses.toList,
    a.resource = .scratch → b.resource = .scratch → a.isWrite = true → b.isWrite = false →
    vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
    (b.port = .src1Dma → si.src1DepKind = 1 ∨ si.src1DepKind = 2) ∧
    (b.port = .src2Dma → si.src2DepKind = 1 ∨ si.src2DepKind = 2)

private theorem syncPhase2_establishes_loopInv (pre : Array PreparedEmitTask) (s1 : Array TaskSyncInfo)
    (hBase1 : SyncBaseInv pre s1) :
    let p2Step := fun i syncs =>
      if pre[i]!.task.engine == .pe then syncPhase2Inner pre i pre[i]!.dramAccesses.toList syncs else syncs
    SyncLoopInv pre ((List.range' 1 (pre.size - 1) 1).foldl (fun syncs i => p2Step i syncs) s1) := by
  intro p2Step
  have hP2List : ∀ (m : Nat), m ≤ pre.size - 1 →
      let res := (List.range' 1 m 1).foldl (fun syncs i => p2Step i syncs) s1
      SyncBaseInv pre res ∧ ∀ i, 1 ≤ i → i < 1 + m → PeScratchSeededAt pre i res[i]! := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hBase1, fun _ hi1 hiLt => absurd hiLt (Nat.not_lt.mpr hi1)⟩
    | succ r ih =>
      intro hr
      dsimp only; rw [foldl_range'_succ_snoc]
      obtain ⟨hBr, hSeedR⟩ := ih (Nat.le_of_succ_le hr)
      have hIdxLt : 1 + r < pre.size := by
        cases h : pre.size with
        | zero => rw [h] at hr; cases hr
        | succ p => rw [h] at hr; rw [Nat.add_comm 1 r]; exact Nat.lt_succ_of_le hr
      dsimp only [p2Step]
      cases hPe : (pre[1 + r]!.task.engine == .pe) with
      | true =>
        rw [bool_ite_t]
        have rIn := syncPhase2Inner_spec pre (1 + r) hIdxLt pre[1 + r]!.dramAccesses.toList _ hBr
        refine ⟨rIn.1, fun i hi1 hiLt => ?_⟩
        by_cases hEq : i = 1 + r
        · subst hEq; exact fun _ k hki a ha b hb hRa hRb hAW hBW hOv =>
            rIn.2.2.2.2 b hb hRb hBW (latestScratchWriterBefore_isSome pre (1 + r) k b.lo b.hi hki a ha hRa hAW hOv)
        · rw [rIn.2.1 i hEq]; exact hSeedR i hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hiLt) hEq)
      | false =>
        rw [bool_ite_f]
        refine ⟨hBr, fun i hi1 hiLt => ?_⟩
        by_cases hEq : i = 1 + r
        · subst hEq; intro hiPe; rw [hiPe] at hPe; cases hPe
        · exact hSeedR i hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hiLt) hEq)
  obtain ⟨hB2, hSeed2⟩ := hP2List (pre.size - 1) (Nat.le_refl _)
  exact ⟨hB2.1, hB2.2.1, hB2.2.2.1, hB2.2.2.2,
    fun i hi hiPe k hki =>
      have hi1 : 1 ≤ i := Nat.lt_of_le_of_lt (Nat.zero_le _) hki
      hSeed2 i hi1 (by rw [Nat.add_sub_cancel' (Nat.le_trans hi1 (Nat.le_of_lt hi))]; exact hi) hiPe k hki⟩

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
      if isBcastSrc1 || pre[prod]!.task.isMultiBatch || prodEng == .ne then
        if prodEng == .ne then syncs.set! i { syncs[i]! with src1WaitNe5 := true }
        else syncs.set! i { syncs[i]! with src1WaitPe22 := true }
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
      cases ((match pre[i]!.task.tilePlan with | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims | _ => false) ||
          pre[prod]!.task.isMultiBatch || pre[prod]!.task.engine == .ne)
      · cases (pre[prod]!.task.engine == .pe && latestEngineBefore pre .pe i == some prod)
        · exact hB
        · exact syncBaseInv_set! hB hi rfl rfl rfl
      · cases (pre[prod]!.task.engine == .ne) <;> exact syncBaseInv_set! hB hi rfl rfl rfl

private theorem cleanupMap_preserves_loopInv (pre : Array PreparedEmitTask)
    (s : Array TaskSyncInfo) (hInv : SyncLoopInv pre s) :
    SyncLoopInv pre (s.map cleanupRedundantHandoffs) := by
  have hMapGet : ∀ i < pre.size, (s.map cleanupRedundantHandoffs)[i]! = cleanupRedundantHandoffs s[i]! := fun i hi => by
    have hiS : i < s.size := hInv.sizeEq ▸ hi
    rw [getElem!_pos _ i (by rw [Array.size_map]; exact hiS), Array.getElem_map, ← getElem!_pos s i hiS]
  exact ⟨by rw [Array.size_map]; exact hInv.sizeEq,
    fun i hi => by rw [hMapGet i hi]; exact hInv.hasSrc1 i hi,
    fun i hi => by rw [hMapGet i hi]; exact hInv.hasSrc2 i hi,
    fun i hi => by rw [hMapGet i hi]; unfold cleanupRedundantHandoffs; rw [hInv.noSrc2HandoffNe i hi]; rfl,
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
    refine ⟨Array.size_ofFn, ?_, ?_, ?_⟩
    all_goals intro i hi; rw [getElem!_pos s0 i (Array.size_ofFn.symm ▸ hi)]; simp only [s0, Array.getElem_ofFn]
  let s1 : Array TaskSyncInfo := (List.range' 1 (n - 1) 1).foldl (fun syncs i => syncPhase1Step pre i syncs) s0
  have hBase1 : SyncBaseInv pre s1 :=
    foldl_inv (SyncBaseInv pre) (syncPhase1Step pre) (List.range' 1 (n - 1) 1) s0 hBase0 fun i hi a hBa =>
      syncPhase1Step_preserves_baseInv pre i (mem_range'_1_sub_1_lt hi).2 a hBa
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
        (Nat.lt_succ_of_le (Nat.le_trans (Nat.mul_le_mul_right n (Nat.le_succ_of_le (Nat.le_succ 6))) (Nat.le_succ _)))
    exact forIn_id_fixpoint_converges (SyncLoopInv pre) (syncProgressMeasure pre) (6 * n)
      (syncStateConverged pre donations) (syncStep pre donations)
      (fun s _ => syncProgressMeasure_le_6n pre s)
      (fun s hI hNC => syncStep_progress pre donations s hValid hI hNC)
      (8 * n + 2) 0 s2 hInv2 hBoundLt
  have hInv4 := cleanupMap_preserves_loopInv pre s3 hConv3.1
  have hConv4 := cleanupRedundantHandoffs_preserves_syncStateConverged pre donations s3
    hConv3.1.sizeEq hConv3.1.noSrc2HandoffNe hConv3.2
  have hCompEq : computeSynchronization pre donations = s3.map cleanupRedundantHandoffs := by
    have hSz3 := hConv3.1.sizeEq
    clear hBase0 hBase1 hInv2 hConv3 hInv4 hConv4 hValid
    rw [← cleanupLoop_eq_map n s3 hSz3]
    unfold computeSynchronization
    dsimp only [Id.run, s3, s2, s1, syncPhase1Step, syncPhase2Inner, syncPhase2Step, bind, pure]
    apply congrArg (fun x => forIn (m := Id) [:n] x _)
    apply congrArg (fun x => forIn (m := Id) [:8 * n + 2] x _)
    refine forIn_range_id_eq_foldl ?_ fun i syncs => ?_
    · refine forIn_range_id_eq_foldl rfl fun i syncs => ?_
      cases pre[i]!.src1Storage with
      | surface _ _ _ _ _ _ | dramScratch _ _ => rfl
      | l2 _ _ =>
        cases pre[i]!.src1L2Producer? with
        | none => rfl
        | some prod =>
          dsimp only
          cases pre[i]!.task.tilePlan <;>
            exact ite_yield_both
              (fun _ => ite_yield_both (fun _ => rfl) (fun _ => rfl))
              (fun _ => ite_yield_both (fun _ => rfl) (fun _ => rfl))
    · cases (pre[i]!.task.engine == .pe) with
      | false => rfl
      | true =>
        refine congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun b s => ?_)
        cases (b.resource == .scratch && !b.isWrite) with
        | false => rfl
        | true =>
          cases latestScratchWriterBefore pre i b.lo b.hi with
          | none => rfl
          | some _ => dsimp only; cases (b.port == .src1Dma) <;> first | rfl | (cases (b.port == .src2Dma) <;> rfl)
  dsimp only; rw [hCompEq]; exact ⟨hInv4, hConv4⟩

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
      rw [dite_eq_right (Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hd.symm))]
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
    have hDramMem : ∀ (t : Nat) (_ : t < pre.size) (idx : Nat) (_ : idx < fps[t]!.dramAccesses.size),
        fps[t]!.dramAccesses[idx]! ∈ pre[t]!.dramAccesses.toList := fun t ht idx hidx => by
      have hD : fps[t]!.dramAccesses = pre[t]!.dramAccesses :=
        congrArg VerifiedTaskFootprint.dramAccesses (buildSyncFootprints_getElem! pre _ t ht)
      rw [← hD, getElem!_pos fps[t]!.dramAccesses idx hidx]; exact Array.getElem_mem_toList hidx
    have haMem : a ∈ pre[k]!.dramAccesses.toList := hDramMem k hkPre ia hia
    have hbMem : b ∈ pre[i]!.dramAccesses.toList := hDramMem i hiPre ib hib
    have hKern : b.port = .kernel → a.isWrite = true ∧ fps[i]!.extProducerTask.isSome = true := fun hP => by
      obtain ⟨hAW, _, hpEq, _, _⟩ := hValid.kernelProducerValid i hiPre k hki a haMem b hbMem hResEq hConf.1.2 hConf.2 hP
      exact ⟨hAW, by rw [buildSyncFootprints_getElem! pre _ i hiPre]; dsimp only; rw [hpEq]; rfl⟩
    have hNeSrc1 : fps[i]!.engine = .ne → b.port = .src1Dma → a.isWrite = true ∧ fps[i]!.sync.hasSrc1Dma = true := by
      intro hEng hP
      have hPreNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre _ i hiPre] at hEng; exact hEng
      obtain ⟨hBW, hHas1⟩ := hValid.neSrc1ReadOnly i hiPre hPreNe b hbMem hP
      exact ⟨hConf.1.2.elim id (fun h2 => by rw [hBW] at h2; cases h2),
        by rw [buildSyncFootprints_getElem! pre _ i hiPre]; exact (hInv.hasSrc1 i hiPre).trans hHas1⟩
    rw [syncStateConverged_s1_s2_dram_ordered pre donations (computeSynchronization pre donations)
      hConv i hiPre k hki ia hia ib hib hResEq hConf.1.2 hConf.2 hKern hNeSrc1]
    clear hKern hNeSrc1 hDramMem
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bool_ite_except_ok fun hScRaw => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hScRaw
    have hResA := barResource_beq_eq hScRaw.1.1
    have hResB : b.resource = .scratch := hResEq.symm.trans hResA
    have hCkDep : ∀ (port : DramAccessPort) (dk : Nat),
        (b.port = port → dk = 1 ∨ dk = 2) → (b.port == port && !(dk == 1 || dk == 2)) = false := fun port dk h => by
      cases hp : (b.port == port) with | false => rfl | true => exact depKind_not_one_or_two_false (h (dramPort_beq_eq hp))
    have hCk1 := hCkDep .src1Dma fps[i]!.sync.src1DepKind fun hPort1 => by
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
        rw [hPort1, hFpsEng, hResB, hScRaw.1.2, hScRaw.2,
            show (DramAccessPort.src1Dma == DramAccessPort.kernel) = false from rfl, bool_ite_f] at hSat
        cases hComp : fps[i]!.isNeCompute with
        | true =>
          rw [hComp, show (Engine.ne == Engine.ne && true && DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
              bool_ite_t] at hSat
          exact Or.inl (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hSat).1).1)
        | false =>
          rw [hComp, show (Engine.ne == Engine.ne && false && DramAccessPort.src1Dma == DramAccessPort.src1Dma) = false from rfl,
              bool_ite_f,
              show (Engine.ne == Engine.ne && DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl, bool_ite_t,
              show (BarResource.scratch == BarResource.scratch && true && !false) = true from rfl, bool_ite_t] at hSat
          rw [beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hSat).1]
          exact syncDramWantDepKind_one_or_two pre fps[i]! i b
    have hCk2 := hCkDep .src2Dma fps[i]!.sync.src2DepKind fun hPort2 => by
      have hPe := hValid.src2OnlyOnPe i hiPre b hbMem hPort2
      rw [buildSyncFootprints_getElem! pre _ i hiPre]
      exact (hInv.peScratchSeeded i hiPre hPe k hki a haMem b hbMem hResA hResB hScRaw.1.2 hScRaw.2 hConf.2).2 hPort2
    change (if (b.port == .src1Dma && _) = true then _ else if (b.port == .src2Dma && _) = true then _ else _) = Except.ok ()
    rw [hCk1, hCk2]; rfl

end Vane.Proofs.Sync
