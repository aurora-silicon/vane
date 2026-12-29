module
public import Vane.Proofs.Verify.Basic

import all Vane.Verify
import Vane.Proofs.DmaView
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.View

private theorem collectDenseCoverages_sound (allCovs covs : List WriteCoverage) (acc : List (Nat × Nat))
    (hsub : ∀ c ∈ covs, c ∈ allCovs)
    (hacc : ∀ iv ∈ acc, ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) :
    ∀ iv ∈ collectDenseCoverages covs acc, ∀ x, iv.1 ≤ x → x < iv.2 →
      ∃ c ∈ allCovs, coversByte c x := by
  induction covs generalizing acc with
  | nil => exact hacc
  | cons c rest ih =>
    cases c with
    | dense lo hi =>
      unfold collectDenseCoverages
      apply ih _ (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      intro iv hiv x hx1 hx2
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceIte] at hiv
        cases hiv with
        | head => exact ⟨.dense lo hi, hsub _ List.mem_cons_self, hx1, hx2⟩
        | tail _ hm => exact hacc iv hm x hx1 hx2
      · simp only [hlt, ↓reduceIte] at hiv; exact hacc iv hiv x hx1 hx2
    | periodic _ _ _ _ | sparse => exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) hacc

private theorem insertInterval_pairwise (iv : Nat × Nat) (xs : List (Nat × Nat))
    (hpw : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertInterval iv xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons hd tl ih =>
    unfold insertInterval; rcases List.pairwise_cons.mp hpw with ⟨hhd, htlPw⟩
    by_cases hle : iv.1 ≤ hd.1
    · simp only [hle, ↓reduceIte]
      exact List.Pairwise.cons (fun y hy => by
        cases hy with | head => exact hle | tail _ htl => exact Nat.le_trans hle (hhd y htl)) hpw
    · simp only [hle, ↓reduceIte]
      exact List.Pairwise.cons (fun y hy => by
        rcases (mem_insertInterval iv y tl).mp hy with rfl | hmem
        · exact Nat.le_of_not_ge hle
        · exact hhd y hmem) (ih htlPw)

private theorem filterSortPeriodicGroup_spec (outerCount outerStride : Nat)
    (allCovs covs : List WriteCoverage) (acc : List (Nat × Nat))
    (hsub : ∀ c ∈ covs, c ∈ allCovs)
    (haccPw : acc.Pairwise (fun a b => a.1 ≤ b.1))
    (haccMem : ∀ p ∈ acc, WriteCoverage.periodic p.1 p.2 outerCount outerStride ∈ allCovs) :
    let res := filterSortPeriodicGroup outerCount outerStride covs acc
    res.Pairwise (fun a b => a.1 ≤ b.1) ∧
    (∀ p ∈ res, WriteCoverage.periodic p.1 p.2 outerCount outerStride ∈ allCovs) := by
  induction covs generalizing acc with
  | nil => exact ⟨haccPw, haccMem⟩
  | cons c rest ih =>
    cases c with
    | dense _ _ | sparse => exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) haccPw haccMem
    | periodic st len oc os =>
      unfold filterSortPeriodicGroup
      by_cases hcond : (len > 0 && oc > 0 && os > 0 && oc == outerCount && os == outerStride) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, rfl⟩
        refine ih _ (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
          (insertInterval_pairwise (st, len) acc haccPw) (fun p hp => ?_)
        rcases (mem_insertInterval (st, len) p acc).mp hp with rfl | hm
        · exact hsub _ List.mem_cons_self
        · exact haccMem p hm
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) haccPw haccMem

private theorem clusterPeriodicSorted_sound
    (outerCount outerStride : Nat) (allCovs : List WriteCoverage)
    (group : List (Nat × Nat)) (curBase? : Option Nat)
    (curInner acc : List (Nat × Nat))
    (hpw : group.Pairwise (fun a b => a.1 ≤ b.1))
    (hgrp : ∀ p ∈ group, WriteCoverage.periodic p.1 p.2 outerCount outerStride ∈ allCovs)
    (hbase : ∀ base, curBase? = some base →
      (∀ p ∈ group, base ≤ p.1) ∧
      (∀ iv ∈ curInner, ∃ len, iv.2 = iv.1 + len ∧
        WriteCoverage.periodic (base + iv.1) len outerCount outerStride ∈ allCovs))
    (hacc : ∀ iv ∈ acc, ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) :
    ∀ iv ∈ clusterPeriodicSorted outerCount outerStride group curBase? curInner acc,
      ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
  have hflushAcc : ∀ base curInner' acc',
      (∀ ivIn ∈ curInner', ∃ len, ivIn.2 = ivIn.1 + len ∧
        WriteCoverage.periodic (base + ivIn.1) len outerCount outerStride ∈ allCovs) →
      (∀ iv ∈ acc', ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) →
      ∀ iv ∈ (match periodicGroupCovered base outerCount outerStride curInner' with
              | some iv => iv :: acc' | none => acc'),
        ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
    intro base curInner' acc' hcur hacc'
    cases hpg : periodicGroupCovered base outerCount outerStride curInner' with
    | none => exact hacc'
    | some iv =>
      intro iv' hiv' x hx1 hx2
      cases hiv' with
      | head =>
        obtain ⟨j, hjLt, ivIn, hivMem, hlo, hhi⟩ :=
          periodicGroupCovered_sound base outerCount outerStride curInner' iv.1 iv.2 x hpg hx1 hx2
        obtain ⟨len, hlenEq, hcMem⟩ := hcur ivIn hivMem
        refine ⟨.periodic (base + ivIn.1) len outerCount outerStride, hcMem, j, hjLt, ?_, ?_⟩
        · rwa [Nat.add_right_comm]
        · rw [Nat.add_right_comm base ivIn.1 (j * outerStride), Nat.add_assoc, ← hlenEq]; exact hhi
      | tail _ hm => exact hacc' iv' hm x hx1 hx2
  induction group generalizing curBase? curInner acc with
  | nil =>
    cases curBase? with
    | none => exact hacc
    | some base => unfold clusterPeriodicSorted; exact hflushAcc base curInner acc (hbase base rfl).2 hacc
  | cons p rest ih =>
    rcases p with ⟨st, len⟩
    rcases List.pairwise_cons.mp hpw with ⟨hpRest, hrestPw⟩
    have hpMem : WriteCoverage.periodic st len outerCount outerStride ∈ allCovs := hgrp (st, len) List.mem_cons_self
    have hrestGrp : ∀ q ∈ rest, WriteCoverage.periodic q.1 q.2 outerCount outerStride ∈ allCovs :=
      fun q hq => hgrp q (List.mem_cons_of_mem _ hq)
    have hfreshBase : ∀ base, some st = some base →
        (∀ q ∈ rest, base ≤ q.1) ∧
        (∀ iv ∈ [(0, len)], ∃ l, iv.2 = iv.1 + l ∧
          WriteCoverage.periodic (base + iv.1) l outerCount outerStride ∈ allCovs) := by
      intro b hb; cases hb
      exact ⟨fun q hq => hpRest q hq, fun iv hiv => by
        rw [List.mem_singleton.mp hiv]; exact ⟨len, (Nat.zero_add len).symm, (Nat.add_zero st).symm ▸ hpMem⟩⟩
    cases curBase? with
    | none =>
      unfold clusterPeriodicSorted
      by_cases hlen : len ≤ outerStride
      · simp only [hlen, ↓reduceIte]; exact ih (some st) [(0, len)] acc hrestPw hrestGrp hfreshBase hacc
      · simp only [hlen, ↓reduceIte]; exact ih none [] acc hrestPw hrestGrp (fun _ h => by cases h) hacc
    | some base =>
      rcases hbase base rfl with ⟨hgeAll, hcurInv⟩
      have hbaseLeSt : base ≤ st := hgeAll (st, len) List.mem_cons_self
      unfold clusterPeriodicSorted
      by_cases hge : st ≥ base + outerStride
      · simp only [hge, ↓reduceIte]
        have hacc' := hflushAcc base curInner acc hcurInv hacc
        by_cases hlen : len ≤ outerStride
        · simp only [hlen, ↓reduceIte]; exact ih (some st) [(0, len)] _ hrestPw hrestGrp hfreshBase hacc'
        · simp only [hlen, ↓reduceIte]; exact ih none [] _ hrestPw hrestGrp (fun _ h => by cases h) hacc'
      · simp only [hge, ↓reduceIte]
        by_cases hfit : st - base + len ≤ outerStride
        · simp only [hfit, ↓reduceIte]
          refine ih (some base) ((st - base, st - base + len) :: curInner) acc hrestPw hrestGrp ?_ hacc
          intro b hb; cases hb
          refine ⟨fun q hq => hgeAll q (List.mem_cons_of_mem _ hq), fun iv hiv => ?_⟩
          cases hiv with
          | head => exact ⟨len, rfl, by rw [Nat.add_sub_of_le hbaseLeSt]; exact hpMem⟩
          | tail _ hm => exact hcurInv iv hm
        · simp only [hfit, ↓reduceIte]
          exact ih (some base) curInner acc hrestPw hrestGrp
            (fun b hb => by cases hb; exact ⟨fun q hq => hgeAll q (List.mem_cons_of_mem _ hq), hcurInv⟩) hacc

private theorem collectPeriodicCoverages_sound
    (allCovs : List WriteCoverage) (keys acc : List (Nat × Nat))
    (hacc : ∀ iv ∈ acc, ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) :
    ∀ iv ∈ collectPeriodicCoverages allCovs keys acc,
      ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
  induction keys generalizing acc with
  | nil => exact hacc
  | cons key rest ih =>
    rcases key with ⟨oc, os⟩; unfold collectPeriodicCoverages
    rcases filterSortPeriodicGroup_spec oc os allCovs allCovs []
      (fun _ h => h) List.Pairwise.nil (fun _ h => by cases h) with ⟨hpw, hgrp⟩
    exact ih _ (clusterPeriodicSorted_sound oc os allCovs _ none [] acc hpw hgrp
      (fun _ h => by cases h) hacc)

/-- Soundness of `Vane.Verify.effectiveCoveredIntervals`: every byte offset `x` inside any
    interval emitted by `effectiveCoveredIntervals covs` is guaranteed written (`coversByte`)
    by at least one descriptor `c ∈ covs` (dense or periodic). -/
theorem effectiveCoveredIntervals_sound (covs : List WriteCoverage) (iv : Nat × Nat) (x : Nat)
    (hiv : iv ∈ effectiveCoveredIntervals covs) (hx1 : iv.1 ≤ x) (hx2 : x < iv.2) :
    ∃ c ∈ covs, coversByte c x := by
  unfold effectiveCoveredIntervals at hiv
  exact collectPeriodicCoverages_sound covs (collectPeriodicKeys covs [])
    (collectDenseCoverages covs [])
    (collectDenseCoverages_sound covs covs [] (fun _ h => h) (fun _ h => by cases h)) iv hiv x hx1 hx2

private theorem collectTaskScratchWriters_mem
    (k : Nat) (b : VerifiedDramAccess) (accs : Array VerifiedDramAccess) :
    ∀ rem j acc,
      rem = accs.size - j →
      (∀ p ∈ acc.toList, p.1 = k → ∃ ia < accs.size, accs[ia]! = p.2 ∧
        p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
        vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true) →
      (∀ p ∈ (collectTaskScratchWriters k b accs j acc).toList,
        p ∈ acc.toList ∨
        (p.1 = k ∧ ∃ ia < accs.size, accs[ia]! = p.2 ∧
          p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
          vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true)) := by
  intro rem; induction rem with
  | zero =>
    intro j acc hrem _; unfold collectTaskScratchWriters
    simp only [not_lt_of_sub_eq_zero hrem, ↓reduceDIte]; exact fun _ hp => Or.inl hp
  | succ r ih =>
    intro j acc hrem hacc
    have hj : j < accs.size := lt_of_sub_eq_succ hrem
    unfold collectTaskScratchWriters; simp only [hj, ↓reduceDIte]
    by_cases hcond : (accs[j].resource == .scratch && accs[j].port == .resDma &&
                      accs[j].isWrite && vIntervalsOverlap accs[j].lo accs[j].hi b.lo b.hi) = true
    · simp only [hcond, ↓reduceIte]; simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hresB, hportB⟩, hwr⟩, hov⟩
      have hres := barResource_beq_eq hresB; have hport := dramAccessPort_beq_eq hportB
      have hacc' : ∀ p ∈ (acc.push (k, accs[j])).toList, p.1 = k →
          ∃ ia < accs.size, accs[ia]! = p.2 ∧ p.2.resource = .scratch ∧ p.2.port = .resDma ∧
          p.2.isWrite = true ∧ vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true := by
        intro p hp hpk; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hm | rfl
        · exact hacc p hm hpk
        · exact ⟨j, hj, getElem!_pos accs j hj, hres, hport, hwr, hov⟩
      intro p hp
      rcases ih (j + 1) (acc.push (k, accs[j])) (sub_succ_eq hrem) hacc' p hp with hm | hnew
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hold | rfl
        · exact Or.inl hold
        · exact Or.inr ⟨rfl, j, hj, getElem!_pos accs j hj, hres, hport, hwr, hov⟩
      · exact Or.inr hnew
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ih (j + 1) acc (sub_succ_eq hrem) hacc

private theorem collectPriorScratchWriters_mem
    (fps : Array VerifiedTaskFootprint) (b : VerifiedDramAccess) (hi : Nat) :
    ∀ rem k acc,
      rem = hi - k →
      (∀ p ∈ acc.toList, p.1 < hi ∧
        ∃ ia < fps[p.1]!.dramAccesses.size, fps[p.1]!.dramAccesses[ia]! = p.2 ∧
        p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
        vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true) →
      ∀ p ∈ (collectPriorScratchWriters fps b k hi acc).toList,
        p.1 < hi ∧
        ∃ ia < fps[p.1]!.dramAccesses.size, fps[p.1]!.dramAccesses[ia]! = p.2 ∧
        p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
        vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true := by
  intro rem; induction rem with
  | zero =>
    intro k acc hrem hacc; unfold collectPriorScratchWriters
    simp only [not_lt_of_sub_eq_zero hrem, ↓reduceDIte]; exact hacc
  | succ r ih =>
    intro k acc hrem hacc
    have hk : k < hi := lt_of_sub_eq_succ hrem
    unfold collectPriorScratchWriters; simp only [hk, ↓reduceDIte]
    refine ih (k + 1) _ (sub_succ_eq hrem) (fun p hp => ?_)
    rcases collectTaskScratchWriters_mem k b fps[k]!.dramAccesses fps[k]!.dramAccesses.size 0 acc
      (Nat.sub_zero _).symm (fun q hq hqk => hqk ▸ (hacc q hq).2) p hp with hold | ⟨hpk, hex⟩
    · exact hacc p hold
    · subst hpk; exact ⟨hk, hex⟩

private theorem verifyScratchReadIntegrity_at
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyScratchReadIntegrity fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (ib : Nat) (hib : ib < fps[i]!.dramAccesses.size)
    (hbRes : fps[i]!.dramAccesses[ib]!.resource = .scratch)
    (hbRd : fps[i]!.dramAccesses[ib]!.isWrite = false) :
    let b := fps[i]!.dramAccesses[ib]!
    let pw := collectPriorScratchWriters fps b 0 i #[]
    (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1 ∨ fps[i]!.sync.src2DepKind = 2) ∧
    (b.port = .kernel → fps[i]!.extProducerTask.isSome = true) ∧
    intervalsCover (effectiveCoveredIntervals (pw.toList.map (fun (_, a) => a.coverage))) b.lo b.hi = true ∧
    (fps[i]!.isMultiBatch = true →
      (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1) ∧
      (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1)) ∧
    (∀ idx < pw.size,
      (b.port = .src1Dma → fps[i]!.sync.src1DepDist < i ∧ (pw[idx]!).1 ≤ i - 1 - fps[i]!.sync.src1DepDist) ∧
      (b.port = .src2Dma → fps[i]!.sync.src2DepDist < i ∧ (pw[idx]!).1 ≤ i - 1 - fps[i]!.sync.src2DepDist)) := by
  unfold verifyScratchReadIntegrity at hok; dsimp only
  have hibOk := checkRange_ok (checkRange_ok hok i (Nat.zero_le i) hi) ib (Nat.zero_le ib) hib
  rw [ite_eq_left (show (fps[i]!.dramAccesses[ib]!.resource == .scratch && !fps[i]!.dramAccesses[ib]!.isWrite) = true by
    rw [hbRes, hbRd]; rfl)] at hibOk
  rcases ProofHelpers.except_ite_throw_3 hibOk with ⟨hNot1, hNot2, hNotK, hibOk⟩
  rcases ProofHelpers.except_ite_throw_2 hibOk with ⟨_, hCovNotF, hibOk⟩
  have hDepKind : ∀ {port : DramAccessPort} {dk : Nat},
      (fps[i]!.dramAccesses[ib]!.port == port && !(dk == 1 || dk == 2)) = false →
      fps[i]!.dramAccesses[ib]!.port = port → dk = 1 ∨ dk = 2 := fun hNot hp => by
    rwa [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and, Bool.not_eq_false', Bool.or_eq_true,
      beq_iff_eq, beq_iff_eq] at hNot
  have hDepKind1 : ∀ {port : DramAccessPort} {dk : Nat},
      (fps[i]!.dramAccesses[ib]!.port == port && dk != 1) = false →
      fps[i]!.dramAccesses[ib]!.port = port → dk = 1 := fun hNot hp => by
    rwa [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and, bne_eq_false_iff_eq] at hNot
  have hDist : ∀ {port : DramAccessPort} {dist p : Nat},
      (fps[i]!.dramAccesses[ib]!.port == port && !(decide (dist < i) && decide (p ≤ i - 1 - dist))) = false →
      fps[i]!.dramAccesses[ib]!.port = port → dist < i ∧ p ≤ i - 1 - dist := fun hNot hp => by
    rwa [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and, Bool.not_eq_false',
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hNot
  have hMb : fps[i]!.isMultiBatch = true →
      (fps[i]!.dramAccesses[ib]!.port = .src1Dma → fps[i]!.sync.src1DepKind = 1) ∧
      (fps[i]!.dramAccesses[ib]!.port = .src2Dma → fps[i]!.sync.src2DepKind = 1) := fun hmb => by
    have hibMb := hibOk; rw [ite_eq_left hmb] at hibMb
    obtain ⟨hMb1, hibMb⟩ := ProofHelpers.except_ite_throw_ok hibMb
    obtain ⟨hMb2, _⟩ := ProofHelpers.except_ite_throw_ok hibMb
    exact ⟨hDepKind1 hMb1, hDepKind1 hMb2⟩
  obtain ⟨⟨⟩, hFreshChk, _⟩ := except_bind_ok (ProofHelpers.except_ite_throw2_guard_ok hibOk)
  rw [Bool.not_eq_false'] at hCovNotF
  refine ⟨hDepKind hNot1, hDepKind hNot2, ?_, hCovNotF, hMb, ?_⟩
  · intro hp; rw [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and] at hNotK
    cases hExt : fps[i]!.extProducerTask with | some _ => rfl | none => rw [hExt] at hNotK; cases hNotK
  · intro idx hidx
    obtain ⟨hF1, hIdxOk⟩ := ProofHelpers.except_ite_throw_ok (checkRange_ok hFreshChk idx (Nat.zero_le idx) hidx)
    exact ⟨hDist hF1, hDist (ProofHelpers.except_ite_throw_ok (k := fun _ => .ok ()) hIdxOk).1⟩

/-- End-to-end S5 BAR 3 scratch read-before-write coverage & ordering soundness:
    whenever production `verifyProgramHazards` accepts a program `fps`, for every task
    `i < fps.size`, every BAR 3 scratch read `b` of task `i`, and every byte offset
    `x ∈ [b.lo, b.hi)`, there exists an earlier producer task `p < i` and a BAR 3 scratch
    `resDma` write `a` in task `p` such that:
    1. `coversByte a.coverage x` (byte `x` is guaranteed written by `a`),
    2. `vIntervalsOverlap a.lo a.hi b.lo b.hi = true`, and
    3. `DramOrdered fps p i a b` (ordered before consumer `i` via `HappensBefore` / hardware barrier). -/
theorem verifyProgramHazards_scratch_read_covered
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (ib : Nat) (hib : ib < fps[i]!.dramAccesses.size)
    (x : Nat) :
    let b := fps[i]!.dramAccesses[ib]!
    b.resource = .scratch → b.isWrite = false → b.lo ≤ x → x < b.hi →
    ∃ p < i, ∃ ia < fps[p]!.dramAccesses.size,
      let a := fps[p]!.dramAccesses[ia]!
      a.resource = .scratch ∧ a.port = .resDma ∧ a.isWrite = true ∧
      coversByte a.coverage x ∧
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true ∧
      DramOrdered fps p i a b := by
  intro b hbRes hbRd hxLo hxHi
  have hCov := (verifyScratchReadIntegrity_at fps (verifyProgramHazards_phases hok).2.1 i hi ib hib hbRes hbRd).2.2.2.1
  obtain ⟨iv, hivMem, hivLo, hivHi⟩ := intervalsCover_sound _ b.lo b.hi x hCov hxLo hxHi
  obtain ⟨cov, hcovMem, hcovX⟩ := effectiveCoveredIntervals_sound _ iv x hivMem hivLo hivHi
  obtain ⟨⟨p, a⟩, hpaMem, rfl⟩ := List.mem_map.mp hcovMem
  rcases collectPriorScratchWriters_mem fps b i i 0 #[] (Nat.sub_zero i).symm (fun _ h => by cases h) (p, a) hpaMem with
    ⟨hpLt, ia, hia, haEq, haRes, haPort, haWr, hov⟩
  have hord : DramOrdered fps p i fps[p]!.dramAccesses[ia]! b :=
    verifyProgramHazards_dram_ordered_of_overlap fps hok p i hpLt hi ia ib hia hib
      (by rw [haEq, haRes, hbRes]) (Or.inl (haEq ▸ haWr)) (haEq ▸ hov)
  exact ⟨p, hpLt, ia, hia, haEq ▸ haRes, haEq ▸ haPort, haEq ▸ haWr, haEq ▸ hcovX, haEq ▸ hov, hord⟩

/-- Coherence fields guaranteed by `verifyProgramHazards` (`verifyScratchReadIntegrity`) on every
    BAR 3 scratch read `b` of task `i`. -/
theorem verifyProgramHazards_scratch_coherence
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (ib : Nat) (hib : ib < fps[i]!.dramAccesses.size) :
    let b := fps[i]!.dramAccesses[ib]!
    b.resource = .scratch → b.isWrite = false →
    (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1 ∨ fps[i]!.sync.src2DepKind = 2) ∧
    (b.port = .kernel → fps[i]!.extProducerTask.isSome = true) ∧
    (fps[i]!.isMultiBatch = true →
      (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1) ∧
      (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1)) := fun hbRes hbRd => by
  obtain ⟨h1, h2, h3, _, h4, _⟩ :=
    verifyScratchReadIntegrity_at fps (verifyProgramHazards_phases hok).2.1 i hi ib hib hbRes hbRd
  exact ⟨h1, h2, h3, h4⟩

private theorem collectTaskScratchWriters_complete
    (k : Nat) (b : VerifiedDramAccess) (accs : Array VerifiedDramAccess) :
    ∀ rem j acc, rem = accs.size - j →
      (∀ x ∈ acc.toList, x ∈ (collectTaskScratchWriters k b accs j acc).toList) ∧
      (∀ ia, j ≤ ia → ia < accs.size →
        let a := accs[ia]!
        a.resource = .scratch → a.port = .resDma → a.isWrite = true →
        vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
        (k, a) ∈ (collectTaskScratchWriters k b accs j acc).toList) := by
  intro rem; induction rem with
  | zero =>
    intro j acc hrem; have hnot := not_lt_of_sub_eq_zero hrem
    unfold collectTaskScratchWriters; simp only [hnot, ↓reduceDIte]
    exact ⟨fun _ hx => hx, fun ia hle hlt => absurd (Nat.lt_of_le_of_lt hle hlt) hnot⟩
  | succ r ih =>
    intro j acc hrem; have hj : j < accs.size := lt_of_sub_eq_succ hrem
    unfold collectTaskScratchWriters; simp only [hj, ↓reduceDIte]
    let acc' :=
      if accs[j].resource == .scratch && accs[j].port == .resDma &&
         accs[j].isWrite && vIntervalsOverlap accs[j].lo accs[j].hi b.lo b.hi then
        acc.push (k, accs[j])
      else acc
    rcases ih (j + 1) acc' (sub_succ_eq hrem) with ⟨hMono, hComp⟩
    constructor
    · intro x hx; apply hMono
      by_cases hc : (accs[j].resource == .scratch && accs[j].port == .resDma &&
          accs[j].isWrite && vIntervalsOverlap accs[j].lo accs[j].hi b.lo b.hi) = true
      · simp only [acc', hc, ↓reduceIte, Array.toList_push, List.mem_append]; exact Or.inl hx
      · simp only [acc', hc, Bool.false_eq_true, ↓reduceIte]; exact hx
    · intro ia hle hlt hRes hPort hWr hOv
      by_cases hEq : ia = j
      · subst hEq; have haEq : accs[ia]! = accs[ia] := getElem!_pos accs ia hj
        have hc : (accs[ia].resource == .scratch && accs[ia].port == .resDma &&
            accs[ia].isWrite && vIntervalsOverlap accs[ia].lo accs[ia].hi b.lo b.hi) = true := by
          rw [← haEq, hRes, hPort, hWr, hOv]; rfl
        apply hMono
        simp only [acc', hc, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
        exact Or.inr (by rw [haEq])
      · exact hComp ia (succ_le_of_le_ne hle hEq) hlt hRes hPort hWr hOv

private theorem collectPriorScratchWriters_complete
    (fps : Array VerifiedTaskFootprint) (b : VerifiedDramAccess) (hi : Nat) :
    ∀ rem k acc, rem = hi - k →
      (∀ x ∈ acc.toList, x ∈ (collectPriorScratchWriters fps b k hi acc).toList) ∧
      (∀ p, k ≤ p → p < hi → ∀ a ∈ fps[p]!.dramAccesses.toList,
        a.resource = .scratch → a.port = .resDma → a.isWrite = true →
        vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
        (p, a) ∈ (collectPriorScratchWriters fps b k hi acc).toList) := by
  intro rem; induction rem with
  | zero =>
    intro k acc hrem; have hnot := not_lt_of_sub_eq_zero hrem
    unfold collectPriorScratchWriters; simp only [hnot, ↓reduceDIte]
    exact ⟨fun _ hx => hx, fun p hle hlt => absurd (Nat.lt_of_le_of_lt hle hlt) hnot⟩
  | succ r ih =>
    intro k acc hrem; have hk : k < hi := lt_of_sub_eq_succ hrem
    unfold collectPriorScratchWriters; simp only [hk, ↓reduceDIte]
    rcases collectTaskScratchWriters_complete k b fps[k]!.dramAccesses
      fps[k]!.dramAccesses.size 0 acc (Nat.sub_zero _).symm with ⟨hTMono, hTComp⟩
    rcases ih (k + 1) (collectTaskScratchWriters k b fps[k]!.dramAccesses 0 acc) (sub_succ_eq hrem) with ⟨hPMono, hPComp⟩
    refine ⟨fun x hx => hPMono x (hTMono x hx), fun p hle hlt a ha hRes hPort hWr hOv => ?_⟩
    by_cases hEq : p = k
    · subst hEq; obtain ⟨ia, hia', haBang⟩ := array_mem_toList_getElem! ha
      exact hPMono _ (haBang ▸ hTComp ia (Nat.zero_le ia) hia'
        (haBang.symm ▸ hRes) (haBang.symm ▸ hPort) (haBang.symm ▸ hWr) (haBang.symm ▸ hOv))
    · exact hPComp p (succ_le_of_le_ne hle hEq) hlt a ha hRes hPort hWr hOv

/-- BAR 3 scratch `depDist` freshness guaranteed directly by `verifyScratchReadIntegrity`:
    for every BAR 3 scratch read `b` of task `i` and every earlier overlapping BAR 3 scratch
    `resDma` writer `(p, a)` (`p < i`), `src1Dma` and `src2Dma` satisfy `depDist < i` and
    `p ≤ i - 1 - depDist`. -/
theorem verifyScratchReadIntegrity_depDist_fresh
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyScratchReadIntegrity fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (b : VerifiedDramAccess) (hb : b ∈ fps[i]!.dramAccesses.toList)
    (hbRes : b.resource = .scratch) (hbRd : b.isWrite = false)
    (p : Nat) (hp : p < i)
    (a : VerifiedDramAccess) (ha : a ∈ fps[p]!.dramAccesses.toList)
    (haRes : a.resource = .scratch) (haPort : a.port = .resDma) (haWr : a.isWrite = true)
    (hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true) :
    (b.port = .src1Dma → fps[i]!.sync.src1DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src1DepDist) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src2DepDist) := by
  obtain ⟨ib, hib', hbBang⟩ := array_mem_toList_getElem! hb
  have hFresh := (verifyScratchReadIntegrity_at fps hok i hi ib hib' (hbBang ▸ hbRes) (hbBang ▸ hbRd)).2.2.2.2.2
  rw [hbBang] at hFresh
  obtain ⟨idx, hidx', hIdxBang⟩ := array_mem_toList_getElem!
    ((collectPriorScratchWriters_complete fps b i i 0 #[] (Nat.sub_zero i).symm).2 p (Nat.zero_le p) hp a ha haRes haPort haWr hOv)
  have hRes := hFresh idx hidx'; rwa [hIdxBang] at hRes

/-- BAR 3 scratch `depDist` freshness guaranteed directly by `verifyProgramHazards`. -/
theorem verifyProgramHazards_scratch_depDist_fresh
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (b : VerifiedDramAccess) (hb : b ∈ fps[i]!.dramAccesses.toList)
    (hbRes : b.resource = .scratch) (hbRd : b.isWrite = false)
    (p : Nat) (hp : p < i)
    (a : VerifiedDramAccess) (ha : a ∈ fps[p]!.dramAccesses.toList)
    (haRes : a.resource = .scratch) (haPort : a.port = .resDma) (haWr : a.isWrite = true)
    (hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true) :
    (b.port = .src1Dma → fps[i]!.sync.src1DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src1DepDist) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src2DepDist) :=
  verifyScratchReadIntegrity_depDist_fresh fps (verifyProgramHazards_phases hok).2.1 i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv

end Vane.Proofs
