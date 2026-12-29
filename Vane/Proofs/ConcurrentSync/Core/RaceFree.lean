module

public import Vane.Spec.ConcurrentMachine
import Vane.Proofs.ConcurrentSync.Core.Invariants
public import Vane.Proofs.Verify.Basic
import Vane.Proofs.Verify

public section

/-!
# Concurrent ANE Race Freedom (`Vane.Proofs.ConcurrentSync.Core.RaceFree`)

Concurrent race freedom & BAR 3 coherence. Split from `Vane.Proofs.ConcurrentSync.Core`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.Spec
open Vane.Spec.ConcurrentMachine
open Vane.Proofs

-- ============================================================================
-- 5. Concurrent Race Freedom & BAR 3 Coherence
-- ============================================================================

private theorem rDone_imp_all_microOps_done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (m : MicroOp) (hm : m.task = k) :
    microOpDone st m = true := by
  cases m with
  | s1 t => cases hm; exact hInv.cImpS1 t (hInv.rImpC t hr)
  | s2 t => cases hm; exact hInv.cImpS2 t (hInv.rImpC t hr)
  | c t => cases hm; exact hInv.rImpC t hr
  | r t => cases hm; exact hr

private theorem concTrace_split {fps : Array VerifiedTaskFootprint}
    {st0 st2 : ConcState} {l1 l2 : List MicroOp}
    (h : ConcTrace fps st0 (l1 ++ l2) st2) :
    ∃ st1, ConcTrace fps st0 l1 st1 ∧ ConcTrace fps st1 l2 st2 := by
  induction l1 generalizing st0 with
  | nil => exact ⟨st0, ConcTrace.nil _, h⟩
  | cons _ _ ih =>
    cases h with
    | cons hStep hRest =>
      obtain ⟨stMid, h1, h2⟩ := ih hRest
      exact ⟨stMid, ConcTrace.cons hStep h1, h2⟩

/-- In any concurrent trace from `initConcState`, if `HappensBefore fps k i`, then whenever `.r i`
    executes at any split `tr = trPre ++ .r i :: trSuf`, every micro-op `m` of task `k` has
    already completed before `.r i` and therefore cannot appear in `trSuf`. -/
theorem concTrace_hb_all_before_r
    {fps : Array VerifiedTaskFootprint} {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {k i : Nat} (hHB : HappensBefore fps k i)
    (m : MicroOp) (hm : m.task = k) :
    ∀ (trPre trSuf : List MicroOp), tr = trPre ++ .r i :: trSuf → m ∉ trSuf := by
  intro trPre trSuf hEq
  subst hEq
  obtain ⟨stA, hPre, hTail⟩ := concTrace_split hTr
  cases hTail with
  | cons hStep hSuf =>
    cases hStep with
    | step hCanR =>
      have hInvA := concInv_trace (concInv_init fps) hPre
      have hRK := concInv_hb_of_cDone hInvA hHB hCanR.2.2
      have hMDoneB := setMicroOpDone_mono stA (.r i) m (rDone_imp_all_microOps_done hInvA hRK m hm)
      intro hInSuf
      have hMFalse := ((concTrace_nodup_and_mem hSuf).2.1 m hInSuf).1
      rw [hMDoneB] at hMFalse; cases hMFalse

private theorem rDone_imp_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedL2Access) :
    l2AccessDone fps st k a := by
  unfold l2AccessDone
  cases (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) with
  | false => exact hInv.rImpC k hr
  | true => exact hr

private theorem rDone_imp_dramAccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedDramAccess) :
    dramAccessDone st k a :=
  rDone_imp_all_microOps_done hInv hr (dramAccessOp k a) (by unfold dramAccessOp; cases a.port <;> rfl)

private theorem waitPe22_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} {flag : Bool}
    (hBar : flag = true ∧ ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeEq fps k j)
    (hWait : flag = true → latestPeRDone fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw22, j, hlat, hEq⟩
  have hLat := hWait hw22
  unfold latestPeRDone at hLat; rw [hlat] at hLat
  exact concInv_hbEq_of_rDone hInv hEq hLat

private theorem waitNe5_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} {flag : Bool} (hki : k < i)
    (hBar : flag = true ∧ (fps[k]!.engine = .ne ∨ ∃ j < i, fps[j]!.engine = .ne ∧ HappensBeforeEq fps k j))
    (hWait : flag = true → allPriorNeRDone fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw5, hNe | ⟨j, hji, hjNe, hEq⟩⟩
  · exact hWait hw5 k hki hNe
  · exact concInv_hbEq_of_rDone hInv hEq (hWait hw5 j hji hjNe)

private theorem neSrc1_imp_rDone_of_s1 {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i)
    (hBar : NeSrc1Barrier fps k i)
    (hS1 : canStartS1 fps st i ∨ st.s1Done i = true) :
    st.rDone k = true := by
  rcases hBar with ⟨heng, hhas, hkind, hdist, hEq⟩
  have hiPos : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le k) hki
  have hrPrev : st.rDone (i - 1) = true :=
    hS1.elim (fun hCan => hCan.2.2.2.2.1 ⟨heng, hhas, hkind, hdist, hiPos⟩)
             (fun hDone => hInv.s1NeSrc1 i hDone ⟨heng, hhas, hkind, hdist, hiPos⟩)
  exact concInv_hbEq_of_rDone hInv hEq hrPrev

private theorem dramRaw_imp_rDone_of_s1 {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i)
    (hBar : DramRawBarrier fps k i)
    (hS1 : canStartS1 fps st i ∨ st.s1Done i = true) :
    st.rDone k = true := by
  rcases hBar with ⟨hnotNeComp, hhas, hkind, hdist, hraw, hEq⟩
  have hiPos : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le k) hki
  have hrPrev : st.rDone (i - 1) = true :=
    hS1.elim (fun hCan => hCan.2.2.2.2.2.1 ⟨hnotNeComp, hhas, hkind, hdist, hiPos, hraw⟩)
             (fun hDone => hInv.s1Raw i hDone ⟨hnotNeComp, hhas, hkind, hdist, hiPos, hraw⟩)
  exact concInv_hbEq_of_rDone hInv hEq hrPrev

private theorem l2AccessStartOp_s1_of_nonRes {fps : Array VerifiedTaskFootprint} {st : ConcState}
    {i : Nat} {b : VerifiedL2Access}
    (hCan : canStartOp fps st (l2AccessStartOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2)))
    (hNotRes : b.role ≠ .resStage ∧ b.role ≠ .resL2) :
    canStartS1 fps st i ∨ st.s1Done i = true := by
  unfold l2AccessStartOp at hCan
  cases hb : b.role with
  | src1Stage | src1L2 => rw [hb] at hCan; exact Or.inl hCan
  | resStage => exact absurd hb hNotRes.1
  | resL2 => exact absurd hb hNotRes.2
  | src2Stage =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inl hb⟩ hNotPeS2
    | ne => exact Or.inr (hCan.2.2.2.2 heng)
  | src2L2 =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inr hb⟩ hNotPeS2
    | ne => exact Or.inr (hCan.2.2.2.2 heng)

private theorem l2AccessStartOp_wait_and_pe {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {i : Nat} {b : VerifiedL2Access}
    (hCan : canStartOp fps st (l2AccessStartOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2)))
    (hNotNeNonRes : ¬ (fps[i]!.engine = .ne ∧
      fps[i]!.sync.hasSrc1Dma = true ∧ b.role ≠ .resStage ∧ b.role ≠ .resL2)) :
    src1WaitOk fps st i ∧ (fps[i]!.engine = .pe → latestPeCDone fps st i) := by
  unfold l2AccessStartOp at hCan
  cases hb : b.role with
  | src1Stage | src1L2 =>
    rw [hb] at hCan
    have hNotNC : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true) :=
      fun ⟨h1, h2⟩ => hNotNeNonRes ⟨h1, h2, by rw [hb]; decide, by rw [hb]; decide⟩
    exact ⟨hCan.2.2.1 hNotNC, hCan.2.2.2.2.2.2.1⟩
  | resStage | resL2 =>
    rw [hb] at hCan
    exact ⟨hCan.2.2.2.2.2, hCan.2.2.2.2.1⟩
  | src2Stage =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inl hb⟩ hNotPeS2
    | ne =>
      have hNotNC : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true) :=
        fun ⟨h1, h2⟩ => hNotNeNonRes ⟨h1, h2, by rw [hb]; decide, by rw [hb]; decide⟩
      have hs1 := hCan.2.2.2.2 heng
      exact ⟨hInv.s1Wait i hs1 hNotNC, fun h => by cases h⟩
  | src2L2 =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inr hb⟩ hNotPeS2
    | ne =>
      have hNotNC : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true) :=
        fun ⟨h1, h2⟩ => hNotNeNonRes ⟨h1, h2, by rw [hb]; decide, by rw [hb]; decide⟩
      have hs1 := hCan.2.2.2.2 heng
      exact ⟨hInv.s1Wait i hs1 hNotNC, fun h => by cases h⟩

private theorem dramAccessOp_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {i : Nat} {b : VerifiedDramAccess}
    (hCan : canStartOp fps st (dramAccessOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ b.port = .src2Dma)) :
    canStartS1 fps st i ∨ st.s1Done i = true := by
  unfold dramAccessOp at hCan
  cases hp : b.port with
  | src1Dma | kernel | lut => rw [hp] at hCan; exact Or.inl hCan
  | resDma => rw [hp] at hCan; exact Or.inr (hInv.cImpS1 i hCan.2.2)
  | src2Dma =>
    rw [hp] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, hp⟩ hNotPeS2
    | ne => exact Or.inr (hCan.2.2.2.2 heng)

private theorem dramAccessOp_waitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {i : Nat} {b : VerifiedDramAccess}
    (hCan : canStartOp fps st (dramAccessOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ b.port = .src2Dma))
    (hNotNeNonRes : ¬ (fps[i]!.engine = .ne ∧
      fps[i]!.sync.hasSrc1Dma = true ∧ b.port ≠ .resDma)) :
    src1WaitOk fps st i := by
  unfold dramAccessOp at hCan
  cases hp : b.port with
  | resDma => rw [hp] at hCan; exact hInv.cWait i hCan.2.2
  | src1Dma | kernel | lut =>
    rw [hp] at hCan
    have hNotNC : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true) :=
      fun ⟨h1, h2⟩ => hNotNeNonRes ⟨h1, h2, by rw [hp]; decide⟩
    exact hCan.2.2.1 hNotNC
  | src2Dma =>
    rw [hp] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, hp⟩ hNotPeS2
    | ne =>
      have hNotNC : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true) :=
        fun ⟨h1, h2⟩ => hNotNeNonRes ⟨h1, h2, by rw [hp]; decide⟩
      exact hInv.s1Wait i (hCan.2.2.2.2 heng) hNotNC

private theorem ite_prop_elim {p : Prop} [Decidable p] {A B C : Prop}
    (h : if p then A else B) (hT : p → A → C) (hF : ¬ p → B → C) : C := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact hT hp h
  · rw [ite_eq_right hp] at h; exact hF hp h

private theorem mem_toList_getElem! {α : Type} [Inhabited α] {arr : Array α} {x : α}
    (h : x ∈ arr.toList) : ∃ idx, idx < arr.size ∧ arr[idx]! = x := by
  obtain ⟨idx, hidx, hx⟩ := List.mem_iff_getElem.mp h
  have hsz : idx < arr.size := Array.length_toList ▸ hidx
  exact ⟨idx, hsz, by rw [getElem!_pos _ idx hsz]; exact hx⟩

private theorem latestEngCDone_imp_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {eng : Engine} {k i j : Nat}
    (hLatC : match vLatestEngBefore fps eng i with | some t => st.cDone t = true | none => True)
    (hLat : vLatestEngBefore fps eng i = some j)
    (hEq : HappensBeforeL2Eq fps k j) : st.cDone k = true := by
  rw [hLat] at hLatC; exact concInv_hblEq_of_cDone hInv hEq hLatC

private theorem peS2_barriers_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i) (hPe : fps[i]!.engine = .pe)
    (hCanS2 : canStartS2 fps st i)
    (hBar : Src2WaitPe22Barrier fps k i ∨ Src2WaitNe5Barrier fps k i ∨ Src2KindBarrier fps k i) :
    st.rDone k = true := by
  rcases hBar with hW22 | hW5 | ⟨hPrevPe, hhas, hkind, hdist, hEq⟩
  · exact waitPe22_imp_rDone hInv hW22 hCanS2.2.2.1.2
  · exact waitNe5_imp_rDone hInv hki hW5 hCanS2.2.2.1.1
  · exact concInv_hbEq_of_rDone hInv hEq
      (hCanS2.2.2.2.1 ⟨hPe, hhas, hkind, hdist, Nat.lt_of_le_of_lt (Nat.zero_le k) hki, hPrevPe⟩)

/-- Concurrent race-freedom and BAR 3 scratch coherence: whenever `verifyProgramHazards fps = .ok ()`
    and `ExtProducersValid fps`, every reachable concurrent state satisfies `NoL2DataRace`,
    `NoDramDataRace`, and `NoStaleScratchRead`. -/
theorem concurrent_race_free
    (fps : Array VerifiedTaskFootprint)
    (hHaz : verifyProgramHazards fps = .ok ())
    (hExt : ExtProducersValid fps)
    (tr : List MicroOp) (st : ConcState)
    (hTr : ConcTrace fps initConcState tr st) :
    NoL2DataRace fps st ∧ NoDramDataRace fps st ∧ NoStaleScratchRead fps := by
  have hInv : ConcInv fps st := concInv_trace (concInv_init fps) hTr
  refine ⟨?_, ?_, ?_⟩
  -- 1. NoL2DataRace
  · intro k i hki hiSz a ha b hb hWr hOv hCan
    obtain ⟨ia, hia', ha'⟩ := mem_toList_getElem! ha
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hOrd := verifyProgramHazards_l2_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (ha' ▸ hb' ▸ hWr) (ha' ▸ hb' ▸ hOv)
    rw [ha', hb'] at hOrd
    clear ha hb hWr hOv ia hia' ha' ib hib' hb' hHaz hExt tr hTr
    unfold L2Ordered at hOrd; dsimp only at hOrd
    refine ite_prop_elim hOrd (fun hs2 hOrd => ?_) (fun hs2 hOrd => ?_)
    · have hCanS2 : canStartS2 fps st i := by
        unfold l2AccessStartOp at hCan; rcases hs2.2 with hr | hr <;> (rw [hr] at hCan; exact hCan)
      exact rDone_imp_l2AccessDone hInv (peS2_barriers_imp_rDone hInv hki hs2.1 hCanS2 hOrd) a
    · refine ite_prop_elim hOrd (fun hnc hOrd => ?_) (fun hnc hOrd => ?_)
      · have hS1Ready := l2AccessStartOp_s1_of_nonRes hCan hs2 ⟨hnc.2.2.1, hnc.2.2.2⟩
        refine ite_prop_elim hOrd
          (fun _ hOrd => rDone_imp_l2AccessDone hInv (neSrc1_imp_rDone_of_s1 hInv hki hOrd.2 hS1Ready) a)
          (fun _ hOrd => rDone_imp_l2AccessDone hInv (neSrc1_imp_rDone_of_s1 hInv hki hOrd hS1Ready) a)
      · have ⟨hWaitOk, hPeOk⟩ := l2AccessStartOp_wait_and_pe hInv hCan hs2 hnc
        refine ite_prop_elim hOrd (fun _ hOrd => ?_) (fun _ hOrd => ?_)
        · exact rDone_imp_l2AccessDone hInv
            (hOrd.elim (fun hW5 => waitNe5_imp_rDone hInv hki hW5 hWaitOk.1)
                       (fun hW22 => waitPe22_imp_rDone hInv hW22 hWaitOk.2)) a
        · refine ite_prop_elim hOrd
            (fun _ hOrd => rDone_imp_l2AccessDone hInv (concInv_hb_of_src1WaitOk hInv hOrd hWaitOk) a)
            (fun haRes hOrd => ?_)
          have hNotRes : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) = false := by
            cases har : a.role with
            | resStage => exact absurd (Or.inl har) haRes
            | resL2 => cases hmb : fps[k]!.isMultiBatch with | false => rfl | true => exact absurd (Or.inr ⟨har, hmb⟩) haRes
            | src1Stage | src1L2 | src2Stage | src2L2 => rfl
          unfold l2AccessDone; simp only [hNotRes, Bool.false_eq_true, ↓reduceIte]
          rcases hOrd with hHbl | ⟨_, _, _, hbS1L2, hHoPe, j, hLat, hEq⟩
          · exact concInv_hbl_of_ready hInv hHbl hWaitOk hPeOk
          · have hCanS1 : canStartS1 fps st i := by unfold l2AccessStartOp at hCan; rw [hbS1L2] at hCan; exact hCan
            exact latestEngCDone_imp_cDone hInv (hCanS1.2.2.2.1 hHoPe) hLat hEq
  -- 2. NoDramDataRace
  · intro k i hki hiSz a ha b hb hRes hWr hOv hCan
    obtain ⟨ia, hia', ha'⟩ := mem_toList_getElem! ha
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hOrd := verifyProgramHazards_dram_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (ha' ▸ hb' ▸ hRes) (ha' ▸ hb' ▸ hWr) (ha' ▸ hb' ▸ hOv)
    rw [ha', hb'] at hOrd
    clear ha hb hRes hWr hOv ia hia' ha' ib hib' hb' hHaz tr hTr
    unfold DramOrdered at hOrd; dsimp only at hOrd
    refine rDone_imp_dramAccessDone hInv ?_ a
    refine ite_prop_elim hOrd (fun hkern hOrd => ?_) (fun _ hOrd => ?_)
    · obtain ⟨_, p, hp, hEq⟩ := hOrd
      have hCanS1 : canStartS1 fps st i := by unfold dramAccessOp at hCan; rw [hkern] at hCan; exact hCan
      exact concInv_hbEq_of_rDone hInv hEq (hCanS1.2.2.2.2.2.2.2 p hp (hExt i hiSz p hp))
    · refine ite_prop_elim hOrd (fun hne1 hOrd => ?_) (fun _ hOrd => ?_)
      · have hCanS1 : canStartS1 fps st i := by unfold dramAccessOp at hCan; rw [hne1.2] at hCan; exact hCan
        exact neSrc1_imp_rDone_of_s1 hInv hki hOrd.2 (Or.inl hCanS1)
      · refine ite_prop_elim hOrd (fun hpe2 hOrd => ?_) (fun hpe2 hOrd => ?_)
        · have hCanS2 : canStartS2 fps st i := by unfold dramAccessOp at hCan; rw [hpe2.2] at hCan; exact hCan
          exact peS2_barriers_imp_rDone hInv hki hpe2.1 hCanS2
            (hOrd.elim (Or.inr ∘ Or.inr) (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)))
        · have hS1Ready := dramAccessOp_ready hInv hCan hpe2
          refine ite_prop_elim hOrd
            (fun _ hOrd => neSrc1_imp_rDone_of_s1 hInv hki hOrd hS1Ready)
            (fun hNotNeNonRes hOrd => ?_)
          have hWaitOk := dramAccessOp_waitOk hInv hCan hpe2 hNotNeNonRes
          exact ite_prop_elim hOrd
            (fun _ hOrd => hOrd.elim (fun hHb => concInv_hb_of_src1WaitOk hInv hHb hWaitOk)
                                     (fun hRaw => dramRaw_imp_rDone_of_s1 hInv hki hRaw hS1Ready))
            (fun _ hOrd => concInv_hb_of_src1WaitOk hInv hOrd hWaitOk)
  -- 3. NoStaleScratchRead
  · intro i hiSz b hb hSc hRd
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hCoh := verifyProgramHazards_scratch_coherence fps hHaz i hiSz ib hib'
      (hb' ▸ hSc) (hb' ▸ hRd)
    rw [hb'] at hCoh
    refine ⟨?_, hCoh⟩
    intro x hxLo hxHi
    obtain ⟨p, hpLt, ia, hia, haRes, haPort, haWr, hCov, hOv, _⟩ :=
      verifyProgramHazards_scratch_read_covered fps hHaz i hiSz ib hib' x
        (hb' ▸ hSc) (hb' ▸ hRd) (hb' ▸ hxLo) (hb' ▸ hxHi)
    exact ⟨p, hpLt, fps[p]!.dramAccesses[ia]!, getElem!_pos fps[p]!.dramAccesses ia hia ▸ Array.getElem_mem_toList hia,
      haRes, haPort, haWr, hCov, hb' ▸ hOv⟩


end Vane.Proofs
