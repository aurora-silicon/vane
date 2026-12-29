module

public import Vane.Spec.ConcurrentMachine
import Vane.Proofs.ConcurrentSync.Core.Deadlock
import Vane.Proofs.ConcurrentSync.Core.Invariants
import Vane.Proofs.ConcurrentSync.Core.RaceFree

public section

/-!
# Concurrent ANE Trace Serializability (`Vane.Proofs.ConcurrentSync.Core.Serializable`)

Mazurkiewicz trace serializability of complete concurrent traces. Split from `Vane.Proofs.ConcurrentSync.Core`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.Spec
open Vane.Spec.ConcurrentMachine
open Vane.Proofs

-- ============================================================================
-- 6. Mazurkiewicz Trace Serializability
-- ============================================================================

private def countInv : List MicroOp → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => y.seqIdx.blt x.seqIdx)).length + countInv xs

private theorem countInv_eq_zero_iff_pairwise (l : List MicroOp) :
    countInv l = 0 ↔ l.Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | cons x xs ih =>
    simp only [countInv, Nat.add_eq_zero_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
               Nat.blt_eq, Nat.not_lt, List.pairwise_cons, ih]

private theorem exists_adj_inversion (l : List MicroOp) :
    0 < countInv l → ∃ pre a b suf, l = pre ++ a :: b :: suf ∧ b.seqIdx < a.seqIdx := by
  induction l with
  | nil => intro h; exact absurd h (Nat.lt_irrefl 0)
  | cons x rest ih =>
    intro h
    cases rest with
    | nil => exact absurd h (Nat.lt_irrefl 0)
    | cons y tl =>
      by_cases hxy : y.seqIdx < x.seqIdx
      · exact ⟨[], x, y, tl, rfl, hxy⟩
      · have hle : x.seqIdx ≤ y.seqIdx := Nat.le_of_not_lt hxy
        by_cases hrest : 0 < countInv (y :: tl)
        · obtain ⟨pre, a, b, suf, heq, hlt⟩ := ih hrest
          exact ⟨x :: pre, a, b, suf, congrArg (x :: ·) heq, hlt⟩
        · have hpw : (y :: tl).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) :=
            (countInv_eq_zero_iff_pairwise _).mp (Nat.eq_zero_of_not_pos hrest)
          have hpwFull : (x :: y :: tl).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) :=
            List.Pairwise.cons (fun z hz =>
              (List.mem_cons.mp hz).elim (· ▸ hle)
                (fun hmem => Nat.le_trans hle ((List.pairwise_cons.mp hpw).1 z hmem))) hpw
          rw [(countInv_eq_zero_iff_pairwise _).mpr hpwFull] at h
          exact absurd h (Nat.lt_irrefl 0)

private theorem countInv_swap (pre suf : List MicroOp) (a b : MicroOp) (hlt : b.seqIdx < a.seqIdx) :
    countInv (pre ++ b :: a :: suf) + 1 = countInv (pre ++ a :: b :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, countInv]
    have hba : a.seqIdx.blt b.seqIdx = false := by
      cases h : a.seqIdx.blt b.seqIdx
      · rfl
      · exact absurd (Nat.lt_trans hlt (Nat.blt_eq.mp h)) (Nat.lt_irrefl _)
    have hab : b.seqIdx.blt a.seqIdx = true := Nat.blt_eq.mpr hlt
    simp only [List.filter_cons, hba, hab, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [Nat.add_assoc, Nat.add_right_comm _ (countInv suf) 1, Nat.add_left_comm]
  | cons x xs ih =>
    simp only [List.cons_append, countInv]
    have hFiltLen :
        ((xs ++ b :: a :: suf).filter (fun y => y.seqIdx.blt x.seqIdx)).length =
        ((xs ++ a :: b :: suf).filter (fun y => y.seqIdx.blt x.seqIdx)).length :=
      ((List.Perm.append_left xs (List.Perm.swap a b suf)).filter _).length_eq
    rw [hFiltLen, Nat.add_assoc, ih]

private theorem list_eq_of_pairwise_lt_same_mem (l1 l2 : List MicroOp) :
    l1.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
    l2.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
    (∀ m, m ∈ l1 ↔ m ∈ l2) →
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    intro _ _ hMem
    cases l2 with
    | nil => rfl
    | cons y _ => exact False.elim (List.not_mem_nil ((hMem y).mpr List.mem_cons_self))
  | cons x xs ih =>
    intro h1 h2 hMem
    cases l2 with
    | nil => exact False.elim (List.not_mem_nil ((hMem x).mp List.mem_cons_self))
    | cons y ys =>
      obtain ⟨hxAll, hxsPw⟩ := List.pairwise_cons.mp h1
      obtain ⟨hyAll, hysPw⟩ := List.pairwise_cons.mp h2
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hMem x).mp List.mem_cons_self) with rfl | hxYs
        · rfl
        · rcases List.mem_cons.mp ((hMem y).mpr List.mem_cons_self) with rfl | hyXs
          · rfl
          · exact absurd (Nat.lt_trans (hxAll y hyXs) (hyAll x hxYs)) (Nat.lt_irrefl _)
      subst hxy
      refine congrArg (x :: ·) (ih ys hxsPw hysPw fun m => ⟨?_, ?_⟩)
      · intro hm
        have hne : m ≠ x := fun hEq => Nat.lt_irrefl _ (hEq ▸ hxAll m hm)
        exact (List.mem_cons.mp ((hMem m).mp (List.mem_cons_of_mem x hm))).elim (absurd · hne) id
      · intro hm
        have hne : m ≠ x := fun hEq => Nat.lt_irrefl _ (hEq ▸ hyAll m hm)
        exact (List.mem_cons.mp ((hMem m).mpr (List.mem_cons_of_mem x hm))).elim (absurd · hne) id

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hnot⟩ | ⟨hne, hL2 | hDram⟩
  · exact Or.inl ⟨heq.symm, fun h12 => hnot (h12.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h1 => Or.inl ⟨h1.2, h1.1⟩))⟩
  · rcases hL2 with ⟨h1, h2, a, ha, b, hb, ht1, ht2, hwr, hov⟩
    exact Or.inr ⟨hne.symm, Or.inl ⟨h2, h1, b, hb, a, ha, ht2, ht1, hwr.symm, vIntervalsOverlap_symm _ _ _ _ ▸ hov⟩⟩
  · rcases hDram with ⟨h1, h2, a, ha, b, hb, hop1, hop2, hres, hwr, hov⟩
    exact Or.inr ⟨hne.symm, Or.inr ⟨h2, h1, b, hb, a, ha, hop2, hop1, hres.symm, hwr.symm, vIntervalsOverlap_symm _ _ _ _ ▸ hov⟩⟩

/-- Strict index-order relation: whenever `a` and `b` appear in `l`, `a` appears before `b`. -/
private def InOrder (l : List MicroOp) (a b : MicroOp) : Prop :=
  ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = a → l[j] = b → i < j

private theorem append_cons2_len_lt {α : Type} (pre suf : List α) (a b : α) :
    pre.length < (pre ++ a :: b :: suf).length ∧ pre.length + 1 < (pre ++ a :: b :: suf).length := by
  have hL : (pre ++ a :: b :: suf).length = pre.length + (suf.length + 2) := by
    rw [List.length_append, List.length_cons, List.length_cons]
  rw [hL]
  exact ⟨Nat.lt_add_of_pos_right (Nat.succ_pos _),
         Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos _)) pre.length⟩

private theorem append_cons2_get0 {α : Type} (pre suf : List α) (a b : α)
    (h : pre.length < (pre ++ a :: b :: suf).length) :
    (pre ++ a :: b :: suf)[pre.length]'h = a := by
  rw [List.getElem_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem_cons_zero]

private theorem append_cons2_get1 {α : Type} (pre suf : List α) (a b : α)
    (h : pre.length + 1 < (pre ++ a :: b :: suf).length) :
    (pre ++ a :: b :: suf)[pre.length + 1]'h = b := by
  simp only [List.getElem_append_right (Nat.le_add_right pre.length 1), Nat.add_sub_cancel_left]
  rfl

private theorem not_inOrder_adj_rev (pre suf : List MicroOp) (a b : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) b a) : False := by
  obtain ⟨hi, hj⟩ := append_cons2_len_lt pre suf a b
  exact Nat.not_lt_of_ge (Nat.le_succ _)
    (hOrd (pre.length + 1) pre.length hj hi (append_cons2_get1 pre suf a b hj) (append_cons2_get0 pre suf a b hi))

private theorem getElem_swap_tail {α : Type} (a b : α) (suf : List α) {d : Nat}
    (h2 : 2 ≤ d) (h1 : d < (a :: b :: suf).length) (h2' : d < (b :: a :: suf).length) :
    (a :: b :: suf)[d]'h1 = (b :: a :: suf)[d]'h2' := by
  cases d with
  | zero => cases h2
  | succ d1 => cases d1 with | zero => cases Nat.le_of_succ_le_succ h2 | succ _ => rfl

private def swapIdx (n k : Nat) : Nat :=
  if k = n then n + 1 else if k = n + 1 then n else k

private theorem swapIdx_lt_of_ne {n i j : Nat}
    (hOrd : swapIdx n i < swapIdx n j) (hNe : ¬ (i = n + 1 ∧ j = n)) : i < j := by
  dsimp only [swapIdx] at hOrd
  by_cases hi : i = n
  · rw [hi] at hOrd; simp only [↓reduceIte] at hOrd
    by_cases hj : j = n
    · rw [hj] at hOrd; simp only [↓reduceIte] at hOrd; exact absurd hOrd (Nat.lt_irrefl _)
    · by_cases hj1 : j = n + 1
      · rw [hj1] at hOrd; simp only [hj1 ▸ hj, ↓reduceIte] at hOrd; exact absurd hOrd (Nat.not_lt_of_ge (Nat.le_succ _))
      · simp only [hj, hj1, ↓reduceIte] at hOrd; exact hi ▸ Nat.lt_of_le_of_lt (Nat.le_succ _) hOrd
  · by_cases hi1 : i = n + 1
    · rw [hi1] at hOrd; simp only [hi1 ▸ hi, ↓reduceIte] at hOrd
      by_cases hj : j = n
      · exact absurd ⟨hi1, hj⟩ hNe
      · by_cases hj1 : j = n + 1
        · rw [hj1] at hOrd; simp only [hj1 ▸ hj, ↓reduceIte] at hOrd; exact absurd hOrd (Nat.lt_irrefl _)
        · simp only [hj, hj1, ↓reduceIte] at hOrd; exact hi1 ▸ Nat.lt_of_le_of_ne hOrd (Ne.symm hj1)
    · simp only [hi, hi1, ↓reduceIte] at hOrd
      by_cases hj : j = n
      · rw [hj] at hOrd; simp only [↓reduceIte] at hOrd; exact hj ▸ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hOrd) hi
      · by_cases hj1 : j = n + 1
        · rw [hj1] at hOrd; simp only [hj1 ▸ hj, ↓reduceIte] at hOrd; exact hj1 ▸ Nat.lt_succ_of_lt hOrd
        · simp only [hj, hj1, ↓reduceIte] at hOrd; exact hOrd

private theorem inOrder_swap_of_ne_pair (pre suf : List MicroOp) (a b x y : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) x y) (hNe : ¬ (x = a ∧ y = b)) :
    InOrder (pre ++ b :: a :: suf) x y := by
  intro i j hi hj hxi hyj
  let n := pre.length
  have hLen : (pre ++ b :: a :: suf).length = (pre ++ a :: b :: suf).length := by
    rw [List.length_append, List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_cons]
  obtain ⟨hLt0, hLt1⟩ := append_cons2_len_lt pre suf a b
  have hMapLt : ∀ k, k < (pre ++ b :: a :: suf).length → swapIdx n k < (pre ++ a :: b :: suf).length := by
    intro k hk; dsimp only [swapIdx]
    by_cases h1 : k = n
    · rw [ite_eq_left h1]; exact hLt1
    · rw [ite_eq_right h1]; by_cases h2 : k = n + 1
      · rw [ite_eq_left h2]; exact hLt0
      · rw [ite_eq_right h2]; exact hLen ▸ hk
  have hMapGet : ∀ k (hk : k < (pre ++ b :: a :: suf).length),
      (pre ++ a :: b :: suf)[swapIdx n k]'(hMapLt k hk) = (pre ++ b :: a :: suf)[k]'hk := by
    intro k hk; dsimp only [swapIdx]
    by_cases h1 : k = n
    · subst h1; simp only [↓reduceIte]; exact (append_cons2_get1 pre suf a b _).trans (append_cons2_get0 pre suf b a hk).symm
    · by_cases h2 : k = n + 1
      · subst h2; simp only [Nat.ne_of_gt (Nat.lt_succ_self n), ↓reduceIte]
        exact (append_cons2_get0 pre suf a b _).trans (append_cons2_get1 pre suf b a hk).symm
      · simp only [h1, h2, ↓reduceIte]
        by_cases hlt : k < n
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have hge : n ≤ k := Nat.not_lt.mp hlt
          have hgt : n + 1 < k := Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne hge (Ne.symm h1)) (Ne.symm h2)
          rw [List.getElem_append_right hge, List.getElem_append_right hge]
          exact getElem_swap_tail a b suf (Nat.le_sub_of_add_le' hgt) _ _
  exact swapIdx_lt_of_ne
    (hOrd (swapIdx n i) (swapIdx n j) (hMapLt i hi) (hMapLt j hj)
      ((hMapGet i hi).trans hxi) ((hMapGet j hj).trans hyj))
    (fun ⟨hi3, hj2⟩ => by
      subst hi3; subst hj2
      exact hNe ⟨hxi.symm.trans (append_cons2_get1 pre suf b a hi), hyj.symm.trans (append_cons2_get0 pre suf b a hj)⟩)

private theorem traceEquiv_of_conflict_ordered
    (fps : Array VerifiedTaskFootprint) :
    ∀ k (tr : List MicroOp),
      countInv tr = k →
      tr.Nodup →
      (∀ m, m ∈ tr ↔ m.task < fps.size) →
      (∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr m1 m2) →
      TraceEquiv fps tr (seqTrace fps.size) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro tr hInvEq hNd hMem hConfOrd
    cases k with
    | zero =>
      have hPwLe := (countInv_eq_zero_iff_pairwise tr).mp hInvEq
      have hPwLt : tr.Pairwise (fun a b => a.seqIdx < b.seqIdx) := by
        have hNe := List.pairwise_iff_getElem.mp hNd
        rw [List.pairwise_iff_getElem] at hPwLe ⊢
        intro i j hi hj hij
        exact Nat.lt_of_le_of_ne (hPwLe i j hi hj hij)
          (fun h => hNe i j hi hj hij (microOp_seqIdx_inj h))
      rw [list_eq_of_pairwise_lt_same_mem tr (seqTrace fps.size) hPwLt (seqTrace_pairwise_lt fps.size)
        (fun m => (hMem m).trans (seqTrace_mem_iff fps.size m).symm)]
      exact TraceEquiv.refl _
    | succ k' =>
      obtain ⟨pre, a, b, suf, hTrEq, hbaLt⟩ := exists_adj_inversion tr (hInvEq ▸ Nat.zero_lt_succ k')
      have hNoConf : ¬ MicroOpsConflict fps a b := fun hConf =>
        not_inOrder_adj_rev pre suf a b (hTrEq ▸ hConfOrd b a (microOpsConflict_symm hConf) hbaLt)
      let tr' := pre ++ b :: a :: suf
      have hStep : TraceSwapStep fps tr tr' := hTrEq ▸ TraceSwapStep.swap pre suf a b hNoConf
      have hCountLt : countInv tr' < k' + 1 := by
        have hSwap := countInv_swap pre suf a b hbaLt
        rw [← hTrEq, hInvEq] at hSwap
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq hSwap)
      have hPerm : tr'.Perm tr := hTrEq ▸ List.Perm.append_left pre (List.Perm.swap a b suf)
      have hConfOrd' : ∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr' m1 m2 :=
        fun m1 m2 hC hLt => inOrder_swap_of_ne_pair pre suf a b m1 m2 (hTrEq ▸ hConfOrd m1 m2 hC hLt)
          (fun h12 => hNoConf (h12.1 ▸ h12.2 ▸ hC))
      exact TraceEquiv.head hStep
        (ih (countInv tr') hCountLt tr' rfl (hPerm.nodup_iff.mpr hNd) (fun m => hPerm.mem_iff.trans (hMem m)) hConfOrd')

private theorem evalMicroTrace_append {σ : Type} (sem : MicroOp → σ → Except String σ)
    (l1 l2 : List MicroOp) :
    ∀ s : σ, evalMicroTrace sem (l1 ++ l2) s = (evalMicroTrace sem l1 s >>= evalMicroTrace sem l2) := by
  induction l1 with
  | nil => intro _; rfl
  | cons m ms ih =>
    intro s
    simp only [List.cons_append, evalMicroTrace]
    cases sem m s with
    | error _ => rfl
    | ok s' => exact ih s'

private theorem evalMicroTrace_two {σ : Type} (sem : MicroOp → σ → Except String σ)
    (a b : MicroOp) (s : σ) :
    evalMicroTrace sem [a, b] s = (sem a s >>= sem b) := by
  simp only [evalMicroTrace, bind, Except.bind]
  cases sem a s with
  | error _ => rfl
  | ok s' => dsimp only; cases sem b s' <;> rfl

private theorem evalMicroTrace_swap {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hSwap : TraceSwapStep fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  cases hSwap with
  | swap pre suf a b hNoConf =>
    rw [evalMicroTrace_append, evalMicroTrace_append]
    cases evalMicroTrace sem pre s0 with
    | error _ => rfl
    | ok s1 =>
      change evalMicroTrace sem ([a, b] ++ suf) s1 = evalMicroTrace sem ([b, a] ++ suf) s1
      rw [evalMicroTrace_append, evalMicroTrace_append, evalMicroTrace_two, evalMicroTrace_two, hFR a b hNoConf s1]

private theorem evalMicroTrace_of_traceEquiv {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hEq : TraceEquiv fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  induction hEq with
  | refl _ => rfl
  | head hStep _ ih => exact (evalMicroTrace_swap hFR hStep s0).trans ih

private theorem concTrace_snoc {fps : Array VerifiedTaskFootprint}
    {st0 st1 st2 : ConcState} {tr : List MicroOp} {m : MicroOp}
    (hPre : ConcTrace fps st0 tr st1) (hStep : ConcStep fps st1 m st2) :
    ConcTrace fps st0 (tr ++ [m]) st2 := by
  induction hPre with
  | nil _ => exact ConcTrace.cons hStep (ConcTrace.nil _)
  | cons hS _ ih => exact ConcTrace.cons hS (ih hStep)

private theorem concTrace_inOrder_of_step_guard {fps : Array VerifiedTaskFootprint}
    {st0 st1 : ConcState} {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1)
    {m1 m2 : MicroOp}
    (hGuard : ∀ stA stB trPre trSuf,
      ConcTrace fps st0 trPre stA →
      ConcStep fps stA m2 stB →
      ConcTrace fps stB trSuf st1 →
      tr = trPre ++ m2 :: trSuf →
      microOpDone stA m1 = true) :
    InOrder tr m1 m2 := by
  have hAux : ∀ {sA sB : ConcState} {l : List MicroOp} (hSub : ConcTrace fps sA l sB)
      (hEnd : sB = st1)
      (trPre : List MicroOp) (hPre : ConcTrace fps st0 trPre sA) (hEq : tr = trPre ++ l),
      InOrder l m1 m2 := by
    intro sA sB l hSub
    induction hSub with
    | nil _ => intro _ _ _ _ _ _ hi; cases hi
    | @cons s0 s1 s2 m rest hStep hRest ih =>
      intro hEnd trPre hPre hEq i j hi hj hxi hyj
      subst hEnd
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hxi hyj
          subst hxi; subst hyj
          cases hStep with
          | step hCan =>
            have hD := hGuard s0 _ trPre rest hPre (ConcStep.step hCan) hRest hEq
            rw [canStartOp_not_done hCan] at hD; cases hD
        | succ j' => exact Nat.zero_lt_succ j'
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          simp only [List.getElem_cons_zero] at hyj; subst hyj
          have hDoneS0 := hGuard s0 s1 trPre rest hPre hStep hRest hEq
          cases hStep with
          | step _ =>
            have hDoneS1 := setMicroOpDone_mono s0 m m1 hDoneS0
            have hInRest : m1 ∈ rest := hxi ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
            have hFalse := ((concTrace_nodup_and_mem hRest).2.1 m1 hInRest).1
            rw [hDoneS1] at hFalse; cases hFalse
        | succ j' =>
          exact Nat.succ_lt_succ (ih rfl (trPre ++ [m]) (concTrace_snoc hPre hStep)
            (by rw [List.append_assoc]; exact hEq) i' j'
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (by rw [List.getElem_cons_succ] at hxi; exact hxi)
            (by rw [List.getElem_cons_succ] at hyj; exact hyj))
  exact hAux hTr rfl [] (ConcTrace.nil st0) rfl

private theorem inOrder_trans {l : List MicroOp} {a b c : MicroOp}
    (hbMem : b ∈ l) (h1 : InOrder l a b) (h2 : InOrder l b c) : InOrder l a c := by
  intro i k hi hk hai hck
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hbMem
  exact Nat.lt_trans (h1 i j hi hj hai hbj) (h2 j k hj hk hbj hck)

private theorem l2OpTouches_done_of_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} {a : VerifiedL2Access} {m : MicroOp}
    (hmTask : m.task = k) (hT : l2OpTouches fps m a) (hDone : l2AccessDone fps st k a) :
    microOpDone st m = true := by
  unfold l2AccessDone at hDone; unfold l2OpTouches at hT
  cases m with
  | s1 _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | src1Stage | src1L2 => rw [ha] at hDone; exact hInv.cImpS1 k hDone
    | _ => rw [ha] at hT; exact False.elim hT
  | s2 _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | src2Stage | src2L2 => rw [ha] at hDone; exact hInv.cImpS2 k hDone
    | _ => rw [ha] at hT; exact False.elim hT
  | c _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | resStage => rw [ha] at hDone; exact hInv.rImpC k hDone
    | resL2 =>
      rw [ha] at hDone
      cases hmb : fps[k]!.isMultiBatch with
      | false => rw [hmb] at hDone; exact hDone
      | true => rw [hmb] at hDone; exact hInv.rImpC k hDone
    | _ => rw [ha] at hDone; exact hDone
  | r _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | resStage => rw [ha] at hDone; exact hDone
    | resL2 => rw [ha] at hT hDone; dsimp only at hT; rw [hT] at hDone; exact hDone
    | _ => rw [ha] at hT; exact False.elim hT

private theorem concTrace_inOrder_of_canStart {fps : Array VerifiedTaskFootprint}
    {st0 st1 : ConcState} {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1)
    {m1 m2 : MicroOp} (h : ∀ stA, canStartOp fps stA m2 → microOpDone stA m1 = true) :
    InOrder tr m1 m2 :=
  concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
    cases hStep with | step hc => exact h _ hc

private theorem l2StartOp_le_touched {fps : Array VerifiedTaskFootprint}
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {i : Nat} {b : VerifiedL2Access} {m2 : MicroOp}
    (hm2Task : m2.task = i) (hT2 : l2OpTouches fps m2 b) :
    l2AccessStartOp i b = m2 ∨ InOrder tr (l2AccessStartOp i b) m2 := by
  unfold l2AccessStartOp; unfold l2OpTouches at hT2
  cases m2 with
  | s1 _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases hb : b.role with | src1Stage | src1L2 => exact Or.inl rfl | _ => rw [hb] at hT2; exact False.elim hT2
  | s2 _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases hb : b.role with | src2Stage | src2L2 => exact Or.inl rfl | _ => rw [hb] at hT2; exact False.elim hT2
  | c _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases b.role with
    | src1Stage | src1L2 => exact Or.inr (concTrace_inOrder_of_canStart hTr fun _ hc => hc.2.2.1)
    | src2Stage | src2L2 => exact Or.inr (concTrace_inOrder_of_canStart hTr fun _ hc => hc.2.2.2.1)
    | resStage | resL2 => exact Or.inl rfl
  | r _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases hb : b.role with
    | resStage | resL2 => exact Or.inr (concTrace_inOrder_of_canStart hTr fun _ hc => hc.2.2)
    | _ => rw [hb] at hT2; exact False.elim hT2

private theorem hazOk_of_two_tasks {fps : Array VerifiedTaskFootprint}
    (hHaz : fps.size ≤ 1 ∨ verifyProgramHazards fps = .ok ())
    {t1 t2 : Nat} (hlt : t1 < t2) (ht2 : t2 < fps.size) :
    verifyProgramHazards fps = .ok () :=
  hHaz.elim (fun hLe =>
    absurd (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le t1) hlt)) ht2)
      (Nat.not_lt_of_ge hLe)) id

/-- Mazurkiewicz trace serializability: every complete concurrent execution trace of a
    verified program (`verifyProgramHazards fps = .ok ()` or `fps.size ≤ 1`, with
    `ExtProducersValid fps`) is Mazurkiewicz trace-equivalent to `seqTrace fps.size`, and
    evaluates identically under every `FootprintRespecting` semantics. -/
theorem concurrent_trace_serializable
    (fps : Array VerifiedTaskFootprint)
    (hHaz : fps.size ≤ 1 ∨ verifyProgramHazards fps = .ok ())
    (hExt : ExtProducersValid fps)
    (tr : List MicroOp) (stEnd : ConcState)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    TraceEquiv fps tr (seqTrace fps.size) ∧
    ∀ {σ : Type} (sem : MicroOp → σ → Except String σ),
      FootprintRespecting fps sem →
      ∀ (s0 : σ), evalMicroTrace sem tr s0 = evalMicroTrace sem (seqTrace fps.size) s0 := by
  obtain ⟨hNd, hMem, _⟩ := concurrent_complete_trace_structure fps tr stEnd hTr hDone
  have hConfOrd : ∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr m1 m2 := by
    intro m1 m2 hConf hLt
    rcases hConf with ⟨hSameTask, hNotS1S2⟩ | ⟨hDiffTask, hL2 | hDram⟩
    -- Case 1: same task (`m1.task = m2.task`, not `(s1, s2)` or `(s2, s1)`)
    · apply concTrace_inOrder_of_step_guard hTr
      intro sA _ _ _ hPre hStep _ _
      have hInv := concInv_trace (concInv_init fps) hPre
      cases hStep with
      | step hCan =>
        have hPhLt : m1.phase < m2.phase := by
          unfold MicroOp.seqIdx at hLt; rw [hSameTask] at hLt
          exact Nat.lt_of_add_lt_add_left hLt
        cases m1 <;> cases m2 <;> simp only [MicroOp.task, MicroOp.phase] at hSameTask hPhLt
        all_goals subst hSameTask
        all_goals first
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_refl _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.zero_le _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_succ _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
          | exact absurd (Or.inl ⟨rfl, rfl⟩) hNotS1S2
          | exact hCan.2.2.1
          | exact hInv.cImpS1 _ hCan.2.2
          | exact hCan.2.2.2.1
          | exact hInv.cImpS2 _ hCan.2.2
          | exact hCan.2.2
    -- Case 2: distinct tasks, L2 conflict
    · rcases hL2 with ⟨_, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩
      have hTaskLt := microOp_task_lt_of_seqIdx_lt hDiffTask hLt
      have hHazOk := hazOk_of_two_tasks hHaz hTaskLt hm2Sz
      have hOrdStart : InOrder tr m1 (l2AccessStartOp m2.task b) :=
        concTrace_inOrder_of_step_guard hTr fun sA _ _ _ hPre hStep _ _ => by
          cases hStep with
          | step hCan =>
            exact l2OpTouches_done_of_l2AccessDone (concInv_trace (concInv_init fps) hPre) rfl hT1
              ((concurrent_race_free fps hHazOk hExt _ sA hPre).1 m1.task m2.task hTaskLt hm2Sz a ha b hb hWr hOv hCan)
      rcases l2StartOp_le_touched hTr rfl hT2 with hEq | hStartLt
      · rwa [hEq] at hOrdStart
      · exact inOrder_trans (by rw [hMem]; unfold l2AccessStartOp; cases b.role <;> exact hm2Sz) hOrdStart hStartLt
    -- Case 3: distinct tasks, DRAM conflict
    · rcases hDram with ⟨_, hm2Sz, a, ha, b, hb, hOp1, hOp2, hRes, hWr, hOv⟩
      have hTaskLt := microOp_task_lt_of_seqIdx_lt hDiffTask hLt
      have hHazOk := hazOk_of_two_tasks hHaz hTaskLt hm2Sz
      exact concTrace_inOrder_of_step_guard hTr fun sA _ _ _ hPre hStep _ _ => by
        cases hStep with
        | step hCan =>
          have haDone := (concurrent_race_free fps hHazOk hExt _ sA hPre).2.1
            m1.task m2.task hTaskLt hm2Sz a ha b hb hRes hWr hOv (hOp2 ▸ hCan)
          unfold dramAccessDone at haDone; rw [← hOp1] at haDone; exact haDone
  have hEquiv := traceEquiv_of_conflict_ordered fps (countInv tr) tr rfl hNd hMem hConfOrd
  exact ⟨hEquiv, fun sem hFR s0 => evalMicroTrace_of_traceEquiv hFR hEquiv s0⟩


end Vane.Proofs
