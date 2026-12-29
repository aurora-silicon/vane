module

import Vane.Proofs.ProofHelpers
public import Vane.Proofs.CoreToHwx.MatmulView.Basic

public section

/-!
# CoreIR → `DagAneNode` Semantic Equivalence — Matmul Modes (`Vane.Proofs.CoreToHwx.MatmulView.Matmul`)

`parseCoreMatmulMode?` / `parseCoreMatmulModeLogical?` properties and soundness of
`buildMatmulSliceNodes`. Third submodule of `Vane.Proofs.CoreToHwx.MatmulView`.
The `envSet_ne` helper is renamed `mv_envSet_ne` here because `Vane.Proofs.envSet_ne`
already exists in `Vane.Proofs.CoreToHwx.Extract.Helpers`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.IR
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 5. `parseCoreMatmulMode?`, `buildMatmulSliceNodes`, & `buildCoreMatmulDagNodes`
-- ============================================================================

private theorem f16IsFinite_of_not_bad {s : UInt16} {b : Bool} (h : (!f16IsFinite s || b) = false) : f16IsFinite s = true := by
  cases hf : f16IsFinite s with | true => rfl | false => rw [hf] at h; cases h
private theorem tensorDims_mk_eq {d : TensorDims} {c h w : Nat} (hc : d.c = c) (hh : d.h = h) (hw : d.w = w) :
    d = { c := c, h := h, w := w } := by cases d; cases hc; cases hh; cases hw; rfl
private abbrev matmulCheckBounds (trA trB : Bool) : Nat → Nat → Nat → Nat → Bool := fun heads m k n =>
  decide (heads > 0) && decide (heads ≤ 65535) && decide (m > 0) && decide (m ≤ 2048) &&
  decide (k > 0) && decide (k ≤ 65535) && decide (n > 0) && decide (n ≤ 65535) &&
  decide (Binary.alignUp (2 * k) 64 ≤ 65536) && (!trA || decide (k ≤ 128)) && (!trB || decide (n ≤ 128))
private theorem matmulCheckBounds_pos {trA trB : Bool} {heads m k n : Nat} (hb : matmulCheckBounds trA trB heads m k n = true) :
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n := by
  simp only [matmulCheckBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1.1.1.1.1.1.1.1.1.1, hb.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.2, hb.1.1.1.1.2⟩
private theorem option_ite_some_eq {α : Type} {c : Bool} {x y : α} (h : (if c = true then some x else none) = some y) :
    c = true ∧ x = y := ⟨(option_ite_some_none h).1, Option.some.inj (option_ite_some_none h).2⟩

theorem parseCoreMatmulMode_props
    {trA trB : Bool} {scaleBits : UInt16} {aD bD outD : TensorDims}
    {is4D : Bool} {heads m k n : Nat}
    (haPos : 0 < aD.c ∧ 0 < aD.h ∧ 0 < aD.w)
    (hbPos : 0 < bD.c ∧ 0 < bD.h ∧ 0 < bD.w)
    (h : parseCoreMatmulMode? trA trB scaleBits aD bD outD = some (is4D, heads, m, k, n)) :
    f16IsFinite scaleBits = true ∧
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    (let rA := if trA then k else m
     let cA := if trA then m else k
     let rB := if trB then n else k
     let cB := if trB then k else n
     if is4D then
       aD = { c := heads, h := rA, w := cA } ∧
       bD = { c := heads, h := rB, w := cB } ∧
       outD = { c := heads, h := m, w := n }
     else
       aD = { c := heads * rA, h := 1, w := cA } ∧
       bD = { c := heads * rB, h := 1, w := cB } ∧
       outD = { c := heads * m, h := 1, w := n }) := by
  unfold parseCoreMatmulMode? at h
  obtain ⟨hScOk, h1⟩ := option_ite_none_some h; clear h
  have hFin := f16IsFinite_of_not_bad hScOk; clear hScOk
  dsimp only at h1
  generalize hpA : (if trA then (aD.w, aD.h) else (aD.h, aD.w)) = pA at h1
  generalize hpB : (if trB then (bD.w, bD.h) else (bD.h, bD.w)) = pB at h1
  rcases pA with ⟨m4, ka4⟩; rcases pB with ⟨kb4, n4⟩; dsimp only at h1
  generalize h4Def : (decide (aD.h > 1) || decide (bD.h > 1) ||
      (aD.c == bD.c && ka4 == kb4 && outD.c == aD.c && outD.h == m4 && outD.w == n4)) = is4 at h1
  cases is4 with
  | true =>
    obtain ⟨hCond, hEq⟩ := option_ite_some_eq h1; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩; clear h1
    rcases (Bool.and_eq_true ..).mp hCond with ⟨hMatch, hBnd⟩
    rcases matmulCheckBounds_pos hBnd with ⟨hHp, hMp, hKp, hNp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch; rcases hMatch with ⟨⟨⟨⟨hCab, hKeq⟩, hOc⟩, hOh⟩, hOw⟩
    refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩
    clear h4Def hCond hBnd hFin hHp hMp hKp hNp haPos hbPos
    cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpA hpB ⊢ <;>
      rcases hpA with ⟨rfl, rfl⟩ <;> rcases hpB with ⟨rfl, rfl⟩ <;>
      exact ⟨tensorDims_mk_eq rfl rfl rfl,
             tensorDims_mk_eq hCab.symm (by first | rfl | exact hKeq.symm) (by first | rfl | exact hKeq.symm),
             tensorDims_mk_eq hOc hOh hOw⟩
  | false =>
    have h4a := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h4Def).1
    have haH1 : aD.h = 1 := Nat.le_antisymm (Nat.not_lt.mp (of_decide_eq_false h4a.1)) haPos.2.1
    have hbH1 : bD.h = 1 := Nat.le_antisymm (Nat.not_lt.mp (of_decide_eq_false h4a.2)) hbPos.2.1
    clear h4Def h4a hpA hpB haPos hbPos
    generalize hDimsDef : (if (!trA && !trB) = true then
        if (decide (aD.w > 0) && bD.c % aD.w == 0) = true then
          if (decide (bD.c / aD.w > 0) && aD.c % (bD.c / aD.w) == 0) = true then
            some (bD.c / aD.w, aD.c / (bD.c / aD.w), aD.w, bD.w) else none else none
      else if (trA && !trB) = true then if (aD.c == bD.c) = true then some (1, aD.w, aD.c, bD.w) else none
      else if (!trA && trB) = true then if (aD.w == bD.w) = true then some (1, aD.c, aD.w, bD.c) else none
      else if (aD.c == bD.w) = true then some (1, aD.w, aD.c, bD.c) else none) = dims? at h1
    cases dims? with | none => cases h1 | some quad =>
      rcases quad with ⟨h', m', k', n'⟩
      obtain ⟨hCond, hEq⟩ := option_ite_some_eq h1; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩; clear h1
      rcases (Bool.and_eq_true ..).mp hCond with ⟨hOut, hBnd⟩
      rcases matmulCheckBounds_pos hBnd with ⟨hHp, hMp, hKp, hNp⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hOut; rcases hOut with ⟨⟨hOc, hOh⟩, hOw⟩
      refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩
      clear hCond hBnd hFin hHp hMp hKp hNp
      cases trA <;> cases trB <;>
        simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hDimsDef ⊢
      · obtain ⟨hD1, hD1'⟩ := option_ite_some_none hDimsDef
        obtain ⟨hD2, hD2'⟩ := option_ite_some_none hD1'
        simp only [Bool.and_eq_true, beq_iff_eq] at hD1 hD2
        simp only [Option.some.injEq, Prod.mk.injEq] at hD2'; rcases hD2' with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨tensorDims_mk_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hD2.2)).symm haH1 rfl,
               tensorDims_mk_eq ((Nat.mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hD1.2))).symm hbH1 rfl,
               tensorDims_mk_eq hOc hOh hOw⟩
      all_goals
        obtain ⟨hD1, hD1'⟩ := option_ite_some_none hDimsDef
        simp only [Option.some.injEq, Prod.mk.injEq] at hD1'; rcases hD1' with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨tensorDims_mk_eq (Nat.one_mul _).symm haH1 rfl,
               tensorDims_mk_eq (by first | exact (Nat.one_mul _).symm | exact (beq_iff_eq.mp hD1).symm.trans (Nat.one_mul _).symm)
                 hbH1 (by first | rfl | exact (beq_iff_eq.mp hD1).symm), tensorDims_mk_eq hOc hOh hOw⟩

theorem parseCoreMatmulModeLogical_props
    {trA trB : Bool} {scaleBits : UInt16} {aSh bSh outSh : List Nat} {aD bD outD : TensorDims}
    {is4D : Bool} {heads m k n : Nat}
    (haPos : 0 < aD.c ∧ 0 < aD.h ∧ 0 < aD.w)
    (hbPos : 0 < bD.c ∧ 0 < bD.h ∧ 0 < bD.w)
    (h : parseCoreMatmulModeLogical? trA trB scaleBits aSh bSh outSh aD bD outD = some (is4D, heads, m, k, n)) :
    f16IsFinite scaleBits = true ∧
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    (let rA := if trA then k else m
     let cA := if trA then m else k
     let rB := if trB then n else k
     let cB := if trB then k else n
     if is4D then
       aD = { c := heads, h := rA, w := cA } ∧
       bD = { c := heads, h := rB, w := cB } ∧
       outD = { c := heads, h := m, w := n }
     else
       aD = { c := heads * rA, h := 1, w := cA } ∧
       bD = { c := heads * rB, h := 1, w := cB } ∧
       outD = { c := heads * m, h := 1, w := n }) := by
  unfold parseCoreMatmulModeLogical? at h
  obtain ⟨hScOk, h1⟩ := option_ite_none_some h; clear h
  have hFin := f16IsFinite_of_not_bad hScOk; clear hScOk
  dsimp only at h1
  rcases aSh with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (change none = _ at h1; cases h1)
  · rcases bSh with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> try (change none = _ at h1; cases h1)
    rcases outSh with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | _⟩⟩⟩ <;> try (change none = _ at h1; cases h1)
    dsimp only at h1
    obtain ⟨hCond, hEq⟩ := option_ite_some_eq h1; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩; clear h1
    rcases (Bool.and_eq_true ..).mp hCond with ⟨hMatch, hBnd⟩
    rcases matmulCheckBounds_pos hBnd with ⟨hHp, hMp, hKp, hNp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨⟨⟨⟨⟨⟨⟨hHab, hKeq⟩, hOh⟩, hOm⟩, hOn⟩, haD⟩, hbD⟩, houtD⟩
    refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩
    clear hCond hBnd hFin hHp hMp hKp hNp haPos hbPos
    cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hKeq hOm hOn ⊢ <;>
      exact ⟨tensorDims_eq_of_beq haD, hHab ▸ hKeq ▸ tensorDims_eq_of_beq hbD, hOh ▸ hOm ▸ hOn ▸ tensorDims_eq_of_beq houtD⟩
  · cases a0 with | zero => cases h1 | succ a0 => cases a0 with | succ _ => cases h1 | zero =>
    rcases bSh with _ | ⟨b0, bTail⟩; · cases h1
    cases b0 with | zero => cases h1 | succ b0 => cases b0 with | succ _ => cases h1 | zero =>
    rcases bTail with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases h1
    rcases outSh with _ | ⟨o0, oTail⟩; · cases h1
    cases o0 with | zero => cases h1 | succ o0 => cases o0 with | succ _ => cases h1 | zero =>
    rcases oTail with _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | _⟩⟩⟩ <;> try cases h1
    exact parseCoreMatmulMode_props haPos hbPos h1

/-- Satisfaction predicate for the 4 node kinds emitted by `buildCoreMatmulDagNodes`. -/
@[expose] def MatmulSubNodeSatisfied (cEnv : Env UInt16) : DagAneNode → Prop
  | .reshape cIn cOut inD outD an => ReshapeSatisfied cEnv cIn cOut inD outD an
  | .matmulTr cIn cOut h r c => MatmulTrSatisfied cEnv cIn cOut h r c
  | .neMatmul cA cB cOut h m k n m0 tot sc => NeMatmulSatisfied cEnv cA cB cOut h m k n m0 tot sc
  | .matmulJoin cIns cOut h tot n ms => MatmulJoinSatisfied cEnv cIns cOut h tot n ms
  | _ => False

theorem matmulSubNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : MatmulSubNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    MatmulSubNodeSatisfied cEnv2 cn := by
  cases cn with
  | reshape cIn _ _ _ _ =>
    rcases hsat with ⟨hp, hc, tx, ty, hx, hy, h1, h2, heq⟩
    exact ⟨hp, hc, tx, ty, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | matmulTr cIn _ _ _ _ =>
    rcases hsat with ⟨hp, tx, ty, hx, hy, h1, h2, heq⟩
    exact ⟨hp, tx, ty, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | neMatmul cA cB _ _ _ _ _ _ _ _ =>
    rcases hsat with ⟨hp, ta, tb, ty, ha, hb, hy, h1, h2, h3, heq⟩
    exact ⟨hp, ta, tb, ty, ha, hb, hy,
      (hIn cA List.mem_cons_self).trans h1,
      (hIn cB (List.mem_cons_of_mem _ List.mem_cons_self)).trans h2, hOut.trans h3, heq⟩
  | matmulJoin _ _ _ _ _ _ =>
    rcases hsat with ⟨hp, ty, hy, ts, h1, h2, heq⟩
    exact ⟨hp, ty, hy, ts, hOut.trans h1, coreMatmulJoinInputs_of_agree h2 hIn, heq⟩
  | _ => exact False.elim hsat

theorem evalNeMatmulCell_congr_mv {k : Nat} {sc : UInt16} {a1 a2 b1 b2 : Nat → UInt16}
    (ha : ∀ ki < k, a1 ki = a2 ki) (hb : ∀ ki < k, b1 ki = b2 ki) :
    evalNeMatmulCell k sc a1 b1 = evalNeMatmulCell k sc a2 b2 := by
  unfold evalNeMatmulCell
  rw [list_foldl_congr fun _ ki hki => by have hlt := List.mem_range.mp hki; rw [ha ki hlt, hb ki hlt]]
theorem mv_envSet_ne {env : Env UInt16} {k v : Nat} {val : TensorVal UInt16} (h : v ≠ k) :
    Env.set env k val v = env v := by unfold Env.set; rw [beq_false_of_ne h]; rfl
theorem envSet_eq {env : Env UInt16} {k : Nat} {val : TensorVal UInt16} :
    Env.set env k val k = some val := by unfold Env.set; rw [beq_self_eq_true]; rfl

/-- Soundness of `buildMatmulSliceNodes`: constructs an extended environment on `[nextId, nextId + rem)`
    satisfying every slice `.neMatmul` node and producing `CoreMatmulJoinInputs` whose
    `evalMatmulJoinPixel` matches the full matmul tensor on `[si * 16, min totalM ((si + rem) * 16))`. -/
theorem buildMatmulSliceNodes_sound
    {curA curB : Nat} {heads totalM k n : Nat} {scaleBits : UInt16}
    {taVal tbVal : TensorVal UInt16}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (ha : logicalToDims? taVal.shape = some { c := heads * totalM, h := 1, w := k })
    (hb : logicalToDims? tbVal.shape = some { c := heads * k, h := 1, w := n }) :
    let ta := tensorValToTensorLogical { c := heads * totalM, h := 1, w := k } taVal ha
    let tb := tensorValToTensorLogical { c := heads * k, h := 1, w := n } tbVal hb
    let fullT (bi row : Nat) (ni : Fin n) : UInt16 :=
      if h : bi < heads ∧ row < totalM then
        have hACh : bi * totalM + row < heads * totalM :=
          calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left h.2 _
            _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then
            have hBCh : bi * k + ki < heads * k :=
              calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k h.1
            tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
          else 0x0000)
      else 0x0000
    ∀ (rem si nextId : Nat) (cEnv0 : Env UInt16),
      curA < nextId → curB < nextId →
      cEnv0 curA = some taVal → cEnv0 curB = some tbVal →
      (rem = 0 ∨ (si + rem - 1) * 16 < totalM) →
      let res := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nextId
      res.2.2.2 = nextId + rem ∧
      (∀ v ∈ res.2.1, nextId ≤ v ∧ v < nextId + rem) ∧
      ∃ (cEnv1 : Env UInt16) (ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })),
        (∀ v < nextId, cEnv1 v = cEnv0 v) ∧
        (∀ cn ∈ res.1,
          MatmulSubNodeSatisfied cEnv1 cn ∧
          nextId ≤ cn.outId ∧ cn.outId < nextId + rem ∧
          cn.inIds = [curA, curB]) ∧
        CoreMatmulJoinInputs cEnv1 heads n res.2.1 res.2.2.1 ts ∧
        (∀ (bi : Fin heads) (remM : Nat) (ni : Fin n),
          si * 16 + remM < totalM → remM < rem * 16 →
          evalMatmulJoinPixel heads n ts bi.val remM ni = fullT bi.val (si * 16 + remM) ni) := by
  intro ta tb fullT rem
  induction rem with
  | zero =>
    intro si nextId cEnv0 _ _ _ _ _
    refine ⟨(Nat.add_zero nextId).symm, (fun _ hm => by cases hm), cEnv0, [],
      (fun _ _ => rfl), (fun _ hm => by cases hm), trivial,
      (fun _ _ _ _ hlt => absurd (Nat.zero_mul 16 ▸ hlt) (Nat.not_lt_zero _))⟩
  | succ rem' ih =>
    intro si nextId cEnv0 hALt hBLt hAEnv hBEnv hLim
    have hM0Lt : si * 16 < totalM := by
      rcases hLim with h0 | hlt
      · cases h0
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 (Nat.add_sub_cancel (si + rem') 1 ▸ Nat.le_add_right si rem')) hlt
    let m0 := si * 16; let mi := min 16 (totalM - m0)
    have hmiPos : 0 < mi := Nat.lt_min.mpr ⟨Nat.zero_lt_succ 15, Nat.sub_pos_of_lt hM0Lt⟩
    have hmiBound : m0 + mi ≤ totalM :=
      Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right 16 _) m0) (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hM0Lt)))
    let sliceT : Tensor UInt16 { c := heads * mi, h := 1, w := n } := fun outCh _ ni =>
      have hbi : outCh.val / mi < heads := (Nat.div_lt_iff_lt_mul hmiPos).mpr outCh.isLt
      have hm0mi' : m0 + outCh.val % mi < totalM := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hmiPos) m0) hmiBound
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨outCh.val / mi * totalM + (m0 + outCh.val % mi), mul_add_lt_mul hbi hm0mi'⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then tb ⟨outCh.val / mi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
    have hSlicePos : 0 < heads * mi ∧ 0 < 1 ∧ 0 < n := ⟨Nat.mul_pos hPos.1 hmiPos, Nat.zero_lt_one, hPos.2.2.2⟩
    let tvSlice := tensorToTensorVal { c := heads * mi, h := 1, w := n } sliceT
    have htvSliceLog : logicalToDims? tvSlice.shape = some { c := heads * mi, h := 1, w := n } := logicalToDims_of_4D hSlicePos
    let cEnvMid := Env.set cEnv0 nextId tvSlice
    have hAMid : cEnvMid curA = some taVal := (mv_envSet_ne (Nat.ne_of_lt hALt)).trans hAEnv
    have hBMid : cEnvMid curB = some tbVal := (mv_envSet_ne (Nat.ne_of_lt hBLt)).trans hBEnv
    have hLimRest : rem' = 0 ∨ (si + 1 + rem' - 1) * 16 < totalM := by
      cases rem' with | zero => exact Or.inl rfl | succ r'' =>
      rcases hLim with h0 | hlt; · cases h0
      exact Or.inr (Nat.add_right_comm si 1 (r'' + 1) ▸ hlt)
    obtain ⟨hNidRest, hIdsRest, cEnv1, tsRest, hPresRest, hNodesRest, hJoinRest, hPixRest⟩ :=
      ih (si + 1) (nextId + 1) cEnvMid (Nat.lt_succ_of_lt hALt) (Nat.lt_succ_of_lt hBLt) hAMid hBMid hLimRest
    have hSelfEnv : cEnv1 nextId = some tvSlice := (hPresRest nextId (Nat.lt_succ_self _)).trans envSet_eq
    have hAEnv1 : cEnv1 curA = some taVal := (hPresRest curA (Nat.lt_succ_of_lt hALt)).trans hAMid
    have hBEnv1 : cEnv1 curB = some tbVal := (hPresRest curB (Nat.lt_succ_of_lt hBLt)).trans hBMid
    dsimp only [buildMatmulSliceNodes]
    have hAddEq : nextId + 1 + rem' = nextId + (rem' + 1) := Nat.add_right_comm nextId 1 rem'
    refine ⟨by rw [hNidRest, hAddEq], fun v hv => ?_, cEnv1, ⟨mi, sliceT⟩ :: tsRest,
      fun v hv => (hPresRest v (Nat.lt_succ_of_lt hv)).trans (mv_envSet_ne (Nat.ne_of_lt hv)),
      fun cn hcn => ?_,
      ⟨rfl, ⟨tvSlice, htvSliceLog, hSelfEnv, fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hSlicePos]⟩, hJoinRest⟩,
      fun bi remM ni hTotLt hRemLt => ?_⟩
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      · have hR := hIdsRest v hv'; exact ⟨Nat.le_trans (Nat.le_succ _) hR.1, hAddEq ▸ hR.2⟩
    · rcases List.mem_cons.mp hcn with rfl | hcn'
      · exact ⟨⟨⟨hPos.1, hmiPos, hmiBound⟩, taVal, tbVal, tvSlice, ha, hb, htvSliceLog, hAEnv1, hBEnv1, hSelfEnv,
            fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hSlicePos]⟩,
          Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _), rfl⟩
      · rcases hNodesRest cn hcn' with ⟨hsat, hlo, hhi, hins⟩
        exact ⟨hsat, Nat.le_trans (Nat.le_succ _) hlo, hAddEq ▸ hhi, hins⟩
    · unfold evalMatmulJoinPixel
      by_cases hlt : remM < mi
      · simp only [hlt, bi.isLt, and_self, ↓reduceDIte, sliceT, fullT, hTotLt, mul_add_div hlt, mul_add_mod hlt, m0]
      · have hc : ¬(remM < mi ∧ bi.val < heads) := fun h => hlt h.1
        simp only [hc, ↓reduceDIte]
        have hmiLeRem : mi ≤ remM := Nat.le_of_not_lt hlt
        have hmiEq16 : mi = 16 := by
          by_cases h16 : 16 ≤ totalM - m0
          · exact Nat.min_eq_left h16
          · exfalso
            have hGe : totalM ≤ m0 + remM := by
              rw [← Nat.add_sub_of_le (Nat.le_of_lt hM0Lt)]
              exact Nat.add_le_add_left (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h16)) ▸ hmiLeRem) m0
            exact Nat.not_lt_of_ge hGe hTotLt
        have h16LeRem : 16 ≤ remM := hmiEq16 ▸ hmiLeRem
        have hShiftEq : (si + 1) * 16 + (remM - mi) = si * 16 + remM := by
          rw [hmiEq16, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_sub_of_le h16LeRem]
        have hRemSub : remM - mi < rem' * 16 := by
          rw [hmiEq16]; exact Nat.sub_lt_left_of_lt_add h16LeRem (by rw [Nat.add_comm, ← Nat.succ_mul]; exact hRemLt)
        rw [← hShiftEq]
        exact hPixRest bi (remM - mi) ni (hShiftEq.symm ▸ hTotLt) hRemSub


end Vane.Proofs
