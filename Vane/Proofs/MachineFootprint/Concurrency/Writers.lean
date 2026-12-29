module

public import Vane.Proofs.MachineFootprint.Common
import all Vane.Verify
import Vane.Proofs.MachineFootprint.StepEquiv.Helpers

public section

/-! # Concrete `FootprintRespecting` Instance — `Writers` (`Vane.Proofs.MachineFootprint.Concurrency.Writers`)

Disjointness arithmetic, `SurfaceWriter`/`WriterWf`, per-port writers, and writer commutation lemmas; first submodule of `Vane.Proofs.MachineFootprint.Concurrency`. -/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 3. Concrete `FootprintRespecting` Instance
-- ============================================================================

private theorem lt_div2_of_two_mul_lt_even {i e : Nat} (he : e % 2 = 0) (hlt : 2 * i < e) :
    i < e / 2 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero he
  rw [hk, Nat.mul_div_right _ (Nat.zero_lt_succ 1)]
  exact Nat.lt_of_mul_lt_mul_left (hk ▸ hlt)

theorem two_mul_add_two_le_of_lt_even {i e : Nat} (he : e % 2 = 0) (hlt : 2 * i < e) :
    2 * i + 2 ≤ e := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero he
  rw [hk] at hlt ⊢
  exact Nat.mul_succ 2 i ▸ Nat.mul_le_mul_left 2 (Nat.lt_of_mul_lt_mul_left hlt)

private theorem mod2_of_mod64_c {n : Nat} (h : n % 64 = 0) : n % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨32, rfl⟩ (Nat.dvd_of_mod_eq_zero h))

private theorem disj_of_not_in_interval {lo hi x : Nat} (h : ¬ (lo ≤ x ∧ x < hi)) :
    hi ≤ x ∨ x < lo :=
  if h1 : x < lo then Or.inr h1 else Or.inl (Nat.le_of_not_lt fun h2 => h ⟨Nat.le_of_not_lt h1, h2⟩)

private theorem not_in_interval_lt_or_ge {lo hi x : Nat} (h : ¬ (lo ≤ x ∧ x < hi)) :
    x < lo ∨ hi ≤ x :=
  (disj_of_not_in_interval h).elim Or.inr Or.inl

theorem range_disj_of_cell_disj {lo hi i : Nat}
    (h : hi ≤ 2 * i ∨ 2 * i + 2 ≤ lo) : hi ≤ 2 * i ∨ 2 * i < lo :=
  h.elim Or.inl fun h2 => Or.inr (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h2)

theorem even_disj_range {off lo hi : Nat} (hev : off % 2 = 0)
    (h : off + 2 ≤ lo ∨ hi ≤ off) : hi ≤ 2 * (off / 2) ∨ 2 * (off / 2) < lo := by
  rw [two_mul_div2_eq hev]
  exact h.elim (fun h1 => Or.inr (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h1)) Or.inl

theorem two_mul_cell_disj_contra {i : Nat}
    (h : 2 * i + 2 ≤ 2 * i ∨ 2 * i + 2 ≤ 2 * i) : False :=
  have hlt : 2 * i < 2 * i + 2 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)
  h.elim (Nat.not_le_of_gt hlt) (Nat.not_le_of_gt hlt)

theorem even_cell_disj_contra {off : Nat} (hev : off % 2 = 0)
    (h : off + 2 ≤ 2 * (off / 2) ∨ 2 * (off / 2) + 2 ≤ off) : False := by
  rw [two_mul_div2_eq hev] at h
  have hlt : off < off + 2 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)
  exact h.elim (Nat.not_le_of_gt hlt) (Nat.not_le_of_gt hlt)

private theorem vIntervalsOverlap_of_sub_not_disj {alo ahi blo bhi lo1 hi1 lo2 hi2 : Nat}
    (haLo : alo ≤ lo1) (haHi : hi1 ≤ ahi) (hbLo : blo ≤ lo2) (hbHi : hi2 ≤ bhi)
    (hNot : ¬ (hi1 ≤ lo2 ∨ hi2 ≤ lo1)) :
    vIntervalsOverlap alo ahi blo bhi = true := by
  unfold vIntervalsOverlap
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨Nat.lt_of_le_of_lt haLo (Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => hNot (Or.inr h)) hbHi),
         Nat.lt_of_le_of_lt hbLo (Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun h => hNot (Or.inl h)) haHi)⟩

theorem nat_lt_of_ble {a b : Nat} (h : (a + 1).ble b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

private theorem memTargetRes_eq_of_same_output {info : HwxInfo}
    {surfRes : ValidatedSurface → BarResource} {addr : UInt64} {sp1 sp2 : Nat} {r1 r2 : BarResource}
    (h1 : MemTargetRes info surfRes (.outputSurf addr sp1) r1)
    (h2 : MemTargetRes info surfRes (.outputSurf addr sp2) r2) : r1 = r2 := by
  rcases h1 with ⟨s1, hf1, rfl⟩
  rcases h2 with ⟨s2, hf2, rfl⟩
  rw [hf1] at hf2; cases hf2; rfl

private theorem l2OpTouches_of_empty {fps : Array VerifiedTaskFootprint} {m : MicroOp}
    {a : VerifiedL2Access} (h : l2OpTouches #[] m a) : l2OpTouches fps m a := by
  unfold l2OpTouches at h ⊢
  generalize a.role = role at h ⊢
  cases role <;> cases m <;> first | exact h | cases h

theorem l2_disjoint_of_not_conflict
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {w1 w2 : Bool} {lo1 hi1 lo2 hi2 : Nat}
    (hW : w1 = true ∨ w2 = true)
    (hc1 : L2Covered fps[m1.task]! m1 w1 lo1 hi1)
    (hc2 : L2Covered fps[m2.task]! m2 w2 lo2 hi2) :
    hi1 ≤ lo2 ∨ hi2 ≤ lo1 := by
  rcases hc1 with ⟨a, haMem, haT, haW, haLo, haHi⟩
  rcases hc2 with ⟨b, hbMem, hbT, hbW, hbLo, hbHi⟩
  by_cases hDisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1
  · exact hDisj
  · exfalso
    have hOv := vIntervalsOverlap_of_sub_not_disj haLo haHi hbLo hbHi hDisj
    have hWrite : a.isWrite = true ∨ b.isWrite = true := by
      rcases hW with rfl | rfl
      · exact Or.inl (haW.resolve_left Bool.noConfusion)
      · exact Or.inr (hbW.resolve_left Bool.noConfusion)
    exact hNoConf (Or.inr ⟨hne, Or.inl ⟨ht1, ht2, a, haMem, b, hbMem,
      l2OpTouches_of_empty haT, l2OpTouches_of_empty hbT, hWrite, hOv⟩⟩)

theorem dram_disjoint_of_not_conflict
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {w1 w2 : Bool} {tgt1 tgt2 : MemTarget} {lo1 hi1 lo2 hi2 : Nat}
    (hW : w1 = true ∨ w2 = true)
    (hSame : (∃ s1 s2, tgt1 = .scratch s1 ∧ tgt2 = .scratch s2) ∨
             (∃ addr s1 s2, tgt1 = .outputSurf addr s1 ∧ tgt2 = .outputSurf addr s2))
    (hc1 : DramCovered info surfRes fps[m1.task]! m1.task m1 w1 tgt1 lo1 hi1)
    (hc2 : DramCovered info surfRes fps[m2.task]! m2.task m2 w2 tgt2 lo2 hi2) :
    hi1 ≤ lo2 ∨ hi2 ≤ lo1 := by
  rcases hc1 with ⟨a, haMem, haOp, haRes, haW, haLo, haHi⟩
  rcases hc2 with ⟨b, hbMem, hbOp, hbRes, hbW, hbLo, hbHi⟩
  have hResEq : a.resource = b.resource := by
    rcases hSame with ⟨s1, s2, rfl, rfl⟩ | ⟨addr, s1, s2, rfl, rfl⟩
    · simp only [MemTargetRes] at haRes hbRes; rw [haRes, hbRes]
    · exact memTargetRes_eq_of_same_output haRes hbRes
  by_cases hDisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1
  · exact hDisj
  · exfalso
    have hOv := vIntervalsOverlap_of_sub_not_disj haLo haHi hbLo hbHi hDisj
    have hWrite : a.isWrite = true ∨ b.isWrite = true := by
      rcases hW with rfl | rfl
      · exact Or.inl haW
      · exact Or.inr hbW
    exact hNoConf (Or.inr ⟨hne, Or.inr ⟨ht1, ht2, a, haMem, b, hbMem, haOp, hbOp, hResEq, hWrite, hOv⟩⟩)

/-- Abstract surface writer over a touched-cell predicate `touches` bounded by `[0, hi)`,
    unifying 3D `MemPort`, 2D `PeRedDstPort`, 4D `NeViewDstPort`, and 3D `NeMatmulDstPort`. -/
structure SurfaceWriter where
  hi : Nat
  touches : Nat → Prop
  apply : Surface UInt16 → (Nat → Nat → Nat → Option UInt16) → Surface UInt16

structure WriterWf (w : SurfaceWriter) : Prop where
  hiEven : w.hi % 2 = 0
  sizeEq : ∀ buf v, (w.apply buf v).size = max buf.size (w.hi / 2)
  outsideEq : ∀ buf v i, ¬ w.touches i → (w.apply buf v).getD i none = buf.getD i none
  insideCongr : ∀ buf1 buf2 v i, w.touches i →
    buf1.getD i none = buf2.getD i none →
    (w.apply buf1 v).getD i none = (w.apply buf2 v).getD i none
  cellDichotomy : ∀ i,
    (∀ buf1 buf2 v, buf1.size = buf2.size → (w.apply buf1 v).getD i none = (w.apply buf2 v).getD i none) ∨
    (∀ buf v, (w.apply buf v).getD i none = buf.getD i none)
  nonempty : ∃ i, w.touches i

theorem l2Covered_sub {fp : VerifiedTaskFootprint} {m : MicroOp} {w : Bool}
    {lo hi lo' hi' : Nat} (hc : L2Covered fp m w lo hi) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    L2Covered fp m w lo' hi' := by
  rcases hc with ⟨a, haMem, haT, haW, haLo, haHi⟩
  exact ⟨a, haMem, haT, haW, Nat.le_trans haLo hlo, Nat.le_trans hhi haHi⟩

theorem dramCovered_sub {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {m : MicroOp} {w : Bool} {tgt : MemTarget}
    {lo hi lo' hi' : Nat} (hc : DramCovered info surfRes fp t m w tgt lo hi)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    DramCovered info surfRes fp t m w tgt lo' hi' := by
  rcases hc with ⟨a, haMem, haOp, haRes, haW, haLo, haHi⟩
  exact ⟨a, haMem, haOp, haRes, haW, Nat.le_trans haLo hlo, Nat.le_trans hhi haHi⟩

private theorem region_writer_wf {α : Type} (w : SurfaceWriter)
    (coord : Nat → Option α) (inRow : Nat → Bool)
    (valOf : (Nat → Nat → Nat → Option UInt16) → α → Option UInt16)
    (hev : w.hi % 2 = 0)
    (hApply : ∀ buf v, w.apply buf v =
      Array.ofFn (n := max buf.size (w.hi / 2)) fun idx =>
        match coord (2 * idx.val) with
        | some c => valOf v c
        | none => if inRow (2 * idx.val) then none else buf.getD idx.val none)
    (hOut : ∀ buf v i, ¬ w.touches i → (w.apply buf v).getD i none = buf.getD i none)
    (hTouchLt : ∀ i, w.touches i → 2 * i < w.hi)
    (hNonempty : ∃ i, w.touches i) :
    WriterWf w := by
  refine ⟨hev, fun buf v => by rw [hApply, Array.size_ofFn], hOut, ?_, ?_, hNonempty⟩
  · intro buf1 buf2 v i hT hEq
    have hlt : i < w.hi / 2 := lt_div2_of_two_mul_lt_even hev (hTouchLt i hT)
    have hlt1 : i < max buf1.size (w.hi / 2) := Nat.lt_of_lt_of_le hlt (Nat.le_max_right _ _)
    have hlt2 : i < max buf2.size (w.hi / 2) := Nat.lt_of_lt_of_le hlt (Nat.le_max_right _ _)
    rw [hApply, hApply, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn, Array.getElem?_ofFn]
    simp only [hlt1, hlt2, ↓reduceDIte, Option.getD_some]
    cases coord (2 * i) with
    | some _ => rfl
    | none =>
      cases inRow (2 * i) with
      | true => rfl
      | false => exact hEq
  · intro i
    cases hc : coord (2 * i) with
    | some c =>
      left; intro buf1 buf2 v hSz
      rw [hApply, hApply, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_ofFn, Array.getElem?_ofFn, hSz]
      by_cases hlt : i < max buf2.size (w.hi / 2) <;> simp only [hlt, ↓reduceDIte, hc, Option.getD_some, Option.getD_none]
    | none =>
      cases hr : inRow (2 * i) with
      | true =>
        left; intro buf1 buf2 v hSz
        rw [hApply, hApply, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_ofFn, Array.getElem?_ofFn, hSz]
        by_cases hlt : i < max buf2.size (w.hi / 2) <;> simp only [hlt, ↓reduceDIte, hc, hr, ↓reduceIte, Option.getD_some, Option.getD_none]
      | false =>
        right; intro buf v
        rw [hApply, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
        by_cases hlt : i < max buf.size (w.hi / 2)
        · simp only [hlt, ↓reduceDIte, hc, hr, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
        · have hNotLt : ¬ i < buf.size := fun h => hlt (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))
          simp only [hlt, ↓reduceDIte, Option.getD_none, Array.getD, hNotLt]

@[expose] def memPortWriter (p : MemPort) (c h w : Nat) : SurfaceWriter where
  hi := p.base + p.extent c h w
  touches := fun i => p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent c h w
  apply := fun buf v => writeRegion buf p c h w (p.extent c h w) v

theorem memPortWriter_wf {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    WriterWf (memPortWriter p c h w) :=
  region_writer_wf (memPortWriter p c h w) (p.coordOf c h w) (p.inWrittenRow c h w (p.extent c h w))
    (fun v x => v x.1 x.2.1 x.2.2) (mf_port_base_ext_even hs)
    (fun buf v => by unfold memPortWriter writeRegion; dsimp only; congr 1; funext idx; cases p.coordOf c h w (2 * idx.val) <;> rfl)
    (fun buf v _ hNot => writeRegion_getD_outside buf hs hc hh hw (not_in_interval_lt_or_ge hNot) v)
    (fun _ hT => hT.2)
    (by
      have h2 := two_mul_div2_eq (mf_port_offset_even hs 0 0 0)
      obtain ⟨hlo, hhi⟩ := mf_port_offset_in_extent hs hc hh hw
      exact ⟨p.offset 0 0 0 / 2, by rw [h2]; exact hlo, by rw [h2]; exact Nat.lt_of_succ_lt hhi⟩)

@[expose] def peRedDstWriter (p : PeRedDstPort) (sN sC : Nat) : SurfaceWriter where
  hi := p.base + p.extent sN sC
  touches := fun i => p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent sN sC
  apply := fun buf v => writePeRedDstRegion buf p sN sC (p.extent sN sC) (fun n c => v n c 0)

theorem peRedDstWriter_wf {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC) :
    WriterWf (peRedDstWriter p sN sC) :=
  region_writer_wf (peRedDstWriter p sN sC) (p.coordOf sN sC) (p.inWrittenRow sN sC)
    (fun v x => v x.1 x.2 0) (peRedDst_base_ext_even hs)
    (fun buf v => by unfold peRedDstWriter writePeRedDstRegion; dsimp only; congr 1; funext idx; cases p.coordOf sN sC (2 * idx.val) <;> rfl)
    (fun buf v _ hNot => writePeRedDstRegion_getD_outside buf hs hN hC (not_in_interval_lt_or_ge hNot) _)
    (fun _ hT => hT.2)
    (by
      have h2 := two_mul_div2_eq (mod2_of_mod64_c hs.1)
      have hPos : 0 < p.extent sN sC := by
        unfold PeRedDstPort.extent; cases p.isL2
        · exact Nat.add_pos_right _ (Nat.zero_lt_succ _)
        · exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hN hC) (Nat.zero_lt_succ _)) (alignUp64_ge_mf _)
      exact ⟨p.base / 2, by rw [h2]; exact Nat.le_refl _, by rw [h2]; exact Nat.lt_add_of_pos_right hPos⟩)

@[expose] def neViewDstWriter (p : NeViewDstPort) (batchN outC h outW : Nat) : SurfaceWriter where
  hi := p.base + p.extent batchN outC h outW
  touches := fun i => p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent batchN outC h outW
  apply := fun buf v => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW)
    (fun ni oc y ox => v (ni * outC + oc) y ox)

theorem neViewDstWriter_wf {p : NeViewDstPort} {batchN outC h outW : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW) (hC : 0 < outC) (hH : 0 < h) (hW : 0 < outW) :
    WriterWf (neViewDstWriter p batchN outC h outW) :=
  region_writer_wf (neViewDstWriter p batchN outC h outW) (p.coordOf batchN outC h outW)
    (p.inWrittenRow batchN outC h outW) (fun v x => v (x.1 * outC + x.2.1) x.2.2.1 x.2.2.2)
    (neViewDst_base_ext_even hs)
    (fun buf v => by unfold neViewDstWriter writeNeViewDstRegion; dsimp only; congr 1; funext idx; cases p.coordOf batchN outC h outW (2 * idx.val) <;> rfl)
    (fun buf v _ hNot => writeNeViewDstRegion_getD_outside buf hs (not_in_interval_lt_or_ge hNot) _)
    (fun _ hT => hT.2)
    (by
      have h2 := two_mul_div2_eq (mod2_of_mod64_c hs.1)
      have hPos : 0 < p.extent batchN outC h outW := by
        unfold NeViewDstPort.extent; rcases hs with ⟨_, hrest⟩
        cases hL2 : p.isL2
        · exact Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos (Nat.zero_lt_succ _) hW) _) _) _) (alignUp64_ge_mf _)
        · simp only [hL2, ↓reduceIte] at hrest
          rcases hrest with ⟨_, _, _, _, hcS, hhS⟩; rw [hhS, hcS]
          exact Nat.lt_of_lt_of_le (Nat.mul_pos hH (Nat.mul_pos hC (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.lt_of_lt_of_le hW (alignUp8_ge_mf _))))) (alignUp64_ge_mf _)
      exact ⟨p.base / 2, by rw [h2]; exact Nat.le_refl _, by rw [h2]; exact Nat.lt_add_of_pos_right hPos⟩)

@[expose] def neMatmulDstWriter (p : NeMatmulDstPort) (b m n : Nat) : SurfaceWriter where
  hi := p.base + p.extent b m n
  touches := neMatmulDstTouchesCell p b m n
  apply := fun buf v => writeNeMatmulDstRegion buf p b m n (p.extent b m n) v

theorem neMatmulDstWriter_wf {p : NeMatmulDstPort} {b m n : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    WriterWf (neMatmulDstWriter p b m n) :=
  region_writer_wf (neMatmulDstWriter p b m n) (p.coordOf b m n) (p.inWrittenRow b m n)
    (fun v x => v x.1 x.2.1 x.2.2) (neMatmulDst_base_ext_even hs)
    (fun buf v => by unfold neMatmulDstWriter writeNeMatmulDstRegion; dsimp only; congr 1; funext idx; cases p.coordOf b m n (2 * idx.val) <;> rfl)
    (fun buf v _ hNot => writeNeMatmulDstRegion_getD_outside buf hs hNot v)
    (fun _ hT => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1))
      (neMatmulDst_touches_in_extent hs hT).2)
    (by
      have h2 := two_mul_div2_eq (mod2_of_mod64_c hs.1)
      refine ⟨p.base / 2, ?_⟩
      unfold neMatmulDstWriter neMatmulDstTouchesCell; dsimp only
      cases hL2 : p.isL2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h2, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.zero_div, Nat.zero_mod]
        exact ⟨Nat.le_refl _, hb, hm, Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ _) hn) (alignUp64_ge_mf _)⟩
      · simp only [↓reduceIte]
        rw [h2]
        refine ⟨Nat.le_refl _, Nat.lt_add_of_pos_right ?_⟩
        unfold NeMatmulDstPort.extent; simp only [hL2, ↓reduceIte]
        exact Nat.lt_of_lt_of_le (Nat.mul_pos hb (Nat.mul_pos hm (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.lt_of_lt_of_le hn (alignUp8_ge_mf _))))) (alignUp64_ge_mf _))

private theorem array_ext_getD {α : Type} {a b : Array α} (d : α)
    (hSz : a.size = b.size) (hGet : ∀ i, a.getD i d = b.getD i d) : a = b := by
  apply Array.ext hSz
  intro i hi1 hi2
  have h := hGet i
  simp only [Array.getD, hi1, hi2, ↓reduceDIte] at h
  exact h

private theorem poisonRange_getD_inside (buf : Surface UInt16) {lo hi i : Nat}
    (hIn : lo ≤ 2 * i ∧ 2 * i < hi) :
    (poisonRange buf lo hi).getD i none = none := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < buf.size
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, hIn, and_self, ↓reduceIte, Option.getD_some]
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]

private theorem writer_poisonRange_comm {w : SurfaceWriter} (hw : WriterWf w)
    (buf : Surface UInt16) {lo hi : Nat} (hDisj : ∀ i, w.touches i → hi ≤ 2 * i ∨ 2 * i < lo)
    (v : Nat → Nat → Nat → Option UInt16) :
    poisonRange (w.apply buf v) lo hi = w.apply (poisonRange buf lo hi) v := by
  apply array_ext_getD none
  · rw [poisonRange_size, hw.sizeEq, hw.sizeEq, poisonRange_size]
  · intro i
    by_cases hInW : w.touches i
    · have hOutP : hi ≤ 2 * i ∨ 2 * i < lo := hDisj i hInW
      rw [poisonRange_getD_outside _ hOutP]
      exact hw.insideCongr buf (poisonRange buf lo hi) v i hInW (poisonRange_getD_outside buf hOutP).symm
    · rw [hw.outsideEq (poisonRange buf lo hi) v i hInW]
      by_cases hInP : lo ≤ 2 * i ∧ 2 * i < hi
      · rw [poisonRange_getD_inside _ hInP, poisonRange_getD_inside _ hInP]
      · have hOutP : hi ≤ 2 * i ∨ 2 * i < lo := disj_of_not_in_interval hInP
        rw [poisonRange_getD_outside _ hOutP, poisonRange_getD_outside _ hOutP, hw.outsideEq buf v i hInW]

theorem writer_poisonRanges_comm {w : SurfaceWriter} (hw : WriterWf w)
    (rs : List L2Range) (buf : Surface UInt16)
    (hDisj : ∀ r ∈ rs, ∀ i, w.touches i → r.hi ≤ 2 * i ∨ 2 * i < r.lo)
    (v : Nat → Nat → Nat → Option UInt16) :
    poisonRanges (w.apply buf v) rs = w.apply (poisonRanges buf rs) v := by
  induction rs generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [writer_poisonRange_comm hw buf (hDisj r (List.mem_cons_self ..)) v]
    exact ih (poisonRange buf r.lo r.hi) (fun r' hr' => hDisj r' (List.mem_cons_of_mem _ hr'))

theorem writer_writer_comm {w1 w2 : SurfaceWriter}
    (hw1 : WriterWf w1) (hw2 : WriterWf w2) (buf : Surface UInt16)
    (hDisj : ∀ i, ¬ (w1.touches i ∧ w2.touches i))
    (v1 v2 : Nat → Nat → Nat → Option UInt16) :
    w2.apply (w1.apply buf v1) v2 = w1.apply (w2.apply buf v2) v1 := by
  apply array_ext_getD none
  · rw [hw2.sizeEq, hw1.sizeEq, hw1.sizeEq, hw2.sizeEq, Nat.max_assoc, Nat.max_comm (w1.hi / 2), ← Nat.max_assoc]
  · intro i
    by_cases hIn1 : w1.touches i
    · have hOut2 : ¬ w2.touches i := fun h2 => hDisj i ⟨hIn1, h2⟩
      rw [hw2.outsideEq (w1.apply buf v1) v2 i hOut2]
      exact (hw1.insideCongr (w2.apply buf v2) buf v1 i hIn1 (hw2.outsideEq buf v2 i hOut2)).symm
    · by_cases hIn2 : w2.touches i
      · rw [hw1.outsideEq (w2.apply buf v2) v1 i hIn1]
        exact hw2.insideCongr (w1.apply buf v1) buf v2 i hIn2 (hw1.outsideEq buf v1 i hIn1)
      · rw [hw2.outsideEq _ v2 i hIn2, hw1.outsideEq _ v1 i hIn1, hw1.outsideEq _ v1 i hIn1, hw2.outsideEq _ v2 i hIn2]

@[expose] def writeProgTarget (st : ProgState) (tgt : MemTarget) (wr : SurfaceWriter)
    (val : Nat → Nat → Nat → Option UInt16) : Except String ProgState :=
  match tgt with
  | .inputSurf _ _ => .error "cannot write to an input surface"
  | .outputSurf addr _ =>
    if st.outputs.any (fun q => q.1.sect.addr == addr) then
      .ok { st with
        outputs := st.outputs.map fun q =>
          if q.1.sect.addr == addr then (q.1, wr.apply q.2 val) else q }
    else
      .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok { st with l2 := wr.apply st.l2 val }
  | .scratch _ => .ok { st with scratch := wr.apply st.scratch val }

theorem writeProgTarget_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) (wr : SurfaceWriter) (val : Nat → Nat → Nat → Option UInt16) :
    writeProgTarget { st with l2 := l2' } tgt wr val =
      (writeProgTarget st tgt wr val).map (fun st' => { st' with l2 := l2' }) := by
  cases tgt with
  | l2 => exact absurd rfl hne
  | inputSurf _ _ | scratch _ => rfl
  | outputSurf addr _ =>
    unfold writeProgTarget; dsimp only
    cases st.outputs.any (fun q => q.1.sect.addr == addr) <;> rfl

theorem writeProgTarget_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
    (hne : tgt ≠ .l2) {wr : SurfaceWriter} {val : Nat → Nat → Nat → Option UInt16}
    (hOk : writeProgTarget st tgt wr val = .ok st') : st'.l2 = st.l2 := by
  cases tgt with
  | l2 => exact absurd rfl hne
  | inputSurf _ _ => cases hOk
  | scratch _ => cases hOk; rfl
  | outputSurf addr _ =>
    unfold writeProgTarget at hOk; dsimp only at hOk
    cases hA : st.outputs.any (fun q => q.1.sect.addr == addr) <;> rw [hA] at hOk <;> cases hOk
    rfl

end Vane.Proofs
