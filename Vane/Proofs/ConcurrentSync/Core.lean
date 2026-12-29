module

public import Vane.Backend.SyncAndEmit
public import Vane.Spec.ConcurrentMachine
import all Vane.Verify
import Vane.Proofs.CompileGate
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.ConcurrentSync.Core.Invariants
public import Vane.Proofs.ConcurrentSync.Core.Deadlock
public import Vane.Proofs.ConcurrentSync.Core.RaceFree
public import Vane.Proofs.ConcurrentSync.Core.Serializable
import Vane.Proofs.Verify

public section

/-!
# Concurrent ANE Multi-Task Synchronization & End-to-End Composition (`Vane.Proofs.ConcurrentSync.Core`)

Concrete byte-level memory model non-vacuity (`byteMemSem_footprintRespecting`) and `compileAneProgram_verifyFootprints` / scratch-freshness TCB soundness. Invariants, deadlock freedom, race freedom, and trace serializability live in the `Core.Invariants`, `Core.Deadlock`, `Core.RaceFree`, and `Core.Serializable` submodules, publicly re-exported above.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 7. Concrete Byte-Level Memory Model Non-Vacuity
-- ============================================================================

private theorem microOp_s1_s2_of_phase {m1 m2 : MicroOp}
    (hSame : m1.task = m2.task) (hp1 : m1.phase = 0) (hp2 : m2.phase = 1) :
    m1 = .s1 m1.task ∧ m2 = .s2 m1.task := by
  cases m1 with
  | s2 _ | c _ | r _ => cases hp1
  | s1 t1 =>
    cases m2 with
    | s1 _ | c _ | r _ => cases hp2
    | s2 t2 => exact ⟨rfl, congrArg MicroOp.s2 hSame.symm⟩

private theorem either_write_of_flag {w1 w2 a1 a2 : Bool}
    (hAtLeast : w1 = true ∨ w2 = true) (h1 : w1 = false ∨ a1 = true) (h2 : w2 = false ∨ a2 = true) :
    a1 = true ∨ a2 = true :=
  hAtLeast.elim (fun h => Or.inl (h1.elim (fun hc => by rw [h] at hc; cases hc) id))
                (fun h => Or.inr (h2.elim (fun hc => by rw [h] at hc; cases hc) id))

private theorem same_task_s1_s2_of_no_conflict {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (hNoConf : ¬ MicroOpsConflict fps m1 m2) (hSame : m1.task = m2.task) :
    (m1 = .s1 m1.task ∧ m2 = .s2 m1.task) ∨ (m2 = .s1 m2.task ∧ m1 = .s2 m2.task) :=
  (Classical.byContradiction fun hnot => hNoConf (Or.inl ⟨hSame, hnot⟩)).elim
    (fun ⟨hp1, hp2⟩ => Or.inl (microOp_s1_s2_of_phase hSame hp1 hp2))
    (fun ⟨hp1, hp2⟩ => Or.inr (microOp_s1_s2_of_phase hSame.symm hp2 hp1))

private theorem byteInL2_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInL2Footprint fps m1 w1 addr) (h2 : ByteInL2Footprint fps m2 w2 addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hT1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hT2, hW2, hbLo, hbHi⟩
  have hWr := either_write_of_flag hAtLeastOneWrite hW1 hW2
  have hOv := vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · rcases same_task_s1_s2_of_no_conflict hNoConf hSame with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
    · rw [hm1] at hT1; rw [hm2] at hT2; rw [← hSame] at hb
      rw [(hIntra _ hm1Sz).1 a ha b hb hT1 hT2 hWr] at hOv; cases hOv
    · rw [hm1] at hT1; rw [hm2] at hT2; rw [hSame] at ha hm1Sz
      rw [vIntervalsOverlap_symm, (hIntra _ hm1Sz).1 b hb a ha hT2 hT1 hWr.symm] at hOv; cases hOv
  · exact hNoConf (Or.inr ⟨hSame, Or.inl ⟨hm1Sz, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩⟩)

private theorem byteInDram_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {res : BarResource} {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInDramFootprint fps m1 w1 res addr) (h2 : ByteInDramFootprint fps m2 w2 res addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hOp1, hRes1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hOp2, hRes2, hW2, hbLo, hbHi⟩
  have hWr := either_write_of_flag hAtLeastOneWrite hW1 hW2
  have hOv := vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · rcases same_task_s1_s2_of_no_conflict hNoConf hSame with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
    · rw [hm1] at hOp1; rw [hm2] at hOp2; rw [← hSame] at hb
      rw [(hIntra _ hm1Sz).2 a ha b hb hOp1 hOp2 (hRes1.trans hRes2.symm) hWr] at hOv; cases hOv
    · rw [hm1] at hOp1; rw [hm2] at hOp2; rw [hSame] at ha hm1Sz
      rw [vIntervalsOverlap_symm, (hIntra _ hm1Sz).2 b hb a ha hOp2 hOp1 (hRes2.trans hRes1.symm) hWr.symm] at hOv; cases hOv
  · exact hNoConf (Or.inr ⟨hSame, Or.inr ⟨hm1Sz, hm2Sz, a, ha, b, hb, hOp1, hOp2,
      hRes1.trans hRes2.symm, hWr, hOv⟩⟩)

/-- Any concrete byte-level `ByteMicroOpSem` over `ByteMemState` satisfies `FootprintRespecting fps`
    (non-vacuity witness for `FootprintRespecting`). -/
theorem byteMemSem_footprintRespecting
    (fps : Array VerifiedTaskFootprint)
    (hIntra : IntraTaskS1S2Disjoint fps)
    (b : ByteMicroOpSem fps) :
    FootprintRespecting fps b.toSem := by
  intro m1 m2 hNoConf s
  simp only [ByteMicroOpSem.toSem, bind, Except.bind, Except.ok.injEq]
  have hRead12 := b.readDeps m1 s (b.step m2 s)
    (fun a ha => (b.l2Frame m2 s a (fun hw2 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2)).symm)
    (fun r a ha => (b.dramFrame m2 s r a (fun hw2 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2)).symm)
  have hRead21 := b.readDeps m2 s (b.step m1 s)
    (fun a ha => (b.l2Frame m1 s a (fun hw1 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 ha)).symm)
    (fun r a ha => (b.dramFrame m1 s r a (fun hw1 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 ha)).symm)
  have hL2Eq : ∀ addr, (b.step m2 (b.step m1 s)).l2 addr = (b.step m1 (b.step m2 s)).l2 addr := by
    intro addr
    by_cases hw1 : ByteInL2Footprint fps m1 true addr
    · rw [b.l2Frame m2 (b.step m1 s) addr (fun hw2 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2)]
      exact hRead12.1 addr hw1
    · by_cases hw2 : ByteInL2Footprint fps m2 true addr
      · rw [b.l2Frame m1 (b.step m2 s) addr hw1]; exact (hRead21.1 addr hw2).symm
      · rw [b.l2Frame m2 (b.step m1 s) addr hw2, b.l2Frame m1 s addr hw1,
            b.l2Frame m1 (b.step m2 s) addr hw1, b.l2Frame m2 s addr hw2]
  have hDramEq : ∀ res addr,
      (b.step m2 (b.step m1 s)).readDram res addr = (b.step m1 (b.step m2 s)).readDram res addr := by
    intro res addr
    by_cases hw1 : ByteInDramFootprint fps m1 true res addr
    · rw [b.dramFrame m2 (b.step m1 s) res addr (fun hw2 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2)]
      exact hRead12.2 res addr hw1
    · by_cases hw2 : ByteInDramFootprint fps m2 true res addr
      · rw [b.dramFrame m1 (b.step m2 s) res addr hw1]; exact (hRead21.2 res addr hw2).symm
      · rw [b.dramFrame m2 (b.step m1 s) res addr hw2, b.dramFrame m1 s res addr hw1,
            b.dramFrame m1 (b.step m2 s) res addr hw1, b.dramFrame m2 s res addr hw2]
  cases h1 : b.step m2 (b.step m1 s) with
  | mk l2A scA sfA kA =>
    cases h2 : b.step m1 (b.step m2 s) with
    | mk l2B scB sfB kB =>
      congr 1
      · funext a; have := hL2Eq a; rw [h1, h2] at this; exact this
      · funext a; have := hDramEq .scratch a; rw [h1, h2] at this; exact this
      · funext i a; have := hDramEq (.surface i "") a; rw [h1, h2] at this; exact this
      · funext a; have := hDramEq .kernel a; rw [h1, h2] at this; exact this


-- ============================================================================
-- 8. `compileAneProgram_verifyFootprints`
-- ============================================================================

private theorem checkRange_ok_cs {lo hi : Nat} {f : Nat → Except String Unit}
    (h : checkRange lo hi f = .ok ()) :
    ∀ i, lo ≤ i → i < hi → f i = .ok () := by
  intro i hlo hhi
  have haux : ∀ d lo, d = hi - lo → checkRange lo hi f = .ok () → lo ≤ i → i < hi → f i = .ok () := by
    intro d
    induction d with
    | zero =>
      intro lo hd _ hlo' hhi'
      exact absurd (Nat.lt_of_le_of_lt hlo' hhi') (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero hd.symm))
    | succ r ih =>
      intro lo hd hchk hlo' hhi'
      have hlt : lo < hi := Nat.lt_of_le_of_lt hlo' hhi'
      unfold checkRange at hchk
      simp only [hlt, ↓reduceDIte] at hchk
      cases hflo : f lo with
      | error _ => rw [hflo] at hchk; cases hchk
      | ok u =>
        cases u; rw [hflo] at hchk
        rcases Nat.lt_or_eq_of_le hlo' with hgt | hEq
        · have hd' : r = hi - (lo + 1) := by
            rw [Nat.sub_add_eq, ← hd, Nat.add_sub_cancel]
          exact ih (lo + 1) hd' hchk hgt hhi'
        · subst hEq; exact hflo
  exact haux (hi - lo) lo rfl h hlo hhi

/-- Extracting all structural S5 guarantees directly from `verifyHwxTasksWithFootprints`. -/
theorem verifyHwxTasksWithFootprints_props
    (hwx : ByteArray) (info : HwxInfo)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
    (hOk : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    fps.size = summary.total ∧
    ExtProducersValid fps ∧
    verifyProgramHazards fps = .ok () := by
  unfold verifyHwxTasksWithFootprints at hOk
  obtain ⟨_, tasks, hRead, hDec, h1⟩ := except_bind_2 hOk; clear hOk hRead hDec
  extract_lets -underBinder +onlyGivenNames jpMax at h1
  obtain ⟨hMax, h2⟩ := except_ite_prop_throw_ok h1; clear h1 hMax
  dsimp -zeta only [jpMax] at h2; clear jpMax
  extract_lets -underBinder +onlyGivenNames jpK at h2
  have hKEx : ∃ kb, jpK kb = .ok (summary, fps) := by
    cases hk : info.kernelSection with
    | none => rw [hk] at h2; exact ⟨none, h2⟩
    | some _ => rw [hk] at h2; obtain ⟨kb, _, h⟩ := except_bind_ok h2; exact ⟨kb, h⟩
  obtain ⟨_, h3⟩ := hKEx; clear h2
  dsimp -zeta only [jpK] at h3; clear jpK
  obtain ⟨stLoop, hLoop, h4⟩ := except_bind_ok h3; clear h3 hLoop
  extract_lets -underBinder +onlyGivenNames jpT0 at h4
  obtain ⟨hTotNe0, h5⟩ := except_ite_throw_ok h4; clear h4
  dsimp -zeta only [jpT0] at h5
  extract_lets -underBinder +onlyGivenNames jpSz at h5
  obtain ⟨hSzMatch, h6⟩ := except_ite_throw_ok h5; clear h5
  dsimp -zeta only [jpSz] at h6
  simp only [Bool.true_and, beq_eq_false_iff_ne, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hTotNe0 hSzMatch
  have hCondHaz : (stLoop.2.2.2.2.2.2.2.2.2.2.2.size == tasks.size &&
      stLoop.2.2.2.2.2.2.2.2.2.2.2.size > 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨hSzMatch.2, Nat.pos_of_ne_zero (hSzMatch.1 ▸ hTotNe0)⟩
  simp only [hCondHaz, ↓reduceIte] at h6; clear hCondHaz hTotNe0
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, hHaz, hExtChk, hRel, hPure⟩ := except_bind_3 h6; clear h6 hRel
  cases hPure
  refine ⟨hSzMatch.1, ?_, hHaz⟩
  intro i hi p hp
  have hiOk := checkRange_ok_cs hExtChk i (Nat.zero_le i) hi
  rw [hp] at hiOk; dsimp only at hiOk
  by_cases hlt : p < i
  · exact hlt
  · rw [ite_eq_right hlt] at hiOk; cases hiOk

/-- Every `.ok (aneOut, cm)` emitted by `compileAneProgram` passes `verifyHwxTasksWithFootprints`,
    producing footprints `fps` with `fps.size = cm.verifySummary.total`, `ExtProducersValid fps`,
    and `verifyProgramHazards fps = .ok ()`. -/
theorem compileAneProgram_verifyFootprints
    (aneProg : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ExtProducersValid fps ∧
      (fps.size > 1 → verifyProgramHazards fps = .ok ()) ∧
      verifyProgramHazards fps = .ok () := by
  have hSum := CompileGate.compileAneProgram_verified h
  unfold verifyHwxTasksSummary at hSum
  cases hFp : verifyHwxTasksWithFootprints cm.hwx cm.info true with
  | error _ => rw [hFp] at hSum; cases hSum
  | ok pair =>
    rcases pair with ⟨summary, fps⟩
    rw [hFp] at hSum
    simp only [Except.map, Except.ok.injEq] at hSum
    obtain ⟨hSz, hExt, hHaz⟩ := verifyHwxTasksWithFootprints_props cm.hwx cm.info summary fps hFp
    exact ⟨summary, fps, rfl, hSz.trans (congrArg TaskVerifySummary.total hSum), hExt, fun _ => hHaz, hHaz⟩

/-- Direct TCB soundness: `verifyScratchReadIntegrity fps = .ok ()` implies `ScratchDepDistFresh fps`. -/
theorem verifyScratchReadIntegrity_implies_ScratchDepDistFresh
    (fps : Array VerifiedTaskFootprint)
    (hOk : verifyScratchReadIntegrity fps = .ok ()) :
    ScratchDepDistFresh fps := by
  intro i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  obtain ⟨h1, h2⟩ := verifyScratchReadIntegrity_depDist_fresh fps hOk i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  exact ⟨fun hp1 => (h1 hp1).2, fun hp2 => (h2 hp2).2⟩

/-- Direct TCB soundness: `verifyProgramHazards fps = .ok ()` implies `ScratchDepDistFresh fps`. -/
theorem verifyProgramHazards_implies_ScratchDepDistFresh
    (fps : Array VerifiedTaskFootprint)
    (hOk : verifyProgramHazards fps = .ok ()) :
    ScratchDepDistFresh fps := by
  intro i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  obtain ⟨h1, h2⟩ := verifyProgramHazards_scratch_depDist_fresh fps hOk i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  exact ⟨fun hp1 => (h1 hp1).2, fun hp2 => (h2 hp2).2⟩


end Vane.Proofs
