module

public import Vane.Proofs.MachineFootprint.VerifyCommon
public import Vane.Proofs.MachineFootprint.Common
public import Vane.Backend.ValidateDag
import Vane.Proofs.MachineFootprint.Concurrency.Actions

public section

/-!
# Lockstep Simulation Helpers for Aliased-BO Buffer Donation (`Vane.Proofs.DonatedConcurrent.Helpers`)

Defines `NoReadAfterWrite`, `DonSimRel`, and proves `donSim_trace` (single-donation lockstep
simulation along any concurrent trace satisfying `NoReadAfterWrite`).
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

private theorem ite_false_eq_h {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp only [h, ↓reduceIte]

/-- `m`'s task footprint records a DRAM read of `inS`. -/
@[expose] def microReadsInputSurf (info : HwxInfo) (fps : Array VerifiedTaskFootprint)
    (inS : ValidatedSurface) (m : MicroOp) : Prop :=
  ∃ (hk : m.task < fps.size),
    ∃ a ∈ fps[m.task].dramAccesses.toList, ∃ nm,
      a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false

/-- `m` is an `.r` micro-op whose task footprint records a DRAM write to `out0`. -/
@[expose] def microWritesOutputSurf (info : HwxInfo) (fps : Array VerifiedTaskFootprint)
    (out0 : ValidatedSurface) (m : MicroOp) : Prop :=
  ∃ (hi : m.task < fps.size), m = .r m.task ∧
    ∃ b ∈ fps[m.task].dramAccesses.toList, ∃ nm,
      b.resource = .surface (surfaceIndexOf info out0) nm ∧ b.isWrite = true

/-- Trace-level property: no micro-op after any write to `out0` ever reads `inS`. -/
@[expose] def NoReadAfterWrite (info : HwxInfo) (fps : Array VerifiedTaskFootprint)
    (inS out0 : ValidatedSurface) (tr : List MicroOp) : Prop :=
  ∀ (trPre trSuf : List MicroOp) (mW : MicroOp),
    tr = trPre ++ mW :: trSuf →
    microWritesOutputSurf info fps out0 mW →
    ∀ mR ∈ trSuf, ¬ microReadsInputSurf info fps inS mR

private theorem dramCovered_surf_access
    {info : HwxInfo} {fp : VerifiedTaskFootprint} {k : Nat} {m : MicroOp} {isW : Bool}
    {surf : ValidatedSurface} {tgt : MemTarget} {lo hi : Nat}
    (hSurfIdxEq : ∀ s1 s2 : ValidatedSurface, s1.sect.addr = s2.sect.addr →
      myFindSurfaceIndex info s1 = surfaceIndexOf info s2)
    (hTgt : (∃ sp, tgt = .inputSurf surf.sect.addr sp) ∨ (∃ sp, tgt = .outputSurf surf.sect.addr sp))
    (hCov : DramCovered info (mySurfRes info) fp k m isW tgt lo hi) :
    ∃ a ∈ fp.dramAccesses.toList, ∃ nm,
      a.resource = .surface (surfaceIndexOf info surf) nm ∧ a.isWrite = isW := by
  rcases hCov with ⟨a, haMem, _, hRes, haW, _, _⟩
  rcases hTgt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  · rcases hRes with ⟨s, hsFind, haRes⟩
    have h := Array.find?_some hsFind
    have hsAddr : s.sect.addr = surf.sect.addr := beq_iff_eq.mp h
    exact ⟨a, haMem, s.shortName, by
      rw [haRes, mySurfRes, hSurfIdxEq s surf hsAddr],
      haW⟩

/-- Lockstep simulation relation between aliased-BO state `d` and non-donated state `m`
    for a single donation `(inIdx, 0)` where `ins[inIdx]` and `out0` share a mutable buffer
    initialized to `yInit = inputs[inIdx]`. -/
structure DonSimRel
    (ins : Array ValidatedSurface) (inIdx : Nat) (out0 : ValidatedSurface)
    (yInit : Surface UInt16) (outWritten : Bool) (W : Nat → Prop)
    (d : DonatedMicroState) (m : MicroProgState) : Prop where
  donEq : d.donations = [(inIdx, 0)]
  l2Eq : d.base.prog.l2 = m.prog.l2
  scratchEq : d.base.prog.scratch = m.prog.scratch
  src1Eq : d.base.src1Buf = m.src1Buf
  src2Eq : d.base.src2Buf = m.src2Buf
  resEq : d.base.resBuf = m.resBuf
  inSzM : m.prog.inputs.size = ins.size
  inSzD : d.base.prog.inputs.size = ins.size
  inSurfM : ∀ j (hj : j < ins.size), (m.prog.inputs[j]'(inSzM ▸ hj)).1 = ins[j]
  inSurfD : ∀ j (hj : j < ins.size), (d.base.prog.inputs[j]'(inSzD ▸ hj)).1 = ins[j]
  inAgreeNe : ∀ j (hj : j < ins.size), j ≠ inIdx →
    d.base.prog.inputs[j]'(inSzD ▸ hj) = m.prog.inputs[j]'(inSzM ▸ hj)
  inAgreeBefore : outWritten = false → d.base.prog.inputs = m.prog.inputs
  inInitVal : ∀ (hin : inIdx < ins.size), (m.prog.inputs[inIdx]'(inSzM ▸ hin)).2 = yInit
  outShape : ∃ yD yM,
    d.base.prog.outputs = #[(out0, yD)] ∧
    m.prog.outputs = #[(out0, yM)] ∧
    yD.size = yM.size ∧
    yInit.size ≤ yM.size ∧
    (outWritten = false → yD = yInit) ∧
    (∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
            (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none))

private theorem array_find?_eq_of_agree_except
    {ins : Array ValidatedSurface} {inIdx : Nat} {a b : Array (ValidatedSurface × Surface UInt16)}
    {addr : UInt64}
    (hin : inIdx < ins.size)
    (hNe : addr ≠ ins[inIdx].sect.addr)
    (haSz : a.size = ins.size) (hbSz : b.size = ins.size)
    (ha1 : ∀ j (hj : j < ins.size), (a[j]'(haSz ▸ hj)).1 = ins[j])
    (hb1 : ∀ j (hj : j < ins.size), (b[j]'(hbSz ▸ hj)).1 = ins[j])
    (hAgree : ∀ j (hj : j < ins.size), j ≠ inIdx → a[j]'(haSz ▸ hj) = b[j]'(hbSz ▸ hj)) :
    a.find? (fun p => p.1.sect.addr == addr) = b.find? (fun p => p.1.sect.addr == addr) := by
  have hList : ∀ (k : Nat) (hk : k ≤ ins.size),
      (a.toList.drop k).find? (fun p => p.1.sect.addr == addr) =
      (b.toList.drop k).find? (fun p => p.1.sect.addr == addr) := by
    intro k hk
    induction hRem : ins.size - k generalizing k with
    | zero =>
      have hkEq : k = ins.size := Nat.le_antisymm hk (Nat.le_of_sub_eq_zero hRem)
      subst hkEq
      have haD : a.toList.drop ins.size = [] := List.drop_eq_nil_iff.mpr (by rw [Array.length_toList, haSz]; exact Nat.le_refl _)
      have hbD : b.toList.drop ins.size = [] := List.drop_eq_nil_iff.mpr (by rw [Array.length_toList, hbSz]; exact Nat.le_refl _)
      rw [haD, hbD]
    | succ r ih =>
      have hkLt : k < ins.size := Nat.lt_of_sub_eq_succ hRem
      have haDrop : a.toList.drop k = a[k]'(haSz ▸ hkLt) :: a.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (Array.length_toList ▸ haSz ▸ hkLt)
      have hbDrop : b.toList.drop k = b[k]'(hbSz ▸ hkLt) :: b.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (Array.length_toList ▸ hbSz ▸ hkLt)
      rw [haDrop, hbDrop, List.find?_cons, List.find?_cons]
      have hPA : ((a[k]'(haSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by rw [ha1 k hkLt]
      have hPB : ((b[k]'(hbSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by rw [hb1 k hkLt]
      rw [hPA, hPB]
      have hStep : ins.size - (k + 1) = r := by rw [Nat.sub_add_eq, hRem, Nat.add_sub_cancel]
      by_cases hEq : k = inIdx
      · subst hEq
        rw [beq_false_of_ne (Ne.symm hNe)]; exact ih (k + 1) hkLt hStep
      · cases ins[k].sect.addr == addr with
        | true => rw [hAgree k hkLt hEq]
        | false => exact ih (k + 1) hkLt hStep
  rw [← Array.find?_toList, ← Array.find?_toList]
  exact hList 0 (Nat.zero_le _)

private theorem donSim_readBuf_eq
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {tgt : MemTarget}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNotOut : ∀ a sp, tgt ≠ .outputSurf a sp)
    (hGuard : outWritten = true → ∀ sp, tgt ≠ .inputSurf ins[inIdx].sect.addr sp) :
    d.base.prog.readBuf tgt = m.prog.readBuf tgt := by
  cases tgt with
  | l2 => simp only [ProgState.readBuf, hSim.l2Eq]
  | scratch _ => simp only [ProgState.readBuf, hSim.scratchEq]
  | outputSurf a sp => exact False.elim (hNotOut a sp rfl)
  | inputSurf addr sp =>
    simp only [ProgState.readBuf]
    cases hW : outWritten with
    | false => rw [hSim.inAgreeBefore hW]
    | true =>
      have hNe : addr ≠ ins[inIdx].sect.addr := fun hc => hGuard hW sp (by rw [hc])
      rw [array_find?_eq_of_agree_except hin hNe hSim.inSzD hSim.inSzM
            hSim.inSurfD hSim.inSurfM hSim.inAgreeNe]

private theorem syncDonatedInputs_inputs_size (dons : List (Nat × Nat)) (prog : ProgState) :
    (syncDonatedInputs dons prog).inputs.size = prog.inputs.size :=
  Array.size_ofFn

private theorem syncDonatedInputs_single_getElem {prog : ProgState} {inIdx : Nat}
    {out0 : ValidatedSurface} {yD : Surface UInt16}
    (hOut : prog.outputs = #[(out0, yD)]) {j : Nat} (hj : j < prog.inputs.size) :
    (syncDonatedInputs [(inIdx, 0)] prog).inputs[j]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hj) =
      if j = inIdx then (prog.inputs[j].1, yD) else prog.inputs[j] := by
  unfold syncDonatedInputs
  rw [Array.getElem_ofFn]
  dsimp only [List.find?]
  by_cases hEq : j = inIdx
  · subst hEq
    have hOutSz : prog.outputs.size = 1 := by rw [hOut]; rfl
    simp only [BEq.refl, hOutSz, Nat.zero_lt_one, decide_true, Bool.true_and, ↓reduceDIte, ↓reduceIte]
    simp only [hOut]; rfl
  · simp only [hEq, beq_false_of_ne (Ne.symm hEq), Bool.false_and, ↓reduceIte]; rfl

private theorem syncDonatedInputs_single_props
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yD : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yD)]) :
    let prog' := syncDonatedInputs [(inIdx, 0)] prog
    prog'.outputs = prog.outputs ∧
    prog'.l2 = prog.l2 ∧
    prog'.scratch = prog.scratch ∧
    prog'.inputs.size = ins.size ∧
    (∀ j (hj : j < ins.size),
      (prog'.inputs[j]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hSz ▸ hj)).1 =
      (prog.inputs[j]'(hSz ▸ hj)).1) ∧
    (∀ j (hj : j < ins.size), j ≠ inIdx →
      prog'.inputs[j]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hSz ▸ hj) =
      prog.inputs[j]'(hSz ▸ hj)) ∧
    (prog'.inputs[inIdx]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hSz ▸ hin) =
      ((prog.inputs[inIdx]'(hSz ▸ hin)).1, yD)) := by
  have hSz' : (syncDonatedInputs [(inIdx, 0)] prog).inputs.size = ins.size :=
    (syncDonatedInputs_inputs_size [(inIdx, 0)] prog).trans hSz
  refine ⟨rfl, rfl, rfl, hSz', ?_, ?_, ?_⟩
  · intro j hj
    rw [syncDonatedInputs_single_getElem hOut (hSz ▸ hj)]
    by_cases hEq : j = inIdx <;> simp only [hEq, ↓reduceIte]
  · intro j hj hNe
    rw [syncDonatedInputs_single_getElem hOut (hSz ▸ hj), ite_false_eq_h hNe]
  · rw [syncDonatedInputs_single_getElem hOut (hSz ▸ hin)]; simp only [↓reduceIte]

private theorem syncDonatedInputs_single_noop
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yInit)])
    (hInVal : (prog.inputs[inIdx]'(hSz ▸ hin)).2 = yInit) :
    syncDonatedInputs [(inIdx, 0)] prog = prog := by
  have hP := syncDonatedInputs_single_props hin hSz hOut
  cases prog with
  | mk inputs outputs l2 scratch =>
    unfold syncDonatedInputs; dsimp only; congr 1
    apply Array.ext Array.size_ofFn
    intro j hj1 _
    have hj : j < ins.size := hSz ▸ Array.size_ofFn (n := inputs.size) ▸ hj1
    by_cases hEq : j = inIdx
    · subst hEq
      exact hP.2.2.2.2.2.2.trans (Prod.ext rfl hInVal.symm)
    · exact hP.2.2.2.2.2.1 j hj hEq

/-- Syncing `[(inIdx, 0)]` after an update that preserves `outputs` (e.g. `l2`, `scratch`, or no-op)
    preserves `DonSimRel` with the same `outWritten` and `W`. -/
private theorem donSim_sync_sameOut
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (scratch' : Surface UInt16) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := syncDonatedInputs d.donations { d.base.prog with scratch := scratch' },
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations }
      { prog := { m.prog with scratch := scratch' },
        src1Buf := m.src1Buf, src2Buf := m.src2Buf, resBuf := m.resBuf } := by
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
  let progD1 : ProgState := { d.base.prog with scratch := scratch' }
  have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD hOutD
  rw [hSim.donEq]
  exact
    { donEq := rfl
      l2Eq := hSP.2.1.trans hSim.l2Eq
      scratchEq := hSP.2.2.1
      src1Eq := hSim.src1Eq
      src2Eq := hSim.src2Eq
      resEq := hSim.resEq
      inSzM := hSim.inSzM
      inSzD := hSP.2.2.2.1
      inSurfM := hSim.inSurfM
      inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
      inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
      inAgreeBefore := fun hF => by
        have hInEq := hSim.inAgreeBefore hF
        have hNoop : syncDonatedInputs [(inIdx, 0)] progD1 = progD1 :=
          syncDonatedInputs_single_noop (prog := progD1) hin hSim.inSzD (hYBefore hF ▸ hOutD)
            (by simp only [progD1, hInEq]; exact hSim.inInitVal hin)
        rw [hNoop]; exact hInEq
      inInitVal := hSim.inInitVal
      outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }

/-- Syncing `[(inIdx, 0)]` on an unmodified `d.base.prog` preserves `DonSimRel`. -/
private theorem donSim_sync_noop
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := syncDonatedInputs d.donations d.base.prog,
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations } m := by
  have h := donSim_sync_sameOut hin hSim d.base.prog.scratch
  have hM : MicroProgState.mk { m.prog with scratch := d.base.prog.scratch }
      m.src1Buf m.src2Buf m.resBuf = m := by rw [hSim.scratchEq]
  exact hM ▸ h

/-- Syncing `[(inIdx, 0)]` after an output-surface write producing `(yD', yM')` yields
    `DonSimRel` with `outWritten = true` and updated written-cell predicate `W'`. -/
private theorem donSim_sync_newOut
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit yD' yM' : Surface UInt16} {outWritten : Bool} {W W' : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hSz' : yD'.size = yM'.size)
    (hLe' : yInit.size ≤ yM'.size)
    (hCells' : ∀ idx, (W' idx → yD'.getD idx none = yM'.getD idx none) ∧
                      (¬ W' idx → yM'.getD idx none = none ∧ yD'.getD idx none = yInit.getD idx none)) :
    DonSimRel ins inIdx out0 yInit true W'
      { base := { prog := syncDonatedInputs d.donations { d.base.prog with outputs := #[(out0, yD')] },
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations }
      { prog := { m.prog with outputs := #[(out0, yM')] },
        src1Buf := m.src1Buf, src2Buf := m.src2Buf, resBuf := m.resBuf } := by
  let progD1 : ProgState := { d.base.prog with outputs := #[(out0, yD')] }
  have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD rfl
  rw [hSim.donEq]
  exact
    { donEq := rfl
      l2Eq := hSP.2.1.trans hSim.l2Eq
      scratchEq := hSP.2.2.1.trans hSim.scratchEq
      src1Eq := hSim.src1Eq
      src2Eq := hSim.src2Eq
      resEq := hSim.resEq
      inSzM := hSim.inSzM
      inSzD := hSP.2.2.2.1
      inSurfM := hSim.inSurfM
      inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
      inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
      inAgreeBefore := fun hF => by cases hF
      inInitVal := hSim.inInitVal
      outShape := ⟨yD', yM', hSP.1, rfl, hSz', hLe', (fun hF => by cases hF), hCells'⟩ }

/-- Generic cell-invariant preservation for any `SurfaceWriter` satisfying `WriterWf`. -/
private theorem writer_donSim_step {wr : SurfaceWriter} (hWr : WriterWf wr)
    {yD yM yInit : Surface UInt16} {W : Nat → Prop} (v : Nat → Nat → Nat → Option UInt16)
    (hSzEq : yD.size = yM.size) (hInitLe : yInit.size ≤ yM.size)
    (hCells : ∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
                     (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none)) :
    let W' : Nat → Prop := fun idx =>
      W idx ∨ ∀ buf1 buf2 v', buf1.size = buf2.size →
        (wr.apply buf1 v').getD idx none = (wr.apply buf2 v').getD idx none
    (wr.apply yD v).size = (wr.apply yM v).size ∧
    yInit.size ≤ (wr.apply yM v).size ∧
    (∀ idx, (W' idx → (wr.apply yD v).getD idx none = (wr.apply yM v).getD idx none) ∧
            (¬ W' idx → (wr.apply yM v).getD idx none = none ∧ (wr.apply yD v).getD idx none = yInit.getD idx none)) := by
  refine ⟨by rw [hWr.sizeEq, hWr.sizeEq, hSzEq],
    by rw [hWr.sizeEq]; exact Nat.le_trans hInitLe (Nat.le_max_left _ _), fun idx => ⟨?_, ?_⟩⟩
  · rintro (hW | hOv)
    · rcases hWr.cellDichotomy idx with hOv' | hPres
      · exact hOv' yD yM v hSzEq
      · rw [hPres yD v, hPres yM v]; exact (hCells idx).1 hW
    · exact hOv yD yM v hSzEq
  · intro hNotW'
    rcases hWr.cellDichotomy idx with hOv | hPres
    · exact False.elim (hNotW' (.inr hOv))
    · rw [hPres yM v, hPres yD v]; exact (hCells idx).2 fun hW => hNotW' (.inl hW)

private theorem donSim_preserve
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (l2' : Surface UInt16)
    (s1' s2' r' : Nat → Option (Nat → Nat → Nat → Option UInt16)) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { d with base := { prog := { d.base.prog with l2 := l2' }, src1Buf := s1', src2Buf := s2', resBuf := r' } }
      { prog := { m.prog with l2 := l2' }, src1Buf := s1', src2Buf := s2', resBuf := r' } :=
  { donEq := hSim.donEq, l2Eq := rfl, scratchEq := hSim.scratchEq
    src1Eq := rfl, src2Eq := rfl, resEq := rfl
    inSzM := hSim.inSzM, inSzD := hSim.inSzD
    inSurfM := hSim.inSurfM, inSurfD := hSim.inSurfD
    inAgreeNe := hSim.inAgreeNe, inAgreeBefore := hSim.inAgreeBefore
    inInitVal := hSim.inInitVal, outShape := hSim.outShape }

private theorem donSim_readOptLoad_eq
    {info : HwxInfo} {fps : Array VerifiedTaskFootprint}
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {opM : MicroOp} {p? : Option LoadSpec}
    (hSurfIdxEq : ∀ s1 s2 : ValidatedSurface, s1.sect.addr = s2.sect.addr →
      myFindSurfaceIndex info s1 = surfaceIndexOf info s2)
    (hin : inIdx < ins.size) (ht : opM.task < fps.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hOpt : OptLoadWf info (mySurfRes info) fps[opM.task]! opM.task opM p?)
    (hNoRead : outWritten = true → ¬ microReadsInputSurf info fps ins[inIdx] opM) :
    readOptLoad d.base.prog p? = readOptLoad m.prog p? := by
  cases p? with
  | none => rfl
  | some p =>
    have hRdEq : d.base.prog.readBuf p.tgt = m.prog.readBuf p.tgt :=
      donSim_readBuf_eq hin hSim hOpt.noOut fun hW sp hTgt => by
        have hNeL2 : p.tgt ≠ .l2 := by rw [hTgt]; intro hc; cases hc
        have hCov := (hOpt.atCoord 0 hOpt.cPos 0 hOpt.hPos 0 hOpt.wPos).2.2 hNeL2
        rw [getElem!_pos fps opM.task ht] at hCov
        exact hNoRead hW ⟨ht, dramCovered_surf_access hSurfIdxEq (.inl ⟨sp, hTgt⟩) hCov⟩
    dsimp only [readOptLoad, readLoad]; rw [hRdEq]

private theorem donSim_drainDma
    {info : HwxInfo} {fps : Array VerifiedTaskFootprint}
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {opM : MicroOp}
    {tgt : MemTarget} {wr : SurfaceWriter}
    (hSurfIdxEq : ∀ s1 s2 : ValidatedSurface, s1.sect.addr = s2.sect.addr →
      myFindSurfaceIndex info s1 = surfaceIndexOf info s2)
    (hin : inIdx < ins.size) (ht : opM.task < fps.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hIsR : opM = .r opM.task) (hWrWf : WriterWf wr)
    (hNeL2 : tgt ≠ .l2) (hNoIn : ∀ a s, tgt ≠ .inputSurf a s)
    (hDram : ∀ i, wr.touches i → DramCovered info (mySurfRes info) fps[opM.task]! opM.task opM true tgt (2 * i) (2 * i + 2)) :
    match execAction (.drainDma opM.task tgt wr) m with
    | .error e =>
      (execAction (.drainDma opM.task tgt wr) d.base >>= fun base' =>
        pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }) = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        (execAction (.drainDma opM.task tgt wr) d.base >>= fun base' =>
          pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }) = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ microWritesOutputSurf info fps out0 opM) := by
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, _, hYCells⟩ := hSim.outShape
  simp only [execAction, congrFun hSim.resEq opM.task]
  cases m.resBuf opM.task with
  | none => rfl
  | some outVal =>
    cases hTgt : tgt with
    | l2 => exact absurd hTgt hNeL2
    | inputSurf a sp => exact absurd hTgt (hNoIn a sp)
    | scratch sp =>
      simp only [writeProgTarget, bind, Except.bind, pure, Except.pure, hSim.scratchEq]
      exact ⟨_, outWritten, W, rfl, donSim_sync_sameOut hin hSim _, fun h => .inl h⟩
    | outputSurf addr sp =>
      simp only [writeProgTarget, hOutM, hOutD]
      have hAny (y : Surface UInt16) : (#[(out0, y)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by
        rw [← Array.any_toList]; simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hAny yM, hAny yD]
      by_cases hAddr : (out0.sect.addr == addr) = true
      · have hAddrEq : addr = out0.sect.addr := (beq_iff_eq.mp hAddr).symm
        have hMap (y : Surface UInt16) :
            (#[(out0, y)].map fun q => if (q.1.sect.addr == addr) = true then (q.1, wr.apply q.2 outVal) else q) =
              #[(out0, wr.apply y outVal)] := by
          rw [List.map_toArray]; simp only [List.map_cons, List.map_nil, hAddrEq, BEq.refl, ↓reduceIte]
        simp only [hAddr, ↓reduceIte, hMap yM, hMap yD, bind, Except.bind, pure, Except.pure]
        have hWR := writer_donSim_step hWrWf outVal hYSz hYInitLe hYCells
        refine ⟨_, true, _, rfl, donSim_sync_newOut hin hSim hWR.1 hWR.2.1 hWR.2.2, fun _ => .inr ?_⟩
        obtain ⟨i, hTi⟩ := hWrWf.nonempty
        have hCov := hDram i hTi
        rw [getElem!_pos fps opM.task ht] at hCov
        exact ⟨ht, hIsR, dramCovered_surf_access hSurfIdxEq (.inr ⟨sp, hAddrEq ▸ hTgt⟩) hCov⟩
      · simp only [hAddr, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]

/-- Single micro-op simulation step between `donatedMicroStep` and `machineMicroStep`. -/
private theorem donSim_step
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {opM : MicroOp}
    (hSurfIdxEq : ∀ s1 s2 : ValidatedSurface, s1.sect.addr = s2.sect.addr →
      myFindSurfaceIndex info s1 = surfaceIndexOf info s2)
    (hin : inIdx < ins.size) (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNoRead : outWritten = true → ¬ microReadsInputSurf info fps ins[inIdx] opM) :
    match machineMicroStep ops opM m with
    | .error e => donatedMicroStep ops opM d = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        donatedMicroStep ops opM d = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ microWritesOutputSurf info fps out0 opM) := by
  by_cases hm : opM.task < ops.size
  · obtain ⟨act, hActEq, hActWf⟩ := action_of_microStep hSz hWf hFp opM hm
    unfold donatedMicroStep; rw [hActEq d.base, hActEq m]
    cases act with
    | noop =>
      simp only [execAction, bind, Except.bind, pure, Except.pure]
      cases opM with
      | s1 _ | s2 _ | c _ => exact ⟨_, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | r _ => exact ⟨_, outWritten, W, rfl, donSim_sync_noop hin hSim, fun h => .inl h⟩
    | load t p1? p2? stage? =>
      rcases hActWf with ⟨rfl, hNotR, hlp1, hlp2, _⟩
      have hPairEq : readLoadPair d.base.prog p1? p2? = readLoadPair m.prog p1? p2? := by
        unfold readLoadPair
        rw [donSim_readOptLoad_eq hSurfIdxEq hin (hSz ▸ hm) hSim hlp2 hNoRead,
            donSim_readOptLoad_eq hSurfIdxEq hin (hSz ▸ hm) hSim hlp1 hNoRead]
      simp only [execAction, hPairEq]
      cases readLoadPair m.prog p1? p2? with
      | error _ => rfl
      | ok p =>
        cases opM with
        | r t' => exact absurd rfl (hNotR t')
        | s1 _ | s2 _ | c _ =>
          simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
          exact ⟨_, outWritten, W, rfl, donSim_preserve hSim _ _ _ m.resBuf, fun h => .inl h⟩
    | computeL2 t wr need2 makeOut =>
      rcases hActWf with ⟨rfl, hIsC, _, _⟩
      have hFetchEq : fetchSrcs d.base opM.task need2 makeOut = fetchSrcs m opM.task need2 makeOut := by
        unfold fetchSrcs; rw [hSim.src1Eq, hSim.src2Eq]
      simp only [execAction, hFetchEq]
      cases fetchSrcs m opM.task need2 makeOut with
      | none => rfl
      | some outVal =>
        rw [hIsC]; simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
        exact ⟨_, outWritten, W, rfl, donSim_preserve hSim _ m.src1Buf m.src2Buf m.resBuf, fun h => .inl h⟩
    | computeDma t dstStage? need2 makeOut =>
      rcases hActWf with ⟨rfl, hIsC, _⟩
      have hFetchEq : fetchSrcs d.base opM.task need2 makeOut = fetchSrcs m opM.task need2 makeOut := by
        unfold fetchSrcs; rw [hSim.src1Eq, hSim.src2Eq]
      simp only [execAction, hFetchEq]
      cases fetchSrcs m opM.task need2 makeOut with
      | none => rfl
      | some outVal =>
        rw [hIsC]; simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
        exact ⟨_, outWritten, W, rfl, donSim_preserve hSim _ m.src1Buf m.src2Buf _, fun h => .inl h⟩
    | drainDma t tgt wr =>
      rcases hActWf with ⟨rfl, hIsR, hWrWf, hNeL2, hNoIn, hDram⟩
      have hDrain := donSim_drainDma hSurfIdxEq hin (hSz ▸ hm) hSim hIsR hWrWf hNeL2 hNoIn hDram
      cases opM with
      | s1 _ | s2 _ | c _ => cases hIsR
      | r _ => exact hDrain
  · have hNone : ops[opM.task]? = none := Array.getElem?_eq_none (Nat.not_lt.mp hm)
    unfold donatedMicroStep machineMicroStep; rw [hNone]
    simp only [bind, Except.bind, pure, Except.pure]
    cases opM with
    | s1 _ | s2 _ | c _ => exact ⟨_, outWritten, W, rfl, hSim, fun h => .inl h⟩
    | r _ => exact ⟨_, outWritten, W, rfl, donSim_sync_noop hin hSim, fun h => .inl h⟩

/-- Multi-step lockstep simulation along any trace `tr` satisfying `NoReadAfterWrite`. -/
theorem donSim_trace
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16}
    (hSurfIdxEq : ∀ s1 s2 : ValidatedSurface, s1.sect.addr = s2.sect.addr →
      myFindSurfaceIndex info s1 = surfaceIndexOf info s2)
    (hin : inIdx < ins.size) (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht))) :
    ∀ (tr : List MicroOp) {outWritten : Bool} {W : Nat → Prop}
      {d : DonatedMicroState} {m mEnd : MicroProgState},
      DonSimRel ins inIdx out0 yInit outWritten W d m →
      NoReadAfterWrite info fps ins[inIdx] out0 tr →
      (outWritten = true → ∀ mR ∈ tr, ¬ microReadsInputSurf info fps ins[inIdx] mR) →
      evalMicroTrace (machineMicroStep ops) tr m = .ok mEnd →
      ∃ dEnd outWrittenEnd WEnd,
        evalMicroTrace (donatedMicroStep ops) tr d = .ok dEnd ∧
        DonSimRel ins inIdx out0 yInit outWrittenEnd WEnd dEnd mEnd := by
  intro tr
  induction tr with
  | nil =>
    intro outWritten W d _ _ hSim _ _ hEval
    cases hEval; exact ⟨d, outWritten, W, rfl, hSim⟩
  | cons opM rest ih =>
    intro _ _ d m _ hSim hNRAW hNoRem hEval
    simp only [evalMicroTrace, bind, Except.bind] at hEval ⊢
    have hStep := donSim_step hSurfIdxEq hin hSz hWf hFp hSim (fun hW => hNoRem hW opM (List.mem_cons_self ..))
    cases hM1 : machineMicroStep ops opM m with
    | error _ => rw [hM1] at hEval; cases hEval
    | ok m1 =>
      rw [hM1] at hEval hStep
      rcases hStep with ⟨d1, outWritten1, W1, hD1, hSim1, hImp1⟩
      rw [hD1]
      have hNRAWRest : NoReadAfterWrite info fps ins[inIdx] out0 rest :=
        fun trPre trSuf mW hEq => hNRAW (opM :: trPre) trSuf mW (by rw [List.cons_append, hEq])
      have hNoRem1 : outWritten1 = true → ∀ mR ∈ rest, ¬ microReadsInputSurf info fps ins[inIdx] mR := by
        intro hW1 mR hInRest
        rcases hImp1 hW1 with hW0 | hWriteOp
        · exact hNoRem hW0 mR (List.mem_cons_of_mem _ hInRest)
        · exact hNRAW [] rest opM rfl hWriteOp mR hInRest
      exact ih hSim1 hNRAWRest hNoRem1 hEval

end Vane.Proofs
