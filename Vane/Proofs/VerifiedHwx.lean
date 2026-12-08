module

public import Vane.VerifiedHwx
public import Vane.Backend.SyncAndEmit
import all Vane.VerifiedHwx
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.CompileGate
import Vane.Proofs.ProofHelpers

public section

/-!
# Sealed `VerifiedHwx` & `VerifiedDemoHwx` Soundness & Completeness Proofs

Proves kernel-clean, axiom-free soundness and completeness of the sealed HWX tokens in
`Vane.VerifiedHwx`:
1. `sealHwx_sound`: any `.ok vh` returned by `sealHwx` preserves the exact bytes and
   LOAD sections and satisfies `validateHwx`, strict `verifyHwxTasksSummary ... true`,
   and `validateSectionsWithInfo`.
2. `sealHwxWithTarget_sound`: additionally guarantees `vh.info.target = expectedTarget`.
3. `sealDemoHwx_sound`: analogous soundness theorem for `sealDemoHwx` with
   `requireKnownTask := false` and `vd.info.target = expectedTarget`.
4. `sealHwx_of_valid` / `sealHwxWithTarget_of_valid` / `sealDemoHwx_of_valid`:
   completeness theorems showing the sealers succeed whenever their verification
   obligations hold.
5. `emitProgram_validated`, `syncAndEmit_sealHwxWithTarget`,
   `compileAneProgram_sealHwxWithTarget`, and `sealHwxWithTarget_concrete_pe_witness`:
   every program emitted by the verified backend (`syncAndEmit` / `compileAneProgram`),
   including the concrete H16 PE `abs` program `witnessPeAneProg`, unconditionally seals
   through `sealHwxWithTarget`.
-/

namespace Vane.Proofs

open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Program
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Proofs.CompileGate
open Vane.Proofs.ProofHelpers

private theorem target_eq_of_bne_false {a b : Target} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem target_bne_self (t : Target) : (t != t) = false := by
  cases t <;> rfl

/-- Any `VerifiedHwx` produced by `sealHwx hwx secs` preserves `hwx` and `secs` and
    satisfies container validation, strict S1–S5 task verification, and section validation. -/
theorem sealHwx_sound
    {hwx : ByteArray} {secs : LoadSections} {vh : VerifiedHwx}
    (h : sealHwx hwx secs = .ok vh) :
    vh.hwx = hwx ∧
    vh.sections = secs ∧
    validateHwx hwx = .ok vh.info ∧
    verifyHwxTasksSummary hwx vh.info true = .ok vh.summary ∧
    validateSectionsWithInfo vh.info secs = .ok () := by
  unfold sealHwx at h
  obtain ⟨info, summary, ⟨⟩, hVal, hVer, hSec, hPure⟩ := except_bind_3 h
  cases hPure
  exact ⟨rfl, rfl, hVal, hVer, hSec⟩

/-- Any `VerifiedHwx` produced by `sealHwxWithTarget expectedTarget hwx secs` additionally
    satisfies `vh.info.target = expectedTarget`. -/
theorem sealHwxWithTarget_sound
    {expectedTarget : Target} {hwx : ByteArray} {secs : LoadSections} {vh : VerifiedHwx}
    (h : sealHwxWithTarget expectedTarget hwx secs = .ok vh) :
    vh.hwx = hwx ∧
    vh.sections = secs ∧
    vh.info.target = expectedTarget ∧
    validateHwx hwx = .ok vh.info ∧
    verifyHwxTasksSummary hwx vh.info true = .ok vh.summary ∧
    validateSectionsWithInfo vh.info secs = .ok () := by
  unfold sealHwxWithTarget at h
  obtain ⟨vh0, hSeal, hTail⟩ := except_bind_ok h
  obtain ⟨hNe, hPure⟩ := except_ite_throw_ok hTail
  cases hPure
  obtain ⟨hHwx, hSecs, hVal, hVer, hSecVal⟩ := sealHwx_sound hSeal
  exact ⟨hHwx, hSecs, target_eq_of_bne_false hNe, hVal, hVer, hSecVal⟩

/-- Any `VerifiedDemoHwx` produced by `sealDemoHwx expectedTarget hwx secs` preserves `hwx`
    and `secs`, matches `expectedTarget`, and satisfies `validateHwx`,
    `verifyHwxTasksSummary ... false`, and `validateSectionsWithInfo`. -/
theorem sealDemoHwx_sound
    {expectedTarget : Target} {hwx : ByteArray} {secs : LoadSections} {vd : VerifiedDemoHwx}
    (h : sealDemoHwx expectedTarget hwx secs = .ok vd) :
    vd.hwx = hwx ∧
    vd.sections = secs ∧
    vd.info.target = expectedTarget ∧
    validateHwx hwx = .ok vd.info ∧
    verifyHwxTasksSummary hwx vd.info false = .ok vd.summary ∧
    validateSectionsWithInfo vd.info secs = .ok () := by
  unfold sealDemoHwx at h
  obtain ⟨info, hVal, hAfterVal⟩ := except_bind_ok h
  obtain ⟨hNe, hAfterTgt⟩ := except_ite_throw_ok hAfterVal
  obtain ⟨summary, ⟨⟩, hVer, hSecVal, hPure⟩ := except_bind_2 hAfterTgt
  cases hPure
  exact ⟨rfl, rfl, target_eq_of_bne_false hNe, hVal, hVer, hSecVal⟩

/-- Completeness of `sealHwx`: any `(hwx, secs)` passing container, strict task, and
    LOAD-section validation seals into a `VerifiedHwx` token. -/
theorem sealHwx_of_valid
    {hwx : ByteArray} {info : HwxInfo} {secs : LoadSections} {summary : TaskVerifySummary}
    (hVal : validateHwx hwx = .ok info)
    (hVer : verifyHwxTasksSummary hwx info true = .ok summary)
    (hSec : validateSectionsWithInfo info secs = .ok ()) :
    ∃ vh, sealHwx hwx secs = .ok vh ∧
      vh.hwx = hwx ∧ vh.info = info ∧ vh.sections = secs ∧ vh.summary = summary := by
  refine ⟨⟨hwx, info, secs, summary⟩, ?_, rfl, rfl, rfl, rfl⟩
  unfold sealHwx
  exact except_bind_eq_ok hVal (except_bind_eq_ok hVer (except_bind_eq_ok hSec rfl))

/-- Completeness of `sealHwxWithTarget`: any validated `(hwx, secs)` matching `expectedTarget`
    seals into a `VerifiedHwx` token. -/
theorem sealHwxWithTarget_of_valid
    {expectedTarget : Target} {hwx : ByteArray} {info : HwxInfo}
    {secs : LoadSections} {summary : TaskVerifySummary}
    (hVal : validateHwx hwx = .ok info)
    (hVer : verifyHwxTasksSummary hwx info true = .ok summary)
    (hSec : validateSectionsWithInfo info secs = .ok ())
    (hTgt : info.target = expectedTarget) :
    ∃ vh, sealHwxWithTarget expectedTarget hwx secs = .ok vh ∧
      vh.hwx = hwx ∧ vh.info = info ∧ vh.sections = secs ∧ vh.summary = summary := by
  obtain ⟨vh, hSeal, hHwx, hInfo, hSecs, hSum⟩ := sealHwx_of_valid hVal hVer hSec
  refine ⟨vh, ?_, hHwx, hInfo, hSecs, hSum⟩
  unfold sealHwxWithTarget
  refine except_bind_eq_ok hSeal ?_
  have hEq : vh.info.target = expectedTarget := hInfo ▸ hTgt
  rw [hEq, target_bne_self]
  rfl

/-- Completeness of `sealDemoHwx`: any validated demo `(hwx, secs)` matching `expectedTarget`
    seals into a `VerifiedDemoHwx` token. -/
theorem sealDemoHwx_of_valid
    {expectedTarget : Target} {hwx : ByteArray} {info : HwxInfo}
    {secs : LoadSections} {summary : TaskVerifySummary}
    (hVal : validateHwx hwx = .ok info)
    (hVer : verifyHwxTasksSummary hwx info false = .ok summary)
    (hSec : validateSectionsWithInfo info secs = .ok ())
    (hTgt : info.target = expectedTarget) :
    ∃ vd, sealDemoHwx expectedTarget hwx secs = .ok vd ∧
      vd.hwx = hwx ∧ vd.info = info ∧ vd.sections = secs ∧ vd.summary = summary := by
  refine ⟨⟨hwx, info, secs, summary⟩, ?_, rfl, rfl, rfl, rfl⟩
  unfold sealDemoHwx
  refine except_bind_eq_ok hVal ?_
  rw [hTgt, target_bne_self]
  exact except_bind_eq_ok hVer (except_bind_eq_ok hSec rfl)

/-- Every `.ok ep` emitted by `emitProgram` has already passed `validateHwx` and
    `validateSectionsWithInfo`. -/
theorem emitProgram_validated
    {spec : ProgramSpec} {ep : EmittedProgram}
    (h : emitProgram spec = .ok ep) :
    validateHwx ep.hwx = .ok ep.info ∧
    validateSectionsWithInfo ep.info ep.sections = .ok () := by
  unfold emitProgram at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, _, hwxBytes, _, _, _, _, h2⟩ := except_bind_4 h1
  obtain ⟨info, secs, ⟨⟩, hVal, _, hSec, hPure⟩ := except_bind_3 h2
  cases hPure
  exact ⟨hVal, hSec⟩

/-- Every `.ok cm` emitted by `syncAndEmit` unconditionally seals through
    `sealHwxWithTarget cm.info.target`. -/
theorem syncAndEmit_sealHwxWithTarget
    {mp : Vane.Machine.MachineProgram} {cm : CompiledMachineProgram}
    (h : syncAndEmit mp = .ok cm) :
    ∃ vh, sealHwxWithTarget cm.info.target cm.hwx cm.sections = .ok vh ∧
      vh.hwx = cm.hwx ∧ vh.info = cm.info ∧ vh.sections = cm.sections ∧
      vh.summary = cm.verifySummary := by
  unfold syncAndEmit at h
  obtain ⟨_, _, _, _, h1⟩ := except_bind_2 h
  extract_lets -underBinder +onlyGivenNames _ _ jpSc at h1
  have hTail : ∀ sc, jpSc sc = .ok cm →
      ∃ vh, sealHwxWithTarget cm.info.target cm.hwx cm.sections = .ok vh ∧
        vh.hwx = cm.hwx ∧ vh.info = cm.info ∧ vh.sections = cm.sections ∧
        vh.summary = cm.verifySummary := by
    intro sc hSc
    dsimp -zeta only [jpSc] at hSc
    obtain ⟨ep, summary, hEmit, hVer, hRest⟩ := except_bind_2 hSc
    obtain ⟨_, hPure⟩ := except_ite_throw_ok hRest
    cases hPure
    obtain ⟨hVal, hSec⟩ := emitProgram_validated hEmit
    exact sealHwxWithTarget_of_valid hVal hVer hSec rfl
  clear_value jpSc
  cases hZero : (mp.scratchBytes == 0) with
  | true =>
    rw [hZero] at h1; simp only [↓reduceIte] at h1
    exact hTail none h1
  | false =>
    rw [hZero] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, _, _, _, h2⟩ := except_bind_2 h1
    exact hTail _ h2

/-- Every `.ok (aneOut, cm)` emitted by `compileAneProgram` unconditionally seals through
    `sealHwxWithTarget cm.info.target`. -/
theorem compileAneProgram_sealHwxWithTarget
    {aneIn aneOut : AneProgram} {stripMode : StripMode} {allowW : Bool}
    {cm : CompiledMachineProgram}
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    ∃ vh, sealHwxWithTarget cm.info.target cm.hwx cm.sections = .ok vh ∧
      vh.hwx = cm.hwx ∧ vh.info = cm.info ∧ vh.sections = cm.sections ∧
      vh.summary = cm.verifySummary := by
  obtain ⟨_, _, c, hSync, hFin⟩ := compileAneProgram_elim h
  rw [finalizeAneCompile_cm_eq hFin]
  exact syncAndEmit_sealHwxWithTarget hSync

/-- Minimal concrete 1x1x1 H16 PE `abs` program used for `sealHwxWithTarget_concrete_pe_witness`
    and exercised live through `compileAneProgram` + `sealHwxWithTarget .h16` in
    `Test/VerifiedHwx.lean`. -/
def witnessPeAneProg : AneProgram :=
  let ty : Vane.IR.TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  {
    graph := {
      target := .h16
      inputs := #[(0, "x", ty)]
      nodes := #[{
        name := "pe_abs"
        op := .pe (.unary .abs)
        inputs := #[0]
        outputs := #[(1, ty)]
      }]
      outputs := #[1]
    }
    inputShortNames := #["x"]
    outputNames := #["y"]
    defaultPlacement := .auto
    nodeMeta := #[{ logicalId := "y", outPlacement := some .auto }]
  }

/-- Conditional specialization of `compileAneProgram_sealHwxWithTarget` to the concrete
    1x1x1 H16 PE `abs` program `witnessPeAneProg`: given a successful `compileAneProgram`
    result whose validated container target is `.h16`, `sealHwxWithTarget .h16` succeeds
    and preserves all verified fields.
    (End-to-end runtime inhabitation of `compileAneProgram witnessPeAneProg .off false` and
    `sealHwxWithTarget .h16` is tested live in `Test/VerifiedHwx.lean`.) -/
theorem sealHwxWithTarget_concrete_pe_witness
    {aneOut : AneProgram} {cm : CompiledMachineProgram}
    (hComp : compileAneProgram witnessPeAneProg .off false = .ok (aneOut, cm))
    (hTgt : cm.info.target = .h16) :
    ∃ vh, sealHwxWithTarget .h16 cm.hwx cm.sections = .ok vh ∧
      vh.hwx = cm.hwx ∧ vh.info = cm.info ∧ vh.sections = cm.sections ∧
      vh.summary = cm.verifySummary := by
  have hSeal := compileAneProgram_sealHwxWithTarget hComp
  rw [hTgt] at hSeal
  exact hSeal

end Vane.Proofs
