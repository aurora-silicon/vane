module

public import Vane.Backend.SyncAndEmit
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.ProofHelpers

public section

/-!
# Shared `compileAneProgram`, `finalizeAneCompile`, and `syncAndEmit` Gate Proofs

Unifies the duplicated `compileAneProgram` / `finalizeAneCompile` / `syncAndEmit`
inversion proofs across `BackendDag`, `BackendStripDag`, and `ConcurrentSync.Core`
into a single shared module:

1. `validateDonationsHwx_def`: exposes `validateDonationsHwx` in terms of
   `validateDonationsHwxRaw` without requiring downstream proof modules to
   `import all Vane.Backend.SyncAndEmit`.
2. `syncAndEmit_verified`: every `.ok cm` emitted by `syncAndEmit` passes
   `verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary`.
3. `finalizeAneCompile_elim` / `finalizeAneCompile_cm_eq`: unfolds
   `finalizeAneCompile` once into `aneOut = a`, `cm = c`, the donation /
   BAR 3 scratch `depDist` / `neMatmul keepLive` gates, and the exact
   strip-appropriate strict multi-output DAG validator branch.
4. `compileAneProgram_elim` / `compileAneProgram_verified`: unfolds
   `compileAneProgram` once across `.off`, `.fixed`, and `.auto` (unstripped L2
   fast path, H-strip rolling loop, W-strip pass, and BAR 3 fallback) into
   `∃ a mp c, syncAndEmit mp = .ok c ∧ finalizeAneCompile aneIn a c = .ok (aneOut, cm)`.
-/

namespace Vane.Proofs.CompileGate

open Vane.Ane
open Vane.Verify
open Vane.Backend.SyncAndEmit
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Proofs.ProofHelpers

private theorem except_ite_branch_ok {ε α : Type} {c : Bool} {t e : Except ε α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r)
    (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

private theorem except_ite_prop_branch_ok {ε α : Type} {p : Prop} [Decidable p]
    {t e : Except ε α} {r : α} {P : Prop}
    (h : (if p then t else e) = .ok r)
    (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ht h
  · rw [ite_eq_right hp] at h; exact he h

private theorem forIn_list_inv {α β : Type} (P : β → Prop)
    (f : α → β → Except String (ForInStep β))
    (hPres : ∀ x a step, P a → f x a = .ok step →
      match step with | .yield b => P b | .done b => P b)
    (l : List α) :
    ∀ (init res : β), P init → forIn l init f = .ok res → P res := by
  induction l with
  | nil => intro init res hInit h; rw [List.forIn_nil] at h; cases h; exact hInit
  | cons x xs ih =>
    intro init res hInit h
    rw [List.forIn_cons] at h
    obtain ⟨step, hfx, hRest⟩ := except_bind_ok h
    have hP := hPres x init step hInit hfx
    cases step with
    | done _ => cases hRest; exact hP
    | yield b => exact ih b res hP hRest

private theorem forIn_range_inv {β : Type} (P : β → Prop)
    (r : Std.Legacy.Range) (f : Nat → β → Except String (ForInStep β))
    (hPres : ∀ x a step, P a → f x a = .ok step →
      match step with | .yield b => P b | .done b => P b)
    (init res : β) (hInit : P init) (h : forIn r init f = .ok res) : P res := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact forIn_list_inv P f hPres _ init res hInit h

/-- Expose `validateDonationsHwx` in terms of `validateDonationsHwxRaw` without requiring
    downstream proof modules to `import all Vane.Backend.SyncAndEmit`. -/
theorem validateDonationsHwx_def (aneIn : AneProgram) (cm : CompiledMachineProgram) :
    validateDonationsHwx aneIn cm =
      validateDonationsHwxRaw aneIn cm.hwx cm.info
        (cm.machine.donations.map fun d => (d.inputSurfIdx, d.outputSurfIdx)) := by
  unfold validateDonationsHwx; rfl

/-- Every `.ok cm` emitted by `syncAndEmit` passes `verifyHwxTasksSummary cm.hwx cm.info true`. -/
theorem syncAndEmit_verified (mp : Vane.Machine.MachineProgram) (cm : CompiledMachineProgram)
    (h : syncAndEmit mp = .ok cm) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  unfold syncAndEmit at h
  obtain ⟨_, _, hPrep, hLoop, h1⟩ := except_bind_2 h; clear h hPrep hLoop
  extract_lets -underBinder +onlyGivenNames _ _ jpSc at h1
  have hTail : ∀ sc, jpSc sc = .ok cm → verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
    intro sc hSc
    dsimp -zeta only [jpSc] at hSc; clear jpSc h1
    obtain ⟨_, _, _, hVer, hSc⟩ := except_bind_2 hSc
    obtain ⟨_, hSc⟩ := except_ite_throw_ok hSc
    cases hSc; exact hVer
  clear_value jpSc
  refine except_ite_branch_ok h1 (hTail none) fun h2 => ?_
  obtain ⟨_, _, _, _, h3⟩ := except_bind_2 h2; exact hTail _ h3

/-- Complete elimination of `finalizeAneCompile aneIn a c = .ok (aneOut, cm)`:
    exposes `aneOut = a`, `cm = c`, the unconditional donation / BAR 3 scratch `depDist` /
    `neMatmul keepLive` gates, and the exact strip-appropriate strict multi-output DAG validator branch. -/
theorem finalizeAneCompile_elim
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm)) :
    aneOut = a ∧
    cm = c ∧
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        cm.verifySummary.total > aneIn.graph.nodes.size ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        cm.verifySummary.total > aneIn.graph.nodes.size ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  unfold finalizeAneCompile at h
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, hDon, hDep, hKeep, hBr⟩ := except_bind_3 h
  cases h1 : (a.stripCount == 1) with
  | true =>
    rw [h1] at hBr; simp only [↓reduceIte] at hBr
    obtain ⟨⟨⟩, hV, hP⟩ := except_bind_ok hBr; cases hP
    exact ⟨rfl, rfl, hDon, hDep, hKeep, Or.inl ⟨beq_iff_eq.mp h1, hV⟩⟩
  | false =>
    rw [h1] at hBr; simp only [Bool.false_eq_true, ↓reduceIte] at hBr
    cases h2 : (a.stripAxis == 2 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size) with
    | true =>
      rw [h2] at hBr; simp only [↓reduceIte] at hBr
      obtain ⟨⟨⟩, hV, hP⟩ := except_bind_ok hBr; cases hP
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      exact ⟨rfl, rfl, hDon, hDep, hKeep, Or.inr (Or.inl ⟨h2.1.1, h2.1.2, h2.2, hV⟩)⟩
    | false =>
      rw [h2] at hBr; simp only [Bool.false_eq_true, ↓reduceIte] at hBr
      cases h3 : (a.stripAxis == 3 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size) with
      | true =>
        rw [h3] at hBr; simp only [↓reduceIte] at hBr
        obtain ⟨⟨⟩, hV, hP⟩ := except_bind_ok hBr; cases hP
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
        exact ⟨rfl, rfl, hDon, hDep, hKeep, Or.inr (Or.inr ⟨h3.1.1, h3.1.2, h3.2, hV⟩)⟩
      | false =>
        rw [h3] at hBr; simp only [Bool.false_eq_true, ↓reduceIte] at hBr
        cases hBr

/-- `finalizeAneCompile` returns the exact `CompiledMachineProgram` passed in. -/
theorem finalizeAneCompile_cm_eq
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm)) : cm = c :=
  (finalizeAneCompile_elim h).2.1

private theorem tryAuto2DStripLoop_sync
    {aneSplit : AneProgram} {hFull wFull : Nat} {radii : Array Nat} {maxTasks wStep : Nat} :
    ∀ fuel curH a mp c,
      tryAuto2DStripLoop aneSplit hFull wFull radii maxTasks wStep fuel curH = some (a, mp, c) →
      syncAndEmit mp = .ok c
  | 0, _, _, _, _, h => by simp [tryAuto2DStripLoop] at h
  | fuel + 1, curH, a, mp, c, h => by
    unfold tryAuto2DStripLoop at h
    by_cases hGt : curH > hFull
    · rw [ite_eq_left hGt] at h; cases h
    · rw [ite_eq_right hGt] at h
      cases hAtt : (do
        let aneCasc ← Vane.Backend.Cascade.unroll2DStripCascade aneSplit hFull wFull radii maxTasks wStep curH
        let mp' ← Vane.Backend.MemoryPlan.planMemory aneCasc
        if mp'.scratchBytes != 0 then
          throw s!"2D strip cascade still requires {mp'.scratchBytes} B DRAM scratch"
        let cm' ← syncAndEmit mp'
        pure (aneCasc, mp', cm')) with
      | ok res =>
        rw [hAtt] at h; cases h
        obtain ⟨_, mp', _, _, hRest⟩ := except_bind_2 hAtt
        obtain ⟨_, hRest2⟩ := except_ite_throw_ok hRest
        obtain ⟨cm', hSync, hPure⟩ := except_bind_ok hRest2
        cases hPure; exact hSync
      | error msg =>
        rw [hAtt] at h; dsimp only at h
        cases hTx : isTextSizeExceededError msg with
        | false => rw [hTx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          rw [hTx] at h; simp only [↓reduceIte] at h
          by_cases hLe1 : Vane.Tiling.ceilDiv hFull curH ≤ 1
          · rw [ite_eq_left hLe1] at h; cases h
          · rw [ite_eq_right hLe1] at h
            exact tryAuto2DStripLoop_sync fuel _ a mp c h

private theorem tryAuto2DStripPlan_sync
    {aneSplit : AneProgram} {hFull wFull : Nat} {radii : Array Nat} {maxTasks : Nat}
    {a : AneProgram} {mp : Vane.Machine.MachineProgram} {c : CompiledMachineProgram}
    (h : tryAuto2DStripPlan aneSplit hFull wFull radii maxTasks = some (a, mp, c)) :
    syncAndEmit mp = .ok c := by
  unfold tryAuto2DStripPlan at h
  cases hCh : chooseAuto2DStripPlan aneSplit hFull wFull radii maxTasks with
  | none => rw [hCh] at h; cases h
  | some p => rw [hCh] at h; exact tryAuto2DStripLoop_sync 16 p.2 a mp c h

private theorem tryAutoWStripLoop_sync
    {aneSplit : AneProgram} {wFull minW : Nat} :
    ∀ (fuel curW : Nat) (a : AneProgram) (mp : Vane.Machine.MachineProgram) (c : CompiledMachineProgram),
      tryAutoWStripLoop aneSplit wFull minW fuel curW = some (a, mp, c) →
      syncAndEmit mp = .ok c
  | 0, _, _, _, _, h => by simp [tryAutoWStripLoop] at h
  | fuel + 1, curW, a, mp, c, h => by
    unfold tryAutoWStripLoop at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i res hAtt
        cases h
        obtain ⟨_, _, hRest0⟩ := except_bind_ok hAtt
        refine except_ite_prop_branch_ok hRest0 (fun hErr => by cases hErr) (fun hRest1 => ?_)
        obtain ⟨mp', _, hRest2⟩ := except_bind_ok hRest1
        obtain ⟨_, hRest3⟩ := except_ite_throw_ok hRest2
        obtain ⟨cm', hSync, hPure⟩ := except_bind_ok hRest3
        cases hPure; exact hSync
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact tryAutoWStripLoop_sync fuel _ a mp c h
        · split at h
          · generalize hnw : max minW (if curW * 3 / 4 / 32 * 32 < curW then curW * 3 / 4 / 32 * 32 else curW - 32) = nextW at h
            split at h
            · cases h
            · exact tryAutoWStripLoop_sync fuel nextW a mp c h
          · cases h

private theorem tryAutoWStripPlan_sync
    {aneSplit : AneProgram}
    {a : AneProgram} {mp : Vane.Machine.MachineProgram} {c : CompiledMachineProgram}
    (h : tryAutoWStripPlan aneSplit = some (a, mp, c)) :
    syncAndEmit mp = .ok c := by
  unfold tryAutoWStripPlan at h
  cases hEl : Vane.Backend.Cascade.checkWStripEligible aneSplit with
  | error _ => rw [hEl] at h; cases h
  | ok p =>
    rcases p with ⟨wFull, maxTasks⟩
    rw [hEl] at h; dsimp only at h
    cases hCh : Vane.Backend.Cascade.chooseAutoWStripBounds aneSplit wFull maxTasks with
    | none => rw [hCh] at h; cases h
    | some b =>
      rcases b with ⟨minW, startW⟩
      rw [hCh] at h; dsimp only at h
      exact tryAutoWStripLoop_sync 16 startW a mp c h

/-- Single shared elimination of `compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)`:
    unfolds `compileAneProgram` once across `.off`, `.fixed`, and `.auto` to produce
    `a`, `mp`, and `c` with `syncAndEmit mp = .ok c` and `finalizeAneCompile aneIn a c = .ok (aneOut, cm)`. -/
theorem compileAneProgram_elim
    {aneIn aneOut : AneProgram} {stripMode : StripMode} {allowW : Bool}
    {cm : CompiledMachineProgram}
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    ∃ (a : AneProgram) (mp : Vane.Machine.MachineProgram) (c : CompiledMachineProgram),
      syncAndEmit mp = .ok c ∧ finalizeAneCompile aneIn a c = .ok (aneOut, cm) := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok h
  cases stripMode with
  | off =>
    obtain ⟨mp, c, _, hSync, hFin⟩ := except_bind_2 h
    exact ⟨aneSplit, mp, c, hSync, hFin⟩
  | fixed _ =>
    obtain ⟨aneCasc, mp, c, _, _, hSync, hFin⟩ := except_bind_3 h
    exact ⟨aneCasc, mp, c, hSync, hFin⟩
  | auto =>
    dsimp -zeta only at h
    extract_lets -underBinder +onlyGivenNames unstrippedMpRes jpAuto at h
    have hAuto : jpAuto () = .ok (aneOut, cm) →
        ∃ a mp c, syncAndEmit mp = .ok c ∧ finalizeAneCompile aneIn a c = .ok (aneOut, cm) := by
      intro hA
      dsimp -zeta only [jpAuto] at hA; clear jpAuto h
      extract_lets -underBinder +onlyGivenNames jpFallback at hA
      have hFallback : jpFallback () = .ok (aneOut, cm) →
          ∃ a mp c, syncAndEmit mp = .ok c ∧ finalizeAneCompile aneIn a c = .ok (aneOut, cm) := by
        intro hf
        dsimp -zeta only [jpFallback] at hf; clear jpFallback hA
        obtain ⟨mp, c, _, hSync, hFin⟩ := except_bind_2 hf
        exact ⟨aneSplit, mp, c, hSync, hFin⟩
      clear_value jpFallback
      cases hElig : Vane.Backend.Cascade.checkHStripEligible aneSplit with
      | ok tup =>
        rcases tup with ⟨hFull, wFull, radii, maxTasks⟩
        rw [hElig] at hA; dsimp -zeta only at hA; clear hElig
        extract_lets -underBinder +onlyGivenNames _ _ _ jpAfter1d at hA
        have hAfter1d : ∀ h1d : Option (AneProgram × CompiledMachineProgram),
            (∀ res, h1d = some res → ∃ mp, syncAndEmit mp = .ok res.2) →
            jpAfter1d () h1d = .ok (aneOut, cm) →
            ∃ a mp c, syncAndEmit mp = .ok c ∧ finalizeAneCompile aneIn a c = .ok (aneOut, cm) := by
          intro h1d hInv1d hJ
          dsimp -zeta only [jpAfter1d] at hJ; clear jpAfter1d hA
          extract_lets -underBinder +onlyGivenNames jpTry2d at hJ
          have hTry2d : jpTry2d () = .ok (aneOut, cm) →
              ∃ a mp c, syncAndEmit mp = .ok c ∧ finalizeAneCompile aneIn a c = .ok (aneOut, cm) := by
            intro h2
            dsimp -zeta only [jpTry2d] at h2; clear jpTry2d hJ
            extract_lets -underBinder +onlyGivenNames jpUse1d at h2
            have hUse1d : jpUse1d () = .ok (aneOut, cm) →
                ∃ a mp c, syncAndEmit mp = .ok c ∧ finalizeAneCompile aneIn a c = .ok (aneOut, cm) := by
              intro h1
              dsimp -zeta only [jpUse1d] at h1; clear jpUse1d h2
              cases h1d with
              | none => exact hFallback h1
              | some res =>
                dsimp only at h1
                cases hFin : finalizeAneCompile aneIn res.1 res.2 with
                | error _ => rw [hFin] at h1; exact hFallback h1
                | ok _ =>
                  rw [hFin] at h1; cases h1
                  obtain ⟨mp, hSync⟩ := hInv1d res rfl
                  exact ⟨res.1, mp, res.2, hSync, hFin⟩
            clear_value jpUse1d
            cases h2d : tryAuto2DStripPlan aneSplit hFull wFull radii maxTasks with
            | none => rw [h2d] at h2; exact hUse1d h2
            | some tup2 =>
              rcases tup2 with ⟨ane2d, mp2d, cm2d⟩
              rw [h2d] at h2; dsimp only at h2
              cases hFin : finalizeAneCompile aneIn ane2d cm2d with
              | error _ => rw [hFin] at h2; exact hUse1d h2
              | ok _ =>
                rw [hFin] at h2; cases h2
                exact ⟨ane2d, mp2d, cm2d, tryAuto2DStripPlan_sync h2d, hFin⟩
          clear_value jpTry2d
          cases h1d with
          | none => exact hTry2d hJ
          | some res =>
            dsimp only at hJ
            refine except_ite_branch_ok hJ (fun hZ => ?_) hTry2d
            cases hFin : finalizeAneCompile aneIn res.1 res.2 with
            | error _ => rw [hFin] at hZ; exact hTry2d hZ
            | ok _ =>
              rw [hFin] at hZ; cases hZ
              obtain ⟨mp, hSync⟩ := hInv1d res rfl
              exact ⟨res.1, mp, res.2, hSync, hFin⟩
        clear_value jpAfter1d
        refine except_ite_prop_branch_ok hA (fun hA => ?_) (fun hA => hAfter1d none (fun _ hc => by cases hc) hA)
        dsimp only at hA
        cases hStart : chooseAutoStripHeightExact aneSplit hFull radii
            (Vane.Binary.alignUp (Vane.Tiling.ceilDiv hFull (maxTasks / aneSplit.graph.nodes.size))
              (Vane.Backend.Cascade.hStripOutputAlign aneSplit))
            (Vane.Backend.Cascade.hStripOutputAlign aneSplit) with
        | none => rw [hStart] at hA; exact hAfter1d none (fun _ hc => by cases hc) hA
        | some startH =>
          rw [hStart] at hA; dsimp only at hA; clear hStart
          obtain ⟨loopRes, hLoop, hAfter⟩ := except_bind_ok hA; clear hA
          have hInvLoop : ∀ res, loopRes.1 = some res → ∃ mp, syncAndEmit mp = .ok res.2 := by
            clear hAfter hAfter1d hFallback
            exact forIn_range_inv
              (P := fun st : Option (AneProgram × CompiledMachineProgram) × Nat =>
                ∀ res, st.1 = some res → ∃ mp, syncAndEmit mp = .ok res.2)
              _ _
              (fun _ a step hPa hf =>
                except_ite_branch_ok hf (fun hf => by cases hf; exact hPa) fun hf => by
                  cases hAtt : (do
                    let aneCasc ← Vane.Backend.Cascade.unrollHStripCascade aneSplit hFull radii maxTasks a.2
                    let mp ← Vane.Backend.MemoryPlan.planMemory aneCasc
                    let c ← syncAndEmit mp
                    pure (aneCasc, c)) with
                  | ok res =>
                    rw [hAtt] at hf; cases hf; intro r hr; cases hr
                    obtain ⟨_, mp, c, _, _, hSync, hPure⟩ := except_bind_3 hAtt
                    cases hPure; exact ⟨mp, hSync⟩
                  | error msg =>
                    rw [hAtt] at hf; dsimp only at hf
                    exact except_ite_branch_ok hf
                      (fun hf => except_ite_prop_branch_ok hf (fun hf => by cases hf; exact hPa) (fun hf => by cases hf; exact hPa))
                      (fun hf => by cases hf; exact hPa))
              _ _ (fun _ hc => by cases hc) hLoop
          clear hLoop
          exact hAfter1d loopRes.1 hInvLoop hAfter
      | error _ =>
        rw [hElig] at hA; dsimp only at hA; clear hElig
        refine except_ite_branch_ok hA (fun hA => ?_) hFallback
        cases hW : tryAutoWStripPlan aneSplit with
        | none => rw [hW] at hA; exact hFallback hA
        | some tupW =>
          rcases tupW with ⟨wCasc, mpW, cmW⟩
          rw [hW] at hA; dsimp only at hA
          cases hFin : finalizeAneCompile aneIn wCasc cmW with
          | error _ => rw [hFin] at hA; exact hFallback hA
          | ok _ =>
            rw [hFin] at hA; cases hA
            exact ⟨wCasc, mpW, cmW, tryAutoWStripPlan_sync hW, hFin⟩
    clear_value unstrippedMpRes jpAuto
    cases unstrippedMpRes with
    | error _ => exact hAuto h
    | ok mp =>
      dsimp only at h
      refine except_ite_branch_ok h (fun h1 => ?_) hAuto
      obtain ⟨c, hSync, hFin⟩ := except_bind_ok h1
      exact ⟨aneSplit, mp, c, hSync, hFin⟩

/-- Every `.ok (aneOut, cm)` emitted by `compileAneProgram` passes
    `verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary`. -/
theorem compileAneProgram_verified
    {aneIn aneOut : AneProgram} {stripMode : StripMode} {allowW : Bool}
    {cm : CompiledMachineProgram}
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  obtain ⟨_, mp, c, hSync, hFin⟩ := compileAneProgram_elim h
  rw [finalizeAneCompile_cm_eq hFin]
  exact syncAndEmit_verified mp c hSync

end Vane.Proofs.CompileGate
