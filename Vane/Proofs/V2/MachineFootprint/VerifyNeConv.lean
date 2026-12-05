module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

/-!
# NE Conv Op-Family Footprint Containment (`verifyConvTaskMulti_footprint`)
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

theorem verifyConvTaskMulti_footprint
    {n t totalTasks taskId : Nat} {hpNe hpPe : Bool} {hwx : ByteArray} {info : HwxInfo}
    {task : DecodedTask} {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hConv : decodeNeConvOp hwx info totalTasks taskId task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, neCom, fU0, neTile, ocgU0, fatU0,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU0, hNeTile, hOcgU0, hFatU0,
    hDwIff, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeConvOp_extract hConv
  have ⟨hcin0, hhin0, _, hcout0, hhout0, _⟩ := decodeNeConvDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyConvTaskMulti at hVer
  obtain ⟨⟨vTaskId, _, h7⟩, ⟨⟩, ⟨⟩, _, _, _, hVer⟩ := ex_bind_3 hVer
  -- Immediately clear the superseded `hVer` hypothesis on each bind/guard peel (via `hVer_`),
  -- keeping Lean's local context small so this proof elaborates within the default 200k heartbeats.
  obtain ⟨wWin, wHin, wCin, wWout, wHout, hWinW, hHinW, hCinW, hWoutW, hHoutW, hVer_⟩ := ex_bind_5 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨wCout, wConvCfg, wTH, wNeCommon, wNeTile, wTargetCfg, hCoutW, hConvCfgW, hThW, hNCW, hNTW, _, hVer_⟩ := ex_bind_6 hVer; clear hVer; revert hVer_; intro hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfWout := myRequireDecodedWrite_ok hWoutW
  have hfHout := myRequireDecodedWrite_ok hHoutW
  have hfCout := myRequireDecodedWrite_ok hCoutW
  have hfCC := myRequireDecodedWrite_ok hConvCfgW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  clear hWinW hHinW hCinW hWoutW hHoutW hCoutW hConvCfgW hThW hNCW hNTW
  obtain ⟨winU, hinU, woutU, houtU, thU, hWinU, hHinU, hWoutU, hHoutU, hThU, hVer_⟩ := ex_bind_5 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨kwU, khU, sxU, syU, plU, hKwU, hKhU, hSxU, hSyU, hPlU, hVer_⟩ := ex_bind_5 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨ptU, _, _, hPtU, _, _, hVer_⟩ := ex_bind_3 hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer -- targetCfg
  obtain ⟨_, _, _, _, fU, wideU, _, _, _, _, hFU, _, hVer_⟩ := ex_bind_6 hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer; dsimp -zeta only at hVer
  have hVer_ := (ex_throw_ite_prop hVer).2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite_prop hVer).2; clear hVer; revert hVer_; intro hVer; dsimp -zeta only at hVer
  obtain ⟨ocgU, fatU, _, hOcgU, hFatU, _, hVer_⟩ := ex_bind_3 hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite_prop hVer).2; clear hVer; revert hVer_; intro hVer; dsimp -zeta only at hVer
  have hVer_ := (ex_throw_ite_prop hVer).2; clear hVer; revert hVer_; intro hVer; dsimp -zeta only at hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer
      obtain ⟨_, _, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
      exact (ex_throw_ite hVer).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer
      obtain ⟨_, _, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
      exact hVer
  dsimp -zeta only [jpS2Cfg] at hVer1; clear hVer; try clear jpS2Cfg
  obtain ⟨wResCfg, hResCfgW, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  -- Match all decoded dims/cfg/th/neCommon/neTile/ports
  obtain ⟨wW', winU', wH', hinU', wC', wWo', woutU', wHo', houtU', wCo',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfWo', hWout', rfl, hfHo', hHout', rfl, hfCo', rfl⟩ :=
    decodeNeConvDims_extract hDims
  obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU',
    hfCfg', hKw', rfl, hKh', rfl, hSx', rfl, hSy', rfl, hPl', rfl, hPt', rfl⟩ :=
    decodeNeConvCfg_extract hCfg
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  obtain ⟨wNC', hfNC', rfl⟩ := reg_eq_find hNeCom
  obtain ⟨wNT', hfNT', rfl⟩ := reg_eq_find hNeTile
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfWout] at hfWo'; cases hfWo'; rw [hWoutU] at hWout'; cases hWout'
  rw [hfHout] at hfHo'; cases hfHo'; rw [hHoutU] at hHout'; cases hHout'
  rw [hfCout] at hfCo'; cases hfCo'
  rw [hfCC] at hfCfg'; cases hfCfg'
  rw [hKwU] at hKw'; cases hKw'; rw [hKhU] at hKh'; cases hKh'
  rw [hSxU] at hSx'; cases hSx'; rw [hSyU] at hSy'; cases hSy'
  rw [hPlU] at hPl'; cases hPl'; rw [hPtU] at hPt'; cases hPt'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hFU0; cases hFU0
  rw [hfNT] at hfNT'; cases hfNT'; rw [hOcgU] at hOcgU0; cases hOcgU0; rw [hFatU] at hFatU0; cases hFatU0
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hCfg hTh hNeCom hNeTile hSrc hDst hfWin hWinU hfHin hHinU hfCin hfWout hWoutU hfHout hHoutU
    hfCout hfCC hKwU hKhU hSxU hSyU hPlU hPtU hfTh hThU hfNC hFU hfNT hOcgU hFatU hfS1Cfg hm1V hmResV
  -- Step 5: resolve `(fullH, fullW, src1DmaTarget?)` and `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1
  obtain ⟨hS1IsL2, hVer1⟩ := ex_ite_infer_cond hVer1 (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  have hStepS1Tgt :
      ∃ fullH fullW s1Tgt,
        (m1V = portModeL2 → s1Tgt = none) ∧
        (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
          resolveBarTarget info slot = .ok tgt ∧ src.port.base = off ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) ∧
        jpS1Tgt (fullH, fullW, s1Tgt) = .ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer1
      obtain ⟨_, _, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1
      obtain ⟨_, hP, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨hinU.toNat, winU.toNat, none, fun _ => rfl, fun hne => absurd hEq hne, hVer1⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨slot, tgt, off, hi⟩, hBp, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, _, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', _, hResT', hB1, hTgtMatch⟩ := (hS1DmaEx hNe).2.2.2
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer1
        have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
        have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
        have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
        have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
        dsimp -zeta only at hVer1
        extract_lets -underBinder +onlyGivenNames jpFh at hVer1
        have hFhEx : ∃ fh, jpFh fh = Except.ok fp := by
          split at hVer1
          · have hVer1_ := (ex_throw_ite_prop hVer1).2; clear hVer1; revert hVer1_; intro hVer1; dsimp -zeta only at hVer1
            obtain ⟨_, hP, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1; cases hP
            exact ⟨_, hVer1⟩
          · obtain ⟨_, hP, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1; cases hP
            exact ⟨_, hVer1⟩
        obtain ⟨fh, hVer1⟩ := hFhEx
        dsimp -zeta only [jpFh] at hVer1
        obtain ⟨_, hP, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1; cases hP
        exact ⟨fh, s.width.toNat, some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩, hVer1⟩
      | scratch sc =>
        dsimp -zeta only at hVer1
        have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
        have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
        obtain ⟨_, hP, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1; cases hP
        exact ⟨hinU.toNat, winU.toNat, some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩, hVer1⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨fullH, fullW, src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hStepS1Tgt
  dsimp -zeta only [jpS1Tgt] at hVer2; clear hVer1; try clear jpS1Tgt
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ :=
    vResolveDmaTarget32_step (isOut := true) (loAddr := regResBaseLo) (hiAddr := regResBaseHi) (k := jpResTgt)
      hResIsL2 (fun hne => (hResDmaEx hne).2.2.2) hVer2 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer3; clear hVer2; try clear jpResTgt
  -- Step 5b: skip `neCfg` checks
  obtain ⟨_, wKind, wWidth, neCfgSparse, _, hasZPBit, _, _, _, _, _, _, hVer3_⟩ := ex_bind_6 hVer3; clear hVer3; revert hVer3_; intro hVer3
  obtain ⟨_, _, hVer3_⟩ := ex_bind_mf hVer3; clear hVer3; revert hVer3_; intro hVer3 -- h17Flag
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpTgt at hVer3
  have hVer3t : jpTgt () = Except.ok fp := by
    cases hTgt : info.target with
    | h16 =>
      simp -zeta only [hTgt] at hVer3
      exact (ex_throw_ite hVer3).2
    | h17 =>
      simp -zeta only [hTgt] at hVer3
      split at hVer3
      · exact (ex_throw_ite hVer3).2
      · extract_lets -underBinder +onlyGivenNames expH17 at hVer3
        exact (ex_throw_ite hVer3).2
  dsimp -zeta only [jpTgt] at hVer3t; clear hVer3; try clear jpTgt
  -- Step 6: geometry & `isDepthwise = isDw` & `winU.toNat ≤ fullW ∧ hinU.toNat ≤ fullH`
  have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
  have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
  have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
  dsimp -zeta only at hVer3t
  extract_lets -underBinder +onlyGivenNames is1x1 jpDw at hVer3t
  have hStepDw : winU.toNat ≤ fullW ∧ hinU.toNat ≤ fullH ∧ jpDw isDw = .ok fp := by
    cases h11 : is1x1 with
    | true =>
      simp -zeta only [h11, ↓reduceIte] at hVer3t
      have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
      have ⟨hDimEq, hVer3t_⟩ := ex_throw_ite hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t
      have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
      have ⟨hNoDw, hVer3t_⟩ := ex_throw_ite hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t
      dsimp -zeta only at hVer3t
      have hVer3t_ := (ex_throw_ite_prop hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t; dsimp -zeta only at hVer3t
      have hVer3t_ := (ex_throw_ite_prop hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
      obtain ⟨_, hP, hVer3t_⟩ := ex_bind_mf hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t; cases hP
      have hW : winU.toNat = fullW := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq
        exact hDimEq.1.2
      have hH : hinU.toNat = fullH := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq
        exact hDimEq.2
      have hIsDwF : isDw = false := by
        cases hdw : isDw with
        | false => rfl
        | true =>
          have hS := hDwIff.mp hdw
          change (task.writes.find? (fun w => w.byteAddr == regDwGroups)).isSome = false at hNoDw
          rw [hNoDw] at hS; cases hS
      rw [hIsDwF]
      exact ⟨by omega, by omega, hVer3t⟩
    | false =>
      simp -zeta only [h11, Bool.false_eq_true, ↓reduceIte] at hVer3t
      obtain ⟨⟨expWin, expHin⟩, hGeom, hVer3t⟩ := ex_bind_mf hVer3t
      have ⟨hWLe, hHLe⟩ := myVerifyConvGeometry_le hGeom
      extract_lets -underBinder +onlyGivenNames jpDwInner at hVer3t
      have hDwIn : jpDwInner isDw = Except.ok fp := by
        change (match task.writes.find? (fun w => w.byteAddr == regDwGroups) with | none => _ | some _ => _) = Except.ok fp at hVer3t
        cases hfind : task.writes.find? (fun w => w.byteAddr == regDwGroups) with
        | none =>
          simp -zeta only [hfind] at hVer3t
          obtain ⟨_, hP, hVer3t_⟩ := ex_bind_mf hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t; cases hP
          have hIsDwF : isDw = false := by
            cases hdw : isDw with
            | false => rfl
            | true => have hS := hDwIff.mp hdw; rw [hfind] at hS; cases hS
          rw [hIsDwF]; exact hVer3t
        | some wDw =>
          simp -zeta only [hfind] at hVer3t
          obtain ⟨_, _, hVer3t_⟩ := ex_bind_mf hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t
          have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
          have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
          obtain ⟨_, hP, hVer3t_⟩ := ex_bind_mf hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t; cases hP
          have hIsDwT : isDw = true := hDwIff.mpr (by simp [hfind])
          rw [hIsDwT]; exact hVer3t
      dsimp -zeta only [jpDwInner] at hDwIn
      have ⟨hWinEq, hDwIn_⟩ := ex_throw_ite hDwIn; clear hDwIn; revert hDwIn_; intro hDwIn
      have ⟨hHinEq, hDwIn_⟩ := ex_throw_ite hDwIn; clear hDwIn; revert hDwIn_; intro hDwIn
      have hWEq : winU.toNat = expWin := bne_eq_false_iff_eq.mp hWinEq
      have hHEq : hinU.toNat = expHin := bne_eq_false_iff_eq.mp hHinEq
      dsimp -zeta only at hDwIn
      extract_lets -underBinder +onlyGivenNames jpDwChk at hDwIn
      have hDwOut : jpDwChk () = Except.ok fp := by
        cases isDw with
        | true => exact (ex_throw_ite hDwIn).2
        | false =>
          simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hDwIn
          have hDwIn_ := (ex_throw_ite_prop hDwIn).2; clear hDwIn; revert hDwIn_; intro hDwIn
          exact (ex_throw_ite hDwIn).2
      dsimp -zeta only [jpDwChk] at hDwOut
      obtain ⟨_, hP, hDwOut_⟩ := ex_bind_mf hDwOut; clear hDwOut; revert hDwOut_; intro hDwOut; cases hP
      exact ⟨by omega, by omega, hDwOut⟩
  obtain ⟨hWinLe, hHinLe, hVer4⟩ := hStepDw
  dsimp -zeta only [jpDw] at hVer4; clear hVer3t; try clear is1x1 hDwIff jpDw
  have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4 -- isSparse && sx==1 && sy==1
  dsimp -zeta only at hVer4
  extract_lets -underBinder +onlyGivenNames jpQuant at hVer4
  have hVer4q : jpQuant () = Except.ok fp := by
    split at hVer4
    · have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4
      have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4
      have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4
      exact (ex_throw_ite hVer4).2
    · exact hVer4
  dsimp -zeta only [jpQuant] at hVer4q; clear hVer4; try clear jpQuant
  extract_lets -underBinder +onlyGivenNames jpWide at hVer4q
  have hVer4w : jpWide () = Except.ok fp := by
    split at hVer4q
    · have hVer4q_ := (ex_throw_ite hVer4q).2; clear hVer4q; revert hVer4q_; intro hVer4q
      have hVer4q_ := (ex_throw_ite hVer4q).2; clear hVer4q; revert hVer4q_; intro hVer4q
      have hVer4q_ := (ex_throw_ite hVer4q).2; clear hVer4q; revert hVer4q_; intro hVer4q
      have hVer4q_ := (ex_throw_ite hVer4q).2; clear hVer4q; revert hVer4q_; intro hVer4q
      dsimp -zeta only at hVer4q
      exact (ex_throw_ite_prop hVer4q).2
    · exact hVer4q
  dsimp -zeta only [jpWide] at hVer4w; clear hVer4q; try clear jpWide
  have hVer4w_ := (ex_throw_ite hVer4w).2; clear hVer4w; revert hVer4w_; intro hVer4w -- th range
  -- Step 7: L2 accesses (`src1`, `res`)
  dsimp -zeta only at hVer4w
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4w
  obtain ⟨wSrc1Base, wSrc1Chs, wSrc1Row, hS1BW, hS1CW, hS1RW, hVer4w_⟩ := ex_bind_3 hVer4w; clear hVer4w; revert hVer4w_; intro hVer4w
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  clear hS1BW hS1CW hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer4w
  have hVer4w := (ex_ite_infer_cond hVer4w hS1IsL2).2
  have hStepL2_1 :
      ∃ (l2_1 : Array VerifiedL2Access),
        (src.target = .l2 →
          ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
            src.port.base + src.port.extent wCin.value.toNat hinU.toNat winU.toNat ≤ a.hi) ∧
        (∀ r, srcStage? = some r →
          ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
        jpL2_1 () l2_1 = .ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer4w
      obtain ⟨_, _, hVer4w_⟩ := ex_bind_mf hVer4w; clear hVer4w; revert hVer4w_; intro hVer4w
      have hVer4w_ := (ex_throw_ite hVer4w).2; clear hVer4w; revert hVer4w_; intro hVer4w
      have ⟨hRowEq, hVer4w_⟩ := ex_throw_ite hVer4w; clear hVer4w; revert hVer4w_; intro hVer4w
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp winU.toNat 8) := bne_eq_false_iff_eq.mp hRowEq
      refine ⟨_, ?_, ?_, hVer4w⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; exact Nat.le_refl _
      · intro r hr
        have hNone := (decodeNeConvSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4w
      obtain ⟨_, _, hVer4w_⟩ := ex_bind_mf hVer4w; clear hVer4w; revert hVer4w_; intro hVer4w
      obtain ⟨_, _, hVer4w_⟩ := ex_bind_mf hVer4w; clear hVer4w; revert hVer4w_; intro hVer4w
      have hVer4w_ := (ex_throw_ite hVer4w).2; clear hVer4w; revert hVer4w_; intro hVer4w
      have hVer4w_ := (ex_throw_ite hVer4w).2; clear hVer4w; revert hVer4w_; intro hVer4w
      have hVer4w_ := (ex_throw_ite hVer4w).2; clear hVer4w; revert hVer4w_; intro hVer4w
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨_, ?_, ?_, hVer4w⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeConvSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        have hMono := convInRows_mono (kh := khU.toNat) (kw := kwU.toNat) (sy := syU.toNat) (sx := sxU.toNat)
          (pt := ptU.toNat) (hout := houtU.toNat) (th := thU.toNat) hHinLe
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hMono) _
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ := hStepL2_1
  dsimp -zeta only [jpL2_1] at hVer5; clear hVer4w; try clear s1L2B l2Accs0 hfS1B hfS1C hfS1R hSS jpL2_1
  obtain ⟨wResBase, hResBW, hVer5_⟩ := ex_bind_mf hVer5; clear hVer5; revert hVer5_; intro hVer5
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer5
  have hStepL2_2 :
      ∃ (l2_2 : Array VerifiedL2Access),
        (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
        (dst.target = .l2 →
          ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
            dst.port.base + dst.port.extent wCout.value.toNat houtU.toNat woutU.toNat ≤ a.hi) ∧
        (∀ r, dstStage? = some r →
          ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
        jpL2_2 () l2_2 = .ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer5
      obtain ⟨⟨⟩, wResChs, wResRow, _, hRCW, hRRW, hVer5⟩ := ex_bind_3 hVer5
      have hfRC := myRequireDecodedWrite_ok hRCW
      have hfRR := myRequireDecodedWrite_ok hRRW
      have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
      have ⟨hRowEq, hVer5_⟩ := ex_throw_ite hVer5; clear hVer5; revert hVer5_; intro hVer5
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
      have hRowVal : wResRow.value.toNat = wCout.value.toNat * (2 * alignUp woutU.toNat 8) := bne_eq_false_iff_eq.mp hRowEq
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; exact Nat.le_refl _
      · intro r hr
        have hNone := (decodeNeConvResStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer5
        obtain ⟨_, _, hVer5_⟩ := ex_bind_mf hVer5; clear hVer5; revert hVer5_; intro hVer5
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          have hHi := hD1 hDir1
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; exact Nat.le_refl _
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer5
        obtain ⟨_, wResRow, _, _, _, hRRW, _, _, hVer5_⟩ := ex_bind_4 hVer5; clear hVer5; revert hVer5_; intro hVer5
        have hfRR := myRequireDecodedWrite_ok hRRW
        have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
        have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
        have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
            decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; exact Nat.le_refl _
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ := hStepL2_2
  dsimp -zeta only [jpL2_2] at hVer6; clear hVer5; try clear resL2B hfResCfg hDirU hfResB hDS jpL2_2
  obtain ⟨⟨⟩, ⟨⟩, _, _, _, _, _, _, _, _, _, _, hVer6⟩ := ex_bind_6 hVer6
  obtain ⟨_, _, _, _, _, _, hVer6_⟩ := ex_bind_3 hVer6; clear hVer6; revert hVer6_; intro hVer6
  have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
  have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
  have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
  dsimp -zeta only at hVer6
  extract_lets -underBinder +onlyGivenNames jpOpSc at hVer6
  have hVer6a : jpOpSc () = Except.ok fp := by
    split at hVer6
    · have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
      exact (ex_throw_ite hVer6).2
    · exact (ex_throw_ite hVer6).2
  dsimp -zeta only [jpOpSc] at hVer6a; clear hVer6; try clear jpOpSc
  extract_lets -underBinder +onlyGivenNames sbMode jpSb at hVer6a
  have hVer6b : jpSb () = Except.ok fp := by
    split at hVer6a
    · split at hVer6a
      · obtain ⟨_, _, hVer6a_⟩ := ex_bind_mf hVer6a; clear hVer6a; revert hVer6a_; intro hVer6a
        obtain ⟨_, _, hVer6a_⟩ := ex_bind_mf hVer6a; clear hVer6a; revert hVer6a_; intro hVer6a
        exact (ex_throw_ite hVer6a).2
      · exact (ex_throw_ite hVer6a).2
    · split at hVer6a
      · obtain ⟨_, _, _, _, _, _, hVer6a_⟩ := ex_bind_3 hVer6a; clear hVer6a; revert hVer6a_; intro hVer6a
        have hVer6a_ := (ex_throw_ite hVer6a).2; clear hVer6a; revert hVer6a_; intro hVer6a
        dsimp -zeta only at hVer6a
        split at hVer6a
        · have hVer6a_ := (ex_throw_ite hVer6a).2; clear hVer6a; revert hVer6a_; intro hVer6a
          exact (ex_throw_ite hVer6a).2
        · exact hVer6a
      · obtain ⟨_, _, _, _, _, _, hVer6a_⟩ := ex_bind_3 hVer6a; clear hVer6a; revert hVer6a_; intro hVer6a
        have hVer6a_ := (ex_throw_ite_prop hVer6a).2; clear hVer6a; revert hVer6a_; intro hVer6a; dsimp -zeta only at hVer6a
        have hVer6a_ := (ex_throw_ite hVer6a).2; clear hVer6a; revert hVer6a_; intro hVer6a
        dsimp -zeta only at hVer6a
        split at hVer6a
        · have hVer6a_ := (ex_throw_ite hVer6a).2; clear hVer6a; revert hVer6a_; intro hVer6a
          exact (ex_throw_ite hVer6a).2
        · exact hVer6a
  dsimp -zeta only [jpSb] at hVer6b; clear hVer6a; try clear sbMode jpSb
  obtain ⟨_, _, _, _, _, _, hVer6b_⟩ := ex_bind_3 hVer6b; clear hVer6b; revert hVer6b_; intro hVer6b -- wNeScale, neScaleVal, neScalePexp
  extract_lets -underBinder +onlyGivenNames jpNs at hVer6b
  have hVer6c : jpNs () = Except.ok fp := by
    split at hVer6b
    · have hVer6b_ := (ex_throw_ite hVer6b).2; clear hVer6b; revert hVer6b_; intro hVer6b
      exact (ex_throw_ite hVer6b).2
    · split at hVer6b
      · have hVer6b_ := (ex_throw_ite hVer6b).2; clear hVer6b; revert hVer6b_; intro hVer6b
        exact (ex_throw_ite hVer6b).2
      · split at hVer6b
        · have hVer6b_ := (ex_throw_ite_prop hVer6b).2; clear hVer6b; revert hVer6b_; intro hVer6b
          dsimp -zeta only at hVer6b
          split at hVer6b
          · exact (ex_throw_ite hVer6b).2
          · exact (ex_throw_ite hVer6b).2
        · exact hVer6b
  dsimp -zeta only [jpNs] at hVer6c; clear hVer6b; try clear jpNs
  -- Step 9: kernel base + expectedSlotMap loop + 16-slot chunk loop
  obtain ⟨⟨_, kTgt, _, _⟩, _, hVer6c⟩ := ex_bind_mf hVer6c
  extract_lets -underBinder +onlyGivenNames jpKSec at hVer6c
  have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
    cases kTgt with
    | kernel ks =>
      dsimp -zeta only at hVer6c
      obtain ⟨_, hP, hVer6c_⟩ := ex_bind_mf hVer6c; clear hVer6c; revert hVer6c_; intro hVer6c; cases hP
      exact ⟨ks, hVer6c⟩
    | _ => cases hVer6c
  obtain ⟨kSec, hVer6c⟩ := hKSec
  dsimp -zeta only [jpKSec] at hVer6c; try clear jpKSec
  have hVer6c_ := (ex_throw_ite hVer6c).2; clear hVer6c; revert hVer6c_; intro hVer6c -- reloc
  have hVer6c_ := (ex_throw_ite hVer6c).2; clear hVer6c; revert hVer6c_; intro hVer6c -- groups * rep
  obtain ⟨expectedSlotMap, _, hVer6c_⟩ := ex_bind_mf hVer6c; clear hVer6c; revert hVer6c_; intro hVer6c -- for g in [:groups]
  obtain ⟨⟨dAfter9, activeChunks⟩, _, hVer6c⟩ := ex_bind_mf hVer6c -- for s in [:16]
  have hVer6c_ := (ex_throw_ite hVer6c).2; clear hVer6c; revert hVer6c_; intro hVer6c -- activeChunks == 0
  -- Step 10: DMA accesses (`src1Dma`, `resDma`)
  dsimp -zeta only at hVer6c
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer6c
  obtain ⟨d1, _, _, hD1Cov, hVer7⟩ :=
    vDramSrc1MemPort_step (t := t) (c := wCin.value.toNat) (h := hinU.toNat) (w := winU.toNat) (k := jpD1)
      (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma hVer6c
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx h).2.2.1 hsSrc hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe)
  dsimp -zeta only [jpD1] at hVer7; clear hVer6c; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx hHinLe hWinLe jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
  have hStepD2 :
      ∃ (d2 : Array VerifiedDramAccess),
        (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
        (dst.target ≠ .l2 →
          ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
            a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
            dst.port.base + dst.port.extent wCout.value.toNat houtU.toNat woutU.toNat ≤ a.hi) ∧
        jpD2 () d2 = .ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      cases resDmaTgt? with
      | none => exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer7⟩
      | some _ => cases hNone
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      cases resDmaTgt? with
      | none => cases hSome
      | some v =>
        cases hSome; dsimp -zeta only at hVer7
        obtain ⟨czTgt, _, hVer7_⟩ := ex_bind_mf hVer7; clear hVer7; revert hVer7_; intro hVer7
        extract_lets -underBinder +onlyGivenNames jpCz at hVer7
        have hVerCz : jpCz () = .ok fp := by
          cases czTgt <;> first | exact hVer7 | cases hVer7
        dsimp -zeta only [jpCz] at hVerCz; clear hVer7; try clear jpCz
        obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVerCz
        have hVer7_ := (ex_throw_ite hVer7).2; clear hVer7; revert hVer7_; intro hVer7
        obtain ⟨_, _, _, _, _, _, hVer7_⟩ := ex_bind_3 hVer7; clear hVer7; revert hVer7_; intro hVer7
        have hVer7_ := (ex_throw_ite hVer7).2; clear hVer7; revert hVer7_; intro hVer7
        have hVer7_ := (ex_throw_ite hVer7).2; clear hVer7; revert hVer7_; intro hVer7
        have hVer7_ := (ex_throw_ite hVer7).2; clear hVer7; revert hVer7_; intro hVer7
        obtain ⟨_, _, hVer7_⟩ := ex_bind_mf hVer7; clear hVer7; revert hVer7_; intro hVer7
        have hVer7_ := (ex_throw_ite hVer7).2; clear hVer7; revert hVer7_; intro hVer7
        obtain ⟨⟨ext, cov⟩, hExt, hVer7⟩ := ex_bind_mf hVer7
        have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx hModeNe).2.2.1 hsDst hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        cases tgt with
        | surface s =>
          refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl,
            by dsimp only; rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
          · dsimp only; rw [hBR]; exact Nat.le_refl _
          · dsimp only; rw [hBR]; omega
        | scratch sc =>
          refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
          · dsimp only; rw [hBR]; exact Nat.le_refl _
          · dsimp only; rw [hBR]; omega
        | kernel _ => exact False.elim hTgtMatch
        | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer8⟩ := hStepD2
  dsimp -zeta only [jpD2] at hVer8; clear hVer7; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD2
  obtain ⟨_, _, hVer8_⟩ := ex_bind_mf hVer8; clear hVer8; revert hVer8_; intro hVer8 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames jpBatch at hVer8
    have hVerB : jpBatch () = Except.ok fp := by
      split at hVer8
      · exact (ex_throw_ite hVer8).2
      · exact hVer8
    dsimp -zeta only [jpBatch] at hVerB
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVerB
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVerB <;> exact ⟨_, hVerB⟩
    obtain ⟨_, hVerB⟩ := hAl1; dsimp -zeta only [jpAl1] at hVerB
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVerB
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVerB <;> exact ⟨_, hVerB⟩
    obtain ⟨_, hVerB⟩ := hAl2; dsimp -zeta only [jpAl2] at hVerB
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVerB
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVerB
      · exact ⟨_, hVerB⟩
      · split at hVerB <;> exact ⟨_, hVerB⟩
    obtain ⟨_, hVerB⟩ := hAl3; dsimp -zeta only [jpAl3] at hVerB
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVerB
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVerB <;> exact ⟨_, hVerB⟩
    obtain ⟨_, hVerB⟩ := hAl4; dsimp -zeta only [jpAl4] at hVerB
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVerB
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVerB <;> exact ⟨_, hVerB⟩
    obtain ⟨_, hVerB⟩ := hAl5; dsimp -zeta only [jpAl5] at hVerB
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVerB
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by split at hVerB <;> exact ⟨_, hVerB⟩
    obtain ⟨_, hVerB⟩ := hAl6; dsimp -zeta only [jpAl6] at hVerB
    obtain ⟨_, _, hVerB_⟩ := ex_bind_mf hVerB; clear hVerB; revert hVerB_; intro hVerB
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVerB
    cases hPureFp; exact ⟨rfl, rfl⟩
  rcases hFpEq with ⟨hFpL2, hFpD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe
    exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
    exact ⟨a, hFpD ▸ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs.V2
