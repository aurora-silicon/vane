module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyConvPool
import Vane.Proofs.MachineFootprint.VerifyPhases
import Vane.Proofs.ProofHelpers
import all Vane.Verify

public section

/-!
# NE Conv Op-Family Footprint Containment (`verifyConvTaskMulti_footprint`)
-/

namespace Vane.Proofs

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

private def vConvFullHW (src1DmaTgt? : Option (UInt8 × BarTarget × Nat)) (kw sx hin win : Nat) : Nat × Nat :=
  match src1DmaTgt? with
  | some (_, .surface s, _) =>
    (if kw == 1 || (kw == 3 && sx == 1) then hin else s.height.toNat, s.width.toNat)
  | _ => (hin, win)

theorem verifyConvTaskMulti_footprint
    {n t totalTasks taskId : Nat} {hpNe hpPe : Bool} {hwx : ByteArray} {info : HwxInfo}
    {task : DecodedTask} {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hConv : decodeNeConvOp hwx info totalTasks taskId task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, hx, vy, th, neCom, fU0, neTile, ocgU0, fatU0,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU0, hNeTile, hOcgU0, hFatU0,
    hDwIff, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeConvOp_extract hConv
  have ⟨hcin0, hhin0, _, hcout0, hhout0, _⟩ := decodeNeConvDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyConvTaskMulti at hVer
  obtain ⟨⟨vTaskId, _, h7, _⟩, ⟨⟩, dims, cfg, _, _, hDimsV, hCfgV, hVer_⟩ := ProofHelpers.except_bind_4 hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ProofHelpers.except_ite_throw_2 hVer).2.2; clear hVer; revert hVer_; intro hVer -- hx/vy in {1, 2}, outH/outW <= 65535
  obtain ⟨neCtrl, hNeCtrl, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer -- dims >= 1
  obtain ⟨⟨src1Cfg, resIsL2, direct⟩, hPorts, hVer1⟩ := ex_bind_mf hVer; clear hVer
  -- Match all decoded dims/cfg/th/neCommon/neTile/ports
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := vDecodeCommonDims_match_convDims hDimsV hDims hTh
  obtain ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hxU, vyU, hfCC, hKwU, hEKw, hKhU, hEKh, hSxU, hESx, hSyU, hESy,
    hPlU, hEPl, hPtU, hEPt, hHxU, hEHx, hVyU, hEVy⟩ := vDecodeConvCfg_ok hCfgV
  obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU', hxU', vyU',
    hfCfg', hKw', hKW2, hKh', hKH2, hSx', hSX2, hSy', hSY2, hPl', hPL2, hPt', hPT2, hHx', hHX2, hVy', hVY2,
    hHxPos, hVyPos⟩ := decodeNeConvCfg_extract hCfg
  rw [hfCC] at hfCfg'; cases hfCfg'
  rw [hKwU] at hKw'; cases hKw'; rw [hKhU] at hKh'; cases hKh'
  rw [hSxU] at hSx'; cases hSx'; rw [hSyU] at hSy'; cases hSy'
  rw [hPlU] at hPl'; cases hPl'; rw [hPtU] at hPt'; cases hPt'
  rw [hHxU] at hHx'; cases hHx'; rw [hVyU] at hVy'; cases hVy'
  have hKwEq : kw = cfg.kw := hKW2.trans hEKw.symm
  have hKhEq : kh = cfg.kh := hKH2.trans hEKh.symm
  have hSxEq : sx = cfg.sx := hSX2.trans hESx.symm
  have hSyEq : sy = cfg.sy := hSY2.trans hESy.symm
  have hPlEq : pl = cfg.pl := hPL2.trans hEPl.symm
  have hPtEq : pt = cfg.pt := hPT2.trans hEPt.symm
  have hHxEq : hx = cfg.hx := hHX2.trans hEHx.symm
  have hVyEq : vy = cfg.vy := hVY2.trans hEVy.symm
  subst hKwEq; subst hKhEq; subst hSxEq; subst hSyEq; subst hPlEq; subst hPtEq; subst hHxEq; subst hVyEq
  obtain ⟨wNC, wNT, fU, ocgU, fatU, wuU, hfNC, hFU, hCtrlF, hfNT, hOcgU, hCtrlOcg, hFatU, hCtrlFat, hWuU, hCtrlWu⟩ :=
    vDecodeNeCtrl_ok hNeCtrl
  obtain ⟨wNC', hfNC', rfl⟩ := reg_eq_find hNeCom
  obtain ⟨wNT', hfNT', rfl⟩ := reg_eq_find hNeTile
  rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hFU0; cases hFU0
  rw [hfNT] at hfNT'; cases hfNT'; rw [hOcgU] at hOcgU0; cases hOcgU0; rw [hFatU] at hFatU0; cases hFatU0
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hCfg hTh hNeCom hNeTile hSrc hDst hDimsV hCfgV hNeCtrl hPorts
    hfCC hKwU hEKw hKhU hEKh hSxU hESx hSyU hESy hPlU hEPl hPtU hEPt hHxU hEHx hVyU hEVy
    hKW2 hKH2 hSX2 hSY2 hPL2 hPT2 hHX2 hVY2 hfNC hFU hOcgU hFatU hfS1Cfg hm1V hmResV
  -- Step 5: resolve `src1DmaTarget?`, `(fullH, fullW)`, and `resDmaTarget?`
  obtain ⟨src1DmaTgt?, hS1Tgt, hVer2⟩ := ex_bind_mf hVer1; clear hVer1
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1Tgt (fun hne => (hS1DmaEx hne).2.2.2)
  clear hS1Tgt
  dsimp -zeta only at hVer2
  obtain ⟨resDmaTgt?, hResTgt, hVer3⟩ := ex_bind_mf hVer2; clear hVer2
  let fullHW : Nat × Nat := vConvFullHW src1DmaTgt? cfg.kw cfg.sx dims.hin dims.win
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgt (fun hne => (hResDmaEx hne).2.2.2)
  clear hResTgt
  -- Step 5b: skip `neCfg` checks
  obtain ⟨_, wKind, wWidth, neCfgSparse, _, hasZPBit, _, _, _, _, _, _, hVer3_⟩ := ProofHelpers.except_bind_6 hVer3; clear hVer3; revert hVer3_; intro hVer3
  obtain ⟨_, _, hVer3_⟩ := ex_bind_mf hVer3; clear hVer3; revert hVer3_; intro hVer3 -- h17Flag
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  have hVer3_ := (ex_throw_ite hVer3).2; clear hVer3; revert hVer3_; intro hVer3
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpTgt at hVer3
  have hVer3t : jpTgt () = Except.ok fp := by
    cases hTgt : info.target with
    | h16 => simp -zeta only [hTgt] at hVer3; exact (ex_throw_ite hVer3).2
    | h17 =>
      simp -zeta only [hTgt] at hVer3
      split at hVer3
      · exact (ex_throw_ite hVer3).2
      · extract_lets -underBinder +onlyGivenNames expH17 at hVer3
        exact (ex_throw_ite hVer3).2
  dsimp -zeta only [jpTgt] at hVer3t; clear hVer3; try clear jpTgt
  -- Step 6: geometry & `isDepthwise = isDw` & `dims.win ≤ fullW ∧ dims.hin ≤ fullH`
  obtain ⟨_, _, _, _, hVer3t_⟩ := ProofHelpers.except_bind_2 hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t -- wNeOpEarly, edgePadBit
  have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
  have hVer3t_ := (ex_throw_ite hVer3t).2; clear hVer3t; revert hVer3t_; intro hVer3t
  dsimp -zeta only at hVer3t
  extract_lets -underBinder +onlyGivenNames is1x1 jpDw at hVer3t
  have hStepDw : dims.win ≤ fullHW.2 ∧ dims.hin ≤ fullHW.1 ∧ jpDw isDw = .ok fp := by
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
      have hW : dims.win = fullHW.2 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq
        exact hDimEq.1.2
      have hH : dims.hin = fullHW.1 := by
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
      exact ⟨Nat.le_of_eq hW, Nat.le_of_eq hH, hVer3t⟩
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
          have hVer3t_ := (ProofHelpers.except_ite_throw_2 hVer3t).2.2; clear hVer3t; revert hVer3t_; intro hVer3t
          obtain ⟨_, hP, hVer3t_⟩ := ex_bind_mf hVer3t; clear hVer3t; revert hVer3t_; intro hVer3t; cases hP
          have hIsDwT : isDw = true := hDwIff.mpr (by simp [hfind])
          rw [hIsDwT]; exact hVer3t
      dsimp -zeta only [jpDwInner] at hDwIn
      have ⟨hWinEq, hDwIn_⟩ := ex_throw_ite hDwIn; clear hDwIn; revert hDwIn_; intro hDwIn
      have ⟨hHinEq, hDwIn_⟩ := ex_throw_ite hDwIn; clear hDwIn; revert hDwIn_; intro hDwIn
      have hWEq : dims.win = expWin := bne_eq_false_iff_eq.mp hWinEq
      have hHEq : dims.hin = expHin := bne_eq_false_iff_eq.mp hHinEq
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
      exact ⟨by rw [hWEq]; exact hWLe, by rw [hHEq]; exact hHLe, hDwOut⟩
  obtain ⟨hWinLe, hHinLe, hVer4⟩ := hStepDw
  dsimp -zeta only [jpDw] at hVer4; clear hVer3t; try clear is1x1 hDwIff jpDw
  have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4 -- isSparse && sx==1 && sy==1
  dsimp -zeta only at hVer4
  extract_lets -underBinder +onlyGivenNames jpPhase at hVer4
  have hVer4p : jpPhase () = Except.ok fp := by
    split at hVer4
    · have hVer4_ := (ex_throw_ite_4 hVer4).2.2.2.2; clear hVer4; revert hVer4_; intro hVer4
      exact (ex_throw_ite_prop hVer4).2
    · exact hVer4
  dsimp -zeta only [jpPhase] at hVer4p; clear hVer4; try clear jpPhase
  extract_lets -underBinder +onlyGivenNames jpQuant at hVer4p
  have hVer4q : jpQuant () = Except.ok fp := by
    split at hVer4p
    · exact (ex_throw_ite_4 hVer4p).2.2.2.2
    · exact hVer4p
  dsimp -zeta only [jpQuant] at hVer4q; clear hVer4p; try clear jpQuant
  extract_lets -underBinder +onlyGivenNames jpWide at hVer4q
  have hVer4w : jpWide () = Except.ok fp := by
    split at hVer4q
    · have hVer4q_ := (ex_throw_ite_4 hVer4q).2.2.2.2; clear hVer4q; revert hVer4q_; intro hVer4q
      exact (ex_throw_ite_prop hVer4q).2
    · exact hVer4q
  dsimp -zeta only [jpWide] at hVer4w; clear hVer4q; try clear jpWide
  have hVer4w_ := (ex_throw_ite hVer4w).2; clear hVer4w; revert hVer4w_; intro hVer4w -- th range
  -- Step 7: L2 accesses (`src1`, `res`)
  obtain ⟨src1L2Acc, resL2Acc, ⟨⟩, hL2S1, hL2Res, _, hVer6⟩ := ProofHelpers.except_bind_3 hVer4w; clear hVer4w
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeNeConvSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => by
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeConvSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      have hMono := convInRows_mono (kh := cfg.kh) (kw := cfg.kw) (sy := cfg.sy) (sx := cfg.sx)
        (pt := cfg.pt) (hout := dims.hout) (th := dims.th) hHinLe
      exact ⟨hLo, by rw [hHi]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hMono) _⟩)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeNeConvResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
        decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
      rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
      obtain ⟨wNT', wuU', hfNT', hWu', hHi⟩ := hD1 hDir1
      rw [hfNT] at hfNT'; cases hfNT'; rw [hWuU] at hWu'; cases hWu'
      rw [hCtrlF, hCtrlFat, hCtrlWu, hCtrlOcg]
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
    (fun wB wR hfB hfR hDirNe1 r hr => by
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
        decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
      rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
      obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
      rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
  clear hL2S1 hL2Res hSS hDS hfResCfg hDirU hfNT hWuU hCtrlF hCtrlFat hCtrlWu hCtrlOcg
  -- Step 8: kernelStage, neOp, edgePad, scalarBias, neScale
  obtain ⟨⟨⟩, _, _, _, _, _, _, _, _, _, _, _, hVer6_⟩ := ProofHelpers.except_bind_6 hVer6; clear hVer6; revert hVer6_; intro hVer6
  obtain ⟨_, _, _, _, hVer6_⟩ := ProofHelpers.except_bind_2 hVer6; clear hVer6; revert hVer6_; intro hVer6
  have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
  have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
  dsimp -zeta only at hVer6
  extract_lets -underBinder +onlyGivenNames biasInKernel perLaneScale hasLut jpEdge at hVer6
  have hVer6e : jpEdge () = Except.ok fp := by
    split at hVer6
    · have hVer6_ := (ProofHelpers.except_ite_throw_3 hVer6).2.2.2; clear hVer6; revert hVer6_; intro hVer6
      obtain ⟨_, _, hVer6_⟩ := ex_bind_mf hVer6; clear hVer6; revert hVer6_; intro hVer6
      exact (ex_throw_ite hVer6).2
    · exact (ex_throw_ite hVer6).2
  dsimp -zeta only [jpEdge] at hVer6e; clear hVer6; try clear jpEdge
  extract_lets -underBinder +onlyGivenNames jpOpSc at hVer6e
  have hVer6a : jpOpSc () = Except.ok fp := by
    split at hVer6e
    · exact (ProofHelpers.except_ite_throw_2 hVer6e).2.2
    · exact (ex_throw_ite hVer6e).2
  dsimp -zeta only [jpOpSc] at hVer6a; clear hVer6e; try clear biasInKernel perLaneScale hasLut jpOpSc
  have hVer6a_ := (ex_throw_ite hVer6a).2; clear hVer6a; revert hVer6a_; intro hVer6a
  dsimp -zeta only at hVer6a
  extract_lets -underBinder +onlyGivenNames sbMode jpSb at hVer6a
  have hVer6b : jpSb () = Except.ok fp := by
    split at hVer6a
    · split at hVer6a
      · obtain ⟨_, _, _, _, hVer6a_⟩ := ProofHelpers.except_bind_2 hVer6a; clear hVer6a; revert hVer6a_; intro hVer6a
        exact (ProofHelpers.except_ite_throw_2 hVer6a).2.2
      · exact (ex_throw_ite hVer6a).2
    · obtain ⟨_, _, _, _, _, _, hVer6a_⟩ := ProofHelpers.except_bind_3 hVer6a; clear hVer6a; revert hVer6a_; intro hVer6a
      extract_lets -underBinder +onlyGivenNames jpSbShift at hVer6a
      have hVer6as : jpSbShift () = Except.ok fp := by
        split at hVer6a
        · exact (ex_throw_ite hVer6a).2
        · have hVer6a_ := (ex_throw_ite_prop hVer6a).2; clear hVer6a; revert hVer6a_; intro hVer6a; dsimp -zeta only at hVer6a
          exact (ex_throw_ite hVer6a).2
      dsimp -zeta only [jpSbShift] at hVer6as
      exact (ex_throw_ite hVer6as).2
  dsimp -zeta only [jpSb] at hVer6b; clear hVer6a; try clear sbMode jpSb
  obtain ⟨_, _, _, _, _, _, hVer6b_⟩ := ProofHelpers.except_bind_3 hVer6b; clear hVer6b; revert hVer6b_; intro hVer6b -- wNeScale, neScaleVal, neScalePexp
  extract_lets -underBinder +onlyGivenNames jpNs at hVer6b
  have hVer6c : jpNs () = Except.ok fp := by
    split at hVer6b
    · have hVer6b_ := (ex_throw_ite hVer6b).2; clear hVer6b; revert hVer6b_; intro hVer6b
      split at hVer6b
      · exact (ex_throw_ite hVer6b).2
      · exact (ex_throw_ite hVer6b).2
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
  have hVer6c_ := (ProofHelpers.except_ite_throw_3 hVer6c).2.2.2; clear hVer6c; revert hVer6c_; intro hVer6c
  obtain ⟨_, ⟨_, _, _, _⟩, _, _, hVer6c⟩ := ProofHelpers.except_bind_2 hVer6c -- expectedSlotMap & 16-slot chunk loop
  have hVer6c_ := (ex_throw_ite hVer6c).2; clear hVer6c; revert hVer6c_; intro hVer6c -- activeChunks == 0
  -- Step 10..12: DMA accesses & output/allowlist
  obtain ⟨⟨d1, sy1⟩, d2, ⟨⟩, ⟨⟩, ⟨⟩, hD1, hD2, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_5 hVer6c; clear hVer6c
  cases hPureFp
  have ⟨_, hD1Cov⟩ := vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma
    (fun h => (hS1DmaEx h).2.2.1) hsSrc hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe hD1
  have ⟨hD12, hD2Cov⟩ := vAppendResDma3D_ok (t := t) (c := dims.cout) (h := dims.hout * cfg.vy) (w := dims.wout * cfg.hx)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma
    (fun h => (hResDmaEx h).2.2.1) hsDst hcout0 (Nat.mul_pos hhout0 hVyPos) hD2
  exact pair_l2_dram_footprint_mk rfl rfl hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
