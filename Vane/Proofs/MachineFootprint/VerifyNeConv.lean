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
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

private def vConvFullHW (src1DmaTgt? : Option (UInt8 × BarTarget × Nat)) (kh kw sy sx hin win : Nat) : Nat × Nat :=
  match src1DmaTgt? with
  | some (_, .surface s, _) =>
    (if kw == 1 || (kw == 3 && sx == 1) || (kh == 2 && kw == 2 && sy == 2 && sx == 2) then hin else s.height.toNat,
     if kw == 1 || (kw == 3 && sx == 1) || (kh == 2 && kw == 2 && sy == 2 && sx == 2) then win else s.width.toNat)
  | _ => (hin, win)

private theorem ite_bt {α : Type} {c : Bool} {t e : α} (h : c = true) : (if c = true then t else e) = t := by cases h; rfl
private theorem ite_bf {α : Type} {c : Bool} {t e : α} (h : c = false) : (if c = true then t else e) = e := by cases h; rfl
private theorem ite_pt {α : Type} {p : Prop} [Decidable p] {t e : α} (h : p) : (if p then t else e) = t := by simp only [h, ↓reduceIte]
private theorem ite_pf {α : Type} {p : Prop} [Decidable p] {t e : α} (h : ¬p) : (if p then t else e) = e := by simp only [h, ↓reduceIte]
private theorem ex_ite1 {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite h).2
private theorem ex_ite1p {α : Type} {p : Prop} [Decidable p] {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if p then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite_prop h).2
private theorem ex_guard_ite_1_1 {α : Type} {c c1 c2 : Bool} {e1 e2 : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (if c1 = true then throw e1 >>= k else k ())
          else (if c2 = true then throw e2 >>= k else k ())) = .ok r) : k () = .ok r := by
  cases c <;> exact ex_ite1 h

theorem verifyConvTaskMulti_footprint
    {n t totalTasks taskId : Nat} {hpNe hpPe : Bool} {hwx : ByteArray} {info : HwxInfo}
    {task : DecodedTask} {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hConv : decodeNeConvOp hwx info totalTasks taskId task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, hx, vy, th, neCom, fU0, neTile, ocgU0, fatU0,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU0, hNeTile, hOcgU0, hFatU0,
    hDwIff, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeConvOp_extract hConv
  obtain ⟨hcin0, hhin0, _, hcout0, hhout0, _⟩ := decodeNeConvDims_pos hDims
  obtain ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  obtain ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyConvTaskMulti at hVer
  obtain ⟨⟨vTaskId, _, h7, _⟩, ⟨⟩, dims, cfg, _, _, hDimsV, hCfgV, hV1⟩ := ProofHelpers.except_bind_4 hVer; clear hVer
  have hV2 := ex_ite1 (ex_ite1 hV1); clear hV1
  obtain ⟨neCtrl, hNeCtrl, hV3⟩ := ex_bind_mf hV2; clear hV2
  obtain ⟨⟨src1Cfg, resIsL2, direct, resP⟩, hPorts, hV4⟩ := ex_bind_mf (ex_ite1 hV3); clear hV3
  -- Match all decoded dims/cfg/th/neCommon/neTile/ports (shield `hV4` via `clear hV4`)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := vDecodeCommonDims_match_convDims hDimsV hDims hTh
  have hCfgEq : kw = cfg.kw ∧ kh = cfg.kh ∧ sx = cfg.sx ∧ sy = cfg.sy ∧
      pl = cfg.pl ∧ pt = cfg.pt ∧ hx = cfg.hx ∧ vy = cfg.vy ∧ 0 < cfg.vy := by
    clear hV4
    obtain ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hxU, vyU, hfCC, hKwU, hEKw, hKhU, hEKh, hSxU, hESx, hSyU, hESy,
      hPlU, hEPl, hPtU, hEPt, hHxU, hEHx, hVyU, hEVy⟩ := vDecodeConvCfg_ok hCfgV
    obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU', hxU', vyU',
      hfCfg', hKw', hKW2, hKh', hKH2, hSx', hSX2, hSy', hSY2, hPl', hPL2, hPt', hPT2, hHx', hHX2, hVy', hVY2,
      _, hVyPos⟩ := decodeNeConvCfg_extract hCfg
    rw [hfCC] at hfCfg'; cases hfCfg'
    rw [hKwU] at hKw'; cases hKw'; rw [hKhU] at hKh'; cases hKh'
    rw [hSxU] at hSx'; cases hSx'; rw [hSyU] at hSy'; cases hSy'
    rw [hPlU] at hPl'; cases hPl'; rw [hPtU] at hPt'; cases hPt'
    rw [hHxU] at hHx'; cases hHx'; rw [hVyU] at hVy'; cases hVy'
    exact ⟨hKW2.trans hEKw.symm, hKH2.trans hEKh.symm, hSX2.trans hESx.symm, hSY2.trans hESy.symm,
      hPL2.trans hEPl.symm, hPT2.trans hEPt.symm, hHX2.trans hEHx.symm, hVY2.trans hEVy.symm, (hVY2.trans hEVy.symm) ▸ hVyPos⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hVyPos⟩ := hCfgEq
  have hCtrlEq : ∃ wNT wuU,
      task.writes.find? (fun w => w.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
      neCtrl.f = fU0.toNat ∧ neCtrl.ocg = ocgU0.toNat ∧ neCtrl.fat = fatU0.toNat ∧ neCtrl.wu = wuU.toNat := by
    clear hV4
    obtain ⟨wNC, wNT, fU, ocgU, fatU, wuU, hfNC, hFU, hCtrlF, hfNT, hOcgU, hCtrlOcg, hFatU, hCtrlFat, hWuU, hCtrlWu⟩ :=
      vDecodeNeCtrl_ok hNeCtrl
    obtain ⟨wNC', hfNC', rfl⟩ := reg_eq_find hNeCom
    obtain ⟨wNT', hfNT', rfl⟩ := reg_eq_find hNeTile
    rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hFU0; cases hFU0
    rw [hfNT] at hfNT'; cases hfNT'; rw [hOcgU] at hOcgU0; cases hOcgU0; rw [hFatU] at hFatU0; cases hFatU0
    exact ⟨wNT, wuU, hfNT, hWuU, hCtrlF, hCtrlOcg, hCtrlFat, hCtrlWu⟩
  obtain ⟨wNT, wuU, hfNT, hWuU, hCtrlF, hCtrlOcg, hCtrlFat, hCtrlWu⟩ := hCtrlEq
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hCfg hTh hNeCom hNeTile hSrc hDst hDimsV hCfgV hNeCtrl hPorts hfS1Cfg hm1V hmResV
  -- Step 5: resolve `src1DmaTarget?`, `(fullH, fullW)`, and `resDmaTarget?`
  obtain ⟨src1DmaTgt?, hS1Tgt, hV5⟩ := ex_bind_mf hV4; clear hV4
  obtain ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1Tgt (fun hne => (hS1DmaEx hne).2.2.2)
  clear hS1Tgt
  dsimp -zeta only at hV5
  obtain ⟨resDmaTgt?, hResTgt, hV6⟩ := ex_bind_mf hV5; clear hV5
  let fullHW : Nat × Nat := vConvFullHW src1DmaTgt? cfg.kh cfg.kw cfg.sy cfg.sx dims.hin dims.win
  obtain ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgt (fun hne => (hResDmaEx hne).2.2.2)
  clear hResTgt
  -- Step 5b: skip `neCfg` checks
  obtain ⟨_, wKind, wWidth, neCfgSparse, _, hasZPBit, _, _, _, _, _, _, hV7⟩ := ProofHelpers.except_bind_6 hV6; clear hV6
  obtain ⟨_, _, hV8⟩ := ex_bind_mf hV7; clear hV7
  have hV9 := ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV8))); clear hV8
  dsimp -zeta only at hV9
  extract_lets -underBinder +onlyGivenNames jpTgt at hV9
  have hV10 : jpTgt () = Except.ok fp := by
    cases hTgt : info.target with
    | h16 => rw [hTgt] at hV9; exact ex_ite1 hV9
    | h17 => rw [hTgt] at hV9; exact ex_guard_ite_1_1 hV9
  dsimp -zeta only [jpTgt] at hV10; clear hV9 jpTgt
  -- Step 6: geometry & `isDepthwise = isDw` & `dims.win ≤ fullW ∧ dims.hin ≤ fullH`
  obtain ⟨_, edgePadBit, _, _, hV11⟩ := ProofHelpers.except_bind_2 hV10; clear hV10
  have hV12 := ex_ite1 (ex_ite1 hV11); clear hV11
  dsimp -zeta only at hV12
  extract_lets -underBinder +onlyGivenNames is1x1 jpDw at hV12
  have hStepDw : dims.win ≤ fullHW.2 ∧ dims.hin ≤ fullHW.1 ∧ jpDw isDw = .ok fp := by
    cases h11 : is1x1 with
    | true =>
      rw [ite_bt h11] at hV12
      obtain ⟨hDimEq, hA⟩ := ex_throw_ite (ex_ite1 hV12); clear hV12
      obtain ⟨hNoDw, hB⟩ := ex_throw_ite (ex_ite1 hA); clear hA
      dsimp -zeta only at hB
      have hC := ex_ite1p hB; clear hB
      obtain ⟨_, hP, hD⟩ := ex_bind_mf (ex_ite1p hC); clear hC; cases hP
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq
      have hIsDwF : isDw = false := by
        cases hdw : isDw with
        | false => rfl
        | true =>
          have hS := hDwIff.mp hdw
          change (task.writes.find? (fun w => w.byteAddr == regDwGroups)).isSome = false at hNoDw
          rw [hNoDw] at hS; cases hS
      rw [hIsDwF]
      exact ⟨Nat.le_of_eq hDimEq.1.2, Nat.le_of_eq hDimEq.2, hD⟩
    | false =>
      rw [ite_bf h11] at hV12
      obtain ⟨⟨expWin, expHin⟩, hGeom, hA⟩ := ex_bind_mf hV12; clear hV12
      obtain ⟨hWLe, hHLe⟩ := myVerifyConvGeometry_le hGeom
      extract_lets -underBinder +onlyGivenNames jpDwInner at hA
      have hDwIn : jpDwInner isDw = Except.ok fp := by
        change (match task.writes.find? (fun w => w.byteAddr == regDwGroups) with | none => _ | some _ => _) = Except.ok fp at hA
        cases hfind : task.writes.find? (fun w => w.byteAddr == regDwGroups) with
        | none =>
          rw [hfind] at hA
          obtain ⟨_, hP, hB⟩ := ex_bind_mf hA; clear hA; cases hP
          have hIsDwF : isDw = false := by
            cases hdw : isDw with
            | false => rfl
            | true => have hS := hDwIff.mp hdw; rw [hfind] at hS; cases hS
          rw [hIsDwF]; exact hB
        | some wDw =>
          rw [hfind] at hA
          obtain ⟨_, _, hB⟩ := ex_bind_mf hA; clear hA
          obtain ⟨_, hP, hC⟩ := ex_bind_mf (ex_ite1 (ex_ite1 hB)); clear hB; cases hP
          have hIsDwT : isDw = true := hDwIff.mpr (by rw [hfind]; rfl)
          rw [hIsDwT]; exact hC
      dsimp -zeta only [jpDwInner] at hDwIn; clear hA jpDwInner
      obtain ⟨hWinEq, hB⟩ := ex_throw_ite hDwIn; clear hDwIn
      obtain ⟨hHinEq, hC⟩ := ex_throw_ite hB; clear hB
      dsimp -zeta only at hC
      extract_lets -underBinder +onlyGivenNames jpDwChk at hC
      have hDwOut : jpDwChk () = Except.ok fp := by
        cases isDw with
        | true => exact ex_ite1 hC
        | false =>
          rw [ite_bf (c := false) rfl] at hC
          have hD := ex_ite1p hC; clear hC; dsimp -zeta only at hD
          exact ex_ite1 hD
      dsimp -zeta only [jpDwChk] at hDwOut; clear hC jpDwChk
      obtain ⟨_, hP, hE⟩ := ex_bind_mf hDwOut; clear hDwOut; cases hP
      exact ⟨(bne_eq_false_iff_eq.mp hWinEq).symm ▸ hWLe, (bne_eq_false_iff_eq.mp hHinEq).symm ▸ hHLe, hE⟩
  obtain ⟨hWinLe, hHinLe, hV13⟩ := hStepDw
  dsimp -zeta only [jpDw] at hV13; clear hV12 is1x1 hDwIff jpDw
  obtain ⟨⟨⟩, _, hV13⟩ := ex_bind_mf hV13
  have hV14 := ex_ite1 hV13; clear hV13
  dsimp -zeta only at hV14
  extract_lets -underBinder +onlyGivenNames jpPhase at hV14
  have hV15 : jpPhase () = Except.ok fp := by
    by_cases hPh : cfg.hx * cfg.vy > 1
    · rw [ite_pt hPh] at hV14; exact ex_ite1p (ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV14))))
    · rw [ite_pf hPh] at hV14; exact hV14
  dsimp -zeta only [jpPhase] at hV15; clear hV14 jpPhase
  extract_lets -underBinder +onlyGivenNames jpQuant at hV15
  have hV16 : jpQuant () = Except.ok fp := by
    cases hQ : !(wKind == wKindFp16) with
    | false => rw [ite_bf hQ] at hV15; exact hV15
    | true => rw [ite_bt hQ] at hV15; exact ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV15)))
  dsimp -zeta only [jpQuant] at hV16; clear hV15 jpQuant
  extract_lets -underBinder +onlyGivenNames jpWide at hV16
  have hV17 : jpWide () = Except.ok fp := by
    cases hW : (neCtrl.wide3x3 == 1) with
    | false => rw [ite_bf hW] at hV16; exact hV16
    | true => rw [ite_bt hW] at hV16; exact ex_ite1p (ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV16))))
  dsimp -zeta only [jpWide] at hV17; clear hV16 jpWide
  -- Step 7: L2 accesses (`src1`, `res`)
  obtain ⟨src1L2Acc, resL2Acc, ⟨⟩, hL2S1, hL2Res, _, hV18⟩ := ProofHelpers.except_bind_3 (ex_ite1 hV17); clear hV17
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeNeConvSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => by
      clear hV18
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeConvSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      have hMono := convInRows_mono (kh := cfg.kh) (kw := cfg.kw) (sy := cfg.sy) (sx := cfg.sx)
        (pt := cfg.pt) (hout := dims.hout) (th := dims.th) hHinLe
      exact ⟨hLo, hHi ▸ Nat.add_le_add_left (Nat.mul_le_mul_right _ hMono) _⟩)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeNeConvResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      clear hV18
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
        decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
      rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
      obtain ⟨wNT', wuU', hfNT', hWu', hHi⟩ := hD1 hDir1
      rw [hfNT] at hfNT'; cases hfNT'; rw [hWuU] at hWu'; cases hWu'
      rw [hCtrlF, hCtrlFat, hCtrlWu, hCtrlOcg]
      exact ⟨hLo, hHi ▸ Nat.le_refl _⟩)
    (fun wB wR hfB hfR hDirNe1 r hr => by
      clear hV18
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
        decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
      rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
      obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
      rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, hHi ▸ Nat.le_refl _⟩)
  clear hL2S1 hL2Res hSS hDS hfResCfg hDirU hfNT hWuU hCtrlF hCtrlFat hCtrlWu hCtrlOcg
  -- Step 8: kernelStage, neOp, edgePad, scalarBias, neScale
  obtain ⟨⟨⟩, _, _, _, _, _, _, _, _, _, _, _, hV19⟩ := ProofHelpers.except_bind_6 hV18; clear hV18
  obtain ⟨_, _, _, _, hV20⟩ := ProofHelpers.except_bind_2 hV19; clear hV19
  have hV21 := ex_ite1 (ex_ite1 hV20); clear hV20
  dsimp -zeta only at hV21
  extract_lets -underBinder +onlyGivenNames biasInKernel perLaneScale hasLut jpEdge at hV21
  have hV22 : jpEdge () = Except.ok fp := by
    cases hEp : (edgePadBit == 1) with
    | true =>
      rw [ite_bt hEp] at hV21
      obtain ⟨_, _, hA⟩ := ex_bind_mf (ex_ite1 (ex_ite1 (ex_ite1 hV21))); clear hV21
      exact ex_ite1 hA
    | false =>
      rw [ite_bf hEp] at hV21
      exact ex_ite1 hV21
  dsimp -zeta only [jpEdge] at hV22; clear hV21 jpEdge
  extract_lets -underBinder +onlyGivenNames jpOpSc at hV22
  have hV23 : jpOpSc () = Except.ok fp := by
    cases hOp : ((wKind == wKindFp16) || (wKind == wKindPal)) with
    | true => rw [ite_bt hOp] at hV22; exact ex_ite1 (ex_ite1 hV22)
    | false => rw [ite_bf hOp] at hV22; exact ex_ite1 hV22
  dsimp -zeta only [jpOpSc] at hV23; clear hV22 jpOpSc
  have hV24 := ex_ite1 hV23; clear hV23
  dsimp -zeta only at hV24
  extract_lets -underBinder +onlyGivenNames sbMode jpSb at hV24
  have hV25 : jpSb () = Except.ok fp := by
    cases hFp : (wKind == wKindFp16) with
    | true =>
      rw [ite_bt hFp] at hV24
      cases hSb : sbMode with
      | true =>
        rw [ite_bt hSb] at hV24
        obtain ⟨_, _, _, _, hA⟩ := ProofHelpers.except_bind_2 hV24; clear hV24
        exact ex_ite1 (ex_ite1 hA)
      | false =>
        rw [ite_bf hSb] at hV24
        exact ex_ite1 hV24
    | false =>
      rw [ite_bf hFp] at hV24
      obtain ⟨_, _, _, _, _, _, hA⟩ := ProofHelpers.except_bind_3 hV24; clear hV24
      extract_lets -underBinder +onlyGivenNames jpSbShift at hA
      have hB : jpSbShift () = Except.ok fp := by
        cases hPal : (wKind == wKindPal) with
        | true => rw [ite_bt hPal] at hA; exact ex_ite1 hA
        | false => rw [ite_bf hPal] at hA; exact ex_ite1 (ex_ite1p hA)
      dsimp -zeta only [jpSbShift] at hB; clear hA jpSbShift
      exact ex_ite1 hB
  dsimp -zeta only [jpSb] at hV25; clear hV24 jpSb
  obtain ⟨_, _, _, _, _, _, hV26⟩ := ProofHelpers.except_bind_3 hV25; clear hV25
  extract_lets -underBinder +onlyGivenNames jpNs at hV26
  have hV27 : jpNs () = Except.ok fp := by
    cases hFpP : ((wKind == wKindFp16) || (wKind == wKindPal)) with
    | true =>
      rw [ite_bt hFpP] at hV26
      exact ex_guard_ite_1_1 (ex_ite1 hV26)
    | false =>
      rw [ite_bf hFpP] at hV26
      cases hInt : isIntegerWeightKind wKind with
      | true =>
        rw [ite_bt hInt] at hV26
        have hA := ex_ite1p hV26; clear hV26; dsimp -zeta only at hA
        exact ex_guard_ite_1_1 hA
      | false =>
        rw [ite_bf hInt] at hV26; exact hV26
  dsimp -zeta only [jpNs] at hV27; clear hV26 jpNs
  -- Step 9: kernel base + expectedSlotMap loop + 16-slot chunk loop
  obtain ⟨⟨_, kTgt, _, _⟩, _, hV28⟩ := ex_bind_mf hV27; clear hV27
  extract_lets -underBinder +onlyGivenNames jpKSec at hV28
  have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
    cases kTgt with
    | kernel ks =>
      dsimp -zeta only at hV28
      obtain ⟨_, hP, hA⟩ := ex_bind_mf hV28; clear hV28; cases hP
      exact ⟨ks, hA⟩
    | _ => cases hV28
  obtain ⟨kSec, hV29⟩ := hKSec
  dsimp -zeta only [jpKSec] at hV29; clear hV28 jpKSec
  obtain ⟨_, ⟨_, _, _, _⟩, _, _, hV30⟩ := ProofHelpers.except_bind_2 (ex_ite1 (ex_ite1 (ex_ite1 hV29))); clear hV29
  -- Step 10..12: DMA accesses & output/allowlist
  obtain ⟨⟨d1, sy1⟩, d2, ⟨⟩, ⟨⟩, ⟨⟩, hD1, hD2, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_5 (ex_ite1 hV30); clear hV30
  cases hPureFp
  obtain ⟨_, hD1Cov⟩ := vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma
    (fun h => (hS1DmaEx h).2.2.1) hsSrc hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe hD1
  obtain ⟨hD12, hD2Cov⟩ := vAppendResDma3D_ok (t := t) (c := dims.cout) (h := dims.hout * cfg.vy) (w := dims.wout * cfg.hx)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma
    (fun h => (hResDmaEx h).2.2.1) hsDst hcout0 (Nat.mul_pos hhout0 hVyPos) hD2
  exact pair_l2_dram_footprint_mk rfl rfl hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
