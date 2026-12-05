module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

/-!
# NE Activation Op-Family Footprint Containment (`verifyNeActTaskMulti_footprint`)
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

theorem verifyNeActTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyNeActTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known true fFn = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeOneSrcOp_extract hOne
  have ⟨hc0, hh0, _⟩ := decodeDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyNeActTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- convCfg omitted
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- perGroupIn
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- perGroupIn == 1
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeCommon, hNCW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeTile, hNTW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  clear hWinW hHinW hCinW hThW hNCW hNTW
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVer1 : jpBatch () = Except.ok fp := by
    split at hVer
    · exact (ex_throw_ite hVer).2
    · exact hVer
  dsimp -zeta only [jpBatch] at hVer1; clear hVer; try clear jpBatch
  obtain ⟨wU, hWU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨hU, hHU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨woutU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨houtU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨thU, hThU, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- dims pos
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- out == in
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- th range
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- targetCfg
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- kind
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shPref
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMin
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMax
  obtain ⟨fU, hFU, hVer1⟩ := ex_bind_mf hVer1 -- F
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- wide3x3
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- kind/wide3x3
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- shifts
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- ocg
  obtain ⟨fatU, hFatU, hVer1⟩ := ex_bind_mf hVer1 -- fat
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- ocg == 0
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- fat/wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- stripW
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
  have hVer1b : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer1
      obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
      exact (ex_throw_ite hVer1).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
      exact hVer1
  dsimp -zeta only [jpS2Cfg] at hVer1b; clear hVer1; try clear jpS2Cfg
  obtain ⟨wResCfg, hResCfgW, hVer1b⟩ := ex_bind_mf hVer1b
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1b⟩ := ex_bind_mf hVer1b
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  -- Match dims, th, ports
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
    decodeDims_extract hDims
  rw [hfWin] at hfW'; cases hfW'; rw [hWU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hTh hSrc hDst hfWin hWU hfHin hHU hfCin hfTh hThU hfS1Cfg hm1V hmResV
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1b
  obtain ⟨hS1IsL2, hVer1b⟩ := ex_ite_infer_cond hVer1b (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ :=
    vResolveDmaTarget32_step (isOut := false) (loAddr := regSrc1BaseLo) (hiAddr := regSrc1BaseHi) (k := jpS1Tgt)
      rfl (fun hne => (hS1DmaEx hne).2.2.2) hVer1b (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS1Tgt] at hVer2; clear hVer1b; try clear jpS1Tgt
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ :=
    vResolveDmaTarget32_step (isOut := true) (loAddr := regResBaseLo) (hiAddr := regResBaseHi) (k := jpResTgt)
      hResIsL2 (fun hne => (hResDmaEx hne).2.2.2) hVer2 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer3; clear hVer2; try clear jpResTgt
  -- Step 6: skip NE act mode, input shift, kernelStage, standalone LUT (yielding `d0`)
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeOp
  obtain ⟨noShiftBit, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- reluBit
  obtain ⟨lutBit, _, hVer3⟩ := ex_bind_mf hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- relu && lut
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeScale
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- neScaleVal
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- !hasLut && neScaleVal != 1.0
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpShift at hVer3
  have hVer3s : jpShift () = Except.ok fp := by
    cases hNS : (noShiftBit == 0) with
    | true =>
      simp -zeta only [hNS, ↓reduceIte] at hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      exact hVer3
    | false =>
      simp -zeta only [hNS, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      exact hVer3
  dsimp -zeta only [jpShift] at hVer3s; clear hVer3; try clear jpShift
  obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s -- vVerifyKernelStageMulti
  extract_lets -underBinder +onlyGivenNames jpLut at hVer3s
  have hLutEx : ∃ d0 : Array VerifiedDramAccess, jpLut () d0 = Except.ok fp := by
    cases hL : (lutBit == 1) with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wNeCfg
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wLutCfg
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lEn
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lOn20
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lTask
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wLutSize
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨⟨_, lutTgt, _, _⟩, _, hVer3s⟩ := ex_bind_mf hVer3s -- resolveBasePair
      extract_lets -underBinder +onlyGivenNames jpKSec at hVer3s
      have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
        cases lutTgt with
        | kernel ks =>
          dsimp -zeta only at hVer3s
          obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
          exact ⟨ks, hVer3s⟩
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer3s
      obtain ⟨kSec, hVer3s⟩ := hKSec
      dsimp -zeta only [jpKSec] at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s -- reloc
      dsimp -zeta only at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s -- % 64
      dsimp -zeta only at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite_prop hVer3s -- <= kSec.size
      dsimp -zeta only at hVer3s
      extract_lets -underBinder +onlyGivenNames jpKb at hVer3s
      have hKb : jpKb () = Except.ok fp := by
        cases kBytes? with
        | none => exact hVer3s
        | some kb =>
          dsimp -zeta only at hVer3s
          obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
          exact hVer3s
      dsimp -zeta only [jpKb] at hKb
      exact ⟨_, hKb⟩
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVer3s
      obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
      exact ⟨dramAccs0, hVer3s⟩
  obtain ⟨d0, hVer4⟩ := hLutEx
  dsimp -zeta only [jpLut] at hVer4; clear hVer3s; try clear dramAccs0; try clear jpLut
  -- Step 7: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4
  obtain ⟨wSrc1Base, hS1BW, hVer4⟩ := ex_bind_mf hVer4
  obtain ⟨wSrc1Chs, hS1CW, hVer4⟩ := ex_bind_mf hVer4
  obtain ⟨wSrc1Row, hS1RW, hVer4⟩ := ex_bind_mf hVer4
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  clear hS1BW hS1CW hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer4
  have hVer4 := (ex_ite_infer_cond hVer4 hS1IsL2).2
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ :=
    vL2Src1_step (t := t) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat)
      (l2RowBytes := wCin.value.toNat * (2 * alignUp wU.toNat 8))
      (stgBytes := thU.toNat * wSrc1Row.value.toNat)
      (k := jpL2_1) hfS1B hfS1C hfS1R hS1L2Ex (fun hne => (hS1DmaEx hne).2.1)
      (decodeSrcStage_props hSS).1 (decodeSrcStage_l2_bounds hfS1B hfS1R hSS) hVer4
  dsimp -zeta only [jpL2_1] at hVer5; clear hVer4; try clear s1L2B l2Accs0 hfS1B hfS1C hfS1R hSS jpL2_1
  obtain ⟨wResBase, hResBW, hVer5⟩ := ex_bind_mf hVer5
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer5
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ :=
    vL2Res_step (t := t) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat)
      (directBytes := ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512)
      (nonDirectBytes := fun wResRow => thU.toNat * wResRow.value.toNat)
      (k := jpL2_2) hResIsL2 hDirectEq hfResB
      hResL2Ex (fun hne => (hResDmaEx hne).2.1)
      (decodeResStage_props hDS).1
      (decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfResB hfNC hFU hfNT hFatU hDS)
      (decodeResStage_l2_nondir_bounds hfResCfg hDirU hfResB hDS)
      hVer5
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
  dsimp -zeta only [jpL2_2] at hVer6; clear hVer5; try clear resL2B hfResCfg hDirU hfResB hfNC hFU hfNT hFatU hDS jpL2_2
  obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckTaskL2Accesses
  -- Step 8: DMA accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer6
  obtain ⟨d1, _, _, hD1Cov, hVer7⟩ :=
    vDramSrc1MemPort_step (t := t) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat) (k := jpD1)
      (fun h => (hS1L2Ex h).1)
      (fun h => hS1TgtL2 (beq_iff_eq.mpr h))
      (fun h => hS1TgtDma (beq_eq_false_iff_ne.mpr h)) hVer6
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx h).2.2.1 hsSrc hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD1] at hVer7; clear hVer6; try clear sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
  obtain ⟨d2, hD12, hD2Cov, hVer8⟩ :=
    vDramResMemPort5_step (t := t) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat) (k := jpD2)
      hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma hVer7
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx h).2.2.1 hsDst hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD2] at hVer8; clear hVer7; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD2
  obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer8
      · exact ⟨_, hVer8⟩
      · split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      split at hVer8
      · exact ⟨_, hVer8⟩
      · split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer8
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer8
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer8
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer8
    simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
    subst hPureFp; exact ⟨rfl, rfl⟩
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
