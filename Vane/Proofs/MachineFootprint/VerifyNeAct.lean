module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyPhases
import Vane.Proofs.ProofHelpers
import all Vane.Verify

public section

/-!
# NE Activation Op-Family Footprint Containment (`verifyNeActTaskMulti_footprint`)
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
  obtain ⟨⟨taskId, _, h7, _⟩, ⟨⟩, _, _, hVer⟩ := ProofHelpers.except_bind_2 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- convCfg omitted
  obtain ⟨_, _, _, _, hVer⟩ := ProofHelpers.except_bind_2 hVer -- wDw, perGroupIn
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- perGroupIn == 1
  obtain ⟨⟨⟩, dims, _, hDimsV, hVer⟩ := ProofHelpers.except_bind_2 hVer -- vCheckSingleBatchN, vDecodeCommonDims
  have ⟨_, _, _, hVer⟩ := ProofHelpers.except_ite_throw_3 hVer -- dims pos, out == in, th range
  obtain ⟨neCtrl, ⟨src1Cfg, resIsL2, direct⟩, hNeCtrl, hPorts, hVer⟩ := ProofHelpers.except_bind_2 hVer
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vDecodeCommonDims_match_dims hDimsV hDims hTh
  obtain ⟨wNC, wNT, fU, _, fatU, wuU, hfNC, hFU, hCtrlF, hfNT, _, _, hFatU, hCtrlFat, hWuU, hCtrlWu⟩ :=
    vDecodeNeCtrl_ok hNeCtrl
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hTh hSrc hDst hDimsV hNeCtrl hPorts hfS1Cfg hm1V hmResV
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  obtain ⟨src1DmaTgt?, resDmaTgt?, hS1TgtOk, hResTgtOk, hVer⟩ := ProofHelpers.except_bind_2 hVer
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1TgtOk (fun hne => (hS1DmaEx hne).2.2.2)
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgtOk (fun hne => (hResDmaEx hne).2.2.2)
  clear hS1TgtOk hResTgtOk
  -- Step 6: skip NE act mode, input shift, kernelStage, standalone LUT (yielding `d0`)
  obtain ⟨_, noShiftBit, _, lutBit, _, _, _, _, hVer⟩ := ProofHelpers.except_bind_4 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- relu && lut
  obtain ⟨_, _, _, _, hVer⟩ := ProofHelpers.except_bind_2 hVer -- wNeScale, neScaleVal
  extract_lets -underBinder +onlyGivenNames jpScale at hVer
  have hVerSc : jpScale () = Except.ok fp := by
    split at hVer
    · exact (ex_throw_ite hVer).2
    · exact (ex_throw_ite hVer).2
  dsimp -zeta only [jpScale] at hVerSc; clear hVer; try clear jpScale
  extract_lets -underBinder +onlyGivenNames jpShift at hVerSc
  have hVerS : jpShift () = Except.ok fp := by
    cases hNS : (noShiftBit == 0) with
    | true =>
      simp -zeta only [hNS, ↓reduceIte] at hVerSc
      have ⟨_, hVerSc⟩ := ex_throw_ite hVerSc
      obtain ⟨_, _, _, _, hVerSc⟩ := ProofHelpers.except_bind_2 hVerSc
      have ⟨_, hVerSc⟩ := ex_throw_ite hVerSc
      obtain ⟨_, _, _, _, hVerSc⟩ := ProofHelpers.except_bind_2 hVerSc
      exact (ex_throw_ite hVerSc).2
    | false =>
      simp -zeta only [hNS, Bool.false_eq_true, ↓reduceIte] at hVerSc
      obtain ⟨_, _, h⟩ := ex_bind_mf hVerSc
      exact h
  dsimp -zeta only [jpShift] at hVerS; clear hVerSc; try clear jpShift
  obtain ⟨⟨⟩, _, hVerS⟩ := ex_bind_mf hVerS -- vVerifyKernelStageMulti
  extract_lets -underBinder +onlyGivenNames jpLut at hVerS
  have hLutEx : ∃ d0 : Array VerifiedDramAccess, jpLut () d0 = Except.ok fp := by
    cases hL : (lutBit == 1) with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVerS
      obtain ⟨_, _, hVerS⟩ := ex_bind_mf hVerS
      have ⟨_, hVerS⟩ := ex_throw_ite hVerS
      obtain ⟨_, _, _, _, _, _, _, _, hVerS⟩ := ProofHelpers.except_bind_4 hVerS
      have ⟨_, hVerS⟩ := ex_throw_ite hVerS
      obtain ⟨_, _, hVerS⟩ := ex_bind_mf hVerS
      have ⟨_, hVerS⟩ := ex_throw_ite hVerS
      obtain ⟨⟨_, lutTgt, _, _⟩, _, hVerS⟩ := ex_bind_mf hVerS
      extract_lets -underBinder +onlyGivenNames jpKSec at hVerS
      have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
        cases lutTgt with
        | kernel ks =>
          dsimp -zeta only at hVerS
          obtain ⟨_, hP, hVerS⟩ := ex_bind_mf hVerS; cases hP
          exact ⟨ks, hVerS⟩
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerS
      obtain ⟨kSec, hVerS⟩ := hKSec
      dsimp -zeta only [jpKSec] at hVerS
      have ⟨_, _, hVerS⟩ := ProofHelpers.except_ite_throw_2 hVerS; dsimp -zeta only at hVerS
      have ⟨_, hVerS⟩ := ex_throw_ite_prop hVerS
      extract_lets -underBinder +onlyGivenNames jpKb at hVerS
      have hKb : jpKb () = Except.ok fp := by
        cases kBytes? with
        | none => exact hVerS
        | some _ => obtain ⟨_, _, h⟩ := ex_bind_mf hVerS; exact h
      dsimp -zeta only [jpKb] at hKb
      exact ⟨_, hKb⟩
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVerS
      obtain ⟨_, _, h⟩ := ex_bind_mf hVerS
      exact ⟨#[], h⟩
  obtain ⟨d0, hVer⟩ := hLutEx
  dsimp -zeta only [jpLut] at hVer; clear hVerS; try clear jpLut
  -- Step 7: L2 accesses (`src1`, `res`) & Step 8: DMA accesses (`src1Dma`, `resDma`)
  obtain ⟨src1L2Acc, resL2Acc, ⟨⟩, hL2S1, hL2Res, _, hVer⟩ := ProofHelpers.except_bind_3 hVer
  obtain ⟨⟨d1, sy1⟩, d2, ⟨⟩, ⟨⟩, hD1, hD2, _, _, hPureFp⟩ := ProofHelpers.except_bind_4 hVer
  cases hPureFp
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => decodeSrcStage_l2_bounds hfB hfR hSS r hr)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      rw [hCtrlF, hCtrlFat, hCtrlWu]
      exact decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfB hfNC hFU hfNT hFatU hWuU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have ⟨_, hD1Cov⟩ := vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma
    (fun h => (hS1DmaEx h).2.2.1) hsSrc hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1
  have ⟨hD12, hD2Cov⟩ := vAppendResDma3D_ok (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma
    (fun h => (hResDmaEx h).2.2.1) hsDst hc0 hh0 hD2
  exact pair_l2_dram_footprint_mk rfl rfl hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
