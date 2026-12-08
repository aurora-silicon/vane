module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyConvPool
import Vane.Proofs.MachineFootprint.VerifyPhases
import Vane.Proofs.ProofHelpers
import all Vane.Verify

public section

/-!
# NE Pool Op-Family Footprint Containment (`verifyNePoolTaskMulti_footprint`)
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

theorem verifyNePoolTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNePoolTaskMulti n hpNe hpPe info task = .ok fp)
    (hPool : decodeNePoolOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind,
    src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeNePoolOp_extract hPool
  have ⟨hcin0, hhin0, _, hcout0, hhout0, _, _⟩ := decodePePoolDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyNePoolTaskMulti at hVer
  obtain ⟨⟨vTaskId, ene, h7, _⟩, ⟨⟩, ⟨⟩, _, _, _, _, _, _, _, hVer⟩ := ProofHelpers.except_bind_5 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- perGroupIn != 1
  obtain ⟨⟨⟩, dims, _, hDimsV, hVer⟩ := ProofHelpers.except_bind_2 hVer -- vCheckSingleBatchN, vDecodeCommonDims
  have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer -- dims, th
  obtain ⟨cfg, neCtrl, _, _, _, hCfgV, hNeCtrl, _, _, _, hVer⟩ := ProofHelpers.except_bind_5 hVer
  extract_lets -underBinder +onlyGivenNames jpOp at hVer
  have hOpEx : ∃ isMaxPool : Bool, jpOp isMaxPool = Except.ok fp := by
    split at hVer
    · obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer
      obtain ⟨_, hb, hVer⟩ := ex_bind_mf hVer; cases hb
      exact ⟨true, hVer⟩
    · split at hVer
      · obtain ⟨⟨⟩, _, _, _, _, _, hVer⟩ := ProofHelpers.except_bind_3 hVer
        have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer
        obtain ⟨_, hb, hVer⟩ := ex_bind_mf hVer; cases hb
        exact ⟨false, hVer⟩
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
  obtain ⟨isMaxPool, hVer⟩ := hOpEx
  dsimp -zeta only [jpOp] at hVer; try clear jpOp
  obtain ⟨⟨src1Cfg, resIsL2, direct⟩, hPorts, hVer⟩ := ex_bind_mf hVer
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := vDecodeCommonDims_match_poolDims hDimsV hDims hTh
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := vVerifyPoolConvCfg_match hCfgV hCfg
  obtain ⟨wNC, wNT, fU, _, fatU, wuU, hfNC, hFU, hCtrlF, hfNT, _, _, hFatU, hCtrlFat, hWuU, hCtrlWu⟩ :=
    vDecodeNeCtrl_ok hNeCtrl
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hCfg hTh hSrc hDst hDimsV hCfgV hNeCtrl hPorts hfS1Cfg hm1V hmResV
  -- Resolve `src1DmaTarget?`, pool geom, and `resDmaTarget?`
  obtain ⟨src1DmaTgt?, ⟨⟩, ⟨⟩, resDmaTgt?, hS1TgtOk, hGeomH, hGeomW, hResTgtOk, hVer⟩ := ProofHelpers.except_bind_4 hVer
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1TgtOk (fun hne => (hS1DmaEx hne).2.2.2)
  have ⟨hHinLe, hWinLe⟩ := pool_fullDims_le hGeomH hGeomW
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgtOk (fun hne => (hResDmaEx hne).2.2.2)
  clear hS1TgtOk hGeomH hGeomW hResTgtOk
  -- L2 & DRAM accesses
  obtain ⟨src1L2Acc, resL2Acc, ⟨⟩, hL2S1, hL2Res, _, hVer⟩ := ProofHelpers.except_bind_3 hVer
  obtain ⟨⟨d1, sy1⟩, d2, ⟨⟩, ⟨⟩, ⟨⟩, hD1, hD2, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_5 hVer
  cases hPureFp
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodePoolSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => decodePoolSrcStage_l2_bounds hfB hfR hSS r hr)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      rw [hCtrlF, hCtrlFat, hCtrlWu]
      exact decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfB hfNC hFU hfNT hFatU hWuU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds_align64 hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have ⟨_, hD1Cov⟩ := vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma
    (fun h => (hS1DmaEx h).2.2.1) hsSrc hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe hD1
  have ⟨hD12, hD2Cov⟩ := vAppendResDma3D_ok (t := t) (c := dims.cout) (h := dims.hout) (w := dims.wout)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma
    (fun h => (hResDmaEx h).2.2.1) hsDst hcout0 hhout0 hD2
  exact pair_l2_dram_footprint_mk rfl rfl hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
