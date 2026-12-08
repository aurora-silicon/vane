module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyPhases
import Vane.Proofs.ProofHelpers
import all Vane.Verify

public section

/-!
# NE Channel Reduce Op-Family Footprint Containment (`verifyNeChannelReduceTaskMulti_footprint`)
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

theorem verifyNeChannelReduceTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNeChannelReduceTaskMulti n hpNe hpPe info task = .ok fp)
    (hRed : decodeNeChannelReduceOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, h, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeNeChannelReduceOp_extract hRed
  have ⟨hcin0, hh0, _⟩ := decodeNeChannelReduceDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyNeChannelReduceTaskMulti at hVer
  obtain ⟨⟨vTaskId, ene, h7, _⟩, ⟨⟩, ⟨⟩, ⟨⟩, dims, _, _, _, _, _, hDimsV, _, hVer⟩ := ProofHelpers.except_bind_6 hVer
  have ⟨_, _, _, hVer⟩ := ProofHelpers.except_ite_throw_3 hVer -- dims, cout != 1, wout/hout
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- chanCount
  have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer -- chanCount, th
  obtain ⟨neCtrl, _, _, _, hNeCtrl, _, _, _, hVer⟩ := ProofHelpers.except_bind_4 hVer
  extract_lets -underBinder +onlyGivenNames jpOp at hVer
  have hOpEx : ∃ usesCmp : Bool, jpOp usesCmp = Except.ok fp := by
    split at hVer
    · obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hb, hVer⟩ := ex_bind_mf hVer; cases hb
      exact ⟨true, hVer⟩
    · split at hVer
      · obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
        have ⟨_, hVer⟩ := ex_throw_ite hVer
        obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
        have ⟨_, hVer⟩ := ex_throw_ite hVer
        obtain ⟨_, hb, hVer⟩ := ex_bind_mf hVer; cases hb
        exact ⟨true, hVer⟩
      · split at hVer
        · obtain ⟨⟨⟩, _, _, _, _, _, hVer⟩ := ProofHelpers.except_bind_3 hVer
          have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer
          obtain ⟨_, hb, hVer⟩ := ex_bind_mf hVer; cases hb
          exact ⟨false, hVer⟩
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
  obtain ⟨usesCmp, hVer⟩ := hOpEx
  dsimp -zeta only [jpOp] at hVer; try clear jpOp
  obtain ⟨⟨src1Cfg, resIsL2, direct⟩, src1DmaTgt?, resDmaTgt?, hPorts, hS1TgtOk, hResTgtOk, hVer⟩ := ProofHelpers.except_bind_3 hVer
  -- Match decoded dims, th, ctrl, ports
  obtain ⟨wWin, winU, wHin, hinU, wCin, _, _, _, _, _, wTH, thU,
    hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, _, _, _, _, _, _, _, _, hfTh, hThU, hdTh⟩ :=
    vDecodeCommonDims_ok hDimsV
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl⟩ :=
    decodeNeChannelReduceDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'; rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  rw [← hdW] at hsSrc hsDst hSrc hDst hDS ⊢; rw [← hdH] at hh0 hsSrc hsDst hSrc hDst hSS ⊢; rw [← hdC] at hcin0 hsSrc hSrc ⊢; rw [← hdTh] at hSS hDS
  obtain ⟨wNC, wNT, fU, _, fatU, wuU, hfNC, hFU, hCtrlF, hfNT, _, _, hFatU, hCtrlFat, hWuU, hCtrlWu⟩ :=
    vDecodeNeCtrl_ok hNeCtrl
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1TgtOk (fun hne => (hS1DmaEx hne).2.2.2)
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgtOk (fun hne => (hResDmaEx hne).2.2.2)
  clear hDims hTh hSrc hDst hDimsV hNeCtrl hPorts hS1TgtOk hResTgtOk
    hfWin hWinU hfHin hHinU hfCin hfTh hThU hfS1Cfg hm1V hmResV
  -- L2 & DRAM accesses
  obtain ⟨src1L2Acc, resL2Acc, ⟨⟩, hL2S1, hL2Res, _, hVer⟩ := ProofHelpers.except_bind_3 hVer
  obtain ⟨⟨d1, sy1⟩, d2, ⟨⟩, ⟨⟩, ⟨⟩, hD1, hD2, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_5 hVer
  cases hPureFp
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => decodeSrcStage_l2_bounds_align64 hfB hfR hSS r hr)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      rw [hCtrlF, hCtrlFat, hCtrlWu]
      exact decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfB hfNC hFU hfNT hFatU hWuU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds_align64 hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have ⟨_, hD1Cov⟩ := vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma
    (fun h => (hS1DmaEx h).2.2.1) hsSrc hcin0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1
  have ⟨hD12, hD2Cov⟩ := vAppendResDma3D_ok (t := t) (c := 1) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma
    (fun h => (hResDmaEx h).2.2.1) hsDst Nat.zero_lt_one hh0 hD2
  exact pair_l2_dram_footprint_mk rfl rfl hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
