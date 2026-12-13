module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyConvPool
import Vane.Proofs.MachineFootprint.VerifyPhases
import all Vane.Verify

public section

/-!
# NE Pool Op-Family Footprint Containment (`verifyNePoolTaskMulti_footprint`)
-/

namespace Vane.Proofs

open Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp

private theorem eite_branch {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r) (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

theorem verifyNePoolTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNePoolTaskMulti n hpNe hpPe info task = .ok fp)
    (hPool : decodeNePoolOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyNePoolTaskMulti at hVer
  refine ex_cps_bind_ hVer fun _ h => ex_cps_bind_ h fun _ h => ex_cps_bind_ h fun _ h =>
    ex_cps_bind_ h fun _ h => ex_cps_bind_ h fun _ h => ex_cps_ite_ h fun h =>
    ex_cps_bind_ h fun _ h => ex_cps_bind h fun dims hDimsV h => ex_cps_ite_ h fun h => ex_cps_ite_ h fun h =>
    ex_cps_bind h fun cfg hCfgV h => ex_cps_bind h fun neCtrl hNeCtrl h =>
    ex_cps_bind_ h fun _ h => ex_cps_bind_ h fun _ h => ex_cps_bind_ h fun _ h => ?_
  extract_lets -underBinder +onlyGivenNames jpOp at h
  have hOpEx : ∃ isMaxPool : Bool, jpOp isMaxPool = .ok fp :=
    eite_branch h
      (fun h => ex_cps_bind_ h fun _ h => ex_cps_ite_ h fun h => ex_cps_bind_ h fun _ h => ex_cps_ite_ h fun h => ex_cps_ite_ h fun h => ⟨true, h⟩)
      (fun h => eite_branch h
        (fun h => ex_cps_bind_ h fun _ h => ex_cps_bind_ h fun _ h => ex_cps_bind_ h fun _ h => ex_cps_ite_ h fun h => ex_cps_ite_ h fun h => ⟨false, h⟩)
        (fun h => by cases h))
  rcases hOpEx with ⟨_, h⟩
  dsimp -zeta only [jpOp] at h
  refine ex_cps_bind6 h fun ports src1DmaTgt? _ _ resDmaTgt? src1L2Acc hPorts hS1TgtOk hGeomH hGeomW hResTgtOk hL2S1 h =>
    ex_cps_bind6 h fun resL2Acc _ d1s d2 _ _ hL2Res _ hD1 hD2 _ _ h => ex_cps_bind_ h fun _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  rcases decodeNePoolOp_extract hPool with
    ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind,
      src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, hOp⟩
  rcases decodePePoolDims_pos hDims with ⟨hcin0, hhin0, _, hcout0, hhout0, _, _⟩
  rcases vDecodeCommonDims_match_poolDims hDimsV hDims hTh with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases vVerifyPoolConvCfg_match hCfgV hCfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases vDecodeNeCtrl_ok hNeCtrl with ⟨wNC, wNT, fU, _, fatU, wuU, hfNC, hFU, hCtrlF, hfNT, _, _, hFatU, hCtrlFat, hWuU, hCtrlWu⟩
  rcases pool_fullDims_le hGeomH hGeomW with ⟨hHinLe, hWinLe⟩
  rw [hOp]
  exact std_pair_footprint_mk hPorts hSrc hDst hDS hS1TgtOk hResTgtOk hL2S1 hL2Res hD1 hD2
    (congrArg VerifiedTaskFootprint.l2Accesses hFp) (congrArg VerifiedTaskFootprint.dramAccesses hFp)
    hcin0 hhin0 hcout0 hhout0 hHinLe hWinLe (decodePoolSrcStage_props hSS).1
    (fun _ _ r hfB hfR hr => decodePoolSrcStage_l2_bounds hfB hfR hSS r hr)
    (fun _ _ _ hfResCfg hDirU hfB hDir1 r hr => by
      rw [hCtrlF, hCtrlFat, hCtrlWu]
      exact decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfB hfNC hFU hfNT hFatU hWuU hDS hDir1 r hr)

end Vane.Proofs
