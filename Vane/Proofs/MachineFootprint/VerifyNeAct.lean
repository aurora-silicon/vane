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

open Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp
open Vane.Proofs.ProofHelpers

theorem verifyNeActTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyNeActTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known true fFn = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyNeActTaskMulti at hVer
  refine ebind_ hVer fun _ h => ebind_ h fun _ h => eite_ h fun h =>
    ebind_ h fun _ h => ebind_ h fun _ h => eite_ h fun h =>
    ebind_ h fun _ h => ebind h fun dims hDimsV h =>
    eite_ h fun h => eite_ h fun h => eite_ h fun h =>
    ebind6 h fun neCtrl ports src1DmaTgt? resDmaTgt? _ _ hNeCtrl hPorts hS1TgtOk hResTgtOk _ _ h =>
    ebind_ h fun _ h => ebind_ h fun _ h => eite_ h fun h =>
    ebind_ h fun _ h => ebind_ h fun _ h => ?_
  extract_lets -underBinder +onlyGivenNames jpScale at h
  have hSc : jpScale () = .ok fp := eite_branch h (fun h => eite_ h id) (fun h => eite_ h id)
  dsimp -zeta only [jpScale] at hSc
  extract_lets -underBinder +onlyGivenNames jpShift at hSc
  have hSh : jpShift () = .ok fp :=
    eite_branch hSc
      (fun h => eite_ h fun h => ebind_ h fun _ h => ebind_ h fun _ h => eite_ h fun h =>
        ebind_ h fun _ h => ebind_ h fun _ h => eite_ h id)
      (fun h => ebind_ h fun _ h => h)
  dsimp -zeta only [jpShift] at hSh
  refine ebind_ hSh fun _ h => ?_
  extract_lets -underBinder +onlyGivenNames jpLut at h
  have hLutEx : ∃ d0 : Array VerifiedDramAccess, jpLut () d0 = .ok fp :=
    eite_branch h
      (fun h => ebind_ h fun _ h => eite_ h fun h =>
        ebind_ h fun _ h => ebind_ h fun _ h => ebind_ h fun _ h => ebind_ h fun _ h =>
        eite_ h fun h => ebind_ h fun _ h => eite_ h fun h => ebind_ h fun bp h => by
          rcases bp with ⟨_, lutTgt, _, _⟩
          extract_lets -underBinder +onlyGivenNames jpKSec at h
          have hKSec : ∃ kSec, jpKSec kSec = .ok fp := by
            cases lutTgt with
            | kernel ks => exact ⟨ks, h⟩
            | surface _ | scratch _ | configZero => cases h
          rcases hKSec with ⟨kSec, h⟩
          dsimp -zeta only [jpKSec] at h
          refine eite_ h fun h => eite_ h fun h => ?_
          dsimp -zeta only at h
          refine eiteProp_ h fun h => ?_
          cases kBytes? with
          | none => exact ⟨_, h⟩
          | some _ => exact ebind_ h fun _ h => ⟨_, h⟩)
      (fun h => ebind_ h fun _ h => ⟨#[], h⟩)
  rcases hLutEx with ⟨_, h⟩
  dsimp -zeta only [jpLut] at h
  refine ebind6 h fun src1L2Acc resL2Acc _ d1s d2 _ hL2S1 hL2Res _ hD1 hD2 _ h =>
    ebind_ h fun _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  rcases decodeOneSrcOp_extract hOne with
    ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, hOp⟩
  rcases decodeDims_pos hDims with ⟨hc0, hh0, _⟩
  rcases vDecodeCommonDims_match_dims hDimsV hDims hTh with ⟨rfl, rfl, rfl, rfl⟩
  rcases vDecodeNeCtrl_ok hNeCtrl with ⟨wNC, wNT, fU, _, fatU, wuU, hfNC, hFU, hCtrlF, hfNT, _, _, hFatU, hCtrlFat, hWuU, hCtrlWu⟩
  rcases vDecodeStdPortCfgs_ok hPorts with
    ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩
  rcases decodeSrcMemPort_extract hSrc with ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  rcases decodeResMemPort_extract hDst with ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  rcases vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1TgtOk (fun hne => (hS1DmaEx hne).2.2.2) with ⟨hS1TgtL2, hS1TgtDma⟩
  rcases vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgtOk (fun hne => (hResDmaEx hne).2.2.2) with ⟨hResTgtL2, hResTgtDma⟩
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => decodeSrcStage_l2_bounds hfB hfR hSS r hr)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      rw [hCtrlF, hCtrlFat, hCtrlWu]
      exact decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfB hfNC hFU hfNT hFatU hWuU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have hD1Cov := (vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma (fun h => (hS1DmaEx h).2.2.1)
    (decodeSrcMemPort_props hSrc).1 hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1).2
  rcases vAppendResDma3D_ok (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma (fun h => (hResDmaEx h).2.2.1)
    (decodeResMemPort_props hDst).1 hc0 hh0 hD2 with ⟨hD12, hD2Cov⟩
  rw [hOp]
  exact pair_l2_dram_footprint_mk (congrArg VerifiedTaskFootprint.l2Accesses hFp)
    (congrArg VerifiedTaskFootprint.dramAccesses hFp) hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
