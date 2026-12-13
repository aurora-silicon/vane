module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyConvPool
import Vane.Proofs.MachineFootprint.VerifyPhases
import all Vane.Verify

public section

/-!
# PE Pool Op-Family Footprint Containment (`verifyPePoolTaskMulti_footprint`)
-/

namespace Vane.Proofs

open Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp

private theorem pePool_op_ok {α : Type} {c1 c2 : Bool} {cmpW? : Option DecodedWrite}
    {cMax : DecodedWrite → Bool} {e1 e3 : String} {eMax eAvg : DecodedWrite → String}
    {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c1 = true then
            match cmpW? with
            | some wc => if cMax wc = true then throw (eMax wc) >>= f else f ()
            | _ => throw e1 >>= f
          else if c2 = true then
            match cmpW? with | some wc => throw (eAvg wc) >>= f | _ => f ()
          else throw e3 >>= f) = .ok r)
    (k : f () = .ok r → P) : P := by
  cases c1 with
  | true => cases cmpW? with | none => cases h | some _ => exact ex_cps_ite_ h k
  | false => cases c2 with | false => cases h | true => cases cmpW? with | none => exact k h | some _ => cases h

theorem verifyPePoolTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPePoolTaskMulti n hpNe hpPe info task = .ok fp)
    (hPool : decodePePoolOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPePoolTaskMulti at hVer
  refine ex_cps_bind_ hVer fun _ h => ex_cps_bind_ h fun _ h => ex_cps_bind_ h fun _ h =>
    ex_cps_bind_ h fun _ h => ex_cps_bind h fun dims hDimsV h => ex_cps_ite_ h fun h =>
    ex_cps_bind h fun peCtrl hPeCtrl h => ex_cps_bind h fun cfg hCfgV h =>
    ex_cps_ite_ h fun h => ex_cps_ite_ h fun h => ex_cps_ite_ h fun h => pePool_op_ok h fun h =>
    ex_cps_bind6 h fun ports src1DmaTgt? _ _ resDmaTgt? src1L2Acc hPorts hS1TgtOk hGeomH hGeomW hResTgtOk hL2S1 h =>
    ex_cps_bind6 h fun resL2Acc _ d1s d2 _ _ hL2Res _ hD1 hD2 _ _ h => ex_cps_bind_ h fun _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  rcases decodePePoolOp_extract hPool with
    ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind,
      src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, hOp⟩
  rcases decodePePoolDims_pos hDims with ⟨hcin0, hhin0, _, hcout0, hhout0, _, _⟩
  rcases vDecodeCommonDims_match_poolDims hDimsV hDims hTh with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases vVerifyPoolConvCfg_match hCfgV hCfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases vDecodePeCtrl_ok hPeCtrl with ⟨_, wPT, kU, _, _, hfPT, hKU, hKEq⟩
  rcases pool_fullDims_le hGeomH hGeomW with ⟨hHinLe, hWinLe⟩
  rw [hOp]
  exact std_pair_footprint_mk hPorts hSrc hDst hDS hS1TgtOk hResTgtOk hL2S1 hL2Res hD1 hD2
    (congrArg VerifiedTaskFootprint.l2Accesses hFp) (congrArg VerifiedTaskFootprint.dramAccesses hFp)
    hcin0 hhin0 hcout0 hhout0 hHinLe hWinLe (decodePoolSrcStage_props hSS).1
    (fun _ _ r hfB hfR hr => decodePoolSrcStage_l2_bounds hfB hfR hSS r hr)
    (fun _ _ _ hfResCfg hDirU hfB hDir1 r hr => hKEq ▸ decodeResStage_l2_pe_dir_bounds hfResCfg hDirU hfB hfPT hKU hDS hDir1 r hr)

end Vane.Proofs
