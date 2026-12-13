module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyPhases
import all Vane.Verify

public section

/-!
# NE Channel Reduce Op-Family Footprint Containment (`verifyNeChannelReduceTaskMulti_footprint`)
-/

namespace Vane.Proofs

open Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp

private theorem ebind {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h

private theorem ebind_ {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a h

private theorem eite_ {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k h

private theorem eite_branch {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r) (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

private theorem ebind4_1 {α1 α2 α3 α4 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {f : α1 → α2 → α3 → α4 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => f a1 a2 a3 a4) = .ok r)
    (k : ∀ a1 a2 a3 a4, m1 = .ok a1 → f a1 a2 a3 a4 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind_ h fun a2 h => ebind_ h fun a3 h => ebind_ h fun a4 hf => k a1 a2 a3 a4 h1 hf

private theorem ebind6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 h => ebind h fun a5 h5 h => ebind h fun a6 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf

private theorem ebind5_2 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {f : α1 → α2 → α3 → α4 → α5 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => f a1 a2 a3 a4 a5) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5, m1 = .ok a1 → m2 a1 = .ok a2 → f a1 a2 a3 a4 a5 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind_ h fun a3 h => ebind_ h fun a4 h => ebind_ h fun a5 hf => k a1 a2 a3 a4 a5 h1 h2 hf

theorem verifyNeChannelReduceTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNeChannelReduceTaskMulti n hpNe hpPe info task = .ok fp)
    (hRed : decodeNeChannelReduceOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyNeChannelReduceTaskMulti at hVer
  refine ebind6 hVer fun _ _ _ _ dims _ _ _ _ _ hDimsV _ h =>
    eite_ h fun h => eite_ h fun h => eite_ h fun h => ebind_ h fun _ h =>
    eite_ h fun h => eite_ h fun h => ebind4_1 h fun neCtrl _ _ _ hNeCtrl h => ?_
  extract_lets -underBinder +onlyGivenNames jpOp at h
  have hOpEx : ∃ usesCmp : Bool, jpOp usesCmp = .ok fp :=
    eite_branch h
      (fun h => ebind_ h fun _ h => eite_ h fun h => ebind_ h fun _ h => eite_ h fun h => ⟨true, h⟩)
      (fun h => eite_branch h
        (fun h => ebind_ h fun _ h => eite_ h fun h => ebind_ h fun _ h => eite_ h fun h => ⟨true, h⟩)
        (fun h => eite_branch h
          (fun h => ebind_ h fun _ h => ebind_ h fun _ h => ebind_ h fun _ h => eite_ h fun h => eite_ h fun h => ⟨false, h⟩)
          (fun h => by cases h)))
  rcases hOpEx with ⟨_, h⟩
  dsimp -zeta only [jpOp] at h
  refine ebind6 h fun ports src1DmaTgt? resDmaTgt? src1L2Acc resL2Acc _ hPorts hS1TgtOk hResTgtOk hL2S1 hL2Res _ h =>
    ebind5_2 h fun d1s d2 _ _ _ hD1 hD2 hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  rcases decodeNeChannelReduceOp_extract hRed with
    ⟨_, cin, h, w, th, kind, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, hOp⟩
  rcases decodeNeChannelReduceDims_pos hDims with ⟨hcin0, hh0, _⟩
  rcases vDecodeCommonDims_ok hDimsV with
    ⟨wWin, winU, wHin, hinU, wCin, _, _, _, _, _, wTH, thU,
      hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, _, _, _, _, _, _, _, _, hfTh, hThU, hdTh⟩
  rcases decodeNeChannelReduceDims_extract hDims with
    ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl⟩
  rcases decodeTh_extract hTh with ⟨wT', thU', hfT', hThU', rfl⟩
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'; rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  have hsSrc := (decodeSrcMemPort_props hSrc).1
  have hsDst := (decodeResMemPort_props hDst).1
  rw [← hdW] at hsSrc hsDst hSrc hDst hDS hOp; rw [← hdH] at hh0 hsSrc hsDst hSrc hDst hSS hOp
  rw [← hdC] at hcin0 hsSrc hSrc hOp; rw [← hdTh] at hSS hDS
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
    (fun wB wR r hfB hfR hr => decodeSrcStage_l2_bounds_align64 hfB hfR hSS r hr)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      rw [hCtrlF, hCtrlFat, hCtrlWu]
      exact decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfB hfNC hFU hfNT hFatU hWuU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds_align64 hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have hD1Cov := (vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma (fun h => (hS1DmaEx h).2.2.1)
    hsSrc hcin0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1).2
  rcases vAppendResDma3D_ok (t := t) (c := 1) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma (fun h => (hResDmaEx h).2.2.1)
    hsDst Nat.zero_lt_one hh0 hD2 with ⟨hD12, hD2Cov⟩
  rw [hOp]
  exact pair_l2_dram_footprint_mk (congrArg VerifiedTaskFootprint.l2Accesses hFp)
    (congrArg VerifiedTaskFootprint.dramAccesses hFp) hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
