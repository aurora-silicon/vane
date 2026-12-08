module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyPhases
import Vane.Proofs.ProofHelpers
import all Vane.Verify

public section

/-!
# PE Op-Family Footprint Containment (`verifyPeTaskMulti_footprint`)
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

private theorem srcDims_eq_of_bcast {bcastWord : UInt32} {pfx : String}
    {c h w c' h' w' : Nat} {bC bH bW : UInt32}
    (hD : srcDims bcastWord pfx c h w = .ok (c', h', w'))
    (hC : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "C") = .ok bC)
    (hH : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "H") = .ok bH)
    (hW : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "W") = .ok bW) :
    c' = (if bC == 1 then 1 else c) ∧
    h' = (if bH == 1 then 1 else h) ∧
    w' = (if bW == 1 then 1 else w) := by
  unfold srcDims at hD
  obtain ⟨fc, fh, fw, hFc, hFh, hFw, hPure⟩ := ProofHelpers.except_bind_3 hD
  rw [hC] at hFc; cases hFc
  rw [hH] at hFh; cases hFh
  rw [hW] at hFw; cases hFw
  cases hPure
  exact ⟨rfl, rfl, rfl⟩

private theorem pe_l2_bcast_guard_skip
    {c1 : Bool} {p2 : Prop} [Decidable p2] {c3 : Bool} {e2 e3 : String}
    {k : Unit → Except String VerifiedTaskFootprint} {fp : VerifiedTaskFootprint}
    (h : (if c1 = true then do
            if p2 then throw e2
            if c3 = true then throw e3
            k ()
          else k ()) = .ok fp) :
    k () = .ok fp := by
  cases c1 with
  | false => exact h
  | true =>
    simp -zeta only [↓reduceIte] at h
    have ⟨_, h⟩ := ex_throw_ite_prop h
    exact (ex_throw_ite h).2

private theorem verifyPeTaskMulti_footprint_twoSrc
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hTwoOp : decodeTwoSrcOp info task.writes = .ok op)
    (hModeTwo : ∃ wPc, task.writes.find? (fun w => w.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peCommonTwoSrcValue) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPeTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7, _⟩, ⟨⟩, ⟨⟩, ⟨⟩, dims, _, _, _, _, hDimsV, hVer⟩ := ProofHelpers.except_bind_5 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  obtain ⟨⟨peMode, k, m⟩, hPeCtrl, hVer⟩ := ex_bind_mf hVer
  have ⟨_, _, _, hVer⟩ := ProofHelpers.except_ite_throw_3 hVer
  obtain ⟨wPc, wPt, kU, hfPc, hPeMode, hfPt, hKU, hKEq⟩ := vDecodePeCtrl_ok hPeCtrl
  obtain ⟨wPc', hfPc', hPM'⟩ := hModeTwo
  rw [hfPc] at hfPc'; cases hfPc'; rw [hPeMode] at hPM'; cases hPM'
  have hTwo : (peCommonTwoSrcValue == peCommonTwoSrcValue) = true := beq_self_eq_true _
  clear hPeCtrl hfPc hPeMode
  -- Decode `src1Cfg`, `src2Cfg?` (twoSource = true), `resCfg`
  obtain ⟨wSrc1Cfg, src1Cfg, hS1CfgW, hS1Cfg, hVer⟩ := ProofHelpers.except_bind_2 hVer
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨m1V, hm1V, hS1IsL2⟩ := vDecodeSrcPortCfg_ok hS1Cfg; clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer
  simp -zeta only [hTwo, ↓reduceIte] at hVer
  obtain ⟨wSrc2Cfg, s2Opt, hS2CfgW, hS2Opt, hVer⟩ := ProofHelpers.except_bind_2 hVer
  have hfS2Cfg := myRequireDecodedWrite_ok hS2CfgW; clear hS2CfgW
  obtain ⟨s2Cfg, hS2Cfg, rfl⟩ : ∃ s2,
      vDecodeSrcPortCfg "src2Cfg" wSrc2Cfg.value (task.taskIndex == 0) hpNe hpPe
        (toString "task " ++ toString task.taskIndex ++ toString " (PE)") = .ok s2 ∧ s2Opt = some s2 := by
    cases hEq : vDecodeSrcPortCfg "src2Cfg" wSrc2Cfg.value (task.taskIndex == 0) hpNe hpPe
        (toString "task " ++ toString task.taskIndex ++ toString " (PE)") with
    | error _ => rw [hEq] at hS2Opt; cases hS2Opt
    | ok s2 => rw [hEq] at hS2Opt; cases hS2Opt; exact ⟨s2, rfl, rfl⟩
  obtain ⟨m2V, hm2V, hS2IsL2⟩ := vDecodeSrcPortCfg_ok hS2Cfg; clear hS2Opt hS2Cfg
  dsimp -zeta only [jpS2Cfg] at hVer; try clear jpS2Cfg
  obtain ⟨wResCfg, ⟨resIsL2, direct⟩, hResCfgW, hResCfg, hVer⟩ := ProofHelpers.except_bind_2 hVer
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := vDecodeResPortCfg_ok hResCfg; clear hResCfg
  -- Decode `hTwoOp`
  obtain ⟨_, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
    hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, rfl⟩ := decodeTwoSrcOp_extract hTwoOp
  have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
  have ⟨hc1c, hh1c, hw1c⟩ := srcDims_cases hD1
  have ⟨hc2c, hh2c, hw2c⟩ := srcDims_cases hD2
  have hc1p : 0 < c1 := hc1c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hc0)
  have hh1p : 0 < h1 := hh1c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hh0)
  have hc2p : 0 < c2 := hc2c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hc0)
  have hh2p : 0 < h2 := hh2c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hh0)
  have ⟨hsSrc1, _⟩ := decodeSrcMemPort_props hSrc1
  have ⟨hsSrc2, _⟩ := decodeSrcMemPort_props hSrc2
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vDecodeCommonDims_match_dims hDimsV hDims hTh
  obtain ⟨wBc, hfBc, rfl⟩ := reg_eq_find hBcast
  clear hDims hTh hBcast hDimsV hc1c hh1c hw1c hc2c hh2c hw2c
  -- Step 5 (broadcast)
  extract_lets -underBinder +onlyGivenNames jpBcast at hVer
  simp -zeta only [hTwo, ↓reduceIte] at hVer
  extract_lets -underBinder +onlyGivenNames bcastWord at hVer
  have hBcastEq : bcastWord = wBc.value := by
    change (match task.writes.find? (fun w => w.byteAddr == regPeBcast) with | some wb => wb.value | none => 0) = wBc.value
    rw [hfBc]
  rw [hBcastEq] at hVer; clear bcastWord hBcastEq hfBc
  obtain ⟨b1W, b1H, b1C, b2W, b2H, b2C, hB1W, hB1H, hB1C, hB2W, hB2H, hB2C, hVer⟩ := ProofHelpers.except_bind_6 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  dsimp -zeta only at hVer
  extract_lets -underBinder +onlyGivenNames c1v h1v w1v c2v h2v w2v jpBc1 at hVer
  have hVerBc1 : jpBc1 () = Except.ok fp := pe_l2_bcast_guard_skip (k := jpBc1) hVer
  clear hVer; dsimp -zeta only [jpBc1] at hVerBc1; clear jpBc1
  extract_lets -underBinder +onlyGivenNames jpBc2 at hVerBc1
  have hVerBc2 : jpBc2 () = Except.ok fp := pe_l2_bcast_guard_skip (k := jpBc2) hVerBc1
  clear hVerBc1; dsimp -zeta only [jpBc2] at hVerBc2; clear jpBc2
  obtain ⟨_, hP, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hP
  dsimp -zeta only [jpBcast, c1v, h1v, w1v, c2v, h2v, w2v] at hVerBc2
  obtain ⟨rfl, rfl, rfl⟩ := srcDims_eq_of_bcast hD1 hB1C hB1H hB1W
  obtain ⟨rfl, rfl, rfl⟩ := srcDims_eq_of_bcast hD2 hB2C hB2H hB2W
  clear hB1C hB1H hB1W hB2C hB2H hB2W
  -- Extract ports
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc1
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgW2', m2', hfC2', hm2', hS2L2Ex, hS2DmaEx⟩ := decodeSrcMemPort_extract hSrc2
  rw [hfS2Cfg] at hfC2'; cases hfC2'; rw [hm2V] at hm2'; cases hm2'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hSrc1 hSrc2 hDst hfS1Cfg hm1V hfS2Cfg hm2V hmResV
  -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?`, `resDmaTarget?`
  obtain ⟨src1DmaTgt?, src2DmaTgt?, resDmaTgt?, hS1Tgt, hS2Tgt, hResTgt, hVer⟩ := ProofHelpers.except_bind_3 hVerBc2; clear hVerBc2
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1Tgt (fun hne => (hS1DmaEx hne).2.2.2)
  have ⟨hS2TgtL2, hS2TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS2IsL2 hS2Tgt (fun hne => (hS2DmaEx hne).2.2.2)
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgt (fun hne => (hResDmaEx hne).2.2.2)
  clear hS1Tgt hS2Tgt hResTgt
  -- Step 7: skip PE arithmetic block
  extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer
  simp -zeta only [hTwo, ↓reduceIte] at hVer
  have hVer5 : jpS7 () = Except.ok fp := by
    cases hOp : peOpW with
    | some _ => simp -zeta only [hOp] at hVer; exact (ProofHelpers.except_ite_throw_2 hVer).2.2
    | none => simp -zeta only [hOp] at hVer; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
  dsimp -zeta only [jpS7] at hVer5; clear hVer; try clear peOpW peBiasW peScaleW peInScaleW jpS7
  -- Step 8: L2 accesses (`src1`, `src2`, `res`)
  obtain ⟨src1L2Acc, src2L2Acc, hL2S1, hL2S2, hVer⟩ := ProofHelpers.except_bind_2 hVer5; clear hVer5
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- [DL] rule
  obtain ⟨resL2Acc, ⟨⟩, hL2Res, _, hVer⟩ := ProofHelpers.except_bind_2 hVer
  -- Step 9..10: DMA accesses (`src1Dma`, `src2Dma`, `resDma`) & tail checks
  obtain ⟨⟨d1, sy1⟩, ⟨d2, sy2⟩, d3, ⟨⟩, ⟨⟩, ⟨⟩, hD1, hD2, hD3, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_6 hVer
  cases hPureFp
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeSrcStage_props hSS1).1
    (fun wB wR r hfB hfR hr => by
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS1.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
  have hL2_2 := vVerifySrcL2Port_mem_cov (hOk := hL2S2) (opT := .s2 t) hS2IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS2L2Ex (fun hne => (hS2DmaEx hne).2.1) (decodeSrcStage_props hSS2).1
    (fun wB wR r hfB hfR hr => by
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS2.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
  have hL2_3 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      rw [hKEq]
      exact decodeResStage_l2_pe_dir_bounds hfResCfg hDirU hfB hfPt hKU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have ⟨_, hD1Cov⟩ := vAppendSrcDma3D_ok false (t := t)
    (c := if b1C == 1 then 1 else dims.cin) (h := if b1H == 1 then 1 else dims.hin) (w := if b1W == 1 then 1 else dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma
    (fun h => (hS1DmaEx h).2.2.1) hsSrc1 hc1p hh1p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1
  have ⟨hD12, hD2Cov⟩ := vAppendSrcDma3D_ok true (t := t)
    (c := if b2C == 1 then 1 else dims.cin) (h := if b2H == 1 then 1 else dims.hin) (w := if b2W == 1 then 1 else dims.win)
    hS2IsL2 (fun h => (hS2L2Ex h).1) hS2TgtL2 hS2TgtDma
    (fun h => (hS2DmaEx h).2.2.1) hsSrc2 hc2p hh2p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD2
  have ⟨hD23, hD3Cov⟩ := vAppendResDma3D_ok (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma
    (fun h => (hResDmaEx h).2.2.1) hsDst hc0 hh0 hD3
  have ha1 : src1L2Acc ∈ ((#[src1L2Acc].push src2L2Acc).push resL2Acc).toList :=
    mem_toList_push_left (mem_toList_push_left (List.Mem.head _))
  have ha2 : src2L2Acc ∈ ((#[src1L2Acc].push src2L2Acc).push resL2Acc).toList :=
    mem_toList_push_left (mem_toList_push_right _ _)
  have ha3 : resL2Acc ∈ ((#[src1L2Acc].push src2L2Acc).push resL2Acc).toList :=
    mem_toList_push_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨ht, hlo, hhi⟩ := hL2_1.1 hEq; exact ⟨src1L2Acc, ha1, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe; exact ⟨a, hD23 _ (hD12 _ ha), hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_1.2 r hr; exact ⟨src1L2Acc, ha1, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨ht, hlo, hhi⟩ := hL2_2.1 hEq; exact ⟨src2L2Acc, ha2, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe; exact ⟨a, hD23 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.2 r hr; exact ⟨src2L2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_3.1 hEq; exact ⟨resL2Acc, ha3, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD3Cov hNe; exact ⟨a, ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_3.2 r hr; exact ⟨resL2Acc, ha3, ht, Or.inr hw, hlo, hhi⟩

private theorem verifyPeTaskMulti_footprint_oneSrc
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known false fFn = .ok op)
    (hModeNotTwo : ∃ wPc peMode, task.writes.find? (fun w => w.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peMode ∧
      (peMode == peCommonTwoSrcValue) = false) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPeTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7, _⟩, ⟨⟩, ⟨⟩, ⟨⟩, dims, _, _, _, _, hDimsV, hVer⟩ := ProofHelpers.except_bind_5 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  obtain ⟨⟨peMode, k, m⟩, hPeCtrl, hVer⟩ := ex_bind_mf hVer
  have ⟨_, _, _, hVer⟩ := ProofHelpers.except_ite_throw_3 hVer
  obtain ⟨wPc, wPt, kU, hfPc, hPeMode, hfPt, hKU, hKEq⟩ := vDecodePeCtrl_ok hPeCtrl
  obtain ⟨wPc', pm', hfPc', hPM', hTwo⟩ := hModeNotTwo
  rw [hfPc] at hfPc'; cases hfPc'; rw [hPeMode] at hPM'; cases hPM'
  clear hPeCtrl hfPc hPeMode
  obtain ⟨wSrc1Cfg, src1Cfg, hS1CfgW, hS1Cfg, hVer⟩ := ProofHelpers.except_bind_2 hVer
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨m1V, hm1V, hS1IsL2⟩ := vDecodeSrcPortCfg_ok hS1Cfg; clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer
  simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
  dsimp -zeta only [jpS2Cfg] at hVer; try clear jpS2Cfg
  obtain ⟨wResCfg, ⟨resIsL2, direct⟩, hResCfgW, hResCfg, hVer⟩ := ProofHelpers.except_bind_2 hVer
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := vDecodeResPortCfg_ok hResCfg; clear hResCfg
  obtain ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeOneSrcOp_extract hOne
  have ⟨hc0, hh0, _⟩ := decodeDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vDecodeCommonDims_match_dims hDimsV hDims hTh
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hTh hSrc hDst hDimsV hfS1Cfg hm1V hmResV
  -- Step 5 (1-source broadcast skip)
  extract_lets -underBinder +onlyGivenNames jpBcast at hVer
  simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer
  extract_lets -underBinder +onlyGivenNames jpBcOpt at hVer
  have hVerBc : jpBcOpt () = Except.ok fp := by
    split at hVer
    · exact (ex_throw_ite hVer).2
    · exact hVer
  clear hVer; dsimp -zeta only [jpBcOpt] at hVerBc; clear jpBcOpt
  obtain ⟨⟨⟩, _, hVerBc⟩ := ex_bind_mf hVerBc
  obtain ⟨_, hP, hVerBc⟩ := ex_bind_mf hVerBc; cases hP
  dsimp -zeta only [jpBcast] at hVerBc; try clear jpBcast
  -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?` (none), `resDmaTarget?`
  obtain ⟨src1DmaTgt?, _, resDmaTgt?, hS1Tgt, hS2P, hResTgt, hVer⟩ := ProofHelpers.except_bind_3 hVerBc; clear hVerBc
  cases hS2P
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1Tgt (fun hne => (hS1DmaEx hne).2.2.2)
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgt (fun hne => (hResDmaEx hne).2.2.2)
  clear hS1Tgt hResTgt
  -- Step 7: skip PE arithmetic block
  extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer
  simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer
  have hVer4 : jpS7 () = Except.ok fp := by
    cases hOp : peOpW with
    | some _ => simp -zeta only [hOp] at hVer; exact (ProofHelpers.except_ite_throw_2 hVer).2.2
    | none => simp -zeta only [hOp] at hVer; exact (ex_throw_ite hVer).2
  dsimp -zeta only [jpS7] at hVer4; clear hVer; try clear peBiasW peScaleW peInScaleW jpS7
  -- Step 8: L2 accesses (`src1`, `res`) & Step 9..10: DMA accesses
  obtain ⟨src1L2Acc, hL2S1, hVer⟩ := ex_bind_mf hVer4; clear hVer4
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- [DL] rule
  obtain ⟨resL2Acc, ⟨⟩, hL2Res, _, hVer⟩ := ProofHelpers.except_bind_2 hVer
  obtain ⟨⟨d1, sy1⟩, ⟨_, _⟩, d2, ⟨⟩, ⟨⟩, ⟨⟩, hD1, hD2P, hD2, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_6 hVer
  cases hD2P; cases hPureFp
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => by
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => by
      rw [hKEq]
      exact decodeResStage_l2_pe_dir_bounds hfResCfg hDirU hfB hfPt hKU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have ⟨_, hD1Cov⟩ := vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma
    (fun h => (hS1DmaEx h).2.2.1) hsSrc hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1
  have ⟨hD12, hD2Cov⟩ := vAppendResDma3D_ok (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma
    (fun h => (hResDmaEx h).2.2.1) hsDst hc0 hh0 hD2
  exact pair_l2_dram_footprint_mk rfl rfl hD12 hL2_1 hL2_2 hD1Cov hD2Cov

theorem verifyPeTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hPe : (do
      let mode ← decodeFieldChecked peCommonLayout (← reg task.writes regPeCommon "peCommon") "mode"
      if mode == peCommonTwoSrcValue then
        decodeTwoSrcOp info task.writes
      else if mode != peCommonOneSrcValue then
        unsupported s!"PE mode {toHex mode.toNat}"
      else
        match task.writes.find? (fun (w : DecodedWrite) => w.byteAddr == regPeOp) with
        | none =>
          let inScale ← chainConst (α := F16Exact) task.writes regPeInScale "peInScale"
          let bias    ← chainConst (α := F16Exact) task.writes regPeBias "peBias"
          let scale   ← chainConst (α := F16Exact) task.writes regPeScale "peScale"
          if inScale.isNone && bias.isNone && scale.isNone then
            .error "PE chain task without a constant"
          decodeOneSrcOp info task.writes chainRegs false (peF16Chain inScale bias scale)
        | some w =>
          if w.value == peOpAbsValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .abs)
          else if w.value == peOpSquareValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .square)
          else unsupported s!"peOp {toHex w.value.toNat}") = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨pcV, peMode, hPcReg, hPeMode, hPe⟩ := ProofHelpers.except_bind_2 hPe
  obtain ⟨wPc, hfPc, rfl⟩ := reg_eq_find hPcReg
  cases hTwo : (peMode == peCommonTwoSrcValue) with
  | true =>
    simp only [hTwo, ↓reduceIte] at hPe
    cases beq_iff_eq.mp hTwo
    exact verifyPeTaskMulti_footprint_twoSrc hVer hPe ⟨wPc, hfPc, hPeMode⟩
  | false =>
    simp only [hTwo, Bool.false_eq_true, ↓reduceIte] at hPe
    have hOneSrc : ∃ known f, decodeOneSrcOp info task.writes known false f = .ok op := by
      split at hPe
      · simp [unsupported] at hPe
      · cases hpo : task.writes.find? (fun w => w.byteAddr == regPeOp) with
        | none =>
          simp only [hpo] at hPe
          obtain ⟨inS, bi, sc, _, _, _, hPe⟩ := ProofHelpers.except_bind_3 hPe
          have ⟨_, hPe⟩ := ex_ite_err hPe
          exact ⟨chainRegs, peF16Chain inS bi sc, hPe⟩
        | some w =>
          simp only [hpo] at hPe
          split at hPe
          · exact ⟨knownRegs, peF16Unary .abs, hPe⟩
          · split at hPe
            · exact ⟨knownRegs, peF16Unary .square, hPe⟩
            · simp [unsupported] at hPe
    obtain ⟨known, fFn, hOne⟩ := hOneSrc
    exact verifyPeTaskMulti_footprint_oneSrc hVer hOne ⟨wPc, peMode, hfPc, hPeMode, hTwo⟩

end Vane.Proofs
