module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

/-!
# NE Channel Reduce Op-Family Footprint Containment (`verifyNeChannelReduceTaskMulti_footprint`)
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
  obtain ⟨⟨vTaskId, ene, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckOmitted
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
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
  have hVerB : jpBatch () = Except.ok fp := by
    split at hVer
    · split at hVer
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
      · exact hVer
    · exact hVer
  dsimp -zeta only [jpBatch] at hVerB; clear hVer; try clear jpBatch
  obtain ⟨winU, hWinU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨hinU, hHinU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wout
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- hout
  obtain ⟨thU, hThU, hVerB⟩ := ex_bind_mf hVerB
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- dims
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- cout != 1
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- wout/hout
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- chanCount
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- chanCount != cin
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- th range
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- targetCfg
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- kind
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- shPref
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- shMin
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- shMax
  obtain ⟨fU, hFU, hVerB⟩ := ex_bind_mf hVerB -- F
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wide3x3
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- kind/wide3x3
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- shifts
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- ocg
  obtain ⟨fatU, hFatU, hVerB⟩ := ex_bind_mf hVerB -- fat
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wu
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- ocg != 3
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- fat/wu
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- stripW
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wNeOp
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wNeScale
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- neScaleVal
  extract_lets -underBinder +onlyGivenNames jpOp at hVerB
  have hOpEx : ∃ usesCmp : Bool, jpOp usesCmp = Except.ok fp := by
    split at hVerB
    · obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wCmp
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      obtain ⟨⟨⟩, _, hVerB⟩ := ex_bind_mf hVerB -- vCheckOmitted
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      obtain ⟨b, hb, hVerB⟩ := ex_bind_mf hVerB; cases hb
      exact ⟨true, hVerB⟩
    · split at hVerB
      · obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wCmp
        have ⟨_, hVerB⟩ := ex_throw_ite hVerB
        obtain ⟨⟨⟩, _, hVerB⟩ := ex_bind_mf hVerB -- vCheckOmitted
        have ⟨_, hVerB⟩ := ex_throw_ite hVerB
        obtain ⟨b, hb, hVerB⟩ := ex_bind_mf hVerB; cases hb
        exact ⟨true, hVerB⟩
      · split at hVerB
        · obtain ⟨⟨⟩, _, hVerB⟩ := ex_bind_mf hVerB -- vCheckOmitted
          obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wEn
          obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- enable
          have ⟨_, hVerB⟩ := ex_throw_ite hVerB
          obtain ⟨b, hb, hVerB⟩ := ex_bind_mf hVerB; cases hb
          exact ⟨false, hVerB⟩
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerB
  obtain ⟨usesCmp, hVerOp⟩ := hOpEx
  dsimp -zeta only [jpOp] at hVerOp; clear hVerB; try clear jpOp
  obtain ⟨wSrc1Cfg, hS1CfgW, hVerOp⟩ := ex_bind_mf hVerOp
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVerOp⟩ := ex_bind_mf hVerOp
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVerOp
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVerOp
      obtain ⟨_, _, hVerOp⟩ := ex_bind_mf hVerOp
      exact (ex_throw_ite hVerOp).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVerOp
      obtain ⟨⟨⟩, _, hVerOp⟩ := ex_bind_mf hVerOp
      exact hVerOp
  dsimp -zeta only [jpS2Cfg] at hVer1; clear hVerOp; try clear jpS2Cfg
  obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  -- Match decoded dims, th, ports
  obtain ⟨wW', winU', wH', hinU', wC',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl⟩ :=
    decodeNeChannelReduceDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hTh hSrc hDst hfWin hWinU hfHin hHinU hfCin hfTh hThU hfS1Cfg hm1V hmResV
  -- Resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1
  obtain ⟨hS1IsL2, hVer1⟩ := ex_ite_infer_cond hVer1 (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ :=
    vResolveDmaTarget32_step (isOut := false) (loAddr := regSrc1BaseLo) (hiAddr := regSrc1BaseHi) (k := jpS1Tgt)
      rfl (fun hne => (hS1DmaEx hne).2.2.2) hVer1 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS1Tgt] at hVer2; clear hVer1; try clear jpS1Tgt
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ :=
    vResolveDmaTarget32_step (isOut := true) (loAddr := regResBaseLo) (hiAddr := regResBaseHi) (k := jpResTgt)
      hResIsL2 (fun hne => (hResDmaEx hne).2.2.2) hVer2 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer3; clear hVer2; try clear jpResTgt
  -- L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer3
  obtain ⟨wSrc1Base, hS1BW, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wSrc1Chs, hS1CW, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wSrc1Row, hS1RW, hVer3⟩ := ex_bind_mf hVer3
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  clear hS1BW hS1CW hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer3
  have hVer3 := (ex_ite_infer_cond hVer3 hS1IsL2).2
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer4⟩ :=
    vL2Src1_step (t := t) (c := wCin.value.toNat) (h := hinU.toNat) (w := winU.toNat)
      (l2RowBytes := wCin.value.toNat * (2 * alignUp winU.toNat 8))
      (stgBytes := alignUp (thU.toNat * wSrc1Row.value.toNat) 64)
      (k := jpL2_1) hfS1B hfS1C hfS1R hS1L2Ex (fun hne => (hS1DmaEx hne).2.1)
      (decodeSrcStage_props hSS).1 (decodeSrcStage_l2_bounds_align64 hfS1B hfS1R hSS) hVer3
  dsimp -zeta only [jpL2_1] at hVer4; clear hVer3; try clear s1L2B l2Accs0 hfS1B hfS1C hfS1R hSS jpL2_1
  obtain ⟨wResBase, hResBW, hVer4⟩ := ex_bind_mf hVer4
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer4
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer5⟩ :=
    vL2Res_step (t := t) (c := 1) (h := hinU.toNat) (w := winU.toNat)
      (directBytes := ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512)
      (nonDirectBytes := fun wResRow => alignUp (thU.toNat * wResRow.value.toNat) 64)
      (k := jpL2_2) hResIsL2 hDirectEq hfResB
      hResL2Ex (fun hne => (hResDmaEx hne).2.1)
      (decodeResStage_props hDS).1
      (decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfResB hfNC hFU hfNT hFatU hDS)
      (decodeResStage_l2_nondir_bounds_align64 hfResCfg hDirU hfResB hDS)
      hVer4
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
  dsimp -zeta only [jpL2_2] at hVer5; clear hVer4; try clear resL2B hfResCfg hDirU hfResB hfNC hFU hfNT hFatU hDS jpL2_2
  obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5 -- vCheckTaskL2Accesses
  -- DRAM accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer5
  obtain ⟨d1, _, _, hD1Cov, hVer6⟩ :=
    vDramSrc1MemPort_step (t := t) (c := wCin.value.toNat) (h := hinU.toNat) (w := winU.toNat) (k := jpD1)
      (fun h => (hS1L2Ex h).1)
      (fun h => hS1TgtL2 (beq_iff_eq.mpr h))
      (fun h => hS1TgtDma (beq_eq_false_iff_ne.mpr h)) hVer5
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx h).2.2.1 hsSrc hcin0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD1] at hVer6; clear hVer5; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer6
  obtain ⟨d2, hD12, hD2Cov, hVer7⟩ :=
    vDramResMemPort5_step (t := t) (c := 1) (h := hinU.toNat) (w := winU.toNat) (k := jpD2)
      hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma hVer6
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx h).2.2.1 hsDst (by omega) hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD2] at hVer7; clear hVer6; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD2
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer7
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer7
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer7
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer7
      · extract_lets -underBinder +onlyGivenNames _a jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
      · exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer7
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      split at hVer7
      · exact ⟨_, hVer7⟩
      · extract_lets -underBinder +onlyGivenNames _a jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer7
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer7
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer7 -- vCheckAllowedRegs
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
