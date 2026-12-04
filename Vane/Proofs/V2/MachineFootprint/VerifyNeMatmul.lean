import Vane.Proofs.V2.MachineFootprint.VerifyCommon

/-!
# NE MatMul Op-Family Footprint Containment (`verifyNeMatmulTaskMulti_footprint`)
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

set_option maxHeartbeats 1600000 in
theorem verifyNeMatmulTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNeMatmulTaskMulti n hpNe hpPe info task = .ok fp)
    (hDec : decodeNeMatmulOp info n t task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨b, m, k, nn, ctrl, kern, src, dst, srcStage?, dstStage?,
    hDims, hCtrl, hKern, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeMatmulOp_extract hDec
  have ⟨hbPos, _, _, _⟩ := decodeNeMatmulDims_pos hDims
  unfold verifyNeMatmulTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7, extProd?⟩, _, hVer⟩ := ex_bind_mf hVer -- vVerifyTaskHeaderMatmul
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoUnmodelledDmaRegs
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- relocPatchOffsets loop
  -- Step 3: dims, convCfg, TH, neCommon, neTile, targetCfg
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, hCoutW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wConvCfg, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeCommon, hNCW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeTile, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfCout := myRequireDecodedWrite_ok hCoutW
  have hfNC := myRequireDecodedWrite_ok hNCW
  obtain ⟨nU, hNU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wW', winU', wC', wCo', hfW', hWin', rfl, hfC', rfl, hfCo', rfl,
    hBnNone, hBnSome⟩ := decodeNeMatmulDims_extract hDims
  rw [hfWin] at hfW'; cases hfW'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfCout] at hfCo'; cases hfCo'
  rw [hNU] at hWin'; cases hWin'
  extract_lets -underBinder +onlyGivenNames thV jpB at hVer
  have hVer1 : jpB b = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regBatchN) with
      | some wB => _ | none => pure 1 >>= jpB) = Except.ok fp at hVer
    cases hbn : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none =>
      rw [hbn] at hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      rw [hBnNone hbn]; exact hVer
    | some wB =>
      rw [hbn] at hVer; dsimp -zeta only at hVer
      obtain ⟨u, hu, hVer⟩ := ex_bind_mf hVer
      obtain ⟨bU, hbU, hbEq⟩ := hBnSome wB hbn
      rw [hu] at hbU; cases hbU
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      rw [hbEq]; exact hVer
  dsimp -zeta only [jpB] at hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- hin/hout
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- n/wout
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- k/m/b
  have ⟨_, hVer1⟩ := ex_throw_ite_prop hVer1 -- m > 16
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- th != 1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- kw
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- kh
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- sx
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- sy
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- pl
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- pt
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- hx
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- vy
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- convCfg
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- targetCfg
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- lo2
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shPref
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMin
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMax
  obtain ⟨fU, hFU, hVer1⟩ := ex_bind_mf hVer1 -- F
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- dynBit
  obtain ⟨wNC', fU', hfNC', hF', hCtrlF⟩ := decodeNeMatmulCtrl_extract hCtrl
  rw [hfNC] at hfNC'; cases hfNC'
  rw [hFU] at hF'; cases hF'
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- lo2
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- dynBit
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- shifts
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- ocg
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- fat
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- ocg/fat/wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- f/logNE
  have ⟨_, hVer1⟩ := ex_throw_ite_prop hVer1 -- 2^f < m
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- stripW
  have ⟨_, hVer1⟩ := ex_throw_ite_prop hVer1 -- shMax < coverMin
  -- Step 4: neCfg, neOp, neScale
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  -- Step 5: kernelStage
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite_prop hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1
  -- Step 6: kernelBaseLo/Hi
  obtain ⟨⟨kSlot, kTgt, kOff, _⟩, hKBp, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨wKLo, wKHi, hfKLo, hfKHi, hKSLo, hKSHi, hKRes, hKOff⟩ := myResolveBasePair_ok hKBp
  obtain ⟨hKernStr, wKLo', wKHi', kSlot', kTgt', hfKLo', hfKHi', hKSLo', hKSHi', hKRes',
    hKBase', hKChunk', hKBsGt', hKBsLe', hKTgtMatch'⟩ := decodeNeMatmulKernPort_extract hKern
  rw [hfKLo] at hfKLo'; cases hfKLo'
  rw [hfKHi] at hfKHi'; cases hfKHi'
  rw [hKSLo] at hKSLo'; cases hKSLo'
  rw [hKRes] at hKRes'; cases hKRes'
  have hKBaseEq : kern.base = kOff := hKBase'.trans hKOff.symm
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- kOff % 64
  dsimp -zeta only at hVer1
  extract_lets -underBinder +onlyGivenNames jpKTgt at hVer1
  have hKTgtStep : ∃ produced kRes kCap kLbl,
      MemTargetRes info (mySurfRes info) kern.target kRes ∧
      jpKTgt (produced, kRes, kCap, kLbl) = Except.ok fp := by
    cases kTgt with
    | surface s =>
      dsimp -zeta only at hVer1
      have ⟨_, hVer1⟩ := ex_throw_ite hVer1
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
      refine ⟨false, _, _, _, ?_, hVer1⟩
      rw [hKTgtMatch']; exact ⟨s, resolveBarTarget_surface_find hKRes, rfl⟩
    | scratch sc =>
      dsimp -zeta only at hVer1
      have ⟨_, hVer1⟩ := ex_throw_ite hVer1
      have ⟨_, hVer1⟩ := ex_throw_ite hVer1
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
      refine ⟨true, _, _, _, ?_, hVer1⟩
      rw [hKTgtMatch']; rfl
    | kernel _ => exact False.elim hKTgtMatch'
    | configZero => exact False.elim hKTgtMatch'
  obtain ⟨produced, kRes, kCap, kLbl, hKMemRes, hVer2⟩ := hKTgtStep
  dsimp -zeta only [jpKTgt] at hVer2
  have ⟨_, hVer2⟩ := ex_throw_ite hVer2 -- produced && extProd?.isNone
  have ⟨_, hVer2⟩ := ex_throw_ite hVer2 -- !produced && extProd?.isSome
  -- Step 7: chunkSize, kBatchSt, kRoundSt, chunk slots, kernel dramAccs
  have ⟨_, hVer2⟩ := ex_throw_ite hVer2 -- chunkSize
  dsimp -zeta only at hVer2
  extract_lets -underBinder +onlyGivenNames jpKBs at hVer2
  have hKBsStep : jpKBs kern.batchStride = Except.ok fp := by
    by_cases hbGt : b > 1
    · simp -zeta only [hbGt, ↓reduceIte] at hVer2
      obtain ⟨wBs, hBsW, hVer2⟩ := ex_bind_mf hVer2
      have hfBs := myRequireDecodedWrite_ok hBsW
      have ⟨_, hVer2⟩ := ex_throw_ite hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      obtain ⟨wBs', hfBs', hBsEq⟩ := hKBsGt' hbGt
      rw [hfBs] at hfBs'; cases hfBs'
      rw [hBsEq]; exact hVer2
    · simp -zeta only [hbGt, ↓reduceIte] at hVer2
      obtain ⟨⟨⟩, _, hVer2⟩ := ex_bind_mf hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      rw [hKBsLe' hbGt, hKChunk']; exact hVer2
  dsimp -zeta only [jpKBs] at hKBsStep
  extract_lets -underBinder +onlyGivenNames jpKRs at hKBsStep
  have hVer2r : jpKRs () = Except.ok fp := by
    by_cases hDyn : wCout.value.toNat * b > 1
    · simp -zeta only [hDyn] at hKBsStep
      obtain ⟨_, _, hKBsStep⟩ := ex_bind_mf hKBsStep
      exact (ex_throw_ite hKBsStep).2
    · simp -zeta only [hDyn] at hKBsStep
      obtain ⟨⟨⟩, _, hKBsStep⟩ := ex_bind_mf hKBsStep
      exact hKBsStep
  dsimp -zeta only [jpKRs] at hVer2r
  extract_lets -underBinder +onlyGivenNames jpKCz at hVer2r
  have hVer2cz : jpKCz () = Except.ok fp := by
    cases produced with
    | true => simpa using hVer2r
    | false =>
      simp -zeta only [Bool.not_false, ↓reduceIte] at hVer2r
      obtain ⟨czTgt, _, hVer2r⟩ := ex_bind_mf hVer2r
      cases czTgt <;> first | exact hVer2r | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer2r
  dsimp -zeta only [jpKCz] at hVer2cz
  obtain ⟨⟨⟩, _, hVer2cz⟩ := ex_bind_mf hVer2cz -- chunk slots loop
  have ⟨_, hVer2cz⟩ := ex_throw_ite hVer2cz -- kEnd > kCap
  dsimp -zeta only at hVer2cz
  extract_lets -underBinder +onlyGivenNames dramAccs0 jpKernD at hVer2cz
  have hDramK : ∃ (d0 : Array VerifiedDramAccess),
      (∀ bi < b, ∀ mi < wCout.value.toNat, ∀ ki < wCin.value.toNat,
        ∃ a ∈ d0.toList, (.s1 t) = dramAccessOp t a ∧
          MemTargetRes info (mySurfRes info) kern.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ kern.offset bi mi ki ∧ kern.offset bi mi ki + 2 ≤ a.hi) ∧
      jpKernD () d0 = Except.ok fp := by
    split at hVer2cz
    · obtain ⟨d0, hLoop, hRest⟩ := ex_bind_mf hVer2cz
      obtain ⟨_, hMemBatch⟩ := forIn_range_push_ok hLoop
      refine ⟨d0, ?_, hRest⟩
      intro bi hbi mi hmi ki hki
      have ⟨hLoB, hHiB⟩ := neMatmulKern_offset_in_batch (bi := bi) hKernStr hmi hki
      refine ⟨_, hMemBatch bi hbi, rfl, hKMemRes, rfl, ?_, ?_⟩
      · dsimp only; rw [← hKBaseEq]; exact hLoB
      · dsimp only; rw [← hKBaseEq]; rw [hKChunk'] at hHiB; exact hHiB
    · rename_i hSplitK
      refine ⟨_, ?_, hVer2cz⟩
      intro bi hbi mi hmi ki hki
      have ⟨hLoE, hHiE⟩ := neMatmulKern_offset_in_extent hKernStr hbi hmi hki
      have hSplitK' : ¬(b > 1 ∧ kern.batchStride > wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64) := by
        intro ⟨h1, h2⟩
        apply hSplitK
        change (decide (b > 1) && decide (kern.batchStride > wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64)) = true
        simp [h1, h2]
      have hExtEq : kern.extent b wCout.value.toNat =
          b * wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64 := by
        unfold NeMatmulKernPort.extent
        rw [hKChunk']
        by_cases hb1 : b > 1
        · have hBsLe : kern.batchStride ≤ wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64 := by
            have : ¬(kern.batchStride > wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64) :=
              fun h2 => hSplitK' ⟨hb1, h2⟩
            omega
          have hBsGe : wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64 ≤ kern.batchStride := by
            rw [← hKChunk']; exact hKernStr.2.2.2.1
          have hBsEq : kern.batchStride = wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64 := by omega
          rw [hBsEq]
          have hStep : (b - 1) * (wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64) +
              wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64 =
              b * (wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64) := by
            cases b with
            | zero => omega
            | succ b' => simp [Nat.succ_mul]
          rw [hStep, Nat.mul_assoc]
        · have hbEq1 : b = 1 := by omega
          rw [hbEq1]; simp
      refine ⟨_, mem_toList_push_right _ _, rfl, hKMemRes, rfl, ?_, ?_⟩
      · dsimp only; rw [← hKBaseEq]; exact hLoE
      · dsimp only; rw [← hKBaseEq]; rw [hExtEq] at hHiE; exact hHiE
  obtain ⟨d0, hDKCov, hVer3⟩ := hDramK
  dsimp -zeta only [jpKernD] at hVer3
  -- Step 8: port configs
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer3⟩ := ex_bind_mf hVer3
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeNeMatmulSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer3
  have hVer3s : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      exact (ex_throw_ite hVer3).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      exact hVer3
  dsimp -zeta only [jpS2Cfg] at hVer3s
  obtain ⟨wResCfg, hResCfgW, hVer3s⟩ := ex_bind_mf hVer3s
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer3s⟩ := ex_bind_mf hVer3s
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  obtain ⟨hDstStr, cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeNeMatmulDstPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Step 9: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames sync0 jpS1Tgt at hVer3s
  obtain ⟨hS1IsL2, hVer3s⟩ := ex_ite_infer_cond hVer3s (b := (m1V == portModeL2)) (by
    obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    rw [hm1V] at hm1; cases hm1
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp only [hFirst, ↓reduceIte] at hS1Cfg
      have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hS1Cfg; exact hNotL2.symm
    | false =>
      simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hm : (m1V == portModeL2) with
      | true =>
        simp only [hm, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl)
  have hS1TgtEx : ∃ s1Tgt,
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.base = off ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpS1Tgt s1Tgt = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer3s
      obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
      obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer3s⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer3s
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer3s⟩ := ex_bind_mf hVer3s
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
        hSLo', hSHi', hResT', hB1, _, _, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
        exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer3s⟩
      | scratch sc =>
        dsimp -zeta only at hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
        exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer3s⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer4⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer4
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer4
  have hResTgtEx : ∃ rTgt,
      (resIsL2 = true → rTgt = none) ∧
      (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.base = off ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpResTgt rTgt = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      simp -zeta only [hRL2, ↓reduceIte] at hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨_, hP, hVer4⟩ := ex_bind_mf hVer4; cases hP
      exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer4⟩
    | false =>
      simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer4
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
        hSLo', hSHi', hResT', hBR, _, _, hTgtMatch⟩ := hResDmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        obtain ⟨_, hP, hVer4⟩ := ex_bind_mf hVer4; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
          hVer4⟩
      | scratch sc =>
        dsimp -zeta only at hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        obtain ⟨_, hP, hVer4⟩ := ex_bind_mf hVer4; cases hP
        exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
          hVer4⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer5⟩ := hResTgtEx
  dsimp -zeta only [jpResTgt] at hVer5
  -- Step 10: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
  obtain ⟨wSrc1Base, hS1BW, hVer5⟩ := ex_bind_mf hVer5
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer5
  have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.base ∧
          src.base + src.extent b wCin.value.toNat nU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_1 () l2_1 = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer5
      extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hVer5
      have hVer5a : jpChs () = Except.ok fp := by
        split at hVer5
        · exact (ex_throw_ite hVer5).2
        · exact (ex_throw_ite_prop hVer5).2
      dsimp -zeta only [jpChs] at hVer5a
      extract_lets -underBinder +onlyGivenNames jpRow at hVer5a
      have hVer5b : jpRow () = Except.ok fp := by
        split at hVer5a
        · exact (ex_throw_ite hVer5a).2
        · exact hVer5a
      dsimp -zeta only [jpRow] at hVer5b
      obtain ⟨⟨⟩, _, hVer5b⟩ := ex_bind_mf hVer5b -- vCheckOmitted regSrc1RowBytesA
      extract_lets -underBinder +onlyGivenNames jpRB at hVer5b
      have hVer5c : jpRB () = Except.ok fp := by
        by_cases hb1 : b > 1
        · simp -zeta only [hb1, ↓reduceIte] at hVer5b
          obtain ⟨_, _, hVer5b⟩ := ex_bind_mf hVer5b
          exact (ex_throw_ite hVer5b).2
        · simp -zeta only [hb1, ↓reduceIte] at hVer5b
          obtain ⟨⟨⟩, _, hVer5b⟩ := ex_bind_mf hVer5b
          exact hVer5b
      dsimp -zeta only [jpRB] at hVer5c
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'
      refine ⟨_, ?_, ?_, hVer5c⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [NeMatmulSrcPort.extent, hIsL2, hB]; exact Nat.le_refl _
      · intro r hr
        have hNone := (decodeNeMatmulSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wSrc1Row, hS1RW, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨_, ?_, ?_, hVer5⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ :=
          decodeNeMatmulSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi, hLo]; simp [s1L2B]
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer6⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer6
  obtain ⟨wResBase, hResBW, hVer6⟩ := ex_bind_mf hVer6
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer6
  have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.base ∧
          dst.base + dst.extent b wCout.value.toNat nU.toNat ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_2 () l2_2 = Except.ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer6
      extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hVer6
      have hVer6a : jpChs () = Except.ok fp := by
        split at hVer6
        · exact (ex_throw_ite hVer6).2
        · exact (ex_throw_ite_prop hVer6).2
      dsimp -zeta only [jpChs] at hVer6a
      extract_lets -underBinder +onlyGivenNames jpRow at hVer6a
      have hVer6b : jpRow () = Except.ok fp := by
        split at hVer6a
        · exact (ex_throw_ite hVer6a).2
        · exact hVer6a
      dsimp -zeta only [jpRow] at hVer6b
      obtain ⟨⟨⟩, _, hVer6b⟩ := ex_bind_mf hVer6b -- vCheckOmitted regResRowBytesA
      extract_lets -underBinder +onlyGivenNames jpRB at hVer6b
      have hVer6c : jpRB () = Except.ok fp := by
        by_cases hb1 : b > 1
        · simp -zeta only [hb1, ↓reduceIte] at hVer6b
          obtain ⟨_, _, hVer6b⟩ := ex_bind_mf hVer6b
          exact (ex_throw_ite hVer6b).2
        · simp -zeta only [hb1, ↓reduceIte] at hVer6b
          obtain ⟨⟨⟩, _, hVer6b⟩ := ex_bind_mf hVer6b
          exact hVer6b
      dsimp -zeta only [jpRB] at hVer6c
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6c⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [NeMatmulDstPort.extent, hIsL2, hB]; exact Nat.le_refl _
      · intro r hr
        have hNone := (decodeNeMatmulDstStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer6
        obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeNeMatmulDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          have hHi := hD1 hDir1
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi, hLo, hCtrlF]; simp [resL2B]
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨wResRow, hRRW, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        have hfRR := myRequireDecodedWrite_ok hRRW
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
            decodeNeMatmulDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi, hLo]; simp [resL2B]
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer7
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vCheckTaskL2Accesses
  -- Step 11: DMA accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames rowBN jpD1 at hVer7
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (∀ x ∈ d0.toList, x ∈ d1.toList) ∧
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧
          MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.base ∧
          src.base + src.extent b wCin.value.toNat nU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer7
      exact ⟨d0, sync0, fun _ hx => hx, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer7⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
      rw [hSome] at hVer7; dsimp -zeta only at hVer7
      obtain ⟨⟨_, _⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vDecodeSrcDep
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7 -- regSrc1Fmt
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7 -- off % 64
      dsimp -zeta only at hVer7
      extract_lets -underBinder +onlyGivenNames jpS1R at hVer7
      have hVer7r : jpS1R () = Except.ok fp := by
        split at hVer7
        · exact (ex_throw_ite hVer7).2
        · exact hVer7
      dsimp -zeta only [jpS1R] at hVer7r
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlMatch, hNMatch, _⟩ := hS1DmaEx hMode
      extract_lets -underBinder +onlyGivenNames jpS1Pl at hVer7r
      have hVer7p : jpS1Pl src.kStride = Except.ok fp := by
        change (match task.writes.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
          | some _ => _ | none => _) = Except.ok fp at hVer7r
        cases hP : task.writes.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
        | some wp =>
          rw [hP] at hVer7r hPlMatch; dsimp -zeta only at hVer7r
          have ⟨_, hVer7r⟩ := ex_throw_ite hVer7r
          obtain ⟨_, hP', hVer7r⟩ := ex_bind_mf hVer7r; cases hP'
          rw [hPlMatch]; exact hVer7r
        | none =>
          rw [hP] at hVer7r hPlMatch; dsimp -zeta only at hVer7r
          have ⟨_, hVer7r⟩ := ex_throw_ite_prop hVer7r
          obtain ⟨_, hP', hVer7r⟩ := ex_bind_mf hVer7r; cases hP'
          rw [hPlMatch]; exact hVer7r
      dsimp -zeta only [jpS1Pl] at hVer7p
      extract_lets -underBinder +onlyGivenNames jpS1N at hVer7p
      have hVer7n : jpS1N src.nStride = Except.ok fp := by
        change (match task.writes.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
          | some _ => _ | none => _) = Except.ok fp at hVer7p
        cases hN : task.writes.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
        | some wn =>
          rw [hN] at hVer7p hNMatch; dsimp -zeta only at hVer7p
          have ⟨_, hVer7p⟩ := ex_throw_ite hVer7p
          obtain ⟨_, hP', hVer7p⟩ := ex_bind_mf hVer7p; cases hP'
          rw [hNMatch]; exact hVer7p
        | none =>
          rw [hN] at hVer7p hNMatch; dsimp -zeta only at hVer7p
          have ⟨_, hVer7p⟩ := ex_throw_ite_prop hVer7p
          obtain ⟨_, hP', hVer7p⟩ := ex_bind_mf hVer7p; cases hP'
          rw [hNMatch]; exact hVer7p
      dsimp -zeta only [jpS1N] at hVer7n
      have ⟨_, hVer7n⟩ := ex_throw_ite_prop hVer7n -- off + inExt > cap
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer7n
        refine ⟨_, _, fun _ hx => mem_toList_push_left hx, ?_, hVer7n⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1, NeMatmulSrcPort.extent, hIsL2]; exact Nat.le_refl _
      | scratch sc =>
        dsimp -zeta only at hVer7n
        refine ⟨_, _, fun _ hx => mem_toList_push_left hx, ?_, hVer7n⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1, NeMatmulSrcPort.extent, hIsL2]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD01, hD1Cov, hVer8⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer8
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer8
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 → ∀ i, neMatmulDstTouchesCell dst b wCout.value.toNat nU.toNat i →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧
          MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ 2 * i ∧ 2 * i + 2 ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2; rw [hNone] at hVer8
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer8⟩
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      rw [hSome] at hVer8; dsimp -zeta only at hVer8
      obtain ⟨czTgt, _, hVer8⟩ := ex_bind_mf hVer8
      extract_lets -underBinder +onlyGivenNames jpCz at hVer8
      have hVer8cz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer8 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer8
      dsimp -zeta only [jpCz] at hVer8cz
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8cz -- regResDep
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8 -- regResFmt
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8 -- off % 64
      dsimp -zeta only at hVer8
      extract_lets -underBinder +onlyGivenNames jpRR at hVer8
      have hVer8r : jpRR () = Except.ok fp := by
        split at hVer8
        · exact (ex_throw_ite hVer8).2
        · exact hVer8
      dsimp -zeta only [jpRR] at hVer8r
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlMatch, hNMatch, _⟩ :=
        hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))
      extract_lets -underBinder +onlyGivenNames jpRPl at hVer8r
      have hVer8p : jpRPl dst.mStride = Except.ok fp := by
        change (match task.writes.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
          | some _ => _ | none => _) = Except.ok fp at hVer8r
        cases hP : task.writes.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
        | some wp =>
          rw [hP] at hVer8r hPlMatch; dsimp -zeta only at hVer8r
          have ⟨_, hVer8r⟩ := ex_throw_ite hVer8r
          obtain ⟨_, hP', hVer8r⟩ := ex_bind_mf hVer8r; cases hP'
          rw [hPlMatch]; exact hVer8r
        | none =>
          rw [hP] at hVer8r hPlMatch; dsimp -zeta only at hVer8r
          have ⟨_, hVer8r⟩ := ex_throw_ite_prop hVer8r
          obtain ⟨_, hP', hVer8r⟩ := ex_bind_mf hVer8r; cases hP'
          rw [hPlMatch]; exact hVer8r
      dsimp -zeta only [jpRPl] at hVer8p
      extract_lets -underBinder +onlyGivenNames jpRN at hVer8p
      have hVer8n : jpRN dst.nStride = Except.ok fp := by
        change (match task.writes.find? (fun x => x.byteAddr == regResDmaNStride) with
          | some _ => _ | none => _) = Except.ok fp at hVer8p
        cases hN : task.writes.find? (fun x => x.byteAddr == regResDmaNStride) with
        | some wn =>
          rw [hN] at hVer8p hNMatch; dsimp -zeta only at hVer8p
          have ⟨_, hVer8p⟩ := ex_throw_ite hVer8p
          obtain ⟨_, hP', hVer8p⟩ := ex_bind_mf hVer8p; cases hP'
          rw [hNMatch]; exact hVer8p
        | none =>
          rw [hN] at hVer8p hNMatch; dsimp -zeta only at hVer8p
          have ⟨_, hVer8p⟩ := ex_throw_ite_prop hVer8p
          obtain ⟨_, hP', hVer8p⟩ := ex_bind_mf hVer8p; cases hP'
          rw [hNMatch]; exact hVer8p
      dsimp -zeta only [jpRN] at hVer8n
      have ⟨_, hVer8n⟩ := ex_throw_ite_prop hVer8n -- off + outExt > cap
      have hOutExtEq :
          (if b > 1 then (b - 1) * dst.nStride else 0) + (wCout.value.toNat - 1) * dst.mStride + rowBN =
          dst.extent b wCout.value.toNat nU.toNat := by
        unfold NeMatmulDstPort.extent
        simp only [hIsL2, Bool.false_eq_true, ↓reduceIte]
        by_cases hb1 : b > 1
        · simp only [hb1, ↓reduceIte]; rfl
        · have hb0 : b - 1 = 0 := by omega
          simp only [hb1, ↓reduceIte, hb0, Nat.zero_mul, Nat.zero_add]; rfl
      have hResIdMatch : ∀ (r : BarResource),
          (∀ s, tgt = .surface s → r = mySurfRes info s) →
          (∀ sc, tgt = .scratch sc → r = .scratch) →
          MemTargetRes info (mySurfRes info) dst.target r := by
        intro r hs hsc
        cases tgt with
        | surface s => rw [hTgtMatch, hs s rfl]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩
        | scratch sc => rw [hTgtMatch, hsc sc rfl]; rfl
        | kernel _ => exact False.elim hTgtMatch
        | configZero => exact False.elim hTgtMatch
      dsimp -zeta only at hVer8n
      split at hVer8n
      · rename_i hSplitR
        obtain ⟨d2, hLoop, hRest⟩ := ex_bind_mf hVer8n
        obtain ⟨hD12, hMemBatch⟩ := forIn_range_push_ok hLoop
        have hPlEq : dst.mStride = alignUp (2 * nU.toNat) 64 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hSplitR
          exact hSplitR.1.2
        refine ⟨d2, hD12, ?_, hRest⟩
        intro _ i hTouch
        have ⟨hbiLt, hLoB, hHiB⟩ := neMatmulDst_touches_in_batch hDstStr hIsL2 hPlEq hTouch
        refine ⟨_, hMemBatch ((2 * i - dst.base) / dst.nStride) hbiLt, rfl,
          hResIdMatch _ (fun s hs => by subst hs; rfl) (fun sc hsc => by subst hsc; rfl), rfl, ?_, ?_⟩
        · dsimp only; rw [← hBR]; exact hLoB
        · dsimp only; rw [← hBR]; exact hHiB
      · extract_lets -underBinder +onlyGivenNames outCov at hVer8n
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer8n⟩
        intro _ i hTouch
        have ⟨hLoE, hHiE⟩ := neMatmulDst_touches_in_extent hDstStr hTouch
        refine ⟨_, mem_toList_push_right _ _, rfl,
          hResIdMatch _ (fun s hs => by subst hs; rfl) (fun sc hsc => by subst hsc; rfl), rfl, ?_, ?_⟩
        · dsimp only; rw [← hBR]; exact hLoE
        · dsimp only; rw [← hBR, hOutExtEq]; exact hHiE
  obtain ⟨d2, hD12, hD2Cov, hVer9⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer9
  -- Pairwise scratch overlap check loop + output stage + register allowlist + BAR allowlist
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- pairwise scratch check loop
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer9
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer9
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer9
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer9
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      split at hVer9
      · split at hVer9 <;> exact ⟨_, hVer9⟩
      · exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer9
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by
      split at hVer9
      · split at hVer9 <;> exact ⟨_, hVer9⟩
      · split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer9
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer9
    obtain ⟨_, _, hVer9⟩ := ex_bind_mf hVer9 -- for s in [:16] do allowed := ...
    obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vCheckAllowedRegs
    extract_lets -underBinder +onlyGivenNames barAl0 jpBAl1 at hVer9
    have hBAl1 : ∃ a, jpBAl1 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hBAl1; dsimp -zeta only [jpBAl1] at hVer9
    extract_lets -underBinder +onlyGivenNames jpBAl2 at hVer9
    have hBAl2 : ∃ a, jpBAl2 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hBAl2; dsimp -zeta only [jpBAl2] at hVer9
    extract_lets -underBinder +onlyGivenNames jpBAl3 at hVer9
    have hBAl3 : ∃ a, jpBAl3 () a = Except.ok fp := by
      split at hVer9
      · obtain ⟨_, _, hVer9⟩ := ex_bind_mf hVer9; exact ⟨_, hVer9⟩
      · exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hBAl3; dsimp -zeta only [jpBAl3] at hVer9
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer9 -- for w in task.writes do ...
    simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
    subst hPureFp; exact ⟨rfl, rfl⟩
  rcases hFpEq with ⟨hFpL2, hFpD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bi hbi mi hmi ki hki
    obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hDKCov bi hbi mi hmi ki hki
    exact ⟨a, hFpD ▸ hD12 _ (hD01 _ ha), hop, hres, hw, hlo, hhi⟩
  · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe
    exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe i hTouch; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe i hTouch
    exact ⟨a, hFpD ▸ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs.V2
