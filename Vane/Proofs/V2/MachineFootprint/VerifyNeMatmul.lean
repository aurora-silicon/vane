module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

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

private theorem neMatmul_kTgt_step
    {info : HwxInfo} {kSlot : UInt8} {kTgt : BarTarget} {kern : NeMatmulKernPort}
    {fp : VerifiedTaskFootprint}
    {sC1 : ValidatedSurface → Bool} {sE1 : ValidatedSurface → String}
    {surfRes : ValidatedSurface → BarResource} {surfCap : ValidatedSurface → Nat} {surfLbl : ValidatedSurface → String}
    {scC1 scC2 : Bool} {scE1 scE2 scLbl kE zE : String}
    {k : Bool × BarResource × Nat × String → Except String VerifiedTaskFootprint}
    (hKTgtMatch : match kTgt with
      | .surface s => kern.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => kern.target = .scratch sc.size.toNat
      | _ => False)
    (hKRes : resolveBarTarget info kSlot = .ok kTgt)
    (hVer :
      (match kTgt with
       | .surface s => do
         if sC1 s then throw (sE1 s)
         let r ← (pure (false, surfRes s, surfCap s, surfLbl s) : Except String (Bool × BarResource × Nat × String))
         k r
       | .scratch sc => do
         if scC1 then throw scE1
         if scC2 then throw scE2
         let r ← (pure (true, BarResource.scratch, sc.size.toNat, scLbl) : Except String (Bool × BarResource × Nat × String))
         k r
       | .kernel _ => do
         let r ← (throw kE : Except String (Bool × BarResource × Nat × String))
         k r
       | .configZero => do
         let r ← (throw zE : Except String (Bool × BarResource × Nat × String))
         k r) = .ok fp)
    (hSurfRes : ∀ s, surfRes s = mySurfRes info s := by intro _; rfl) :
    ∃ produced kRes kCap kLbl,
      MemTargetRes info (mySurfRes info) kern.target kRes ∧
      k (produced, kRes, kCap, kLbl) = .ok fp := by
  cases kTgt with
  | surface s =>
    dsimp -zeta only at hVer
    have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
    simp only [pure, Except.pure, bind, Except.bind] at hVer
    refine ⟨false, surfRes s, surfCap s, surfLbl s, ?_, hVer⟩
    rw [hKTgtMatch, hSurfRes s]; exact ⟨s, resolveBarTarget_surface_find hKRes, rfl⟩
  | scratch sc =>
    dsimp -zeta only at hVer
    have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
    have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
    simp only [pure, Except.pure, bind, Except.bind] at hVer
    refine ⟨true, .scratch, sc.size.toNat, scLbl, ?_, hVer⟩
    rw [hKTgtMatch]; rfl
  | kernel _ => exact False.elim hKTgtMatch
  | configZero => exact False.elim hKTgtMatch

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
  obtain ⟨⟨taskId, _, h7, extProd?⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, hVer⟩ := ex_bind_4 hVer
  -- Step 3: dims, convCfg, TH, neCommon, neTile, targetCfg
  obtain ⟨wWin, wHin, wCin, wWout, wHout, hWinW, _, hCinW, _, _, hVer_⟩ := ex_bind_5 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨wCout, wConvCfg, wTH, wNeCommon, wNeTile, wTargetCfg, hCoutW, _, _, hNCW, _, _, hVer_⟩ := ex_bind_6 hVer; clear hVer; revert hVer_; intro hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfCout := myRequireDecodedWrite_ok hCoutW
  have hfNC := myRequireDecodedWrite_ok hNCW
  clear hWinW hCinW hCoutW hNCW
  obtain ⟨nU, _, _, _, _, hNU, _, _, _, _, hVer_⟩ := ex_bind_5 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨wW', winU', wC', wCo', hfW', hWin', rfl, hfC', rfl, hfCo', rfl,
    hBnNone, hBnSome⟩ := decodeNeMatmulDims_extract hDims
  rw [hfWin] at hfW'; cases hfW'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfCout] at hfCo'; cases hfCo'
  rw [hNU] at hWin'; cases hWin'
  clear hDims hfWin hfCin hfCout hNU
  extract_lets -underBinder +onlyGivenNames thV jpB at hVer
  have hVer1 : jpB b = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regBatchN) with
      | some wB => _ | none => pure 1 >>= jpB) = Except.ok fp at hVer
    cases hbn : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none =>
      rw [hbn] at hVer
      obtain ⟨_, hP, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer; cases hP
      rw [hBnNone hbn]; exact hVer
    | some wB =>
      rw [hbn] at hVer; dsimp -zeta only at hVer
      obtain ⟨u, hu, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
      obtain ⟨bU, hbU, hbEq⟩ := hBnSome wB hbn
      rw [hu] at hbU; cases hbU
      obtain ⟨_, hP, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer; cases hP
      rw [hbEq]; exact hVer
  dsimp -zeta only [jpB] at hVer1; clear hVer hBnNone hBnSome; try clear jpB
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite_prop hVer1).2; clear hVer1; revert hVer1_; intro hVer1 -- m > 16
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1 -- th != 1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hVer1_⟩ := ex_bind_5 hVer1; clear hVer1; revert hVer1_; intro hVer1
  obtain ⟨_, _, _, _, _, _, hVer1_⟩ := ex_bind_3 hVer1; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  obtain ⟨_, _, _, _, fU, _, _, _, _, _, hFU, _, hVer1_⟩ := ex_bind_6 hVer1; clear hVer1; revert hVer1_; intro hVer1
  obtain ⟨wNC', fU', hfNC', hF', hCtrlF⟩ := decodeNeMatmulCtrl_extract hCtrl
  rw [hfNC] at hfNC'; cases hfNC'
  rw [hFU] at hF'; cases hF'
  clear hCtrl hfNC hFU
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  obtain ⟨_, _, _, _, _, _, hVer1_⟩ := ex_bind_3 hVer1; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite_prop hVer1).2; clear hVer1; revert hVer1_; intro hVer1 -- 2^f < m
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1 -- stripW
  have hVer1_ := (ex_throw_ite_prop hVer1).2; clear hVer1; revert hVer1_; intro hVer1 -- shMax < coverMin
  -- Step 4: neCfg, neOp, neScale
  obtain ⟨_, _, _, _, hVer1_⟩ := ex_bind_2 hVer1; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  obtain ⟨_, _, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  obtain ⟨_, _, _, _, hVer1_⟩ := ex_bind_2 hVer1; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  -- Step 5: kernelStage
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hVer1_⟩ := ex_bind_6 hVer1; clear hVer1; revert hVer1_; intro hVer1
  obtain ⟨_, _, hVer1_⟩ := ex_bind_mf hVer1; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite_prop hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1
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
  clear hKern hKBp hfKLo hfKHi hKSLo hKSHi hKOff hKBase'
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1 -- kOff % 64
  dsimp -zeta only at hVer1
  extract_lets -underBinder +onlyGivenNames jpKTgt at hVer1
  obtain ⟨produced, kRes, kCap, kLbl, hKMemRes, hVer2⟩ :=
    neMatmul_kTgt_step (kern := kern) (k := jpKTgt) hKTgtMatch' hKRes hVer1
  dsimp -zeta only [jpKTgt] at hVer2; clear hVer1; try clear hKRes hKTgtMatch' jpKTgt
  have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2 -- produced && extProd?.isNone
  have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2 -- !produced && extProd?.isSome
  -- Step 7: chunkSize, kBatchSt, kRoundSt, chunk slots, kernel dramAccs
  have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2 -- chunkSize
  dsimp -zeta only at hVer2
  extract_lets -underBinder +onlyGivenNames jpKBs at hVer2
  have hKBsStep : jpKBs kern.batchStride = Except.ok fp := by
    by_cases hbGt : b > 1
    · simp -zeta only [hbGt, ↓reduceIte] at hVer2
      obtain ⟨wBs, hBsW, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2
      have hfBs := myRequireDecodedWrite_ok hBsW
      have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2
      obtain ⟨_, hP, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2; cases hP
      obtain ⟨wBs', hfBs', hBsEq⟩ := hKBsGt' hbGt
      rw [hfBs] at hfBs'; cases hfBs'
      rw [hBsEq]; exact hVer2
    · simp -zeta only [hbGt, ↓reduceIte] at hVer2
      obtain ⟨_, _, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2
      obtain ⟨_, hP, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2; cases hP
      rw [hKBsLe' hbGt, hKChunk']; exact hVer2
  dsimp -zeta only [jpKBs] at hKBsStep; clear hVer2; try clear hKBsGt' hKBsLe' jpKBs
  extract_lets -underBinder +onlyGivenNames jpKRs at hKBsStep
  have hVer2r : jpKRs () = Except.ok fp := by
    by_cases hDyn : wCout.value.toNat * b > 1
    · simp -zeta only [hDyn] at hKBsStep
      obtain ⟨_, _, hKBsStep_⟩ := ex_bind_mf hKBsStep; clear hKBsStep; revert hKBsStep_; intro hKBsStep
      exact (ex_throw_ite hKBsStep).2
    · simp -zeta only [hDyn] at hKBsStep
      obtain ⟨_, _, hKBsStep_⟩ := ex_bind_mf hKBsStep; clear hKBsStep; revert hKBsStep_; intro hKBsStep
      exact hKBsStep
  dsimp -zeta only [jpKRs] at hVer2r; clear jpKRs hKBsStep
  extract_lets -underBinder +onlyGivenNames jpKCz at hVer2r
  have hVer2cz : jpKCz () = Except.ok fp := by
    cases produced with
    | true =>
      simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer2r
      exact hVer2r
    | false =>
      simp -zeta only [Bool.not_false, ↓reduceIte] at hVer2r
      obtain ⟨czTgt, _, hVer2r_⟩ := ex_bind_mf hVer2r; clear hVer2r; revert hVer2r_; intro hVer2r
      cases czTgt <;> first | exact hVer2r | cases hVer2r
  dsimp -zeta only [jpKCz] at hVer2cz; clear hVer2r; try clear jpKCz
  obtain ⟨_, _, hVer2cz_⟩ := ex_bind_mf hVer2cz; clear hVer2cz; revert hVer2cz_; intro hVer2cz -- chunk slots loop
  have hVer2cz_ := (ex_throw_ite hVer2cz).2; clear hVer2cz; revert hVer2cz_; intro hVer2cz -- kEnd > kCap
  dsimp -zeta only at hVer2cz
  extract_lets -underBinder +onlyGivenNames dramAccs0 jpKernD at hVer2cz
  have hStepDK :
      ∃ (d0 : Array VerifiedDramAccess),
        (∀ bi < b, ∀ mi < wCout.value.toNat, ∀ ki < wCin.value.toNat,
          ∃ a ∈ d0.toList, (.s1 t) = dramAccessOp t a ∧
            MemTargetRes info (mySurfRes info) kern.target a.resource ∧
            a.isWrite = false ∧ a.lo ≤ kern.offset bi mi ki ∧ kern.offset bi mi ki + 2 ≤ a.hi) ∧
        jpKernD () d0 = .ok fp := by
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
      have hExtEq : kern.extent b wCout.value.toNat = b * wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64 := by
        unfold NeMatmulKernPort.extent
        rw [hKChunk']
        by_cases hb1 : b > 1
        · have hBsLe : kern.batchStride ≤ wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64 := by
            have : ¬(kern.batchStride > wCout.value.toNat * alignUp (2 * wCin.value.toNat) 64) := fun h2 => hSplitK' ⟨hb1, h2⟩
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
  obtain ⟨d0, hDKCov, hVer3⟩ := hStepDK
  dsimp -zeta only [jpKernD] at hVer3; clear hVer2cz; try clear dramAccs0 hKMemRes hKBaseEq hKChunk' hKernStr jpKernD
  -- Step 8: port configs
  obtain ⟨wSrc1Cfg, src1Cfg, hS1CfgW, hS1Cfg, hVer3_⟩ := ex_bind_2 hVer3; clear hVer3; revert hVer3_; intro hVer3
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeNeMatmulSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  clear hSrc hfS1Cfg hm1V
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer3
  have hVer3s : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer3
      obtain ⟨_, _, hVer3_⟩ := ex_bind_mf hVer3; clear hVer3; revert hVer3_; intro hVer3
      exact (ex_throw_ite hVer3).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨_, _, hVer3_⟩ := ex_bind_mf hVer3; clear hVer3; revert hVer3_; intro hVer3
      exact hVer3
  dsimp -zeta only [jpS2Cfg] at hVer3s; clear hVer3; try clear jpS2Cfg
  obtain ⟨wResCfg, ⟨resIsL2, direct⟩, hResCfgW, hResCfg, hVer3s⟩ := ex_bind_2 hVer3s
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  obtain ⟨hDstStr, cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeNeMatmulDstPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDst hmResV
  -- Step 9: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames sync0 jpS1Tgt at hVer3s
  obtain ⟨hS1IsL2, hVer3s⟩ := ex_ite_infer_cond hVer3s (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  have hStepS1Tgt :
      ∃ rTgt,
        ((m1V == portModeL2) = true → rTgt = none) ∧
        ((m1V == portModeL2) = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
          resolveBarTarget info slot = .ok tgt ∧ src.base = off ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) ∧
        jpS1Tgt rTgt = .ok fp := by
    cases hL : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVer3s
      obtain ⟨_, _, hVer3s_⟩ := ex_bind_mf hVer3s; clear hVer3s; revert hVer3s_; intro hVer3s
      obtain ⟨_, hP, hVer3s_⟩ := ex_bind_mf hVer3s; clear hVer3s; revert hVer3s_; intro hVer3s; cases hP
      exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer3s⟩
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVer3s
      obtain ⟨⟨slot, tgt, off, hi⟩, hBp, hVer3s⟩ := ex_bind_mf hVer3s
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, _, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', _, hResT', hB, _, _, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer3s
        have hVer3s_ := (ex_throw_ite hVer3s).2; clear hVer3s; revert hVer3s_; intro hVer3s
        have hVer3s_ := (ex_throw_ite hVer3s).2; clear hVer3s; revert hVer3s_; intro hVer3s
        obtain ⟨_, hP, hVer3s_⟩ := ex_bind_mf hVer3s; clear hVer3s; revert hVer3s_; intro hVer3s; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB.trans hOff.symm, hTgtMatch⟩, hVer3s⟩
      | scratch sc =>
        dsimp -zeta only at hVer3s
        have hVer3s_ := (ex_throw_ite hVer3s).2; clear hVer3s; revert hVer3s_; intro hVer3s
        have hVer3s_ := (ex_throw_ite hVer3s).2; clear hVer3s; revert hVer3s_; intro hVer3s
        obtain ⟨_, hP, hVer3s_⟩ := ex_bind_mf hVer3s; clear hVer3s; revert hVer3s_; intro hVer3s; cases hP
        exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB.trans hOff.symm, hTgtMatch⟩, hVer3s⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer4⟩ := hStepS1Tgt
  dsimp -zeta only [jpS1Tgt] at hVer4; clear hVer3s; try clear jpS1Tgt
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer4
  have hStepResTgt :
      ∃ rTgt,
        (resIsL2 = true → rTgt = none) ∧
        (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
          resolveBarTarget info slot = .ok tgt ∧ dst.base = off ∧
          match tgt with
          | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => dst.target = .scratch sc.size.toNat
          | _ => False) ∧
        jpResTgt rTgt = .ok fp := by
    cases hL : resIsL2 with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVer4
      obtain ⟨_, _, hVer4_⟩ := ex_bind_mf hVer4; clear hVer4; revert hVer4_; intro hVer4
      obtain ⟨_, hP, hVer4_⟩ := ex_bind_mf hVer4; clear hVer4; revert hVer4_; intro hVer4; cases hP
      exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer4⟩
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVer4
      obtain ⟨⟨slot, tgt, off, hi⟩, hBp, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, _, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL)
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', _, hResT', hB, _, _, hTgtMatch⟩ := hResDmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer4
        have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4
        have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4
        obtain ⟨_, hP, hVer4_⟩ := ex_bind_mf hVer4; clear hVer4; revert hVer4_; intro hVer4; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB.trans hOff.symm, hTgtMatch⟩, hVer4⟩
      | scratch sc =>
        dsimp -zeta only at hVer4
        have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4
        have hVer4_ := (ex_throw_ite hVer4).2; clear hVer4; revert hVer4_; intro hVer4
        obtain ⟨_, hP, hVer4_⟩ := ex_bind_mf hVer4; clear hVer4; revert hVer4_; intro hVer4; cases hP
        exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB.trans hOff.symm, hTgtMatch⟩, hVer4⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer5⟩ := hStepResTgt
  dsimp -zeta only [jpResTgt] at hVer5; clear hVer4; try clear jpResTgt
  -- Step 10: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
  obtain ⟨wSrc1Base, hS1BW, hVer5_⟩ := ex_bind_mf hVer5; clear hVer5; revert hVer5_; intro hVer5
  have hfS1B := myRequireDecodedWrite_ok hS1BW; clear hS1BW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer5
  have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
  have hStepL2_1 :
      ∃ (l2_1 : Array VerifiedL2Access),
        (src.target = .l2 →
          ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.base ∧
            src.base + src.extent b wCin.value.toNat nU.toNat ≤ a.hi) ∧
        (∀ r, srcStage? = some r →
          ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
        jpL2_1 () l2_1 = .ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer5
      extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hVer5
      have hVerA : jpChs () = Except.ok fp := by
        split at hVer5
        · exact (ex_throw_ite hVer5).2
        · exact (ex_throw_ite_prop hVer5).2
      dsimp -zeta only [jpChs] at hVerA; clear hVer5; try clear jpChs
      extract_lets -underBinder +onlyGivenNames jpRow at hVerA
      have hVerB : jpRow () = Except.ok fp := by
        split at hVerA
        · exact (ex_throw_ite hVerA).2
        · exact hVerA
      dsimp -zeta only [jpRow] at hVerB; clear hVerA; try clear jpRow
      obtain ⟨_, _, hVerB_⟩ := ex_bind_mf hVerB; clear hVerB; revert hVerB_; intro hVerB
      extract_lets -underBinder +onlyGivenNames jpRB at hVerB
      have hVerC : jpRB () = Except.ok fp := by
        by_cases hb1 : b > 1
        · simp -zeta only [hb1, ↓reduceIte] at hVerB
          obtain ⟨_, _, hVerB_⟩ := ex_bind_mf hVerB; clear hVerB; revert hVerB_; intro hVerB
          exact (ex_throw_ite hVerB).2
        · simp -zeta only [hb1, ↓reduceIte] at hVerB
          obtain ⟨_, _, hVerB_⟩ := ex_bind_mf hVerB; clear hVerB; revert hVerB_; intro hVerB; exact hVerB
      dsimp -zeta only [jpRB] at hVerC; clear hVerB; try clear jpRB
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'
      refine ⟨_, ?_, ?_, hVerC⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [NeMatmulSrcPort.extent, hIsL2, hB]; exact Nat.le_refl _
      · intro r hr
        have hNone := (decodeNeMatmulSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      obtain ⟨_, wSrc1Row, _, _, _, hS1RW, _, _, hVer5_⟩ := ex_bind_4 hVer5; clear hVer5; revert hVer5_; intro hVer5
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
      have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
      have hVer5_ := (ex_throw_ite hVer5).2; clear hVer5; revert hVer5_; intro hVer5
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨_, ?_, ?_, hVer5⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ :=
          decodeNeMatmulSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi, hLo]; exact Nat.le_refl _
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer6⟩ := hStepL2_1
  dsimp -zeta only [jpL2_1] at hVer6; clear hVer5; try clear s1L2B l2Accs0 hfS1B hSS jpL2_1
  obtain ⟨wResBase, hResBW, hVer6_⟩ := ex_bind_mf hVer6; clear hVer6; revert hVer6_; intro hVer6
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer6
  have hStepL2_2 :
      ∃ (l2_2 : Array VerifiedL2Access),
        (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
        (dst.target = .l2 →
          ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.base ∧
            dst.base + dst.extent b wCout.value.toNat nU.toNat ≤ a.hi) ∧
        (∀ r, dstStage? = some r →
          ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
        jpL2_2 () l2_2 = .ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer6
      extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hVer6
      have hVerA : jpChs () = Except.ok fp := by
        split at hVer6
        · exact (ex_throw_ite hVer6).2
        · exact (ex_throw_ite_prop hVer6).2
      dsimp -zeta only [jpChs] at hVerA; clear hVer6; try clear jpChs
      extract_lets -underBinder +onlyGivenNames jpRow at hVerA
      have hVerB : jpRow () = Except.ok fp := by
        split at hVerA
        · exact (ex_throw_ite hVerA).2
        · exact hVerA
      dsimp -zeta only [jpRow] at hVerB; clear hVerA; try clear jpRow
      obtain ⟨_, _, hVerB_⟩ := ex_bind_mf hVerB; clear hVerB; revert hVerB_; intro hVerB
      extract_lets -underBinder +onlyGivenNames jpRB at hVerB
      have hVerC : jpRB () = Except.ok fp := by
        by_cases hb1 : b > 1
        · simp -zeta only [hb1, ↓reduceIte] at hVerB
          obtain ⟨_, _, hVerB_⟩ := ex_bind_mf hVerB; clear hVerB; revert hVerB_; intro hVerB
          exact (ex_throw_ite hVerB).2
        · simp -zeta only [hb1, ↓reduceIte] at hVerB
          obtain ⟨_, _, hVerB_⟩ := ex_bind_mf hVerB; clear hVerB; revert hVerB_; intro hVerB; exact hVerB
      dsimp -zeta only [jpRB] at hVerC; clear hVerB; try clear jpRB
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVerC⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [NeMatmulDstPort.extent, hIsL2, hB]; exact Nat.le_refl _
      · intro r hr
        have hNone := (decodeNeMatmulDstStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer6
      have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer6
        obtain ⟨_, _, hVer6_⟩ := ex_bind_mf hVer6; clear hVer6; revert hVer6_; intro hVer6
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
          rw [hHi, hLo, hCtrlF]; exact Nat.le_refl _
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer6
        obtain ⟨_, wResRow, _, _, _, hRRW, _, _, hVer6_⟩ := ex_bind_4 hVer6; clear hVer6; revert hVer6_; intro hVer6
        have hfRR := myRequireDecodedWrite_ok hRRW
        have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
        have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
        have hVer6_ := (ex_throw_ite hVer6).2; clear hVer6; revert hVer6_; intro hVer6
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
          rw [hHi, hLo]; exact Nat.le_refl _
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ := hStepL2_2
  dsimp -zeta only [jpL2_2] at hVer7; clear hVer6; try clear resL2B hfResCfg hDirU hfResB hCtrlF hDS jpL2_2
  obtain ⟨_, _, hVer7_⟩ := ex_bind_mf hVer7; clear hVer7; revert hVer7_; intro hVer7 -- vCheckTaskL2Accesses
  -- Step 11: DMA accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames rowBN jpD1 at hVer7
  have hStepD1 :
      ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
        (∀ x ∈ d0.toList, x ∈ d1.toList) ∧
        (src.target ≠ .l2 →
          ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧
            MemTargetRes info (mySurfRes info) src.target a.resource ∧
            a.isWrite = false ∧ a.lo ≤ src.base ∧
            src.base + src.extent b wCin.value.toNat nU.toNat ≤ a.hi) ∧
        jpD1 () d1 sy1 = .ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 (beq_iff_eq.mpr hMode)
      cases src1DmaTgt? with
      | none => exact ⟨d0, sync0, fun _ hx => hx, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer7⟩
      | some _ => cases hNone
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma (beq_eq_false_iff_ne.mpr hMode)
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlM, hNM, _⟩ := hS1DmaEx hMode
      cases src1DmaTgt? with
      | none => cases hSome
      | some v =>
        cases hSome; dsimp -zeta only at hVer7
        obtain ⟨⟨_, _⟩, _, hVer7⟩ := ex_bind_mf hVer7
        obtain ⟨_, _, hVer7_⟩ := ex_bind_mf hVer7; clear hVer7; revert hVer7_; intro hVer7
        have hVer7_ := (ex_throw_ite hVer7).2; clear hVer7; revert hVer7_; intro hVer7
        have hVer7_ := (ex_throw_ite hVer7).2; clear hVer7; revert hVer7_; intro hVer7
        dsimp -zeta only at hVer7
        extract_lets -underBinder +onlyGivenNames jpS1R at hVer7
        have hVerR : jpS1R () = Except.ok fp := by
          split at hVer7
          · exact (ex_throw_ite hVer7).2
          · exact hVer7
        dsimp -zeta only [jpS1R] at hVerR
        extract_lets -underBinder +onlyGivenNames jpS1Pl at hVerR
        have hVerP : jpS1Pl src.kStride = Except.ok fp := by
          change (match task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regSrc1DmaPlaneStride) with | some _ => _ | none => _) = Except.ok fp at hVerR
          cases hP : task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regSrc1DmaPlaneStride) with
          | some wp =>
            rw [hP] at hVerR hPlM; dsimp -zeta only at hVerR
            have hVerR_ := (ex_throw_ite hVerR).2; clear hVerR; revert hVerR_; intro hVerR
            obtain ⟨_, hP', hVerR_⟩ := ex_bind_mf hVerR; clear hVerR; revert hVerR_; intro hVerR; cases hP'
            rw [hPlM]; exact hVerR
          | none =>
            rw [hP] at hVerR hPlM; dsimp -zeta only at hVerR
            have hVerR_ := (ex_throw_ite_prop hVerR).2; clear hVerR; revert hVerR_; intro hVerR
            obtain ⟨_, hP', hVerR_⟩ := ex_bind_mf hVerR; clear hVerR; revert hVerR_; intro hVerR; cases hP'
            rw [hPlM]; exact hVerR
        dsimp -zeta only [jpS1Pl] at hVerP
        extract_lets -underBinder +onlyGivenNames jpS1N at hVerP
        have hVerN : jpS1N src.nStride = Except.ok fp := by
          change (match task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regSrc1DmaNStride) with | some _ => _ | none => _) = Except.ok fp at hVerP
          cases hN : task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regSrc1DmaNStride) with
          | some wn =>
            rw [hN] at hVerP hNM; dsimp -zeta only at hVerP
            have hVerP_ := (ex_throw_ite hVerP).2; clear hVerP; revert hVerP_; intro hVerP
            obtain ⟨_, hP', hVerP_⟩ := ex_bind_mf hVerP; clear hVerP; revert hVerP_; intro hVerP; cases hP'
            rw [hNM]; exact hVerP
          | none =>
            rw [hN] at hVerP hNM; dsimp -zeta only at hVerP
            have hVerP_ := (ex_throw_ite_prop hVerP).2; clear hVerP; revert hVerP_; intro hVerP
            obtain ⟨_, hP', hVerP_⟩ := ex_bind_mf hVerP; clear hVerP; revert hVerP_; intro hVerP; cases hP'
            rw [hNM]; exact hVerP
        dsimp -zeta only [jpS1N] at hVerN
        have hVerN_ := (ex_throw_ite_prop hVerN).2; clear hVerN; revert hVerN_; intro hVerN
        cases tgt with
        | surface s =>
          refine ⟨_, _, fun _ hx => mem_toList_push_left hx, ?_, hVerN⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl, ?_, rfl, ?_, ?_⟩
          · dsimp only; rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩
          · dsimp only; rw [hB1]; exact Nat.le_refl _
          · dsimp only; rw [hB1, NeMatmulSrcPort.extent, hIsL2]; exact Nat.le_refl _
        | scratch sc =>
          refine ⟨_, _, fun _ hx => mem_toList_push_left hx, ?_, hVerN⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
          · dsimp only; rw [hB1]; exact Nat.le_refl _
          · dsimp only; rw [hB1, NeMatmulSrcPort.extent, hIsL2]; exact Nat.le_refl _
        | kernel _ => exact False.elim hTgtMatch
        | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD01, hD1Cov, hVer8⟩ := hStepD1
  dsimp -zeta only [jpD1] at hVer8; clear hVer7; try clear sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer8
  have hStepD2 :
      ∃ (d2 : Array VerifiedDramAccess),
        (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
        (dst.target ≠ .l2 → ∀ i, neMatmulDstTouchesCell dst b wCout.value.toNat nU.toNat i →
          ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧
            MemTargetRes info (mySurfRes info) dst.target a.resource ∧
            a.isWrite = true ∧ a.lo ≤ 2 * i ∧ 2 * i + 2 ≤ a.hi) ∧
        jpD2 () d2 = .ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      cases resDmaTgt? with
      | none => exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer8⟩
      | some _ => cases hNone
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlM, hNM, _⟩ := hResDmaEx hModeNe
      cases resDmaTgt? with
      | none => cases hSome
      | some v =>
        cases hSome; dsimp -zeta only at hVer8
        obtain ⟨czTgt, _, hVer8_⟩ := ex_bind_mf hVer8; clear hVer8; revert hVer8_; intro hVer8
        extract_lets -underBinder +onlyGivenNames jpCz at hVer8
        have hVerCz : jpCz () = Except.ok fp := by
          cases czTgt <;> first | exact hVer8 | cases hVer8
        dsimp -zeta only [jpCz] at hVerCz; clear hVer8; try clear jpCz
        obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVerCz
        have hVer8_ := (ex_throw_ite hVer8).2; clear hVer8; revert hVer8_; intro hVer8
        obtain ⟨_, _, hVer8_⟩ := ex_bind_mf hVer8; clear hVer8; revert hVer8_; intro hVer8
        have hVer8_ := (ex_throw_ite hVer8).2; clear hVer8; revert hVer8_; intro hVer8
        obtain ⟨_, _, hVer8_⟩ := ex_bind_mf hVer8; clear hVer8; revert hVer8_; intro hVer8
        have hVer8_ := (ex_throw_ite hVer8).2; clear hVer8; revert hVer8_; intro hVer8
        obtain ⟨_, _, hVer8_⟩ := ex_bind_mf hVer8; clear hVer8; revert hVer8_; intro hVer8
        have hVer8_ := (ex_throw_ite hVer8).2; clear hVer8; revert hVer8_; intro hVer8
        obtain ⟨_, _, hVer8_⟩ := ex_bind_mf hVer8; clear hVer8; revert hVer8_; intro hVer8
        have hVer8_ := (ex_throw_ite hVer8).2; clear hVer8; revert hVer8_; intro hVer8
        have hVer8_ := (ex_throw_ite hVer8).2; clear hVer8; revert hVer8_; intro hVer8
        dsimp -zeta only at hVer8
        extract_lets -underBinder +onlyGivenNames jpRR at hVer8
        have hVerR : jpRR () = Except.ok fp := by
          split at hVer8
          · exact (ex_throw_ite hVer8).2
          · exact hVer8
        dsimp -zeta only [jpRR] at hVerR
        extract_lets -underBinder +onlyGivenNames jpRPl at hVerR
        have hVerP : jpRPl dst.mStride = Except.ok fp := by
          change (match task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regResDmaPlaneStride) with | some _ => _ | none => _) = Except.ok fp at hVerR
          cases hP : task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regResDmaPlaneStride) with
          | some wp =>
            rw [hP] at hVerR hPlM; dsimp -zeta only at hVerR
            have hVerR_ := (ex_throw_ite hVerR).2; clear hVerR; revert hVerR_; intro hVerR
            obtain ⟨_, hP', hVerR_⟩ := ex_bind_mf hVerR; clear hVerR; revert hVerR_; intro hVerR; cases hP'
            rw [hPlM]; exact hVerR
          | none =>
            rw [hP] at hVerR hPlM; dsimp -zeta only at hVerR
            have hVerR_ := (ex_throw_ite_prop hVerR).2; clear hVerR; revert hVerR_; intro hVerR
            obtain ⟨_, hP', hVerR_⟩ := ex_bind_mf hVerR; clear hVerR; revert hVerR_; intro hVerR; cases hP'
            rw [hPlM]; exact hVerR
        dsimp -zeta only [jpRPl] at hVerP
        extract_lets -underBinder +onlyGivenNames jpRN at hVerP
        have hVerN : jpRN dst.nStride = Except.ok fp := by
          change (match task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regResDmaNStride) with | some _ => _ | none => _) = Except.ok fp at hVerP
          cases hN : task.writes.find? (fun (x : DecodedWrite) => x.byteAddr == regResDmaNStride) with
          | some wn =>
            rw [hN] at hVerP hNM; dsimp -zeta only at hVerP
            have hVerP_ := (ex_throw_ite hVerP).2; clear hVerP; revert hVerP_; intro hVerP
            obtain ⟨_, hP', hVerP_⟩ := ex_bind_mf hVerP; clear hVerP; revert hVerP_; intro hVerP; cases hP'
            rw [hNM]; exact hVerP
          | none =>
            rw [hN] at hVerP hNM; dsimp -zeta only at hVerP
            have hVerP_ := (ex_throw_ite_prop hVerP).2; clear hVerP; revert hVerP_; intro hVerP
            obtain ⟨_, hP', hVerP_⟩ := ex_bind_mf hVerP; clear hVerP; revert hVerP_; intro hVerP; cases hP'
            rw [hNM]; exact hVerP
        dsimp -zeta only [jpRN] at hVerN
        have hVerN_ := (ex_throw_ite_prop hVerN).2; clear hVerN; revert hVerN_; intro hVerN
        have hOutExtEq :
            (if b > 1 then (b - 1) * dst.nStride else 0) + (wCout.value.toNat - 1) * dst.mStride + alignUp (2 * nU.toNat) 64 =
            dst.extent b wCout.value.toNat nU.toNat := by
          unfold NeMatmulDstPort.extent
          simp only [hIsL2, Bool.false_eq_true, ↓reduceIte]
          by_cases hb1 : b > 1
          · simp only [hb1, ↓reduceIte]
          · have hb0 : b - 1 = 0 := by omega
            simp only [hb1, ↓reduceIte, hb0, Nat.zero_mul, Nat.zero_add]
        dsimp -zeta only at hVerN
        cases tgt with
        | surface s =>
          have hResIdMatch : MemTargetRes info (mySurfRes info) dst.target (mySurfRes info s) := by
            rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩
          split at hVerN
          · rename_i hSplitR
            obtain ⟨d2, hLoop, hRest⟩ := ex_bind_mf hVerN
            obtain ⟨hD12, hMemBatch⟩ := forIn_range_push_ok hLoop
            have hPlEq : dst.mStride = alignUp (2 * nU.toNat) 64 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hSplitR
              exact hSplitR.1.2
            refine ⟨d2, hD12, ?_, hRest⟩
            intro _ i hTouch
            have ⟨hbiLt, hLoB, hHiB⟩ := neMatmulDst_touches_in_batch hDstStr hIsL2 hPlEq hTouch
            refine ⟨_, hMemBatch ((2 * i - dst.base) / dst.nStride) hbiLt, rfl, hResIdMatch, rfl, ?_, ?_⟩
            · dsimp only; rw [← hBR]; exact hLoB
            · dsimp only; rw [← hBR]; exact hHiB
          · refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVerN⟩
            intro _ i hTouch
            have ⟨hLoE, hHiE⟩ := neMatmulDst_touches_in_extent hDstStr hTouch
            refine ⟨_, mem_toList_push_right _ _, rfl, hResIdMatch, rfl, ?_, ?_⟩
            · dsimp only; rw [← hBR]; exact hLoE
            · change 2 * i + 2 ≤ off + ((if b > 1 then (b - 1) * dst.nStride else 0) + (wCout.value.toNat - 1) * dst.mStride + alignUp (2 * nU.toNat) 64)
              rw [← hBR, hOutExtEq]; exact hHiE
        | scratch sc =>
          have hResIdMatch : MemTargetRes info (mySurfRes info) dst.target BarResource.scratch := by
            rw [hTgtMatch]; rfl
          split at hVerN
          · rename_i hSplitR
            obtain ⟨d2, hLoop, hRest⟩ := ex_bind_mf hVerN
            obtain ⟨hD12, hMemBatch⟩ := forIn_range_push_ok hLoop
            have hPlEq : dst.mStride = alignUp (2 * nU.toNat) 64 := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hSplitR
              exact hSplitR.1.2
            refine ⟨d2, hD12, ?_, hRest⟩
            intro _ i hTouch
            have ⟨hbiLt, hLoB, hHiB⟩ := neMatmulDst_touches_in_batch hDstStr hIsL2 hPlEq hTouch
            refine ⟨_, hMemBatch ((2 * i - dst.base) / dst.nStride) hbiLt, rfl, hResIdMatch, rfl, ?_, ?_⟩
            · dsimp only; rw [← hBR]; exact hLoB
            · dsimp only; rw [← hBR]; exact hHiB
          · refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVerN⟩
            intro _ i hTouch
            have ⟨hLoE, hHiE⟩ := neMatmulDst_touches_in_extent hDstStr hTouch
            refine ⟨_, mem_toList_push_right _ _, rfl, hResIdMatch, rfl, ?_, ?_⟩
            · dsimp only; rw [← hBR]; exact hLoE
            · change 2 * i + 2 ≤ off + ((if b > 1 then (b - 1) * dst.nStride else 0) + (wCout.value.toNat - 1) * dst.mStride + alignUp (2 * nU.toNat) 64)
              rw [← hBR, hOutExtEq]; exact hHiE
        | kernel _ => exact False.elim hTgtMatch
        | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer9⟩ := hStepD2
  dsimp -zeta only [jpD2] at hVer9; clear hVer8; try clear rowBN resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx hDstStr jpD2
  -- Pairwise scratch overlap check loop + output stage + register allowlist + BAR allowlist
  obtain ⟨_, _, hVer9_⟩ := ex_bind_mf hVer9; clear hVer9; revert hVer9_; intro hVer9 -- pairwise scratch check loop
  obtain ⟨_, _, hVer9_⟩ := ex_bind_mf hVer9; clear hVer9; revert hVer9_; intro hVer9 -- vVerifyOutputStageMulti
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
    obtain ⟨_, _, hVer9_⟩ := ex_bind_mf hVer9; clear hVer9; revert hVer9_; intro hVer9
    obtain ⟨_, _, hVer9_⟩ := ex_bind_mf hVer9; clear hVer9; revert hVer9_; intro hVer9
    extract_lets -underBinder +onlyGivenNames barAl0 jpBAl1 at hVer9
    have hBAl1 : ∃ a, jpBAl1 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hBAl1; dsimp -zeta only [jpBAl1] at hVer9
    extract_lets -underBinder +onlyGivenNames jpBAl2 at hVer9
    have hBAl2 : ∃ a, jpBAl2 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hBAl2; dsimp -zeta only [jpBAl2] at hVer9
    extract_lets -underBinder +onlyGivenNames jpBAl3 at hVer9
    have hBAl3 : ∃ a, jpBAl3 () a = Except.ok fp := by
      split at hVer9
      · obtain ⟨_, _, hVer9_⟩ := ex_bind_mf hVer9; clear hVer9; revert hVer9_; intro hVer9; exact ⟨_, hVer9⟩
      · exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hBAl3; dsimp -zeta only [jpBAl3] at hVer9
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer9
    cases hPureFp; exact ⟨rfl, rfl⟩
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
