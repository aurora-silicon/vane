module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyViewMatmul
import Vane.Proofs.ProofHelpers
import all Vane.Verify

public section

/-!
# NE MatMul Op-Family Footprint Containment (`verifyNeMatmulTaskMulti_footprint`)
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
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    simp only [pure, Except.pure, bind, Except.bind] at hVer
    refine ⟨false, surfRes s, surfCap s, surfLbl s, ?_, hVer⟩
    rw [hKTgtMatch, hSurfRes s]; exact ⟨s, resolveBarTarget_surface_find hKRes, rfl⟩
  | scratch sc =>
    dsimp -zeta only at hVer
    have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer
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
  obtain ⟨⟨taskId, _, h7, extProd?⟩, ⟨⟩, dims, bV, cfg, _, _, hDimsV, hBV, _, hVer_⟩ := ProofHelpers.except_bind_5 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨wNeCommon, wNeTile, _, hNCW, hNTW, _, hVer_⟩ := ProofHelpers.except_bind_3 hVer; clear hVer; revert hVer_; intro hVer
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  clear hNCW hNTW
  -- Match dims and b
  obtain ⟨wWin, winU, _, _, wCin, _, _, _, _, wCout, _, _,
    hfWin, hWinU, hdW, _, _, _, hfCin, hdC, _, _, _, _, _, _, hfCout, hdCo, _, _, _⟩ :=
    vDecodeCommonDims_ok hDimsV
  obtain ⟨wW', winU', wC', wCo', hfW', hWin', rfl, hfC', rfl, hfCo', rfl,
    hBnNone, hBnSome⟩ := decodeNeMatmulDims_extract hDims
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfCin] at hfC'; cases hfC'; rw [hfCout] at hfCo'; cases hfCo'
  rw [← hdW] at hCtrl hSrc hDst hSS hDS ⊢; rw [← hdC] at hKern hSrc hSS ⊢; rw [← hdCo] at hCtrl hKern hDst hDS ⊢
  have hBEq : bV = b := by
    obtain ⟨hNone, hSome⟩ := vDecodeOptDim16_ok hBV
    cases hf : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none => rw [hNone hf, hBnNone hf]
    | some wB =>
      obtain ⟨u, hu, hv⟩ := hSome wB hf
      obtain ⟨u', hu', hv'⟩ := hBnSome wB hf
      rw [hu] at hu'; cases hu'; rw [hv, hv']
  subst bV
  clear hDims hDimsV hBV hBnNone hBnSome hfWin hWinU hfCin hfCout
  have hVer_ := (ProofHelpers.except_ite_throw_3 hVer).2.2.2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite_prop hVer).2; clear hVer; revert hVer_; intro hVer -- m > 16
  have hVer_ := (ProofHelpers.except_ite_throw_3 hVer).2.2.2; clear hVer; revert hVer_; intro hVer -- th, convCfg, targetCfg
  obtain ⟨_, _, _, _, fU, _, _, _, _, _, hFU, _, hVer_⟩ := ProofHelpers.except_bind_6 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨wNC', wNT', fU', fatU', wuU', hfNC', hF', hCtrlF, hfNT', hFat', hCtrlFat, hWu', hCtrlWu⟩ := decodeNeMatmulCtrl_extract hCtrl
  rw [hfNC] at hfNC'; cases hfNC'; rw [hfNT] at hfNT'; cases hfNT'; rw [hFU] at hF'; cases hF'
  have hVer_ := (ProofHelpers.except_ite_throw_3 hVer).2.2.2; clear hVer; revert hVer_; intro hVer
  obtain ⟨_, fatU, wuU, _, hFatU, hWuU, hVer_⟩ := ProofHelpers.except_bind_3 hVer; clear hVer; revert hVer_; intro hVer
  rw [hFatU] at hFat'; cases hFat'; rw [hWuU] at hWu'; cases hWu'
  clear hCtrl hfNC hfNT hFU hFatU hWuU
  have hVer_ := (ex_throw_ite_4 hVer).2.2.2.2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite_prop hVer).2; clear hVer; revert hVer_; intro hVer -- shMax < coverMin
  -- Step 4: neCfg, neOp, neScale
  obtain ⟨_, _, _, _, hVer_⟩ := ProofHelpers.except_bind_2 hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
  obtain ⟨_, _, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
  obtain ⟨_, _, _, _, hVer_⟩ := ProofHelpers.except_bind_2 hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite hVer).2; clear hVer; revert hVer_; intro hVer
  -- Step 5: kernelStage
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hVer_⟩ := ProofHelpers.except_bind_6 hVer; clear hVer; revert hVer_; intro hVer
  obtain ⟨_, _, hVer_⟩ := ex_bind_mf hVer; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ProofHelpers.except_ite_throw_3 hVer).2.2.2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ex_throw_ite_prop hVer).2; clear hVer; revert hVer_; intro hVer
  have hVer_ := (ProofHelpers.except_ite_throw_2 hVer).2.2; clear hVer; revert hVer_; intro hVer
  -- Step 6: kernelBaseLo/Hi
  obtain ⟨⟨kSlot, kTgt, kOff, _⟩, hKBp, hVer1⟩ := ex_bind_mf hVer; clear hVer
  obtain ⟨wKLo, wKHi, hfKLo, hfKHi, hKSLo, hKSHi, hKRes, hKOff⟩ := myResolveBasePair_ok hKBp
  obtain ⟨hKernStr, wKLo', wKHi', kSlot', kTgt', hfKLo', hfKHi', hKSLo', hKSHi', hKRes',
    hKBase', hKChunk', hKBsGt', hKBsLe', hKTgtMatch'⟩ := decodeNeMatmulKernPort_extract hKern
  rw [hfKLo] at hfKLo'; cases hfKLo'; rw [hfKHi] at hfKHi'; cases hfKHi'
  rw [hKSLo] at hKSLo'; cases hKSLo'; rw [hKRes] at hKRes'; cases hKRes'
  have hKBaseEq : kern.base = kOff := hKBase'.trans hKOff.symm
  clear hKern hKBp hfKLo hfKHi hKSLo hKSHi hKOff hKBase'
  have hVer1_ := (ex_throw_ite hVer1).2; clear hVer1; revert hVer1_; intro hVer1 -- kOff % 64
  dsimp -zeta only at hVer1
  extract_lets -underBinder +onlyGivenNames jpKTgt at hVer1
  obtain ⟨produced, kRes, kCap, kLbl, hKMemRes, hVer2⟩ :=
    neMatmul_kTgt_step (kern := kern) (k := jpKTgt) hKTgtMatch' hKRes hVer1
  dsimp -zeta only [jpKTgt] at hVer2; clear hVer1; try clear hKRes hKTgtMatch' jpKTgt
  have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2
  have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2
  have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2
  dsimp -zeta only at hVer2
  -- Step 7: kBatchSt, kRoundSt, chunk slots, kernel dramAccs
  extract_lets -underBinder +onlyGivenNames jpKBs at hVer2
  have hKBsStep : jpKBs kern.batchStride = Except.ok fp := by
    by_cases hbGt : b > 1
    · simp -zeta only [hbGt, ↓reduceIte] at hVer2
      obtain ⟨wBs, hBsW, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2
      have hfBs := myRequireDecodedWrite_ok hBsW
      have hVer2_ := (ex_throw_ite hVer2).2; clear hVer2; revert hVer2_; intro hVer2
      obtain ⟨_, hP, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2; cases hP
      obtain ⟨wBs', hfBs', hBsEq⟩ := hKBsGt' hbGt
      rw [hfBs] at hfBs'; cases hfBs'; rw [hBsEq]; exact hVer2
    · simp -zeta only [hbGt, ↓reduceIte] at hVer2
      obtain ⟨_, _, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2
      obtain ⟨_, hP, hVer2_⟩ := ex_bind_mf hVer2; clear hVer2; revert hVer2_; intro hVer2; cases hP
      rw [hKBsLe' hbGt, hKChunk']; exact hVer2
  dsimp -zeta only [jpKBs] at hKBsStep; clear hVer2; try clear hKBsGt' hKBsLe' jpKBs
  extract_lets -underBinder +onlyGivenNames jpKRs at hKBsStep
  have hVer2r : jpKRs () = Except.ok fp := by
    by_cases hDyn : dims.cout * b > 1
    · simp -zeta only [hDyn] at hKBsStep
      obtain ⟨_, _, hKBsStep_⟩ := ex_bind_mf hKBsStep; clear hKBsStep; revert hKBsStep_; intro hKBsStep
      exact (ex_throw_ite hKBsStep).2
    · simp -zeta only [hDyn] at hKBsStep
      obtain ⟨_, _, h⟩ := ex_bind_mf hKBsStep; exact h
  dsimp -zeta only [jpKRs] at hVer2r; clear jpKRs hKBsStep
  extract_lets -underBinder +onlyGivenNames jpKCz at hVer2r
  have hVer2cz : jpKCz () = Except.ok fp := by
    cases produced with
    | true => simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer2r; exact hVer2r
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
        (∀ bi < b, ∀ mi < dims.cout, ∀ ki < dims.cin,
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
      refine ⟨_, hMemBatch bi hbi, rfl, hKMemRes, rfl, by dsimp only; rw [← hKBaseEq]; exact hLoB,
        by dsimp only; rw [← hKBaseEq]; rw [hKChunk'] at hHiB; exact hHiB⟩
    · rename_i hSplitK
      refine ⟨_, ?_, hVer2cz⟩
      intro bi hbi mi hmi ki hki
      have ⟨hLoE, hHiE⟩ := neMatmulKern_offset_in_extent hKernStr hbi hmi hki
      have hSplitK' : ¬(b > 1 ∧ kern.batchStride > dims.cout * alignUp (2 * dims.cin) 64) := by
        intro ⟨h1, h2⟩; apply hSplitK
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩
      have hExtEq : kern.extent b dims.cout = b * dims.cout * alignUp (2 * dims.cin) 64 := by
        unfold NeMatmulKernPort.extent; rw [hKChunk']
        by_cases hb1 : b > 1
        · have hBsLe : kern.batchStride ≤ dims.cout * alignUp (2 * dims.cin) 64 :=
            Nat.le_of_not_lt (fun h2 => hSplitK' ⟨hb1, h2⟩)
          have hBsGe : dims.cout * alignUp (2 * dims.cin) 64 ≤ kern.batchStride := by
            rw [← hKChunk']; exact hKernStr.2.2.2.1
          have hBsEq : kern.batchStride = dims.cout * alignUp (2 * dims.cin) 64 := Nat.le_antisymm hBsLe hBsGe
          rw [hBsEq]
          have hStep : (b - 1) * (dims.cout * alignUp (2 * dims.cin) 64) +
              dims.cout * alignUp (2 * dims.cin) 64 = b * (dims.cout * alignUp (2 * dims.cin) 64) := by
            cases b with | zero => cases hbPos | succ b' => simp [Nat.succ_mul]
          rw [hStep, Nat.mul_assoc]
        · have hbEq1 : b = 1 := Nat.le_antisymm (Nat.le_of_not_lt hb1) hbPos
          rw [hbEq1]; simp
      refine ⟨_, mem_toList_push_right _ _, rfl, hKMemRes, rfl, by dsimp only; rw [← hKBaseEq]; exact hLoE,
        by dsimp only; rw [← hKBaseEq]; rw [hExtEq] at hHiE; exact hHiE⟩
  obtain ⟨d0, hDKCov, hVer3⟩ := hStepDK
  dsimp -zeta only [jpKernD] at hVer3; clear hVer2cz; try clear dramAccs0 hKMemRes hKBaseEq hKChunk' hKernStr jpKernD
  -- Step 8: port configs & Step 9: DMA targets
  obtain ⟨⟨src1Cfg, resIsL2, direct⟩, hPorts, hVer3s⟩ := ex_bind_mf hVer3; clear hVer3
  have hVer3s_ := (ex_throw_ite hVer3s).2; clear hVer3s; revert hVer3s_; intro hVer3s -- L2 requires B = 1
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeNeMatmulSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨hDstStr, cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeNeMatmulDstPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hPorts hSrc hDst hfS1Cfg hm1V hmResV
  obtain ⟨src1DmaTgt?, resDmaTgt?, hS1Tgt, hResTgt, hVer5⟩ := ProofHelpers.except_bind_2 hVer3s; clear hVer3s
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) (portBase := src.base) (portTgt := src.target) hS1IsL2 hS1Tgt
    (fun hne => by
      obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, _, _, hTm⟩ := hS1DmaEx hne
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, hTm⟩)
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) (portBase := dst.base) (portTgt := dst.target) hResIsL2 hResTgt
    (fun hne => by
      obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, _, _, hTm⟩ := hResDmaEx hne
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, hTm⟩)
  clear hS1Tgt hResTgt
  -- Step 10: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames jpL2S1 at hVer5
  have hStepL2_1 :
      ∃ (src1L2Acc : VerifiedL2Access),
        ((src.target = .l2 → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.lo ≤ src.base ∧
          src.base + src.extent b dims.cin dims.win ≤ src1L2Acc.hi) ∧
        (∀ r, srcStage? = some r → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.isWrite = true ∧
          src1L2Acc.lo ≤ r.lo ∧ r.hi ≤ src1L2Acc.hi)) ∧
        jpL2S1 src1L2Acc = .ok fp := by
    cases hL : src1Cfg.isL2 with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVer5
      obtain ⟨acc, hL2S1, hRest⟩ := ex_bind_mf hVer5
      obtain ⟨wB, hfB, hAccEq⟩ := vVerifyNeMatmulL2Resident_ok hL2S1
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hS1L2Ex (beq_iff_eq.mp (hS1IsL2.symm.trans hL))
      rw [hfB] at hfB'; cases hfB'; subst hAccEq
      refine ⟨{ lo := wB.value.toNat, hi := wB.value.toNat + alignUp (b * (dims.cin * (2 * alignUp dims.win 8))) 64, isWrite := false, role := .src1L2 },
        ⟨fun _ => ⟨trivial, by simp [hB], ?_⟩, fun r hr => by rw [(decodeNeMatmulSrcStage_props hSS).1 hTgtL2] at hr; cases hr⟩, hRest⟩
      rw [NeMatmulSrcPort.extent, hIsL2, hB]; exact Nat.le_refl _
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVer5
      obtain ⟨acc, hL2S1, hRest⟩ := ex_bind_mf hVer5
      obtain ⟨wB, _, wR, hfB, _, hfR, _, hStgB⟩ := vVerifySrcL2Port_ok hL2S1
      have hAccEq := hStgB rfl
      have hTgtNe := (hS1DmaEx (beq_eq_false_iff_ne.mp (hS1IsL2.symm.trans hL))).2.1
      subst hAccEq
      refine ⟨_, ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩, hRest⟩
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeMatmulSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨trivial, rfl, by simp [hLo], by rw [hHi, hLo]; simp⟩
  obtain ⟨src1L2Acc, hL2_1, hVer6⟩ := hStepL2_1
  dsimp -zeta only [jpL2S1] at hVer6; clear hVer5 hSS; try clear jpL2S1
  extract_lets -underBinder +onlyGivenNames jpL2Res at hVer6
  have hStepL2_2 :
      ∃ (resL2Acc : VerifiedL2Access),
        ((dst.target = .l2 → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧ resL2Acc.lo ≤ dst.base ∧
          dst.base + dst.extent b dims.cout dims.win ≤ resL2Acc.hi) ∧
        (∀ r, dstStage? = some r → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧
          resL2Acc.lo ≤ r.lo ∧ r.hi ≤ resL2Acc.hi)) ∧
        jpL2Res resL2Acc = .ok fp := by
    cases hL : resIsL2 with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVer6
      obtain ⟨acc, hL2Res, hRest⟩ := ex_bind_mf hVer6
      obtain ⟨wB, hfB, hAccEq⟩ := vVerifyNeMatmulL2Resident_ok hL2Res
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hResL2Ex (beq_iff_eq.mp (hResIsL2.symm.trans hL))
      rw [hfB] at hfB'; cases hfB'; subst hAccEq
      refine ⟨{ lo := wB.value.toNat, hi := wB.value.toNat + alignUp (b * (dims.cout * (2 * alignUp dims.win 8))) 64, isWrite := true, role := .resL2 },
        ⟨fun _ => ⟨trivial, rfl, by simp [hB], ?_⟩, fun r hr => by rw [(decodeNeMatmulDstStage_props hDS).1 hTgtL2] at hr; cases hr⟩, hRest⟩
      rw [NeMatmulDstPort.extent, hIsL2, hB]; exact Nat.le_refl _
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVer6
      have ⟨hNotDir, hVer6⟩ := ex_throw_ite hVer6
      have hDir : direct = true := by cases direct with | true => rfl | false => cases hNotDir
      obtain ⟨acc, hL2Res, hRest⟩ := ex_bind_mf hVer6
      obtain ⟨wB, hfB, _, hDirB, _⟩ := vVerifyResL2Port_ok hL2Res
      have hAccEq := hDirB rfl hDir
      subst hAccEq
      have hTgtNe := (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL))).2.1
      have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
      refine ⟨_, ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩, hRest⟩
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
        decodeNeMatmulDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
      rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
      exact ⟨trivial, rfl, by simp [hLo], by rw [hD1 hDir1, hLo, hCtrlF, hCtrlFat, hCtrlWu]; exact Nat.le_refl _⟩
  obtain ⟨resL2Acc, hL2_2, hVer6⟩ := hStepL2_2
  dsimp -zeta only [jpL2Res] at hVer6; clear hDS hfResCfg hDirU hCtrlF hCtrlFat hCtrlWu; try clear jpL2Res
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer6; clear hVer6 -- vCheckTaskL2Accesses
  -- Step 11: DMA accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames rowBN jpD1 at hVer7
  have hStepD1 :
      ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
        (∀ x ∈ d0.toList, x ∈ d1.toList) ∧
        (src.target ≠ .l2 →
          ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧
            MemTargetRes info (mySurfRes info) src.target a.resource ∧
            a.isWrite = false ∧ a.lo ≤ src.base ∧
            src.base + src.extent b dims.cin dims.win ≤ a.hi) ∧
        jpD1 () d1 sy1 = .ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 (hS1IsL2.trans (beq_iff_eq.mpr hMode))
      cases src1DmaTgt? with
      | none => exact ⟨d0, vInitSrc1Sync src1Cfg, fun _ hx => hx, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer7⟩
      | some _ => cases hNone
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma (hS1IsL2.trans (beq_eq_false_iff_ne.mpr hMode))
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlM, hNM, _⟩ := hS1DmaEx hMode
      cases src1DmaTgt? with
      | none => cases hSome
      | some _ =>
        cases hSome; dsimp -zeta only at hVer7
        obtain ⟨⟨_, _, resId, _, _, _⟩, ⟨inPlSt, inNSt, inExt⟩, hHdr, hSt, hVerN⟩ := ProofHelpers.except_bind_2 hVer7
        have hResId : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifySrcDmaHeader_ok hHdr)
        obtain ⟨hPlEq, hNEq, hExtEq⟩ := vVerifyNeMatmulDmaStrides_ok hSt
        have hKSt : inPlSt = src.kStride := by
          cases hf : task.writes.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) <;>
            simp only [hf] at hPlEq hPlM <;> rw [hPlEq, hPlM]
        have hNSt : inNSt = src.nStride := by
          cases hf : task.writes.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
          | some _ => simp only [hf] at hNEq hNM; rw [hNEq, hNM]
          | none => simp only [hf] at hNEq hNM; rw [hNEq, hNM, hKSt]
        have hExtSrc : inExt = src.extent b dims.cin dims.win := by
          rw [hExtEq, hKSt, hNSt]; unfold NeMatmulSrcPort.extent
          simp only [hIsL2, Bool.false_eq_true, ↓reduceIte]
          by_cases hb1 : b > 1
          · simp only [hb1, ↓reduceIte]
          · have hb0 : b - 1 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hb1)
            simp only [hb1, ↓reduceIte, hb0, Nat.zero_mul, Nat.zero_add]
        have hMemRes : MemTargetRes info (mySurfRes info) src.target resId :=
          hResId ▸ dmaBarTarget_res_witness (isOutput := false) hResT hTgtMatch
        exact ⟨_, _, fun _ hx => mem_toList_push_left hx, fun _ => ⟨_, mem_toList_push_right _ _, rfl, hMemRes, rfl,
          by dsimp only; rw [hB1]; exact Nat.le_refl _, by dsimp only; rw [hB1, hExtSrc]; exact Nat.le_refl _⟩, hVerN⟩
  obtain ⟨d1, _, hD01, hD1Cov, hVer8⟩ := hStepD1
  dsimp -zeta only [jpD1] at hVer8; clear hVer7; try clear sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer8
  have hStepD2 :
      ∃ (d2 : Array VerifiedDramAccess),
        (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
        (dst.target ≠ .l2 → ∀ i, neMatmulDstTouchesCell dst b dims.cout dims.win i →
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
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlM, hNM, _⟩ := hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))
      cases resDmaTgt? with
      | none => cases hSome
      | some _ =>
        cases hSome; dsimp -zeta only at hVer8
        obtain ⟨⟨resId, _, _, _⟩, ⟨outPlSt, outNSt, outExt⟩, hHdr, hSt, hVerN⟩ := ProofHelpers.except_bind_2 hVer8
        have hResId : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifyResDmaHeader_ok hHdr)
        obtain ⟨hPlEq, hNEq, hExtEq⟩ := vVerifyNeMatmulDmaStrides_ok hSt
        have hMSt : outPlSt = dst.mStride := by
          cases hf : task.writes.find? (fun x => x.byteAddr == regResDmaPlaneStride) <;>
            simp only [hf] at hPlEq hPlM <;> rw [hPlEq, hPlM]
        have hNSt : outNSt = dst.nStride := by
          cases hf : task.writes.find? (fun x => x.byteAddr == regResDmaNStride) with
          | some _ => simp only [hf] at hNEq hNM; rw [hNEq, hNM]
          | none => simp only [hf] at hNEq hNM; rw [hNEq, hNM, hMSt]
        have hOutExtEq : outExt = dst.extent b dims.cout dims.win := by
          rw [hExtEq, hMSt, hNSt]; unfold NeMatmulDstPort.extent
          simp only [hIsL2, Bool.false_eq_true, ↓reduceIte]
          by_cases hb1 : b > 1
          · simp only [hb1, ↓reduceIte]
          · have hb0 : b - 1 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hb1)
            simp only [hb1, ↓reduceIte, hb0, Nat.zero_mul, Nat.zero_add]
        have hResIdMatch : MemTargetRes info (mySurfRes info) dst.target resId :=
          hResId ▸ dmaBarTarget_res_witness (isOutput := true) hResT hTgtMatch
        split at hVerN
        · rename_i hSplitR
          obtain ⟨d2, hLoop, hRest⟩ := ex_bind_mf hVerN
          obtain ⟨hD12, hMemBatch⟩ := forIn_range_push_ok hLoop
          have hPlEq2 : dst.mStride = alignUp (2 * dims.win) 64 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hSplitR
            rw [← hMSt]; exact hSplitR.1.2
          refine ⟨d2, hD12, ?_, hRest⟩
          intro _ i hTouch
          have ⟨hbiLt, hLoB, hHiB⟩ := neMatmulDst_touches_in_batch hDstStr hIsL2 hPlEq2 hTouch
          refine ⟨_, hMemBatch ((2 * i - dst.base) / dst.nStride) hbiLt, rfl, hResIdMatch, rfl, ?_, ?_⟩
          · dsimp only; rw [← hBR, hNSt]; exact hLoB
          · dsimp only; rw [← hBR, hNSt]; exact hHiB
        · refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVerN⟩
          intro _ i hTouch
          have ⟨hLoE, hHiE⟩ := neMatmulDst_touches_in_extent hDstStr hTouch
          refine ⟨_, mem_toList_push_right _ _, rfl, hResIdMatch, rfl,
            by dsimp only; rw [← hBR]; exact hLoE,
            by dsimp only; rw [← hBR, hOutExtEq]; exact hHiE⟩
  obtain ⟨d2, hD12, hD2Cov, hVer9⟩ := hStepD2
  dsimp -zeta only [jpD2] at hVer9; clear hVer8; try clear rowBN resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx hDstStr jpD2
  -- Pairwise scratch overlap check loop + output stage + register allowlist
  obtain ⟨_, ⟨⟩, ⟨⟩, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_3 hVer9
  cases hPureFp
  have ha1 : src1L2Acc ∈ (#[src1L2Acc, resL2Acc] : Array VerifiedL2Access).toList := List.Mem.head _
  have ha2 : resL2Acc ∈ (#[src1L2Acc, resL2Acc] : Array VerifiedL2Access).toList := List.Mem.tail _ (List.Mem.head _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bi hbi mi hmi ki hki
    obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hDKCov bi hbi mi hmi ki hki
    exact ⟨a, hD12 _ (hD01 _ ha), hop, hres, hw, hlo, hhi⟩
  · intro hEq; obtain ⟨ht, hlo, hhi⟩ := hL2_1.1 hEq; exact ⟨src1L2Acc, ha1, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe; exact ⟨a, hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_1.2 r hr; exact ⟨src1L2Acc, ha1, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.1 hEq; exact ⟨resL2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe i hTouch; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe i hTouch; exact ⟨a, ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.2 r hr; exact ⟨resL2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs
