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

private theorem ite_bt {α : Type} {c : Bool} {t e : α} (h : c = true) : (if c = true then t else e) = t := by cases h; rfl
private theorem ite_bf {α : Type} {c : Bool} {t e : α} (h : c = false) : (if c = true then t else e) = e := by cases h; rfl
private theorem ite_pt {α : Type} {p : Prop} [Decidable p] {t e : α} (h : p) : (if p then t else e) = t := by simp only [h, ↓reduceIte]
private theorem ite_pf {α : Type} {p : Prop} [Decidable p] {t e : α} (h : ¬p) : (if p then t else e) = e := by simp only [h, ↓reduceIte]
private theorem ex_ite1 {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite h).2
private theorem ex_ite1p {α : Type} {p : Prop} [Decidable p] {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if p then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite_prop h).2

private theorem neMatmul_dma_strides_eq {ws : Array DecodedWrite}
    {plAddr nAddr outer p1 p2 n1 n2 w : Nat}
    (hPl1 : match ws.find? (fun x => x.byteAddr == plAddr) with | some wp => p1 = wp.value.toNat | none => p1 = alignUp (2 * w) 64)
    (hPl2 : match ws.find? (fun x => x.byteAddr == plAddr) with | some wp => p2 = wp.value.toNat | none => p2 = alignUp (2 * w) 64)
    (hN1 : match ws.find? (fun x => x.byteAddr == nAddr) with | some wn => n1 = wn.value.toNat | none => n1 = outer * p1)
    (hN2 : match ws.find? (fun x => x.byteAddr == nAddr) with | some wn => n2 = wn.value.toNat | none => n2 = outer * p2) :
    p1 = p2 ∧ n1 = n2 := by
  have hp : p1 = p2 := by
    cases hf : ws.find? (fun x => x.byteAddr == plAddr) <;> simp only [hf] at hPl1 hPl2 <;> exact hPl1.trans hPl2.symm
  refine ⟨hp, ?_⟩
  cases hf : ws.find? (fun x => x.byteAddr == nAddr) with
  | some _ => simp only [hf] at hN1 hN2; exact hN1.trans hN2.symm
  | none => simp only [hf] at hN1 hN2; rw [hN1, hN2, hp]

private theorem neMatmul_ext_eq (b outer nSt plSt w : Nat) :
    (if b > 1 then (b - 1) * nSt else 0) + (outer - 1) * plSt + alignUp (2 * w) 64 =
    (b - 1) * nSt + (outer - 1) * plSt + alignUp (2 * w) 64 := by
  by_cases hb1 : b > 1
  · rw [ite_pt hb1]
  · rw [ite_pf hb1, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hb1), Nat.zero_mul]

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
    have h1 := ex_ite1 hVer
    simp only [pure, Except.pure, bind, Except.bind] at h1
    refine ⟨false, surfRes s, surfCap s, surfLbl s, ?_, h1⟩
    rw [hKTgtMatch, hSurfRes s]; exact ⟨s, resolveBarTarget_surface_find hKRes, rfl⟩
  | scratch sc =>
    dsimp -zeta only at hVer
    have h1 := ex_ite1 (ex_ite1 hVer)
    simp only [pure, Except.pure, bind, Except.bind] at h1
    refine ⟨true, .scratch, sc.size.toNat, scLbl, ?_, h1⟩
    rw [hKTgtMatch]; rfl
  | kernel _ | configZero => exact False.elim hKTgtMatch

theorem verifyNeMatmulTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNeMatmulTaskMulti n hpNe hpPe info task = .ok fp)
    (hDec : decodeNeMatmulOp info n t task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨b, m, k, nn, ctrl, kern, src, dst, srcStage?, dstStage?,
    hDims, hCtrl, hKern, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeMatmulOp_extract hDec
  obtain ⟨hbPos, _, _, _⟩ := decodeNeMatmulDims_pos hDims
  unfold verifyNeMatmulTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7, extProd?⟩, ⟨⟩, dims, bV, cfg, _, _, hDimsV, hBV, _, hV1⟩ := ProofHelpers.except_bind_5 hVer; clear hVer
  obtain ⟨wNeCommon, wNeTile, _, hNCW, hNTW, _, hV2⟩ := ProofHelpers.except_bind_3 hV1; clear hV1
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  clear hNCW hNTW
  -- Match dims and b (shield `hV2`)
  have hDimB : dims.win = nn ∧ dims.cin = k ∧ dims.cout = m ∧ bV = b := by
    clear hV2
    obtain ⟨wWin, winU, _, _, wCin, _, _, _, _, wCout, _, _,
      hfWin, hWinU, hdW, _, _, _, hfCin, hdC, _, _, _, _, _, _, hfCout, hdCo, _, _, _⟩ :=
      vDecodeCommonDims_ok hDimsV
    obtain ⟨wW', winU', wC', wCo', hfW', hWin', hnn, hfC', hk, hfCo', hm, hBnNone, hBnSome⟩ :=
      decodeNeMatmulDims_extract hDims
    rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
    rw [hfCin] at hfC'; cases hfC'; rw [hfCout] at hfCo'; cases hfCo'
    refine ⟨hdW.trans hnn.symm, hdC.trans hk.symm, hdCo.trans hm.symm, ?_⟩
    obtain ⟨hNone, hSome⟩ := vDecodeOptDim16_ok hBV
    cases hf : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none => rw [hNone hf, hBnNone hf]
    | some wB =>
      obtain ⟨u, hu, hv⟩ := hSome wB hf
      obtain ⟨u', hu', hv'⟩ := hBnSome wB hf
      rw [hu] at hu'; cases hu'; rw [hv, hv']
  obtain ⟨hdW, hdC, hdCo, hBEq⟩ := hDimB; subst bV
  rw [← hdW] at hCtrl hSrc hDst hSS hDS ⊢; rw [← hdC] at hKern hSrc hSS ⊢; rw [← hdCo] at hCtrl hKern hDst hDS ⊢
  clear hDims hDimsV hBV hdW hdC hdCo
  have hV3 := ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1p (ex_ite1 (ex_ite1 (ex_ite1 hV2)))))); clear hV2
  obtain ⟨_, _, _, _, fU, _, _, _, _, _, hFU, _, hV4⟩ := ProofHelpers.except_bind_6 hV3; clear hV3
  obtain ⟨_, fatU, wuU, _, hFatU, hWuU, hV5⟩ := ProofHelpers.except_bind_3 (ex_ite1 (ex_ite1 (ex_ite1 hV4))); clear hV4
  have hCtrlEq : ctrl.f = fU.toNat ∧ ctrl.fat = fatU.toNat ∧ ctrl.wu = wuU.toNat := by
    clear hV5
    obtain ⟨wNC', wNT', fU', fatU', wuU', hfNC', hF', hCtrlF, hfNT', hFat', hCtrlFat, hWu', hCtrlWu⟩ := decodeNeMatmulCtrl_extract hCtrl
    rw [hfNC] at hfNC'; cases hfNC'; rw [hfNT] at hfNT'; cases hfNT'; rw [hFU] at hF'; cases hF'
    rw [hFatU] at hFat'; cases hFat'; rw [hWuU] at hWu'; cases hWu'
    exact ⟨hCtrlF, hCtrlFat, hCtrlWu⟩
  obtain ⟨hCtrlF, hCtrlFat, hCtrlWu⟩ := hCtrlEq
  clear hCtrl hfNC hfNT hFU hFatU hWuU
  -- Step 4: neCfg, neOp, neScale
  obtain ⟨_, _, _, _, hV6⟩ := ProofHelpers.except_bind_2 (ex_ite1p (ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV5))))); clear hV5
  obtain ⟨_, _, hV7⟩ := ex_bind_mf (ex_ite1 hV6); clear hV6
  obtain ⟨_, _, _, _, hV8⟩ := ProofHelpers.except_bind_2 (ex_ite1 hV7); clear hV7
  -- Step 5: kernelStage
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hV9⟩ := ProofHelpers.except_bind_6 (ex_ite1 hV8); clear hV8
  obtain ⟨_, _, hV10⟩ := ex_bind_mf hV9; clear hV9
  have hV11 := ex_ite1 (ex_ite1 (ex_ite1p (ex_ite1 (ex_ite1 (ex_ite1 hV10))))); clear hV10
  -- Step 6: kernelBaseLo/Hi
  obtain ⟨⟨kSlot, kTgt, kOff, _⟩, hKBp, hV12⟩ := ex_bind_mf hV11; clear hV11
  obtain ⟨wKLo, wKHi, hfKLo, hfKHi, hKSLo, hKSHi, hKRes, hKOff⟩ := myResolveBasePair_ok hKBp
  obtain ⟨hKernStr, wKLo', wKHi', kSlot', kTgt', hfKLo', hfKHi', hKSLo', hKSHi', hKRes',
    hKBase', hKChunk', hKBsGt', hKBsLe', hKTgtMatch'⟩ := decodeNeMatmulKernPort_extract hKern
  rw [hfKLo] at hfKLo'; cases hfKLo'; rw [hfKHi] at hfKHi'; cases hfKHi'
  rw [hKSLo] at hKSLo'; cases hKSLo'; rw [hKRes] at hKRes'; cases hKRes'
  have hKBaseEq : kern.base = kOff := hKBase'.trans hKOff.symm
  clear hKern hKBp hfKLo hfKHi hKSLo hKSHi hKOff hKBase'
  have hV13 := ex_ite1 hV12; clear hV12
  dsimp -zeta only at hV13
  extract_lets -underBinder +onlyGivenNames jpKTgt at hV13
  obtain ⟨produced, kRes, kCap, kLbl, hKMemRes, hV14⟩ :=
    neMatmul_kTgt_step (kern := kern) (k := jpKTgt) hKTgtMatch' hKRes hV13
  dsimp -zeta only [jpKTgt] at hV14; clear hV13 hKRes hKTgtMatch' jpKTgt
  have hV15 := ex_ite1 (ex_ite1 (ex_ite1 hV14)); clear hV14
  dsimp -zeta only at hV15
  -- Step 7: kBatchSt, kRoundSt, chunk slots, kernel dramAccs
  extract_lets -underBinder +onlyGivenNames jpKBs at hV15
  have hKBsStep : jpKBs kern.batchStride = Except.ok fp := by
    by_cases hbGt : b > 1
    · rw [ite_pt hbGt] at hV15
      obtain ⟨wBs, hBsW, hA⟩ := ex_bind_mf hV15; clear hV15
      have hfBs := myRequireDecodedWrite_ok hBsW
      obtain ⟨_, hP, hB⟩ := ex_bind_mf (ex_ite1 hA); clear hA; cases hP
      obtain ⟨wBs', hfBs', hBsEq⟩ := hKBsGt' hbGt
      rw [hfBs] at hfBs'; cases hfBs'; rw [hBsEq]; exact hB
    · rw [ite_pf hbGt] at hV15
      obtain ⟨_, _, hA⟩ := ex_bind_mf hV15; clear hV15
      obtain ⟨_, hP, hB⟩ := ex_bind_mf hA; clear hA; cases hP
      rw [hKBsLe' hbGt, hKChunk']; exact hB
  dsimp -zeta only [jpKBs] at hKBsStep; clear hV15 hKBsGt' hKBsLe' jpKBs
  extract_lets -underBinder +onlyGivenNames jpKRs at hKBsStep
  have hV16 : jpKRs () = Except.ok fp := by
    cases hDyn : decide (dims.cout * b > 1) with
    | true =>
      rw [ite_bt hDyn] at hKBsStep
      obtain ⟨_, _, hA⟩ := ex_bind_mf hKBsStep; clear hKBsStep
      exact ex_ite1 hA
    | false =>
      rw [ite_bf hDyn] at hKBsStep
      obtain ⟨_, _, hA⟩ := ex_bind_mf hKBsStep; exact hA
  dsimp -zeta only [jpKRs] at hV16; clear jpKRs hKBsStep
  extract_lets -underBinder +onlyGivenNames jpKCz at hV16
  have hV17 : jpKCz () = Except.ok fp := by
    cases produced with
    | true => rw [ite_bf (c := !true) rfl] at hV16; exact hV16
    | false =>
      rw [ite_bt (c := !false) rfl] at hV16
      obtain ⟨czTgt, _, hA⟩ := ex_bind_mf hV16; clear hV16
      cases czTgt <;> first | exact hA | cases hA
  dsimp -zeta only [jpKCz] at hV17; clear hV16 jpKCz
  obtain ⟨_, _, hV18⟩ := ex_bind_mf hV17; clear hV17
  have hV19 := ex_ite1 hV18; clear hV18
  dsimp -zeta only at hV19
  extract_lets -underBinder +onlyGivenNames dramAccs0 jpKernD at hV19
  have hStepDK :
      ∃ (d0 : Array VerifiedDramAccess),
        (∀ bi < b, ∀ mi < dims.cout, ∀ ki < dims.cin,
          ∃ a ∈ d0.toList, (.s1 t) = dramAccessOp t a ∧
            MemTargetRes info (mySurfRes info) kern.target a.resource ∧
            a.isWrite = false ∧ a.lo ≤ kern.offset bi mi ki ∧ kern.offset bi mi ki + 2 ≤ a.hi) ∧
        jpKernD () d0 = .ok fp := by
    cases hSplitK : (decide (b > 1) && decide (kern.batchStride > dims.cout * alignUp (2 * dims.cin) vDmaLineBytes)) with
    | true =>
      rw [ite_bt hSplitK] at hV19
      obtain ⟨d0, hLoop, hRest⟩ := ex_bind_mf hV19; clear hV19
      obtain ⟨_, hMemBatch⟩ := forIn_range_push_ok hLoop
      refine ⟨d0, ?_, hRest⟩
      intro bi hbi mi hmi ki hki
      obtain ⟨hLoB, hHiB⟩ := neMatmulKern_offset_in_batch (bi := bi) hKernStr hmi hki
      refine ⟨_, hMemBatch bi hbi, rfl, hKMemRes, rfl, by dsimp only; rw [← hKBaseEq]; exact hLoB,
        by dsimp only; rw [← hKBaseEq]; rw [hKChunk'] at hHiB; exact hHiB⟩
    | false =>
      rw [ite_bf hSplitK] at hV19
      refine ⟨_, ?_, hV19⟩
      intro bi hbi mi hmi ki hki
      obtain ⟨hLoE, hHiE⟩ := neMatmulKern_offset_in_extent hKernStr hbi hmi hki
      have hSplitK' : ¬(b > 1 ∧ kern.batchStride > dims.cout * alignUp (2 * dims.cin) 64) := by
        intro ⟨h1, h2⟩
        have hT : (decide (b > 1) && decide (kern.batchStride > dims.cout * alignUp (2 * dims.cin) vDmaLineBytes)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩
        rw [hSplitK] at hT; cases hT
      have hExtEq : kern.extent b dims.cout = b * dims.cout * alignUp (2 * dims.cin) 64 := by
        unfold NeMatmulKernPort.extent; rw [hKChunk']
        by_cases hb1 : b > 1
        · have hBsLe : kern.batchStride ≤ dims.cout * alignUp (2 * dims.cin) 64 :=
            Nat.le_of_not_lt (fun h2 => hSplitK' ⟨hb1, h2⟩)
          have hBsGe : dims.cout * alignUp (2 * dims.cin) 64 ≤ kern.batchStride :=
            hKChunk' ▸ hKernStr.2.2.2.1
          rw [Nat.le_antisymm hBsLe hBsGe, ProofHelpers.pred_mul_add hbPos, Nat.mul_assoc]
        · have hbEq1 : b = 1 := Nat.le_antisymm (Nat.le_of_not_lt hb1) hbPos
          rw [hbEq1, Nat.sub_self, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      refine ⟨_, mem_toList_push_right _ _, rfl, hKMemRes, rfl, by dsimp only; rw [← hKBaseEq]; exact hLoE,
        by dsimp only; rw [← hKBaseEq]; rw [hExtEq] at hHiE; exact hHiE⟩
  obtain ⟨d0, hDKCov, hV20⟩ := hStepDK
  dsimp -zeta only [jpKernD] at hV20; clear hV19 dramAccs0 hKMemRes hKBaseEq hKChunk' hKernStr jpKernD
  -- Step 8: port configs & Step 9: DMA targets
  obtain ⟨⟨src1Cfg, resIsL2, direct, _⟩, hPorts, hV21⟩ := ex_bind_mf hV20; clear hV20
  have hV22 := ex_ite1 hV21; clear hV21
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeNeMatmulSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨hDstStr, cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeNeMatmulDstPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hPorts hSrc hDst hfS1Cfg hm1V hmResV
  obtain ⟨src1DmaTgt?, resDmaTgt?, hS1Tgt, hResTgt, hV23⟩ := ProofHelpers.except_bind_2 hV22; clear hV22
  obtain ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) (portBase := src.base) (portTgt := src.target) hS1IsL2 hS1Tgt
    (fun hne => by
      obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, _, _, hTm⟩ := hS1DmaEx hne
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, hTm⟩)
  obtain ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) (portBase := dst.base) (portTgt := dst.target) hResIsL2 hResTgt
    (fun hne => by
      obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, _, _, hTm⟩ := hResDmaEx hne
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB, hTm⟩)
  clear hS1Tgt hResTgt
  -- Step 10: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames jpL2S1 at hV23
  have hStepL2_1 :
      ∃ (src1L2Acc : VerifiedL2Access),
        ((src.target = .l2 → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.lo ≤ src.base ∧
          src.base + src.extent b dims.cin dims.win ≤ src1L2Acc.hi) ∧
        (∀ r, srcStage? = some r → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.isWrite = true ∧
          src1L2Acc.lo ≤ r.lo ∧ r.hi ≤ src1L2Acc.hi)) ∧
        jpL2S1 src1L2Acc = .ok fp := by
    cases hL : src1Cfg.isL2 with
    | true =>
      rw [ite_bt hL] at hV23
      obtain ⟨acc, hL2S1, hRest⟩ := ex_bind_mf hV23; clear hV23
      refine ⟨acc, ?_, hRest⟩; clear hRest
      obtain ⟨wB, hfB, hAccEq⟩ := vVerifyNeMatmulL2Resident_ok hL2S1
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hS1L2Ex (beq_iff_eq.mp (hS1IsL2.symm.trans hL))
      rw [hfB] at hfB'; cases hfB'; rw [hAccEq]
      refine ⟨fun _ => ⟨trivial, hB ▸ Nat.le_refl _, ?_⟩, fun r hr => by rw [(decodeNeMatmulSrcStage_props hSS).1 hTgtL2] at hr; cases hr⟩
      rw [NeMatmulSrcPort.extent, hIsL2, hB]; exact Nat.le_refl _
    | false =>
      rw [ite_bf hL] at hV23
      obtain ⟨acc, hL2S1, hRest⟩ := ex_bind_mf hV23; clear hV23
      refine ⟨acc, ?_, hRest⟩; clear hRest
      obtain ⟨wB, _, wR, hfB, _, hfR, _, hStgB⟩ := vVerifySrcL2Port_ok hL2S1
      have hTgtNe := (hS1DmaEx (beq_eq_false_iff_ne.mp (hS1IsL2.symm.trans hL))).2.1
      rw [hStgB rfl]
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeMatmulSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨trivial, rfl, hLo ▸ Nat.le_refl _, by rw [hHi, hLo, Nat.one_mul]; exact Nat.le_refl _⟩
  obtain ⟨src1L2Acc, hL2_1, hV24⟩ := hStepL2_1
  dsimp -zeta only [jpL2S1] at hV24; clear hV23 hSS jpL2S1
  extract_lets -underBinder +onlyGivenNames jpL2Res at hV24
  have hStepL2_2 :
      ∃ (resL2Acc : VerifiedL2Access),
        ((dst.target = .l2 → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧ resL2Acc.lo ≤ dst.base ∧
          dst.base + dst.extent b dims.cout dims.win ≤ resL2Acc.hi) ∧
        (∀ r, dstStage? = some r → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧
          resL2Acc.lo ≤ r.lo ∧ r.hi ≤ resL2Acc.hi)) ∧
        jpL2Res resL2Acc = .ok fp := by
    cases hL : resIsL2 with
    | true =>
      rw [ite_bt hL] at hV24
      obtain ⟨acc, hL2Res, hRest⟩ := ex_bind_mf hV24; clear hV24
      refine ⟨acc, ?_, hRest⟩; clear hRest
      obtain ⟨wB, hfB, hAccEq⟩ := vVerifyNeMatmulL2Resident_ok hL2Res
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hResL2Ex (beq_iff_eq.mp (hResIsL2.symm.trans hL))
      rw [hfB] at hfB'; cases hfB'; rw [hAccEq]
      refine ⟨fun _ => ⟨trivial, rfl, hB ▸ Nat.le_refl _, ?_⟩, fun r hr => by rw [(decodeNeMatmulDstStage_props hDS).1 hTgtL2] at hr; cases hr⟩
      rw [NeMatmulDstPort.extent, hIsL2, hB]; exact Nat.le_refl _
    | false =>
      rw [ite_bf hL] at hV24
      obtain ⟨hNotDir, hA⟩ := ex_throw_ite hV24; clear hV24
      have hDir : direct = true := by cases direct with | true => rfl | false => cases hNotDir
      obtain ⟨acc, hL2Res, hRest⟩ := ex_bind_mf hA; clear hA
      refine ⟨acc, ?_, hRest⟩; clear hRest
      obtain ⟨wB, hfB, _, hDirB, _⟩ := vVerifyResL2Port_ok hL2Res
      rw [hDirB rfl hDir]
      have hTgtNe := (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL))).2.1
      have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
        decodeNeMatmulDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
      rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
      exact ⟨trivial, rfl, hLo ▸ Nat.le_refl _, by rw [hD1 hDir1, hLo, hCtrlF, hCtrlFat, hCtrlWu]; exact Nat.le_refl _⟩
  obtain ⟨resL2Acc, hL2_2, hV25⟩ := hStepL2_2
  dsimp -zeta only [jpL2Res] at hV25; clear hV24 hDS hfResCfg hDirU hCtrlF hCtrlFat hCtrlWu jpL2Res
  obtain ⟨⟨⟩, _, hV26⟩ := ex_bind_mf hV25; clear hV25
  -- Step 11: DMA accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames rowBN jpD1 at hV26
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
      | none => exact ⟨d0, vInitSrc1Sync src1Cfg, fun _ hx => hx, fun hne => absurd (hS1L2Ex hMode).1 hne, hV26⟩
      | some _ => cases hNone
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma (hS1IsL2.trans (beq_eq_false_iff_ne.mpr hMode))
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlM, hNM, _⟩ := hS1DmaEx hMode
      cases src1DmaTgt? with
      | none => cases hSome
      | some _ =>
        cases hSome; dsimp -zeta only at hV26
        obtain ⟨⟨_, _, resId, _, _, _⟩, ⟨inPlSt, inNSt, inExt⟩, hHdr, hSt, hVerN⟩ := ProofHelpers.except_bind_2 hV26; clear hV26
        have hResId : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifySrcDmaHeader_ok hHdr)
        obtain ⟨hPlEq, hNEq, hExtEq⟩ := vVerifyNeMatmulDmaStrides_ok hSt
        obtain ⟨hKSt, hNSt⟩ := neMatmul_dma_strides_eq hPlEq hPlM hNEq hNM
        have hExtSrc : inExt = src.extent b dims.cin dims.win := by
          rw [hExtEq, hKSt, hNSt, neMatmul_ext_eq]; unfold NeMatmulSrcPort.extent; rw [ite_bf hIsL2]
        have hMemRes : MemTargetRes info (mySurfRes info) src.target resId :=
          hResId ▸ dmaBarTarget_res_witness (isOutput := false) hResT hTgtMatch
        exact ⟨_, _, fun _ hx => mem_toList_push_left hx, fun _ => ⟨_, mem_toList_push_right _ _, rfl, hMemRes, rfl,
          by dsimp only; rw [hB1]; exact Nat.le_refl _, by dsimp only; rw [hB1, hExtSrc]; exact Nat.le_refl _⟩, hVerN⟩
  obtain ⟨d1, _, hD01, hD1Cov, hV27⟩ := hStepD1
  dsimp -zeta only [jpD1] at hV27; clear hV26 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hV27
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
      | none => exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hV27⟩
      | some _ => cases hNone
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      obtain ⟨_, _, hIsL2, _, _, _, _, _, _, _, _, _, _, hPlM, hNM, _⟩ := hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))
      cases resDmaTgt? with
      | none => cases hSome
      | some _ =>
        cases hSome; dsimp -zeta only at hV27
        obtain ⟨⟨resId, _, _, _⟩, ⟨outPlSt, outNSt, outExt⟩, hHdr, hSt, hVerN⟩ := ProofHelpers.except_bind_2 hV27; clear hV27
        have hResId : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifyResDmaHeader_ok hHdr)
        obtain ⟨hPlEq, hNEq, hExtEq⟩ := vVerifyNeMatmulDmaStrides_ok hSt
        obtain ⟨hMSt, hNSt⟩ := neMatmul_dma_strides_eq hPlEq hPlM hNEq hNM
        have hOutExtEq : outExt = dst.extent b dims.cout dims.win := by
          rw [hExtEq, hMSt, hNSt, neMatmul_ext_eq]; unfold NeMatmulDstPort.extent; rw [ite_bf hIsL2]
        have hResIdMatch : MemTargetRes info (mySurfRes info) dst.target resId :=
          hResId ▸ dmaBarTarget_res_witness (isOutput := true) hResT hTgtMatch
        cases hSplitR : (decide (b > 1) && (outPlSt == rowBN) && decide (outNSt > dims.cout * rowBN)) with
        | true =>
          rw [ite_bt hSplitR] at hVerN
          obtain ⟨d2, hLoop, hRest⟩ := ex_bind_mf hVerN; clear hVerN
          obtain ⟨hD12, hMemBatch⟩ := forIn_range_push_ok hLoop
          have hPlEq2 : dst.mStride = alignUp (2 * dims.win) 64 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hSplitR
            rw [← hMSt]; exact hSplitR.1.2
          refine ⟨d2, hD12, ?_, hRest⟩
          intro _ i hTouch
          obtain ⟨hbiLt, hLoB, hHiB⟩ := neMatmulDst_touches_in_batch hDstStr hIsL2 hPlEq2 hTouch
          refine ⟨_, hMemBatch ((2 * i - dst.base) / dst.nStride) hbiLt, rfl, hResIdMatch, rfl, ?_, ?_⟩
          · dsimp only; rw [← hBR, hNSt]; exact hLoB
          · dsimp only; rw [← hBR, hNSt]; exact hHiB
        | false =>
          rw [ite_bf hSplitR] at hVerN
          refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVerN⟩
          intro _ i hTouch
          obtain ⟨hLoE, hHiE⟩ := neMatmulDst_touches_in_extent hDstStr hTouch
          refine ⟨_, mem_toList_push_right _ _, rfl, hResIdMatch, rfl,
            by dsimp only; rw [← hBR]; exact hLoE,
            by dsimp only; rw [← hBR, hOutExtEq]; exact hHiE⟩
  obtain ⟨d2, hD12, hD2Cov, hV28⟩ := hStepD2
  dsimp -zeta only [jpD2] at hV28; clear hV27 rowBN resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx hDstStr jpD2
  -- Pairwise scratch overlap check loop + output stage + register allowlist
  obtain ⟨_, ⟨⟩, ⟨⟩, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_3 hV28; clear hV28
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
