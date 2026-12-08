module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyViewMatmul
import Vane.Proofs.ProofHelpers
import all Vane.Verify

public section

/-!
# NE View Op-Family Footprint Containment (`verifyNeViewTaskMulti_footprint`)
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

private theorem neView_dram1_step
    {info : HwxInfo} {ws : Array DecodedWrite} {t batchN c h w taskId : Nat}
    {isFirst : Bool} {prefixMsg : String} {m1V : UInt32}
    {src : NeViewSrcPort} {src1DmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {dramAccs0 : Array VerifiedDramAccess} {sync0 : TaskSyncInfo}
    {fp : VerifiedTaskFootprint}
    {mkSync : (Nat × Nat × BarResource × Nat × Bool × String) → TaskSyncInfo}
    {eOff : BarTarget → Nat → (Nat × Nat × BarResource × Nat × Bool × String) → String}
    {mInR mInP mInD mInN : Except String Nat}
    {eCap : BarTarget → Nat → (Nat × Nat × BarResource × Nat × Bool × String) → Nat → Nat → Nat → Nat → String}
    {k : Unit → Array VerifiedDramAccess → TaskSyncInfo → Except String VerifiedTaskFootprint}
    (hS1L2 : m1V = portModeL2 → src.target = .l2)
    (hS1IsL2F : m1V ≠ portModeL2 → src.isL2 = false)
    (hS1TgtL2 : m1V = portModeL2 → src1DmaTgt? = none)
    (hS1TgtDma : m1V ≠ portModeL2 → ∃ slot tgt off, src1DmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      src.base = off ∧
      match tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hVer :
      (if let some (_, tgt, off) := src1DmaTgt? then do
         let x ← vVerifySrcDmaHeader info ws tgt
           regSrc1Dep regSrc1DmaCfg regSrc1Fmt "src1Dep" "src1DmaCfg" "src1Fmt" taskId isFirst prefixMsg
         let sync := mkSync x
         if off % 64 != 0 then throw (eOff tgt off x)
         let inR ← mInR
         let inP ← mInP
         let inD ← mInD
         let inN ← mInN
         let rawInExt := 2 * w + (h - 1) * inR + (c - 1) * inP + (1 - 1) * inD + (batchN - 1) * inN
         let alignedInEnd := alignUp (off + rawInExt) 64
         if alignedInEnd > x.2.2.2.1 then throw (eCap tgt off x inR inP inD inN)
         let dramAccs := dramAccs0.push { resource := x.2.2.1, lo := off, hi := alignedInEnd, isWrite := false, port := .src1Dma }
         k () dramAccs sync
       else k () dramAccs0 sync0) = .ok fp)
    (hInREq : m1V ≠ portModeL2 → ∀ v, mInR = .ok v → v = src.hStride)
    (hInPEq : m1V ≠ portModeL2 → ∀ v, mInP = .ok v → v = src.cStride)
    (hInNEq : m1V ≠ portModeL2 → ∀ v, mInN = .ok v → v = src.nStride) :
    ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.base ∧ src.base + src.extent batchN c h w ≤ a.hi) ∧
      k () d1 sy1 = .ok fp := by
  by_cases hMode : m1V = portModeL2
  · have hNone := hS1TgtL2 hMode
    cases src1DmaTgt? with
    | none => exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2 hMode) hne, hVer⟩
    | some _ => cases hNone
  · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
    have hIsL2F := hS1IsL2F hMode
    cases src1DmaTgt? with
    | none => cases hSome
    | some _ =>
      cases hSome; dsimp -zeta only at hVer
      obtain ⟨⟨_, _, resId, _, _, _⟩, hHdr, hVer⟩ := ex_bind_mf hVer
      have hResId : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifySrcDmaHeader_ok hHdr)
      have ⟨hOffMod, hVer⟩ := ex_throw_ite hVer
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨inR, inP, inD, inN, hInR, hInP, _, hInN, hVer⟩ := ProofHelpers.except_bind_4 hVer
      have ⟨_, hVerF⟩ := ex_throw_ite_prop hVer
      have hEqR := hInREq hMode inR hInR
      have hEqP := hInPEq hMode inP hInP
      have hEqN := hInNEq hMode inN hInN
      have hEndEq : alignUp (off + (2 * w + (h - 1) * inR + (c - 1) * inP + (1 - 1) * inD + (batchN - 1) * inN)) 64 =
          off + src.extent batchN c h w := by
        rw [hEqR, hEqP, hEqN, alignUp64_add_left hOff64, NeViewSrcPort.extent, hIsL2F]; simp
      have hMemRes : MemTargetRes info (mySurfRes info) src.target resId :=
        hResId ▸ dmaBarTarget_res_witness (isOutput := false) hResT hTgtMatch
      exact ⟨_, _, fun _ => ⟨_, mem_toList_push_right _ _, rfl, hMemRes, rfl,
        by dsimp only; rw [hB1]; exact Nat.le_refl _, by dsimp only; rw [hB1, hEndEq]; exact Nat.le_refl _⟩, hVerF⟩

private theorem neView_dram2_step
    {info : HwxInfo} {ws : Array DecodedWrite} {t batchN c h w outC outW rw rch taskId : Nat}
    {mResV : UInt32} {resIsL2 direct : Bool} {prefixMsg : String}
    {dst : NeViewDstPort} {resDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {d1 : Array VerifiedDramAccess} {fp : VerifiedTaskFootprint}
    {eOff : BarTarget → Nat → (BarResource × Nat × Bool × String) → String}
    {mOutR mOutP mOutD mOutN : Except String Nat}
    {cNoOvl : Nat → Nat → Nat → Bool} {eNoOvl : Nat → Nat → Nat → String}
    {eKCap eACap : BarTarget → Nat → (BarResource × Nat × Bool × String) → Nat → Nat → Nat → Nat → String}
    {mkCov : Nat → Nat → Nat → Nat → Nat → WriteCoverage}
    {k : Unit → Array VerifiedDramAccess → Except String VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hResL2 : mResV = portModeL2 → dst.target = .l2)
    (hResIsL2F : mResV ≠ portModeL2 → dst.isL2 = false)
    (hResTgtL2 : resIsL2 = true → resDmaTgt? = none)
    (hResTgtDma : resIsL2 = false → ∃ slot tgt off, resDmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      dst.base = off ∧
      match tgt with
      | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
      | .scratch sc => dst.target = .scratch sc.size.toNat
      | _ => False)
    (hOutWEq : rw = outW) (hOutCEq : rch = outC)
    (hVer :
      (if let some (_, tgt, off) := resDmaTgt? then do
         let x ← vVerifyResDmaHeader info ws tgt taskId direct prefixMsg
         if off % 64 != 0 then throw (eOff tgt off x)
         let outR ← mOutR
         let outP ← mOutP
         let outD ← mOutD
         let outN ← mOutN
         let rawK := 2 * w + (h - 1) * outR + (c - 1) * outP + (1 - 1) * outD + (batchN - 1) * outN
         let alK := alignUp (off + rawK) 64
         if alK > x.2.1 then throw (eKCap tgt off x outR outP outD outN)
         if cNoOvl outR outP outN then throw (eNoOvl outR outP outN)
         let rawA := 2 * rw + (h - 1) * outR + (rch - 1) * outP + (1 - 1) * outD + (batchN - 1) * outN
         let alA := alignUp (off + rawA) 64
         if alA > x.2.1 then throw (eACap tgt off x outR outP outD outN)
         let dramAccs := d1.push { resource := x.1, lo := off, hi := alA, isWrite := true, port := .resDma, coverage := mkCov off outN outD outP outR }
         k () dramAccs
       else k () d1) = .ok fp)
    (hOutREq : mResV ≠ portModeL2 → ∀ v, mOutR = .ok v → v = dst.hStride)
    (hOutPEq : mResV ≠ portModeL2 → ∀ v, mOutP = .ok v → v = dst.cStride)
    (hOutNEq : mResV ≠ portModeL2 → ∀ v, mOutN = .ok v → v = dst.nStride) :
    ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.base ∧ dst.base + dst.extent batchN outC h outW ≤ a.hi) ∧
      k () d2 = .ok fp := by
  cases hRL2 : resIsL2 with
  | true =>
    have hNone := hResTgtL2 hRL2
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
    cases resDmaTgt? with
    | none => exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2 hModeL2) hne, hVer⟩
    | some _ => cases hNone
  | false =>
    obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
    have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
    have hIsL2F := hResIsL2F hModeNe
    cases resDmaTgt? with
    | none => cases hSome
    | some _ =>
      cases hSome; dsimp -zeta only at hVer
      obtain ⟨⟨resId, _, _, _⟩, hHdr, hVer⟩ := ex_bind_mf hVer
      have hResId : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifyResDmaHeader_ok hHdr)
      have ⟨hOffMod, hVer⟩ := ex_throw_ite hVer
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨outR, outP, outD, outN, hOutR, hOutP, _, hOutN, hVer⟩ := ProofHelpers.except_bind_4 hVer
      have ⟨_, hVer⟩ := ex_throw_ite_prop hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVerF⟩ := ex_throw_ite_prop hVer
      have hEqR := hOutREq hModeNe outR hOutR
      have hEqP := hOutPEq hModeNe outP hOutP
      have hEqN := hOutNEq hModeNe outN hOutN
      have hEndEq : alignUp (off + (2 * rw + (h - 1) * outR + (rch - 1) * outP + (1 - 1) * outD + (batchN - 1) * outN)) 64 =
          off + dst.extent batchN outC h outW := by
        rw [hOutWEq, hOutCEq, hEqR, hEqP, hEqN, alignUp64_add_left hOff64, NeViewDstPort.extent, hIsL2F]; simp
      have hMemRes : MemTargetRes info (mySurfRes info) dst.target resId :=
        hResId ▸ dmaBarTarget_res_witness (isOutput := true) hResT hTgtMatch
      exact ⟨_, fun _ hx => mem_toList_push_left hx, fun _ => ⟨_, mem_toList_push_right _ _, rfl, hMemRes, rfl,
        by dsimp only; rw [hBR]; exact Nat.le_refl _, by dsimp only; rw [hBR, hEndEq]; exact Nat.le_refl _⟩, hVerF⟩

theorem verifyNeViewTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNeViewTaskMulti n hpNe hpPe info task = .ok fp)
    (hDec : decodeNeViewOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨batchN, c, h, w, th, ctrl, src, dst, srcStage?, dstStage?,
    hDims, hTh, hCtrl, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeViewOp_extract hDec
  unfold verifyNeViewTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7, _⟩, ⟨⟩, ⟨⟩, dims, dIn, dOut, _, _, _, hDimsV, hDinV, hDoutV, hVer⟩ := ProofHelpers.except_bind_6 hVer
  obtain ⟨batchNV, _, wNeCommon, wNeTile, _, hBnV, _, hNCW, hNTW, _, hVer⟩ := ProofHelpers.except_bind_5 hVer
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  clear hNCW hNTW
  have ⟨hDinEq, _, _, _, hVer⟩ := ex_throw_ite_4 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- targetCfg
  -- Match dims, dIn=1, dOut=1, batchNV=batchN, th
  obtain ⟨wWin, winU, wHin, hinU, wCin, _, _, _, _, _, wTH, thU,
    hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, _, _, _, _, _, _, _, _, hfTh, hThU, hdTh⟩ :=
    vDecodeCommonDims_ok hDimsV
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl,
    hDin1, hDout1, hBnNone, hBnSome⟩ := decodeNeViewDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'; rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  rw [← hdW] at hCtrl hSrc hDst hSS ⊢; rw [← hdH] at hSrc hDst ⊢; rw [← hdC] at hCtrl hSrc hDst hSS ⊢; rw [← hdTh] at hSS hDS
  have hDIn1 : dIn = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDinEq; exact hDinEq.1
  have hDOut1 : dOut = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDinEq; exact hDinEq.2
  have hBnEq : batchNV = batchN := by
    obtain ⟨hNone, hSome⟩ := vDecodeOptDim16_ok hBnV
    cases hf : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none => rw [hNone hf, hBnNone hf]
    | some wn =>
      obtain ⟨u, hu, hv⟩ := hSome wn hf
      obtain ⟨u', hu', hv'⟩ := hBnSome wn hf
      rw [hu] at hu'; cases hu'; rw [hv, hv']
  subst hDIn1; subst hDOut1; subst batchNV
  clear hDims hTh hDimsV hDinV hDoutV hBnV hDinEq hDin1 hDout1 hBnNone hBnSome
    hfWin hWinU hfHin hHinU hfCin hfTh hThU
  -- Decode `neViewCommon`, `dwGroups`, `neTile`, `neOp`, `neScale`, ports
  obtain ⟨_, _, _, _, fU, tOutU, _, _, _, _, hFU, hTOutU, hVer⟩ := ProofHelpers.except_bind_6 hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- transposeWideGroup
  have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- gotCode
  have ⟨_, _, hVer⟩ := ProofHelpers.except_ite_throw_2 hVer
  obtain ⟨ocgU, fatU, wuU, hOcgU, hFatU, hWuU, hVer⟩ := ProofHelpers.except_bind_3 hVer
  obtain ⟨wNC', wNT', fU', tOutU', ocgU', fatU', wuU', hfNC', hF', hCtrlF, hTOut', hCtrlTcw,
    hfNT', hOcg', hCtrlOcg, hFat', hCtrlFat, hWu', hCtrlWu⟩ := decodeNeViewCtrl_extract hCtrl
  rw [hfNC] at hfNC'; cases hfNC'; rw [hfNT] at hfNT'; cases hfNT'
  rw [hFU] at hF'; cases hF'; rw [hTOutU] at hTOut'; cases hTOut'
  rw [hOcgU] at hOcg'; cases hOcg'; rw [hFatU] at hFat'; cases hFat'; rw [hWuU] at hWu'; cases hWu'
  clear hCtrl hfNC hfNT hFU hTOutU hOcgU hFatU hWuU
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- ocg != expOcg
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- fat/wu
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- stripW
  dsimp -zeta only at hVer
  extract_lets -underBinder +onlyGivenNames jpTCW at hVer
  have hVerT : jpTCW () = Except.ok fp := by
    split at hVer
    · have ⟨_, hVer⟩ := ex_throw_ite_prop hVer
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite_prop hVer
      dsimp -zeta only at hVer
      exact (ex_throw_ite_prop hVer).2
    · exact hVer
  dsimp -zeta only [jpTCW] at hVerT; clear hVer; try clear jpTCW
  obtain ⟨_, _, hVerT⟩ := ex_bind_mf hVerT -- wNeOp
  have ⟨_, hVerT⟩ := ex_throw_ite hVerT
  obtain ⟨_, _, hVerT⟩ := ex_bind_mf hVerT -- wNeScale
  have ⟨_, hVerT⟩ := ex_throw_ite hVerT
  obtain ⟨⟨src1Cfg, resIsL2, direct⟩, hPorts, hVer⟩ := ex_bind_mf hVerT; clear hVerT
  obtain ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩ :=
    vDecodeStdPortCfgs_ok hPorts
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeNeViewSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeNeViewDstPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hPorts hSrc hDst hfS1Cfg hm1V hmResV
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  obtain ⟨src1DmaTgt?, hS1Tgt, hVer⟩ := ex_bind_mf hVer
  have ⟨hS1TgtL2, hS1TgtDma⟩ := vResolveDmaPort_match (isOutput := false) (portBase := src.base) (portTgt := src.target) hS1IsL2 hS1Tgt
    (fun hne => by
      obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB1, _, _, _, hTm⟩ := hS1DmaEx hne
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB1, hTm⟩)
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  obtain ⟨resDmaTgt?, hResTgt, hVer⟩ := ex_bind_mf hVer
  have ⟨hResTgtL2, hResTgtDma⟩ := vResolveDmaPort_match (isOutput := true) (portBase := dst.base) (portTgt := dst.target) hResIsL2 hResTgt
    (fun hne => by
      obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hBR, _, _, _, hTm⟩ := hResDmaEx hne
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hBR, hTm⟩)
  clear hS1Tgt hResTgt
  -- Step 6: L2 accesses (`src1`, `res`)
  obtain ⟨src1L2Acc, resL2Acc, ⟨⟩, hL2S1, hL2Res, _, hVer⟩ := ProofHelpers.except_bind_3 hVer
  let outC := (if ctrl.transposeCW = true then (dims.win, dims.cin) else (dims.cin, dims.win)).1
  let outW := (if ctrl.transposeCW = true then (dims.win, dims.cin) else (dims.cin, dims.win)).2
  have hL2_1 :
      (src.target = .l2 → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.lo ≤ src.base ∧
        src.base + src.extent batchN dims.cin dims.hin dims.win ≤ src1L2Acc.hi) ∧
      (∀ r, srcStage? = some r → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.isWrite = true ∧
        src1L2Acc.lo ≤ r.lo ∧ r.hi ≤ src1L2Acc.hi) := by
    obtain ⟨wB, _, wR, hfB, _, hfR, hL2B, hStgB⟩ := vVerifySrcL2Port_ok hL2S1
    cases hL : src1Cfg.isL2 with
    | true =>
      obtain ⟨hRowEq, hAccEq⟩ := hL2B hL
      obtain ⟨hTgtL2, hIsL2, wB', wR', hfB', hfR', hB, hR⟩ := hS1L2Ex (beq_iff_eq.mp (hS1IsL2.symm.trans hL))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      rw [hAccEq]
      refine ⟨fun _ => ⟨trivial, by simp [hB], ?_⟩, fun r hr => by rw [(decodeNeViewSrcStage_props hSS).1 hTgtL2] at hr; cases hr⟩
      rw [NeViewSrcPort.extent, hIsL2, hB, hR]; exact Nat.le_refl _
    | false =>
      have hAccEq := hStgB hL
      have hTgtNe := (hS1DmaEx (beq_eq_false_iff_ne.mp (hS1IsL2.symm.trans hL))).2.1
      rw [hAccEq]
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeViewSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨trivial, rfl, by simp [hLo], by rw [hHi, hLo]; simp⟩
  have hL2_2 :
      (dst.target = .l2 → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧ resL2Acc.lo ≤ dst.base ∧
        dst.base + dst.extent batchN outC dims.hin outW ≤ resL2Acc.hi) ∧
      (∀ r, dstStage? = some r → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧
        resL2Acc.lo ≤ r.lo ∧ r.hi ≤ resL2Acc.hi) := by
    obtain ⟨wB, hfB, hL2B, hDirB, hNonDirB⟩ := vVerifyResL2Port_ok hL2Res
    cases hL : resIsL2 with
    | true =>
      obtain ⟨_, wR, _, hfR, hRowEq, hAccEq⟩ := hL2B hL
      obtain ⟨hTgtL2, hIsL2, _, wB', wR', hfB', hfR', hB, hR⟩ := hResL2Ex (beq_iff_eq.mp (hResIsL2.symm.trans hL))
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      rw [hAccEq]
      refine ⟨fun _ => ⟨trivial, rfl, by simp [hB], ?_⟩, fun r hr => by rw [(decodeNeViewDstStage_props hDS).1 hTgtL2] at hr; cases hr⟩
      rw [NeViewDstPort.extent, hIsL2, hB, hR]; exact Nat.le_refl _
    | false =>
      have hTgtNe := (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL))).2.1
      cases hDir : direct with
      | true =>
        rw [hDirB hL hDir]
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
        obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
          decodeNeViewDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
        rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
        exact ⟨trivial, rfl, by simp [hLo], by rw [hD1 hDir1, hLo, hCtrlF, hCtrlOcg, hCtrlFat, hCtrlWu]; exact Nat.le_refl _⟩
      | false =>
        obtain ⟨wR, hfR, hAccEq⟩ := hNonDirB hL hDir
        rw [hAccEq]
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
        obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
          decodeNeViewDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
        rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
        obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
        rw [hfR] at hfR'; cases hfR'
        exact ⟨trivial, rfl, by simp [hLo], by rw [hHi, hLo]; simp⟩
  clear hL2S1 hL2Res hSS hDS hfResCfg hDirU hCtrlF hCtrlOcg hCtrlFat hCtrlWu
  -- Step 7: DMA accesses (`src1Dma`, `resDma`) with exact `ane_hx_dma_tile` bounds
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer
  obtain ⟨d1, _, hD1Cov, hVer8⟩ :=
    neView_dram1_step (t := t) (batchN := batchN) (c := dims.cin) (h := dims.hin) (w := dims.win)
      (k := jpD1) (fun h => (hS1L2Ex h).1) (fun h => (hS1DmaEx h).2.2.1)
      (fun h => hS1TgtL2 (hS1IsL2.trans (beq_iff_eq.mpr h)))
      (fun h => hS1TgtDma (hS1IsL2.trans (beq_eq_false_iff_ne.mpr h))) hVer
      (by intro hm _ hInR; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDecR, _, _, _⟩ := hS1DmaEx hm; exact vCheckNeViewDmaStride_eq hInR hDecR)
      (by intro hm _ hInP; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecP, _, _⟩ := hS1DmaEx hm; exact vCheckNeViewDmaStride_eq hInP hDecP)
      (by intro hm _ hInN; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecN, _⟩ := hS1DmaEx hm; exact vCheckNeViewDmaStride_eq hInN hDecN)
  dsimp -zeta only [jpD1] at hVer8; clear hVer; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer8
  have hOutCEq : (if (tOutU.toNat == 1) = true then (dims.cin, dims.win) else (dims.win, dims.cin)).2 = outC := by
    dsimp only [outC]; rw [hCtrlTcw]; cases (tOutU.toNat == 1) <;> rfl
  have hOutWEq : (if (tOutU.toNat == 1) = true then (dims.cin, dims.win) else (dims.win, dims.cin)).1 = outW := by
    dsimp only [outW]; rw [hCtrlTcw]; cases (tOutU.toNat == 1) <;> rfl
  obtain ⟨d2, hD12, hD2Cov, hVer9⟩ :=
    neView_dram2_step (t := t) (batchN := batchN) (c := dims.cin) (h := dims.hin) (w := dims.win)
      (outC := outC) (outW := outW) (k := jpD2)
      hResIsL2 (fun h => (hResL2Ex h).1) (fun h => (hResDmaEx h).2.2.1) hResTgtL2 hResTgtDma
      hOutWEq hOutCEq hVer8
      (by intro hm _ hOutR; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDecR, _, _, _⟩ := hResDmaEx hm; exact vCheckNeViewDmaStride_eq hOutR hDecR)
      (by intro hm _ hOutP; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecP, _, _⟩ := hResDmaEx hm; rw [hCtrlTcw] at hDecP; exact vCheckNeViewDmaStride_eq hOutP hDecP)
      (by intro hm _ hOutN; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecN, _⟩ := hResDmaEx hm; exact vCheckNeViewDmaStride_eq hOutN hDecN)
  dsimp -zeta only [jpD2] at hVer9; clear hVer8; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD2
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, _, _, _, hPureFp⟩ := ProofHelpers.except_bind_3 hVer9
  cases hPureFp
  have ha1 : src1L2Acc ∈ (#[src1L2Acc, resL2Acc] : Array VerifiedL2Access).toList := List.Mem.head _
  have ha2 : resL2Acc ∈ (#[src1L2Acc, resL2Acc] : Array VerifiedL2Access).toList := List.Mem.tail _ (List.Mem.head _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨ht, hlo, hhi⟩ := hL2_1.1 hEq; exact ⟨src1L2Acc, ha1, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe; exact ⟨a, hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_1.2 r hr; exact ⟨src1L2Acc, ha1, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.1 hEq; exact ⟨resL2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe; exact ⟨a, ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.2 r hr; exact ⟨resL2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs
