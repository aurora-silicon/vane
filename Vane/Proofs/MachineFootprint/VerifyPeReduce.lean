module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyPeReduceExtract
import all Vane.Verify

public section

/-!
# PE Reduce Op-Family Footprint Containment (`verifyPeReduceTaskMulti_footprint`)
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp

private theorem ebind {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h

private theorem ebind_ {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a h

private theorem eite {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : c = false → f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k rfl h

private theorem eite_ {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k h

private theorem eiteProp_ {α : Type} {p : Prop} [Decidable p] {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if p then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact k h

private theorem eite_branch {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r) (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

private theorem eiteProp_branch {α : Type} {p : Prop} [Decidable p] {t e : Except String α} {r : α} {P : Prop}
    (h : (if p then t else e) = .ok r) (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact ht h
  · simp only [hp, ↓reduceIte] at h; exact he h

private theorem ebind4 {α1 α2 α3 α4 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {f : α1 → α2 → α3 → α4 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => f a1 a2 a3 a4) = .ok r)
    (k : ∀ a1 a2 a3 a4, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → f a1 a2 a3 a4 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 hf => k a1 a2 a3 a4 h1 h2 h3 h4 hf

private theorem ebind6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 h => ebind h fun a5 h5 h => ebind h fun a6 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf

theorem verifyPeReduceTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeReduceTaskMulti n hpNe hpPe info task = .ok fp)
    (hRed : decodePeReduceOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPeReduceTaskMulti at hVer
  refine ebind4 hVer fun _ _ _ dims _ _ _ hDimsV h =>
    ebind6 h fun wDin wBatchN _ dinU batchNU _ hDinW hBatchNW _ hDinU hBatchNU _ h =>
    eite_ h fun h => eite_ h fun h => ebind h fun peCtrl _ h =>
    eite_ h fun h => eite_ h fun h => eite_ h fun h => eite_ h fun h => eite_ h fun h => ?_
  dsimp -zeta only at h
  refine ebind_ h fun _ h => ebind_ h fun _ h => ?_
  extract_lets -underBinder +onlyGivenNames legalOp jpLeg at h
  have hVerL : jpLeg () = .ok fp := eite_ h id
  dsimp -zeta only [jpLeg] at hVerL
  extract_lets -underBinder +onlyGivenNames cmpW jpCmp at hVerL
  have hVerCmp : jpCmp () = .ok fp :=
    eite_branch hVerL
      (fun h => by cases hcw : cmpW with | none => rw [hcw] at h; cases h | some _ => rw [hcw] at h; exact eite_ h id)
      (fun h => eite_branch h
        (fun h => by cases hcw : cmpW with | none => rw [hcw] at h; cases h | some _ => rw [hcw] at h; exact eite_ h id)
        (fun h => by cases hcw : cmpW with | none => rw [hcw] at h; exact h | some _ => rw [hcw] at h; cases h))
  dsimp -zeta only [jpCmp] at hVerCmp
  extract_lets -underBinder +onlyGivenNames jpEps at hVerCmp
  have hVerEps : jpEps () = .ok fp := by
    cases hwe : findDecodedWrite task.writes regPeEps with
    | none => rw [hwe] at hVerCmp; exact hVerCmp
    | some _ => rw [hwe] at hVerCmp; exact eite_ hVerCmp fun h => eite_ h id
  dsimp -zeta only [jpEps] at hVerEps
  extract_lets -underBinder +onlyGivenNames jpScl at hVerEps
  have hVerScl : jpScl () = .ok fp := by
    cases hws : findDecodedWrite task.writes regPeRedScale with
    | none => rw [hws] at hVerEps; exact hVerEps
    | some _ => rw [hws] at hVerEps; exact eite_ hVerEps fun h => eite_ h id
  dsimp -zeta only [jpScl] at hVerScl
  refine ebind hVerScl fun ports hPorts h => ?_
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 at h
  refine ebind h fun src1DmaTgt? hS1Tgt h => eite_ h fun h => ebind h fun resDmaTgt? hResTgt h => ?_
  extract_lets -underBinder +onlyGivenNames l2Accs0 at h
  refine ebind h fun wSrc1Base hS1BW h => ?_
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at h
  have hL2_1Step : ∃ l2_1 : Array VerifiedL2Access,
      (ports.1.isL2 = true →
        ∃ strC strH strD strN,
          vCheckExtentAxisStride task.writes dims.cin (2 * alignUp dims.win 8) 16 regSrc1ChanStride "src1ChanStride" "L2 PE reduce extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok strC ∧
          vCheckExtentAxisStride task.writes dims.hin (2 * alignUp dims.win 8) 16 regSrc1RowStride "src1RowStride" "L2 PE reduce extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok strH ∧
          vCheckExtentAxisStride task.writes dinU.toNat (2 * alignUp dims.win 8) 16 regSrc1RowBytesA "src1RowBytesA" "L2 PE reduce extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok strD ∧
          vCheckExtentAxisStride task.writes batchNU.toNat (2 * alignUp dims.win 8) 16 regSrc1RowBytesB "src1RowBytesB" "L2 PE reduce extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok strN ∧
          { lo := wSrc1Base.value.toNat,
            hi := wSrc1Base.value.toNat + alignUp ((dims.cin - 1) * strC + (dims.hin - 1) * strH + (dinU.toNat - 1) * strD + (batchNU.toNat - 1) * strN + 2 * alignUp dims.win 8) 64,
            isWrite := false, role := .src1L2 } ∈ l2_1.toList) ∧
      (ports.1.isL2 = false →
        ∃ wSrc1Row,
          task.writes.find? (fun x => x.byteAddr == regSrc1RowStride) = some wSrc1Row ∧
          wSrc1Row.value.toNat = dims.cin * dinU.toNat * (2 * min (alignUp dims.win 8) (max ((1 : Nat) <<< peCtrl.2.1) 32)) ∧
          { lo := wSrc1Base.value.toNat,
            hi := wSrc1Base.value.toNat + alignUp (dims.th * (dims.cin * dinU.toNat * (2 * min (alignUp dims.win 8) (max ((1 : Nat) <<< peCtrl.2.1) 32)))) 64,
            isWrite := true, role := .src1Stage } ∈ l2_1.toList) ∧
      jpL2_1 () l2_1 = .ok fp := by
    cases hL2 : ports.1.isL2 with
    | true =>
      rw [hL2] at h
      refine ebind4 h fun strC strH strD strN hSC hSH hSD hSN hK => ?_
      exact ⟨_, (fun _ => ⟨strC, strH, strD, strN, hSC, hSH, hSD, hSN, mem_toList_push_right _ _⟩),
        (fun hc => by cases hc), hK⟩
    | false =>
      rw [hL2] at h
      refine ebind4 h fun _ wSrc1Row _ _ _ hS1RW _ _ h =>
        eite_ h fun h => eite h fun hRowEq h => eite_ h fun h => eite_ h fun hK => ?_
      exact ⟨_, (fun hc => by cases hc),
        (fun _ => ⟨wSrc1Row, myRequireDecodedWrite_ok hS1RW, bne_eq_false_iff_eq.mp hRowEq, mem_toList_push_right _ _⟩), hK⟩
  rcases hL2_1Step with ⟨l2_1, hL2_1T, hL2_1F, h⟩
  dsimp -zeta only [jpL2_1] at h
  refine ebind h fun wResBase hResBW h => ?_
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at h
  have hL2_2Step : ∃ l2_2 : Array VerifiedL2Access,
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (ports.2.1 = true →
        { lo := wResBase.value.toNat, hi := wResBase.value.toNat + alignUp (batchNU.toNat * dims.cin * 16) 64,
          isWrite := true, role := .resL2 } ∈ l2_2.toList) ∧
      (ports.2.1 = false →
        { lo := wResBase.value.toNat, hi := wResBase.value.toNat + 2048,
          isWrite := true, role := .resStage } ∈ l2_2.toList) ∧
      jpL2_2 () l2_2 = .ok fp := by
    cases hL2 : ports.2.1 with
    | true =>
      rw [hL2] at h
      refine ebind_ h fun _ h => ?_
      extract_lets -underBinder +onlyGivenNames jpRC at h
      have hA : jpRC () = .ok fp :=
        eiteProp_branch h (fun h => ebind_ h fun _ h => eite_ h id) (fun h => ebind_ h fun _ h => h)
      dsimp -zeta only [jpRC] at hA
      extract_lets -underBinder +onlyGivenNames jpRN at hA
      have hB : jpRN () = .ok fp :=
        eiteProp_branch hA (fun h => ebind_ h fun _ h => eite_ h id) (fun h => ebind_ h fun _ h => h)
      dsimp -zeta only [jpRN] at hB
      exact ⟨_, (fun _ hx => mem_toList_push_left hx), (fun _ => mem_toList_push_right _ _), (fun hc => by cases hc), hB⟩
    | false =>
      rw [hL2] at h
      refine ebind_ h fun _ hK => ?_
      exact ⟨_, (fun _ hx => mem_toList_push_left hx), (fun hc => by cases hc), (fun _ => mem_toList_push_right _ _), hK⟩
  rcases hL2_2Step with ⟨l2_2, hL2_12, hL2_2T, hL2_2F, h⟩
  dsimp -zeta only [jpL2_2] at h
  refine ebind_ h fun _ h => ?_
  extract_lets -underBinder +onlyGivenNames jpD1 at h
  have hD1Step : ∃ d1 sy1,
      (∀ slot tgt off, src1DmaTgt? = some (slot, tgt, off) →
        ∃ dH dC dD dN,
          vCheckExtentAxisStride task.writes dims.hin (alignUp (2 * dims.win) 64) 64 regSrc1DmaRowStride "src1DmaRowStride" "PE reduce input DMA extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok dH ∧
          vCheckExtentAxisStride task.writes dims.cin (alignUp (2 * dims.win) 64) 64 regSrc1DmaPlaneStride "src1DmaPlaneStride" "PE reduce input DMA extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok dC ∧
          vCheckExtentAxisStride task.writes dinU.toNat (alignUp (2 * dims.win) 64) 64 regSrc1DmaDStride "src1DmaDStride" "PE reduce input DMA extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok dD ∧
          vCheckExtentAxisStride task.writes batchNU.toNat (alignUp (2 * dims.win) 64) 64 regSrc1DmaNStride "src1DmaNStride" "PE reduce input DMA extent=1" s!"task {task.taskIndex} (PE reduce)" = .ok dN ∧
          { resource := (vDmaTargetInfo info tgt).1, lo := off,
            hi := off + ((dims.hin - 1) * dH + (dims.cin - 1) * dC + (dinU.toNat - 1) * dD + (batchNU.toNat - 1) * dN + alignUp (2 * dims.win) 64),
            isWrite := false, port := .src1Dma } ∈ d1.toList) ∧
      jpD1 () d1 sy1 = .ok fp := by
    cases hS1 : src1DmaTgt? with
    | none => rw [hS1] at h; exact ⟨dramAccs0, sync0, (fun _ _ _ hc => by cases hc), h⟩
    | some p =>
      rw [hS1] at h; rcases p with ⟨slot, tgt, off⟩
      refine ebind h fun x hHdr h => eite_ h fun h =>
        ebind4 h fun dH dC dD dN hDH hDC hDD hDN h => eiteProp_ h fun hK => ?_
      have hResId : x.2.2.1 = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifySrcDmaHeader_ok hHdr)
      refine ⟨_, _, fun _ _ _ hEq => ?_, hK⟩
      rcases Option.some.inj hEq with ⟨_, rfl, rfl⟩
      refine ⟨dH, dC, dD, dN, hDH, hDC, hDD, hDN, ?_⟩
      rw [← hResId]; exact mem_toList_push_right _ _
  rcases hD1Step with ⟨d1, _, hD1Mem, h⟩
  dsimp -zeta only [jpD1] at h
  extract_lets -underBinder +onlyGivenNames jpD2 at h
  have hD2Step : ∃ d2 : Array VerifiedDramAccess,
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (∀ slot tgt off, resDmaTgt? = some (slot, tgt, off) →
        ∃ outC outN a,
          vCheckExtentAxisStride task.writes dims.cin 64 64 regResDmaPlaneStride "resDmaPlaneStride" "PE reduce output sC=1" s!"task {task.taskIndex} (PE reduce)" = .ok outC ∧
          vCheckExtentAxisStride task.writes batchNU.toNat 64 64 regResDmaNStride "resDmaNStride" "PE reduce output sN=1" s!"task {task.taskIndex} (PE reduce)" = .ok outN ∧
          a ∈ d2.toList ∧ a.resource = (vDmaTargetInfo info tgt).1 ∧ a.lo = off ∧
          a.hi = off + ((dims.cin - 1) * outC + (batchNU.toNat - 1) * outN + 64) ∧
          a.isWrite = true ∧ a.port = .resDma) ∧
      jpD2 () d2 = .ok fp := by
    cases hR1 : resDmaTgt? with
    | none => rw [hR1] at h; exact ⟨d1, (fun _ hx => hx), (fun _ _ _ hc => by cases hc), h⟩
    | some p =>
      rw [hR1] at h; rcases p with ⟨slot, tgt, off⟩
      refine ebind h fun x hHdr h => eite_ h fun h =>
        ebind_ h fun _ h => ebind h fun outC hOutC h => ebind h fun outN hOutN h =>
        eite_ h fun h => eiteProp_ h fun hK => ?_
      have hResId : x.1 = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifyResDmaHeader_ok hHdr)
      refine ⟨_, (fun _ hx => mem_toList_push_left hx), fun _ _ _ hEq => ?_, hK⟩
      rcases Option.some.inj hEq with ⟨_, rfl, rfl⟩
      exact ⟨outC, outN, _, hOutC, hOutN, mem_toList_push_right _ _, hResId, rfl, rfl, rfl, rfl⟩
  rcases hD2Step with ⟨d2, hD12, hD2Mem, h⟩
  dsimp -zeta only [jpD2] at h
  refine ebind_ h fun _ h => ebind_ h fun _ h => ebind_ h fun _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  have hL2Eq : fp.l2Accesses = l2_2 := congrArg VerifiedTaskFootprint.l2Accesses hFp
  have hDEq : fp.dramAccesses = d2 := congrArg VerifiedTaskFootprint.dramAccesses hFp
  -- Decode `hRed` and match dims/ports
  rcases decodePeReduceOp_extract hRed with
    ⟨_, sN, sC, sH, sD, w, th, kind, src, dst, srcStage?, dstStage?,
      hDims, hTh, hSrc, hDst, hSSL2, hSSSome, hDSL2, hDSSome, hOp⟩
  rcases vDecodeCommonDims_ok hDimsV with
    ⟨wWin, winU, wHin, hinU, wCin, _, _, _, _, _, wTH, thU,
      hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, _, _, _, _, _, _, _, _, hfTh, hThU, hdTh⟩
  rcases decodePeReduceDims_extract hDims with
    ⟨wW', winU', wH', hinU', wC', wD', dinU', wN', batchNU',
      hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfD', hDin', rfl, hfN', hBatchN', rfl⟩
  rcases decodeTh_extract hTh with ⟨wT', thU', hfT', hThU', rfl⟩
  have hfDin := myRequireDecodedWrite_ok hDinW
  have hfBatchN := myRequireDecodedWrite_ok hBatchNW
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfDin] at hfD'; cases hfD'; rw [hDinU] at hDin'; cases hDin'
  rw [hfBatchN] at hfN'; cases hfN'; rw [hBatchNU] at hBatchN'; cases hBatchN'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  rw [← hdW] at hSrc hOp; rw [← hdH] at hSrc hOp; rw [← hdC] at hSrc hDst hOp; rw [← hdTh] at hSSSome
  rcases vDecodeStdPortCfgs_ok hPorts with
    ⟨wSrc1Cfg, m1V, wResCfg, mResV, _, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, _, hResIsL2, _⟩
  rcases decodePeRedSrcPort_extract hSrc with ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  rcases decodePeRedDstPort_extract hDst with ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  rcases vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1Tgt (fun hne => (hS1DmaEx hne).2.2.2.2.2.2.2.2.2.2.2) with ⟨hS1TgtL2, hS1TgtDma⟩
  rcases vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgt (fun hne => (hResDmaEx hne).2.2.2.2.2.2.2) with ⟨hResTgtL2, hResTgtDma⟩
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfResB := myRequireDecodedWrite_ok hResBW
  rw [hOp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq
    by_cases hMode : m1V = portModeL2
    · rcases hS1L2Ex hMode with ⟨_, hIsL2, wB', hfB', hB, hC1, hC0, hH1, hH0, hD1, hD0, hN1, hN0⟩
      rw [hfS1B] at hfB'; cases hfB'
      rcases hL2_1T (hS1IsL2.trans (beq_iff_eq.mpr hMode)) with ⟨strC, strH, strD, strN, hSC, hSH, hSD, hSN, hMem⟩
      have hM := hL2_12 _ hMem; rw [← hL2Eq] at hM
      refine ⟨_, hM, trivial, Or.inl rfl, hB ▸ Nat.le_refl _, ?_⟩
      rw [PeRedSrcPort.extent, hIsL2, hB, vCheckExtentAxisStride_eq hC1 hC0 hSC,
        vCheckExtentAxisStride_eq hH1 hH0 hSH, vCheckExtentAxisStride_eq hD1 hD0 hSD,
        vCheckExtentAxisStride_eq hN1 hN0 hSN]
      exact Nat.le_refl _
    · exact absurd hEq (hS1DmaEx hMode).2.1
  · intro hNe
    by_cases hMode : m1V = portModeL2
    · exact absurd (hS1L2Ex hMode).1 hNe
    · rcases hS1TgtDma (hS1IsL2.trans (beq_eq_false_iff_ne.mpr hMode)) with ⟨slot, tgt, off, hSome, hResT, hB1, hTm⟩
      rcases hS1DmaEx hMode with ⟨_, _, hIsL2F, hH1, hH0, hC1, hC0, hD1, hD0, hN1, hN0, _⟩
      rcases hD1Mem slot tgt off hSome with ⟨dH, dC, dD, dN, hDH, hDC, hDD, hDN, hMem⟩
      have hExtEq : src.extent batchNU.toNat dims.cin dims.hin dinU.toNat dims.win =
          (dims.hin - 1) * dH + (dims.cin - 1) * dC + (dinU.toNat - 1) * dD +
            (batchNU.toNat - 1) * dN + alignUp (2 * dims.win) 64 := by
        rw [PeRedSrcPort.extent, hIsL2F, vCheckExtentAxisStride_eq hH1 hH0 hDH,
          vCheckExtentAxisStride_eq hC1 hC0 hDC, vCheckExtentAxisStride_eq hD1 hD0 hDD,
          vCheckExtentAxisStride_eq hN1 hN0 hDN]; rfl
      have hM := hD12 _ hMem; rw [← hDEq] at hM
      exact ⟨_, hM, rfl, dmaBarTarget_res_witness (isOutput := false) hResT hTm, rfl,
        by dsimp only; rw [hB1]; exact Nat.le_refl _, by dsimp only; rw [hB1, hExtEq]; exact Nat.le_refl _⟩
  · intro r hr
    by_cases hMode : m1V = portModeL2
    · rw [hSSL2 (hS1L2Ex hMode).1] at hr; cases hr
    · rcases hL2_1F (hS1IsL2.trans (beq_eq_false_iff_ne.mpr hMode)) with ⟨wSrc1Row, hfS1R, hRowVal, hMem⟩
      rcases hSSSome r hr with ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
      have hM := hL2_12 _ hMem; rw [← hL2Eq] at hM
      exact ⟨_, hM, trivial, Or.inr rfl, hLo ▸ Nat.le_refl _, by rw [hHi, hRowVal]; exact Nat.le_refl _⟩
  · intro hEq
    by_cases hMode : mResV = portModeL2
    · rcases hResL2Ex hMode with ⟨_, hIsL2, wB', hfB', hB⟩
      rw [hfResB] at hfB'; cases hfB'
      have hM := hL2_2T (hResIsL2.trans (beq_iff_eq.mpr hMode)); rw [← hL2Eq] at hM
      exact ⟨_, hM, trivial, Or.inr rfl, hB ▸ Nat.le_refl _, by rw [PeRedDstPort.extent, hIsL2, hB]; exact Nat.le_refl _⟩
    · exact absurd hEq (hResDmaEx hMode).2.1
  · intro hNe
    by_cases hMode : mResV = portModeL2
    · exact absurd (hResL2Ex hMode).1 hNe
    · rcases hResTgtDma (hResIsL2.trans (beq_eq_false_iff_ne.mpr hMode)) with ⟨slot, tgt, off, hSome, hResT, hBR, hTm⟩
      rcases hResDmaEx hMode with ⟨_, _, hIsL2F, hC1, hC0, hN1, hN0, _⟩
      rcases hD2Mem slot tgt off hSome with ⟨outC, outN, a, hOutC, hOutN, hMem, hResA, hLoA, hHiA, hWA, hPortA⟩
      have hExtEq : dst.extent batchNU.toNat dims.cin = (dims.cin - 1) * outC + (batchNU.toNat - 1) * outN + 64 := by
        rw [PeRedDstPort.extent, hIsL2F, vCheckExtentAxisStride_eq hC1 hC0 hOutC,
          vCheckExtentAxisStride_eq hN1 hN0 hOutN]; rfl
      rw [← hDEq] at hMem
      exact ⟨a, hMem, by unfold ConcurrentMachine.dramAccessOp; rw [hPortA],
        hResA ▸ dmaBarTarget_res_witness (isOutput := true) hResT hTm, hWA,
        by rw [hLoA, hBR]; exact Nat.le_refl _, by rw [hHiA, hBR, hExtEq]; exact Nat.le_refl _⟩
  · intro r hr
    by_cases hMode : mResV = portModeL2
    · rw [hDSL2 (hResL2Ex hMode).1] at hr; cases hr
    · have hM := hL2_2F (hResIsL2.trans (beq_eq_false_iff_ne.mpr hMode)); rw [← hL2Eq] at hM
      rcases hDSSome r hr with ⟨_, wB', hfB', hLo, hHi⟩
      rw [hfResB] at hfB'; cases hfB'
      exact ⟨_, hM, trivial, Or.inr rfl, hLo ▸ Nat.le_refl _, by rw [hHi]; exact Nat.le_refl _⟩

end Vane.Proofs
