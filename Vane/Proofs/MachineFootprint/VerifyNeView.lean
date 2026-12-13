module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyViewMatmul
import all Vane.Verify

public section

/-!
# NE View Op-Family Footprint Containment (`verifyNeViewTaskMulti_footprint`)
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.ConcurrentMachine Vane.Spec.MachineMicroOp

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

private theorem ebind4 {α1 α2 α3 α4 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {f : α1 → α2 → α3 → α4 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => f a1 a2 a3 a4) = .ok r)
    (k : ∀ a1 a2 a3 a4, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → f a1 a2 a3 a4 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 hf => k a1 a2 a3 a4 h1 h2 h3 h4 hf

private theorem ebind5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {f : α1 → α2 → α3 → α4 → α5 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => f a1 a2 a3 a4 a5) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → f a1 a2 a3 a4 a5 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 h => ebind h fun a5 h5 hf => k a1 a2 a3 a4 a5 h1 h2 h3 h4 h5 hf

private theorem ebind6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 h => ebind h fun a5 h5 h => ebind h fun a6 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf

private theorem neView_dram1_unwind
    {info : HwxInfo} {ws : Array DecodedWrite} {batchN c h w dIn taskId : Nat}
    {isFirst : Bool} {prefixMsg : String}
    {src1DmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {d0 : Array VerifiedDramAccess} {sync0 : TaskSyncInfo} {fp : VerifiedTaskFootprint}
    {mkSync : (Nat × Nat × BarResource × Nat × Bool × String) → TaskSyncInfo}
    {eOff : BarTarget → Nat → (Nat × Nat × BarResource × Nat × Bool × String) → String}
    {mInR mInP mInD mInN : Except String Nat}
    {eCap : BarTarget → Nat → (Nat × Nat × BarResource × Nat × Bool × String) → Nat → Nat → Nat → Nat → String}
    {k : Unit → Array VerifiedDramAccess → TaskSyncInfo → Except String VerifiedTaskFootprint} {P : Prop}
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
         let rawInExt := 2 * w + (h - 1) * inR + (c - 1) * inP + (dIn - 1) * inD + (batchN - 1) * inN
         let alignedInEnd := alignUp (off + rawInExt) 64
         if alignedInEnd > x.2.2.2.1 then throw (eCap tgt off x inR inP inD inN)
         let dramAccs := d0.push { resource := x.2.2.1, lo := off, hi := alignedInEnd, isWrite := false, port := .src1Dma }
         k () dramAccs sync
       else k () d0 sync0) = .ok fp)
    (cont : ∀ d1 sy1,
      (∀ slot tgt off, src1DmaTgt? = some (slot, tgt, off) →
        ∃ inR inP inD inN,
          off % 64 = 0 ∧ mInR = .ok inR ∧ mInP = .ok inP ∧ mInN = .ok inN ∧
          { resource := (vDmaTargetInfo info tgt).1, lo := off,
            hi := alignUp (off + (2 * w + (h - 1) * inR + (c - 1) * inP + (dIn - 1) * inD + (batchN - 1) * inN)) 64,
            isWrite := false, port := .src1Dma } ∈ d1.toList) →
      k () d1 sy1 = .ok fp → P) : P := by
  cases src1DmaTgt? with
  | none => exact cont d0 sync0 (fun _ _ _ hc => by cases hc) hVer
  | some p =>
    rcases p with ⟨slot, tgt, off⟩
    refine ebind hVer fun x hHdr h => eite h fun hOffMod h =>
      ebind4 h fun inR inP inD inN hR hP _ hN h => eiteProp_ h fun hK => ?_
    have hResId : x.2.2.1 = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifySrcDmaHeader_ok hHdr)
    refine cont _ _ (fun _ _ _ hEq => ?_) hK
    rcases Option.some.inj hEq with ⟨_, rfl, rfl⟩
    exact ⟨inR, inP, inD, inN, bne_eq_false_iff_eq.mp hOffMod, hR, hP, hN,
      hResId ▸ mem_toList_push_right _ _⟩

private theorem neView_dram2_unwind
    {info : HwxInfo} {ws : Array DecodedWrite} {batchN c h w dOut rw rch taskId : Nat}
    {direct : Bool} {prefixMsg : String}
    {resDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {d1 : Array VerifiedDramAccess} {fp : VerifiedTaskFootprint}
    {eOff : BarTarget → Nat → (BarResource × Nat × Bool × String) → String}
    {mOutR mOutP mOutD mOutN : Except String Nat}
    {cNoOvl : Nat → Nat → Nat → Bool} {eNoOvl : Nat → Nat → Nat → String}
    {eKCap eACap : BarTarget → Nat → (BarResource × Nat × Bool × String) → Nat → Nat → Nat → Nat → String}
    {mkCov : Nat → Nat → Nat → Nat → Nat → WriteCoverage}
    {k : Unit → Array VerifiedDramAccess → Except String VerifiedTaskFootprint} {P : Prop}
    (hVer :
      (if let some (_, tgt, off) := resDmaTgt? then do
         let x ← vVerifyResDmaHeader info ws tgt taskId direct prefixMsg
         if off % 64 != 0 then throw (eOff tgt off x)
         let outR ← mOutR
         let outP ← mOutP
         let outD ← mOutD
         let outN ← mOutN
         let rawK := 2 * w + (h - 1) * outR + (c - 1) * outP + (dOut - 1) * outD + (batchN - 1) * outN
         let alK := alignUp (off + rawK) 64
         if alK > x.2.1 then throw (eKCap tgt off x outR outP outD outN)
         if cNoOvl outR outP outN then throw (eNoOvl outR outP outN)
         let rawA := 2 * rw + (h - 1) * outR + (rch - 1) * outP + (dOut - 1) * outD + (batchN - 1) * outN
         let alA := alignUp (off + rawA) 64
         if alA > x.2.1 then throw (eACap tgt off x outR outP outD outN)
         let dramAccs := d1.push { resource := x.1, lo := off, hi := alA, isWrite := true, port := .resDma, coverage := mkCov off outN outD outP outR }
         k () dramAccs
       else k () d1) = .ok fp)
    (cont : ∀ d2,
      (∀ x ∈ d1.toList, x ∈ d2.toList) →
      (∀ slot tgt off, resDmaTgt? = some (slot, tgt, off) →
        ∃ outR outP outD outN cov,
          off % 64 = 0 ∧ mOutR = .ok outR ∧ mOutP = .ok outP ∧ mOutN = .ok outN ∧
          { resource := (vDmaTargetInfo info tgt).1, lo := off,
            hi := alignUp (off + (2 * rw + (h - 1) * outR + (rch - 1) * outP + (dOut - 1) * outD + (batchN - 1) * outN)) 64,
            isWrite := true, port := .resDma, coverage := cov } ∈ d2.toList) →
      k () d2 = .ok fp → P) : P := by
  cases resDmaTgt? with
  | none => exact cont d1 (fun _ hx => hx) (fun _ _ _ hc => by cases hc) hVer
  | some p =>
    rcases p with ⟨slot, tgt, off⟩
    refine ebind hVer fun x hHdr hv => eite hv fun hOffMod hv =>
      ebind4 hv fun outR outP outD outN hR hP _ hN hv =>
      eiteProp_ hv fun hv => eite_ hv fun hv => eiteProp_ hv fun hK => ?_
    have hResId : x.1 = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst (vVerifyResDmaHeader_ok hHdr)
    refine cont _ (fun _ hx => mem_toList_push_left hx) (fun _ _ _ hEq => ?_) hK
    rcases Option.some.inj hEq with ⟨_, rfl, rfl⟩
    refine ⟨outR, outP, outD, outN, mkCov off outN outD outP outR, bne_eq_false_iff_eq.mp hOffMod, hR, hP, hN, ?_⟩
    rw [← hResId]; exact mem_toList_push_right _ _

theorem verifyNeViewTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNeViewTaskMulti n hpNe hpPe info task = .ok fp)
    (hDec : decodeNeViewOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyNeViewTaskMulti at hVer
  refine ebind6 hVer fun _ _ _ dims dIn dOut _ _ _ hDimsV _ _ h =>
    ebind5 h fun batchNV _ wNeCommon wNeTile _ hBnV _ hNCW hNTW _ h =>
    eite h fun hDinEq h => eite_ h fun h => eite_ h fun h => eite_ h fun h => eite_ h fun h =>
    ebind6 h fun _ _ _ _ fU tOutU _ _ _ _ hFU hTOutU h =>
    ebind_ h fun _ h => eite_ h fun h => eite_ h fun h =>
    ebind_ h fun _ h => eite_ h fun h => eite_ h fun h =>
    ebind h fun ocgU hOcgU h => ebind h fun fatU hFatU h => ebind h fun wuU hWuU h =>
    eite_ h fun h => eite_ h fun h => eite_ h fun h => ?_
  dsimp -zeta only at h
  extract_lets -underBinder +onlyGivenNames jpTCW at h
  have hVerT : jpTCW () = .ok fp :=
    eite_branch h (fun h => eiteProp_ h fun h => by
      dsimp -zeta only at h
      exact eiteProp_ h fun h => by
        dsimp -zeta only at h
        exact eiteProp_ h id) id
  dsimp -zeta only [jpTCW] at hVerT
  refine ebind_ hVerT fun _ h => eite_ h fun h => ebind_ h fun _ h => eite_ h fun h =>
    ebind h fun ports hPorts h => eite_ h fun h => ebind h fun src1DmaTgt? hS1Tgt h =>
    eite_ h fun h => ebind h fun resDmaTgt? hResTgt h =>
    ebind h fun src1L2Acc hL2S1 h => ebind h fun resL2Acc hL2Res h => ebind_ h fun _ h => ?_
  extract_lets -underBinder +onlyGivenNames jpD1 at h
  refine neView_dram1_unwind (k := jpD1) h fun d1 _ hD1Mem h => ?_
  dsimp -zeta only [jpD1] at h
  extract_lets -underBinder +onlyGivenNames jpD2 at h
  refine neView_dram2_unwind (k := jpD2) h fun d2 hD12 hD2Mem h => ?_
  dsimp -zeta only [jpD2] at h
  refine ebind_ h fun _ h => ebind_ h fun _ h => ebind_ h fun _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  have hL2Eq : fp.l2Accesses = #[src1L2Acc, resL2Acc] := congrArg VerifiedTaskFootprint.l2Accesses hFp
  have hDEq : fp.dramAccesses = d2 := congrArg VerifiedTaskFootprint.dramAccesses hFp
  rcases decodeNeViewOp_extract hDec with
    ⟨batchN, c, h, w, th, ctrl, src, dst, srcStage?, dstStage?,
      hDims, hTh, hCtrl, hSrc, hDst, hSS, hDS, hOp⟩
  rcases vDecodeCommonDims_ok hDimsV with
    ⟨wWin, winU, wHin, hinU, wCin, _, _, _, _, _, wTH, thU,
      hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, _, _, _, _, _, _, _, _, hfTh, hThU, hdTh⟩
  rcases decodeNeViewDims_extract hDims with
    ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl,
      _, _, hBnNone, hBnSome⟩
  rcases decodeTh_extract hTh with ⟨wT', thU', hfT', hThU', rfl⟩
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'; rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  rw [← hdW] at hCtrl hSrc hDst hSS hOp; rw [← hdH] at hSrc hDst hOp
  rw [← hdC] at hCtrl hSrc hDst hSS hOp; rw [← hdTh] at hSS hDS
  have hD1Both : dIn = 1 ∧ dOut = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDinEq; exact hDinEq
  have hBnEq : batchNV = batchN := by
    rcases vDecodeOptDim16_ok hBnV with ⟨hNone, hSome⟩
    cases hf : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none => rw [hNone hf, hBnNone hf]
    | some wn =>
      rcases hSome wn hf with ⟨u, hu, hv⟩
      rcases hBnSome wn hf with ⟨u', hu', hv'⟩
      rw [hu] at hu'; cases hu'; rw [hv, hv']
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  rcases decodeNeViewCtrl_extract hCtrl with
    ⟨wNC', wNT', fU', tOutU', ocgU', fatU', wuU', hfNC', hF', hCtrlF, hTOut', hCtrlTcw,
      hfNT', hOcg', hCtrlOcg, hFat', hCtrlFat, hWu', hCtrlWu⟩
  rw [hfNC] at hfNC'; cases hfNC'; rw [hfNT] at hfNT'; cases hfNT'
  rw [hFU] at hF'; cases hF'; rw [hTOutU] at hTOut'; cases hTOut'
  rw [hOcgU] at hOcg'; cases hOcg'; rw [hFatU] at hFat'; cases hFat'; rw [hWuU] at hWu'; cases hWu'
  rcases vDecodeStdPortCfgs_ok hPorts with
    ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩
  rcases decodeNeViewSrcPort_extract hSrc with ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  rcases decodeNeViewDstPort_extract hDst with ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  rcases vResolveDmaPort_match (isOutput := false) (portBase := src.base) (portTgt := src.target) hS1IsL2 hS1Tgt
    (fun hne => by
      rcases hS1DmaEx hne with ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB1, _, _, _, hTm⟩
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB1, hTm⟩) with ⟨hS1TgtL2, hS1TgtDma⟩
  rcases vResolveDmaPort_match (isOutput := true) (portBase := dst.base) (portTgt := dst.target) hResIsL2 hResTgt
    (fun hne => by
      rcases hResDmaEx hne with ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hBR, _, _, _, hTm⟩
      exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hBR, hTm⟩) with ⟨hResTgtL2, hResTgtDma⟩
  let outC := (if ctrl.transposeCW = true then (dims.win, dims.cin) else (dims.cin, dims.win)).1
  let outW := (if ctrl.transposeCW = true then (dims.win, dims.cin) else (dims.cin, dims.win)).2
  have hL2_1 :
      (src.target = .l2 → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.lo ≤ src.base ∧
        src.base + src.extent batchN dims.cin dims.hin dims.win ≤ src1L2Acc.hi) ∧
      (∀ r, srcStage? = some r → l2OpTouches #[] (.s1 t) src1L2Acc ∧ src1L2Acc.isWrite = true ∧
        src1L2Acc.lo ≤ r.lo ∧ r.hi ≤ src1L2Acc.hi) := by
    rcases vVerifySrcL2Port_ok hL2S1 with ⟨wB, _, wR, hfB, _, hfR, hL2B, hStgB⟩
    cases hL : ports.1.isL2 with
    | true =>
      rcases hL2B hL with ⟨_, hAccEq⟩
      rcases hS1L2Ex (beq_iff_eq.mp (hS1IsL2.symm.trans hL)) with ⟨hTgtL2, hIsL2, wB', wR', hfB', hfR', hB, hR⟩
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'; rw [hAccEq]
      refine ⟨fun _ => ⟨trivial, hB ▸ Nat.le_refl _, ?_⟩, fun r hr => by rw [(decodeNeViewSrcStage_props hSS).1 hTgtL2] at hr; cases hr⟩
      rw [NeViewSrcPort.extent, hIsL2, hB, hR]; exact Nat.le_refl _
    | false =>
      have hTgtNe := (hS1DmaEx (beq_eq_false_iff_ne.mp (hS1IsL2.symm.trans hL))).2.1
      rw [hStgB hL]
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      rcases decodeNeViewSrcStage_some_extract (hSS.trans (congrArg Except.ok hr)) with ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨trivial, rfl, hLo ▸ Nat.le_refl _, by rw [hHi, hLo]; exact Nat.le_refl _⟩
  have hL2_2 :
      (dst.target = .l2 → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧ resL2Acc.lo ≤ dst.base ∧
        dst.base + dst.extent batchN outC dims.hin outW ≤ resL2Acc.hi) ∧
      (∀ r, dstStage? = some r → l2OpTouches #[] (.c t) resL2Acc ∧ resL2Acc.isWrite = true ∧
        resL2Acc.lo ≤ r.lo ∧ r.hi ≤ resL2Acc.hi) := by
    rcases vVerifyResL2Port_ok hL2Res with ⟨wB, hfB, hL2B, hDirB, hNonDirB⟩
    cases hL : ports.2.1 with
    | true =>
      rcases hL2B hL with ⟨_, wR, _, hfR, _, hAccEq⟩
      rcases hResL2Ex (beq_iff_eq.mp (hResIsL2.symm.trans hL)) with ⟨hTgtL2, hIsL2, _, wB', wR', hfB', hfR', hB, hR⟩
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'; rw [hAccEq]
      refine ⟨fun _ => ⟨trivial, rfl, hB ▸ Nat.le_refl _, ?_⟩, fun r hr => by rw [(decodeNeViewDstStage_props hDS).1 hTgtL2] at hr; cases hr⟩
      rw [NeViewDstPort.extent, hIsL2, hB, hR]; exact Nat.le_refl _
    | false =>
      have hTgtNe := (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL))).2.1
      cases hDir : ports.2.2.1 with
      | true =>
        rw [hDirB hL hDir]
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
        rcases decodeNeViewDstStage_some_extract (hDS.trans (congrArg Except.ok hr)) with
          ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩
        rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
        exact ⟨trivial, rfl, hLo ▸ Nat.le_refl _, by rw [hD1 hDir1, hLo, hCtrlF, hCtrlOcg, hCtrlFat, hCtrlWu]; exact Nat.le_refl _⟩
      | false =>
        rcases hNonDirB hL hDir with ⟨wR, hfR, hAccEq⟩
        rw [hAccEq]
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
        rcases decodeNeViewDstStage_some_extract (hDS.trans (congrArg Except.ok hr)) with
          ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩
        rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfB] at hfB'; cases hfB'
        rcases hDNe hDirNe1 with ⟨wR', hfR', hHi⟩
        rw [hfR] at hfR'; cases hfR'
        exact ⟨trivial, rfl, hLo ▸ Nat.le_refl _, by rw [hHi, hLo]; exact Nat.le_refl _⟩
  have hD1Cov : src.target ≠ .l2 →
      ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
        a.isWrite = false ∧ a.lo ≤ src.base ∧ src.base + src.extent batchN dims.cin dims.hin dims.win ≤ a.hi := by
    intro hNe
    by_cases hMode : m1V = portModeL2
    · exact absurd (hS1L2Ex hMode).1 hNe
    · rcases hS1TgtDma (hS1IsL2.trans (beq_eq_false_iff_ne.mpr hMode)) with ⟨slot, tgt, off, hSome, hResT, hB1, hTm⟩
      rcases hD1Mem slot tgt off hSome with ⟨inR, inP, inD, inN, hOff64, hInR, hInP, hInN, hMem⟩
      rcases hS1DmaEx hMode with ⟨_, _, hIsL2F, _, _, _, _, _, _, _, _, _, _, hDecR, hDecP, hDecN, _⟩
      have hEqR := vCheckNeViewDmaStride_eq hInR hDecR
      have hEqP := vCheckNeViewDmaStride_eq hInP hDecP
      have hEqN := vCheckNeViewDmaStride_eq (hBnEq ▸ hInN) hDecN
      have hEndEq : alignUp (off + (2 * dims.win + (dims.hin - 1) * inR + (dims.cin - 1) * inP + (dIn - 1) * inD + (batchNV - 1) * inN)) 64 =
          off + src.extent batchN dims.cin dims.hin dims.win := by
        rw [hD1Both.1, hBnEq, hEqR, hEqP, hEqN, alignUp64_add_left hOff64, NeViewSrcPort.extent, hIsL2F]
        simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, hMem, rfl, dmaBarTarget_res_witness (isOutput := false) hResT hTm, rfl,
        by dsimp only; rw [hB1]; exact Nat.le_refl _, by dsimp only; rw [hB1, hEndEq]; exact Nat.le_refl _⟩
  have hD2Cov : dst.target ≠ .l2 →
      ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
        a.isWrite = true ∧ a.lo ≤ dst.base ∧ dst.base + dst.extent batchN outC dims.hin outW ≤ a.hi := by
    intro hNe
    by_cases hMode : mResV = portModeL2
    · exact absurd (hResL2Ex hMode).1 hNe
    · rcases hResTgtDma (hResIsL2.trans (beq_eq_false_iff_ne.mpr hMode)) with ⟨slot, tgt, off, hSome, hResT, hBR, hTm⟩
      rcases hD2Mem slot tgt off hSome with ⟨outR, outP, outD, outN, cov, hOff64, hOutR, hOutP, hOutN, hMem⟩
      rcases hResDmaEx hMode with ⟨_, _, hIsL2F, _, _, _, _, _, _, _, _, _, _, hDecR, hDecP, hDecN, _⟩
      have hEqR := vCheckNeViewDmaStride_eq hOutR hDecR
      have hEqP := vCheckNeViewDmaStride_eq hOutP (hCtrlTcw ▸ hDecP)
      have hEqN := vCheckNeViewDmaStride_eq (hBnEq ▸ hOutN) hDecN
      have hOutCEq : (if (tOutU.toNat == 1) = true then (dims.cin, dims.win) else (dims.win, dims.cin)).2 = outC := by
        dsimp only [outC]; rw [hCtrlTcw]; cases (tOutU.toNat == 1) <;> rfl
      have hOutWEq : (if (tOutU.toNat == 1) = true then (dims.cin, dims.win) else (dims.win, dims.cin)).1 = outW := by
        dsimp only [outW]; rw [hCtrlTcw]; cases (tOutU.toNat == 1) <;> rfl
      have hEndEq : alignUp (off + (2 * (if (tOutU.toNat == 1) = true then (dims.cin, dims.win) else (dims.win, dims.cin)).1 +
          (dims.hin - 1) * outR + ((if (tOutU.toNat == 1) = true then (dims.cin, dims.win) else (dims.win, dims.cin)).2 - 1) * outP +
          (dOut - 1) * outD + (batchNV - 1) * outN)) 64 = off + dst.extent batchN outC dims.hin outW := by
        rw [hOutWEq, hOutCEq, hD1Both.2, hBnEq, hEqR, hEqP, hEqN, alignUp64_add_left hOff64, NeViewDstPort.extent, hIsL2F]
        simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, hMem, rfl, dmaBarTarget_res_witness (isOutput := true) hResT hTm, rfl,
        by dsimp only; rw [hBR]; exact Nat.le_refl _, by dsimp only; rw [hBR, hEndEq]; exact Nat.le_refl _⟩
  rw [hOp]
  have ha1 : src1L2Acc ∈ fp.l2Accesses.toList := by rw [hL2Eq]; exact List.Mem.head _
  have ha2 : resL2Acc ∈ fp.l2Accesses.toList := by rw [hL2Eq]; exact List.Mem.tail _ (List.Mem.head _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; rcases hL2_1.1 hEq with ⟨ht, hlo, hhi⟩; exact ⟨src1L2Acc, ha1, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; rcases hD1Cov hNe with ⟨a, ha, hop, hres, hw, hlo, hhi⟩; exact ⟨a, hDEq ▸ hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; rcases hL2_1.2 r hr with ⟨ht, hw, hlo, hhi⟩; exact ⟨src1L2Acc, ha1, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; rcases hL2_2.1 hEq with ⟨ht, hw, hlo, hhi⟩; exact ⟨resL2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; rcases hD2Cov hNe with ⟨a, ha, hop, hres, hw, hlo, hhi⟩; exact ⟨a, hDEq ▸ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; rcases hL2_2.2 r hr with ⟨ht, hw, hlo, hhi⟩; exact ⟨resL2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs
