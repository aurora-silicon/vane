module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import all Vane.Verify
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Standard 3D-DMA, `MemRegion`, Stage-Bound, and Control Phase Extractors

Shared phase-extraction lemmas for the six standard `MemRegion` / 3D-DMA op families
(`VerifyNeAct`, `VerifyNeChannelReduce`, `VerifyNeConv`, `VerifyNePool`, `VerifyPe`,
`VerifyPePool`). Not imported by `VerifyNeView`, `VerifyNeMatmul`, `VerifyPeReduce`,
`Refinement`, or `DonatedConcurrent`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. 3D DMA Strides, Bounds, and `MemRegion` Port Extraction
-- ============================================================================

private theorem ite_bt {α : Type} {c : Bool} {t e : α} (h : c = true) : (if c = true then t else e) = t := by cases h; rfl
private theorem ite_bf {α : Type} {c : Bool} {t e : α} (h : c = false) : (if c = true then t else e) = e := by cases h; rfl
private theorem ex_ite1 {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite h).2
private theorem ex_ite1p {α : Type} {p : Prop} [Decidable p] {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if p then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite_prop h).2

private def myVerifyDmaStridesAndBounds
    (writes : Array DecodedWrite) (c h w baseOff cap : Nat) (isSurface : Bool)
    (rowAddr planeAddr : Nat) (rowName planeName dirLabel targetLabel prefixMsg : String) :
    Except String (Nat × WriteCoverage) := do
  if baseOff % 64 != 0 then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} base offset {toHex baseOff} is not {64}-byte aligned"
  let rowStride ← match writes.find? (fun w => w.byteAddr == rowAddr) with
    | some wr =>
      let rs := wr.value.toNat
      if rs < 2 * w || rs % 64 != 0 then
        throw s!"{prefixMsg}: {dirLabel} row stride {rowName} ({rs}) must be >= {2 * w} and {64}-byte aligned"
      pure rs
    | none =>
      if h == 1 then pure (alignUp (2 * w) 64)
      else throw s!"{prefixMsg}: missing required register {rowName} ({toHex rowAddr}) for H={h} > 1"
  let planeStride ← match writes.find? (fun w => w.byteAddr == planeAddr) with
    | some wp =>
      let ps := wp.value.toNat
      if ps < h * rowStride || ps % 64 != 0 then
        throw s!"{prefixMsg}: {dirLabel} plane stride {planeName} ({ps}) must be >= H * rowStride ({h * rowStride}) and {64}-byte aligned"
      pure ps
    | none =>
      if c == 1 then pure (h * rowStride)
      else throw s!"{prefixMsg}: missing required register {planeName} ({toHex planeAddr}) for C={c} > 1"
  let rowBytes := alignUp (2 * w) 64
  let extent := if c == 0 || h == 0 then 0 else (c - 1) * planeStride + (h - 1) * rowStride + rowBytes
  if extent == 0 || baseOff + extent > cap then
    throw s!"{prefixMsg}: {dirLabel} range [{toHex baseOff}, {toHex (baseOff + extent)}) exceeds {targetLabel} capacity {cap}"
  if isSurface && rowStride > rowBytes && (baseOff % rowStride) + rowBytes > rowStride then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} row bleed: (baseOff % rowStride) ({toHex (baseOff % rowStride)}) + rowBytes ({rowBytes}) > rowStride ({rowStride})"
  if isSurface && c > 1 && planeStride > 0 && (baseOff % planeStride) + (h - 1) * rowStride + rowBytes > planeStride then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} plane bleed: (baseOff % planeStride) ({toHex (baseOff % planeStride)}) + (H-1)*rowStride + rowBytes ({(h - 1) * rowStride + rowBytes}) > planeStride ({planeStride})"
  let cov := classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 planeStride rowStride
  pure (extent, cov)

/-- Spec matching `decodeDmaMemPort`'s row/plane stride semantics (explicit register or `h = 1` / `c = 1` default). -/
@[expose] def DmaPortSpec (ws : Array DecodedWrite) (rowAddr planeAddr c h w : Nat) (p : MemPort) : Prop :=
  p.layout = .chw ∧
  (match ws.find? (fun x => x.byteAddr == rowAddr) with
   | some wr => p.rowStride = wr.value.toNat
   | none => h = 1 ∧ p.rowStride = alignUp (2 * w) 64) ∧
  (match ws.find? (fun x => x.byteAddr == planeAddr) with
   | some wp => p.chanStride = wp.value.toNat
   | none => c = 1 ∧ p.chanStride = h * p.rowStride)

private theorem myVerifyDmaStridesAndBounds_extent_ge
    {ws : Array DecodedWrite} {c h w cV hV wV baseOff cap : Nat} {isSurface : Bool}
    {rowAddr planeAddr : Nat} {rowName planeName dirLabel targetLabel prefixMsg : String}
    {ext : Nat} {cov : WriteCoverage} {p : MemPort}
    (hVer : myVerifyDmaStridesAndBounds ws cV hV wV baseOff cap isSurface
      rowAddr planeAddr rowName planeName dirLabel targetLabel prefixMsg = .ok (ext, cov))
    (hPort : DmaPortSpec ws rowAddr planeAddr c h w p)
    (hStr : mfPortStridesOk p c h w)
    (hc0 : 0 < c) (hh0 : 0 < h)
    (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV) :
    p.extent c h w ≤ ext := by
  rcases hPort with ⟨hLay, hRowSpec, hPlaneSpec⟩
  unfold mfPortStridesOk at hStr
  rw [hLay] at hStr
  rcases hStr with ⟨_, hRowDvd, hPlaneDvd, hRowGe, _⟩
  unfold myVerifyDmaStridesAndBounds at hVer
  have hVer := (ex_throw_ite hVer).2
  dsimp -zeta only at hVer
  extract_lets -underBinder +onlyGivenNames jpRow at hVer
  have hRowStep : ∃ rs : Nat,
      rs % 64 = 0 ∧ 2 * w + (h - 1) * p.rowStride ≤ (hV - 1) * rs + alignUp (2 * wV) 64 ∧ jpRow rs = .ok (ext, cov) := by
    cases hRow : ws.find? (fun x => x.byteAddr == rowAddr) with
    | some wr =>
      rw [hRow] at hRowSpec hVer
      obtain ⟨rs, hRsEq, hVer1⟩ := ex_bind_mf (ex_throw_ite hVer).2
      cases hRsEq
      have h1 : 2 * w ≤ alignUp (2 * wV) 64 := Nat.le_trans (Nat.mul_le_mul_left 2 hwLe) (alignUp_ge (2 * wV) 64)
      have h2 : (h - 1) * wr.value.toNat ≤ (hV - 1) * wr.value.toNat := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hhLe 1)
      refine ⟨wr.value.toNat, hRowSpec ▸ hRowDvd, ?_, hVer1⟩
      rw [hRowSpec]; omega
    | none =>
      rw [hRow] at hRowSpec hVer
      rcases hRowSpec with ⟨hh1, _⟩
      dsimp -zeta only at hVer
      cases hhV1 : (hV == 1) with
      | true =>
        rw [ite_bt hhV1] at hVer
        obtain ⟨rs, hRsEq, hVer1⟩ := ex_bind_mf hVer
        cases hRsEq
        have hhV : hV = 1 := beq_iff_eq.mp hhV1
        refine ⟨alignUp (2 * wV) 64, alignUp_dvd_64 _, ?_, hVer1⟩
        have h1 : 2 * w ≤ alignUp (2 * wV) 64 := Nat.le_trans (Nat.mul_le_mul_left 2 hwLe) (alignUp_ge (2 * wV) 64)
        rw [hh1, hhV]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.zero_add]; exact h1
      | false =>
        rw [ite_bf hhV1] at hVer; cases hVer
  obtain ⟨rs, hRs64, hRowBound, hVer1⟩ := hRowStep
  dsimp -zeta only [jpRow] at hVer1; clear hVer jpRow
  extract_lets -underBinder +onlyGivenNames jpPlane at hVer1
  have hPlaneStep : ∃ ps : Nat,
      ps % 64 = 0 ∧ (c - 1) * p.chanStride ≤ (cV - 1) * ps ∧ jpPlane ps = .ok (ext, cov) := by
    cases hPlane : ws.find? (fun x => x.byteAddr == planeAddr) with
    | some wp =>
      rw [hPlane] at hPlaneSpec hVer1
      obtain ⟨ps, hPsEq, hVer2⟩ := ex_bind_mf (ex_ite1 hVer1)
      cases hPsEq
      exact ⟨wp.value.toNat, hPlaneSpec ▸ hPlaneDvd,
        hPlaneSpec ▸ Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hcLe 1), hVer2⟩
    | none =>
      rw [hPlane] at hPlaneSpec hVer1
      rcases hPlaneSpec with ⟨hc1, _⟩
      dsimp -zeta only at hVer1
      cases hcV1 : (cV == 1) with
      | true =>
        rw [ite_bt hcV1] at hVer1
        obtain ⟨ps, hPsEq, hVer2⟩ := ex_bind_mf hVer1
        cases hPsEq
        refine ⟨hV * rs, ProofHelpers.mul_mod_zero_of_right hRs64, ?_, hVer2⟩
        rw [hc1, Nat.sub_self, Nat.zero_mul]; exact Nat.zero_le _
      | false =>
        rw [ite_bf hcV1] at hVer1; cases hVer1
  obtain ⟨ps, hPs64, hPlaneBound, hVer2⟩ := hPlaneStep
  dsimp -zeta only [jpPlane] at hVer2; clear hVer1 jpPlane
  have hVer3 := ex_ite1 (ex_ite1 (ex_ite1 hVer2)); clear hVer2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hVer3
  have hExtEq : ext = (cV - 1) * ps + (hV - 1) * rs + alignUp (2 * wV) 64 := by
    have h0 : (cV == 0 || hV == 0) = false := Bool.or_eq_false_iff.mpr
      ⟨beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le hc0 hcLe)),
       beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le hh0 hhLe))⟩
    rw [h0] at hVer3; exact hVer3.1.symm
  have hRawLe : 2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride ≤
      (cV - 1) * ps + (hV - 1) * rs + alignUp (2 * wV) 64 := by
    have hSum := Nat.add_le_add hRowBound hPlaneBound
    omega
  have hDvd : ((cV - 1) * ps + (hV - 1) * rs + alignUp (2 * wV) 64) % 64 = 0 :=
    ProofHelpers.add_mod_zero_of_both
      (ProofHelpers.add_mod_zero_of_both
        (ProofHelpers.mul_mod_zero_of_right hPs64)
        (ProofHelpers.mul_mod_zero_of_right hRs64))
      (alignUp_dvd_64 _)
  rw [MemPort.extent, hLay, hExtEq]
  exact alignUp_le_of_le_dvd hRawLe hDvd

private theorem decodeDmaStride_opt_jp {α : Type} {ws : Array DecodedWrite} {addr dim defVal : Nat}
    {err : String} {jp : Nat → Except String α} {r : α}
    (h : (match ws.find? (fun x => x.byteAddr == addr) with
      | some w => pure w.value.toNat >>= jp
      | none => if (dim == 1) = true then pure defVal >>= jp else Except.error err >>= jp) = .ok r) :
    ∃ sv,
      (match ws.find? (fun x => x.byteAddr == addr) with
       | some w => sv = w.value.toNat
       | none => dim = 1 ∧ sv = defVal) ∧
      jp sv = .ok r := by
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at h; dsimp -zeta only at h
    cases h1 : (dim == 1) with
    | true =>
      simp only [h1, ↓reduceIte] at h
      obtain ⟨sv, hP, h⟩ := ex_bind_mf h; cases hP
      exact ⟨defVal, ⟨beq_iff_eq.mp h1, rfl⟩, h⟩
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | some w =>
    rw [hf] at h
    obtain ⟨sv, hP, h⟩ := ex_bind_mf h; cases hP
    exact ⟨w.value.toNat, rfl, h⟩

private theorem decodeDmaMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w : Nat} {dir : SurfaceDirection} {label : String} {r : MemRegion}
    (hOk : decodeDmaMemPort info ws loAddr hiAddr dmaRowAddr dmaPlaneAddr dir c h w label = .ok r) :
    r.target ≠ .l2 ∧ DmaPortSpec ws dmaRowAddr dmaPlaneAddr c h w r.port ∧
    ∃ wLo wHi slot tgt,
      ws.find? (fun x => x.byteAddr == loAddr) = some wLo ∧
      ws.find? (fun x => x.byteAddr == hiAddr) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
      match tgt with
      | .surface s => r.target = (match (generalizing := false) dir with | .input => .inputSurf s.sect.addr s.span.toNat | .output => .outputSurf s.sect.addr s.span.toNat)
      | .scratch sc => r.target = .scratch sc.size.toNat
      | _ => False := by
  unfold decodeDmaMemPort at hOk
  obtain ⟨wLo, wHi, slot, hfLo, hfHi, hSLo, hOk⟩ := dmaBasePair_match_ok hOk
  extract_lets -underBinder +onlyGivenNames jpSlot at hOk
  obtain ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
  have hSHi : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hSHiNe
  dsimp -zeta only [jpSlot] at hOk
  extract_lets -underBinder +onlyGivenNames jpRow at hOk
  obtain ⟨row, hRowSpec, hOk⟩ := decodeDmaStride_opt_jp hOk
  dsimp -zeta only [jpRow] at hOk
  extract_lets -underBinder +onlyGivenNames jpPlane at hOk
  obtain ⟨plane, hPlaneSpec, hOk⟩ := decodeDmaStride_opt_jp hOk
  dsimp -zeta only [jpPlane] at hOk
  obtain ⟨⟨⟩, tgt, _, hRes, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have hPort : DmaPortSpec ws dmaRowAddr dmaPlaneAddr c h w
      { layout := .chw, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, chanStride := plane, rowStride := row } := by
    refine ⟨rfl, ?_, ?_⟩
    · cases hf : ws.find? (fun x => x.byteAddr == dmaRowAddr) <;> (rw [hf] at hRowSpec; exact hRowSpec)
    · cases hf : ws.find? (fun x => x.byteAddr == dmaPlaneAddr) <;> (rw [hf] at hPlaneSpec; exact hPlaneSpec)
  cases tgt with
  | surface s =>
    dsimp -zeta only at hOk
    cases (ex_ite_prop_err (ex_ite_err hOk).2).2
    cases dir <;> exact ⟨(fun h => by cases h), hPort, wLo, wHi, slot, .surface s, hfLo, hfHi, hSLo, hSHi, hRes, rfl, rfl⟩
  | scratch sc =>
    dsimp -zeta only at hOk
    cases (ex_ite_prop_err (ex_ite_err hOk).2).2
    exact ⟨(fun h => by cases h), hPort, wLo, wHi, slot, .scratch sc, hfLo, hfHi, hSLo, hSHi, hRes, rfl, rfl⟩
  | kernel _ | configZero => cases hOk

private theorem decodeMemPort_extract_aux (isRes : Bool) {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgA l2B l2C l2R fmtA loA hiA dmaR dmaP c h w : Nat} {cfgNm lbl : String} {r : MemRegion}
    (hOk : (if isRes then decodeResMemPort info ws c h w lbl
            else decodeSrcMemPort info ws cfgA cfgNm l2B l2C l2R fmtA loA hiA dmaR dmaP c h w lbl) = .ok r) :
    ∃ cfgW mode, ws.find? (·.byteAddr == if isRes then regResCfg else cfgA) = some cfgW ∧
      decodeFieldChecked (if isRes then resCfgMultiLayout else portCfgMultiLayout cfgNm) cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 → r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR, ws.find? (·.byteAddr == if isRes then regResBase else l2B) = some wB ∧
          ws.find? (·.byteAddr == if isRes then regResChanStride else l2C) = some wC ∧
          ws.find? (·.byteAddr == if isRes then regResRowStride else l2R) = some wR ∧
          r.port.base = wB.value.toNat ∧ r.port.chanStride = wC.value.toNat ∧ r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 → mode = portModeDma ∧ r.target ≠ .l2 ∧
        DmaPortSpec ws (if isRes then regResDmaRowStride else dmaR) (if isRes then regResDmaPlaneStride else dmaP) c h w r.port ∧
        ∃ wLo wHi slot tgt, ws.find? (·.byteAddr == if isRes then regResBaseLo else loA) = some wLo ∧
          ws.find? (·.byteAddr == if isRes then regResBaseHi else hiA) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧ resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with | .surface s => r.target = if isRes then .outputSurf s.sect.addr s.span.toNat else .inputSurf s.sect.addr s.span.toNat
                         | .scratch sc => r.target = .scratch sc.size.toNat | _ => False) := by
  cases isRes <;> simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢ <;>
  · first | unfold decodeSrcMemPort at hOk | unfold decodeResMemPort at hOk
    obtain ⟨_, mode, _, hCfg, hMode, _, h1⟩ := ProofHelpers.except_bind_3 hOk; clear hOk
    obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg; have h2 := ex_ite1 h1; clear h1
    refine ⟨cfgW, mode, hfCfg, hMode, fun hL2 => ?_, fun hNe => ?_⟩
    · subst hL2; rw [ite_bt (BEq.refl _)] at h2
      obtain ⟨_, _, _, ⟨⟩, hB, hC, hR, _, h3⟩ := ProofHelpers.except_bind_4 h2; cases ex_ite1p h3
      obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB; obtain ⟨wC, hfC, rfl⟩ := reg_eq_find hC; obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨rfl, rfl, wB, wC, wR, hfB, hfC, hfR, rfl, rfl, rfl⟩
    · rw [ite_bf (beq_eq_false_iff_ne.mpr hNe)] at h2
      by_cases hDma : mode = portModeDma
      · subst hDma; rw [ite_bt (BEq.refl _)] at h2; obtain ⟨_, _, h3⟩ := ex_bind_mf h2
        exact ⟨rfl, decodeDmaMemPort_extract (ex_ite1 h3)⟩
      · rw [ite_bf (beq_eq_false_iff_ne.mpr hDma)] at h2; cases h2

theorem decodeSrcMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgAddr : Nat} {cfgName : String}
    {l2BaseAddr l2ChanAddr l2RowAddr fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr : Nat}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeSrcMemPort info ws cfgAddr cfgName l2BaseAddr l2ChanAddr l2RowAddr
      fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == cfgAddr) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout cfgName) cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
          ws.find? (fun w => w.byteAddr == l2ChanAddr) = some wC ∧
          ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ DmaPortSpec ws dmaRowAddr dmaPlaneAddr c h w r.port ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
          ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => r.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) :=
  decodeMemPort_extract_aux false hOk

theorem decodeResMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
          ws.find? (fun w => w.byteAddr == regResChanStride) = some wC ∧
          ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ DmaPortSpec ws regResDmaRowStride regResDmaPlaneStride c h w r.port ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => r.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) :=
  decodeMemPort_extract_aux true (cfgA := 0) (l2B := 0) (l2C := 0) (l2R := 0) (fmtA := 0)
    (loA := 0) (hiA := 0) (dmaR := 0) (dmaP := 0) (cfgNm := "") hOk

-- ============================================================================
-- 2. Stage Extraction & Standard Op Decoders
-- ============================================================================

theorem decodeSrcStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {src : MemRegion} {sh th l2BaseAddr l2RowAddr : Nat} {label : String} {r : L2Range}
    (hOk : decodeSrcStage ws isNeAct src sh th l2BaseAddr l2RowAddr label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
      ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + (if isNeAct then th else if sh > 1 then th else 1) * wR.value.toNat :=
  decodeSrcStage_reg2_ok hOk

private theorem decodeResStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {dst : MemRegion} {c w th : Nat} {label : String} {r : L2Range}
    (hOk : decodeResStage ws isNeAct dst c w th label = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg directU wB,
      ws.find? (fun w => w.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok directU ∧
      ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (directU = 1 →
        if isNeAct then
          ∃ wNC fU wNT fatU wuU,
            ws.find? (fun w => w.byteAddr == regNeCommon) = some wNC ∧
            decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧
            ws.find? (fun w => w.byteAddr == regNeTile) = some wNT ∧
            decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
            decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
            r.hi = wB.value.toNat + neDirectResBytes fU.toNat fatU.toNat wuU.toNat 0
        else
          ∃ wPT kU,
            ws.find? (fun w => w.byteAddr == regPeTile) = some wPT ∧
            decodeFieldChecked peTileLayout wPT.value "k" = .ok kU ∧
            let stripW := (1 : Nat) <<< kU.toNat
            let expDrow := 2 * min (alignUp w 8) (max stripW 32)
            r.hi = wB.value.toNat + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64) ∧
      (directU ≠ 1 →
        ∃ wR, ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.hi = wB.value.toNat + th * wR.value.toNat) := by
  obtain ⟨hNe, hOk⟩ := decodeStage_nonL2_ok hOk
  obtain ⟨cfgV, dirU, bV, hCfg, hDir, hB, hOk⟩ := ProofHelpers.except_bind_3 hOk
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
  cases hD : (dirU == 1) with
  | true =>
    have hD1 : dirU = 1 := beq_iff_eq.mp hD
    simp only [hD, ↓reduceIte] at hOk
    cases isNeAct with
    | true =>
      simp only [↓reduceIte] at hOk
      obtain ⟨ncV, fU, ntV, fatU, wuU, hNC, hF, hNT, hFat, hWu, hOk⟩ := ProofHelpers.except_bind_5 hOk
      cases checkStageRange_map_some_ok hOk
      obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
      obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
      exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun _ => ⟨wNC, fU, wNT, fatU, wuU, hfNC, hF, hfNT, hFat, hWu, rfl⟩, fun hNe => absurd hD1 hNe⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨ptV, kU, hPT, hK, hOk⟩ := ProofHelpers.except_bind_2 hOk
      cases checkStageRange_map_some_ok hOk
      obtain ⟨wPT, hfPT, rfl⟩ := reg_eq_find hPT
      exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun _ => ⟨wPT, kU, hfPT, hK, rfl⟩, fun hNe => absurd hD1 hNe⟩
  | false =>
    have hDNe : dirU ≠ 1 := beq_eq_false_iff_ne.mp hD
    simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    cases checkStageRange_map_some_ok hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
      fun hEq1 => absurd hEq1 hDNe, fun _ => ⟨wR, hfR, rfl⟩⟩

private theorem decodeDims_extract {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧
      h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      c = wCin.value.toNat := by
  unfold decodeDims at hOk
  obtain ⟨wW, winU, wH, hinU, cV, _, hW, hWin, hH, hHin, hC, _, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨_, _, _, _, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_4 hOk
  have hPure := checkOptReg_ok (ProofHelpers.except_ite_throw_2 hOk).2.2
  cases hPure
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩

theorem decodeOneSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {f : UInt16 → UInt16} {op : DecodedTaskOp}
    (hOk : decodeOneSrcOp info ws known isNeAct f = .ok op) :
    ws.find? (fun w => !known.contains w.byteAddr) = none ∧
    ∃ c h w th src dst srcStage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c h w "source port" = .ok src ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage? ∧
      decodeResStage ws isNeAct dst c w th "result port" = .ok dstStage? ∧
      op = .oneSrc c h w src dst srcStage? dstStage? f := by
  unfold decodeOneSrcOp at hOk
  obtain ⟨hKn, hOk⟩ := checkKnownRegs_ok hOk
  obtain ⟨⟨c, h, w⟩, th, hDims, hTh, hOk⟩ := ProofHelpers.except_bind_2 hOk
  obtain ⟨src, dst, ⟨⟩, srcStage?, dstStage?, ⟨⟩, hSrc, hDst, _, hSS, hDS, _, hPure⟩ :=
    ProofHelpers.except_bind_6 (checkOptReg_ok hOk)
  cases hPure
  exact ⟨hKn, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩

theorem decodeTwoSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeTwoSrcOp info ws = .ok op) :
    ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none ∧
    ∃ bop c h w th bcast c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      reg ws regPeBcast "peBcast" = .ok bcast ∧
      srcDims bcast "src1" c h w = .ok (c1, h1, w1) ∧
      srcDims bcast "src2" c h w = .ok (c2, h2, w2) ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c1 h1 w1 "source 1 port" = .ok src1 ∧
      decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
        regSrc2Base regSrc2ChanStride regSrc2RowStride
        regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
        c2 h2 w2 "source 2 port" = .ok src2 ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port" = .ok src1Stage? ∧
      decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port" = .ok src2Stage? ∧
      decodeResStage ws false dst c w th "result port" = .ok dstStage? ∧
      op = .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop := by
  unfold decodeTwoSrcOp at hOk
  extract_lets -underBinder +onlyGivenNames jpOp at hOk
  have hOpEx : ∃ bop, jpOp bop = .ok op := by
    cases hf : ws.find? (fun x => x.byteAddr == regPeOp) with
    | none => rw [hf] at hOk; cases hOk
    | some w =>
      rw [hf] at hOk; dsimp -zeta only at hOk
      cases hb : BinaryOp.ofWord? w.value with
      | none => rw [hb] at hOk; cases hOk
      | some bop =>
        rw [hb] at hOk
        obtain ⟨b, hbEq, hOk⟩ := ex_bind_mf hOk
        cases hbEq; exact ⟨bop, hOk⟩
  obtain ⟨bop, hOk⟩ := hOpEx
  dsimp -zeta only [jpOp] at hOk
  obtain ⟨hKn, hOk⟩ := checkKnownRegs_ok hOk
  obtain ⟨⟨c, h, w⟩, th, bcast, ⟨c1, h1, w1⟩, ⟨c2, h2, w2⟩, src1, hDims, hTh, hBcast, hD1, hD2, hSrc1, hOk⟩ :=
    ProofHelpers.except_bind_6 hOk
  obtain ⟨src2, dst, ⟨⟩, ⟨⟩, src1Stage?, src2Stage?, hSrc2, hDst, _, _, hSS1, hSS2, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨dstStage?, ⟨⟩, hDS, _, hPure⟩ := ProofHelpers.except_bind_2 hOk
  cases hPure
  exact ⟨hKn, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
    hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, rfl⟩

theorem decodeNeChannelReduceDims_extract {ws : Array DecodedWrite}
    {cin h w : Nat}
    (hOk : decodeNeChannelReduceDims ws = .ok (cin, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ cin = wCin.value.toNat := by
  unfold decodeNeChannelReduceDims at hOk
  obtain ⟨vW, winU, vH, hinU, vC, _, hW, hWin, hH, hHin, hC, _, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨_, _, _, _, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_4 hOk
  have hPure := checkOptReg_ok (ProofHelpers.except_ite_throw_3 hOk).2.2.2
  cases hPure
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩

theorem decodeNeChannelReduceOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeChannelReduceOp info ws = .ok op) :
    ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) = none ∧
    ∃ cin h w th kind src dst srcStage? dstStage?,
      decodeNeChannelReduceDims ws = .ok (cin, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin h w "source port" = .ok src ∧
      decodeResMemPort info ws 1 h w "result port" = .ok dst ∧
      decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage? ∧
      decodeResStage ws true dst 1 w th "result port" = .ok dstStage? ∧
      op = .neChannelReduce cin h w kind src dst srcStage? dstStage? := by
  unfold decodeNeChannelReduceOp at hOk
  obtain ⟨hKn, hOk⟩ := checkKnownRegs_ok hOk
  obtain ⟨⟨cin, h, w⟩, _, hDims, _, hOk⟩ := ProofHelpers.except_bind_2 hOk
  obtain ⟨_, _, _, _, hOk⟩ := ProofHelpers.except_bind_2 (ex_ite_err hOk).2
  obtain ⟨_, _, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 (ex_ite_err hOk).2
  obtain ⟨_, _, _, _, hOk⟩ := ProofHelpers.except_bind_2 (ex_ite_err hOk).2
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf (ex_ite_err hOk).2
  obtain ⟨kind, src, dst, ⟨⟩, srcStage?, dstStage?, _, hSrc, hDst, _, hSS, hDS, hOk1⟩ :=
    ProofHelpers.except_bind_6 (checkOptReg_ok hOk)
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  cases hPure
  exact ⟨hKn, cin, h, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩

-- ============================================================================
-- 3. Control, Dimension-Match, 3D-DMA Append, and L2 Coverage Phases
-- ============================================================================

theorem vDecodeCommonDims_match_dims {ws : Array DecodedWrite} {d : DecodedCommonDims}
    {c h w th : Nat}
    (hV : vDecodeCommonDims ws = .ok d)
    (hDims : decodeDims ws = .ok (c, h, w))
    (hTh : decodeTh ws h = .ok th) :
    c = d.cin ∧ h = d.hin ∧ w = d.win ∧ th = d.th := by
  obtain ⟨wWin, winU, wHin, hinU, wCin, _, _, _, _, _, wTH, thU,
    hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, _, _, _, _, _, _, _, _, hfTh, hThU, hdTh⟩ :=
    vDecodeCommonDims_ok hV
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl⟩ :=
    decodeDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  exact ⟨hdC.symm, hdH.symm, hdW.symm, hdTh.symm⟩

/-- Elimination lemma for `Vane.Verify.vDecodeNeCtrl`. -/
theorem vDecodeNeCtrl_ok {target : Target} {ws : Array DecodedWrite}
    {logNE maxShMax : Nat} {allowWide3x3 : Bool} {reqOcg? : Option Nat} {prefixMsg : String}
    {ctrl : DecodedNeCtrl}
    (h : vDecodeNeCtrl target ws logNE maxShMax allowWide3x3 reqOcg? prefixMsg = .ok ctrl) :
    ∃ wNC wNT fU ocgU fatU wuU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧ ctrl.f = fU.toNat ∧
      ws.find? (fun x => x.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "ocg" = .ok ocgU ∧ ctrl.ocg = ocgU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧ ctrl.fat = fatU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧ ctrl.wu = wuU.toNat := by
  unfold vDecodeNeCtrl at h
  obtain ⟨_, wNC, wNT, _, hNCW, hNTW, h1⟩ := ProofHelpers.except_bind_3 h; clear h
  obtain ⟨_, _, _, _, fU, _, _, _, _, _, hFU, _, h2⟩ := ProofHelpers.except_bind_6 (ex_ite1 h1); clear h1
  obtain ⟨ocgU, fatU, wuU, hOcgU, hFatU, hWuU, h3⟩ :=
    ProofHelpers.except_bind_3 (ex_ite1 (ex_ite1 (ex_ite1 h2))); clear h2
  extract_lets -underBinder +onlyGivenNames wuV jpOcg at h3
  have h4 : jpOcg () = Except.ok ctrl := by
    cases reqOcg? with
    | none => exact h3
    | some _ => exact ex_ite1 h3
  dsimp -zeta only [jpOcg] at h4; clear h3 jpOcg
  have h5 := ex_ite1p h4; clear h4; dsimp -zeta only at h5
  have h6 := ex_ite1p h5; clear h5; dsimp -zeta only at h6
  cases ex_ite1 (ex_ite1 h6)
  exact ⟨wNC, wNT, fU, ocgU, fatU, wuU, myRequireDecodedWrite_ok hNCW, hFU, rfl,
    myRequireDecodedWrite_ok hNTW, hOcgU, rfl, hFatU, rfl, hWuU, rfl⟩

/-- Elimination lemma for `Vane.Verify.vDecodePeCtrl`. -/
theorem vDecodePeCtrl_ok {ws : Array DecodedWrite} {allowedModes : Array UInt32}
    {prefixMsg : String} {peMode : UInt32} {k m : Nat}
    (h : vDecodePeCtrl ws allowedModes prefixMsg = .ok (peMode, k, m)) :
    ∃ wPc wPt kU,
      ws.find? (fun x => x.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peMode ∧
      ws.find? (fun x => x.byteAddr == regPeTile) = some wPt ∧
      decodeFieldChecked peTileLayout wPt.value "k" = .ok kU ∧ k = kU.toNat := by
  unfold vDecodePeCtrl at h
  obtain ⟨wPc, wPt, _, hPcW, hPtW, _, h⟩ := ProofHelpers.except_bind_3 h
  obtain ⟨pm, hPm, h⟩ := ex_bind_mf (ex_throw_ite h).2
  obtain ⟨kU, _, hKU, _, hP⟩ := ProofHelpers.except_bind_2 (ex_throw_ite h).2
  cases hP
  exact ⟨wPc, wPt, kU, myRequireDecodedWrite_ok hPcW, hPm, myRequireDecodedWrite_ok hPtW, hKU, rfl⟩

/-- Unified parametric 3D-DMA append soundness core shared by `src1`, `src2`, and `res`. -/
private theorem vAppendDma3D_core
    {α : Type} {getD : α → Array VerifiedDramAccess}
    {info : HwxInfo} {ws : Array DecodedWrite} {t c h w cV hV wV rowAddr planeAddr : Nat}
    {isL2 isOutput : Bool} {op : MicroOp} {mV : UInt32} {reg : MemRegion}
    {d0 : Array VerifiedDramAccess} {out : α}
    {dmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {step : BarTarget → Nat → Except String α} {noDma : α}
    (hNoDma : getD noDma = d0)
    (hStep : ∀ tgt off res, step tgt off = .ok res →
      ∃ acc ext cov rowName planeName dirLabel prefixMsg,
        getD res = d0.push acc ∧
        myVerifyDmaStridesAndBounds ws cV hV wV off (vDmaTargetInfo info tgt).2.1 (vDmaTargetInfo info tgt).2.2.1
          rowAddr planeAddr rowName planeName dirLabel (vDmaTargetInfo info tgt).2.2.2 prefixMsg = .ok (ext, cov) ∧
        acc.resource = (vDmaTargetInfo info tgt).1 ∧
        acc.lo = off ∧ acc.hi = off + ext ∧
        acc.isWrite = isOutput ∧ op = dramAccessOp t acc)
    (hIsL2 : isL2 = (mV == portModeL2))
    (hL2Ex : mV = portModeL2 → reg.target = .l2)
    (hTgtL2 : isL2 = true → dmaTgt? = none)
    (hTgtDma : isL2 = false → ∃ slot tgt off, dmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ reg.port.base = off ∧
      match tgt with
      | .surface s =>
        if isOutput then reg.target = .outputSurf s.sect.addr s.span.toNat
        else reg.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => reg.target = .scratch sc.size.toNat
      | _ => False)
    (hPort : mV ≠ portModeL2 → DmaPortSpec ws rowAddr planeAddr c h w reg.port)
    (hStr : mfPortStridesOk reg.port c h w)
    (hc0 : 0 < c) (hh0 : 0 < h) (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV)
    (hOk : (if let some (_, tgt, off) := dmaTgt? then step tgt off else pure noDma) = .ok out) :
    (∀ x ∈ d0.toList, x ∈ (getD out).toList) ∧
    (reg.target ≠ .l2 →
      ∃ a ∈ (getD out).toList, op = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) reg.target a.resource ∧
        a.isWrite = isOutput ∧ a.lo ≤ reg.port.base ∧ reg.port.base + reg.port.extent c h w ≤ a.hi) := by
  cases hL : isL2 with
  | true =>
    have hModeL2 : mV = portModeL2 := beq_iff_eq.mp (hIsL2.symm.trans hL)
    cases dmaTgt? with
    | none =>
      cases hOk; rw [hNoDma]
      exact ⟨fun _ hx => hx, fun hne => absurd (hL2Ex hModeL2) hne⟩
    | some _ => cases hTgtL2 hL
  | false =>
    obtain ⟨slot, tgt, off, hSome, hResT, hBase, hTgtMatch⟩ := hTgtDma hL
    have hModeNe : mV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hIsL2.symm.trans hL)
    rw [hSome] at hOk
    obtain ⟨acc, ext, cov, _, _, _, _, hPush, hExt, hResId, hLo, hHi, hW, hOp⟩ := hStep tgt off out hOk
    have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hPort hModeNe) hStr hc0 hh0 hcLe hhLe hwLe
    have hMemRes : MemTargetRes info (mySurfRes info) reg.target (vDmaTargetInfo info tgt).1 :=
      dmaBarTarget_res_witness hResT hTgtMatch
    rw [hPush]
    refine ⟨fun _ hx => mem_toList_push_left hx, fun _ =>
      ⟨acc, mem_toList_push_right _ _, hOp, hResId ▸ hMemRes, hW,
       by rw [hLo, hBase]; exact Nat.le_refl _,
       by rw [hHi, hBase]; exact Nat.add_le_add_left hExtGe _⟩⟩

private theorem vVerifySrcDma3D_step
    {info : HwxInfo} {ws : Array DecodedWrite} {t cV hV wV taskId : Nat}
    {depAddr cfgAddr fmtAddr rowAddr planeAddr : Nat}
    {depName cfgName fmtName rowName planeName prefixMsg : String}
    {port : DramAccessPort} {op : MicroOp} {isFirst : Bool}
    {tgt : BarTarget} {off dk dd : Nat} {acc : VerifiedDramAccess}
    {d0 : Array VerifiedDramAccess} {syOut : TaskSyncInfo}
    (hOp : ∀ r lo hi, op = dramAccessOp t { resource := r, lo := lo, hi := hi, isWrite := false, port := port })
    (hAcc : vVerifySrcDma3D info ws tgt cV hV wV off
        depAddr cfgAddr fmtAddr rowAddr planeAddr
        depName cfgName fmtName rowName planeName port taskId isFirst prefixMsg = .ok (dk, dd, acc)) :
    ∃ (acc' : VerifiedDramAccess) (ext : Nat) (cov : WriteCoverage) (rNm pNm dLbl pMsg : String),
      (d0.push acc, syOut).1 = d0.push acc' ∧
      myVerifyDmaStridesAndBounds ws cV hV wV off (vDmaTargetInfo info tgt).2.1 (vDmaTargetInfo info tgt).2.2.1
        rowAddr planeAddr rNm pNm dLbl (vDmaTargetInfo info tgt).2.2.2 pMsg = .ok (ext, cov) ∧
      acc'.resource = (vDmaTargetInfo info tgt).1 ∧
      acc'.lo = off ∧ acc'.hi = off + ext ∧ acc'.isWrite = false ∧ op = dramAccessOp t acc' := by
  unfold vVerifySrcDma3D at hAcc
  obtain ⟨⟨_, _, resId, cap, isSurf, lbl⟩, ⟨ext, cov⟩, hHdr, hExt, hP2⟩ := ProofHelpers.except_bind_2 hAcc
  have hInfo := vVerifySrcDmaHeader_ok hHdr
  have h1 : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst hInfo
  have h2 : cap = (vDmaTargetInfo info tgt).2.1 := congrArg (fun x => x.2.1) hInfo
  have h3 : isSurf = (vDmaTargetInfo info tgt).2.2.1 := congrArg (fun x => x.2.2.1) hInfo
  have h4 : lbl = (vDmaTargetInfo info tgt).2.2.2 := congrArg (fun x => x.2.2.2) hInfo
  subst h1; subst h2; subst h3; subst h4; cases hP2
  exact ⟨_, ext, cov, rowName, planeName, "input DMA", prefixMsg, rfl, hExt, rfl, rfl, rfl, rfl, hOp _ _ _⟩

/-- Unified soundness extraction for `Vane.Verify.vAppendSrc1Dma3D` (`isSrc2 := false`)
    and `Vane.Verify.vAppendSrc2Dma3D` (`isSrc2 := true`). -/
theorem vAppendSrcDma3D_ok (isSrc2 : Bool)
    {info : HwxInfo} {ws : Array DecodedWrite} {t c h w cV hV wV taskId : Nat}
    {isL2 isFirst : Bool} {prefixMsg : String} {mV : UInt32} {src : MemRegion}
    {d0 d1 : Array VerifiedDramAccess} {sy0 sy1 : TaskSyncInfo}
    {srcDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    (hIsL2 : isL2 = (mV == portModeL2))
    (hL2Ex : mV = portModeL2 → src.target = .l2)
    (hTgtL2 : isL2 = true → srcDmaTgt? = none)
    (hTgtDma : isL2 = false → ∃ slot tgt off, srcDmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ src.port.base = off ∧
      match tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hPort : mV ≠ portModeL2 →
      DmaPortSpec ws
        (if isSrc2 then regSrc2DmaRowStride else regSrc1DmaRowStride)
        (if isSrc2 then regSrc2DmaPlaneStride else regSrc1DmaPlaneStride)
        c h w src.port)
    (hStr : mfPortStridesOk src.port c h w)
    (hc0 : 0 < c) (hh0 : 0 < h) (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV)
    (hOk : (if isSrc2 then
        vAppendSrc2Dma3D info ws srcDmaTgt? cV hV wV taskId isFirst prefixMsg d0 sy0
      else
        vAppendSrc1Dma3D info ws srcDmaTgt? cV hV wV taskId isFirst prefixMsg d0 sy0) = .ok (d1, sy1)) :
    (∀ x ∈ d0.toList, x ∈ d1.toList) ∧
    (src.target ≠ .l2 →
      ∃ a ∈ d1.toList, (if isSrc2 then .s2 t else .s1 t) = dramAccessOp t a ∧
        MemTargetRes info (mySurfRes info) src.target a.resource ∧
        a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent c h w ≤ a.hi) := by
  cases isSrc2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPort hOk ⊢
    unfold vAppendSrc1Dma3D at hOk
    exact vAppendDma3D_core (getD := Prod.fst) (isOutput := false) (op := .s1 t) rfl
      (fun _ _ _ hS => by
        obtain ⟨⟨_, _, _⟩, hAcc, hP⟩ := ex_bind_mf hS; cases hP
        exact vVerifySrcDma3D_step (fun _ _ _ => rfl) hAcc)
      hIsL2 hL2Ex hTgtL2 hTgtDma hPort hStr hc0 hh0 hcLe hhLe hwLe hOk
  | true =>
    simp only [↓reduceIte] at hPort hOk ⊢
    unfold vAppendSrc2Dma3D at hOk
    exact vAppendDma3D_core (getD := Prod.fst) (isOutput := false) (op := .s2 t) rfl
      (fun _ _ _ hS => by
        obtain ⟨⟨_, _, _⟩, hAcc, hP⟩ := ex_bind_mf hS; cases hP
        exact vVerifySrcDma3D_step (fun _ _ _ => rfl) hAcc)
      hIsL2 hL2Ex hTgtL2 hTgtDma hPort hStr hc0 hh0 hcLe hhLe hwLe hOk

/-- Soundness extraction for `Vane.Verify.vAppendResDma3D`. -/
theorem vAppendResDma3D_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {t c h w taskId : Nat}
    {resIsL2 direct : Bool} {prefixMsg : String}
    {mResV : UInt32} {dst : MemRegion} {d1 d2 : Array VerifiedDramAccess}
    {resDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hL2Ex : mResV = portModeL2 → dst.target = .l2)
    (hTgtL2 : resIsL2 = true → resDmaTgt? = none)
    (hTgtDma : resIsL2 = false → ∃ slot tgt off, resDmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ dst.port.base = off ∧
      match tgt with
      | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
      | .scratch sc => dst.target = .scratch sc.size.toNat
      | _ => False)
    (hPort : mResV ≠ portModeL2 → DmaPortSpec ws regResDmaRowStride regResDmaPlaneStride c h w dst.port)
    (hStr : mfPortStridesOk dst.port c h w)
    (hc0 : 0 < c) (hh0 : 0 < h)
    (hOk : vAppendResDma3D info ws resDmaTgt? c h w taskId direct prefixMsg d1 = .ok d2) :
    (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
    (dst.target ≠ .l2 →
      ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
        a.isWrite = true ∧ a.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent c h w ≤ a.hi) :=
  vAppendDma3D_core (getD := id) (isOutput := true) (op := .r t) rfl
    (fun tgt off res hS => by
      obtain ⟨acc, hAcc, hP⟩ := ex_bind_mf hS; cases hP
      unfold vVerifyResDma3D at hAcc
      obtain ⟨⟨resId, cap, isSurf, lbl⟩, ⟨ext, cov⟩, hHdr, hExt, hP2⟩ := ProofHelpers.except_bind_2 hAcc
      have hInfo := vVerifyResDmaHeader_ok hHdr
      have h1 : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst hInfo
      have h2 : cap = (vDmaTargetInfo info tgt).2.1 := congrArg (fun x => x.2.1) hInfo
      have h3 : isSurf = (vDmaTargetInfo info tgt).2.2.1 := congrArg (fun x => x.2.2.1) hInfo
      have h4 : lbl = (vDmaTargetInfo info tgt).2.2.2 := congrArg (fun x => x.2.2.2) hInfo
      subst h1; subst h2; subst h3; subst h4; cases hP2
      exact ⟨_, ext, cov, "resDmaRowStride", "resDmaPlaneStride", "output DMA", prefixMsg, rfl, hExt, rfl, rfl, rfl, rfl, rfl⟩)
    hResIsL2 hL2Ex hTgtL2 hTgtDma hPort hStr hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hOk

/-- Stage-range bound for `decodeSrcStage` (unaligned staging extent). -/
theorem decodeSrcStage_l2_bounds {ws : Array DecodedWrite} {src : MemRegion} {h th : Nat}
    {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r → r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + th * wR.value.toNat := by
  intro r hr
  obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
  rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
  exact ⟨hLo, hHi ▸ Nat.le_refl _⟩

/-- Stage-range bound for `decodeSrcStage` (64-byte aligned staging extent). -/
theorem decodeSrcStage_l2_bounds_align64 {ws : Array DecodedWrite} {src : MemRegion} {h th : Nat}
    {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r → r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + alignUp (th * wR.value.toNat) 64 := by
  intro r hr
  obtain ⟨hLo, hHi⟩ := decodeSrcStage_l2_bounds hfB hfR hSS r hr
  exact ⟨hLo, Nat.le_trans hHi (Nat.add_le_add_left (alignUp64_ge_mf _) _)⟩

/-- Direct-mode result stage-range bound for NE `decodeResStage`. -/
theorem decodeResStage_l2_ne_dir_bounds {ws : Array DecodedWrite} {dst : MemRegion} {c w th : Nat}
    {dstStage? : Option L2Range} {wResCfg wResBase wNC wNT : DecodedWrite} {dirU fU fatU wuU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hfNC : ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC)
    (hFU : decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU)
    (hfNT : ws.find? (fun x => x.byteAddr == regNeTile) = some wNT)
    (hFatU : decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU)
    (hWuU : decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU)
    (hDS : decodeResStage ws true dst c w th "result port" = .ok dstStage?) :
    dirU = 1 → ∀ r, dstStage? = some r →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + neDirectResBytes fU.toNat fatU.toNat wuU.toNat 0 := by
  intro hDir1 r hr
  obtain ⟨_, _, _, _, hfCfg', hDir', hfB', hLo, hD1, _⟩ := decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfResB] at hfB'; cases hfB'
  obtain ⟨_, _, _, _, _, hfNC', hF', hfNT', hFat', hWu', hHi⟩ := hD1 hDir1
  rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hF'; cases hF'
  rw [hfNT] at hfNT'; cases hfNT'; rw [hFatU] at hFat'; cases hFat'; rw [hWuU] at hWu'; cases hWu'
  exact ⟨hLo, hHi ▸ Nat.le_refl _⟩

/-- Direct-mode result stage-range bound for PE `decodeResStage`. -/
theorem decodeResStage_l2_pe_dir_bounds {ws : Array DecodedWrite} {dst : MemRegion} {c w th : Nat}
    {dstStage? : Option L2Range} {wResCfg wResBase wPT : DecodedWrite} {dirU kU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hfPT : ws.find? (fun x => x.byteAddr == regPeTile) = some wPT)
    (hKU : decodeFieldChecked peTileLayout wPT.value "k" = .ok kU)
    (hDS : decodeResStage ws false dst c w th "result port" = .ok dstStage?) :
    dirU = 1 → ∀ r, dstStage? = some r →
      let expDrow := 2 * min (alignUp w 8) (max ((1 : Nat) <<< kU.toNat) 32)
      r.lo = wResBase.value.toNat ∧
      r.hi ≤ wResBase.value.toNat + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64 := by
  intro hDir1 r hr
  obtain ⟨_, _, _, _, hfCfg', hDir', hfB', hLo, hD1, _⟩ := decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfResB] at hfB'; cases hfB'
  obtain ⟨_, _, hfPT', hK', hHi⟩ := hD1 hDir1
  rw [hfPT] at hfPT'; cases hfPT'; rw [hKU] at hK'; cases hK'
  exact ⟨hLo, hHi ▸ Nat.le_refl _⟩

/-- Non-direct result stage-range bound for `decodeResStage` (unaligned staging extent). -/
theorem decodeResStage_l2_nondir_bounds {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {dstStage? : Option L2Range} {wResCfg wResBase : DecodedWrite} {dirU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hDS : decodeResStage ws isNe dst c w th "result port" = .ok dstStage?) :
    dirU ≠ 1 → ∀ r wResRow, dstStage? = some r →
      ws.find? (fun w => w.byteAddr == regResRowStride) = some wResRow →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + th * wResRow.value.toNat := by
  intro hDirNe1 r wResRow hr hfRR
  obtain ⟨_, _, _, _, hfCfg', hDir', hfB', hLo, _, hDNe⟩ := decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'; rw [hfResB] at hfB'; cases hfB'
  obtain ⟨_, hfR', hHi⟩ := hDNe hDirNe1
  rw [hfRR] at hfR'; cases hfR'
  exact ⟨hLo, hHi ▸ Nat.le_refl _⟩

/-- Non-direct result stage-range bound for `decodeResStage` (64-byte aligned staging extent). -/
theorem decodeResStage_l2_nondir_bounds_align64 {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {dstStage? : Option L2Range} {wResCfg wResBase : DecodedWrite} {dirU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hDS : decodeResStage ws isNe dst c w th "result port" = .ok dstStage?) :
    dirU ≠ 1 → ∀ r wResRow, dstStage? = some r →
      ws.find? (fun w => w.byteAddr == regResRowStride) = some wResRow →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + alignUp (th * wResRow.value.toNat) 64 := by
  intro hDirNe1 r wResRow hr hfRR
  obtain ⟨hLo, hHi⟩ := decodeResStage_l2_nondir_bounds hfResCfg hDirU hfResB hDS hDirNe1 r wResRow hr hfRR
  exact ⟨hLo, Nat.le_trans hHi (Nat.add_le_add_left (alignUp64_ge_mf _) _)⟩

/-- Standard `MemRegion` L2-resident and staging coverage from `vVerifySrcL2Port`. -/
theorem vVerifySrcL2Port_mem_cov
    {ws : Array DecodedWrite} {isL2 alignStage64 : Bool}
    {c h w expStgChs expRowA expRowB stageRows : Nat}
    {baseAddr chsAddr rowAddr rowAAddr rowBAddr : Nat}
    {baseName chsName rowName rowAName rowBName l2Reason prefixMsg stgChsDetail : String}
    {roleL2 roleStg : L2AccessRole} {opT : MicroOp} {minAntiHang? : Option Nat}
    {mV : UInt32} {src : MemRegion} {srcStage? : Option L2Range} {acc : VerifiedL2Access}
    (hOk : vVerifySrcL2Port ws isL2 false alignStage64 c h w expStgChs expRowA expRowB stageRows
            baseAddr chsAddr rowAddr rowAAddr rowBAddr
            baseName chsName rowName rowAName rowBName l2Reason prefixMsg
            roleL2 roleStg minAntiHang? stgChsDetail = .ok acc)
    (hIsL2 : isL2 = (mV == portModeL2))
    (hTouchL2 : ∀ lo hi, l2OpTouches #[] opT { lo := lo, hi := hi, isWrite := false, role := roleL2 })
    (hTouchStg : ∀ lo hi, l2OpTouches #[] opT { lo := lo, hi := hi, isWrite := true, role := roleStg })
    (hL2Ex : mV = portModeL2 →
      src.target = .l2 ∧ src.port.layout = .hcw ∧
      ∃ wB wC wR,
        ws.find? (fun w => w.byteAddr == baseAddr) = some wB ∧
        ws.find? (fun w => w.byteAddr == chsAddr) = some wC ∧
        ws.find? (fun w => w.byteAddr == rowAddr) = some wR ∧
        src.port.base = wB.value.toNat ∧
        src.port.chanStride = wC.value.toNat ∧
        src.port.rowStride = wR.value.toNat)
    (hDmaNe : mV ≠ portModeL2 → src.target ≠ .l2)
    (hStgNone : src.target = .l2 → srcStage? = none)
    (hStgSome : ∀ wB wR r,
      ws.find? (fun x => x.byteAddr == baseAddr) = some wB →
      ws.find? (fun x => x.byteAddr == rowAddr) = some wR →
      srcStage? = some r →
      r.lo = wB.value.toNat ∧
      r.hi ≤ wB.value.toNat + (if alignStage64 then alignUp (stageRows * wR.value.toNat) 64 else stageRows * wR.value.toNat)) :
    (src.target = .l2 →
      l2OpTouches #[] opT acc ∧ acc.lo ≤ src.port.base ∧
        src.port.base + src.port.extent c h w ≤ acc.hi) ∧
    (∀ r, srcStage? = some r →
      l2OpTouches #[] opT acc ∧ acc.isWrite = true ∧ acc.lo ≤ r.lo ∧ r.hi ≤ acc.hi) := by
  obtain ⟨wB, wC, wR, hfB, hfC, hfR, hL2Branch, hStgBranch⟩ := vVerifySrcL2Port_ok hOk
  cases hL : isL2 with
  | true =>
    have hAccEq := (hL2Branch hL).2
    have hModeL2 : mV = portModeL2 := beq_iff_eq.mp (hIsL2.symm.trans hL)
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hL2Ex hModeL2
    rw [hfB] at hfB'; cases hfB'; rw [hfC] at hfC'; cases hfC'; rw [hfR] at hfR'; cases hfR'
    rw [hAccEq]
    refine ⟨fun _ => ⟨by simpa [l2OpTouches] using hTouchL2 wB.value.toNat (wB.value.toNat + alignUp (h * wR.value.toNat) 64), hB ▸ Nat.le_refl _, ?_⟩, fun r hr => ?_⟩
    · rw [MemPort.extent, hLay, hB, hR]; exact Nat.le_refl _
    · rw [hStgNone hTgtL2] at hr; cases hr
  | false =>
    have hAccEq := hStgBranch hL
    have hModeNe : mV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hIsL2.symm.trans hL)
    have hTgtNe := hDmaNe hModeNe
    rw [hAccEq]
    refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
    obtain ⟨hLo, hHi⟩ := hStgSome wB wR r hfB hfR hr
    exact ⟨hTouchStg _ _, rfl, hLo ▸ Nat.le_refl _, hHi⟩

/-- Standard `MemRegion` L2-resident and staging coverage from `vVerifyResL2Port`. -/
theorem vVerifyResL2Port_mem_cov
    {ws : Array DecodedWrite} {t : Nat}
    {resIsL2 direct expDirect exactDirect alignStage64 checkDirectFloor : Bool}
    {cL2 hL2 wL2 cStg expStgChs directBytes stageRows : Nat}
    {l2Reason prefixMsg directLabel : String}
    {mResV dirU : UInt32} {dst : MemRegion} {dstStage? : Option L2Range} {acc : VerifiedL2Access}
    (hOk : vVerifyResL2Port ws resIsL2 direct expDirect exactDirect false alignStage64
            cL2 hL2 wL2 cStg expStgChs directBytes stageRows
            l2Reason prefixMsg checkDirectFloor directLabel = .ok acc)
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hDirectEq : direct = (dirU == 1))
    (hResL2Ex : mResV = portModeL2 →
      dst.target = .l2 ∧ dst.port.layout = .hcw ∧
      ∃ wB wC wR,
        ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
        ws.find? (fun w => w.byteAddr == regResChanStride) = some wC ∧
        ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
        dst.port.base = wB.value.toNat ∧
        dst.port.chanStride = wC.value.toNat ∧
        dst.port.rowStride = wR.value.toNat)
    (hResDmaNe : mResV ≠ portModeL2 → dst.target ≠ .l2)
    (hStgNone : dst.target = .l2 → dstStage? = none)
    (hStgDir : ∀ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB →
      dirU = 1 → ∀ r, dstStage? = some r →
        r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + directBytes)
    (hStgNonDir : ∀ wB wR, ws.find? (fun x => x.byteAddr == regResBase) = some wB →
      ws.find? (fun x => x.byteAddr == regResRowStride) = some wR →
      dirU ≠ 1 → ∀ r, dstStage? = some r →
        r.lo = wB.value.toNat ∧
        r.hi ≤ wB.value.toNat + (if alignStage64 then alignUp (stageRows * wR.value.toNat) 64 else stageRows * wR.value.toNat)) :
    (dst.target = .l2 →
      l2OpTouches #[] (.c t) acc ∧ acc.isWrite = true ∧ acc.lo ≤ dst.port.base ∧
        dst.port.base + dst.port.extent cL2 hL2 wL2 ≤ acc.hi) ∧
    (∀ r, dstStage? = some r →
      l2OpTouches #[] (.c t) acc ∧ acc.isWrite = true ∧ acc.lo ≤ r.lo ∧ r.hi ≤ acc.hi) := by
  obtain ⟨wB, hfB, hL2B, hDirB, hNonDirB⟩ := vVerifyResL2Port_ok hOk
  cases hL : resIsL2 with
  | true =>
    obtain ⟨wC, wR, hfC, hfR, _, hAccEq⟩ := hL2B hL
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL)
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
    rw [hfB] at hfB'; cases hfB'; rw [hfC] at hfC'; cases hfC'; rw [hfR] at hfR'; cases hfR'
    rw [hAccEq]
    refine ⟨fun _ => ⟨trivial, rfl, hB ▸ Nat.le_refl _, ?_⟩, fun r hr => ?_⟩
    · rw [MemPort.extent, hLay, hB, hR]; exact Nat.le_refl _
    · rw [hStgNone hTgtL2] at hr; cases hr
  | false =>
    have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL)
    have hTgtNe := hResDmaNe hModeNe
    cases hD : direct with
    | true =>
      have hAccEq := hDirB hL hD
      have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hD)
      rw [hAccEq]
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      obtain ⟨hLo, hHi⟩ := hStgDir wB hfB hDir1 r hr
      exact ⟨trivial, rfl, hLo ▸ Nat.le_refl _, hHi⟩
    | false =>
      obtain ⟨wR, hfR, hAccEq⟩ := hNonDirB hL hD
      have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hD)
      rw [hAccEq]
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      obtain ⟨hLo, hHi⟩ := hStgNonDir wB wR hfB hfR hDirNe1 r hr
      exact ⟨trivial, rfl, hLo ▸ Nat.le_refl _, hHi⟩

/-- Assemble standard 1-source `src`/`dst` footprint containment from 2-element `l2Accesses = #[a1, a2]`
    and 2-step `dramAccesses` (`d1 ⊆ d2`). -/
theorem pair_l2_dram_footprint_mk
    {a1 a2 : VerifiedL2Access} {d1 d2 : Array VerifiedDramAccess}
    {info : HwxInfo} {t : Nat}
    {src dst : MemRegion} {cS hS wS cD hD wD : Nat}
    {srcStage? dstStage? : Option L2Range}
    {fp : VerifiedTaskFootprint}
    (hL2Eq : fp.l2Accesses = #[a1, a2])
    (hDEq : fp.dramAccesses = d2)
    (hD12 : ∀ x ∈ d1.toList, x ∈ d2.toList)
    (hL2_1 :
      (src.target = .l2 → l2OpTouches #[] (.s1 t) a1 ∧ a1.lo ≤ src.port.base ∧ src.port.base + src.port.extent cS hS wS ≤ a1.hi) ∧
      (∀ r, srcStage? = some r → l2OpTouches #[] (.s1 t) a1 ∧ a1.isWrite = true ∧ a1.lo ≤ r.lo ∧ r.hi ≤ a1.hi))
    (hL2_2 :
      (dst.target = .l2 → l2OpTouches #[] (.c t) a2 ∧ a2.isWrite = true ∧ a2.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent cD hD wD ≤ a2.hi) ∧
      (∀ r, dstStage? = some r → l2OpTouches #[] (.c t) a2 ∧ a2.isWrite = true ∧ a2.lo ≤ r.lo ∧ r.hi ≤ a2.hi))
    (hD1 : src.target ≠ .l2 →
      ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
        a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent cS hS wS ≤ a.hi)
    (hD2 : dst.target ≠ .l2 →
      ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
        a.isWrite = true ∧ a.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent cD hD wD ≤ a.hi) :
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cS hS wS)) ∧
    (src.target ≠ .l2 → DramCovered info (mySurfRes info) fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cS hS wS)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cD hD wD)) ∧
    (dst.target ≠ .l2 → DramCovered info (mySurfRes info) fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cD hD wD)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi) := by
  have ha1 : a1 ∈ fp.l2Accesses.toList := by rw [hL2Eq]; exact List.Mem.head _
  have ha2 : a2 ∈ fp.l2Accesses.toList := by rw [hL2Eq]; exact List.Mem.tail _ (List.Mem.head _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨ht, hlo, hhi⟩ := hL2_1.1 hEq
    exact ⟨a1, ha1, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1 hNe
    exact ⟨a, hDEq ▸ hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_1.2 r hr
    exact ⟨a1, ha1, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.1 hEq
    exact ⟨a2, ha2, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2 hNe
    exact ⟨a, hDEq ▸ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.2 r hr
    exact ⟨a2, ha2, ht, Or.inr hw, hlo, hhi⟩

theorem ex_cps_bind {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h

theorem ex_cps_bind_ {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := ex_cps_bind h fun a _ => k a

theorem ex_cps_ite_ {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k h

theorem ex_cps_bind6 {α1 α2 α3 α4 α5 α6 β : Type} {m1 : Except String α1}
    {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ex_cps_bind h fun _ h1 h => ex_cps_bind h fun _ h2 h => ex_cps_bind h fun _ h3 h =>
    ex_cps_bind h fun _ h4 h => ex_cps_bind h fun _ h5 h => ex_cps_bind h fun _ h6 hf => k _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 hf

/-- Assemble 1-source `src`/`dst` footprint containment shared by `VerifyPePool` and `VerifyNePool`. -/
theorem std_pair_footprint_mk {info : HwxInfo} {ws : Array DecodedWrite} {t taskId : Nat}
    {isFirst isLast hpNe hpPe isNeRes expDir exactDir checkDirFloor resIsL2 direct : Bool}
    {taskLabel prefixMsg l2R1 l2RR dirLbl stgDet : String} {minAH? : Option Nat}
    {chkS1 chkSR : UInt8 → ValidatedSurface → Except String Unit}
    {cIn hIn wIn fullH fullW cOut hOut wOut th expRow rowA rowB stageRowsIn expDrow directBytes resP : Nat}
    {src1Cfg : DecodedSrcPortCfg} {src1DmaTgt? resDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {src1L2Acc resL2Acc : VerifiedL2Access} {d0 d1 d2 : Array VerifiedDramAccess} {sy0 sy1 : TaskSyncInfo}
    {src dst : MemRegion} {srcStage? dstStage? : Option L2Range} {fp : VerifiedTaskFootprint}
    (hPorts : vDecodeStdPortCfgs ws isFirst isLast hpNe hpPe taskLabel prefixMsg = .ok (src1Cfg, resIsL2, direct, resP))
    (hSrc : decodeSrcMemPort info ws regSrc1Cfg "src1Cfg" regSrc1Base regSrc1ChanStride regSrc1RowStride
      regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride cIn hIn wIn "source port" = .ok src)
    (hDst : decodeResMemPort info ws cOut hOut wOut "result port" = .ok dst)
    (hDS : decodeResStage ws isNeRes dst cOut wOut th "result port" = .ok dstStage?)
    (hS1TgtOk : vResolveSrc1Port info ws src1Cfg.isL2 isFirst true false false l2R1 prefixMsg chkS1 = .ok src1DmaTgt?)
    (hResTgtOk : vResolveResPort info ws resIsL2 isLast true false false l2RR prefixMsg chkSR = .ok resDmaTgt?)
    (hL2S1 : vVerifySrcL2Port ws src1Cfg.isL2 false true cIn hIn wIn expRow rowA rowB stageRowsIn
      regSrc1Base regSrc1ChanStride regSrc1RowStride regSrc1RowBytesA regSrc1RowBytesB
      "src1Base" "src1ChanStride" "src1RowStride" "src1RowBytesA" "src1RowBytesB"
      l2R1 prefixMsg .src1L2 .src1Stage minAH? stgDet = .ok src1L2Acc)
    (hL2Res : vVerifyResL2Port ws resIsL2 direct expDir exactDir false true cOut hOut wOut cOut expDrow directBytes th l2RR prefixMsg checkDirFloor dirLbl = .ok resL2Acc)
    (hD1 : vAppendSrc1Dma3D info ws src1DmaTgt? cIn fullH fullW taskId isFirst prefixMsg d0 sy0 = .ok (d1, sy1))
    (hD2 : vAppendResDma3D info ws resDmaTgt? cOut hOut wOut taskId direct prefixMsg d1 = .ok d2)
    (hL2Eq : fp.l2Accesses = #[src1L2Acc, resL2Acc]) (hDEq : fp.dramAccesses = d2)
    (hcin0 : 0 < cIn) (hhin0 : 0 < hIn) (hcout0 : 0 < cOut) (hhout0 : 0 < hOut)
    (hHinLe : hIn ≤ fullH) (hWinLe : wIn ≤ fullW) (hS1StgNone : src.target = .l2 → srcStage? = none)
    (hS1StgSome : ∀ wB wR r, ws.find? (·.byteAddr == regSrc1Base) = some wB →
      ws.find? (·.byteAddr == regSrc1RowStride) = some wR → srcStage? = some r →
      r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + alignUp (stageRowsIn * wR.value.toNat) 64)
    (hResStgDir : ∀ wResCfg dirU wB, ws.find? (·.byteAddr == regResCfg) = some wResCfg →
      decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU →
      ws.find? (·.byteAddr == regResBase) = some wB → dirU = 1 → ∀ r, dstStage? = some r →
      r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + directBytes) :
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cIn hIn wIn)) ∧
    (src.target ≠ .l2 → DramCovered info (mySurfRes info) fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cIn hIn wIn)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cOut hOut wOut)) ∧
    (dst.target ≠ .l2 → DramCovered info (mySurfRes info) fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cOut hOut wOut)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi) := by
  rcases vDecodeStdPortCfgs_ok hPorts with
    ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩
  rcases decodeSrcMemPort_extract hSrc with ⟨_, _, hfC1', hm1', hS1L2Ex, hS1DmaEx⟩
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  rcases decodeResMemPort_extract hDst with ⟨_, _, hfCR', hmR', hResL2Ex, hResDmaEx⟩
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  rcases vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1TgtOk (fun hne => (hS1DmaEx hne).2.2.2) with ⟨hS1TgtL2, hS1TgtDma⟩
  rcases vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgtOk (fun hne => (hResDmaEx hne).2.2.2) with ⟨hResTgtL2, hResTgtDma⟩
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) hS1StgNone hS1StgSome
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => hResStgDir wResCfg dirU wB hfResCfg hDirU hfB hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds_align64 hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have hD1Cov := (vAppendSrcDma3D_ok false (t := t) (c := cIn) (h := hIn) (w := wIn)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma (fun h => (hS1DmaEx h).2.2.1)
    (decodeSrcMemPort_props hSrc).1 hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe hD1).2
  rcases vAppendResDma3D_ok (t := t) (c := cOut) (h := hOut) (w := wOut)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma (fun h => (hResDmaEx h).2.2.1)
    (decodeResMemPort_props hDst).1 hcout0 hhout0 hD2 with ⟨hD12, hD2Cov⟩
  exact pair_l2_dram_footprint_mk hL2Eq hDEq hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
