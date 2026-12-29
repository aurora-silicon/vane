module

public import Vane.Spec.MachineMicroOp
import all Vane.Verify
import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.Common.Core

public section

/-!
# PE Reduce Verifier/Decoder Extraction Helpers

Extraction lemmas used exclusively by `VerifyPeReduce`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp

private theorem ebind {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h

private theorem ebind_ {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a h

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

private theorem eite {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then Except.error e >>= f else f ()) = .ok r) (k : c = false → f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k rfl h

private theorem eite_ {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then Except.error e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k h

private theorem eiteProp_ {α : Type} {p : Prop} [Decidable p] {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if p then Except.error e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact k h

private theorem eiteT {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (hc : c = true) (h : (if c = true then t else e) = .ok r) (k : t = .ok r → P) : P := by
  rw [hc] at h; exact k h

private theorem eiteF {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (hc : c = false) (h : (if c = true then t else e) = .ok r) (k : e = .ok r → P) : P := by
  rw [hc] at h; exact k h

private theorem eite_err_pure {c : Bool} {e : String} {a b : Nat}
    (h : (if c = true then Except.error e else pure a) = .ok b) : b = a := by
  cases c with | true => cases h | false => exact (Except.ok.inj h).symm

private theorem eite_ite_ {α : Type} {c1 c2 : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c1 = true then (if c2 = true then Except.error e >>= f else f ()) else f ()) = .ok r)
    (k : f () = .ok r → P) : P := by
  cases c1 with | false => exact k h | true => exact eite_ h k

private theorem etarget_nonL2 {α : Type} {tgt : MemTarget} {mL2 mOther : Except String α} {r : α} {P : Prop}
    (h : (match tgt with | .l2 => mL2 | _ => mOther) = .ok r)
    (hL2 : tgt = .l2 → mL2 = .ok r → P) (hOther : tgt ≠ .l2 → mOther = .ok r → P) : P := by
  cases tgt with
  | l2 => exact hL2 rfl h
  | inputSurf _ _ | outputSurf _ _ | scratch _ => exact hOther (fun hc => by cases hc) h

theorem ex_ite_infer_cond {α : Type} {c b : Bool} {t e : Except String α} {r : α}
    (h : (if c = true then t else e) = .ok r)
    (hc : c = b) :
    c = b ∧ (if b = true then t else e) = .ok r :=
  ⟨hc, by rw [← hc]; exact h⟩

theorem decodePeReduceDims_extract {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat}
    (hOk : decodePeReduceDims ws = .ok (sN, sC, sH, sD, w)) :
    ∃ wWin winU wHin hinU wCin wDin dinU wBatchN batchNU,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ sH = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ sC = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regDin) = some wDin ∧
      decodeFieldChecked (dim16Layout "Din") wDin.value "val" = .ok dinU ∧ sD = dinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regBatchN) = some wBatchN ∧
      decodeFieldChecked (dim16Layout "BatchN") wBatchN.value "val" = .ok batchNU ∧ sN = batchNU.toNat := by
  unfold decodePeReduceDims at hOk
  refine ebind6 hOk fun vW winU vH hinU vC vD hW hWin hH hHin hC hD h =>
    ebind6 h fun dinU vN batchNU _ _ _ hDin hN hBatchN _ _ _ h =>
    ebind4 h fun _ _ _ _ _ _ _ _ h => eite_ h fun h => eite_ h fun hPure => ?_
  cases hPure
  rcases reg_eq_find hW with ⟨wWin, hfWin, rfl⟩
  rcases reg_eq_find hH with ⟨wHin, hfHin, rfl⟩
  rcases reg_eq_find hC with ⟨wCin, hfCin, rfl⟩
  rcases reg_eq_find hD with ⟨wDin, hfDin, rfl⟩
  rcases reg_eq_find hN with ⟨wBatchN, hfBatchN, rfl⟩
  exact ⟨wWin, winU, wHin, hinU, wCin, wDin, dinU, wBatchN, batchNU,
    hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfDin, hDin, rfl, hfBatchN, hBatchN, rfl⟩

private theorem decode_peRed_axis_stride_elim {ws : Array DecodedWrite}
    {ext addr sv : Nat} {nm e2 : String} {check : UInt32 → Except String Nat}
    (hChk : ∀ v, check v = .ok sv → sv = v.toNat)
    (hA : (if ext > 1 then reg ws addr nm >>= check
      else
        if (ws.find? (fun x => x.byteAddr == addr)).isSome then .error e2 else pure 0) = .ok sv) :
    (ext > 1 → ∃ wx, ws.find? (fun x => x.byteAddr == addr) = some wx ∧ sv = wx.value.toNat) ∧
    (ext ≤ 1 → sv = 0) := by
  by_cases hgt : ext > 1
  · simp only [hgt, ↓reduceIte] at hA
    refine ebind hA fun v hv hC => ?_
    rcases reg_eq_find hv with ⟨wx, hfw, rfl⟩
    exact ⟨fun _ => ⟨wx, hfw, hChk _ hC⟩, fun hle => absurd hgt (Nat.not_lt.mpr hle)⟩
  · simp only [hgt, ↓reduceIte] at hA
    cases hf : (ws.find? (fun x => x.byteAddr == addr)).isSome with
    | true => rw [hf] at hA; cases hA
    | false => rw [hf] at hA; cases hA; exact ⟨fun h => absurd h hgt, fun _ => rfl⟩

private theorem decode_peRed_dst_stride_jp {α : Type} {ws : Array DecodedWrite} {ext addr : Nat}
    {nm : String} {cGt : UInt32 → Bool} {eGt : UInt32 → String} {eLe : String}
    {jp : Nat → Except String α} {r : α} {P : Prop}
    (h : (if ext > 1 then
        reg ws addr nm >>= fun v =>
          if cGt v = true then Except.error (eGt v) >>= jp else pure v.toNat >>= jp
      else
        if (ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr)).isSome = true then
          Except.error eLe >>= jp
        else pure 0 >>= jp) = .ok r)
    (k : ∀ sv,
      (ext > 1 → ∃ wx, ws.find? (fun x => x.byteAddr == addr) = some wx ∧ sv = wx.value.toNat) →
      (ext ≤ 1 → sv = 0) → jp sv = .ok r → P) : P := by
  by_cases hgt : ext > 1 <;> simp only [hgt, ↓reduceIte] at h
  · refine ebind h fun v hv hC => ?_
    rcases reg_eq_find hv with ⟨wx, hfw, rfl⟩
    cases hc : cGt wx.value with
    | true => rw [hc] at hC; cases hC
    | false =>
      rw [hc] at hC
      exact k wx.value.toNat (fun _ => ⟨wx, hfw, rfl⟩) (fun hle => absurd hgt (Nat.not_lt.mpr hle)) hC
  · cases hf : (ws.find? (fun x => x.byteAddr == addr)).isSome with
    | true => rw [hf] at h; cases h
    | false => rw [hf] at h; exact k 0 (fun h => absurd h hgt) (fun _ => rfl) h

theorem decodePeRedSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat} {p : PeRedSrcPort}
    (hOk : decodePeRedSrcPort info ws sN sC sH sD w = .ok p) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        p.target = .l2 ∧ p.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧ p.base = wB.value.toNat ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regSrc1ChanStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sH > 1 → ∃ wH, ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wH ∧ p.hStride = wH.value.toNat) ∧
        (sH ≤ 1 → p.hStride = 0) ∧
        (sD > 1 → ∃ wD, ws.find? (fun x => x.byteAddr == regSrc1RowBytesA) = some wD ∧ p.dStride = wD.value.toNat) ∧
        (sD ≤ 1 → p.dStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regSrc1RowBytesB) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0)) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ p.target ≠ .l2 ∧ p.isL2 = false ∧
        (sH > 1 → ∃ wH, ws.find? (fun x => x.byteAddr == regSrc1DmaRowStride) = some wH ∧ p.hStride = wH.value.toNat) ∧
        (sH ≤ 1 → p.hStride = 0) ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sD > 1 → ∃ wD, ws.find? (fun x => x.byteAddr == regSrc1DmaDStride) = some wD ∧ p.dStride = wD.value.toNat) ∧
        (sD ≤ 1 → p.dStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0) ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          p.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => p.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => p.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodePeRedSrcPort at hOk
  refine ebind hOk fun cfgVal hCfg h => ebind h fun mode hMode h => ebind_ h fun _ h => eite_ h fun hOk => ?_
  rcases reg_eq_find hCfg with ⟨cfgW, hfCfg, rfl⟩
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    refine eiteT (beq_self_eq_true _) hOk fun h =>
      ebind h fun bV hB h => eite_ h fun h =>
      ebind4 h fun cS hS dS nS hCS hHS hDS hNS h => eiteProp_ h fun hPure => ?_
    cases hPure
    rcases reg_eq_find hB with ⟨wB, hfB, rfl⟩
    have hC := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hCS
    have hH := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hHS
    have hD := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hDS
    have hN := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hNS
    exact ⟨rfl, rfl, wB, hfB, rfl, hC.1, hC.2, hH.1, hH.2, hD.1, hD.2, hN.1, hN.2⟩
  · intro hNe
    refine eiteF (beq_eq_false_iff_ne.mpr hNe) hOk fun hOk => ?_
    by_cases hDma : mode = portModeDma
    · subst hDma
      refine eiteT (beq_self_eq_true _) hOk fun h => ebind_ h fun _ h => eite_ h fun h => ?_
      rcases dmaBasePair_match_ok h with ⟨wLo, wHi, slot, hfLo, hfHi, hSLo, h⟩
      refine eite h fun hSHiNe h => eite_ h fun h =>
        ebind5 h fun hS cS dS nS tgt hHS hCS hDS hNS hRes h => ?_
      have hSHi : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hSHiNe
      have hH := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hHS
      have hC := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hCS
      have hD := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hDS
      have hN := decode_peRed_axis_stride_elim (fun _ => eite_err_pure) hNS
      rcases dmaBarTarget_surfaceOrScratch_ok (isOutput := false)
          (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nS, cStride := cS, hStride := hS, dStride := dS, isL2 := false }) h
          (fun _ h => eite_ h fun h => eiteProp_ h fun h => (Except.ok.inj h).symm)
          (fun _ h => eite_ h fun h => eiteProp_ h fun h => (Except.ok.inj h).symm) with
        ⟨mt, hEq, hNeL2, hTgtMatch⟩
      rw [hEq]
      exact ⟨rfl, hNeL2, rfl, hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2,
        wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hRes, rfl, hTgtMatch⟩
    · exact eiteF (beq_eq_false_iff_ne.mpr hDma) hOk fun h => by cases h

theorem decodePeRedDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        p.target = .l2 ∧ p.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧ p.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ p.target ≠ .l2 ∧ p.isL2 = false ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regResDmaNStride) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0) ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          p.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => p.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => p.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodePeRedDstPort at hOk
  refine ebind hOk fun cfgVal hCfg h => ebind h fun mode hMode h => ebind_ h fun _ h => eite_ h fun hOk => ?_
  rcases reg_eq_find hCfg with ⟨cfgW, hfCfg, rfl⟩
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    refine eiteT (beq_self_eq_true _) hOk fun h =>
      ebind h fun bV hB h => eite_ h fun h => eite_ h fun h =>
      decode_peRed_dst_stride_jp h fun cS _ _ h =>
      decode_peRed_dst_stride_jp h fun nS _ _ h => eiteProp_ h fun hPure => ?_
    cases hPure
    rcases reg_eq_find hB with ⟨wB, hfB, rfl⟩
    exact ⟨rfl, rfl, wB, hfB, rfl⟩
  · intro hNe
    refine eiteF (beq_eq_false_iff_ne.mpr hNe) hOk fun hOk => ?_
    by_cases hDma : mode = portModeDma
    · subst hDma
      refine eiteT (beq_self_eq_true _) hOk fun h =>
        ebind_ h fun _ h => eite_ h fun h => ebind_ h fun _ h => eite_ h fun h => ?_
      rcases dmaBasePair_match_ok h with ⟨wLo, wHi, slot, hfLo, hfHi, hSLo, h⟩
      refine eite h fun hSHiNe h => eite_ h fun h => eite_ h fun h =>
        decode_peRed_dst_stride_jp h fun cS hC1 hC0 h =>
        decode_peRed_dst_stride_jp h fun nS hN1 hN0 h =>
        eite_ h fun h => ebind h fun tgt hRes h => ?_
      have hSHi : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hSHiNe
      rcases dmaBarTarget_surfaceOrScratch_ok (isOutput := true)
          (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nS, cStride := cS, isL2 := false }) h
          (fun _ h => eite_ h fun h => eiteProp_ h fun h => (Except.ok.inj h).symm)
          (fun _ h => eite_ h fun h => eiteProp_ h fun h => (Except.ok.inj h).symm) with
        ⟨mt, hEq, hNeL2, hTgtMatch⟩
      rw [hEq]
      exact ⟨rfl, hNeL2, rfl, hC1, hC0, hN1, hN0, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hRes, rfl, hTgtMatch⟩
    · exact eiteF (beq_eq_false_iff_ne.mpr hDma) hOk fun h => by cases h

private theorem decodePeRedSrcStage_ok {ws : Array DecodedWrite} {sC sD w th peK : Nat}
    {tgt : MemTarget} {srcStage? : Option L2Range}
    (hSS : decodePeRedSrcStage ws sC sD w th peK tgt = .ok srcStage?) :
    (tgt = .l2 → srcStage? = none) ∧
    (∀ r : L2Range, srcStage? = some r → tgt ≠ .l2 ∧
      ∃ wB wR, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
        ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
        r.lo = wB.value.toNat ∧ r.hi = wB.value.toNat + alignUp (th * wR.value.toNat) 64) := by
  unfold decodePeRedSrcStage at hSS
  refine etarget_nonL2 hSS
    (fun _ h => by cases h; exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩)
    (fun hNe h => by
      refine ebind5 h fun bV _ rV _ _ hB _ hR _ _ h =>
        eite_ h fun h => eite h fun hRowNe h => eite_ h fun h => eite_ h fun hMap => ?_
      have hRowEq : rV.toNat = sC * sD * (2 * min (alignUp w 8) (max ((1 : Nat) <<< peK) 32)) :=
        bne_eq_false_iff_eq.mp hRowNe
      rcases ex_map_ok hMap with ⟨r0, hChk, hEq⟩
      subst hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      rcases reg_eq_find hB with ⟨wB, hfB, rfl⟩
      rcases reg_eq_find hR with ⟨wR, hfR, rfl⟩
      exact ⟨fun hL2 => absurd hL2 hNe, fun r hr => by
        cases hr; exact ⟨hNe, wB, wR, hfB, hfR, rfl, by rw [← hRowEq]⟩⟩)

private theorem decodePeRedDstStage_jp {α : Type} {ws : Array DecodedWrite} {tgt : MemTarget}
    {jp : Option L2Range → Except String α} {r : α} {P : Prop}
    (h : (match tgt with
        | .l2 => pure none >>= jp
        | _ => do
          let lo := (← reg ws regResBase "result port L2 staging base").toNat
          let ds ← some <$> checkStageRange lo 2048 "result port"
          jp ds) = .ok r)
    (k : ∀ dstStage?,
      (tgt = .l2 → dstStage? = none) →
      (∀ r : L2Range, dstStage? = some r → tgt ≠ .l2 ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          r.lo = wB.value.toNat ∧ r.hi = wB.value.toNat + 2048) →
      jp dstStage? = .ok r → P) : P := by
  refine etarget_nonL2 h
    (fun _ h => k none (fun _ => rfl) (fun _ hc => by cases hc) h)
    (fun hNe h => by
      refine ebind h fun bV hB h => ebind h fun ds hMap hK => ?_
      rcases ex_map_ok hMap with ⟨r0, hChk, hEq⟩
      subst hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      rcases reg_eq_find hB with ⟨wB, hfB, rfl⟩
      exact k (some ⟨wB.value.toNat, wB.value.toNat + 2048⟩)
        (fun hL2 => absurd hL2 hNe)
        (fun _ hr => by cases hr; exact ⟨hNe, wB, hfB, rfl, rfl⟩) hK)

theorem decodePeReduceOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodePeReduceOp info ws = .ok op) :
    ws.find? (fun w => !peReduceRegs.contains w.byteAddr) = none ∧
    ∃ sN sC sH sD w th kind src dst srcStage? dstStage?,
      decodePeReduceDims ws = .ok (sN, sC, sH, sD, w) ∧
      decodeTh ws sH = .ok th ∧
      decodePeRedSrcPort info ws sN sC sH sD w = .ok src ∧
      decodePeRedDstPort info ws sN sC = .ok dst ∧
      (src.target = .l2 → srcStage? = none) ∧
      (∀ r, srcStage? = some r →
        src.target ≠ .l2 ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          r.lo = wB.value.toNat ∧
          r.hi = wB.value.toNat + alignUp (th * wR.value.toNat) 64) ∧
      (dst.target = .l2 → dstStage? = none) ∧
      (∀ r, dstStage? = some r →
        dst.target ≠ .l2 ∧
        ∃ wB,
          ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          r.lo = wB.value.toNat ∧
          r.hi = wB.value.toNat + 2048) ∧
      op = .peReduce sN sC sH sD w kind src dst srcStage? dstStage? := by
  unfold decodePeReduceOp at hOk
  rcases checkKnownRegs_ok hOk with ⟨hKn, hOk⟩
  refine ebind hOk fun d hDims h => ebind_ h fun _ h => eite_ h fun h =>
    ebind_ h fun _ h => ebind_ h fun _ h => eite_ h fun h =>
    ebind h fun th hTh h => ebind_ h fun peK h => ?_
  have hOk1 := checkOptReg_ok h
  refine ebind hOk1 fun kind _ h => ebind h fun src hSrc h => ebind h fun dst hDst h =>
    eite_ite_ h fun h => ebind h fun srcStage? hSS h => ?_
  extract_lets -underBinder +onlyGivenNames jpDS at h
  refine decodePeRedDstStage_jp (jp := jpDS) h fun dstStage? hDSL2 hDSSome h => ?_
  dsimp -zeta only [jpDS] at h
  refine ebind_ h fun _ hPure => ?_
  have hSSProps := decodePeRedSrcStage_ok hSS
  exact ⟨hKn, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSSProps.1, hSSProps.2, hDSL2, hDSSome, (Except.ok.inj hPure).symm⟩

/-- Elimination lemma for `Vane.Verify.vCheckExtentAxisStride`. -/
theorem vCheckExtentAxisStride_eq
    {ws : Array DecodedWrite} {ext minVal align addr sVal sv : Nat}
    {nm omitReason prefixMsg : String}
    (hGt : ext > 1 → ∃ wx, ws.find? (fun w => w.byteAddr == addr) = some wx ∧ sVal = wx.value.toNat)
    (hLe : ext ≤ 1 → sVal = 0)
    (hAx : vCheckExtentAxisStride ws ext minVal align addr nm omitReason prefixMsg = .ok sv) :
    sVal = sv := by
  unfold vCheckExtentAxisStride at hAx
  by_cases hgt : ext > 1
  · simp only [hgt, ↓reduceIte] at hAx
    refine ebind hAx fun wr hwr h => eite_ h fun hP => ?_
    cases hP
    rcases hGt hgt with ⟨wx, hfwx, hval⟩
    rw [myRequireDecodedWrite_ok hwr] at hfwx; cases hfwx; exact hval
  · simp only [hgt, ↓reduceIte] at hAx
    refine ebind_ hAx fun _ hP => ?_
    cases hP
    exact hLe (Nat.le_of_not_lt hgt)

end Vane.Proofs
