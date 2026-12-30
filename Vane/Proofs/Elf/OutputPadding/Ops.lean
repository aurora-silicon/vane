module

import all Vane.Backend.ValidateDag
import all Vane.Pool
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.Elf.OutputPadding.Core
import Vane.Proofs.MachinePortHelpers.Ports

public section

/-!
# HWX Output Row-Padding Cleanliness — Basic Op Extractors (`Vane.Proofs.Elf.OutputPaddingOps`)

Fast monadic unpacking helpers, decoder positivity/layout lemmas, and `OutWriteStep` extractors
for `stepOneSrc`, `stepTwoSrc`, `stepNeConv`, `stepNeConvQuant`, `stepPePool`, `stepNePool`,
`stepNeChannelReduce`, and `stepPeReduce`.
-/

namespace Vane.Proofs.Elf.OutputPadding

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.TaskStream
open Vane.Verify
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Proofs
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Fast Monadic Unpacking Helpers (Zero Unbounded `simp`)
-- ============================================================================

theorem ex_bind_subst {α β : Type} {m : Except String α} {a : α} {k : α → Except String β} {r : β}
    (hm : m = .ok a) (h : (m >>= k) = .ok r) : k a = .ok r := by
  rw [hm] at h; exact h

theorem ex_reqNone_ok {α β : Type} {o : Option α} {msg : α → String} {k : Unit → Except String β} {r : β}
    (h : (requireNone o msg >>= k) = .ok r) : o = none ∧ k () = .ok r := by
  unfold requireNone at h
  cases o with
  | none => exact ⟨rfl, h⟩
  | some _ => cases h

theorem ex_src2_ok {β : Type} {ws : Array DecodedWrite} {k : Except String β} {r : β}
    (h : (match ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
          | some s2 =>
            if (s2.value != src2CfgValue) = true then
              (unsupported "enabled second source port" : Except String Unit) >>= fun _ => k
            else k
          | _ => k) = .ok r) :
    k = .ok r := by
  cases hF : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
  | none => rw [hF] at h; exact h
  | some s2 => rw [hF] at h; exact (except_ite_throw_ok (k := fun _ => k) h).2

theorem ex_ite_nested_throw {β : Type} {c1 c2 : Bool} {e : String} {k : Unit → Except String β} {r : β}
    (h : (if c1 = true then (if c2 = true then (throw e >>= k) else k ()) else k ()) = .ok r) :
    k () = .ok r := by
  cases c1 with
  | false => exact h
  | true => exact (except_ite_throw_ok h).2

theorem ex_guard_ok {β : Type} {c : Bool} {msg : String} {k : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= k) = .ok r) : c = true ∧ k () = .ok r := by
  unfold guardOk at h
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

theorem out0_addr_of_guard {out0 : ValidatedSurface} {t : MemTarget}
    (h : (match t with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true) :
    ∀ addr sp, t = .outputSurf addr sp → addr = out0.sect.addr := by
  intro addr sp ht; rw [ht] at h; exact beq_iff_eq.mp h

private theorem ex_skip1 {α β : Type} {m : Except String α} {k : α → Except String β} {r : β}
    (h : (m >>= k) = .ok r) : ∃ a, k a = .ok r := by
  obtain ⟨a, _, h⟩ := except_bind_ok h; exact ⟨a, h⟩

private theorem ex_skip2 {α1 α2 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {k : α1 → α2 → Except String β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => k a1 a2) = .ok r) :
    ∃ a1 a2, k a1 a2 = .ok r := by
  obtain ⟨a1, _, h⟩ := except_bind_ok h
  obtain ⟨a2, _, h⟩ := except_bind_ok h
  exact ⟨a1, a2, h⟩

private theorem ex_skip3 {α1 α2 α3 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {k : α1 → α2 → α3 → Except String β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => k a1 a2 a3) = .ok r) :
    ∃ a1 a2 a3, k a1 a2 a3 = .ok r := by
  obtain ⟨a1, _, h⟩ := except_bind_ok h
  obtain ⟨a2, _, h⟩ := except_bind_ok h
  obtain ⟨a3, _, h⟩ := except_bind_ok h
  exact ⟨a1, a2, a3, h⟩

private theorem ex_skip4 {α1 α2 α3 α4 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3} {m4 : α1 → α2 → α3 → Except String α4}
    {k : α1 → α2 → α3 → α4 → Except String β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 =>
          m4 a1 a2 a3 >>= fun a4 => k a1 a2 a3 a4) = .ok r) :
    ∃ a1 a2 a3 a4, k a1 a2 a3 a4 = .ok r := by
  obtain ⟨a1, _, h⟩ := except_bind_ok h
  obtain ⟨a2, _, h⟩ := except_bind_ok h
  obtain ⟨a3, _, h⟩ := except_bind_ok h
  obtain ⟨a4, _, h⟩ := except_bind_ok h
  exact ⟨a1, a2, a3, a4, h⟩

private theorem ex_skip5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except String β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 =>
          m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => k a1 a2 a3 a4 a5) = .ok r) :
    ∃ a1 a2 a3 a4 a5, k a1 a2 a3 a4 a5 = .ok r := by
  obtain ⟨a1, _, h⟩ := except_bind_ok h
  obtain ⟨a2, _, h⟩ := except_bind_ok h
  obtain ⟨a3, _, h⟩ := except_bind_ok h
  obtain ⟨a4, _, h⟩ := except_bind_ok h
  obtain ⟨a5, _, h⟩ := except_bind_ok h
  exact ⟨a1, a2, a3, a4, a5, h⟩

private theorem ex_skip6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {k : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 =>
          m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 =>
          m6 a1 a2 a3 a4 a5 >>= fun a6 => k a1 a2 a3 a4 a5 a6) = .ok r) :
    ∃ a1 a2 a3 a4 a5 a6, k a1 a2 a3 a4 a5 a6 = .ok r := by
  obtain ⟨a1, _, h⟩ := except_bind_ok h
  obtain ⟨a2, a3, a4, a5, a6, h⟩ := ex_skip5 h
  exact ⟨a1, a2, a3, a4, a5, a6, h⟩

private theorem ex_guard_skip {β : Type} {c : Bool} {msg : String} {k : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= k) = .ok r) : k () = .ok r :=
  (ex_guard_ok h).2

private theorem ex_ite_skip {β : Type} {c : Bool} {e : String} {k : Unit → Except String β} {r : β}
    (h : (if c = true then (throw e >>= k) else k ()) = .ok r) : k () = .ok r :=
  (except_ite_throw_ok h).2

private theorem ex_ite_skip2 {β : Type} {c1 c2 : Bool} {e1 e2 : String} {k : Except String β} {r : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      k) = .ok r) : k = .ok r :=
  (except_ite_throw_2 h).2.2

private theorem ex_ite_skip4 {β : Type} {c1 c2 c3 c4 : Bool} {e1 e2 e3 e4 : String}
    {k : Except String β} {r : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      if c4 then throw e4
      k) = .ok r) : k = .ok r :=
  (except_ite_throw_2 (except_ite_throw_2 h).2.2).2.2

private theorem ex_ite2_throw {α : Type} {c1 c2 : Bool} {t1 t2 : Except String α} {e : String} {r : α}
    (h : (if c1 = true then t1 else if c2 = true then t2 else Except.error e) = .ok r) :
    (c1 = true ∧ t1 = .ok r) ∨ (c1 = false ∧ c2 = true ∧ t2 = .ok r) := by
  cases c1 with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => cases c2 with
    | true => exact Or.inr ⟨rfl, rfl, h⟩
    | false => cases h

private theorem ex_port_mode_split {α1 α2 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String UInt32} {m3 : α1 → Except String α2}
    {bad : α2 → Bool} {eP : String} {eM : UInt32 → String}
    {tL2 tDma : α1 → Except String β} {r : β}
    (h : (do
      let w ← m1
      let mode ← m2 w
      if bad (← m3 w) then Except.error eP
      if mode == portModeL2 then tL2 w
      else if mode == portModeDma then tDma w
      else Except.error (eM mode)) = .ok r) :
    ∃ w, tL2 w = .ok r ∨ tDma w = .ok r := by
  obtain ⟨w, _, h⟩ := except_bind_ok h
  obtain ⟨mode, _, h⟩ := except_bind_ok h
  obtain ⟨p, _, h⟩ := except_bind_ok h
  have h := (except_ite_throw_ok h).2
  rcases ex_ite2_throw h with ⟨_, hL2⟩ | ⟨_, _, hDma⟩
  · exact ⟨w, Or.inl hL2⟩
  · exact ⟨w, Or.inr hDma⟩


-- ============================================================================
-- 2. Compact Decoder Positivity & Layout Lemmas
-- ============================================================================

private theorem ex_dma_bar_pair {α : Type} {ws : Array DecodedWrite} {loAddr hiAddr : Nat}
    {eLo eHi eSl : String} {k : DecodedWrite → DecodedWrite → UInt8 → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == loAddr) with
      | some wLo =>
        match ws.find? (fun (x : DecodedWrite) => x.byteAddr == hiAddr) with
        | some wHi =>
          match wLo.barSlot with
          | some slot => k wLo wHi slot
          | _ => Except.error eSl
        | _ => Except.error eHi
      | _ => Except.error eLo) = .ok r) :
    ∃ wLo wHi slot, k wLo wHi slot = .ok r := by
  generalize ws.find? (fun (x : DecodedWrite) => x.byteAddr == loAddr) = oLo at h
  cases oLo with
  | none => cases h
  | some wLo =>
    dsimp only at h
    generalize ws.find? (fun (x : DecodedWrite) => x.byteAddr == hiAddr) = oHi at h
    cases oHi with
    | none => cases h
    | some wHi =>
      dsimp only at h
      cases hs : wLo.barSlot with
      | none => rw [hs] at h; cases h
      | some slot => rw [hs] at h; exact ⟨wLo, wHi, slot, h⟩

theorem decodeResMemPort_chw_of_outputSurf {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {dst : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok dst) :
    ∀ addr sp, dst.target = .outputSurf addr sp → dst.port.layout = .chw := by
  intro addr sp ht
  unfold decodeResMemPort at hOk
  obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
  · obtain ⟨_, _, _, _, _, _, _, _, hOk⟩ := except_bind_4 hOk
    have hOk := (except_ite_prop_throw_ok hOk).2; cases hOk; cases ht
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    have hOk := (except_ite_throw_ok hOk).2
    unfold decodeDmaMemPort at hOk
    obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair hOk
    have hOk := (except_ite_throw_ok hOk).2
    dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames jpRow at hOk
    obtain ⟨row, hOk⟩ : ∃ row, jpRow row = .ok dst := by
      generalize ws.find? (fun x => x.byteAddr == regResDmaRowStride) = oR at hOk
      cases oR with
      | some wr => exact ⟨wr.value.toNat, hOk⟩
      | none => exact ⟨alignUp (2 * w) 64, (except_ite_fail_ok hOk).2⟩
    dsimp -zeta only [jpRow] at hOk
    extract_lets -underBinder +onlyGivenNames jpPlane at hOk
    obtain ⟨plane, hOk⟩ : ∃ plane, jpPlane plane = .ok dst := by
      generalize ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) = oP at hOk
      cases oP with
      | some wp => exact ⟨wp.value.toNat, hOk⟩
      | none => exact ⟨h * row, (except_ite_fail_ok hOk).2⟩
    dsimp -zeta only [jpPlane] at hOk
    obtain ⟨_, tgt, _, _, hOk⟩ := except_bind_2 hOk
    cases tgt with
    | surface s => have hOk := (except_ite_prop_throw_ok (except_ite_throw_ok hOk).2).2; cases hOk; rfl
    | scratch sc => have hOk := (except_ite_prop_throw_ok (except_ite_throw_ok hOk).2).2; cases hOk; rfl
    | kernel _ | configZero => cases hOk

theorem decodeDims_pos {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) : 0 < c ∧ 0 < h ∧ 0 < w := by
  unfold decodeDims at hOk
  obtain ⟨_, _, _, _, _, hOk⟩ := ex_skip5 hOk
  obtain ⟨_, _, _, _, _, hOk⟩ := ex_skip5 hOk
  obtain ⟨hZero, hOk⟩ := except_ite_throw_ok hOk
  have hOk := (except_ite_throw_ok hOk).2
  dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (c, h, w) := by
    generalize ws.find? (fun x => x.byteAddr == regBatchN) = oB at hOk
    cases oB with | none => exact hOk | some _ => exact (except_ite_throw_ok hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hZero
  exact ⟨Nat.pos_of_ne_zero hZero.2, Nat.pos_of_ne_zero hZero.1.2, Nat.pos_of_ne_zero hZero.1.1⟩

theorem decodePePoolDims_pos {ws : Array DecodedWrite} {ci hi wi co ho wo : Nat}
    (hOk : decodePePoolDims ws = .ok (ci, hi, wi, co, ho, wo)) : 0 < co ∧ 0 < ho ∧ 0 < wo := by
  unfold decodePePoolDims at hOk
  obtain ⟨_, _, _, _, _, hOk⟩ := ex_skip5 hOk
  obtain ⟨_, _, _, _, _, hOk⟩ := ex_skip5 hOk
  obtain ⟨hZero, hOk⟩ := except_ite_throw_ok hOk
  have hOk := (except_ite_throw_ok hOk).2
  dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (ci, hi, wi, co, ho, wo) := by
    generalize ws.find? (fun x => x.byteAddr == regBatchN) = oB at hOk
    cases oB with | none => exact hOk | some _ => exact (except_ite_throw_ok hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hZero
  exact ⟨Nat.pos_of_ne_zero hZero.2, Nat.pos_of_ne_zero hZero.1.2, Nat.pos_of_ne_zero hZero.1.1.2⟩

theorem decodeNeConvCfg_hx_vy_pos {ws : Array DecodedWrite}
    {hin win hout wout kh kw sy sx pt pl hx vy : Nat}
    (hOk : decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl, hx, vy)) :
    0 < hx ∧ 0 < vy := by
  unfold decodeNeConvCfg at hOk
  replace hOk := ex_skip5 hOk; rcases hOk with ⟨_, _, _, _, _, hOk⟩
  replace hOk := ex_skip4 hOk; rcases hOk with ⟨_, _, _, _, hOk⟩
  replace hOk := ex_ite_skip2 hOk
  replace hOk := except_ite_throw_ok hOk; rcases hOk with ⟨hHV, hOk⟩
  replace hOk := ex_ite_skip4 hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hHV
  omega

theorem decodeNeChannelReduceDims_pos {ws : Array DecodedWrite} {ci h w : Nat}
    (hOk : decodeNeChannelReduceDims ws = .ok (ci, h, w)) : 0 < h ∧ 0 < w := by
  unfold decodeNeChannelReduceDims at hOk
  replace hOk := ex_skip5 hOk; rcases hOk with ⟨_, _, _, _, _, hOk⟩
  replace hOk := ex_skip5 hOk; rcases hOk with ⟨_, _, _, _, _, hOk⟩
  replace hOk := except_ite_throw_ok hOk; rcases hOk with ⟨hZero, hOk⟩
  replace hOk := ex_ite_skip2 hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hZero
  generalize ws.find? (fun x => x.byteAddr == regBatchN) = oB at hOk
  cases oB with
  | none => cases hOk; exact ⟨Nat.pos_of_ne_zero hZero.1.1.2, Nat.pos_of_ne_zero hZero.1.1.1⟩
  | some _ => replace hOk := ex_ite_skip hOk; cases hOk; exact ⟨Nat.pos_of_ne_zero hZero.1.1.2, Nat.pos_of_ne_zero hZero.1.1.1⟩

theorem decodePeReduceDims_pos {ws : Array DecodedWrite} {sN sC sH sD w : Nat}
    (hOk : decodePeReduceDims ws = .ok (sN, sC, sH, sD, w)) : 0 < sN ∧ 0 < sC := by
  unfold decodePeReduceDims at hOk
  replace hOk := ex_skip6 hOk; rcases hOk with ⟨_, _, _, _, _, _, hOk⟩
  replace hOk := ex_skip5 hOk; rcases hOk with ⟨_, _, _, _, _, hOk⟩
  replace hOk := ex_skip5 hOk; rcases hOk with ⟨_, _, _, _, _, hOk⟩
  replace hOk := except_ite_throw_ok hOk; rcases hOk with ⟨hZero, hOk⟩
  replace hOk := ex_ite_skip hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hZero
  exact ⟨Nat.pos_of_ne_zero hZero.2, Nat.pos_of_ne_zero hZero.1.1.1.2⟩

theorem decodeNeViewDims_pos {ws : Array DecodedWrite} {bn c h w : Nat}
    (hOk : decodeNeViewDims ws = .ok (bn, c, h, w)) : 0 < bn ∧ 0 < c ∧ 0 < h ∧ 0 < w := by
  unfold decodeNeViewDims at hOk
  replace hOk := ex_skip5 hOk; rcases hOk with ⟨_, _, _, _, _, hOk⟩
  replace hOk := ex_skip5 hOk; rcases hOk with ⟨_, _, _, _, _, hOk⟩
  extract_lets -underBinder +onlyGivenNames _cOut jpDin at hOk
  replace hOk : ∃ v, jpDin v = .ok (bn, c, h, w) := by
    generalize ws.find? (fun x => x.byteAddr == regDin) = o1 at hOk
    cases o1 with
    | none => exact ⟨1, hOk⟩
    | some wd => dsimp -zeta only at hOk; replace hOk := ex_skip1 hOk; rcases hOk with ⟨_, hOk⟩; exact ⟨_, hOk⟩
  rcases hOk with ⟨dIn, hOk⟩
  dsimp -zeta only [jpDin] at hOk
  extract_lets -underBinder +onlyGivenNames jpDout at hOk
  replace hOk : ∃ v, jpDout v = .ok (bn, c, h, w) := by
    generalize ws.find? (fun x => x.byteAddr == regDout) = o2 at hOk
    cases o2 with
    | none => exact ⟨1, hOk⟩
    | some wd => dsimp -zeta only at hOk; replace hOk := ex_skip1 hOk; rcases hOk with ⟨_, hOk⟩; exact ⟨_, hOk⟩
  rcases hOk with ⟨dOut, hOk⟩
  dsimp -zeta only [jpDout] at hOk
  extract_lets -underBinder +onlyGivenNames jpBn at hOk
  replace hOk : ∃ v, jpBn v = .ok (bn, c, h, w) := by
    generalize ws.find? (fun x => x.byteAddr == regBatchN) = o3 at hOk
    cases o3 with
    | none => exact ⟨1, hOk⟩
    | some wn => dsimp -zeta only at hOk; replace hOk := ex_skip1 hOk; rcases hOk with ⟨_, hOk⟩; exact ⟨_, hOk⟩
  rcases hOk with ⟨batchN, hOk⟩
  dsimp -zeta only [jpBn] at hOk
  replace hOk := ex_ite_skip hOk
  replace hOk := except_ite_throw_ok hOk; rcases hOk with ⟨hZero, hOk⟩
  replace hOk := ex_ite_skip hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hZero
  exact ⟨Nat.pos_of_ne_zero hZero.2, Nat.pos_of_ne_zero hZero.1.2,
    Nat.pos_of_ne_zero hZero.1.1.2, Nat.pos_of_ne_zero hZero.1.1.1⟩

theorem decodeNeMatmulDims_pos {ws : Array DecodedWrite} {b m k n : Nat}
    (hOk : decodeNeMatmulDims ws = .ok (b, m, k, n)) : 0 < b ∧ 0 < m ∧ 0 < k ∧ 0 < n := by
  unfold decodeNeMatmulDims at hOk
  replace hOk := ex_skip6 hOk; rcases hOk with ⟨_, _, _, _, _, _, hOk⟩
  replace hOk := ex_skip6 hOk; rcases hOk with ⟨_, _, _, _, _, _, hOk⟩
  extract_lets -underBinder +onlyGivenNames _th jpB at hOk
  replace hOk : ∃ v, jpB v = .ok (b, m, k, n) := by
    generalize ws.find? (fun x => x.byteAddr == regBatchN) = oB at hOk
    cases oB with
    | none => exact ⟨1, hOk⟩
    | some wB => dsimp -zeta only at hOk; replace hOk := ex_skip1 hOk; rcases hOk with ⟨_, hOk⟩; exact ⟨_, hOk⟩
  rcases hOk with ⟨bv, hOk⟩
  dsimp -zeta only [jpB] at hOk
  replace hOk := ex_ite_skip hOk
  replace hOk := except_ite_throw_ok hOk; rcases hOk with ⟨hN, hOk⟩
  replace hOk := except_ite_throw_ok hOk; rcases hOk with ⟨hBmk, hOk⟩
  replace hOk := (except_ite_prop_throw_ok hOk).2
  replace hOk := ex_ite_skip hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hN hBmk
  exact ⟨Nat.pos_of_ne_zero hBmk.2, Nat.pos_of_ne_zero hBmk.1.2,
    Nat.pos_of_ne_zero hBmk.1.1, Nat.pos_of_ne_zero hN.1⟩

-- ============================================================================
-- 3. Basic Per-Op `OutWriteStep` Extractors
-- ============================================================================

theorem stepOneSrc_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {ws : Array DecodedWrite} {known : List Nat} {isNeAct : Bool}
    {f : UInt16 → UInt16} {dims : TensorDims} {expSrc dst : MemRegion}
    {stages : List L2Range} {tid : Nat} {st st' : ProgState}
    (hStep : stepOneSrc info ws known isNeAct f st = .ok st')
    (hVal : validateDagOneSrc info out0 ws known isNeAct dims expSrc tid = .ok (dst, stages)) :
    OutWriteStep out0 dst dims st st' := by
  unfold validateDagOneSrc at hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨⟨c, h, w⟩, hD1, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstV, hDstV, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  cases hVal
  unfold stepOneSrc at hStep
  extract_lets -underBinder +onlyGivenNames jp0 at hStep; rw [hRegOk] at hStep; dsimp -zeta only [jp0] at hStep; clear jp0
  replace hStep := ex_bind_subst hD1 hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_src2_ok hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_bind_subst hDstV hStep
  replace hStep := ex_skip5 hStep; rcases hStep with ⟨_, _, _, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩
  cases hStep
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims
  rcases hDims with ⟨⟨rfl, rfl⟩, rfl⟩
  rcases decodeDims_pos hD1 with ⟨hc, hh, hw⟩
  exact outWriteStep_with_l2 (writeBuf_outWriteStep
    ⟨hc, hh, hw, (decodeResMemPort_props hDstV).1⟩
    (out0_addr_of_guard hOut0) (fun sp ht => decodeResMemPort_chw_of_outputSurf hDstV out0.sect.addr sp ht) hW)

theorem stepTwoSrc_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {ws : Array DecodedWrite} {op : PeBinOp} {rev : Bool}
    {xDims zDims outDims : TensorDims} {xReg zReg dst : MemRegion}
    {stages : List L2Range} {tid : Nat} {st st' : ProgState}
    (hStep : stepTwoSrc info ws st = .ok st')
    (hVal : validateDagTwoSrc info out0 ws op rev xDims zDims outDims xReg zReg tid = .ok (dst, stages)) :
    OutWriteStep out0 dst outDims st st' := by
  unfold validateDagTwoSrc at hVal
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨⟨c, h, w⟩, hD1, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal; replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal; replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstV, hDstV, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := ex_skip6 hVal; rcases hVal with ⟨_, _, _, _, _, _, hVal⟩
  cases hVal
  unfold stepTwoSrc at hStep
  extract_lets -underBinder +onlyGivenNames jpOp at hStep
  replace hStep : ∃ o, jpOp o = .ok st' := by
    generalize ws.find? (fun x => x.byteAddr == regPeOp) = oP at hStep
    cases oP with
    | none => cases hStep
    | some w =>
      dsimp -zeta only at hStep
      cases hB : BinaryOp.ofWord? w.value with
      | none => rw [hB] at hStep; cases hStep
      | some o => rw [hB] at hStep; exact ⟨o, hStep⟩
  rcases hStep with ⟨opW, hStep⟩
  dsimp -zeta only [jpOp] at hStep
  extract_lets -underBinder +onlyGivenNames jp0 at hStep; rw [hRegOk] at hStep; dsimp -zeta only [jp0] at hStep; clear jp0
  replace hStep := ex_bind_subst hD1 hStep
  replace hStep := ex_skip6 hStep; rcases hStep with ⟨_, _, _, _, _, _, hStep⟩
  replace hStep := ex_bind_subst hDstV hStep
  replace hStep := ex_skip6 hStep; rcases hStep with ⟨_, _, _, _, _, _, hStep⟩
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩
  cases hStep
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims
  rcases hDims with ⟨⟨rfl, rfl⟩, rfl⟩
  rcases decodeDims_pos hD1 with ⟨hc, hh, hw⟩
  exact outWriteStep_with_l2 (writeBuf_outWriteStep
    ⟨hc, hh, hw, (decodeResMemPort_props hDstV).1⟩
    (out0_addr_of_guard hOut0) (fun sp ht => decodeResMemPort_chw_of_outputSurf hDstV out0.sect.addr sp ht) hW)

private theorem stepNeConv_extract_writeBuf {hwx : ByteArray} {info : HwxInfo}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite} {st st' : ProgState}
    (hRegOk : ws.find? (fun w => !neConvRegs.contains w.byteAddr) = none)
    (hStep : stepNeConv hwx info totalTasks taskId ws st = .ok st') :
    ∃ cin hin win cout hout wout kh kw sy sx pt pl hx vy dst stW val l2',
      decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl, hx, vy) ∧
      decodeResMemPort info ws cout (hout * vy) (wout * hx) "result port" = .ok dst ∧
      st.writeBuf dst.target dst.port cout (hout * vy) (wout * hx) val = .ok stW ∧
      st' = { stW with l2 := l2' } := by
  unfold stepNeConv at hStep
  extract_lets -underBinder +onlyGivenNames jp0 at hStep; rw [hRegOk] at hStep; dsimp -zeta only [jp0] at hStep; clear jp0
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨⟨cin, hin, win, cout, hout, wout⟩, hD1, hStep⟩
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨⟨kh, kw, sy, sx, pt, pl, hx, vy⟩, hCfg, hStep⟩
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_src2_ok hStep
  replace hStep := ex_skip3 hStep; rcases hStep with ⟨_, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip5 hStep; rcases hStep with ⟨_, _, _, _, _, hStep⟩
  extract_lets -underBinder +onlyGivenNames _wu jpDw at hStep
  replace hStep : ∃ isDw, jpDw isDw = .ok st' := by
    generalize ws.find? (fun x => x.byteAddr == regDwGroups) = oDw at hStep
    cases oDw with
    | none =>
      exact ⟨false, hStep⟩
    | some wd =>
      replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
      replace hStep := ex_ite_skip4 hStep
      exact ⟨true, hStep⟩
  rcases hStep with ⟨isDw, hStep⟩
  dsimp -zeta only [jpDw] at hStep
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨kern, _, hStep⟩
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨dst, hDst, hStep⟩
  replace hStep := ex_skip5 hStep; rcases hStep with ⟨_, _, _, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  dsimp -zeta only at hStep
  cases hq : kern.quant? with
  | none =>
    rw [hq] at hStep; dsimp -zeta only at hStep
    replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩; cases hStep
    exact ⟨cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, hx, vy, dst, stW, _, _, hD1, hCfg, hDst, hW, rfl⟩
  | some q =>
    cases q with
    | pal _ _ _ =>
      rw [hq] at hStep; dsimp -zeta only at hStep
      replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩; cases hStep
      exact ⟨cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, hx, vy, dst, stW, _, _, hD1, hCfg, hDst, hW, rfl⟩
    | int _ _ _ _ _ _ _ _ =>
      rw [hq] at hStep; dsimp -zeta only at hStep
      replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩; cases hStep
      exact ⟨cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, hx, vy, dst, stW, _, _, hD1, hCfg, hDst, hW, rfl⟩

theorem stepNeConv_outWriteStep {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {srcReg dst : MemRegion} {hx vy : Nat} {edgePad : Bool}
    {stages : List L2Range} {st st' : ProgState}
    (hStep : stepNeConv hwx info totalTasks taskId ws st = .ok st')
    (hVal : validateDagNeConv hwx info out0 totalTasks taskId ws inDims outDims
      kh kw sy sx pt pl isDw weights bias? act srcReg hx vy edgePad = .ok (dst, stages)) :
    OutWriteStep out0 dst outDims st st' := by
  unfold validateDagNeConv at hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hPhase, hVal⟩
  rcases stepNeConv_extract_writeBuf hRegOk hStep with
    ⟨cin, hin, win, cout, hout, wout, dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy, dstS, stW, val, l2',
      hD1, hCfg, hDstS, hW, rfl⟩
  replace hVal := ex_bind_subst hD1 hVal
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_bind_subst hCfg hVal
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hCfgEq, hVal⟩
  replace hVal := ex_skip5 hVal; rcases hVal with ⟨_, _, _, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip6 hVal; rcases hVal with ⟨_, _, _, _, _, _, hVal⟩
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal; replace hVal := ex_guard_skip hVal; replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal; replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstV, hDstV, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  cases hVal
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hPhase hDims hCfgEq
  rcases hPhase with ⟨⟨⟨_, _⟩, hModH⟩, hModW⟩
  rcases hDims with ⟨⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, hH⟩, hW'⟩
  rcases hCfgEq with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, rfl⟩, rfl⟩
  have hOutH : hout * dvy = outDims.h := by rw [hH]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hModH)
  have hOutW : wout * dhx = outDims.w := by rw [hW']; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hModW)
  rw [hOutH, hOutW] at hDstS hW
  rw [hDstS] at hDstV; cases hDstV
  rcases decodeNeConvDims_pos hD1 with ⟨_, _, _, hco, hho, hwo⟩
  rcases decodeNeConvCfg_hx_vy_pos hCfg with ⟨hhx, hvy⟩
  exact outWriteStep_with_l2 (writeBuf_outWriteStep
    ⟨hco, hOutH ▸ Nat.mul_pos hho hvy, hOutW ▸ Nat.mul_pos hwo hhx, (decodeResMemPort_props hDstS).1⟩
    (out0_addr_of_guard hOut0) (fun sp ht => decodeResMemPort_chw_of_outputSurf hDstS out0.sect.addr sp ht) hW)

theorem stepNeConvQuant_outWriteStep {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {srcReg dst : MemRegion} {stages : List L2Range} {st st' : ProgState}
    (hStep : stepNeConv hwx info totalTasks taskId ws st = .ok st')
    (hVal : validateDagNeConvQuant hwx info out0 totalTasks taskId ws inDims outDims
      kh kw pt pl qWeights bias? act srcReg = .ok (dst, stages)) :
    OutWriteStep out0 dst outDims st st' := by
  unfold validateDagNeConvQuant at hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  rcases stepNeConv_extract_writeBuf hRegOk hStep with
    ⟨cin, hin, win, cout, hout, wout, dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy, dstS, stW, val, l2',
      hD1, hCfg, hDstS, hW, rfl⟩
  replace hVal := ex_bind_subst hD1 hVal
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_bind_subst hCfg hVal
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hScale1, hVal⟩
  replace hVal := ex_skip5 hVal; rcases hVal with ⟨_, _, _, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip6 hVal; rcases hVal with ⟨_, _, _, _, _, _, hVal⟩
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstV, hDstV, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  cases hVal
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims hScale1
  rcases hDims with ⟨⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, rfl⟩, rfl⟩
  rcases hScale1 with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, rfl⟩, rfl⟩
  simp only [Nat.mul_one] at hDstS hW
  rw [hDstS] at hDstV; cases hDstV
  rcases decodeNeConvDims_pos hD1 with ⟨_, _, _, hco, hho, hwo⟩
  exact outWriteStep_with_l2 (writeBuf_outWriteStep
    ⟨hco, hho, hwo, (decodeResMemPort_props hDstS).1⟩
    (out0_addr_of_guard hOut0) (fun sp ht => decodeResMemPort_chw_of_outputSurf hDstS out0.sect.addr sp ht) hW)

theorem stepPePool_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range} {st st' : ProgState}
    (hStep : stepPePool info ws st = .ok st')
    (hVal : validateDagPePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg = .ok (dst, stages)) :
    OutWriteStep out0 dst outDims st st' := by
  unfold validateDagPePool at hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨⟨ci, hi, wi, co, ho, wo⟩, hD1, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal; replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstV, hDstV, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  cases hVal
  unfold stepPePool at hStep
  extract_lets -underBinder +onlyGivenNames jp0 at hStep; rw [hRegOk] at hStep; dsimp -zeta only [jp0] at hStep; clear jp0
  replace hStep := ex_bind_subst hD1 hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_src2_ok hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_bind_subst hDstV hStep
  replace hStep := ex_skip5 hStep; rcases hStep with ⟨_, _, _, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩
  cases hStep
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims
  rcases hDims with ⟨⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, rfl⟩, rfl⟩
  rcases decodePePoolDims_pos hD1 with ⟨hco, hho, hwo⟩
  exact outWriteStep_with_l2 (writeBuf_outWriteStep
    ⟨hco, hho, hwo, (decodeResMemPort_props hDstV).1⟩
    (out0_addr_of_guard hOut0) (fun sp ht => decodeResMemPort_chw_of_outputSurf hDstV out0.sect.addr sp ht) hW)

theorem stepNePool_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range} {st st' : ProgState}
    (hStep : stepNePool info ws st = .ok st')
    (hVal : validateDagNePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg = .ok (dst, stages)) :
    OutWriteStep out0 dst outDims st st' := by
  unfold validateDagNePool at hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨⟨ci, hi, wi, co, ho, wo⟩, hD1, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal; replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstV, hDstV, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  cases hVal
  unfold stepNePool at hStep
  extract_lets -underBinder +onlyGivenNames jp0 at hStep; rw [hRegOk] at hStep; dsimp -zeta only [jp0] at hStep; clear jp0
  replace hStep := ex_bind_subst hD1 hStep
  replace hStep := ex_skip3 hStep; rcases hStep with ⟨_, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip3 hStep; rcases hStep with ⟨_, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_src2_ok hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_bind_subst hDstV hStep
  replace hStep := ex_skip5 hStep; rcases hStep with ⟨_, _, _, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩
  cases hStep
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims
  rcases hDims with ⟨⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, rfl⟩, rfl⟩
  rcases decodePePoolDims_pos hD1 with ⟨hco, hho, hwo⟩
  exact outWriteStep_with_l2 (writeBuf_outWriteStep
    ⟨hco, hho, hwo, (decodeResMemPort_props hDstV).1⟩
    (out0_addr_of_guard hOut0) (fun sp ht => decodeResMemPort_chw_of_outputSurf hDstV out0.sect.addr sp ht) hW)

theorem stepNeChannelReduce_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kind : NeChannelReduceKind}
    {srcReg dst : MemRegion} {stages : List L2Range} {st st' : ProgState}
    (hStep : stepNeChannelReduce info ws st = .ok st')
    (hVal : validateDagNeChannelReduce info out0 taskId ws inDims outDims kind srcReg = .ok (dst, stages)) :
    OutWriteStep out0 dst outDims st st' := by
  unfold validateDagNeChannelReduce at hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨⟨cin, h, w⟩, hD1, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstV, hDstV, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  cases hVal
  unfold stepNeChannelReduce at hStep
  extract_lets -underBinder +onlyGivenNames jp0 at hStep; rw [hRegOk] at hStep; dsimp -zeta only [jp0] at hStep; clear jp0
  replace hStep := ex_bind_subst hD1 hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip3 hStep; rcases hStep with ⟨_, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_src2_ok hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_bind_subst hDstV hStep
  replace hStep := ex_skip5 hStep; rcases hStep with ⟨_, _, _, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩
  cases hStep
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims
  rcases hDims with ⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, hc1⟩, hhEq⟩, hwEq⟩
  rcases decodeNeChannelReduceDims_pos hD1 with ⟨hh, hw⟩
  have hStr := (decodeResMemPort_props hDstV).1
  rw [← hc1, ← hhEq, ← hwEq] at hStr hW
  exact outWriteStep_with_l2 (writeBuf_outWriteStep
    ⟨by omega, by omega, by omega, hStr⟩
    (out0_addr_of_guard hOut0) (fun sp ht => decodeResMemPort_chw_of_outputSurf hDstV out0.sect.addr sp ht) hW)

theorem stepPeReduce_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {rc rh : Bool} {kind : PeReduceKind}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {st st' : ProgState}
    (hStep : stepPeReduce info ws st = .ok st')
    (hVal : validateDagPeReduce info out0 taskId ws inDims outDims rc rh kind srcReg = .ok (dstReg, stages)) :
    OutWriteStep out0 dstReg outDims st st' := by
  unfold validateDagPeReduce at hVal
  replace hVal := ex_reqNone_ok hVal; rcases hVal with ⟨hRegOk, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨⟨sN, sC, sH, sD, w⟩, hD1, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hDims, hVal⟩
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip2 hVal; rcases hVal with ⟨_, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip4 hVal; rcases hVal with ⟨_, _, _, _, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip1 hVal; rcases hVal with ⟨_, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dst, hDst, hVal⟩
  replace hVal := ex_guard_ok hVal; rcases hVal with ⟨hOut0, hVal⟩
  replace hVal := except_bind_ok hVal; rcases hVal with ⟨dstRegV, hDstReg, hVal⟩
  replace hVal := ex_guard_skip hVal
  replace hVal := ex_skip3 hVal; rcases hVal with ⟨_, _, _, hVal⟩
  cases hVal
  unfold stepPeReduce at hStep
  extract_lets -underBinder +onlyGivenNames jp0 at hStep; rw [hRegOk] at hStep; dsimp -zeta only [jp0] at hStep; clear jp0
  replace hStep := ex_bind_subst hD1 hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_src2_ok hStep
  replace hStep := ex_skip2 hStep; rcases hStep with ⟨_, _, hStep⟩
  replace hStep := ex_bind_subst hDst hStep
  replace hStep := ex_ite_nested_throw hStep
  replace hStep := ex_skip1 hStep; rcases hStep with ⟨_, hStep⟩
  replace hStep : ∃ stW val l2',
      st.writePeRedBuf dst sN sC val = .ok stW ∧ st' = { stW with l2 := l2' } := by
    cases hdt : dst.target with
    | l2 =>
      rw [hdt] at hStep; dsimp -zeta only at hStep
      replace hStep := ex_skip3 hStep; rcases hStep with ⟨_, _, _, hStep⟩
      replace hStep := ex_ite_skip hStep
      replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩; cases hStep
      exact ⟨stW, _, _, hW, rfl⟩
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      rw [hdt] at hStep; dsimp -zeta only at hStep
      replace hStep := ex_skip4 hStep; rcases hStep with ⟨_, _, _, _, hStep⟩
      replace hStep := ex_ite_skip hStep
      replace hStep := except_bind_ok hStep; rcases hStep with ⟨stW, hW, hStep⟩; cases hStep
      exact ⟨stW, _, _, hW, rfl⟩
  rcases hStep with ⟨stW, val, l2', hW, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims
  rcases hDims with ⟨⟨⟨⟨⟨⟨⟨hsN, hsC⟩, _⟩, _⟩, _⟩, hOutC⟩, hOutH⟩, hOutW⟩
  rcases decodePeReduceDims_pos hD1 with ⟨hsNpos, hsCpos⟩
  obtain ⟨⟨hBase64, hStr⟩, _, _⟩ := decodePeRedDstPort_props_full hDst
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := by
    unfold peReduceAxes at hsN hsC hOutC hOutH
    cases rc <;> cases rh <;> simp only at hsN hsC hOutC hOutH
    · by_cases h1 : (inDims.c == 1) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hsN hsC hOutC hOutH <;> omega
    · omega
    · omega
    · by_cases h1 : inDims.c > inDims.h <;> simp only [h1, ↓reduceIte] at hsN hsC hOutC hOutH <;> omega
  unfold validatePeRedDstReg at hDstReg
  cases hL2 : dst.isL2 with
  | true =>
    simp only [hL2, ↓reduceIte] at hDstReg hStr; cases hDstReg
    let l2Reg : MemRegion := { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } }
    have hValReg : RegionValid l2Reg outDims := by
      refine ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ?_⟩
      dsimp only [l2Reg, memPortStridesOk]
      exact ⟨hBase64, rfl, by rw [Nat.mul_mod]; simp, by omega, Nat.le_refl _⟩
    refine outWriteStep_with_l2 ⟨hValReg, ?_, ?_⟩
    · intro _; unfold ProgState.writePeRedBuf at hW; rw [hStr.1] at hW; cases hW; rfl
    · intro sp ht; cases ht
  | false =>
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hDstReg hStr
    replace hDstReg := ex_guard_ok hDstReg; rcases hDstReg with ⟨hStEq, hDstReg⟩; cases hDstReg
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStEq
    let dmaReg : MemRegion := { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }
    have hValReg : RegionValid dmaReg outDims :=
      regionValid_canonChw dst.target dst.base outDims hBase64 hOutPos.1 hOutPos.2.1 hOutPos.2.2
    have hOut0' := out0_addr_of_guard hOut0
    have hDmaP := peRed_dma_coordOf_and_pad (p := dst) (d := outDims) (sN := sN) (sC := sC)
      hL2 hBase64 hOutPos.1 hOutPos.2.1 hOutW
    refine outWriteStep_with_l2 ⟨hValReg, ?_, ?_⟩
    · intro hNe
      unfold ProgState.writePeRedBuf at hW
      cases ht : dst.target with
      | inputSurf _ _ => rw [ht] at hW; cases hW
      | l2 => rw [ht] at hW; cases hW; rfl
      | scratch _ => rw [ht] at hW; cases hW; rfl
      | outputSurf addr sp =>
        have ha := hOut0' addr sp ht
        exact absurd (ha ▸ ht) (hNe sp)
    · intro sp ht
      dsimp only at ht
      refine ⟨rfl, fun y hy => ?_⟩
      unfold ProgState.writePeRedBuf at hW
      rw [ht, hy] at hW
      have hany : (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
          (fun q => q.1.sect.addr == out0.sect.addr) = true := by simp
      simp only [hany, ↓reduceIte, Except.ok.injEq] at hW
      have hstW : stW.outputs = #[(out0, writePeRedDstRegion y dst sN sC (dst.extent sN sC) val)] := by
        rw [← hW]; simp
      have hRow64 : surfRow outDims = 64 := by
        unfold surfRow; rw [hOutW]; rfl
      have hPlane64 : surfPlane outDims = outDims.h * 64 := by
        unfold surfPlane; rw [hRow64]
      have hStrMatch :
          (sN = 1 ∧ sC = 1 ∧ outDims.c = 1 ∧ outDims.h = 1) ∨
          (sN = 1 ∧ sC = outDims.c ∧ outDims.h = 1 ∧ (sC = 1 ∨ dst.cStride = 64)) ∨
          (sN = 1 ∧ sC = outDims.h ∧ outDims.c = 1 ∧ (sC = 1 ∨ dst.cStride = 64)) ∨
          (sN = outDims.h ∧ sC = outDims.c ∧ 1 < outDims.c ∧
            (sN = 1 ∨ dst.nStride = 64) ∧ dst.cStride = outDims.h * 64) := by
        unfold peReduceAxes at hsN hsC hOutC hOutH hStEq
        cases rc <;> cases rh <;> simp only at hsN hsC hOutC hOutH hStEq
        · by_cases hc1 : inDims.c = 1
          · simp only [hc1, beq_self_eq_true, ↓reduceIte, peRedOutDmaStride] at hsN hsC hOutC hOutH hStEq
            rw [hRow64] at hStEq
            exact Or.inr (Or.inr (Or.inl ⟨hsN, by omega, hOutC, hStEq.1⟩))
          · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte, peRedOutDmaStride] at hsN hsC hOutC hOutH hStEq
            rw [hPlane64, hRow64] at hStEq
            have hcGt1 : 1 < outDims.c := by omega
            have hcStEq : dst.cStride = outDims.h * 64 := hStEq.1.resolve_left (by omega)
            exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hcGt1, hStEq.2, hcStEq⟩))
        · simp only [peRedOutDmaStride, hPlane64] at hStEq
          rw [hOutH, Nat.one_mul] at hStEq
          exact Or.inr (Or.inl ⟨hsN, by omega, hOutH, hStEq.1⟩)
        · simp only [peRedOutDmaStride, hRow64] at hStEq
          exact Or.inr (Or.inr (Or.inl ⟨hsN, by omega, hOutC, hStEq.1⟩))
        · by_cases h1 : inDims.c > inDims.h <;> simp only [h1, ↓reduceIte] at hsN hsC hOutC hOutH <;>
            exact Or.inl ⟨hsN, hsC, hOutC, hOutH⟩
      have hProps := hDmaP hStrMatch
      refine ⟨_, hstW, ?_, ?_⟩
      · intro ch r xb hch hr hxbLo hxbHi hxbEv
        have hxbLo' : 2 ≤ xb := by omega
        have hxbHi' : xb < 64 := by
          have : alignUp (2 * outDims.w) 64 = 64 := by rw [hOutW]; rfl
          omega
        have h1 := hProps.1 ch r xb hch hr hxbLo' hxbHi'
        have hbEv : (dst.base + ch * surfPlane outDims + r * surfRow outDims + xb) % 2 = 0 := by
          rw [hPlane64, hRow64]
          have : (ch * (outDims.h * 64)) % 2 = 0 := by rw [← Nat.mul_assoc, Nat.mul_mod]; simp
          have : (r * 64) % 2 = 0 := by rw [Nat.mul_mod]; simp
          omega
        exact writePeRedDstRegion_pad_none y hbEv h1.1 h1.2 val
      · intro b hbEv hCoord
        exact writePeRedDstRegion_coordOf_none y hbEv (hProps.2 b hCoord) val

theorem stepPeAbs_outWriteStep {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion}
    {stages : List L2Range} {st st' : ProgState} {pcW mode : UInt32} {wOp : DecodedWrite}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hCls : classifyTask task = .peOp)
    (hPc : reg task.writes regPeCommon "peCommon" = .ok pcW)
    (hMode : decodeFieldChecked peCommonLayout pcW "mode" = .ok mode)
    (hM1 : (mode == peCommonOneSrcValue) = true)
    (hFind : task.writes.find? (·.byteAddr == regPeOp) = some wOp)
    (hAbs : (wOp.value == peOpAbsValue) = true)
    (hOne : validateDagOneSrc info out0 task.writes knownRegs false dims srcReg taskId = .ok (dst, stages)) :
    OutWriteStep out0 dst dims st st' := by
  unfold stepTask at hStep
  replace hStep := ex_ite_skip hStep
  rw [hCls] at hStep; dsimp -zeta only at hStep
  replace hStep := ex_bind_subst hPc hStep
  replace hStep := ex_bind_subst hMode hStep
  rw [beq_iff_eq.mp hM1] at hStep
  simp only [show (peCommonOneSrcValue == peCommonTwoSrcValue) = false by decide,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hFind, beq_iff_eq.mp hAbs,
    beq_self_eq_true] at hStep
  exact stepOneSrc_outWriteStep hStep hOne

theorem stepPeSquare_outWriteStep {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion}
    {stages : List L2Range} {st st' : ProgState} {pcW mode : UInt32} {wOp : DecodedWrite}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hCls : classifyTask task = .peOp)
    (hPc : reg task.writes regPeCommon "peCommon" = .ok pcW)
    (hMode : decodeFieldChecked peCommonLayout pcW "mode" = .ok mode)
    (hM1 : (mode == peCommonOneSrcValue) = true)
    (hFind : task.writes.find? (·.byteAddr == regPeOp) = some wOp)
    (hSq : (wOp.value == peOpSquareValue) = true)
    (hOne : validateDagOneSrc info out0 task.writes knownRegs false dims srcReg taskId = .ok (dst, stages)) :
    OutWriteStep out0 dst dims st st' := by
  unfold stepTask at hStep
  replace hStep := ex_ite_skip hStep
  rw [hCls] at hStep; dsimp -zeta only at hStep
  replace hStep := ex_bind_subst hPc hStep
  replace hStep := ex_bind_subst hMode hStep
  rw [beq_iff_eq.mp hM1] at hStep
  simp only [show (peCommonOneSrcValue == peCommonTwoSrcValue) = false by decide,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hFind, beq_iff_eq.mp hSq,
    show (peOpSquareValue == peOpAbsValue) = false by decide, beq_self_eq_true] at hStep
  exact stepOneSrc_outWriteStep hStep hOne

theorem stepPeChain_outWriteStep {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion}
    {stages : List L2Range} {st st' : ProgState} {pcW mode : UInt32}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hCls : classifyTask task = .peOp)
    (hPc : reg task.writes regPeCommon "peCommon" = .ok pcW)
    (hMode : decodeFieldChecked peCommonLayout pcW "mode" = .ok mode)
    (hM1 : (mode == peCommonOneSrcValue) = true)
    (hFind : task.writes.find? (·.byteAddr == regPeOp) = none)
    (hOne : validateDagOneSrc info out0 task.writes chainRegs false dims srcReg taskId = .ok (dst, stages)) :
    OutWriteStep out0 dst dims st st' := by
  unfold stepTask at hStep
  replace hStep := ex_ite_skip hStep
  rw [hCls] at hStep; dsimp -zeta only at hStep
  replace hStep := ex_bind_subst hPc hStep
  replace hStep := ex_bind_subst hMode hStep
  rw [beq_iff_eq.mp hM1] at hStep
  simp only [show (peCommonOneSrcValue == peCommonTwoSrcValue) = false by decide,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hFind] at hStep
  replace hStep := ex_skip3 hStep; rcases hStep with ⟨_, _, _, hStep⟩
  replace hStep := ex_ite_skip hStep
  exact stepOneSrc_outWriteStep hStep hOne

end Vane.Proofs.Elf.OutputPadding
