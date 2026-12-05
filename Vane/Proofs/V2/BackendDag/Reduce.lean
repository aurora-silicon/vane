module

import Vane.Backend.SyncAndEmit -- shake: keep
public import Vane.Proofs.V2.BackendDag.Core

@[expose] public section

/-!
# Soundness of Verified Reduction Validators (`validateDagPeReduce_sound`, `validateDagNeChannelReduce_sound`)

Proves single-task soundness of `validateDagPeReduce` and `validateDagNeChannelReduce` against
`Vane.Spec.Machine.stepPeReduce` and `Vane.Spec.Machine.stepNeChannelReduce`, together with
`PeRedDstPort` geometry/disjointness and reduction cell congruence helpers.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

private theorem peReduceKind_eq_of_beq {a b : PeReduceKind} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 p1 po1 sc1 ep1 =>
  cases b with | mk r2 p2 po2 sc2 ep2 =>
  change instBEqPeReduceKind.beq ⟨r1, p1, po1, sc1, ep1⟩ ⟨r2, p2, po2, sc2, ep2⟩ = true at h
  unfold instBEqPeReduceKind.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem neChannelReduceKind_eq_of_beq {a b : NeChannelReduceKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | min => cases b <;> first | rfl | cases h
  | sum s1 =>
    cases b with
    | sum s2 =>
      simp only [BEq.beq, instBEqNeChannelReduceKind.beq] at h
      rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h


private theorem evalPeReduceCell_congr {sH sD w : Nat} {kind : PeReduceKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    (hRead : ∀ h < sH, ∀ d < sD, ∀ x < w, readIn1 h d x = readIn2 h d x) :
    evalPeReduceCell sH sD w kind readIn1 = evalPeReduceCell sH sD w kind readIn2 := by
  unfold evalPeReduceCell
  split
  · dsimp only
    congr 1
    apply list_foldl_congr; intro accH h hh; rw [List.mem_range] at hh
    apply list_foldl_congr; intro accD d hd; rw [List.mem_range] at hd
    apply list_foldl_congr; intro accX x hx; rw [List.mem_range] at hx
    rw [hRead h hh d hd x hx]
  · dsimp only
    apply congrArg (fun acc0 =>
      let acc1 := match kind.scale? with | some sc => peRedMul11 acc0 sc | none => acc0
      let acc2 := match kind.eps? with | some e => peRedAdd24 acc1 e | none => acc1
      evalPeRedPostOp kind.postOp acc2)
    apply list_foldl_congr; intro accH h hh; rw [List.mem_range] at hh
    apply list_foldl_congr; intro accD d hd; rw [List.mem_range] at hd
    apply congrArg (peRedAdd24 accD)
    apply congrArg (fun p : F16Exact × F16Exact => peRedAdd24 p.1 p.2)
    apply list_foldl_congr; intro p s _
    have hStrip :
        (List.range 4).foldl (fun sv b =>
          if s * 32 + b * 8 ≥ w then sv
          else
            let bv :=
              let f (lane : Nat) : F16Exact :=
                if s * 32 + b * 8 + lane < w then
                  let v := F16Exact.ofBits (readIn1 h d (s * 32 + b * 8 + lane))
                  if (kind.preOp == 0x1c) = true then { v with neg := false }
                  else if (kind.preOp == 0x01) = true then peRedMul11 v v
                  else v
                else ⟨false, 0, 0⟩
              peRedAdd11 (peRedAdd11 (peRedAdd11 (peRedAdd11 (f 0) (f 1)) (f 2))
                (peRedAdd11 (peRedAdd11 (f 3) (f 4)) (f 5))) (peRedAdd11 (f 6) (f 7))
            if (b == 0) = true then bv else peRedAdd11 sv bv) ⟨false, 0, 0⟩ =
        (List.range 4).foldl (fun sv b =>
          if s * 32 + b * 8 ≥ w then sv
          else
            let bv :=
              let f (lane : Nat) : F16Exact :=
                if s * 32 + b * 8 + lane < w then
                  let v := F16Exact.ofBits (readIn2 h d (s * 32 + b * 8 + lane))
                  if (kind.preOp == 0x1c) = true then { v with neg := false }
                  else if (kind.preOp == 0x01) = true then peRedMul11 v v
                  else v
                else ⟨false, 0, 0⟩
              peRedAdd11 (peRedAdd11 (peRedAdd11 (peRedAdd11 (f 0) (f 1)) (f 2))
                (peRedAdd11 (peRedAdd11 (f 3) (f 4)) (f 5))) (peRedAdd11 (f 6) (f 7))
            if (b == 0) = true then bv else peRedAdd11 sv bv) ⟨false, 0, 0⟩ := by
      apply list_foldl_congr; intro sv b _
      by_cases hoff : s * 32 + b * 8 ≥ w
      · simp [hoff]
      · simp only [hoff, ↓reduceIte]
        have hLane : ∀ lane,
            (if s * 32 + b * 8 + lane < w then
              let v := F16Exact.ofBits (readIn1 h d (s * 32 + b * 8 + lane))
              if (kind.preOp == 0x1c) = true then { v with neg := false }
              else if (kind.preOp == 0x01) = true then peRedMul11 v v
              else v
            else ⟨false, 0, 0⟩) =
            (if s * 32 + b * 8 + lane < w then
              let v := F16Exact.ofBits (readIn2 h d (s * 32 + b * 8 + lane))
              if (kind.preOp == 0x1c) = true then { v with neg := false }
              else if (kind.preOp == 0x01) = true then peRedMul11 v v
              else v
            else ⟨false, 0, 0⟩) := by
          intro lane
          by_cases hx : s * 32 + b * 8 + lane < w
          · simp only [hx, ↓reduceIte, hRead h hh d hd _ hx]
          · simp [hx]
        simp only [hLane]
    rw [hStrip]

private theorem evalNeChannelReducePixel_congr {cin oy ox : Nat} {kind : NeChannelReduceKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    (hRead : ∀ ch < cin, readIn1 ch oy ox = readIn2 ch oy ox) :
    evalNeChannelReducePixel cin kind readIn1 oy ox =
    evalNeChannelReducePixel cin kind readIn2 oy ox := by
  unfold evalNeChannelReducePixel
  cases kind with
  | max =>
    dsimp only; congr 1
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [hRead ch hch]
  | min =>
    dsimp only; congr 1
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [hRead ch hch]
  | sum scaleBits =>
    dsimp only; congr 2
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [hRead ch hch]

private def peRedOutToHW (c _h : Nat) (rc rh : Bool) (ch r : Nat) : Nat × Nat :=
  match rc, rh with
  | false, false => if c == 1 then (0, r) else (r, ch)
  | false, true  => (0, ch)
  | true,  false => (0, r)
  | true,  true  => (0, 0)

private def peRedHwToIn (c h : Nat) (rc rh : Bool) (n ch h' d : Nat) : Nat × Nat :=
  match rc, rh with
  | false, false => if c == 1 then (0, ch) else (ch, n)
  | false, true  => (ch, h')
  | true,  false => (h', ch)
  | true,  true  => if c > h then (h', d) else (d, h')

private theorem decodePeRedDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {dst : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok dst) :
    dst.base % 64 = 0 ∧
    (dst.isL2 = true →
      dst.target = .l2 ∧
      (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
    (dst.isL2 = false →
      dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
      (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
      (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨cfgW, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨pVal, _, hOk⟩ := except_bind_ok_dag hOk
  by_cases hp1 : (pVal != 1) = true
  · rw [ite_eq_left_of_eq_true (h := eq_true hp1)] at hOk
    obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
  · rw [ite_eq_right_of_eq_false (h := eq_false hp1)] at hOk
    by_cases hL2 : (mode == portModeL2) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hL2)] at hOk
      obtain ⟨wBase, _, hOk⟩ := except_bind_ok_dag hOk
      by_cases hb64 : (wBase.toNat % 64 != 0) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hb64)] at hOk
        obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
      · rw [ite_eq_right_of_eq_false (h := eq_false hb64)] at hOk
        have hb64' : wBase.toNat % 64 = 0 := by simpa using hb64
        by_cases hOm : ((ws.find? (·.byteAddr == regResRowStride)).isSome ||
            (ws.find? (·.byteAddr == regResRowBytesA)).isSome) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hOm)] at hOk
          obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · rw [ite_eq_right_of_eq_false (h := eq_false hOm)] at hOk
          have hFinishL2 : ∀ cStr nStr,
              ((sC > 1 → cStr = 16) ∧ (sC ≤ 1 → cStr = 0)) →
              ((sN > 1 → nStr = sC * 16) ∧ (sN ≤ 1 → nStr = 0)) →
              (have port : PeRedDstPort := { target := .l2, base := wBase.toNat, nStride := nStr, cStride := cStr, isL2 := true };
               have ext := port.extent sN sC;
               have __do_jp := fun (_ : Unit) => pure (f := Except String) port;
               if wBase.toNat + ext > l2CapacityBytes then
                 (do .error s!"PE reduce result port: L2 range [{wBase.toNat}, {wBase.toNat + ext}) exceeds L2 capacity {l2CapacityBytes}"; __do_jp ())
               else __do_jp ()) = .ok dst →
              dst.base % 64 = 0 ∧
              (dst.isL2 = true →
                dst.target = .l2 ∧
                (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
              (dst.isL2 = false →
                dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
            intro cStr nStr hCProps hNProps hRest
            by_cases hCap : wBase.toNat + (PeRedDstPort.mk .l2 wBase.toNat nStr cStr true).extent sN sC > l2CapacityBytes
            · rw [ite_eq_left_of_eq_true (h := eq_true hCap)] at hRest
              obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
            · rw [ite_eq_right_of_eq_false (h := eq_false hCap)] at hRest
              simp only [pure, Except.pure, Except.ok.injEq] at hRest; subst hRest
              exact ⟨hb64', fun _ => ⟨rfl, hCProps.1, hCProps.2, hNProps.1, hNProps.2⟩, fun hc => by cases hc⟩
          have hAfterCL2 : ∀ cStr,
              ((sC > 1 → cStr = 16) ∧ (sC ≤ 1 → cStr = 0)) →
              (have __do_jp := fun nStride =>
                have port : PeRedDstPort := { target := .l2, base := wBase.toNat, nStride := nStride, cStride := cStr, isL2 := true };
                have ext := port.extent sN sC;
                have __do_jp := fun (_ : Unit) => pure (f := Except String) port;
                if wBase.toNat + ext > l2CapacityBytes then
                  (do .error s!"PE reduce result port: L2 range [{wBase.toNat}, {wBase.toNat + ext}) exceeds L2 capacity {l2CapacityBytes}"; __do_jp ())
                else __do_jp ();
               if sN > 1 then do
                 let sv := (← reg ws regResRowBytesB "resRowBytesB").toNat
                 if sv != sC * 16 then .error s!"PE reduce result port: L2 resRowBytesB {sv} != expected {sC * 16}"
                 else __do_jp sv
               else if (ws.find? (·.byteAddr == regResRowBytesB)).isSome then
                 .error "PE reduce result port: L2 mode with sN=1 must omit resRowBytesB"
               else __do_jp 0) = .ok dst →
              dst.base % 64 = 0 ∧
              (dst.isL2 = true →
                dst.target = .l2 ∧
                (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
              (dst.isL2 = false →
                dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
            intro cStr hCProps hN
            by_cases hsn : sN > 1
            · rw [ite_eq_left_of_eq_true (h := eq_true hsn)] at hN
              obtain ⟨wN, _, hN⟩ := except_bind_ok_dag hN
              by_cases hne : (wN.toNat != sC * 16) = true
              · rw [ite_eq_left_of_eq_true (h := eq_true hne)] at hN; cases hN
              · rw [ite_eq_right_of_eq_false (h := eq_false hne)] at hN
                exact hFinishL2 cStr wN.toNat hCProps ⟨fun _ => by simpa using hne, fun hle => by omega⟩ hN
            · rw [ite_eq_right_of_eq_false (h := eq_false hsn)] at hN
              by_cases hpre : (ws.find? (·.byteAddr == regResRowBytesB)).isSome = true
              · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hN; cases hN
              · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hN
                exact hFinishL2 cStr 0 hCProps ⟨fun hgt => by omega, fun _ => rfl⟩ hN
          by_cases hsc : sC > 1
          · rw [ite_eq_left_of_eq_true (h := eq_true hsc)] at hOk
            obtain ⟨wC, _, hOk⟩ := except_bind_ok_dag hOk
            by_cases hne : (wC.toNat != 16) = true
            · rw [ite_eq_left_of_eq_true (h := eq_true hne)] at hOk; cases hOk
            · rw [ite_eq_right_of_eq_false (h := eq_false hne)] at hOk
              exact hAfterCL2 wC.toNat ⟨fun _ => by simpa using hne, fun hle => by omega⟩ hOk
          · rw [ite_eq_right_of_eq_false (h := eq_false hsc)] at hOk
            by_cases hpre : (ws.find? (·.byteAddr == regResChanStride)).isSome = true
            · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hOk; cases hOk
            · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hOk
              exact hAfterCL2 0 ⟨fun hgt => by omega, fun _ => rfl⟩ hOk
    · rw [ite_eq_right_of_eq_false (h := eq_false hL2)] at hOk
      by_cases hDma : (mode == portModeDma) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hDma)] at hOk
        obtain ⟨dirVal, _, hOk⟩ := except_bind_ok_dag hOk
        by_cases hdir : (dirVal != 1) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hdir)] at hOk
          obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · rw [ite_eq_right_of_eq_false (h := eq_false hdir)] at hOk
          obtain ⟨fmtVal, _, hOk⟩ := except_bind_ok_dag hOk
          by_cases hfmt : (fmtVal != resFmtWordP1) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hfmt)] at hOk
            obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
          · rw [ite_eq_right_of_eq_false (h := eq_false hfmt)] at hOk
            cases hLo : ws.find? (·.byteAddr == regResBaseLo) with
            | none => rw [hLo] at hOk; cases hOk
            | some wLo =>
              rw [hLo] at hOk; dsimp only at hOk
              cases hHi : ws.find? (·.byteAddr == regResBaseHi) with
              | none => rw [hHi] at hOk; cases hOk
              | some wHi =>
                rw [hHi] at hOk; dsimp only at hOk
                cases hSlot : wLo.barSlot with
                | none => rw [hSlot] at hOk; cases hOk
                | some slot =>
                  rw [hSlot] at hOk; dsimp only at hOk
                  by_cases hSlm : (wHi.barSlot != some slot) = true
                  · rw [ite_eq_left_of_eq_true (h := eq_true hSlm)] at hOk
                    obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · rw [ite_eq_right_of_eq_false (h := eq_false hSlm)] at hOk
                    by_cases hb64 : (((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 != 0) = true
                    · rw [ite_eq_left_of_eq_true (h := eq_true hb64)] at hOk
                      obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · rw [ite_eq_right_of_eq_false (h := eq_false hb64)] at hOk
                      have hb64' : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 = 0 := by simpa using hb64
                      by_cases hOm : (ws.find? (·.byteAddr == regResDmaRowStride)).isSome = true
                      · rw [ite_eq_left_of_eq_true (h := eq_true hOm)] at hOk
                        obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                      · rw [ite_eq_right_of_eq_false (h := eq_false hOm)] at hOk
                        have hFinishDma : ∀ cStr nStr,
                            ((sC > 1 → 64 ≤ cStr ∧ cStr % 64 = 0) ∧ (sC ≤ 1 → cStr = 0)) →
                            ((sN > 1 → 64 ≤ nStr ∧ nStr % 64 = 0) ∧ (sN ≤ 1 → nStr = 0)) →
                            (have __do_jp := fun (_ : Unit) =>
                              let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
                              let port : PeRedDstPort := { target := .l2, base := base, nStride := nStr, cStride := cStr, isL2 := false }
                              let ext := port.extent sN sC
                              resolveBarTarget info slot >>= fun bt =>
                                match bt with
                                | .surface s =>
                                  have __do_jp := fun (_ : Unit) =>
                                    have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .outputSurf s.sect.addr s.span.toNat }
                                    if base + ext > min s.span.toNat s.sect.size.toNat then
                                      (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds surface '{s.shortName}'"; __do_jp ())
                                    else __do_jp ()
                                  if s.direction != .output then
                                    (do unsupported "PE reduce result port bound to a non-output surface"; __do_jp ())
                                  else __do_jp ()
                                | .scratch sc =>
                                  have __do_jp := fun (_ : Unit) =>
                                    have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .scratch sc.size.toNat }
                                    if base + ext > sc.size.toNat then
                                      (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds scratch size {sc.size}"; __do_jp ())
                                    else __do_jp ()
                                  if slot != barSlotScratch then
                                    (do .error s!"PE reduce result port: scratch BAR slot {slot} != {barSlotScratch}"; __do_jp ())
                                  else __do_jp ()
                                | .kernel _ => unsupported "PE reduce result port bound to the kernel section"
                                | .configZero => .error s!"PE reduce result port: BAR slot {slot} has zero base"
                             if (decide (sC > 1) && decide (sN > 1) && !(decide (cStr ≥ sN * nStr) || decide (nStr ≥ sC * cStr))) = true then
                               (do .error s!"PE reduce result port: overlapping DMA output strides (cStride={cStr}, nStride={nStr}) for {sN}x{sC}"; __do_jp ())
                             else __do_jp ()) = .ok dst →
                            dst.base % 64 = 0 ∧
                            (dst.isL2 = true →
                              dst.target = .l2 ∧
                              (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
                            (dst.isL2 = false →
                              dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                              (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                              (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
                          intro cStr nStr hCProps hNProps hRest
                          by_cases hNoOvl : (decide (sC > 1) && decide (sN > 1) && !(decide (cStr ≥ sN * nStr) || decide (nStr ≥ sC * cStr))) = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hNoOvl)] at hRest
                            obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                          · rw [ite_eq_right_of_eq_false (h := eq_false hNoOvl)] at hRest
                            have hOvl : sC > 1 → sN > 1 → cStr ≥ sN * nStr ∨ nStr ≥ sC * cStr := by
                              intro hc hn
                              simp only [hc, hn, decide_true, Bool.true_and, Bool.not_eq_true',
                                Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and, Nat.not_le] at hNoOvl
                              by_cases h1 : cStr ≥ sN * nStr
                              · exact Or.inl h1
                              · right
                                have hlt1 : cStr < sN * nStr := Nat.lt_of_not_ge h1
                                exact Nat.le_of_not_lt fun h2 => hNoOvl hlt1 h2
                            obtain ⟨bt, _, hRest⟩ := except_bind_ok_dag hRest
                            cases bt with
                            | surface s =>
                              dsimp only at hRest
                              by_cases hdirS : (s.direction != .output) = true
                              · rw [ite_eq_left_of_eq_true (h := eq_true hdirS)] at hRest
                                obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                              · rw [ite_eq_right_of_eq_false (h := eq_false hdirS)] at hRest
                                by_cases hOob : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) +
                                    (PeRedDstPort.mk .l2 ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) nStr cStr false).extent sN sC >
                                    min s.span.toNat s.sect.size.toNat
                                · rw [ite_eq_left_of_eq_true (h := eq_true hOob)] at hRest
                                  obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                                · rw [ite_eq_right_of_eq_false (h := eq_false hOob)] at hRest
                                  simp only [pure, Except.pure, Except.ok.injEq] at hRest; subst hRest
                                  exact ⟨hb64', fun hc => by simp at hc,
                                    fun _ => ⟨by simp, fun _ _ => by simp, hCProps.1, hCProps.2, hNProps.1, hNProps.2, hOvl⟩⟩
                            | scratch sc =>
                              dsimp only at hRest
                              by_cases hSlt : (slot != barSlotScratch) = true
                              · rw [ite_eq_left_of_eq_true (h := eq_true hSlt)] at hRest
                                obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                              · rw [ite_eq_right_of_eq_false (h := eq_false hSlt)] at hRest
                                by_cases hOob : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) +
                                    (PeRedDstPort.mk .l2 ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) nStr cStr false).extent sN sC >
                                    sc.size.toNat
                                · rw [ite_eq_left_of_eq_true (h := eq_true hOob)] at hRest
                                  obtain ⟨_, hE, _⟩ := except_bind_ok_dag hRest; cases hE
                                · rw [ite_eq_right_of_eq_false (h := eq_false hOob)] at hRest
                                  simp only [pure, Except.pure, Except.ok.injEq] at hRest; subst hRest
                                  exact ⟨hb64', fun hc => by simp at hc,
                                    fun _ => ⟨by simp, fun _ _ => by simp, hCProps.1, hCProps.2, hNProps.1, hNProps.2, hOvl⟩⟩
                            | kernel _ => cases hRest
                            | configZero => cases hRest
                        have hAfterCDma : ∀ cStr,
                            ((sC > 1 → 64 ≤ cStr ∧ cStr % 64 = 0) ∧ (sC ≤ 1 → cStr = 0)) →
                            (have __do_jp := fun nStride =>
                              have __do_jp := fun (_ : Unit) =>
                                let base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
                                let port : PeRedDstPort := { target := .l2, base := base, nStride := nStride, cStride := cStr, isL2 := false }
                                let ext := port.extent sN sC
                                resolveBarTarget info slot >>= fun bt =>
                                  match bt with
                                  | .surface s =>
                                    have __do_jp := fun (_ : Unit) =>
                                      have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .outputSurf s.sect.addr s.span.toNat }
                                      if base + ext > min s.span.toNat s.sect.size.toNat then
                                        (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds surface '{s.shortName}'"; __do_jp ())
                                      else __do_jp ()
                                    if s.direction != .output then
                                      (do unsupported "PE reduce result port bound to a non-output surface"; __do_jp ())
                                    else __do_jp ()
                                  | .scratch sc =>
                                    have __do_jp := fun (_ : Unit) =>
                                      have __do_jp := fun (_ : Unit) => pure (f := Except String) { port with target := .scratch sc.size.toNat }
                                      if base + ext > sc.size.toNat then
                                        (do .error s!"PE reduce result port: out of bounds: [{base}, {base + ext}) exceeds scratch size {sc.size}"; __do_jp ())
                                      else __do_jp ()
                                    if slot != barSlotScratch then
                                      (do .error s!"PE reduce result port: scratch BAR slot {slot} != {barSlotScratch}"; __do_jp ())
                                    else __do_jp ()
                                  | .kernel _ => unsupported "PE reduce result port bound to the kernel section"
                                  | .configZero => .error s!"PE reduce result port: BAR slot {slot} has zero base"
                              if (decide (sC > 1) && decide (sN > 1) && !(decide (cStr ≥ sN * nStride) || decide (nStride ≥ sC * cStr))) = true then
                                (do .error s!"PE reduce result port: overlapping DMA output strides (cStride={cStr}, nStride={nStride}) for {sN}x{sC}"; __do_jp ())
                              else __do_jp ();
                             if sN > 1 then do
                               let sv := (← reg ws regResDmaNStride "resDmaNStride").toNat
                               if sv < 64 || sv % 64 != 0 then
                                 .error s!"PE reduce result port: DMA resDmaNStride ({sv}) must be >= 64 and 64-byte aligned"
                               else __do_jp sv
                             else if (ws.find? (·.byteAddr == regResDmaNStride)).isSome then
                               .error "PE reduce result port: DMA mode with sN=1 must omit resDmaNStride"
                             else __do_jp 0) = .ok dst →
                            dst.base % 64 = 0 ∧
                            (dst.isL2 = true →
                              dst.target = .l2 ∧
                              (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0)) ∧
                            (dst.isL2 = false →
                              dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
                              (sC > 1 → 64 ≤ dst.cStride ∧ dst.cStride % 64 = 0) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
                              (sN > 1 → 64 ≤ dst.nStride ∧ dst.nStride % 64 = 0) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
                              (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride)) := by
                          intro cStr hCProps hN
                          by_cases hsn : sN > 1
                          · rw [ite_eq_left_of_eq_true (h := eq_true hsn)] at hN
                            obtain ⟨wN, _, hN⟩ := except_bind_ok_dag hN
                            by_cases hbad : (decide (wN.toNat < 64) || wN.toNat % 64 != 0) = true
                            · rw [ite_eq_left_of_eq_true (h := eq_true hbad)] at hN; cases hN
                            · rw [ite_eq_right_of_eq_false (h := eq_false hbad)] at hN
                              simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
                              exact hFinishDma cStr wN.toNat hCProps ⟨fun _ => ⟨hbad.1, by omega⟩, fun hle => by omega⟩ hN
                          · rw [ite_eq_right_of_eq_false (h := eq_false hsn)] at hN
                            by_cases hpre : (ws.find? (·.byteAddr == regResDmaNStride)).isSome = true
                            · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hN; cases hN
                            · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hN
                              exact hFinishDma cStr 0 hCProps ⟨fun hgt => by omega, fun _ => rfl⟩ hN
                        by_cases hsc : sC > 1
                        · rw [ite_eq_left_of_eq_true (h := eq_true hsc)] at hOk
                          obtain ⟨wC, _, hOk⟩ := except_bind_ok_dag hOk
                          by_cases hbad : (decide (wC.toNat < 64) || wC.toNat % 64 != 0) = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hbad)] at hOk; cases hOk
                          · rw [ite_eq_right_of_eq_false (h := eq_false hbad)] at hOk
                            simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
                            exact hAfterCDma wC.toNat ⟨fun _ => ⟨hbad.1, by omega⟩, fun hle => by omega⟩ hOk
                        · rw [ite_eq_right_of_eq_false (h := eq_false hsc)] at hOk
                          by_cases hpre : (ws.find? (·.byteAddr == regResDmaPlaneStride)).isSome = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hpre)] at hOk; cases hOk
                          · rw [ite_eq_right_of_eq_false (h := eq_false hpre)] at hOk
                            exact hAfterCDma 0 ⟨fun hgt => by omega, fun _ => rfl⟩ hOk
      · rw [ite_eq_right_of_eq_false (h := eq_false hDma)] at hOk; cases hOk

private theorem peRedDstPort_coordOf_offset {p : PeRedDstPort} {sN sC n c : Nat}
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDma : p.isL2 = false →
      (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0) ∧
      (sC > 1 → sN > 1 → p.cStride ≥ sN * p.nStride ∨ p.nStride ≥ sC * p.cStride))
    (hn : n < sN) (hc : c < sC) :
    p.coordOf sN sC (p.offset n c) = some (n, c) := by
  unfold PeRedDstPort.coordOf PeRedDstPort.offset
  have hge : ¬(p.base + n * p.nStride + c * p.cStride < p.base) := by omega
  have hsub : p.base + n * p.nStride + c * p.cStride - p.base = n * p.nStride + c * p.cStride := by omega
  simp only [hge, ↓reduceIte, hsub]
  by_cases hn1 : sN = 1
  · have hn0 : n = 0 := by omega
    subst hn1 hn0
    by_cases hc1 : sC = 1
    · have hc0 : c = 0 := by omega
      subst hc1 hc0; simp
    · simp only [beq_self_eq_true, show (sC == 1) = false by simp [hc1], Bool.and_false, ↓reduceIte,
        Nat.zero_mul, Nat.zero_add]
      have hcsPos : 0 < p.cStride := by
        cases hli : p.isL2
        · have := (hDma hli).1 (by omega); omega
        · have := (hL2 hli).1 (by omega); omega
      rw [Nat.mul_div_cancel _ hcsPos, Nat.mul_mod_left]
      simp [hc]
  · by_cases hc1 : sC = 1
    · have hc0 : c = 0 := by omega
      subst hc1 hc0
      simp only [show (sN == 1) = false by simp [hn1], beq_self_eq_true, Bool.false_and, ↓reduceIte,
        Nat.zero_mul, Nat.add_zero]
      have hnsPos : 0 < p.nStride := by
        cases hli : p.isL2
        · have := (hDma hli).2.2.1 (by omega); omega
        · have := (hL2 hli).2.2.1 (by omega); omega
      rw [Nat.mul_div_cancel _ hnsPos, Nat.mul_mod_left]
      simp [hn]
    · simp only [show (sN == 1) = false by simp [hn1], show (sC == 1) = false by simp [hc1],
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hnsPos : 0 < p.nStride := by
        cases hli : p.isL2
        · have := (hDma hli).2.2.1 (by omega); omega
        · have := (hL2 hli).2.2.1 (by omega); omega
      have hcsPos : 0 < p.cStride := by
        cases hli : p.isL2
        · have := (hDma hli).1 (by omega); omega
        · have := (hL2 hli).1 (by omega); omega
      by_cases hMajor : p.cStride ≥ sN * p.nStride
      · simp only [hMajor, ↓reduceIte]
        have hnLt : n * p.nStride < p.cStride := by
          have h1 : (n + 1) * p.nStride ≤ sN * p.nStride := Nat.mul_le_mul_right _ hn
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hComm : n * p.nStride + c * p.cStride = c * p.cStride + n * p.nStride := by omega
        rw [hComm]
        have ⟨hd1, hm1⟩ := div_mod_linear (a := c) hnLt
        rw [hd1, hm1, Nat.mul_div_cancel _ hnsPos, Nat.mul_mod_left]
        simp [hn, hc]
      · simp only [hMajor, ↓reduceIte]
        have hOther : p.nStride ≥ sC * p.cStride := by
          cases hli : p.isL2
          · rcases (hDma hli).2.2.2.2 (by omega) (by omega) with h1 | h2
            · exact absurd h1 hMajor
            · exact h2
          · have h1 := (hL2 hli).1 (by omega)
            have h2 := (hL2 hli).2.2.1 (by omega)
            rw [h1, h2]; exact Nat.le_refl _
        have hcLt : c * p.cStride < p.nStride := by
          have h1 : (c + 1) * p.cStride ≤ sC * p.cStride := Nat.mul_le_mul_right _ hc
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have ⟨hd1, hm1⟩ := div_mod_linear (a := n) hcLt
        rw [hd1, hm1, Nat.mul_div_cancel _ hcsPos, Nat.mul_mod_left]
        simp [hn, hc]

private theorem peRedDstPort_disjoint_outside {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDma : p.isL2 = false →
      (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.coordOf sN sC b = none ∧ p.inWrittenRow sN sC b = false := by
  rcases hDisj with hlt | hge
  · exact ⟨by unfold PeRedDstPort.coordOf; simp [hlt], by unfold PeRedDstPort.inWrittenRow; simp [hlt]⟩
  · have hNotLt : ¬(b < p.base) := by omega
    have hExtBnd : ∀ n c rem, n < sN → c < sC → rem < (if p.isL2 then 16 else 64) →
        n * p.nStride + c * p.cStride + rem < p.extent sN sC := by
      intro n c rem hn hc hrem
      unfold PeRedDstPort.extent
      cases hli : p.isL2
      · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
        have h1 : n * p.nStride ≤ (sN - 1) * p.nStride := Nat.mul_le_mul_right _ (by omega)
        have h2 : c * p.cStride ≤ (sC - 1) * p.cStride := Nat.mul_le_mul_right _ (by omega)
        omega
      · simp only [hli, ↓reduceIte] at hrem ⊢
        have hge64 := alignUp64_ge (sN * sC * 16)
        have hcStr : c * p.cStride = c * 16 := by
          by_cases h1 : sC > 1
          · rw [(hL2 hli).1 h1]
          · have : c = 0 := by omega
            subst this; simp
        have hnStr : n * p.nStride = n * (sC * 16) := by
          by_cases h1 : sN > 1
          · rw [(hL2 hli).2.2.1 h1]
          · have : n = 0 := by omega
            subst this; simp
        rw [hcStr, hnStr]
        have h1 : c * 16 + rem < (c + 1) * 16 := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (c + 1) * 16 ≤ sC * 16 := Nat.mul_le_mul_right _ hc
        have h3 : n * (sC * 16) + (c * 16 + rem) < (n + 1) * (sC * 16) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h4 : (n + 1) * (sC * 16) ≤ sN * (sC * 16) := Nat.mul_le_mul_right _ hn
        have h5 : sN * (sC * 16) = sN * sC * 16 := by rw [Nat.mul_assoc]
        omega
    have hLinePos : 0 < (if p.isL2 then 16 else 64) := by cases p.isL2 <;> decide
    constructor
    · unfold PeRedDstPort.coordOf
      simp only [hNotLt, ↓reduceIte]
      by_cases hn1 : sN = 1
      · by_cases hc1 : sC = 1
        · subst hn1 hc1
          have h0 := hExtBnd 0 0 0 (by omega) (by omega) hLinePos
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          have hne : (b == p.base) = false := by simp; omega
          simp [hne]
        · subst hn1
          simp only [beq_self_eq_true, show (sC == 1) = false by simp [hc1], Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : (decide ((b - p.base) / p.cStride < sC) && (b - p.base) % p.cStride == 0) = true
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            have hdm := Nat.div_add_mod (b - p.base) p.cStride
            rw [Nat.mul_comm p.cStride, hcond.2, Nat.add_zero] at hdm
            have hlt := hExtBnd 0 ((b - p.base) / p.cStride) 0 (by omega) hcond.1 hLinePos
            omega
          · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
      · by_cases hc1 : sC = 1
        · subst hc1
          simp only [show (sN == 1) = false by simp [hn1], beq_self_eq_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : (decide ((b - p.base) / p.nStride < sN) && (b - p.base) % p.nStride == 0) = true
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            have hdm := Nat.div_add_mod (b - p.base) p.nStride
            rw [Nat.mul_comm p.nStride, hcond.2, Nat.add_zero] at hdm
            have hlt := hExtBnd ((b - p.base) / p.nStride) 0 0 hcond.1 (by omega) hLinePos
            omega
          · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
        · simp only [show (sN == 1) = false by simp [hn1], show (sC == 1) = false by simp [hc1],
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hMaj : p.cStride ≥ sN * p.nStride
          · simp only [hMaj, ↓reduceIte]
            by_cases hcond : (decide ((b - p.base) % p.cStride / p.nStride < sN) &&
                decide ((b - p.base) / p.cStride < sC) && (b - p.base) % p.cStride % p.nStride == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              have hdm1 := Nat.div_add_mod (b - p.base) p.cStride
              have hdm2 := Nat.div_add_mod ((b - p.base) % p.cStride) p.nStride
              rw [Nat.mul_comm p.cStride] at hdm1
              rw [Nat.mul_comm p.nStride, hcond.2, Nat.add_zero] at hdm2
              have hlt := hExtBnd (((b - p.base) % p.cStride) / p.nStride) ((b - p.base) / p.cStride) 0
                hcond.1.1 hcond.1.2 hLinePos
              omega
            · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
          · simp only [hMaj, ↓reduceIte]
            by_cases hcond : (decide ((b - p.base) / p.nStride < sN) &&
                decide ((b - p.base) % p.nStride / p.cStride < sC) && (b - p.base) % p.nStride % p.cStride == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              have hdm1 := Nat.div_add_mod (b - p.base) p.nStride
              have hdm2 := Nat.div_add_mod ((b - p.base) % p.nStride) p.cStride
              rw [Nat.mul_comm p.nStride] at hdm1
              rw [Nat.mul_comm p.cStride, hcond.2, Nat.add_zero] at hdm2
              have hlt := hExtBnd ((b - p.base) / p.nStride) (((b - p.base) % p.nStride) / p.cStride) 0
                hcond.1.1 hcond.1.2 hLinePos
              omega
            · rw [ite_eq_right_of_eq_false (h := eq_false hcond)]
    · unfold PeRedDstPort.inWrittenRow
      simp only [hNotLt, ↓reduceIte]
      by_cases hn1 : sN = 1
      · by_cases hc1 : sC = 1
        · subst hn1 hc1
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_false_iff_not, Nat.not_lt]
          have hExtGe : (if p.isL2 then 16 else 64) ≤ p.extent 1 1 := by
            unfold PeRedDstPort.extent; cases p.isL2
            · simp
            · simp only [↓reduceIte, Nat.one_mul]; exact alignUp64_ge 16
          omega
        · subst hn1
          simp only [beq_self_eq_true, show (sC == 1) = false by simp [hc1], Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
          by_cases hltC : (b - p.base) / p.cStride < sC
          · right
            refine Nat.le_of_not_lt fun hltR => ?_
            have hdm := Nat.div_add_mod (b - p.base) p.cStride
            rw [Nat.mul_comm p.cStride] at hdm
            have hlt := hExtBnd 0 ((b - p.base) / p.cStride) ((b - p.base) % p.cStride) (by omega) hltC hltR
            omega
          · exact Or.inl (by omega)
      · by_cases hc1 : sC = 1
        · subst hc1
          simp only [show (sN == 1) = false by simp [hn1], beq_self_eq_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
          by_cases hltN : (b - p.base) / p.nStride < sN
          · right
            refine Nat.le_of_not_lt fun hltR => ?_
            have hdm := Nat.div_add_mod (b - p.base) p.nStride
            rw [Nat.mul_comm p.nStride] at hdm
            have hlt := hExtBnd ((b - p.base) / p.nStride) 0 ((b - p.base) % p.nStride) hltN (by omega) hltR
            omega
          · exact Or.inl (by omega)
        · simp only [show (sN == 1) = false by simp [hn1], show (sC == 1) = false by simp [hc1],
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases hli : p.isL2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hMaj : p.cStride ≥ sN * p.nStride
            · simp only [hMaj, ↓reduceIte]
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
              by_cases hnc : ((b - p.base) % p.cStride) / p.nStride < sN ∧ (b - p.base) / p.cStride < sC
              · right; refine Nat.le_of_not_lt fun hltR => ?_
                have hdm1 := Nat.div_add_mod (b - p.base) p.cStride
                have hdm2 := Nat.div_add_mod ((b - p.base) % p.cStride) p.nStride
                rw [Nat.mul_comm p.cStride] at hdm1; rw [Nat.mul_comm p.nStride] at hdm2
                have hlt := hExtBnd (((b - p.base) % p.cStride) / p.nStride) ((b - p.base) / p.cStride)
                  (((b - p.base) % p.cStride) % p.nStride) hnc.1 hnc.2 (by simpa [hli] using hltR)
                omega
              · left; by_cases h1 : ((b - p.base) % p.cStride) / p.nStride < sN
                · exact Or.inr (by omega)
                · exact Or.inl (by omega)
            · simp only [hMaj, ↓reduceIte]
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
              by_cases hnc : (b - p.base) / p.nStride < sN ∧ ((b - p.base) % p.nStride) / p.cStride < sC
              · right; refine Nat.le_of_not_lt fun hltR => ?_
                have hdm1 := Nat.div_add_mod (b - p.base) p.nStride
                have hdm2 := Nat.div_add_mod ((b - p.base) % p.nStride) p.cStride
                rw [Nat.mul_comm p.nStride] at hdm1; rw [Nat.mul_comm p.cStride] at hdm2
                have hlt := hExtBnd ((b - p.base) / p.nStride) (((b - p.base) % p.nStride) / p.cStride)
                  (((b - p.base) % p.nStride) % p.cStride) hnc.1 hnc.2 (by simpa [hli] using hltR)
                omega
              · left; by_cases h1 : (b - p.base) / p.nStride < sN
                · exact Or.inr (by omega)
                · exact Or.inl (by omega)
          · simp only [↓reduceIte, decide_eq_false_iff_not, Nat.not_lt]
            exact hge

private theorem read_writePeRedDstRegion_disjoint (buf : Surface UInt16) {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0))
    (hDma : p.isL2 = false →
      (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
      (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0))
    (hbEv : b % 2 = 0) (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD (b / 2) none = buf.getD (b / 2) none := by
  have ⟨hCoord, hRow⟩ := peRedDstPort_disjoint_outside hsN hsC hL2 hDma hDisj
  have hMul : 2 * (b / 2) = b := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : b / 2 < max buf.size ((p.base + p.extent sN sC) / 2)
  · simp only [writePeRedDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      hMul, hCoord, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writePeRedDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem peRed_outChw_disjoint_of_inWrittenRow_false {base oc oh b : Nat}
    (hRow : (MemPort.mk .chw base (oh * 64) 64).inWrittenRow oc oh 1 (oc * oh * 64) b = false) :
    b < base ∨ base + oc * oh * 64 ≤ b := by
  by_cases h1 : b < base
  · exact Or.inl h1
  · by_cases h2 : base + oc * oh * 64 ≤ b
    · exact Or.inr h2
    · exfalso
      have hIn : base ≤ b ∧ b < base + oc * oh * 64 := ⟨Nat.le_of_not_lt h1, Nat.lt_of_not_le h2⟩
      unfold MemPort.inWrittenRow at hRow
      simp only [show (b < base || b ≥ base + oc * oh * 64) = false by
        simp [Bool.or_eq_false_iff]; omega, Bool.false_eq_true, ↓reduceIte] at hRow
      have hMod64 : ((b - base) % (oh * 64)) % 64 < alignUp (2 * 1) 64 := by
        have : alignUp (2 * 1) 64 = 64 := by decide
        rw [this]; exact Nat.mod_lt _ (by omega)
      have hOhPos : 0 < oh := by
        by_cases h0 : oh = 0
        · subst h0; simp at hIn; omega
        · omega
      have hY : ((b - base) % (oh * 64)) / 64 < oh :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega))
      have hCh : (b - base) / (oh * 64) < oc :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc]; omega)
      simp [hCh, hY] at hRow
      have hA64 : alignUp 2 64 = 64 := by decide
      omega

private theorem peRed_dstExtent_eq {inDims outDims : TensorDims} {rc rh : Bool}
    {sN sC : Nat} {dst : PeRedDstPort} {dstReg : MemRegion}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hOutC : outDims.c = (peReduceAxes inDims.c inDims.h rc rh).outC)
    (hOutH : outDims.h = (peReduceAxes inDims.c inDims.h rc rh).outH)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64)
    (hDstRegL2 : dst.isL2 = true →
      dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } })
    (hDstRegDma : dst.isL2 = false →
      (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
      (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) :
    dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w := by
  cases hli : dst.isL2
  · rw [(hDstRegDma hli).2.2]
    have ⟨hCStr, hNStr, _⟩ := hDstRegDma hli
    unfold PeRedDstPort.extent MemPort.extent
    simp only [hli, Bool.false_eq_true, ↓reduceIte, hOutW, hSurfRow1, hSurfPlane1]
    rw [hChwExt]
    rw [hsC] at hCStr; rw [hsN] at hNStr; rw [hsN, hsC, hOutC, hOutH]
    cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutDmaStride, hSurfRow1, hSurfPlane1] at hCStr hNStr ⊢
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hCStr ⊢
        rcases hCStr with hh1 | hEq
        · rw [hh1]; simp
        · rw [hEq]; cases hh : inDims.h with | zero => omega | succ h' => simp [Nat.succ_mul]
      · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hCStr hNStr ⊢
        have hCEq : dst.cStride = inDims.h * 64 := by
          rcases hCStr with h | h
          · exact absurd h hc1
          · rw [h, hOutH]; simp [peReduceAxes, show (inDims.c == 1) = false by simp [hc1]]
        rw [hCEq]
        rcases hNStr with hh1 | hNEq
        · rw [hh1]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
          cases hc : inDims.c with | zero => omega | succ c' => simp [Nat.succ_mul]
        · rw [hNEq]
          cases hc : inDims.c with
          | zero => omega
          | succ c' =>
            cases hh : inDims.h with
            | zero => omega
            | succ h' => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add]; omega
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mul_one] at hCStr ⊢
      rcases hCStr with hc1 | hEq
      · rw [hc1]; simp
      · rw [hEq, hOutH]; simp only [peReduceAxes, Nat.one_mul]
        cases hc : inDims.c with | zero => omega | succ c' => simp [Nat.succ_mul]
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hCStr ⊢
      rcases hCStr with hh1 | hEq
      · rw [hh1]; simp
      · rw [hEq]; cases hh : inDims.h with | zero => omega | succ h' => simp [Nat.succ_mul]
    · split <;> simp
  · rw [hDstRegL2 hli]
    unfold PeRedDstPort.extent MemPort.extent
    simp only [hli, ↓reduceIte]
    have hProd : sN * sC = outDims.h * outDims.c := by
      rw [hsN, hsC, hOutC, hOutH]; unfold peReduceAxes
      cases rc with
      | false =>
        cases rh with
        | false => by_cases hc1 : inDims.c = 1 <;> simp [hc1]
        | true => simp
      | true =>
        cases rh with
        | false => simp [Nat.mul_comm]
        | true => by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
    rw [← Nat.mul_assoc, hProd, Nat.mul_assoc]

private theorem peRed_srcOffset_match {inDims : TensorDims} {rc rh : Bool}
    {sN sC sH sD : Nat} {src : PeRedSrcPort} {srcReg : MemRegion}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hsH : sH = (peReduceAxes inDims.c inDims.h rc rh).sH)
    (hsD : sD = (peReduceAxes inDims.c inDims.h rc rh).sD)
    (hSrcBase : src.base = srcReg.port.base)
    (hSrcN : sN = 1 ∨ src.nStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axN)
    (hSrcC : sC = 1 ∨ src.cStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axC)
    (hSrcH : sH = 1 ∨ src.hStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axH)
    (hSrcD : sD = 1 ∨ src.dStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axD) :
    ∀ n < sN, ∀ c < sC, ∀ h < sH, ∀ d < sD, ∀ x < inDims.w,
      let (lC, lH) := peRedHwToIn inDims.c inDims.h rc rh n c h d
      lC < inDims.c ∧ lH < inDims.h ∧ src.offset n c h d x = srcReg.port.offset lC lH x := by
  intro n hn c hc h hh d hd x _
  have hPortOff : ∀ lC lH, srcReg.port.offset lC lH x =
      srcReg.port.base + lC * srcReg.port.chanStride + lH * srcReg.port.rowStride + 2 * x := by
    intro lC lH; unfold MemPort.offset; cases srcReg.port.layout <;> dsimp only <;> omega
  rw [hsN] at hn hSrcN; rw [hsC] at hc hSrcC; rw [hsH] at hh hSrcH; rw [hsD] at hd hSrcD
  cases rc <;> cases rh <;> simp only [peReduceAxes, peRedHwToIn, PeRedSrcPort.offset, peRedAxisStride] at hn hc hh hd hSrcN hSrcC hSrcH hSrcD ⊢
  · by_cases hc1 : inDims.c = 1
    · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hn hc hh hd hSrcC ⊢
      have hn0 : n = 0 := by omega
      have hh0 : h = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hn0 hh0 hd0
      refine ⟨by omega, hc, ?_⟩
      rw [hPortOff, hSrcBase]
      rcases hSrcC with h1 | hEq
      · have hc0 : c = 0 := by omega
        subst hc0; simp
      · rw [hEq]; simp
    · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hn hc hh hd hSrcN hSrcC ⊢
      have hh0 : h = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hh0 hd0
      refine ⟨hc, hn, ?_⟩
      rw [hPortOff, hSrcBase]
      have hCEq : src.cStride = srcReg.port.chanStride := by
        rcases hSrcC with h1 | hEq
        · exact absurd h1 hc1
        · exact hEq
      rw [hCEq]
      rcases hSrcN with h1 | hEq
      · have hn0 : n = 0 := by omega
        subst hn0; simp
      · rw [hEq]; omega
  · have hn0 : n = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hn0 hd0
    refine ⟨hc, hh, ?_⟩
    rw [hPortOff, hSrcBase]
    have h1 : c * src.cStride = c * srcReg.port.chanStride := by
      rcases hSrcC with h1 | hEq
      · have hc0 : c = 0 := by omega
        subst hc0; simp
      · rw [hEq]
    have h2 : h * src.hStride = h * srcReg.port.rowStride := by
      rcases hSrcH with h1 | hEq
      · have hh0 : h = 0 := by omega
        subst hh0; simp
      · rw [hEq]
    rw [h1, h2]; simp
  · have hn0 : n = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hn0 hd0
    refine ⟨hh, hc, ?_⟩
    rw [hPortOff, hSrcBase]
    have h1 : c * src.cStride = c * srcReg.port.rowStride := by
      rcases hSrcC with h1 | hEq
      · have hc0 : c = 0 := by omega
        subst hc0; simp
      · rw [hEq]
    have h2 : h * src.hStride = h * srcReg.port.chanStride := by
      rcases hSrcH with h1 | hEq
      · have hh0 : h = 0 := by omega
        subst hh0; simp
      · rw [hEq]
    rw [h1, h2]; omega
  · by_cases hgt : inDims.c > inDims.h
    · simp only [hgt, ↓reduceIte] at hn hc hh hd hSrcH hSrcD ⊢
      have hn0 : n = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hn0 hc0
      refine ⟨hh, hd, ?_⟩
      rw [hPortOff, hSrcBase]
      have h1 : h * src.hStride = h * srcReg.port.chanStride := by
        rcases hSrcH with h1 | hEq
        · have hh0 : h = 0 := by omega
          subst hh0; simp
        · rw [hEq]
      have h2 : d * src.dStride = d * srcReg.port.rowStride := by
        rcases hSrcD with h1 | hEq
        · have hd0 : d = 0 := by omega
          subst hd0; simp
        · rw [hEq]
      rw [h1, h2]; simp
    · simp only [hgt, ↓reduceIte] at hn hc hh hd hSrcH hSrcD ⊢
      have hn0 : n = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hn0 hc0
      refine ⟨hd, hh, ?_⟩
      rw [hPortOff, hSrcBase]
      have h1 : h * src.hStride = h * srcReg.port.rowStride := by
        rcases hSrcH with h1 | hEq
        · have hh0 : h = 0 := by omega
          subst hh0; simp
        · rw [hEq]
      have h2 : d * src.dStride = d * srcReg.port.chanStride := by
        rcases hSrcD with h1 | hEq
        · have hd0 : d = 0 := by omega
          subst hd0; simp
        · rw [hEq]
      rw [h1, h2]; omega

private theorem peRed_outMap {inDims outDims : TensorDims} {rc rh : Bool}
    {sN sC sH sD : Nat} {dst : PeRedDstPort} {dstReg : MemRegion}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hOutC : outDims.c = (peReduceAxes inDims.c inDims.h rc rh).outC)
    (hOutH : outDims.h = (peReduceAxes inDims.c inDims.h rc rh).outH)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hDstL2P : dst.isL2 = true →
      dst.target = .l2 ∧
      (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0))
    (hDstRegL2 : dst.isL2 = true →
      dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } })
    (hDstRegDma : dst.isL2 = false →
      (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
      (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) :
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let (n, c) := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
      n < sN ∧ c < sC ∧ dstReg.port.offset ch.val r.val col.val = dst.offset n c ∧
      (∀ h < sH, ∀ d < sD,
        peRedHwToIn inDims.c inDims.h rc rh n c h d =
          match rc, rh with
          | false, false => (ch.val, r.val)
          | false, true => (ch.val, h)
          | true, false => (h, r.val)
          | true, true => if inDims.c > inDims.h then (h, d) else (d, h)) := by
  intro ch r col
  have hcol0 : col.val = 0 := by have := col.isLt; omega
  have hchLt : ch.val < (peReduceAxes inDims.c inDims.h rc rh).outC := hOutC ▸ ch.isLt
  have hrLt : r.val < (peReduceAxes inDims.c inDims.h rc rh).outH := hOutH ▸ r.isLt
  have hOffEq : dstReg.port.offset ch.val r.val col.val =
      dst.offset (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).1
        (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).2 := by
    cases hli : dst.isL2
    · rw [(hDstRegDma hli).2.2]
      have ⟨hCStr, hNStr, _⟩ := hDstRegDma hli
      simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero,
        hSurfRow1, hSurfPlane1]
      rw [hsC] at hCStr; rw [hsN] at hNStr
      cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes, peRedOutDmaStride,
        hSurfRow1, hSurfPlane1] at hchLt hrLt hCStr hNStr ⊢
      · by_cases hc1 : inDims.c = 1
        · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt hrLt hCStr ⊢
          have hch0 : ch.val = 0 := by omega
          rw [hch0]; simp only [Nat.zero_mul, Nat.add_zero]
          rcases hCStr with hh1 | hEq
          · have hr0 : r.val = 0 := by omega
            rw [hr0]; simp
          · rw [hEq]
        · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hchLt hrLt hCStr hNStr ⊢
          have hCEq : dst.cStride = outDims.h * 64 := by
            rcases hCStr with h | h
            · exact absurd h hc1
            · exact h
          rw [hCEq]
          rcases hNStr with hh1 | hEq
          · have hr0 : r.val = 0 := by omega
            rw [hr0]; simp
          · rw [hEq]; omega
      · have hr0 : r.val = 0 := by omega
        rw [hr0]; simp only [Nat.zero_mul, Nat.add_zero]
        rcases hCStr with hc1 | hEq
        · have hch0 : ch.val = 0 := by omega
          rw [hch0]; simp
        · rw [hEq]
      · have hch0 : ch.val = 0 := by omega
        rw [hch0]; simp only [Nat.zero_mul, Nat.add_zero]
        rcases hCStr with hh1 | hEq
        · have hr0 : r.val = 0 := by omega
          rw [hr0]; simp
        · rw [hEq]
      · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte] at hchLt hrLt
        · have hch0 : ch.val = 0 := by omega
          have hr0 : r.val = 0 := by omega
          rw [hch0, hr0]; simp
        · have hch0 : ch.val = 0 := by omega
          have hr0 : r.val = 0 := by omega
          rw [hch0, hr0]; simp
    · rw [hDstRegL2 hli]
      have ⟨_, hC1, _, hN1, _⟩ := hDstL2P hli
      simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero]
      cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes] at hchLt hrLt hsN hsC hOutC ⊢
      · by_cases hc1 : inDims.c = 1
        · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt hrLt hsN hsC hOutC ⊢
          have hch0 : ch.val = 0 := by omega
          rw [hch0, show outDims.c * 16 = 16 by rw [hOutC]]
          simp only [Nat.zero_mul, Nat.add_zero]
          by_cases hh1 : inDims.h > 1
          · rw [hC1 (by omega)]
          · have hr0 : r.val = 0 := by omega
            rw [hr0]; simp
        · simp only [show (inDims.c == 1) = false by simp [hc1], Bool.false_eq_true, ↓reduceIte] at hchLt hrLt hsN hsC hOutC ⊢
          rw [hC1 (by omega), show outDims.c * 16 = inDims.c * 16 by rw [hOutC]]
          by_cases hh1 : inDims.h > 1
          · rw [hN1 (by omega), hsC]; omega
          · have hr0 : r.val = 0 := by omega
            rw [hr0]; simp
      · have hr0 : r.val = 0 := by omega
        rw [hr0]; simp only [Nat.zero_mul, Nat.add_zero]
        by_cases hc1 : inDims.c > 1
        · rw [hC1 (by omega)]
        · have hch0 : ch.val = 0 := by omega
          rw [hch0]; simp
      · have hch0 : ch.val = 0 := by omega
        rw [hch0, show outDims.c * 16 = 16 by rw [hOutC]]
        simp only [Nat.zero_mul, Nat.add_zero]
        by_cases hh1 : inDims.h > 1
        · rw [hC1 (by omega)]
        · have hr0 : r.val = 0 := by omega
          rw [hr0]; simp
      · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte] at hchLt hrLt
        · have hch0 : ch.val = 0 := by omega
          have hr0 : r.val = 0 := by omega
          rw [hch0, hr0]; simp
        · have hch0 : ch.val = 0 := by omega
          have hr0 : r.val = 0 := by omega
          rw [hch0, hr0]; simp
  refine ⟨?_, ?_, hOffEq, ?_⟩
  · rw [hsN]; cases rc <;> cases rh <;> simp only [peReduceAxes] at hchLt hrLt ⊢
    · by_cases hc1 : inDims.c = 1 <;> simp [hc1] at hrLt ⊢ <;> omega
    · simp
    · simp
    · by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
  · rw [hsC]; cases rc <;> cases rh <;> simp only [peReduceAxes] at hchLt hrLt ⊢
    · by_cases hc1 : inDims.c = 1 <;> simp [hc1] at hchLt hrLt ⊢ <;> omega
    · exact hchLt
    · exact hrLt
    · by_cases hgt : inDims.c > inDims.h <;> simp [hgt]
  · intro h _ d _
    cases rc <;> cases rh <;> simp only [peRedHwToIn, peReduceAxes] at hchLt hrLt ⊢
    by_cases hc1 : inDims.c = 1
    · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt ⊢
      have hch0 : ch.val = 0 := by omega
      rw [hch0]
    · simp [show (inDims.c == 1) = false by simp [hc1]]

private theorem peRed_writeStep
    {out0 : ValidatedSurface} {outDims : TensorDims} {sN sC : Nat}
    {dst : PeRedDstPort} {dstReg : MemRegion} {st : ProgState}
    {valFn : Nat → Nat → Option UInt16} {outT : Tensor UInt16 outDims}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64)
    (hExtEq : dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w)
    (hDstTgtEq : dstReg.target = dst.target)
    (hDstRegDma : dst.isL2 = false →
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } })
    (hDstL2Tgt : dst.isL2 = true → dst.target = .l2)
    (hDstDmaNoIn : dst.isL2 = false → ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hDstL2Small : dst.isL2 = true → (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0))
    (hDstDmaSmall : dst.isL2 = false →
      (sC > 1 → 64 ≤ dst.cStride) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → 64 ≤ dst.nStride) ∧ (sN ≤ 1 → dst.nStride = 0))
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hReadSame : ∀ (buf : Surface UInt16) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col))
    (hPresDisj : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) :
    ∃ st', st.writePeRedBuf dst sN sC valFn = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  rcases hOuts with ⟨y0, hy0⟩
  cases ht : dst.target with
  | inputSurf a sp =>
    cases hli : dst.isL2
    · exact absurd ht (hDstDmaNoIn hli a sp)
    · exact absurd ((hDstL2Tgt hli).symm.trans ht) (by simp)
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    have hIsL2F : dst.isL2 = false := by
      cases hli : dst.isL2
      · rfl
      · exact absurd ((hDstL2Tgt hli).symm.trans ht) (by simp)
    let y' := writePeRedDstRegion y0 dst sN sC (dst.extent sN sC) valFn
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    have hTgtEq : dstReg.target = .outputSurf out0.sect.addr sp := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht, hy0]; simp [st', y'], ⟨y', rfl⟩,
      ⟨y', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd hTgtEq (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRow => by
        rw [hy0] at hy1
        have hy1' : y0 = y1 := by simpa using hy1
        have hy2' : y' = y2 := by simpa [st'] using hy2
        rw [← hy1', ← hy2']
        have hRegEq := hDstRegDma hIsL2F
        rw [hRegEq, hSurfRow1, hSurfPlane1, hOutW] at hRow
        have hExtVal : (MemPort.mk .chw dst.base (outDims.h * 64) 64).extent outDims.c outDims.h 1 = outDims.c * outDims.h * 64 := by
          unfold MemPort.extent; exact hChwExt
        rw [hExtVal] at hRow
        have hDisjB := peRed_outChw_disjoint_of_inWrittenRow_false hRow
        have hExt2 : dst.extent sN sC = outDims.c * outDims.h * 64 := by
          rw [hExtEq, hRegEq, hSurfRow1, hSurfPlane1, hOutW]; exact hExtVal
        rw [← hExt2] at hDisjB
        exact read_writePeRedDstRegion_disjoint y0 hsN hsC hDstL2Small hDstDmaSmall hbEv hDisjB valFn⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | outputSurf a2 sp2 =>
      simp only [ProgState.readBuf, hlt, hy0] at hRead
      by_cases ha : out0.sect.addr == a2
      · have haEq : a2 = out0.sect.addr := (beq_iff_eq.mp ha).symm; subst haEq
        simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [hTgtEq, hlt, targetsAlias, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨y', by simp [ProgState.readBuf, hlt, st'], hPresDisj y0 liveReg liveD liveT hLiveV hDisj hMatch⟩
      · simp [ha] at hRead
  | l2 =>
    let l2' := writePeRedDstRegion st.l2 dst sN sC (dst.extent sN sC) valFn
    let st' : ProgState := { st with l2 := l2' }
    have hTgtEq : dstReg.target = .l2 := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨l2', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame st.l2⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        have : y1 = y2 := by have hEq := hy1.symm.trans hy2; simpa using hEq
        subst this; rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | l2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [hTgtEq, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨l2', by simp [ProgState.readBuf, hlt, st'], hPresDisj st.l2 liveReg liveD liveT hLiveV hDisj hMatch⟩
  | scratch sz =>
    let sc' := writePeRedDstRegion st.scratch dst sN sC (dst.extent sN sC) valFn
    let st' : ProgState := { st with scratch := sc' }
    have hTgtEq : dstReg.target = .scratch sz := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨sc', by simp [ProgState.readBuf, hTgtEq, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        have : y1 = y2 := by have hEq := hy1.symm.trans hy2; simpa using hEq
        subst this; rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | l2 =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | scratch _ =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [hTgtEq, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨sc', by simp [ProgState.readBuf, hlt, st'], hPresDisj st.scratch liveReg liveD liveT hLiveV hDisj hMatch⟩

theorem validateDagPeReduce_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {rc rh : Bool} {kind : PeReduceKind}
    {srcReg dstReg : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagPeReduce info out0 taskId ws inDims outDims rc rh kind srcReg =
      .ok (dstReg, stages)) :
    let outT := peReduceEvalTensor inDims outDims rc rh kind t
    RegionValid dstReg outDims ∧
    ∃ st', Machine.stepPeReduce info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagPeReduce at hVal
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨sN, sC, sH, sD, w⟩, hDims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hDimsEq, hVal⟩ := except_bind_ok_dag hVal
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨⟨⟨hsN, hsC⟩, hsH⟩, hsD⟩, hwEq⟩, hOutC⟩, hOutH⟩, hOutW⟩
  subst hwEq
  obtain ⟨tgtCfg, hTgtReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hTgt0, hVal⟩ := except_bind_ok_dag hVal; have hTgt0 := beq_iff_eq.mp (guardOk_ok_dag hTgt0)
  obtain ⟨peComW, hPeComReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨mode, hModeDec, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hModeEq, hVal⟩ := except_bind_ok_dag hVal; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨peK, hPeTile, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrc2, hVal⟩ := except_bind_ok_dag hVal
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec, hValK⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hKindEq, hValS⟩ := except_bind_ok_dag hValK
  have hKindEq : dKind = kind := peReduceKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal⟩ := except_bind_ok_dag hValS
  obtain ⟨_, hSrcMatch, hVal⟩ := except_bind_ok_dag hVal; have hSrcMatch := guardOk_ok_dag hSrcMatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcMatch
  rcases hSrcMatch with ⟨⟨⟨⟨⟨⟨hSrcTgt, hSrcBase⟩, _⟩, hSrcN⟩, hSrcC⟩, hSrcH⟩, hSrcD⟩
  have hSrcTgtEq : src.target = srcReg.target := memTarget_eq_of_beq hSrcTgt
  obtain ⟨dst, hDecDst, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOutMatch, hVal⟩ := except_bind_ok_dag hVal; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨dstReg0, hDstRegMake, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOvlGuard, hVal⟩ := except_bind_ok_dag hVal; have hOvlGuard := guardOk_ok_dag hOvlGuard
  obtain ⟨srcStage?, hDecSrcSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨dstStage?, hDecDstSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
  rcases hPure with ⟨hDstRegEq, rfl⟩
  subst dstReg0
  have hDstProps := decodePeRedDstPort_props hDecDst
  obtain ⟨hBase64, hDstL2P, hDstDmaP⟩ := hDstProps
  have hDstRegInfo :
      dstReg.target = dst.target ∧ dstReg.port.base = dst.base ∧
      (dst.isL2 = true → dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } }) ∧
      (dst.isL2 = false →
        (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
        (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
        dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) := by
    unfold validatePeRedDstReg at hDstRegMake
    cases hli : dst.isL2 with
    | false =>
      simp only [hli, Bool.false_eq_true, ↓reduceIte] at hDstRegMake
      obtain ⟨_, hStrG, hPureD⟩ := except_bind_ok_dag hDstRegMake
      have hStrG := guardOk_ok_dag hStrG
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStrG
      simp only [pure, Except.pure, Except.ok.injEq] at hPureD; subst hPureD
      exact ⟨rfl, rfl, (fun hc => by cases hc), fun _ => ⟨hStrG.1, hStrG.2, rfl⟩⟩
    | true =>
      simp only [hli, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDstRegMake; subst hDstRegMake
      exact ⟨(hDstL2P hli).1.symm, rfl, (fun _ => rfl), fun hc => by cases hc⟩
  have hNoSameOvl : memTargetsAlias src.target dst.target = true →
      dst.base + dst.extent sN sC ≤ src.base ∨ src.base + src.extent sN sC sH sD inDims.w ≤ dst.base := by
    intro hAl
    simp only [hAl, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hOvlGuard
    exact hOvlGuard
  -- Dimensions and canonical 3D region validity
  have hsPos : 0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD := by
    rw [hsN, hsC, hsH, hsD]; unfold peReduceAxes
    cases rc <;> cases rh <;> dsimp only
    · by_cases hc1 : inDims.c = 1 <;> simp [hc1] <;> omega
    · omega
    · omega
    · by_cases hgt : inDims.c > inDims.h <;> simp [hgt] <;> omega
  have hSurfRow1 : surfRow outDims = 64 := by unfold surfRow; rw [hOutW]; decide
  have hSurfPlane1 : surfPlane outDims = outDims.h * 64 := by unfold surfPlane; rw [hSurfRow1]
  have hDstV : RegionValid dstReg outDims := by
    refine ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ?_⟩
    cases hli : dst.isL2
    · rw [(hDstRegInfo.2.2.2 hli).2.2]
      unfold memPortStridesOk; dsimp only
      rw [hSurfRow1, hSurfPlane1, hOutW]
      exact ⟨hBase64, by omega, by omega, by omega, Nat.le_refl _⟩
    · rw [hDstRegInfo.2.2.1 hli]
      unfold memPortStridesOk; dsimp only
      rw [hOutW]
      exact ⟨hBase64, by omega, by omega, by omega, Nat.le_refl _⟩
  have hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64 := by
    have hSum : (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64) + 64 = outDims.c * outDims.h * 64 := by
      cases hc : outDims.c with
      | zero => have := hOutPos.1; omega
      | succ c' =>
        cases hh : outDims.h with
        | zero => have := hOutPos.2.1; omega
        | succ h' =>
          simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add]; omega
    have hGe : 2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64) ≤ outDims.c * outDims.h * 64 := by omega
    have hDvd : (outDims.c * outDims.h * 64) % 64 = 0 := by omega
    have hLe := alignUp64_le_of_le_dvd hGe hDvd
    have hGe2 := alignUp64_ge (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64))
    have hDvd2 := alignUp64_dvd (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64))
    omega
  have hExtEq : dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w :=
    peRed_dstExtent_eq hInPos hsN hsC hOutC hOutH hOutW hSurfRow1 hSurfPlane1 hChwExt
      hDstRegInfo.2.2.1 hDstRegInfo.2.2.2
  -- Source element agreement across all 5 cases of `peReduceAxes`
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by rw [hSrcTgtEq]; exact hReadSrc0
  have hSrcOffset :=
    peRed_srcOffset_match hInPos hsN hsC hsH hsD hSrcBase hSrcN hSrcC hSrcH hSrcD
  have hAllRead : (List.range sN).all (fun n => (List.range sC).all fun c =>
      (List.range sH).all fun h => (List.range sD).all fun d =>
      (List.range inDims.w).all fun x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro n hn c hc h hh d hd x hx
    have ⟨hlC, hlH, hOff⟩ := hSrcOffset n hn c hc h hh d hd x hx
    rw [hOff, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩]; rfl
  -- Output coordinate bijection between 3D `dstReg` and 2D `dst`
  have hOutMap :=
    peRed_outMap (sH := sH) (sD := sD) hInPos hsN hsC hOutC hOutH hOutW hSurfRow1 hSurfPlane1
      hDstL2P hDstRegInfo.2.2.1 hDstRegInfo.2.2.2
  -- Write step (`writePeRedBuf`)
  let valFn (n c : Nat) : Option UInt16 :=
    let readIn (h d x : Nat) : UInt16 := (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000
    some (evalPeReduceCell sH sD inDims.w kind readIn)
  have hValMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let (n, c) := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
      valFn n c = some (outT ch r col) := by
    intro ch r col
    have ⟨hn, hc, _, hCoordEq⟩ := hOutMap ch r col
    let nc := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
    dsimp only [valFn, outT, peReduceEvalTensor]
    rw [hsH, hsD]
    apply congrArg some
    apply evalPeReduceCell_congr
    intro h hh d hd x hx
    have ⟨hlC, hlH, hOff⟩ := hSrcOffset nc.1 hn nc.2 hc h (hsH ▸ hh) d (hsD ▸ hd) x hx
    rw [hOff, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩, Option.getD_some]
    have hCEq := hCoordEq h (hsH ▸ hh) d (hsD ▸ hd)
    have hL1 := congrArg Prod.fst hCEq
    have hL2 := congrArg Prod.snd hCEq
    cases rc <;> cases rh <;> dsimp only [nc, peRedOutToHW] at hL1 hL2 hlC hlH ⊢
    · have hcIn : ch.val < inDims.c := hL1 ▸ hlC
      have hhIn : r.val < inDims.h := hL2 ▸ hlH
      rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
      congr 1 <;> (apply Fin.ext; first | exact hL1 | exact hL2 | rfl)
    · have hcIn : ch.val < inDims.c := hL1 ▸ hlC
      have hhIn : h < inDims.h := hL2 ▸ hlH
      rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
    · have hcIn : h < inDims.c := hL1 ▸ hlC
      have hhIn : r.val < inDims.h := hL2 ▸ hlH
      rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
    · by_cases hgt : inDims.c > inDims.h
      · simp only [hgt, ↓reduceIte] at hL1 hL2 ⊢
        have hcIn : h < inDims.c := hL1 ▸ hlC
        have hhIn : d < inDims.h := hL2 ▸ hlH
        rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
      · simp only [hgt, ↓reduceIte] at hL1 hL2 ⊢
        have hcIn : d < inDims.c := hL1 ▸ hlC
        have hhIn : h < inDims.h := hL2 ▸ hlH
        rw [dite_eq_left_of_eq_true (eq_true ⟨hcIn, hhIn, hx⟩)]
  have hDstDmaSmall : dst.isL2 = false →
      (sC > 1 → 64 ≤ dst.cStride) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → 64 ≤ dst.nStride) ∧ (sN ≤ 1 → dst.nStride = 0) :=
    fun h => let p := hDstDmaP h; ⟨fun hc => (p.2.2.1 hc).1, p.2.2.2.1, fun hn => (p.2.2.2.2.1 hn).1, p.2.2.2.2.2.1⟩
  have hDstDmaFull : dst.isL2 = false →
      (sC > 1 → 64 ≤ dst.cStride) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → 64 ≤ dst.nStride) ∧ (sN ≤ 1 → dst.nStride = 0) ∧
      (sC > 1 → sN > 1 → dst.cStride ≥ sN * dst.nStride ∨ dst.nStride ≥ sC * dst.cStride) :=
    fun h => let p := hDstDmaP h; ⟨fun hc => (p.2.2.1 hc).1, p.2.2.2.1, fun hn => (p.2.2.2.2.1 hn).1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  have hDstL2Small : dst.isL2 = true → (sC > 1 → dst.cStride = 16) ∧ (sC ≤ 1 → dst.cStride = 0) ∧
      (sN > 1 → dst.nStride = sC * 16) ∧ (sN ≤ 1 → dst.nStride = 0) :=
    fun h => (hDstL2P h).2
  have hReadSame : ∀ (buf : Surface UInt16) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := by
    intro buf ch r col
    have ⟨hn, hc, hOff, _⟩ := hOutMap ch r col
    have hEv := memPort_offset_even hDstV.2.2.2 ch.val r.val col.val
    have hBe := memPort_base_ext_even hDstV.2.2.2
    have ⟨_, hLt⟩ := memPort_offset_bounds hDstV.2.2.2 ch.isLt r.isLt col.isLt
    have hIdxLt : dstReg.port.offset ch.val r.val col.val / 2 < max buf.size ((dst.base + dst.extent sN sC) / 2) := by
      rw [hExtEq, ← hDstRegInfo.2.1]; omega
    have hMul : 2 * (dstReg.port.offset ch.val r.val col.val / 2) = dstReg.port.offset ch.val r.val col.val := by omega
    rw [Array.getD_eq_getD_getElem?]
    unfold writePeRedDstRegion
    rw [Array.getElem?_ofFn]
    rw [dite_eq_left_of_eq_true (eq_true hIdxLt)]
    simp only [Option.getD_some]
    rw [hMul, hOff, peRedDstPort_coordOf_offset hDstL2Small hDstDmaFull hn hc]
    exact hValMatch ch r col
  have hPresDisj : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hRange hM ch r col
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
    have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
        dst.base + dst.extent sN sC ≤ liveReg.port.offset ch.val r.val col.val := by
      rw [hExtEq, ← hDstRegInfo.2.1]; omega
    rw [read_writePeRedDstRegion_disjoint buf hsPos.1 hsPos.2.1 hDstL2Small hDstDmaSmall hbEv hDisjB valFn]
    exact hM ch r col
  have hWriteStep := peRed_writeStep hsPos.1 hsPos.2.1 hOutW hSurfRow1 hSurfPlane1 hChwExt hExtEq
    hDstRegInfo.1 (fun h => (hDstRegInfo.2.2.2 h).2.2) (fun h => (hDstL2P h).1)
    (fun h => (hDstDmaP h).2.1) hDstL2Small hDstDmaSmall hOuts hOutMatch hReadSame hPresDisj
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := hWriteStep
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dstReg.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dstReg.port.base, hi := dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstTgtL2 : dst.target = .l2 := hDstRegInfo.1.symm.trans hL2
    have hDstNone : dstStage? = none := by
      unfold decodePeRedDstStage at hDecDstSt
      simp only [hDstTgtL2, pure, Except.pure, Except.ok.injEq] at hDecDstSt; exact hDecDstSt.symm
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      rw [hDstRegInfo.2.1, ← hExtEq]
      rw [hss] at hL2Ok
      simp only [hDstTgtL2, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
        List.append_nil] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepPeReduce
    have hOvlCond : memTargetsAlias src.target dst.target = true →
        (dst.base + dst.extent sN sC ≤ src.base || src.base + src.extent sN sC sH sD inDims.w ≤ dst.base) = true := by
      intro hAl
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hNoSameOvl hAl
    have hDecDstSt' : (match dst.target with
        | .l2 => pure none
        | _ => do
          let lo := (← Machine.reg ws regResBase "result port L2 staging base").toNat
          some <$> Machine.checkStageRange lo 2048 "result port") = .ok dstStage? := hDecDstSt
    have hL2Ok' :
        checkIntraTaskL2
          ((match src.target with
            | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false : L2Access }]
            | _ => []) ++
           (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
           (match dst.target with
            | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true : L2Access }]
            | _ => []) ++
           (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok () := by
      cases hst : src.target <;> cases hdt : dst.target <;>
        (simp only [hst, hdt] at hL2Ok ⊢; exact hL2Ok)
    have hWb' :
        st.writePeRedBuf dst sN sC (fun n c =>
          some (evalPeReduceCell sH sD inDims.w kind fun h d x =>
            (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000)) = .ok st' := hWb
    have hTail :
        (do
          let l2Accs : List L2Access :=
            (match src.target with
             | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false : L2Access }]
             | _ => []) ++
            (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
            (match dst.target with
             | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true : L2Access }]
             | _ => []) ++
            (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
          checkIntraTaskL2 l2Accs
          let srcBuf ← st.readBuf src.target
          let readOpt (n c h d x : Nat) : Option UInt16 := srcBuf.getD (src.offset n c h d x / 2) none
          if !(List.range sN).all (fun n => (List.range sC).all fun c =>
               (List.range sH).all fun h => (List.range sD).all fun d =>
               (List.range inDims.w).all fun x => (readOpt n c h d x).isSome) then
            .error "input element read by the task holds no value"
          let st1 ← st.writePeRedBuf dst sN sC fun n c =>
            let readIn (h d x : Nat) : UInt16 := (readOpt n c h d x).getD 0x0000
            some (evalPeReduceCell sH sD inDims.w kind readIn)
          pure { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) }) =
        .ok { st' with l2 := poisonRanges st'.l2 stages' } := by
      simp only [bind, Except.bind, pure, Except.pure, hL2Ok', hReadSrc, hAllRead,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWb', stages']
    have hAfterOvl' :
        (do
          let dstStage? ← match dst.target with
            | .l2 => pure none
            | _ =>
              let lo := (← reg ws regResBase "result port L2 staging base").toNat
              some <$> checkStageRange lo 2048 "result port"
          let l2Accs : List L2Access :=
            (match src.target with
             | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false : L2Access }]
             | _ => []) ++
            (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
            (match dst.target with
             | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true : L2Access }]
             | _ => []) ++
            (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
          checkIntraTaskL2 l2Accs
          let srcBuf ← st.readBuf src.target
          let readOpt (n c h d x : Nat) : Option UInt16 := srcBuf.getD (src.offset n c h d x / 2) none
          if !(List.range sN).all (fun n => (List.range sC).all fun c =>
               (List.range sH).all fun h => (List.range sD).all fun d =>
               (List.range inDims.w).all fun x => (readOpt n c h d x).isSome) then
            .error "input element read by the task holds no value"
          let st1 ← st.writePeRedBuf dst sN sC fun n c =>
            let readIn (h d x : Nat) : UInt16 := (readOpt n c h d x).getD 0x0000
            some (evalPeReduceCell sH sD inDims.w kind readIn)
          pure { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) }) =
        .ok { st' with l2 := poisonRanges st'.l2 stages' } := by
      cases hdt : dst.target with
      | l2 =>
        rw [hdt] at hDecDstSt'
        simp only [pure, Except.pure, Except.ok.injEq] at hDecDstSt'; subst hDecDstSt'
        simp only [hdt, bind, Except.bind, pure, Except.pure] at hTail ⊢
        exact hTail
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        rw [hdt] at hDecDstSt'
        obtain ⟨loW, hLo, hR1⟩ := except_bind_ok_dag hDecDstSt'
        simp only [Functor.map, Except.map] at hR1
        cases hChk : checkStageRange loW.toNat 2048 "result port" with
        | error _ => rw [hChk] at hR1; cases hR1
        | ok r =>
          rw [hChk] at hR1; cases hR1
          simp only [hdt, hLo, hChk, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at hTail ⊢
          exact hTail
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hTh, hPeTile, hKindDec,
        hDecSrc, hDecDst, hDecSrcSt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      by_cases hAl : memTargetsAlias src.target dst.target = true
      · simp only [hAl, hOvlCond hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hAfterOvl'
      · simp only [hAl]
        exact hAfterOvl'
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hTh, hPeTile, hv, hKindDec,
        hDecSrc, hDecDst, hDecSrcSt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      by_cases hAl : memTargetsAlias src.target dst.target = true
      · simp only [hAl, hOvlCond hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hAfterOvl'
      · simp only [hAl]
        exact hAfterOvl'
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

theorem validateDagNeChannelReduce_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kind : NeChannelReduceKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeChannelReduce info out0 taskId ws inDims outDims kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun _ r col =>
      evalNeChannelReducePixel inDims.c kind readIn r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeChannelReduce info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro readIn outT
  unfold validateDagNeChannelReduce at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, h, w⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hOutC⟩, hOutH⟩, hOutW⟩
  obtain ⟨tgtCfg, hTgtReg, hVal2a⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hTgtEq, hVal2b⟩ := except_bind_ok_dag hVal2a
  have hTgtEq := beq_iff_eq.mp (guardOk_ok_dag hTgtEq)
  obtain ⟨dwW, hDwReg, hVal3⟩ := except_bind_ok_dag hVal2b
  obtain ⟨chanCount, hChanDec, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hChanEq, hVal5⟩ := except_bind_ok_dag hVal4; have hChanEq := beq_iff_eq.mp (guardOk_ok_dag hChanEq)
  obtain ⟨neComW, hNeComReg, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨nKind, hKindDec, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨wide3x3, hWideDec, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨_, hNcOk, hVal9⟩ := except_bind_ok_dag hVal8
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨neTileW, hNeTileReg, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨ocg, hOcgDec, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨_, hOcg3, hVal12⟩ := except_bind_ok_dag hVal11; have hOcg3 := beq_iff_eq.mp (guardOk_ok_dag hOcg3)
  obtain ⟨th, hTh, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨_, hSrc2, hVal14⟩ := except_bind_ok_dag hVal13
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨dKind, hKindDec2, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hKindEq, hVal16⟩ := except_bind_ok_dag hVal15
  have hKindEq : dKind = kind := neChannelReduceKind_eq_of_beq (guardOk_ok_dag hKindEq)
  subst dKind
  obtain ⟨src, hDecSrc, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hSrcEq, hVal18⟩ := except_bind_ok_dag hVal17; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst', hDecDst, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨_, hOutMatch, hVal20⟩ := except_bind_ok_dag hVal19; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨srcStage?, hDecSrcSt, hVal22⟩ := except_bind_ok_dag hVal21
  obtain ⟨dstStage?, hDecDstSt, hVal23⟩ := except_bind_ok_dag hVal22
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal23
  cases hPure
  have hOutEq : outDims = { c := 1, h := inDims.h, w := inDims.w } := by
    cases outDims; simp only [TensorDims.mk.injEq] at hOutC hOutH hOutW ⊢; exact ⟨hOutC, hOutH, hOutW⟩
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, by rw [hOutC, hOutH, hOutW]; exact hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < inDims.h) (x : Nat) (hx : x < inDims.w),
      srcBuf.getD (src.port.offset ch y x / 2) none = some (t ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := inDims) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
  have hAllRead : Machine.allCoords inDims.c inDims.h inDims.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (evalNeChannelReducePixel inDims.c kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
        oy.val ox.val) = some (outT ch oy ox) := by
    intro ch oy ox
    congr 1
    apply evalNeChannelReducePixel_congr
    intro c hc
    have hyIn : oy.val < inDims.h := hOutH ▸ oy.isLt
    have hxIn : ox.val < inDims.w := hOutW ▸ ox.isLt
    rw [hSrcElem c hc oy.val hyIn ox.val hxIn]
    simp [readIn, hc, hyIn, hxIn]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun _ oy ox => some (evalNeChannelReducePixel inDims.c kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) oy ox))
    hPixelEq
  have hWb' : st.writeBuf dst.target dst.port 1 inDims.h inDims.w
      (fun _ oy ox => some (evalNeChannelReducePixel inDims.c kind
        (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) oy ox)) = .ok st' := by
    rw [← hOutC, ← hOutH, ← hOutW]; exact hWb
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c inDims.h inDims.w dst 1 inDims.h inDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c inDims.h inDims.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst 1 inDims.h inDims.w true).toList := by
        simp [poolL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      rw [hOutC, hOutH, hOutW]
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent 1 inDims.h inDims.w)) true ∈
          (l2AccessOfRegion dst 1 inDims.h inDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNeChannelReduce
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTgtReg, hTgtEq, hDwReg, hChanDec, hChanEq, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb', stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTgtReg, hTgtEq, hDwReg, hChanDec, hChanEq, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg3, hTh, hv, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb', stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj


end Vane.Proofs.V2
