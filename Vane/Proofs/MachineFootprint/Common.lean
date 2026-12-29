module

public import Vane.Proofs.MachineFootprint.Common.Core
public import Vane.Proofs.MachineFootprint.Common.PeReduce
public import Vane.Proofs.MachineFootprint.Common.ViewMatmul
public import Vane.Spec.MachineMicroOp
import Vane.Proofs.ProofHelpers
import Vane.Proofs.MachinePortHelpers.NeMatmul
import Vane.Proofs.MachinePortHelpers.NeView
import Vane.Proofs.MachinePortHelpers.Ports

public section

/-! # MachineFootprint Common Infrastructure

Low-level `MemPort`, `writeRegion`, `poisonRange`, `allCoords`, `ProgState` lemmas (in `Vane.Proofs.MachineFootprint.Common.{Core,PeReduce,ViewMatmul}`, re-exported here), decoder invariants, `DecodedTaskOpWf`, and `TaskOpWithinFootprint` shared across `MachineFootprint` submodules. -/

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
open Vane.Proofs.MachinePortHelpers

private theorem ite_true_eq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) : (if p then a else b) = a := by simp only [h, ↓reduceIte]
private theorem ite_false_eq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp only [h, ↓reduceIte]

-- ============================================================================
-- 2. `DecodedTaskOpWf` & Sequential Refinement (`stepTask` ↔ `[s1, s2, c, r]`)
-- ============================================================================

/-- Static well-formedness invariants guaranteed by `decodeTaskOp`. -/
@[expose] def DecodedTaskOpWf : DecodedTaskOp → Prop
  | .oneSrc c h w src dst srcStage? dstStage? _ =>
    0 < c ∧ 0 < h ∧ 0 < w ∧
    mfPortStridesOk src.port c h w ∧ mfPortStridesOk dst.port c h w ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (src.target ≠ .l2 → srcStage?.isSome = true) ∧
    (dst.target ≠ .l2 → dstStage?.isSome = true) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?) = .ok ()
  | .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? _ =>
    0 < c ∧ 0 < h ∧ 0 < w ∧
    (c1 = 1 ∨ c1 = c) ∧ (h1 = 1 ∨ h1 = h) ∧ (w1 = 1 ∨ w1 = w) ∧
    (c2 = 1 ∨ c2 = c) ∧ (h2 = 1 ∨ h2 = h) ∧ (w2 = 1 ∨ w2 = w) ∧
    mfPortStridesOk src1.port c1 h1 w1 ∧ mfPortStridesOk src2.port c2 h2 w2 ∧
    mfPortStridesOk dst.port c h w ∧
    (src1.target = .l2 → src1Stage? = none) ∧
    (src2.target = .l2 → src2Stage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, src1Stage? = some r → r.lo < r.hi) ∧
    (∀ r, src2Stage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src1.target ≠ .outputSurf a s) ∧
    (∀ a s, src2.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (twoSrcL2Accesses src1 c1 h1 w1 src2 c2 h2 w2 dst c h w src1Stage? src2Stage? dstStage?) = .ok ()
  | .neConv cin hin win cout hout wout _ _ _ _ _ _ isDw _ src dst srcStage? dstStage? _ _ =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧
    (isDw = true → cin = cout) ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .pePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .nePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .peReduce sN sC sH sD w _ src dst srcStage? dstStage? =>
    0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD ∧ 0 < w ∧
    peRedSrcStridesOk src sN sC sH sD w ∧ peRedDstStridesOk dst sN sC ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (
      (match src.target with
       | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
       | _ => []) ++
      (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
      (match dst.target with
       | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
       | _ => []) ++
      (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok ()
  | .neChannelReduce cin h w _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < h ∧ 0 < w ∧
    mfPortStridesOk src.port cin h w ∧ mfPortStridesOk dst.port 1 h w ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?) = .ok ()
  | .neView batchN c h w transposeCW src dst srcStage? dstStage? =>
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    0 < batchN ∧ 0 < c ∧ 0 < h ∧ 0 < w ∧
    neViewSrcStridesOk src batchN c h w ∧ neViewDstStridesOk dst batchN outC h outW ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?) = .ok ()
  | .neMatmul b m k n _ kern src dst srcStage? dstStage? =>
    0 < b ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    neMatmulKernStridesOk kern b m k ∧ neMatmulSrcStridesOk src b k n ∧ neMatmulDstStridesOk dst b m n ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, kern.target ≠ .outputSurf a s) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (neMatmulL2Accesses src dst b m k n srcStage? dstStage?) = .ok ()

theorem checkIntraTaskL2_pairs {l : List L2Access}
    (hOk : checkIntraTaskL2 l = .ok ()) :
    ∀ {l1 l2 : List L2Access} {a b : L2Access},
      l = l1 ++ a :: l2 → b ∈ l2 → (a.isWrite = true ∨ b.isWrite = true) →
      a.range.disjoint b.range = true :=
  MachinePortHelpers.checkIntraTaskL2_pairs hOk

private theorem ex_dma_bar_pair {α : Type} {oLo oHi : Option DecodedWrite}
    {eLo eHi eSlot eMis : String} {k : DecodedWrite → DecodedWrite → UInt8 → Except String α} {r : α}
    (h : (match oLo with
          | some wLo => match oHi with
            | some wHi => match wLo.barSlot with
              | some slot =>
                if (wHi.barSlot != some slot) = true then
                  (Except.error eMis : Except String Unit) >>= fun _ => k wLo wHi slot
                else k wLo wHi slot
              | _ => Except.error eSlot
            | _ => Except.error eHi
          | _ => Except.error eLo) = .ok r) :
    ∃ wLo wHi slot, k wLo wHi slot = .ok r := by
  cases oLo with
  | none => cases h
  | some wLo => cases oHi with
    | none => cases h
    | some wHi =>
      dsimp only at h
      cases hSl : wLo.barSlot with
      | none => rw [hSl] at h; cases h
      | some slot => rw [hSl] at h; exact ⟨wLo, wHi, slot, (ex_ite_err h).2⟩

private theorem ex_bind_skip_2 {α1 α2 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {k : α1 → α2 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => k x1 x2) = .ok v)
    (hk : ∀ x1 x2, k x1 x2 = .ok v → P) : P :=
  (ProofHelpers.except_bind_ok h).elim fun x1 h1 => (ProofHelpers.except_bind_ok h1.2).elim fun x2 h2 => hk x1 x2 h2.2

private theorem ex_bind_skip_5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 =>
          m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 => k x1 x2 x3 x4 x5) = .ok v)
    (hk : ∀ x1 x2 x3 x4 x5, k x1 x2 x3 x4 x5 = .ok v → P) : P :=
  ex_bind_skip_2 h fun x1 x2 h => ex_bind_skip_2 h fun x3 x4 h =>
    (ProofHelpers.except_bind_ok h).elim fun x5 h5 => hk x1 x2 x3 x4 x5 h5.2

private theorem ex_bind_skip_6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {k : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 =>
          m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 =>
          m6 x1 x2 x3 x4 x5 >>= fun x6 => k x1 x2 x3 x4 x5 x6) = .ok v)
    (hk : ∀ x1 x2 x3 x4 x5 x6, k x1 x2 x3 x4 x5 x6 = .ok v → P) : P :=
  ex_bind_skip_5 h fun x1 x2 x3 x4 x5 h =>
    (ProofHelpers.except_bind_ok h).elim fun x6 h6 => hk x1 x2 x3 x4 x5 x6 h6.2

private theorem ex_ite_skip {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {v : α} {P : Prop}
    (h : (if c = true then Except.error msg >>= k else k ()) = .ok v) (hk : c = false → k () = .ok v → P) : P := by
  cases hc : c with | true => rw [hc] at h; cases h | false => rw [hc] at h; exact hk hc h

private theorem ite_bool_eq_or {α : Type} (b : Bool) (x y : α) :
    (if b = true then x else y) = x ∨ (if b = true then x else y) = y := by
  cases b; exact Or.inr rfl; exact Or.inl rfl

theorem decodeDims_pos {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) : 0 < c ∧ 0 < h ∧ 0 < w := by
  unfold decodeDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ?_
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact hOk
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.2, Nat.pos_of_ne_zero hnz.1.2, Nat.pos_of_ne_zero hnz.1.1⟩

theorem decodeNeConvDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
    (hOk : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout :=
  MachinePortHelpers.decodeNeConvDims_pos hOk

theorem decodePePoolDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
    (hOk : decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin := by
  unfold decodePePoolDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun hEq hOk => ?_
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (cin, hin, win, cout, hout, wout) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact hOk
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hnz hEq
  exact ⟨Nat.pos_of_ne_zero hnz.1.1.1.2, Nat.pos_of_ne_zero hnz.1.1.1.1.2,
    Nat.pos_of_ne_zero hnz.1.1.1.1.1, Nat.pos_of_ne_zero hnz.2,
    Nat.pos_of_ne_zero hnz.1.2, Nat.pos_of_ne_zero hnz.1.1.2, hEq⟩

theorem decodePeReduceDims_pos {ws : Array DecodedWrite} {sN sC sH sD w : Nat}
    (hOk : decodePeReduceDims ws = .ok (sN, sC, sH, sD, w)) :
    0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD ∧ 0 < w := by
  unfold decodePeReduceDims at hOk
  refine ex_bind_skip_6 hOk fun _ _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ?_
  cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.2, Nat.pos_of_ne_zero hnz.1.1.1.2,
    Nat.pos_of_ne_zero hnz.1.1.1.1.2, Nat.pos_of_ne_zero hnz.1.2,
    Nat.pos_of_ne_zero hnz.1.1.1.1.1⟩

theorem decodeNeChannelReduceDims_pos {ws : Array DecodedWrite} {cin h w : Nat}
    (hOk : decodeNeChannelReduceDims ws = .ok (cin, h, w)) :
    0 < cin ∧ 0 < h ∧ 0 < w := by
  unfold decodeNeChannelReduceDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ex_ite_skip hOk fun _ hOk => ?_
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (cin, h, w) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact hOk
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.1.2, Nat.pos_of_ne_zero hnz.1.1.2, Nat.pos_of_ne_zero hnz.1.1.1⟩

theorem decodePeRedSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat} {p : PeRedSrcPort}
    (hOk : decodePeRedSrcPort info ws sN sC sH sD w = .ok p) :
    peRedSrcStridesOk p sN sC sH sD w ∧ (∀ a s, p.target ≠ .outputSurf a s) := by
  unfold decodePeRedSrcPort at hOk
  obtain ⟨_, mode, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  refine ex_ite_skip hOk fun _ hOk => ?_; dsimp -zeta only at hOk
  by_cases hmL2 : (mode == portModeL2) = true
  · rw [ite_true_eq hmL2] at hOk
    obtain ⟨_, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
    refine ex_ite_skip hOk fun hb64 hOk => ?_
    obtain ⟨_, _, _, _, hCS, hHS, hDS, hNS, hOk⟩ := ProofHelpers.except_bind_4 hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    have hC := ex_axis_stride_bound (2 * alignUp w 8) 16 hCS; have hH := ex_axis_stride_bound (2 * alignUp w 8) 16 hHS
    have hD := ex_axis_stride_bound (2 * alignUp w 8) 16 hDS; have hN := ex_axis_stride_bound (2 * alignUp w 8) 16 hNS
    exact ⟨⟨bne_eq_false_iff_eq.mp hb64, rfl, hC.1, hC.2, hH.1, hH.2, hD.1, hD.2, hN.1, hN.2⟩, fun _ _ hc => by cases hc⟩
  · rw [ite_false_eq hmL2] at hOk
    by_cases hmDma : (mode == portModeDma) = true
    · rw [ite_true_eq hmDma] at hOk
      obtain ⟨_, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
      refine ex_ite_skip hOk fun _ hOk => ?_; dsimp -zeta only at hOk
      obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair hOk
      refine ex_ite_skip hOk fun hb64 hOk => ?_
      obtain ⟨_, _, _, _, tgt, hHS, hCS, hDS, hNS, _, hOk⟩ := ProofHelpers.except_bind_5 hOk
      have hH := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hHS; have hC := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hCS
      have hD := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hDS; have hN := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hNS
      cases tgt with
      | surface _ | scratch _ =>
        refine ex_ite_skip hOk fun _ hOk => ?_; have hOk := (ex_ite_prop_err hOk).2; cases hOk
        exact ⟨⟨bne_eq_false_iff_eq.mp hb64, (fun hc => by cases hc), hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2⟩, fun _ _ hc => by cases hc⟩
      | kernel _ | configZero => cases hOk
    · rw [ite_false_eq hmDma] at hOk; cases hOk

theorem decodePeRedDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    peRedDstStridesOk p sN sC ∧ (∀ a s, p.target ≠ .inputSurf a s) := by
  obtain ⟨h1, h2, _⟩ := decodePeRedDstPort_props_full hOk
  exact ⟨(h1 : MachinePortHelpers.peRedDstStridesOk p sN sC), h2⟩

theorem srcDims_cases {bcast : UInt32} {pfx : String} {c h w c' h' w' : Nat}
    (hOk : srcDims bcast pfx c h w = .ok (c', h', w')) :
    (c' = 1 ∨ c' = c) ∧ (h' = 1 ∨ h' = h) ∧ (w' = 1 ∨ w' = w) := by
  unfold srcDims at hOk
  obtain ⟨_, _, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  cases hOk
  exact ⟨ite_bool_eq_or _ 1 c, ite_bool_eq_or _ 1 h, ite_bool_eq_or _ 1 w⟩

theorem decodeSrcMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgA : Nat} {cfgN : String} {l2B l2C l2R fmtA lo hi dR dP c h w : Nat} {lbl : String}
    {r : MemRegion}
    (hOk : decodeSrcMemPort info ws cfgA cfgN l2B l2C l2R fmtA lo hi dR dP c h w lbl = .ok r) :
    mfPortStridesOk r.port c h w ∧ (∀ a s, r.target ≠ .outputSurf a s) := by
  unfold decodeSrcMemPort at hOk
  obtain ⟨_, mode, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  have hOk := (ex_ite_err hOk).2
  by_cases hmL2 : (mode == portModeL2) = true
  · rw [ite_true_eq hmL2] at hOk
    obtain ⟨_, _, _, ⟨⟩, _, _, _, hStr, hOk⟩ := ProofHelpers.except_bind_4 hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    exact ⟨checkStrides_elim hStr, fun _ _ hc => by cases hc⟩
  · rw [ite_false_eq hmL2] at hOk
    by_cases hmDma : (mode == portModeDma) = true
    · rw [ite_true_eq hmDma] at hOk
      obtain ⟨_, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
      obtain ⟨h1, _, h3, _⟩ := decodeDmaMemPort_props (ex_ite_err hOk).2
      exact ⟨h1, h3 rfl⟩
    · rw [ite_false_eq hmDma] at hOk; cases hOk

theorem decodeResMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {lbl : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w lbl = .ok r) :
    mfPortStridesOk r.port c h w ∧ (∀ a s, r.target ≠ .inputSurf a s) :=
  MachinePortHelpers.decodeResMemPort_props hOk

theorem checkStageRange_props {lo sz : Nat} {lbl : String} {r : L2Range}
    (hOk : checkStageRange lo sz lbl = .ok r) : r.lo < r.hi := by
  unfold checkStageRange at hOk
  obtain ⟨hlt, hOk⟩ := ex_ite_err (ex_ite_err hOk).2
  have hOk := (ex_ite_prop_err hOk).2; cases hOk
  simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; exact hlt

private theorem stage_map_props {tgt : MemTarget} (hne : tgt ≠ .l2) {lo sz : Nat} {lbl : String}
    {st? : Option L2Range} (hOk : (some <$> checkStageRange lo sz lbl) = .ok st?) :
    (tgt = .l2 → st? = none) ∧ (tgt ≠ .l2 → st?.isSome = true) ∧ (∀ r, st? = some r → r.lo < r.hi) := by
  obtain ⟨r, hchk, rfl⟩ := ProofHelpers.except_map_ok hOk
  exact ⟨fun h => absurd h hne, fun _ => rfl, fun _ hr => Option.some.inj hr ▸ checkStageRange_props hchk⟩

private theorem stage_nonL2_split {tgt : MemTarget} {st? : Option L2Range}
    {m : Except String (Option L2Range)} {P : Prop}
    (hOk : (match tgt with | .l2 => pure none | _ => m) = .ok st?)
    (hL2 : tgt = .l2 → st? = none → P)
    (hOther : tgt ≠ .l2 → m = .ok st? → P) : P := by
  cases tgt with
  | l2 => cases hOk; exact hL2 rfl rfl
  | inputSurf _ _ | outputSurf _ _ | scratch _ => exact hOther (fun h => by cases h) hOk

private theorem stage_nonL2_props3 {tgt : MemTarget} {st? : Option L2Range}
    {m : Except String (Option L2Range)}
    (hOk : (match tgt with | .l2 => pure none | _ => m) = .ok st?)
    (hOther : m = .ok st? → ∃ lo sz lbl, (some <$> checkStageRange lo sz lbl) = .ok st?) :
    (tgt = .l2 → st? = none) ∧ (tgt ≠ .l2 → st?.isSome = true) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_split hOk
    (fun hL2 h => ⟨fun _ => h, fun hne => absurd hL2 hne, fun _ hr => by rw [h] at hr; cases hr⟩)
    (fun hne h => (hOther h).elim fun _ h1 => h1.elim fun _ h2 => h2.elim fun _ hMap => stage_map_props hne hMap)

private theorem stage_nonL2_props {tgt : MemTarget} {st? : Option L2Range}
    {m : Except String (Option L2Range)}
    (hOk : (match tgt with | .l2 => pure none | _ => m) = .ok st?)
    (hOther : m = .ok st? → ∃ lo sz lbl, (some <$> checkStageRange lo sz lbl) = .ok st?) :
    (tgt = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  let h := stage_nonL2_props3 hOk hOther; ⟨h.1, h.2.2⟩

theorem decodeSrcStage_props {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {sh th bA rA : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeSrcStage ws isNe src sh th bA rA lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (src.target ≠ .l2 → st?.isSome = true) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props3 hOk fun h => by
    obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩

theorem decodeResStage_props {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeResStage ws isNe dst c w th lbl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧
    (dst.target ≠ .l2 → st?.isSome = true) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props3 hOk fun h => by
    obtain ⟨_, direct, _, _, _, _, h⟩ := ProofHelpers.except_bind_3 h
    by_cases hd : (direct == 1) = true
    · rw [ite_true_eq hd] at h
      cases isNe
      · obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := ProofHelpers.except_bind_5 h; exact ⟨_, _, _, h⟩
    · rw [ite_false_eq hd] at h
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h; exact ⟨_, _, _, h⟩

theorem decodeNeConvSrcStage_props {ws : Array DecodedWrite} {src : MemRegion}
    {kh kw hin sy sx pt hout th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h => by
    obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩

theorem decodeNeConvResStage_props {ws : Array DecodedWrite} {dst : MemRegion}
    {f effOcg fat th hx vy : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeNeConvResStage ws dst f effOcg fat th lbl hx vy = .ok st?) :
    (dst.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h => by
    obtain ⟨_, direct, _, _, _, _, h⟩ := ProofHelpers.except_bind_3 h
    by_cases hd : (direct == 1) = true
    · rw [ite_true_eq hd] at h
      obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩
    · rw [ite_false_eq hd] at h
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h; exact ⟨_, _, _, h⟩

theorem decodePoolSrcStage_props {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {hin kh sy pt hout th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodePoolSrcStage ws isNe src hin kh sy pt hout th lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h => by
    obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩

theorem decodeNeViewDims_pos {ws : Array DecodedWrite} {batchN c h w : Nat}
    (hOk : decodeNeViewDims ws = .ok (batchN, c, h, w)) :
    0 < batchN ∧ 0 < c ∧ 0 < h ∧ 0 < w := by
  unfold decodeNeViewDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ?_
  extract_lets -underBinder +onlyGivenNames _cout jpDin at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpDin v = .ok (batchN, c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regDin) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpDin] at hOk; extract_lets -underBinder +onlyGivenNames jpDout at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpDout v = .ok (batchN, c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regDout) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpDout] at hOk; extract_lets -underBinder +onlyGivenNames jpBN at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpBN v = .ok (batchN, c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpBN] at hOk
  refine ex_ite_skip hOk fun _ hOk => ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ?_
  cases hOk; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.2, Nat.pos_of_ne_zero hnz.1.2,
    Nat.pos_of_ne_zero hnz.1.1.2, Nat.pos_of_ne_zero hnz.1.1.1⟩

theorem decodeNeViewSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {p : NeViewSrcPort}
    (hOk : decodeNeViewSrcPort info ws batchN c h w = .ok p) :
    neViewSrcStridesOk p batchN c h w ∧ (∀ a s, p.target ≠ .outputSurf a s) :=
  (MachinePortHelpers.decodeNeViewSrcPort_props hOk :
    MachinePortHelpers.neViewSrcStridesOk p batchN c h w ∧ _)

theorem decodeNeViewDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {p : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok p) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    neViewDstStridesOk p batchN outC h outW ∧ (∀ a s, p.target ≠ .inputSurf a s) :=
  (MachinePortHelpers.decodeNeViewDstPort_props hOk :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    MachinePortHelpers.neViewDstStridesOk p batchN outC h outW ∧ _)

theorem decodeNeViewSrcStage_props {ws : Array DecodedWrite} {src : NeViewSrcPort}
    {c w th : Nat} {ctrl : NeViewCtrl} {st? : Option L2Range}
    (hOk : decodeNeViewSrcStage ws src c w th ctrl = .ok st?) :
    (src.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_5 h fun _ _ _ _ _ h =>
      ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ⟨_, _, _, h⟩

theorem decodeNeViewDstStage_props {target : Target} {ws : Array DecodedWrite} {dst : NeViewDstPort}
    {c w th : Nat} {ctrl : NeViewCtrl} {st? : Option L2Range}
    (hOk : decodeNeViewDstStage target ws dst c w th ctrl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_2 h fun _ direct h => ex_ite_skip h fun _ h => by
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h
      by_cases hd : (direct == 1) = true
      · rw [ite_true_eq hd] at h; exact ⟨_, _, _, h⟩
      · rw [ite_false_eq hd] at h
        exact ex_bind_skip_2 h fun _ _ h => ex_bind_skip_2 h fun _ _ h =>
          ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ⟨_, _, _, h⟩

theorem decodeNeMatmulDims_pos {ws : Array DecodedWrite} {b m k n : Nat}
    (hOk : decodeNeMatmulDims ws = .ok (b, m, k, n)) :
    0 < b ∧ 0 < m ∧ 0 < k ∧ 0 < n := by
  unfold decodeNeMatmulDims at hOk
  refine ex_bind_skip_6 hOk fun _ _ _ _ _ _ hOk => ex_bind_skip_6 hOk fun _ _ _ _ _ _ hOk => ?_
  extract_lets -underBinder +onlyGivenNames _th jpB at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpB v = .ok (b, m, k, n) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpB] at hOk
  refine ex_ite_skip hOk fun _ hOk => ex_ite_skip hOk fun hn hOk => ex_ite_skip hOk fun hkb hOk => ?_
  have hOk := (ex_ite_err (ex_ite_prop_err hOk).2).2; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hn hkb
  exact ⟨Nat.pos_of_ne_zero hkb.2, Nat.pos_of_ne_zero hkb.1.2,
    Nat.pos_of_ne_zero hkb.1.1, Nat.pos_of_ne_zero hn.1⟩

theorem decodeNeMatmulKernPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m k : Nat} {p : NeMatmulKernPort}
    (hOk : decodeNeMatmulKernPort info ws taskId isLast b m k = .ok p) :
    neMatmulKernStridesOk p b m k ∧ (∀ a s, p.target ≠ .outputSurf a s) := by
  unfold decodeNeMatmulKernPort at hOk
  obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair hOk
  obtain ⟨hb64, hOk⟩ := ex_ite_err hOk
  obtain ⟨tgt, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jpTgt at hOk
  obtain ⟨prod, kTgt, kCap, hNotL2, hNotOut, hOk⟩ :
      ∃ prod kTgt kCap, kTgt ≠ .l2 ∧ (∀ a s, kTgt ≠ .outputSurf a s) ∧ jpTgt (prod, kTgt, kCap) = .ok p := by
    cases tgt with
    | surface _ | scratch _ => exact ⟨_, _, _, (fun hc => by cases hc), (fun _ _ hc => by cases hc), (ex_ite_err hOk).2⟩
    | kernel _ | configZero => cases hOk
  dsimp -zeta only [jpTgt] at hOk; have hOk := (ex_ite_err hOk).2
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jpBs at hOk
  obtain ⟨kBatchSt, hBsGe, hBsMod, hBsLe1, hOk⟩ :
      ∃ kBatchSt, m * alignUp (2 * k) 64 ≤ kBatchSt ∧ kBatchSt % alignUp (2 * k) 64 = 0 ∧
        (b ≤ 1 → kBatchSt = m * alignUp (2 * k) 64) ∧ jpBs kBatchSt = .ok p := by
    by_cases hgt : b > 1 <;> simp only [hgt, ↓reduceIte] at hOk
    · obtain ⟨v, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
      obtain ⟨hInv, hOk⟩ := ex_ite_err hOk
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hInv
      exact ⟨v.toNat, Nat.le_of_not_lt hInv.1, hInv.2, fun hle => absurd hgt (Nat.not_lt.mpr hle), hOk⟩
    · exact ⟨m * alignUp (2 * k) 64, Nat.le_refl _, Nat.mul_mod_left m _, fun _ => rfl, (ex_ite_err hOk).2⟩
  dsimp -zeta only [jpBs] at hOk; extract_lets -underBinder +onlyGivenNames jpRs at hOk
  have hOk : jpRs () = .ok p := by
    by_cases hmb : m * b > 1 <;> simp only [hmb, ↓reduceIte] at hOk
    · exact (ex_ite_err (ProofHelpers.except_bind_ok hOk).choose_spec.2).2
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jpRs] at hOk
  obtain ⟨⟨⟩, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
  have hOk := (ex_ite_prop_err hOk).2; cases hOk
  exact ⟨⟨bne_eq_false_iff_eq.mp hb64, hNotL2, rfl, hBsGe, hBsMod, hBsLe1⟩, hNotOut⟩

theorem decodeNeMatmulSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {p : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok p) :
    neMatmulSrcStridesOk p b k n ∧ (∀ a s, p.target ≠ .outputSurf a s) :=
  (MachinePortHelpers.decodeNeMatmulSrcPort_props hOk :
    MachinePortHelpers.neMatmulSrcStridesOk p b k n ∧ _)

theorem decodeNeMatmulDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {p : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok p) :
    neMatmulDstStridesOk p b m n ∧ (∀ a s, p.target ≠ .inputSurf a s) :=
  MachinePortHelpers.decodeNeMatmulDstPort_props hOk

theorem decodeNeMatmulSrcStage_props {ws : Array DecodedWrite} {src : NeMatmulSrcPort}
    {k n stripW : Nat} {st? : Option L2Range}
    (hOk : decodeNeMatmulSrcStage ws src k n stripW = .ok st?) :
    (src.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_5 h fun _ _ _ _ _ h =>
      ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ⟨_, _, _, h⟩

theorem decodeNeMatmulDstStage_props {target : Target} {ws : Array DecodedWrite} {dst : NeMatmulDstPort}
    {m n : Nat} {ctrl : NeMatmulCtrl} {st? : Option L2Range}
    (hOk : decodeNeMatmulDstStage target ws dst m n ctrl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_2 h fun _ _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => by
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h; exact ⟨_, _, _, h⟩

theorem writeBuf_val_congr (st : ProgState) (tgt : MemTarget) (p : MemPort) (c h w : Nat)
    {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ch < c, ∀ y < h, ∀ x < w, v1 ch y x = v2 ch y x) :
    st.writeBuf tgt p c h w v1 = st.writeBuf tgt p c h w v2 :=
  writeTargetBuf_congr st tgt
    (wr1 := fun buf => writeRegion buf p c h w (p.extent c h w) v1)
    (wr2 := fun buf => writeRegion buf p c h w (p.extent c h w) v2)
    fun _ => writeRegion_val_congr _ _ _ _ _ _ hEq

-- ============================================================================
-- `TaskOpWithinFootprint` & Footprint Coverage Predicates
-- ============================================================================

/-- Maps a `MemTarget` to its `BarResource` under a surface-resolution function `surfRes`. -/
@[expose] def MemTargetRes (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (tgt : MemTarget) (res : BarResource) : Prop :=
  match tgt with
  | .l2 => False
  | .scratch _ => res = .scratch
  | .inputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s
  | .outputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s

/-- Helper: an L2 range `[lo, hi)` is contained in a verified L2 access of `fp` matching
    `role` (with `isWrite` if `needWrite`), touched by micro-op `m`. -/
@[expose] def L2Covered (fp : VerifiedTaskFootprint) (m : MicroOp) (needWrite : Bool) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.l2Accesses.toList,
    l2OpTouches #[] m a ∧ (needWrite = false ∨ a.isWrite = true) ∧ a.lo ≤ lo ∧ hi ≤ a.hi

/-- Helper: a DRAM range `[lo, hi)` on `tgt` is contained in a verified DRAM access of `fp`
    performed by micro-op `m`. -/
@[expose] def DramCovered (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (t : Nat) (m : MicroOp) (needWrite : Bool)
    (tgt : MemTarget) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.dramAccesses.toList,
    m = dramAccessOp t a ∧ MemTargetRes info surfRes tgt a.resource ∧
    a.isWrite = needWrite ∧ a.lo ≤ lo ∧ hi ≤ a.hi

/-- Per-task footprint containment: every L2 resident read/write, L2 staging poison range,
    and DRAM read/write of `op` is contained in a matching entry of `fp`. -/
@[expose] def TaskOpWithinFootprint (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (t : Nat) (op : DecodedTaskOp) (fp : VerifiedTaskFootprint) : Prop :=
  match op with
  | .oneSrc c h w src dst srcStage? dstStage? _ =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent c h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent c h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? _ =>
    (src1.target = .l2 → L2Covered fp (.s1 t) false src1.port.base (src1.port.base + src1.port.extent c1 h1 w1)) ∧
    (src1.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src1.target src1.port.base (src1.port.base + src1.port.extent c1 h1 w1)) ∧
    (∀ r, src1Stage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (src2.target = .l2 → L2Covered fp (.s2 t) false src2.port.base (src2.port.base + src2.port.extent c2 h2 w2)) ∧
    (src2.target ≠ .l2 → DramCovered info surfRes fp t (.s2 t) false src2.target src2.port.base (src2.port.base + src2.port.extent c2 h2 w2)) ∧
    (∀ r, src2Stage? = some r → L2Covered fp (.s2 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neConv cin hin win cout hout wout _ _ _ _ _ _ _ _ src dst srcStage? dstStage? _ _ =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .pePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .nePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .peReduce sN sC sH sD w _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.base (src.base + src.extent sN sC sH sD w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.base (src.base + src.extent sN sC sH sD w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.base (dst.base + dst.extent sN sC)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.base (dst.base + dst.extent sN sC)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neChannelReduce cin h w _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent 1 h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent 1 h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neView batchN c h w transposeCW src dst srcStage? dstStage? =>
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    (src.target = .l2 → L2Covered fp (.s1 t) false src.base (src.base + src.extent batchN c h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.base (src.base + src.extent batchN c h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.base (dst.base + dst.extent batchN outC h outW)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.base (dst.base + dst.extent batchN outC h outW)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neMatmul b m k n _ kern src dst srcStage? dstStage? =>
    (∀ bi < b, ∀ mi < m, ∀ ki < k,
      DramCovered info surfRes fp t (.s1 t) false kern.target (kern.offset bi mi ki) (kern.offset bi mi ki + 2)) ∧
    (src.target = .l2 → L2Covered fp (.s1 t) false src.base (src.base + src.extent b k n)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.base (src.base + src.extent b k n)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.base (dst.base + dst.extent b m n)) ∧
    (dst.target ≠ .l2 → ∀ i, neMatmulDstTouchesCell dst b m n i →
      DramCovered info surfRes fp t (.r t) true dst.target (2 * i) (2 * i + 2)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)

end Vane.Proofs
