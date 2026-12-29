module
public import Vane.Proofs.BackendDag.Core.MemPort
public import Vane.Proofs.BackendDag.Core.NeNorm

import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendPe
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import Vane.Proofs.MachinePortHelpers.Arith
import Vane.Proofs.MachinePortHelpers.NeView

public section

/-!
# Verified Translation Validation soundness for C2 multi-task PE + NE Act DAG compilation

Proves multi-output DAG translation validation soundness (`validateMultiDagHwx_sound` in
`Vane.Proofs.BackendDag`) by composing:
1. `MemPort` geometry, `coordOf_offset`, `coordOf_disjoint`, and `writeRegion` read-after-write /
   frame lemmas for both `.chw` (surfaces & BAR 3 scratch) and `.hcw` (L2 SRAM).
2. Single-step invariant preservation `validateDagStep_sound` over `LiveStateMatch`, reusing
   `pwlLut_eval_eq_op` from `Vane.Proofs.BackendNeAct`.
3. Structural list induction `validateDagStepsWithCont_sound` → `validateMultiDagHwx_sound`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine

-- ============================================================================
-- 3. Single-Task & Multi-Task Step Soundness
-- ============================================================================

theorem checkDisabledSrc2_elim {ws : Array DecodedWrite}
    (h : checkDisabledSrc2 ws = .ok ()) :
    ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
  intro s2 hs2; unfold checkDisabledSrc2 at h; simp only [hs2] at h
  exact beq_iff_eq.mp (guardOk_ok_dag h)

private theorem ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h

private theorem ebind3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P :=
  ebind h fun a h1 h => ebind h fun b h2 h => ebind h fun c h3 h => k a b c h1 h2 h3 h

private theorem ebind4 {α β γ δ ε : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {f : α → β → γ → δ → Except String ε} {r : ε}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => f a b c d) = .ok r)
    (k : ∀ a b c d, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → f a b c d = .ok r → P) : P :=
  ebind h fun a h1 h => ebind3 h fun b c d h2 h3 h4 h => k a b c d h1 h2 h3 h4 h

private theorem ebind6 {α β γ δ ε ζ η : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {m5 : α → β → γ → δ → Except String ε}
    {m6 : α → β → γ → δ → ε → Except String ζ} {f : α → β → γ → δ → ε → ζ → Except String η} {r : η}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => m5 a b c d >>= fun e => m6 a b c d e >>= fun g => f a b c d e g) = .ok r)
    (k : ∀ a b c d e g, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → m5 a b c d = .ok e → m6 a b c d e = .ok g → f a b c d e g = .ok r → P) : P :=
  ebind3 h fun a b c h1 h2 h3 h => ebind3 h fun d e g h4 h5 h6 h => k a b c d e g h1 h2 h3 h4 h5 h6 h

private theorem except_bne_eq_ok {α β : Type} [BEq α] [LawfulBEq α] {a b : α}
    {err : Except String Unit} {k : Except String β} {r : β} (h : a = b) (hk : k = .ok r) :
    (if (a != b) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, bne_self_eq_false, ite_eq_right Bool.false_ne_true]; exact hk

private theorem except_not_eq_ok {β : Type} {c : Bool}
    {err : Except String Unit} {k : Except String β} {r : β} (h : c = true) (hk : k = .ok r) :
    (if (!c) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, Bool.not_true, ite_eq_right Bool.false_ne_true]; exact hk

theorem validateDagOneSrc_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {d : TensorDims} {srcReg dst : MemRegion}
    {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 d}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg d t)
    (hVal : validateDagOneSrc info out0 ws known isNeAct d srcReg taskId = .ok (dst, stages))
    (f : UInt16 → UInt16) :
    RegionValid dst d ∧
    ∃ st', Machine.stepOneSrc info ws known isNeAct f st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst d (fun ch r col => f (t ch r col)) ∧
      OutputsPreservedOutside out0 dst d st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst d liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagOneSrc at hVal
  refine ebind6 hVal fun _ dTup _ th _ src hKnown hDims hcd hTh hSrc2 hDecSrc hVal1 => ?_; clear hVal
  rcases dTup with ⟨c, h, w⟩; dsimp only at hcd hDecSrc hVal1
  have hKnown := requireNone_ok_dag hKnown; rcases guardDims_ok hcd with ⟨rfl, rfl, rfl⟩
  refine ebind6 hVal1 fun _ dst' _ _ srcStage? dstStage? hSrcEq hDecDst hOutMatch hSrcDstDisj hDecSrcSt hDecDstSt hVal2 => ?_; clear hVal1
  have hSrcEq := guardOk_ok_dag hSrcEq; have hOutMatch := guardOk_ok_dag hOutMatch
  refine ebind hVal2 fun uL2 hL2Ok hPure => ?_; clear hVal2; cases uL2; cases hPure
  rcases decodeResMemPort_props_dag hDecDst with ⟨hDstStr, hNotIn⟩
  have hDstV : RegionValid dst d := ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  rcases memRegionEquiv_regionMatches hSrcEq hSrcM with ⟨srcBuf, hReadSrc, hSrcElem⟩
  have hAllRead : Machine.allCoords d.c d.h d.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by rw [hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩]; rfl
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch
    (fun ch r col => f (t ch r col))
    (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).map f)
    (fun ch r col => by rw [hSrcElem ch r col]; rfl)
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent d.c d.h d.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    clear hKnown hDims hTh hSrc2 hDecSrc hSrcEq hDecDst hOutMatch hSrcDstDisj hDecSrcSt
      hDstStr hNotIn hDstV hReadSrc hSrcElem hAllRead hWb hOuts' hDstM hOutPres hFrame hPos hOuts hSrcM
    subst hDstNone; simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => rw [hss] at hr; cases hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : oneSrcL2Accesses src dst d.c d.h d.w (some r) none =
          ((l2AccessOfRegion src d.c d.h d.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by
        simp only [oneSrcL2Accesses, Option.map_some, Option.map_none, Option.toList_some,
          Option.toList_none, List.append_nil]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent d.c d.h d.w)) true ∈
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by
        simp only [l2AccessOfRegion, hL2, Option.toList_some, List.mem_singleton]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  clear hDstStageDisj hFrame hOutPres hDstM hOuts' hSrcElem hDstV hDstStr hNotIn hSrcEq hOutMatch hPos hOuts hSrcM
  unfold Machine.stepOneSrc
  rw [hKnown]; dsimp only
  apply except_bind_eq_ok hDims; dsimp only
  apply except_bind_eq_ok hTh
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;> (
    try (dsimp only; apply except_bne_eq_ok (checkDisabledSrc2_elim hSrc2 _ hs2))
    exact except_bind_eq_ok hDecSrc <| except_bind_eq_ok hDecDst <| except_bind_eq_ok hSrcDstDisj <|
      except_bind_eq_ok hDecSrcSt <| except_bind_eq_ok hDecDstSt <| except_bind_eq_ok hL2Ok <|
      except_bind_eq_ok hReadSrc <| except_not_eq_ok hAllRead <| except_bind_eq_ok hWb rfl)

private theorem bcast_read_region {reg : MemRegion} {d dout : TensorDims} {t : Tensor UInt16 d}
    (hb : BcastValid d dout) {buf : Surface UInt16}
    (hElem : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      buf.getD (reg.port.offset ch.val r.val col.val / 2) none = some (t ch r col))
    (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w) :
    buf.getD (reg.port.offset (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val)
      (Machine.bcastIdx d.w col.val) / 2) none = some (t.bget hb ch r col) :=
  hElem ⟨_, bcastIdx_lt_dim hb.1 hb.2.2.2.1 ch.isLt⟩
    ⟨_, bcastIdx_lt_dim hb.2.1 hb.2.2.2.2.1 r.isLt⟩
    ⟨_, bcastIdx_lt_dim hb.2.2.1 hb.2.2.2.2.2 col.isLt⟩

theorem validateDagTwoSrc_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {binOp : PeBinOp} {rev : Bool} {dx dz dout : TensorDims}
    {xReg zReg dst : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {tx : Tensor UInt16 dx} {tz : Tensor UInt16 dz}
    (hPos : 0 < dout.c ∧ 0 < dout.h ∧ 0 < dout.w)
    (hbx : BcastValid dx dout) (hbz : BcastValid dz dout)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hxM : RegionMatches st xReg dx tx) (hzM : RegionMatches st zReg dz tz)
    (hVal : validateDagTwoSrc info out0 ws binOp rev dx dz dout xReg zReg taskId = .ok (dst, stages)) :
    let outT : Tensor UInt16 dout := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    RegionValid dst dout ∧
    ∃ st', Machine.stepTwoSrc info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dout outT ∧
      OutputsPreservedOutside out0 dst dout st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dout liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagTwoSrc at hVal
  refine ebind4 hVal fun wOp _ _ dTup hOpFind hOpVal hKnown hDims hVal1 => ?_; clear hVal
  rcases dTup with ⟨c, h, w⟩; dsimp only at hVal1
  have hOpFind := requireSome_ok_dag hOpFind; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
  have hKnown := requireNone_ok_dag hKnown
  refine ebind3 hVal1 fun _ th bcast hcd hTh hBcastReg hVal2 => ?_; clear hVal1
  rcases guardDims_ok hcd with ⟨rfl, rfl, rfl⟩
  refine ebind hVal2 fun d1Tup hSrc1Dims hVal3 => ?_; clear hVal2
  rcases d1Tup with ⟨c1, h1, w1⟩; dsimp only at hVal3
  refine ebind hVal3 fun d2Tup hSrc2Dims hVal4 => ?_; clear hVal3
  rcases d2Tup with ⟨c2, h2, w2⟩; dsimp only at hVal4
  refine ebind4 hVal4 fun _ _ src1 src2 hc1 hc2 hDec1 hDec2 hVal5 => ?_; clear hVal4
  rcases guardDims_ok hc1 with ⟨rfl, rfl, rfl⟩; rcases guardDims_ok hc2 with ⟨rfl, rfl, rfl⟩
  refine ebind4 hVal5 fun _ _ dst' _ hEq1 hEq2 hDecDst hOutMatch hVal6 => ?_; clear hVal5
  have hEq1 := guardOk_ok_dag hEq1; have hEq2 := guardOk_ok_dag hEq2; have hOutMatch := guardOk_ok_dag hOutMatch
  refine ebind3 hVal6 fun _ _ src1Stage? hDisj1 hDisj2 hDecSt1 hVal7 => ?_; clear hVal6
  refine ebind3 hVal7 fun src2Stage? dstStage? uL2 hDecSt2 hDecDstSt hL2Ok hPure => ?_; clear hVal7
  cases uL2; cases hPure
  rcases decodeResMemPort_props_dag hDecDst with ⟨hDstStr, hNotIn⟩
  have hDstV : RegionValid dst dout := ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  have hBufs : ∃ buf1 buf2,
      st.readBuf src1.target = .ok buf1 ∧ st.readBuf src2.target = .ok buf2 ∧
      ∀ (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w),
        buf1.getD (src1.port.offset
          (Machine.bcastIdx (if rev then dz else dx).c ch.val)
          (Machine.bcastIdx (if rev then dz else dx).h r.val)
          (Machine.bcastIdx (if rev then dz else dx).w col.val) / 2) none =
          some (if rev then tz.bget hbz ch r col else tx.bget hbx ch r col) ∧
        buf2.getD (src2.port.offset
          (Machine.bcastIdx (if rev then dx else dz).c ch.val)
          (Machine.bcastIdx (if rev then dx else dz).h r.val)
          (Machine.bcastIdx (if rev then dx else dz).w col.val) / 2) none =
          some (if rev then tx.bget hbx ch r col else tz.bget hbz ch r col) := by
    clear hOpFind hOpVal hKnown hDims hTh hBcastReg hSrc1Dims hSrc2Dims hDec1 hDec2 hDecDst
      hOutMatch hDisj1 hDisj2 hDecSt1 hDecSt2 hDecDstSt hL2Ok hDstStr hNotIn hDstV hPos hOuts
    cases rev
    · rcases memRegionEquiv_regionMatches hEq1 hxM with ⟨b1, hr1, he1⟩
      rcases memRegionEquiv_regionMatches hEq2 hzM with ⟨b2, hr2, he2⟩
      exact ⟨b1, b2, hr1, hr2, fun ch r col => ⟨bcast_read_region hbx he1 ch r col, bcast_read_region hbz he2 ch r col⟩⟩
    · rcases memRegionEquiv_regionMatches hEq1 hzM with ⟨b1, hr1, he1⟩
      rcases memRegionEquiv_regionMatches hEq2 hxM with ⟨b2, hr2, he2⟩
      exact ⟨b1, b2, hr1, hr2, fun ch r col => ⟨bcast_read_region hbz he1 ch r col, bcast_read_region hbx he2 ch r col⟩⟩
  rcases hBufs with ⟨buf1, buf2, hRead1, hRead2, hR12⟩
  have hAllRead : Machine.allCoords dout.c dout.h dout.w (fun ch y x =>
      (buf1.getD (src1.port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).isSome &&
      (buf2.getD (src2.port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch)
        (Machine.bcastIdx (if rev then dx else dz).h y)
        (Machine.bcastIdx (if rev then dx else dz).w x) / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rcases hR12 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩ with ⟨hr1, hr2⟩; rw [hr1, hr2]; rfl
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch y x =>
      (buf1.getD (src1.port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).bind fun a =>
      (buf2.getD (src2.port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch)
        (Machine.bcastIdx (if rev then dx else dz).h y)
        (Machine.bcastIdx (if rev then dx else dz).w x) / 2) none).map fun b =>
        peF16Binary (peBinOpToMachine binOp) a b)
    (fun ch r col => by
      rcases hR12 ch r col with ⟨hr1, hr2⟩; rw [hr1, hr2]
      clear hOpFind hOpVal hKnown hDims hTh hBcastReg hSrc1Dims hSrc2Dims hDec1 hDec2 hDecDst
        hEq1 hEq2 hOutMatch hDisj1 hDisj2 hDecSt1 hDecSt2 hDecDstSt hL2Ok hDstStr hNotIn hDstV
        hPos hOuts hxM hzM hRead1 hRead2 hR12 hAllRead hr1 hr2
      cases rev <;> rfl)
  let stages' := src1Stage?.toList ++ src2Stage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent dout.c dout.h dout.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    clear hOpFind hOpVal hKnown hDims hTh hBcastReg hSrc1Dims hSrc2Dims hDec1 hDec2 hDecDst
      hEq1 hEq2 hOutMatch hDisj1 hDisj2 hDecSt1 hDecSt2 hDstStr hNotIn hDstV hPos hOuts hxM hzM
      hRead1 hRead2 hR12 hAllRead hWb hOuts' hDstM hOutPres hFrame
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil, List.mem_append] at hr
    let hw1 := if rev then dz else dx; let hw2 := if rev then dx else dz
    let pre := (l2AccessOfRegion src1 hw1.c hw1.h hw1.w false).toList ++
      (src1Stage?.map fun x => L2Access.mk x true).toList ++
      (l2AccessOfRegion src2 hw2.c hw2.h hw2.w false).toList ++
      (src2Stage?.map fun x => L2Access.mk x true).toList
    have hSplit : twoSrcL2Accesses src1 hw1.c hw1.h hw1.w src2 hw2.c hw2.h hw2.w dst dout.c dout.h dout.w
        src1Stage? src2Stage? none = pre ++ (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by
      simp only [twoSrcL2Accesses, pre, Option.map_none, Option.toList_none, List.append_nil]
    rw [hSplit] at hL2Ok
    have hPreMem : L2Access.mk r true ∈ pre := by
      rcases hr with hr1 | hr2
      · cases h1s : src1Stage? with
        | none => rw [h1s] at hr1; cases hr1
        | some s =>
          simp only [h1s, Option.toList_some, List.mem_singleton] at hr1; subst hr1
          dsimp only [pre]; rw [h1s]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
      · cases h2s : src2Stage? with
        | none => rw [h2s] at hr2; cases hr2
        | some s =>
          simp only [h2s, Option.toList_some, List.mem_singleton] at hr2; subst hr2
          dsimp only [pre]; rw [h2s]
          exact List.mem_append_right _ (List.mem_singleton_self _)
    have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent dout.c dout.h dout.w)) true ∈
        (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by
      simp only [l2AccessOfRegion, hL2, Option.toList_some, List.mem_singleton]
    exact checkIntraTaskL2_append hL2Ok hPreMem hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  clear hDstStageDisj hFrame hOutPres hDstM hOuts' hR12 hDstV hDstStr hNotIn hEq1 hEq2 hOutMatch hPos hOuts hxM hzM
  unfold Machine.stepTwoSrc
  rw [hOpFind]; dsimp only; rw [hOpVal, binaryOp_ofWord_regValue]; dsimp only
  rw [hKnown]; dsimp only
  apply except_bind_eq_ok hDims; dsimp only
  apply except_bind_eq_ok hTh; apply except_bind_eq_ok hBcastReg
  apply except_bind_eq_ok hSrc1Dims; dsimp only
  apply except_bind_eq_ok hSrc2Dims; dsimp only
  exact except_bind_eq_ok hDec1 <| except_bind_eq_ok hDec2 <| except_bind_eq_ok hDecDst <|
    except_bind_eq_ok hDisj1 <| except_bind_eq_ok hDisj2 <| except_bind_eq_ok hDecSt1 <|
    except_bind_eq_ok hDecSt2 <| except_bind_eq_ok hDecDstSt <| except_bind_eq_ok hL2Ok <|
    except_bind_eq_ok hRead1 <| except_bind_eq_ok hRead2 <|
    except_not_eq_ok hAllRead <| except_bind_eq_ok hWb rfl


theorem alignUp8_ge_dag (n : Nat) : n ≤ alignUp n 8 := alignUp_ge n 8
theorem alignUp8_dvd_dag (n : Nat) : alignUp n 8 % 8 = 0 := alignUp_dvd n 8 (Nat.zero_lt_succ 7)
theorem decodeNeViewDmaStride_dvd_dag {ws : Array DecodedWrite} {dim addr sv : Nat}
    {nm dirLbl : String} (hOk : Machine.decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv) : sv % 64 = 0 :=
  decodeNeViewDmaStride_mod64 hOk
theorem ex_ite_err_dag {α : Type} {c : Bool} {e : String} {k : Except String α} {r : α}
    (h : (if c = true then Except.error e else k) = .ok r) : c = false ∧ k = .ok r := except_ite_error_ok h
theorem ex_ite_bind_err_dag {α : Type} {c : Bool} {e : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error e >>= k) else k ()) = .ok r) : c = false ∧ k () = .ok r := except_ite_throw_ok h
theorem ex_ite_prop_bind_err_dag {α : Type} {p : Prop} [Decidable p] {e : String}
    {k : Unit → Except String α} {r : α} (h : (if p then (Except.error e >>= k) else k ()) = .ok r) :
    ¬p ∧ k () = .ok r := except_ite_prop_throw_ok h

theorem decodeNeViewSrcPort_toMemRegion3D_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {src : Machine.NeViewSrcPort}
    (hOk : Machine.decodeNeViewSrcPort info ws 1 c h w = .ok src) :
    src.target = (src.toMemRegion3D c h w).target ∧
    ∀ ch < c, ∀ y < h, ∀ x < w,
      src.offset 0 ch y x = (src.toMemRegion3D c h w).port.offset ch y x := by
  rcases decodeNeViewSrcPort_props hOk with ⟨⟨_, hRest⟩, _⟩
  cases hIsL2 : src.isL2 with
  | true =>
    simp only [hIsL2, ↓reduceIte] at hRest
    exact ⟨by simp only [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, ↓reduceIte, hRest.1],
      fun ch _ y _ x _ => by
        simp only [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, ↓reduceIte,
          Machine.NeViewSrcPort.offset, MemPort.offset, Nat.zero_mul, Nat.add_zero]⟩
  | false =>
    have hMul1 : ∀ {i n s s' : Nat}, i < n → i * s = i * (if n == 1 then s' else s) := by
      intro i n s s' hi
      by_cases h1 : n == 1
      · have hi0 : i = 0 := Nat.lt_one_iff.mp (beq_iff_eq.mp h1 ▸ hi)
        rw [hi0, Nat.zero_mul, Nat.zero_mul]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp only [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, Bool.false_eq_true, ↓reduceIte],
      fun ch hch y hy x _ => ?_⟩
    simp only [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, Bool.false_eq_true, ↓reduceIte,
      Machine.NeViewSrcPort.offset, MemPort.offset, Nat.zero_mul, Nat.add_zero]
    rw [hMul1 (s := src.cStride) (s' := h * (if h == 1 then alignUp (2 * w) 64 else src.hStride)) hch,
        hMul1 (s := src.hStride) (s' := alignUp (2 * w) 64) hy]

private theorem decodeAxis_iff {dim rawSt st bound j : Nat}
    (hDim : 0 < dim) (hStPos : 0 < st) (hBnd : bound ≤ st) (hGt : dim > 1 → rawSt = st) :
    ((Machine.decodeAxis dim rawSt j).1 < dim ∧ (Machine.decodeAxis dim rawSt j).2 < bound →
      (Machine.decodeAxis dim rawSt j).1 = j / st ∧ (Machine.decodeAxis dim rawSt j).2 = j % st ∧
      j / st < dim ∧ j % st < bound) ∧
    (j / st < dim ∧ j % st < bound →
      (Machine.decodeAxis dim rawSt j).1 = j / st ∧ (Machine.decodeAxis dim rawSt j).2 = j % st ∧
      (Machine.decodeAxis dim rawSt j).1 < dim ∧ (Machine.decodeAxis dim rawSt j).2 < bound) := by
  unfold Machine.decodeAxis
  by_cases h1 : dim > 1
  · simp only [h1, ↓reduceIte, hGt h1]
    exact ⟨fun ⟨hq, hr⟩ => ⟨trivial, trivial, hq, hr⟩, fun ⟨hq, hr⟩ => ⟨trivial, trivial, hq, hr⟩⟩
  · have hEq1 : dim = 1 := Nat.le_antisymm (Nat.le_of_not_gt h1) hDim
    simp only [h1, ↓reduceIte]
    constructor
    · rintro ⟨_, hr⟩
      have hlt : j < st := Nat.lt_of_lt_of_le hr hBnd
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, rfl, hDim, hr⟩
    · rintro ⟨hq, hr⟩
      have hlt : j < st := Nat.one_mul st ▸ div_mod_lt_mul1 (hEq1 ▸ hq) hStPos
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; rw [Nat.mod_eq_of_lt hlt] at hr
      exact ⟨rfl, rfl, hDim, hr⟩

private theorem decode3Axes_two_axis_iff
    {d1 rawS1 s1 d2 rawS2 s2 nSt bound j : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hs2 : 0 < s2)
    (hbnd : bound ≤ s2) (hs1 : d2 * s2 ≤ s1)
    (hGt1 : d1 > 1 → rawS1 = s1) (hGt2 : d2 > 1 → rawS2 = s2) :
    let d := Machine.decode3Axes d2 rawS2 d1 rawS1 1 nSt j
    (d.1 < 1 ∧ d.2.1 < d1 ∧ d.2.2.1 < d2 ∧ d.2.2.2 < bound →
      d.2.1 = j / s1 ∧ d.2.2.1 = j % s1 / s2 ∧ d.2.2.2 = j % s1 % s2 ∧
      j / s1 < d1 ∧ j % s1 / s2 < d2 ∧ j % s1 % s2 < bound) ∧
    (j / s1 < d1 ∧ j % s1 / s2 < d2 ∧ j % s1 % s2 < bound →
      d.1 < 1 ∧ d.2.1 = j / s1 ∧ d.2.2.1 = j % s1 / s2 ∧ d.2.2.2 = j % s1 % s2) := by
  intro d; dsimp only [d]; unfold Machine.decode3Axes
  have hs1Pos : 0 < s1 := Nat.lt_of_lt_of_le (Nat.mul_pos hd2 hs2) hs1
  rw [show Machine.decodeAxis 1 nSt j = (0, j) from rfl]
  have hOut := decodeAxis_iff (j := j) hd1 hs1Pos hs1 hGt1
  rcases h1 : Machine.decodeAxis d1 rawS1 j with ⟨q1, r1⟩
  have hIn := decodeAxis_iff (j := r1) hd2 hs2 hbnd hGt2
  rcases h2 : Machine.decodeAxis d2 rawS2 r1 with ⟨q2, r2⟩
  simp only [h1, h2] at hOut hIn ⊢
  constructor
  · rintro ⟨_, hq1, hq2, hr2⟩
    rcases hIn.1 ⟨hq2, hr2⟩ with ⟨eq2, er2, hq2', hr2'⟩
    rcases hOut.1 ⟨hq1, div_mod_lt_mul1 hq2' hs2⟩ with ⟨eq1, er1, hq1', _⟩
    rw [er1] at eq2 er2 hq2' hr2'
    exact ⟨eq1, eq2, er2, hq1', hq2', hr2'⟩
  · rintro ⟨hq1, hq2, hr2⟩
    rcases hOut.2 ⟨hq1, div_mod_lt_mul1 hq2 hs2⟩ with ⟨eq1, er1, _, _⟩
    rcases hIn.2 ⟨er1.symm ▸ hq2, er1.symm ▸ hr2⟩ with ⟨eq2, er2, _, _⟩
    rw [er1] at eq2 er2
    exact ⟨Nat.zero_lt_one, eq1, eq2, er2⟩

theorem decodeNeViewDstPort_toMemRegion3D_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {dst : Machine.NeViewDstPort}
    (hPos : 0 < c ∧ 0 < h ∧ 0 < w)
    (hOk : Machine.decodeNeViewDstPort info ws 1 c h w false = .ok dst)
    (hOrd : (dst.isL2 || dst.axisOrder == .hcn) = true) :
    let r3 := dst.toMemRegion3D c h w
    memPortStridesOk r3.port c h w ∧
    r3.target = dst.target ∧
    (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
    dst.extent 1 c h w = r3.port.extent c h w ∧
    (∀ b, dst.coordOf 1 c h w b =
      (r3.port.coordOf c h w b).map fun p => (0, p.1, p.2.1, p.2.2)) ∧
    (∀ b, dst.inWrittenRow 1 c h w b =
      r3.port.inWrittenRow c h w (r3.port.extent c h w) b) := by
  intro r3
  rcases hPos with ⟨hc0, hh0, hw0⟩
  rcases decodeNeViewDstPort_props hOk with ⟨⟨hBaseMod, hRest⟩, hNotIn⟩
  cases hIsL2 : dst.isL2 with
  | true =>
    simp only [hIsL2, ↓reduceIte] at hRest
    rcases hRest with ⟨hTgtL2, _, hOrdChn, hN0, hChsEq, hRowEq⟩
    have hw8ge := alignUp8_ge_dag w
    have hw8dvd := alignUp8_dvd_dag w
    have h2w8Dvd : (2 * alignUp w 8) % 16 = 0 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hw8dvd
      rw [hk, ← Nat.mul_assoc]; exact Nat.mul_mod_right 16 k
    have h2wLeChs : 2 * w ≤ dst.cStride := hChsEq ▸ Nat.mul_le_mul_left 2 hw8ge
    have hr3Eq : r3 =
        { target := .l2,
          port := { layout := .hcw, base := dst.base, chanStride := dst.cStride, rowStride := dst.hStride } } := by
      simp only [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2, ↓reduceIte]
    have hStr : memPortStridesOk r3.port c h w := by
      rw [hr3Eq]; unfold memPortStridesOk; dsimp only
      rw [hRowEq, hChsEq]
      exact ⟨hBaseMod, h2w8Dvd, mul_mod_zero_of_right h2w8Dvd, Nat.mul_le_mul_left 2 hw8ge, Nat.le_refl _⟩
    have hExt : dst.extent 1 c h w = r3.port.extent c h w := by
      rw [hr3Eq]; simp only [Machine.NeViewDstPort.extent, MemPort.extent, hIsL2, ↓reduceIte]
    refine ⟨hStr, by rw [hr3Eq, hTgtL2], hNotIn, hExt, ?_, ?_⟩
    · intro b
      unfold Machine.NeViewDstPort.coordOf MemPort.coordOf
      rw [hr3Eq]; dsimp only
      by_cases hb : b < dst.base
      · simp only [hb, ↓reduceIte, Option.map_none]
      · simp only [hb, ↓reduceIte, Machine.NeViewDstPort.orderedAxes, hOrdChn, hN0,
          Machine.NeViewAxisOrder.unpack]
        generalize b - dst.base = j
        rcases decode3Axes_two_axis_iff
          (rawS1 := dst.hStride) (s1 := dst.hStride) (rawS2 := dst.cStride) (s2 := dst.cStride)
          (nSt := 0) (j := j) hh0 hc0 (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hw0) h2wLeChs)
          h2wLeChs (by rw [hRowEq]; exact Nat.le_refl _) (fun _ => rfl) (fun _ => rfl) with ⟨hFwd, hBwd⟩
        by_cases hR : (j % dst.hStride / dst.cStride < c ∧ j / dst.hStride < h ∧
            j % dst.hStride % dst.cStride % 2 = 0 ∧ j % dst.hStride % dst.cStride / 2 < w)
        · rcases hBwd ⟨hR.2.1, hR.1, lt_two_mul_of_div2_lt hR.2.2.2⟩ with ⟨hd1, hd2, hd3, hd4⟩
          have hd1z : (Machine.decode3Axes c dst.cStride h dst.hStride 1 0 j).1 = 0 := Nat.lt_one_iff.mp hd1
          simp only [hR, ↓reduceIte, Option.map_some, hd1z, hd2, hd3, hd4, Nat.zero_lt_one, and_self]
        · simp only [hR, ↓reduceIte, Option.map_none]
          apply ite_eq_right; rintro ⟨hL1, hL2, hL3, hL4, hL5⟩
          have hxb : (Machine.decode3Axes c dst.cStride h dst.hStride 1 0 j).2.2.2 < 2 * w :=
            lt_two_mul_of_div2_lt hL5
          rcases hFwd ⟨hL1, hL2, hL3, hxb⟩ with ⟨_, _, e3, hy', hc', _⟩
          exact hR ⟨hc', hy', e3 ▸ hL4, e3 ▸ hL5⟩
    · intro b
      unfold Machine.NeViewDstPort.inWrittenRow MemPort.inWrittenRow
      rw [hr3Eq]; dsimp only
      simp only [hIsL2, ↓reduceIte]
      by_cases hb : b < dst.base
      · simp only [hb, ↓reduceIte, Nat.not_le.mpr hb, decide_false, Bool.false_and]
      · simp only [hb, ↓reduceIte, Nat.le_of_not_lt hb, decide_true, Bool.true_and,
          Machine.NeViewDstPort.extent, MemPort.extent, hIsL2]; rfl
  | false =>
    simp only [hIsL2, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hRest hOrd
    rcases hRest with ⟨_, hHStDvd, hCStDvd, _, hAxisOk⟩
    have hOrdEq : dst.axisOrder = .hcn := by
      cases ho : dst.axisOrder <;> rw [ho] at hOrd <;> first | rfl | cases hOrd
    simp only [Machine.NeViewDstPort.orderedAxes, hOrdEq, Machine.neViewAxisOrderOk,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAxisOk
    rcases hAxisOk with ⟨⟨hOkH, hOkC⟩, _⟩
    let rowW := alignUp (2 * w) 64
    have hRowWGe : 2 * w ≤ rowW := alignUp64_ge (2 * w)
    have hRowWDvd : rowW % 64 = 0 := alignUp64_dvd (2 * w)
    let row := if h == 1 then rowW else dst.hStride
    let plane := if c == 1 then h * row else dst.cStride
    have hRowProps : rowW ≤ row ∧ row % 64 = 0 ∧ (if h > 1 then h * dst.hStride else rowW) = h * row ∧
        (h - 1) * dst.hStride = (h - 1) * row := by
      dsimp only [row]
      by_cases hh1 : h = 1
      · subst hh1
        simp only [beq_self_eq_true, ↓reduceIte, Nat.lt_irrefl, Nat.one_mul, Nat.sub_self, Nat.zero_mul]
        exact ⟨Nat.le_refl _, hRowWDvd, trivial, trivial⟩
      · have hgt : h > 1 := gt_one_of_pos_ne_one hh0 hh1
        simp only [beq_false_of_ne hh1, Bool.false_eq_true, ↓reduceIte, hgt]
        exact ⟨hOkH.resolve_left (Nat.not_le_of_gt hgt), hHStDvd, trivial, trivial⟩
    rcases hRowProps with ⟨hRowGeW, hRowDvd, hSpanEq, hHmul⟩
    have hPlaneProps : h * row ≤ plane ∧ plane % 64 = 0 ∧ (c - 1) * dst.cStride = (c - 1) * plane := by
      dsimp only [plane]
      by_cases hc1 : c = 1
      · subst hc1
        simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul]
        exact ⟨Nat.le_refl _, mul_mod_zero_of_right hRowDvd, trivial⟩
      · have hgt : c > 1 := gt_one_of_pos_ne_one hc0 hc1
        simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hSpanEq ▸ hOkC.resolve_left (Nat.not_le_of_gt hgt), hCStDvd, trivial⟩
    rcases hPlaneProps with ⟨hPlaneGe, hPlaneDvd, hCmul⟩
    have hr3Port : r3.port = { layout := .chw, base := dst.base, chanStride := plane, rowStride := row } := by
      simp only [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2, Bool.false_eq_true, ↓reduceIte, row, plane, rowW]
    have hr3Tgt : r3.target = dst.target := by
      simp only [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2, Bool.false_eq_true, ↓reduceIte]
    have hStr : memPortStridesOk r3.port c h w := by
      rw [hr3Port]; unfold memPortStridesOk
      exact ⟨hBaseMod, hRowDvd, hPlaneDvd, Nat.le_trans hRowWGe hRowGeW, hPlaneGe⟩
    have hExt : dst.extent 1 c h w = r3.port.extent c h w := by
      rw [hr3Port]
      simp only [Machine.NeViewDstPort.extent, hIsL2, Bool.false_eq_true, ↓reduceIte,
        MemPort.extent, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      rw [hHmul, hCmul]
    have hRowPos : 0 < row :=
      Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hw0) (Nat.le_trans hRowWGe hRowGeW)
    have hDecodeMatch := fun j =>
      decode3Axes_two_axis_iff (rawS1 := dst.cStride) (s1 := plane) (rawS2 := dst.hStride) (s2 := row)
        (nSt := dst.nStride) (j := j) hc0 hh0 hRowPos hRowGeW hPlaneGe
        (fun hc1 => by dsimp only [plane]; simp only [beq_false_of_ne (Nat.ne_of_gt hc1), Bool.false_eq_true, ↓reduceIte])
        (fun hh1 => by dsimp only [row]; simp only [beq_false_of_ne (Nat.ne_of_gt hh1), Bool.false_eq_true, ↓reduceIte])
    refine ⟨hStr, hr3Tgt, hNotIn, hExt, ?_, ?_⟩
    · intro b
      unfold Machine.NeViewDstPort.coordOf MemPort.coordOf; rw [hr3Port]
      by_cases hb : b < dst.base
      · simp only [hb, ↓reduceIte, Option.map_none]
      · simp only [hb, ↓reduceIte, Machine.NeViewDstPort.orderedAxes, hOrdEq,
          Machine.NeViewAxisOrder.unpack]
        generalize b - dst.base = j
        rcases hDecodeMatch j with ⟨hFwd, hBwd⟩
        by_cases hR : (j / plane < c ∧ j % plane / row < h ∧
            j % plane % row % 2 = 0 ∧ j % plane % row / 2 < w)
        · rcases hBwd ⟨hR.1, hR.2.1, Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hR.2.2.2) hRowWGe⟩ with ⟨hd1, hd2, hd3, hd4⟩
          have hd1z : (Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).1 = 0 := Nat.lt_one_iff.mp hd1
          simp only [hR, ↓reduceIte, Option.map_some, hd1z, hd2, hd3, hd4, Nat.zero_lt_one, and_self]
        · simp only [hR, ↓reduceIte, Option.map_none]
          apply ite_eq_right; rintro ⟨hL1, hL2, hL3, hL4, hL5⟩
          have hxb : (Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).2.2.2 < rowW :=
            Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hL5) hRowWGe
          rcases hFwd ⟨hL1, hL2, hL3, hxb⟩ with ⟨_, _, e3, hc', hy', _⟩
          exact hR ⟨hc', hy', e3 ▸ hL4, e3 ▸ hL5⟩
    · intro b
      unfold Machine.NeViewDstPort.inWrittenRow MemPort.inWrittenRow; rw [hr3Port]
      by_cases hb : b < dst.base
      · simp only [hb, ↓reduceIte, decide_true, Bool.true_or]
      · simp only [hb, hIsL2, Bool.false_eq_true, ↓reduceIte, Machine.NeViewDstPort.orderedAxes, hOrdEq]
        let j := b - dst.base
        rcases hDecodeMatch j with ⟨hFwd, hBwd⟩
        by_cases hR' : j / plane < c ∧ j % plane / row < h ∧ j % plane % row < rowW
        · have hInB : b < dst.base + alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 := by
            have hjLt := div_mod_lt_bound2 hR'.1 hR'.2.1 hR'.2.2
            have hExtEq : alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 =
                rowW + ((h - 1) * row + (c - 1) * plane) := by
              rw [Nat.add_assoc (2 * w),
                alignUp_add_dvd _ _ 64 (add_mod_zero_of_both (mul_mod_zero_of_right hRowDvd) (mul_mod_zero_of_right hPlaneDvd))]
            have hjLt' : j < alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 := by
              rw [hExtEq]
              simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hjLt
            have hle := Nat.le_of_not_lt hb
            simpa only [j, Nat.add_sub_of_le hle] using Nat.add_lt_add_left hjLt' dst.base
          have hInB' : ¬(b ≥ dst.base +
              ({ layout := .chw, base := dst.base, chanStride := plane, rowStride := row : MemPort }).extent c h w) :=
            Nat.not_le.mpr hInB
          rcases hBwd hR' with ⟨hd1, hd2, hd3, hd4⟩
          simp only [hInB', decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hd1, hd2, hd3, hd4, hR'.1, hR'.2.1, hR'.2.2, rowW, j, decide_true, Bool.and_self]
        · have hLFalse : (decide ((Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).1 < 1) &&
              decide ((Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).2.1 < c) &&
              decide ((Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).2.2.1 < h) &&
              decide ((Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).2.2.2 < alignUp (2 * w) 64)) = false :=
            Bool.eq_false_iff.mpr fun hLf => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hLf
              rcases hFwd ⟨hLf.1.1.1, hLf.1.1.2, hLf.1.2, hLf.2⟩ with ⟨_, _, _, hc', hy', hx'⟩
              exact hR' ⟨hc', hy', hx'⟩
          rw [hLFalse]
          have hRFalse : (decide (j / plane < c) && decide (j % plane / row < h) &&
              decide (j % plane % row < alignUp (2 * w) 64)) = false :=
            Bool.eq_false_iff.mpr fun hRf => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hRf
              exact hR' ⟨hRf.1.1, hRf.1.2, hRf.2⟩
          rw [hRFalse]
          cases (decide (b ≥ dst.base + ({ layout := .chw, base := dst.base, chanStride := plane, rowStride := row : MemPort }).extent c h w)) <;> rfl

private theorem neViewDstPort_toMemRegion3D_base (dst : Machine.NeViewDstPort) (c h w : Nat) :
    (dst.toMemRegion3D c h w).port.base = dst.base := by
  unfold Machine.NeViewDstPort.toMemRegion3D; cases dst.isL2 <;> rfl

theorem writeNeViewBuf_eq_writeBuf {st : ProgState} {dst : Machine.NeViewDstPort}
    {c h w : Nat} {val : Nat → Nat → Nat → Option UInt16}
    (hTgt : (dst.toMemRegion3D c h w).target = dst.target)
    (hExt : dst.extent 1 c h w = (dst.toMemRegion3D c h w).port.extent c h w)
    (hCoord : ∀ b, dst.coordOf 1 c h w b =
      ((dst.toMemRegion3D c h w).port.coordOf c h w b).map fun p => (0, p.1, p.2.1, p.2.2))
    (hInRow : ∀ b, dst.inWrittenRow 1 c h w b =
      (dst.toMemRegion3D c h w).port.inWrittenRow c h w
        ((dst.toMemRegion3D c h w).port.extent c h w) b) :
    st.writeNeViewBuf dst 1 c h w (fun _ ch y x => val ch y x) =
    st.writeBuf (dst.toMemRegion3D c h w).target (dst.toMemRegion3D c h w).port c h w val := by
  have hBase : dst.base = (dst.toMemRegion3D c h w).port.base :=
    (neViewDstPort_toMemRegion3D_base dst c h w).symm
  have hReg : ∀ buf,
      Machine.writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) (fun _ ch y x => val ch y x) =
      Machine.writeRegion buf (dst.toMemRegion3D c h w).port c h w
        ((dst.toMemRegion3D c h w).port.extent c h w) val := fun buf => by
    unfold Machine.writeNeViewDstRegion Machine.writeRegion
    rw [hBase, hExt]; congr 1; funext i
    rw [hCoord (2 * i.val), hInRow (2 * i.val)]
    cases (dst.toMemRegion3D c h w).port.coordOf c h w (2 * i.val) <;> rfl
  unfold ProgState.writeNeViewBuf ProgState.writeBuf; rw [hTgt]
  cases dst.target <;> simp only [hReg]

theorem decodeNeViewDstStage_none_of_l2 {target : Target} {ws : Array DecodedWrite}
    {dst : Machine.NeViewDstPort} {c w th : Nat} {ctrl : Machine.NeViewCtrl}
    {r? : Option L2Range}
    (hOk : Machine.decodeNeViewDstStage target ws dst c w th ctrl = .ok r?)
    (hL2 : dst.target = .l2) : r? = none := by
  unfold Machine.decodeNeViewDstStage at hOk; rw [hL2] at hOk; cases hOk; rfl

theorem validateDagNeViewCopy_sound_exact
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {dims : TensorDims} {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagNeViewCopy info out0 ws dims srcReg taskId = .ok (dstReg, stages)) :
    RegionValid dstReg dims ∧
    (dstReg.target ≠ .l2 →
      (dims.h = 1 → dstReg.port.rowStride = alignUp (2 * dims.w) 64) ∧
      (dims.c = 1 → dstReg.port.chanStride = dims.h * dstReg.port.rowStride)) ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dstReg dims st st' ∧
      TargetBufPreservedOutside dstReg dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagNeViewCopy at hVal
  refine ebind6 hVal fun _ dTup _ th ctrl _ hKnown hDims hDimsEq hTh hCtrl hNotT hVal1 => ?_; clear hVal
  rcases dTup with ⟨batchN, c, h, w⟩; dsimp only at hDimsEq hTh hCtrl hVal1
  have hKnown := requireNone_ok_dag hKnown
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hNotT : ctrl.transposeCW = false := by
    have h := guardOk_ok_dag hNotT
    cases hc : ctrl.transposeCW with | false => rfl | true => rw [hc] at h; cases h
  refine ebind6 hVal1 fun _ src _ dst _ _ hSrc2 hDecSrc hSrcEq hDecDst hOrd hOutMatch hVal2 => ?_; clear hVal1
  have hSrcEq := guardOk_ok_dag hSrcEq; have hOrd := guardOk_ok_dag hOrd
  have hOutMatch := guardOk_ok_dag hOutMatch
  refine ebind4 hVal2 fun _ srcStage? dstStage? uL2 hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hPure => ?_; clear hVal2
  cases uL2; cases hPure
  rcases decodeNeViewSrcPort_toMemRegion3D_props hDecSrc with ⟨hSrcTgt, hSrcOff⟩
  rcases decodeNeViewDstPort_toMemRegion3D_props hPos hDecDst hOrd with
    ⟨hDstStr, hDstTgt, hNotIn, hDstExt, hDstCoord, hDstInRow⟩
  have hDstV : RegionValid (dst.toMemRegion3D dims.c dims.h dims.w) dims :=
    ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  have hSingStr : (dst.toMemRegion3D dims.c dims.h dims.w).target ≠ .l2 →
      (dims.h = 1 → (dst.toMemRegion3D dims.c dims.h dims.w).port.rowStride = alignUp (2 * dims.w) 64) ∧
      (dims.c = 1 → (dst.toMemRegion3D dims.c dims.h dims.w).port.chanStride =
        dims.h * (dst.toMemRegion3D dims.c dims.h dims.w).port.rowStride) := fun hNotL2 => by
    have hIsL2F : dst.isL2 = false := by
      cases hl2 : dst.isL2 with
      | false => rfl
      | true =>
        exact absurd (by simp only [Machine.NeViewDstPort.toMemRegion3D, hl2, ↓reduceIte]) hNotL2
    exact ⟨fun hh1 => by
        simp only [Machine.NeViewDstPort.toMemRegion3D, hIsL2F, Bool.false_eq_true, ↓reduceIte,
          hh1, beq_self_eq_true],
      fun hc1 => by
        simp only [Machine.NeViewDstPort.toMemRegion3D, hIsL2F, Bool.false_eq_true, ↓reduceIte,
          hc1, beq_self_eq_true]⟩
  rcases memRegionEquiv_regionMatches hSrcEq hSrcM with ⟨srcBuf, hReadSrc3, hSrcElem3⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := hSrcTgt.symm ▸ hReadSrc3
  have hSrcElem : ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
      srcBuf.getD (src.offset 0 ch.val r.val col.val / 2) none = some (t ch r col) := fun ch r col => by
    rw [hSrcOff ch.val ch.isLt r.val r.isLt col.val col.isLt]; exact hSrcElem3 ch r col
  have hAllRead :
      ((List.range 1).all fun ni => (List.range dims.c).all fun ch =>
        (List.range dims.h).all fun y => (List.range dims.w).all fun x =>
          (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro ni hni ch hch y hy x hx
    rw [Nat.lt_one_iff.mp hni, hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩]; rfl
  obtain ⟨st', hWb3, hOuts', hDstM, hOutPres, hTgtPres, hFrame⟩ :=
    writeBuf_step_exact hOuts hDstV (hDstTgt.symm ▸ hNotIn) hOutMatch
      (fun ch r col => neNorm (t ch r col))
      (fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm)
      (fun ch r col => by rw [hSrcElem ch r col]; rfl)
  have hWb : st.writeNeViewBuf dst 1 dims.c dims.h dims.w
      (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) = .ok st' := by
    have hReg0 : ∀ buf,
        Machine.writeNeViewDstRegion buf dst 1 dims.c dims.h dims.w (dst.extent 1 dims.c dims.h dims.w)
          (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
        Machine.writeNeViewDstRegion buf dst 1 dims.c dims.h dims.w (dst.extent 1 dims.c dims.h dims.w)
          (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := fun buf => by
      unfold Machine.writeNeViewDstRegion; congr 1; funext i
      rw [hDstCoord (2 * i.val)]
      cases (dst.toMemRegion3D dims.c dims.h dims.w).port.coordOf dims.c dims.h dims.w (2 * i.val) <;> rfl
    have hNi0 :
        st.writeNeViewBuf dst 1 dims.c dims.h dims.w
          (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
        st.writeNeViewBuf dst 1 dims.c dims.h dims.w
          (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := by
      unfold ProgState.writeNeViewBuf; cases dst.target <;> simp only [hReg0]
    rw [hNi0, writeNeViewBuf_eq_writeBuf hDstTgt hDstExt hDstCoord hDstInRow]; exact hWb3
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : (dst.toMemRegion3D dims.c dims.h dims.w).target = .l2 →
      ∀ r ∈ stages',
        r.disjoint
          (L2Range.mk (dst.toMemRegion3D dims.c dims.h dims.w).port.base
            ((dst.toMemRegion3D dims.c dims.h dims.w).port.base +
              (dst.toMemRegion3D dims.c dims.h dims.w).port.extent dims.c dims.h dims.w)) = true := by
    intro hL23 r hr
    have hL2 : dst.target = .l2 := hDstTgt ▸ hL23
    have hDstNone := decodeNeViewDstStage_none_of_l2 hDecDstSt hL2
    clear hKnown hDims hTh hCtrl hNotT hSrc2 hDecSrc hSrcEq hDecDst hOrd hOutMatch hSrcDstDisj
      hDecSrcSt hSrcTgt hSrcOff hDstStr hNotIn hDstCoord hDstInRow hDstV hSingStr hReadSrc3
      hSrcElem3 hReadSrc hSrcElem hAllRead hWb3 hOuts' hDstM hOutPres hTgtPres hFrame hWb hPos hOuts hSrcM
    subst hDstNone; simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => rw [hss] at hr; cases hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      rw [neViewDstPort_toMemRegion3D_base, ← hDstExt]; rw [hss] at hL2Ok
      simp only [Machine.neViewL2Accesses, hL2, Option.map_some, Option.map_none,
        Option.toList_some, Option.toList_none, List.append_nil] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  have hTgtPres' : TargetBufPreservedOutside (dst.toMemRegion3D dims.c dims.h dims.w) dims st
      { st' with l2 := poisonRanges st'.l2 stages' } := fun buf buf' hRd hRd' hNotL2 b hbEv hCoord hRow =>
    hTgtPres buf buf' hRd (by
      cases ht : (dst.toMemRegion3D dims.c dims.h dims.w).target with
      | l2 => exact absurd ht hNotL2
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        simp only [ProgState.readBuf, ht] at hRd' ⊢; exact hRd')
      hNotL2 b hbEv hCoord hRow
  refine ⟨hDstV, hSingStr, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, hTgtPres',
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  clear hTgtPres' hDstStageDisj hFrame hTgtPres hOutPres hDstM hOuts' hWb3 hSrcElem hSrcElem3
    hReadSrc3 hSingStr hDstV hDstStr hDstTgt hNotIn hDstExt hDstCoord hDstInRow hSrcTgt hSrcOff
    hSrcEq hOrd hOutMatch hPos hOuts hSrcM
  unfold Machine.stepNeView
  rw [hKnown]; dsimp only
  apply except_bind_eq_ok hDims; dsimp only
  apply except_bind_eq_ok hTh; apply except_bind_eq_ok hCtrl
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;> (
    try (dsimp only; apply except_bne_eq_ok (checkDisabledSrc2_elim hSrc2 _ hs2))
    simp only [hNotT, Bool.false_eq_true, ↓reduceIte]
    exact except_bind_eq_ok hDecSrc <| except_bind_eq_ok hDecDst <| except_bind_eq_ok hSrcDstDisj <|
      except_bind_eq_ok hDecSrcSt <| except_bind_eq_ok hDecDstSt <| except_bind_eq_ok hL2Ok <|
      except_bind_eq_ok hReadSrc <| except_not_eq_ok hAllRead <| except_bind_eq_ok hWb rfl)

theorem validateDagNeViewCopy_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {dims : TensorDims} {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagNeViewCopy info out0 ws dims srcReg taskId = .ok (dstReg, stages)) :
    RegionValid dstReg dims ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dstReg dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  obtain ⟨hDstV, _, st', hStep, hOuts', hDstM, hOutPres, _, hFrame⟩ :=
    validateDagNeViewCopy_sound_exact hPos hOuts hSrcM hVal
  exact ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩

theorem validateDagViewCopy_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hNorm : TensorNormed dims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagViewCopy info out0 task dims srcReg taskId = .ok (dst, stages)) :
    RegionValid dst dims ∧
    ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims t ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagViewCopy at hVal
  refine ebind hVal fun _ hNodupB hVal1 => ?_; clear hVal
  have hNodupB := guardOk_ok_dag hNodupB
  have hFunEq : (fun ch r col => neNorm (t ch r col)) = t :=
    funext fun ch => funext fun r => funext fun col => hNorm ch r col
  by_cases hView : (classifyTask task == .neView) = true
  · simp only [hView, ↓reduceIte] at hVal1
    have hCls : classifyTask task = .neView := taskKind_eq_of_beq hView
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hVal1
    rw [hFunEq] at hDstM
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  · simp only [hView] at hVal1
    refine ebind6 hVal1 fun _ _ _ _ _ _ hClsRaw hDwReg hDwDec hPgi hNcReg hKindDec hVal2 => ?_; clear hVal1
    have hCls : classifyTask task = .neAct := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
    have hPgi := beq_iff_eq.mp (guardOk_ok_dag hPgi)
    refine ebind6 hVal2 fun _ _ _ _ _ _ hWideDec hNcOk hNtReg hOcgDec hOcg hOpReg hVal3 => ?_; clear hVal2
    have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    have hOcg := beq_iff_eq.mp (guardOk_ok_dag hOcg)
    refine ebind6 hVal3 fun _ _ _ _ _ _ hNoShDec hReluDec hLutDec hBits hScReg hScDec hVal4 => ?_; clear hVal3
    have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨⟨hNoSh, hLut0⟩, hRelu0⟩
    refine ebind hVal4 fun _ hSc hOne => ?_; clear hVal4
    have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
    rw [hFunEq] at hDstM
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    clear hFrame hOutPres hDstM hOuts' hDstV hOne hFunEq hPos hNorm hOuts hSrcM hView hClsRaw
    unfold Machine.stepTask; dsimp only
    apply except_not_eq_ok hNodupB; rw [hCls]; dsimp only
    apply except_bind_eq_ok hDwReg; apply except_bind_eq_ok hDwDec; apply except_bne_eq_ok hPgi
    apply except_bind_eq_ok hNcReg; apply except_bind_eq_ok hKindDec; apply except_bind_eq_ok hWideDec
    rw [hNcOk.1, hNcOk.2, bne_self_eq_false, Bool.or_self, ite_eq_right Bool.false_ne_true]
    apply except_bind_eq_ok hNtReg; apply except_bind_eq_ok hOcgDec; apply except_bne_eq_ok hOcg
    apply except_bind_eq_ok hOpReg; apply except_bind_eq_ok hNoShDec
    apply except_bind_eq_ok hReluDec; apply except_bind_eq_ok hLutDec
    rw [hRelu0, hLut0, show ((0 : UInt32) == 1) = false from rfl, Bool.and_self, ite_eq_right Bool.false_ne_true]
    apply except_bind_eq_ok hScReg; apply except_bind_eq_ok hScDec
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact except_bne_eq_ok hNoSh <| except_bne_eq_ok hSc hStep

theorem liveStateMatch_after_step
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {outId : ValueId} {outDims : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 outDims} {isNormed : Bool}
    (hInv : LiveStateMatch out0 vEnv loc st) (hFresh : lookupDagVal vEnv outId = none)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hDstV : RegionValid dst outDims)
    (hDstM : RegionMatches st' dst outDims outT)
    (hNorm : isNormed = true → TensorNormed outDims outT)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst outDims liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst outDims taskId loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ()) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, dst, outDims, isNormed) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) st' := by
  refine ⟨hOuts', ?_⟩
  intro v reg d normed hm
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq
    exact ⟨hDstV, outT, by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hDstM, hNorm⟩
  · have hmLoc := (List.mem_filter.mp hm').1
    rcases hInv.2 v reg d normed hmLoc with ⟨hRegV, t, htLookup, hRegM, hRegN⟩
    have hDisj := checkDisjointAll_elim hDisjAll v reg d normed hmLoc
    have hStDisj := checkStageDisjointAll_elim hStageAll v reg d normed hmLoc
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    exact ⟨hRegV, t,
      by simp only [lookupDagVal, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup],
      hFrame reg d t hRegV hRegM hDisj hStDisj, hRegN⟩

theorem lookupDagVal_none_of_shape_none {sEnv : List (ValueId × TensorDims)}
    {vEnv : DagEnv} {v : ValueId}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hNone : lookupShape sEnv v = none) : lookupDagVal vEnv v = none := by
  have h := hDom v; rw [hNone] at h
  cases hl : lookupDagVal vEnv v with
  | none => rfl
  | some _ => rw [hl] at h; cases h


end Vane.Proofs
