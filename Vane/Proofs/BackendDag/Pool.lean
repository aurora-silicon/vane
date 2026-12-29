module

import all Vane.Backend.ValidateDag
import Vane.Proofs.MachinePortHelpers
public import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.BackendDag.Core

public section

/-!
# Soundness of Verified Pooling Validators (`validateDagPePool_sound`, `validateDagNePool_sound`)

Proves single-task soundness of `validateDagPePool` and `validateDagNePool` against
`Vane.Spec.Machine.stepPePool` and `Vane.Spec.Machine.stepNePool`, together with
`evalPePoolPixel_congr` and `evalNePoolPixel_congr`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine
open Vane.Proofs.MachinePortHelpers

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

private theorem ebind5 {α β γ δ ε ζ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {m5 : α → β → γ → δ → Except String ε}
    {f : α → β → γ → δ → ε → Except String ζ} {r : ζ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => m5 a b c d >>= fun e => f a b c d e) = .ok r)
    (k : ∀ a b c d e, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → m5 a b c d = .ok e → f a b c d e = .ok r → P) : P :=
  ebind h fun a h1 h => ebind4 h fun b c d e h2 h3 h4 h5 h => k a b c d e h1 h2 h3 h4 h5 h

private theorem ebind6 {α β γ δ ε ζ η : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {m5 : α → β → γ → δ → Except String ε}
    {m6 : α → β → γ → δ → ε → Except String ζ} {f : α → β → γ → δ → ε → ζ → Except String η} {r : η}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => m5 a b c d >>= fun e => m6 a b c d e >>= fun g => f a b c d e g) = .ok r)
    (k : ∀ a b c d e g, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → m5 a b c d = .ok e → m6 a b c d e = .ok g → f a b c d e g = .ok r → P) : P :=
  ebind3 h fun a b c h1 h2 h3 h => ebind3 h fun d e g h4 h5 h6 h => k a b c d e g h1 h2 h3 h4 h5 h6 h

private theorem pePoolKind_eq_of_beq {a b : PePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg e1 => cases b with | avg e2 => exact congrArg _ (beq_iff_eq.mp (show (e1 == e2) = true from h)) | _ => cases h

private theorem nePoolKind_eq_of_beq {a b : NePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg s1 => cases b with | avg s2 => exact congrArg _ (beq_iff_eq.mp (show (s1 == s2) = true from h)) | _ => cases h

private theorem poolBound_iff {dim k s pad outLen o kk : Nat}
    (_hPad : pad < k) (ho : o < outLen) (hkk : kk < k) :
    (0 ≤ ((o * s + kk : Nat) : Int) - (pad : Int) ∧
      ((o * s + kk : Nat) : Int) - (pad : Int) < ((min dim ((outLen - 1) * s + k - pad) : Nat) : Int)) ↔
    (0 ≤ ((o * s + kk : Nat) : Int) - (pad : Int) ∧
      ((o * s + kk : Nat) : Int) - (pad : Int) < (dim : Int)) :=
  ⟨fun ⟨h0, hlt⟩ => ⟨h0, Int.lt_of_lt_of_le hlt (Int.ofNat_le.mpr (Nat.min_le_left _ _))⟩,
   fun ⟨h0, hlt⟩ => ⟨h0,
     let hPadLe : pad ≤ o * s + kk := Int.ofNat_le.mp (Int.le_of_sub_nonneg h0)
     Int.ofNat_sub hPadLe ▸ Int.ofNat_lt.mpr (Nat.lt_min.mpr
       ⟨Int.ofNat_lt.mp (Int.ofNat_sub hPadLe ▸ hlt),
        Nat.sub_lt_sub_right hPadLe (add_lt_of_le_lt (mul_le_pred_mul ho) hkk)⟩)⟩⟩

private theorem pool_src_ready {st : ProgState} {srcReg src : MemRegion}
    {inDims : TensorDims} {hin win : Nat} {t : Tensor UInt16 inDims}
    (hSrcM : RegionMatches st srcReg inDims t)
    (hSrcEq : memRegionEquiv { c := inDims.c, h := hin, w := win } src srcReg = true)
    (hHinLe : hin ≤ inDims.h) (hWinLe : win ≤ inDims.w) :
    ∃ srcBuf,
      st.readBuf src.target = .ok srcBuf ∧
      (∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
        srcBuf.getD (src.port.offset ch y x / 2) none =
          some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩)) ∧
      Machine.allCoords inDims.c hin win
        (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true := by
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩) := fun ch hch y hy x hx => by
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩
  exact ⟨srcBuf, by rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0, hElem,
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by rw [hElem ch hch y hy x hx]; rfl⟩

private theorem pool_write_finish
    {info : HwxInfo} {ws : Array DecodedWrite} {src dst : MemRegion} {inDims outDims : TensorDims}
    {hin win : Nat} {srcStage? dstStage? : Option L2Range}
    {out0 : ValidatedSurface} {st : ProgState} {outT : Tensor UInt16 outDims}
    {stepFn : ProgState → Except String ProgState} {val : Nat → Nat → Nat → Option UInt16}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDecDst : decodeResMemPort info ws outDims.c outDims.h outDims.w "result port" = .ok dst)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hDstL2None : dst.target = .l2 → dstStage? = none)
    (hL2Ok : checkIntraTaskL2 (poolL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w srcStage? dstStage?) = .ok ())
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hStep : ∀ st', st.writeBuf dst.target dst.port outDims.c outDims.h outDims.w val = .ok st' →
      stepFn st = .ok { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) })
    (hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      val ch.val oy.val ox.val = some (outT ch oy ox)) :
    let stages := srcStage?.toList ++ dstStage?.toList
    RegionValid dst outDims ∧
    ∃ st', stepFn st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  rcases decodeResMemPort_props_dag hDecDst with ⟨hDstStr, hNotIn⟩
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT val hPixelEq
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := hDstL2None hL2
    subst hDstNone; simp only [Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => rw [hss] at hr; cases hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : poolL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp only [poolL2Accesses, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
          List.append_nil, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (by unfold l2AccessOfRegion; rw [hL2]; exact List.mem_singleton_self _ :
          L2Access.mk ⟨dst.port.base, dst.port.base + dst.port.extent outDims.c outDims.h outDims.w⟩ true ∈
            (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList) (Or.inl rfl)
  exact ⟨hDstV, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    hStep st' hWb, hOuts', regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

theorem evalPePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalPePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalPePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox :=
  MachinePortHelpers.evalPePoolPixel_congr hBoundY hBoundX hRead

theorem evalNePoolPixel_congr
    {hin1 win1 hin2 win2 kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16} {ch oy ox : Nat}
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ y < hin1, ∀ x < win1, readIn1 ch y x = readIn2 ch y x) :
    evalNePoolPixel hin1 win1 kh kw sy sx pt pl kind readIn1 ch oy ox =
    evalNePoolPixel hin2 win2 kh kw sy sx pt pl kind readIn2 ch oy ox :=
  MachinePortHelpers.evalNePoolPixel_congr hBoundY hBoundX hRead

private theorem pool_decode_tail {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {isNe : Bool} {inDims : TensorDims} {cin hin win cout hout wout kh sy pt th : Nat}
    {expSrc dst : MemRegion} {stages : List L2Range} {m1 m2 m3 m4 : String} {P : Prop}
    (h : (do
      let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port"
      guardOk (memRegionEquiv { c := cin, h := hin, w := win } src expSrc) m1
      guardOk (match src.target with | .l2 => hin == inDims.h && win == inDims.w | _ => true) m2
      let d ← Machine.decodeResMemPort info ws cout hout wout "result port"
      guardOk (match d.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) m3
      Machine.checkSrcDstDisjoint src cin hin win d cout hout wout m4
      let srcStage? ← Machine.decodePoolSrcStage ws isNe src hin kh sy pt hout th "source port"
      let dstStage? ← Machine.decodeResStage ws isNe d cout wout th "result port"
      Machine.checkIntraTaskL2 (Machine.poolL2Accesses src cin hin win d cout hout wout srcStage? dstStage?)
      pure (d, srcStage?.toList ++ dstStage?.toList)) = .ok (dst, stages))
    (k : ∀ (src : MemRegion) (srcStage? dstStage? : Option L2Range),
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg" regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride cin hin win "source port" = .ok src →
      memRegionEquiv { c := cin, h := hin, w := win } src expSrc = true →
      decodeResMemPort info ws cout hout wout "result port" = .ok dst →
      (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true →
      checkSrcDstDisjoint src cin hin win dst cout hout wout m4 = .ok () →
      decodePoolSrcStage ws isNe src hin kh sy pt hout th "source port" = .ok srcStage? →
      decodeResStage ws isNe dst cout wout th "result port" = .ok dstStage? →
      checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok () →
      stages = srcStage?.toList ++ dstStage?.toList → P) : P :=
  ebind6 h fun src _ _ dst' _ _ hDecSrc hSrcEq _ hDecDst hOutMatch hDisj hRest =>
    ebind3 hRest fun srcStage? dstStage? _ hDecSrcSt hDecDstSt hL2Ok hPure => by
      cases hPure
      exact k src srcStage? dstStage? hDecSrc (guardOk_ok_dag hSrcEq) hDecDst (guardOk_ok_dag hOutMatch)
        hDisj hDecSrcSt hDecDstSt hL2Ok rfl

private theorem pool_readIn_eq {inDims outDims : TensorDims} {hin win : Nat}
    {t : Tensor UInt16 inDims} {srcBuf : Surface UInt16} {src : MemRegion}
    (hCC : outDims.c = inDims.c) (hHinLe : hin ≤ inDims.h) (hWinLe : win ≤ inDims.w)
    (hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩))
    (ch : Fin outDims.c) {y x : Nat} (hy : y < hin) (hx : x < win) :
    (srcBuf.getD (src.port.offset ch.val y x / 2) none).getD 0x0000 =
      if hc : ch.val < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch.val, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000 := by
  have hchIn : ch.val < inDims.c := hCC ▸ ch.isLt
  rw [hSrcElem ch.val hchIn y hy x hx, Option.getD_some]
  simp only [hchIn, Nat.lt_of_lt_of_le hy hHinLe, Nat.lt_of_lt_of_le hx hWinLe, and_self, ↓reduceDIte]

theorem validateDagPePool_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : PePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCC : outDims.c = inDims.c) (hPt : pt < kh) (hPl : pl < kw)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagPePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepPePool info ws st = .ok st' ∧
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
  unfold validateDagPePool at hVal
  refine ebind3 hVal fun _ dTuple _ hKnown hDims hDimsEq hVal1 => ?_; clear hVal
  have hKnown := requireNone_ok_dag hKnown
  rcases dTuple with ⟨cin, hin, win, cout, hout, wout⟩; dsimp only at hDimsEq hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  refine ebind5 hVal1 fun tgtCfg _ peComW mode _ hTgtReg hTgt0 hPeComReg hModeDec hModeEq hVal2 => ?_; clear hVal1
  have hTgt0 := beq_iff_eq.mp (guardOk_ok_dag hTgt0); have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
  refine ebind6 hVal2 fun cfgTuple _ th _ dKind _ hCfg hCfgEq hTh hSrc2 hKindDec hKindEq hVal3 => ?_; clear hVal2
  rcases cfgTuple with ⟨dkh, dkw, dsy, dsx, dpt, dpl⟩; dsimp only at hCfgEq hVal3
  have hCfgEq := guardOk_ok_dag hCfgEq; simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  have hKindEq : dKind = kind := pePoolKind_eq_of_beq (guardOk_ok_dag hKindEq); subst dKind
  refine pool_decode_tail hVal3 fun src srcStage? dstStage? hDecSrc hSrcEq hDecDst hOutMatch hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hStEq => ?_
  clear hVal3; subst hStEq
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ Nat.min_le_left _ _
  have hWinLe : win ≤ inDims.w := hWinEq ▸ Nat.min_le_left _ _
  obtain ⟨srcBuf, hReadSrc, hSrcElem, hAllRead⟩ := pool_src_ready hSrcM hSrcEq hHinLe hWinLe
  refine pool_write_finish
    (val := fun ch oy ox => some (evalPePoolPixel hin win kh kw sy sx pt pl kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) ch oy ox))
    hOutPos hDecDst hOutMatch (decodeResStage_none_of_l2 hDecDstSt) hL2Ok hOuts
    (fun st' hWb => by
      unfold Machine.stepPePool
      simp only [hKnown, hDims, hTgtReg, hTgt0, hPeComReg, hModeDec, hModeEq, hCfg, hTh, hKindDec,
        hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
        bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hWb]
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none => rfl
      | some s2 => simp only [checkDisabledSrc2_elim hSrc2 s2 hs2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
    (fun ch oy ox => congrArg some <| evalPePoolPixel_congr
      (fun ky hky => hHinEq.symm ▸ poolBound_iff hPt oy.isLt hky)
      (fun kx hkx => hWinEq.symm ▸ poolBound_iff hPl ox.isLt hkx)
      (fun _ hy _ hx => pool_readIn_eq hCC hHinLe hWinLe hSrcElem ch hy hx))

theorem validateDagNePool_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {kind : NePoolKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCC : outDims.c = inDims.c) (hPt : pt < kh) (hPl : pl < kw)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNePool info out0 taskId ws inDims outDims kh kw sy sx pt pl kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNePool info ws st = .ok st' ∧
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
  unfold validateDagNePool at hVal
  refine ebind5 hVal fun _ dTuple _ cfgTuple _ hKnown hDims hDimsEq hCfg hCfgEq hVal1 => ?_; clear hVal
  have hKnown := requireNone_ok_dag hKnown
  rcases dTuple with ⟨cin, hin, win, cout, hout, wout⟩
  rcases cfgTuple with ⟨dkh, dkw, dsy, dsx, dpt, dpl⟩; dsimp only at hDimsEq hCfgEq hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  have hCfgEq := guardOk_ok_dag hCfgEq; simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  refine ebind6 hVal1 fun dwW pgi _ neComW nKind wide3x3 hDwReg hPgiDec hPgi1 hNeComReg hKindDec hWideDec hVal2 => ?_; clear hVal1
  have hPgi1 := beq_iff_eq.mp (guardOk_ok_dag hPgi1)
  refine ebind4 hVal2 fun _ neTileW ocg _ hNcOk hNeTileReg hOcgDec hOcg0 hVal3 => ?_; clear hVal2
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩; have hOcg0 := beq_iff_eq.mp (guardOk_ok_dag hOcg0)
  refine ebind4 hVal3 fun th _ dKind _ hTh hSrc2 hKindDec2 hKindEq hVal4 => ?_; clear hVal3
  have hKindEq : dKind = kind := nePoolKind_eq_of_beq (guardOk_ok_dag hKindEq); subst dKind
  refine pool_decode_tail hVal4 fun src srcStage? dstStage? hDecSrc hSrcEq hDecDst hOutMatch hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hStEq => ?_
  clear hVal4; subst hStEq
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ Nat.min_le_left _ _
  have hWinLe : win ≤ inDims.w := hWinEq ▸ Nat.min_le_left _ _
  obtain ⟨srcBuf, hReadSrc, hSrcElem, hAllRead⟩ := pool_src_ready hSrcM hSrcEq hHinLe hWinLe
  refine pool_write_finish
    (val := fun ch oy ox => some (evalNePoolPixel hin win kh kw sy sx pt pl kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) ch oy ox))
    hOutPos hDecDst hOutMatch (decodeResStage_none_of_l2 hDecDstSt) hL2Ok hOuts
    (fun st' hWb => by
      unfold Machine.stepNePool
      simp only [hKnown, hDims, hCfg, hDwReg, hPgiDec, hPgi1, hNeComReg, hKindDec, hWideDec,
        hNeTileReg, hOcgDec, hOcg0, hTh, hKindDec2, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb]
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none => rfl
      | some s2 => simp only [checkDisabledSrc2_elim hSrc2 s2 hs2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
    (fun ch oy ox => congrArg some <| evalNePoolPixel_congr
      (fun ky hky => hHinEq.symm ▸ poolBound_iff hPt oy.isLt hky)
      (fun kx hkx => hWinEq.symm ▸ poolBound_iff hPl ox.isLt hkx)
      (fun _ hy _ hx => pool_readIn_eq hCC hHinLe hWinLe hSrcElem ch hy hx))

end Vane.Proofs
