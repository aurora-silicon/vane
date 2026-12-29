module

import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
public import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.BackendDag.Core

public section

/-!
# Soundness of Verified NE Convolution Validator (`validateDagNeConv_sound`)

Proves single-task soundness of `validateDagNeConv` against `Vane.Spec.Machine.stepNeConv`,
together with conv-specific helper lemmas (`convPhaseTapSlots_mem_lt`, `evalNeConvPixel_congr`,
`weightsMatch_macProd`, and `convHinReg`/`convWinReg` crop-equivalence bounds).
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Backend.ValidatePe
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine

private theorem except_ok_bind {ε α β : Type} {x : Except ε α} {a : α} {f : α → Except ε β}
    (hx : x = .ok a) : (x >>= f) = f a := by
  rw [hx]; rfl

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

theorem convPhaseTapSlots_mem_lt {kh kw sy sx tp : Nat}
    (hMem : some tp ∈ (convPhaseTapSlots kh kw sy sx).toList) :
    tp / kw < kh ∧ tp % kw < kw ∧ tp < kh * kw :=
  MachinePortHelpers.convPhaseTapSlots_mem_lt hMem

/-- Congruence lemma for `evalNeConvPixel`, bridging cropped hardware extents (`hinReg`/`winReg`),
    `zeroNormF16` sparse weights, `ProgState` buffer reads, `Tensor UInt16`, and `TensorVal UInt16`. -/
theorem evalNeConvPixel_congr
    {hin1 win1 hin2 win2 cinW kh kw sy sx pt pl : Nat} {isDw : Bool}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    {weightAt1 weightAt2 : Nat → Nat → Nat → UInt16}
    {biasAt1 biasAt2 : Nat → UInt16}
    {oc oy ox : Nat}
    (hBias : biasAt1 oc = biasAt2 oc)
    (hWeight : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (weightAt1 oc ci tp) = macProd x (weightAt2 oc ci tp))
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ ci < cinW, ∀ y < hin1, ∀ x < win1,
      readIn1 (if isDw then oc else ci) y x = readIn2 (if isDw then oc else ci) y x) :
    evalNeConvPixel hin1 win1 cinW kh kw sy sx pt pl isDw readIn1 weightAt1 biasAt1 oc oy ox =
    evalNeConvPixel hin2 win2 cinW kh kw sy sx pt pl isDw readIn2 weightAt2 biasAt2 oc oy ox :=
  MachinePortHelpers.evalNeConvPixel_congr_gen hBias hWeight hBoundY hBoundX (fun h => by cases h) hRead

/-- Generalized congruence lemma for `evalNeConvPixel` supporting both zero-padding (`edgePad = false`)
    and edge-replicate clamping (`edgePad = true`). -/
theorem evalNeConvPixel_congr_gen
    {hin1 win1 hin2 win2 cinW kh kw sy sx pt pl : Nat} {isDw edgePad : Bool}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    {weightAt1 weightAt2 : Nat → Nat → Nat → UInt16}
    {biasAt1 biasAt2 : Nat → UInt16}
    {oc oy ox : Nat}
    (hBias : biasAt1 oc = biasAt2 oc)
    (hWeight : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (weightAt1 oc ci tp) = macProd x (weightAt2 oc ci tp))
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hEdgeDims : edgePad = true → hin1 = hin2 ∧ win1 = win2 ∧ 0 < hin1 ∧ 0 < win1)
    (hRead : ∀ ci < cinW, ∀ y < hin1, ∀ x < win1,
      readIn1 (if isDw then oc else ci) y x = readIn2 (if isDw then oc else ci) y x) :
    evalNeConvPixel hin1 win1 cinW kh kw sy sx pt pl isDw readIn1 weightAt1 biasAt1 oc oy ox edgePad =
    evalNeConvPixel hin2 win2 cinW kh kw sy sx pt pl isDw readIn2 weightAt2 biasAt2 oc oy ox edgePad :=
  MachinePortHelpers.evalNeConvPixel_congr_gen hBias hWeight hBoundY hBoundX
    (fun h => let p := hEdgeDims h; ⟨p.1, p.2.1⟩) hRead

private theorem macProd_zeroNorm (x w : UInt16) : macProd x (zeroNormF16 w) = macProd x w := by
  unfold zeroNormF16
  cases hz : ((w &&& 0x7fff) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]; unfold macProd
    simp only [hz, Bool.or_true, show (((0 : UInt16) &&& 0x7fff) == 0) = true from rfl, ↓reduceIte]

private theorem weightsMatch_macProd {a b : Array UInt16} (h : weightsMatch a b = true)
    (idx : Nat) (x : UInt16) : macProd x (a.getD idx 0x0000) = macProd x (b.getD idx 0x0000) := by
  unfold weightsMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨hsz, hall⟩
  by_cases hi : idx < a.size
  · rw [← macProd_zeroNorm x (a.getD idx 0x0000), hall idx hi, macProd_zeroNorm]
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi),
      Array.getElem?_eq_none (hsz ▸ Nat.le_of_not_lt hi)]

private theorem convDimReg_le (n k s p o : Nat) (edgePad : Bool) :
    (if s == 1 || edgePad then n else min n ((o - 1) * s + alignUp k s - p)) ≤ n := by
  cases (s == 1 || edgePad)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.min_le_left _ _
  · simp only [↓reduceIte]; exact Nat.le_refl _

private theorem convDimReg_bound_iff {n k s p o idx tap : Nat} {edgePad : Bool}
    (hs : s = 1 ∨ s = 2) (ho : idx < o) (hk : tap < k) :
    (0 ≤ ((idx * s + tap : Nat) : Int) - (p : Int) ∧
      ((idx * s + tap : Nat) : Int) - (p : Int) <
        (((if s == 1 || edgePad then n else min n ((o - 1) * s + alignUp k s - p)) : Nat) : Int)) ↔
    (0 ≤ ((idx * s + tap : Nat) : Int) - (p : Int) ∧
      ((idx * s + tap : Nat) : Int) - (p : Int) < (n : Int)) := by
  cases edgePad with
  | true => simp only [Bool.or_true, ↓reduceIte]
  | false =>
    rcases hs with rfl | rfl
    · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
    · simp only [show ((2 : Nat) == 1) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun ⟨h0, hlt⟩ => ⟨h0, Int.lt_of_lt_of_le hlt (Int.ofNat_le.mpr (Nat.min_le_left _ _))⟩,
        fun ⟨h0, hlt⟩ => ⟨h0,
          let hPLe : p ≤ idx * 2 + tap := Int.ofNat_le.mp (Int.le_of_sub_nonneg h0)
          Int.ofNat_sub hPLe ▸ Int.ofNat_lt.mpr (Nat.lt_min.mpr
            ⟨Int.ofNat_lt.mp (Int.ofNat_sub hPLe ▸ hlt),
             Nat.sub_lt_sub_right hPLe
               (add_lt_of_le_lt (mul_le_pred_mul ho) (Nat.lt_of_lt_of_le hk (alignUp_ge k 2)))⟩)⟩⟩

private theorem decodeNeConvDims_hin_win_pos {ws : Array DecodedWrite}
    {cin hin win cout hout wout : Nat}
    (h : Machine.decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < hin ∧ 0 < win :=
  let p := decodeNeConvDims_pos h; ⟨p.2.1, p.2.2.1⟩

private theorem expectedLutConfig_preScale {actOp : NeActOpDesc} {tbl : LutTable}
    {preSc : UInt16} {sh? : Option UInt16}
    (h : expectedLutConfig? actOp = some (tbl, preSc, sh?)) : preSc = actOp.preScale := by
  cases actOp <;>
    simp only [expectedLutConfig?, expectedPwlLut?, Option.map_none, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, NeActOpDesc.preScale] at h ⊢
  all_goals first | exact h.2.1.symm | cases h

private theorem checkDagNeConvAct_sound {taskId : Nat} {kern : DecodedNeConvKernel}
    {act : ConvActDesc} (hActV : act.Valid) (hActOk : checkDagNeConvAct taskId kern act = .ok ()) :
    ∀ u : UInt16, neConvPostOp kern.relu kern.lut? kern.neScale u = act.eval u := by
  intro u; unfold checkDagNeConvAct at hActOk
  cases act with
  | none =>
    have h := guardOk_ok_dag hActOk; simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2, Bool.false_eq_true, ↓reduceIte]
  | relu =>
    have h := guardOk_ok_dag hActOk; simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2, ↓reduceIte]
  | lut actOp =>
    exact ebind hActOk fun cfg hExpCfg hLutCheck => by
      rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
      have h := guardOk_ok_dag hLutCheck; simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [neConvPostOp, ConvActDesc.eval, h.1.2, h.2]
      exact lutTable_eval_eq_opPostConv hActV.1 (requireSome_ok_dag hExpCfg) u

private theorem checkDagNeConvAct_neScale_one {taskId : Nat} {kern : DecodedNeConvKernel}
    {act : ConvActDesc} (hActOk : checkDagNeConvAct taskId kern act = .ok ())
    (hActSup : act.quantSupported false = true) : kern.neScale = fp16OneBits.toUInt16 := by
  unfold checkDagNeConvAct at hActOk
  cases act with
  | none | relu =>
    have h := guardOk_ok_dag hActOk; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  | lut actOp =>
    exact ebind hActOk fun cfg hExpCfg hLutCheck => by
      rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
      have h := guardOk_ok_dag hLutCheck; simp only [Bool.and_eq_true, beq_iff_eq] at h
      unfold ConvActDesc.quantSupported at hActSup
      simp only [Bool.and_eq_true, Bool.false_or, beq_iff_eq] at hActSup
      exact h.2.trans ((expectedLutConfig_preScale (requireSome_ok_dag hExpCfg)).trans hActSup.2)

private theorem neConv_dstStageDisj {ws : Array DecodedWrite}
    {src dst : MemRegion} {cin hin win cout outH outW f effOcg fat th hx vy : Nat}
    {srcStage? dstStage? : Option L2Range}
    (hDecDstSt : decodeNeConvResStage ws dst f effOcg fat th "result port" hx vy = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout outH outW srcStage? dstStage?) = .ok ()) :
    dst.target = .l2 →
      ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout outH outW } = true := by
  intro hL2 r hr
  have hDstNone : dstStage? = none := by
    unfold decodeNeConvResStage at hDecDstSt; rw [hL2] at hDecDstSt
    simp only [pure, Except.pure, Except.ok.injEq] at hDecDstSt; exact hDecDstSt.symm
  subst hDstNone; simp only [Option.toList_none, List.append_nil] at hr
  cases hss : srcStage? with
  | none => rw [hss] at hr; cases hr
  | some s =>
    simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
    have hSplit : neConvL2Accesses src cin hin win dst cout outH outW (some r) none =
        ((l2AccessOfRegion src cin hin win false).toList ++ [L2Access.mk r true]) ++
        (l2AccessOfRegion dst cout outH outW true).toList := by
      simp only [neConvL2Accesses, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
        List.append_nil, List.append_assoc]
    rw [hss, hSplit] at hL2Ok
    exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
      (by unfold l2AccessOfRegion; rw [hL2]; exact List.mem_singleton_self _ :
        L2Access.mk ⟨dst.port.base, dst.port.base + dst.port.extent cout outH outW⟩ true ∈
          (l2AccessOfRegion dst cout outH outW true).toList) (Or.inl rfl)

private theorem neConv_src_ready {st : ProgState} {srcReg src : MemRegion}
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

private structure NeConvTail (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (src dst : MemRegion) (cin hin win cout hout outH outW kh kw sy sx pt th f effOcg fat hx vy : Nat)
    (srcStage? dstStage? : Option L2Range) (stages : List L2Range) : Prop where
  hDecDst : decodeResMemPort info ws cout outH outW "result port" = .ok dst
  hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true
  hDisj : checkSrcDstDisjoint src cin hin win dst cout outH outW "NE conv task" = .ok ()
  hSrcSt : decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port" = .ok srcStage?
  hDstSt : decodeNeConvResStage ws dst f effOcg fat th "result port" hx vy = .ok dstStage?
  hL2 : checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout outH outW srcStage? dstStage?) = .ok ()
  hStages : stages = srcStage?.toList ++ dstStage?.toList

private theorem neConv_decode_regs {hwx : ByteArray} {info : HwxInfo} {ws : Array DecodedWrite}
    {totalTasks taskId cin cout hout kh kw sy sx hx vy : Nat} {isDw : Bool}
    {msg : String} {β : Type} {r : β} {P : Prop}
    {cont : Nat → UInt32 → UInt32 → UInt32 → UInt32 → DecodedNeConvKernel → Except String β}
    (h : (do
      let th ← Machine.decodeTh ws hout
      checkDisabledSrc2 ws
      let neComW ← Machine.reg ws regNeCommon "neCommon"
      let kindV ← decodeFieldChecked neCommonLayout neComW "kind"
      let wideV ← decodeFieldChecked neCommonLayout neComW "wide3x3"
      guardOk (kindV == 0 && wideV == 0) msg
      let fU32 ← decodeFieldChecked neCommonLayout neComW "F"
      let neTileW ← Machine.reg ws regNeTile "neTile"
      let ocgU32 ← decodeFieldChecked neTileLayout neTileW "ocg"
      let fatU32 ← decodeFieldChecked neTileLayout neTileW "fat"
      let wuU32 ← decodeFieldChecked neTileLayout neTileW "WU"
      checkDagNeConvDw ws taskId cin cout kh kw sy sx ocgU32.toNat isDw
      let kern ← Machine.decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
        cin cout kh kw sy sx isDw fU32.toNat ocgU32.toNat fatU32.toNat wuU32.toNat hx vy
      cont th fU32 ocgU32 fatU32 wuU32 kern) = .ok r)
    (k : ∀ (th : Nat) (neComW neTileW fU32 ocgU32 fatU32 wuU32 : UInt32) (kern : DecodedNeConvKernel),
      decodeTh ws hout = .ok th → checkDisabledSrc2 ws = .ok () →
      reg ws regNeCommon "neCommon" = .ok neComW →
      decodeFieldChecked neCommonLayout neComW "kind" = .ok 0 →
      decodeFieldChecked neCommonLayout neComW "wide3x3" = .ok 0 →
      decodeFieldChecked neCommonLayout neComW "F" = .ok fU32 →
      reg ws regNeTile "neTile" = .ok neTileW →
      decodeFieldChecked neTileLayout neTileW "ocg" = .ok ocgU32 →
      decodeFieldChecked neTileLayout neTileW "fat" = .ok fatU32 →
      decodeFieldChecked neTileLayout neTileW "WU" = .ok wuU32 →
      checkDagNeConvDw ws taskId cin cout kh kw sy sx ocgU32.toNat isDw = .ok () →
      decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
        cin cout kh kw sy sx isDw fU32.toNat ocgU32.toNat fatU32.toNat wuU32.toNat hx vy = .ok kern →
      cont th fU32 ocgU32 fatU32 wuU32 kern = .ok r → P) : P :=
  ebind6 h fun th _ neComW kindV wideV _ hTh hSrc2 hNeCom hKind hWide hNcOk h1 =>
    ebind6 h1 fun fU32 neTileW ocgU32 fatU32 wuU32 _ hF hNeTile hOcg hFat hWu hDw h2 =>
      ebind h2 fun kern hKern hRest => by
        have hNc := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNc
        rcases hNc with ⟨rfl, rfl⟩
        exact k th neComW neTileW fU32 ocgU32 fatU32 wuU32 kern hTh hSrc2 hNeCom hKind hWide hF
          hNeTile hOcg hFat hWu hDw hKern hRest

private theorem neConv_decode_tail {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {src dst : MemRegion} {cin hin win cout hout outH outW kh kw sy sx pt th f effOcg fat hx vy : Nat}
    {stages : List L2Range} {msg : String}
    (h : (do
      let d ← Machine.decodeResMemPort info ws cout outH outW "result port"
      guardOk (match d.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) msg
      Machine.checkSrcDstDisjoint src cin hin win d cout outH outW "NE conv task"
      let srcStage? ← Machine.decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
      let dstStage? ← Machine.decodeNeConvResStage ws d f effOcg fat th "result port" hx vy
      Machine.checkIntraTaskL2 (Machine.neConvL2Accesses src cin hin win d cout outH outW srcStage? dstStage?)
      pure (d, srcStage?.toList ++ dstStage?.toList)) = .ok (dst, stages)) :
    ∃ srcStage? dstStage?,
      NeConvTail info out0 ws src dst cin hin win cout hout outH outW kh kw sy sx pt th f effOcg fat hx vy
        srcStage? dstStage? stages :=
  ebind6 h fun dst' _ _ srcStage? dstStage? _ hDecDst hOutMatch hDisj hSrcSt hDstSt hL2 hPure => by
    cases hPure
    exact ⟨srcStage?, dstStage?, ⟨hDecDst, guardOk_ok_dag hOutMatch, hDisj, hSrcSt, hDstSt, hL2, rfl⟩⟩

private theorem stepNeConv_eq
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st : ProgState}
    {cin hin win cout hout wout outH outW kh kw sy sx pt pl hx vy th : Nat}
    {neCom neTile fU32 ocgU32 fatU32 wuU32 : UInt32} {isDw : Bool} {kern : DecodedNeConvKernel}
    {src dst : MemRegion} {srcStage? dstStage? : Option L2Range} {stages : List L2Range}
    {srcBuf : Surface UInt16}
    (hKnown : ws.find? (fun w => !neConvRegs.contains w.byteAddr) = none)
    (hDims : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout))
    (hCfg : decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl, hx, vy))
    (hOutH : hout * vy = outH) (hOutW : wout * hx = outW)
    (hTh : decodeTh ws hout = .ok th) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hNeCom : reg ws regNeCommon "neCommon" = .ok neCom)
    (hKind : decodeFieldChecked neCommonLayout neCom "kind" = .ok 0)
    (hWide : decodeFieldChecked neCommonLayout neCom "wide3x3" = .ok 0)
    (hF : decodeFieldChecked neCommonLayout neCom "F" = .ok fU32)
    (hNeTile : reg ws regNeTile "neTile" = .ok neTile)
    (hOcg : decodeFieldChecked neTileLayout neTile "ocg" = .ok ocgU32)
    (hFat : decodeFieldChecked neTileLayout neTile "fat" = .ok fatU32)
    (hWu : decodeFieldChecked neTileLayout neTile "WU" = .ok wuU32)
    (hDw : checkDagNeConvDw ws taskId cin cout kh kw sy sx ocgU32.toNat isDw = .ok ())
    (hKern : decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
      cin cout kh kw sy sx isDw fU32.toNat ocgU32.toNat fatU32.toNat wuU32.toNat hx vy = .ok kern)
    (hSrc : decodeSrcMemPort info ws regSrc1Cfg "src1Cfg" regSrc1Base regSrc1ChanStride regSrc1RowStride
      regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
      cin hin win "source port" = .ok src)
    (hTail : NeConvTail info out0 ws src dst cin hin win cout hout outH outW kh kw sy sx pt th
      fU32.toNat (if isDw then 0 else ocgU32.toNat) fatU32.toNat hx vy srcStage? dstStage? stages)
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hAllRead : allCoords cin hin win (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true) :
    Machine.stepNeConv hwx info totalTasks taskId ws st =
      let cinW := if isDw then 1 else cin
      let taps := kh * kw
      let readIn (ch y x : Nat) : UInt16 := (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000
      let biasAt (lane : Nat) : UInt16 := kern.bias.getD lane 0x0000
      match kern.quant? with
      | none =>
        let weightAt (lane ci tp : Nat) : UInt16 := kern.weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
        (st.writeBuf dst.target dst.port cout outH outW fun oc oy ox =>
          let lane := (oc * vy + oy % vy) * hx + ox % hx
          some (neConvPostOp kern.relu kern.lut? kern.neScale
            (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn
              (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) oc (oy / vy) (ox / hx) kern.edgePad))) >>=
          fun st' => pure { st' with l2 := poisonRanges st'.l2 stages }
      | some (.pal _ _ _) =>
        let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
        (st.writeBuf dst.target dst.port cout outH outW fun oc oy ox =>
          some (neConvPostOp kern.relu kern.lut? kern.neScale
            (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))) >>=
          fun st' => pure { st' with l2 := poisonRanges st'.l2 stages }
      | some (.int wKind hasZP biasInKernel codes scales scalePexp zeroPoints biasShift) =>
        let codeAt (oc ci tp : Nat) : UInt8 := Vane.Spec.Machine.intCodeAt codes ((oc * cinW + ci) * taps + tp)
        let zpAt (oc : Nat) : UInt8 := zeroPoints.getD oc 0
        let scaleAt (oc : Nat) : UInt16 := scales.getD oc 0x3c00
        (st.writeBuf dst.target dst.port cout outH outW fun oc oy ox =>
          some (neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16
            (evalNeConvQuantIntPixel hin win cinW kh kw pt pl wKind hasZP biasInKernel
              scalePexp biasShift false readIn codeAt zpAt scaleAt biasAt oc oy ox))) >>=
          fun st' => pure { st' with l2 := poisonRanges st'.l2 stages } := by
  subst hOutH; subst hOutW
  rcases hTail with ⟨hDst, _, hDisj, hSrcSt, hDstSt, hL2, rfl⟩
  have hSrc2Val := checkDisabledSrc2_elim hSrc2; clear hSrc2
  unfold Machine.stepNeConv; unfold checkDagNeConvDw at hDw
  cases isDw with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hDw hDstSt
    have hNoDw := requireNone_ok_dag hDw; clear hDw
    simp only [hKnown, hDims, hCfg, hTh, hNeCom, hKind, hWide, hF, hNeTile, hOcg, hFat, hWu,
      hNoDw, hKern, hSrc, hDst, hDisj, hSrcSt, hDstSt, hL2, hReadSrc, hAllRead,
      bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none => cases kern.quant? with | none => rfl | some q => cases q <;> rfl
    | some s2 => simp only [hSrc2Val s2 hs2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; cases kern.quant? with | none => rfl | some q => cases q <;> rfl
  | true =>
    simp only [↓reduceIte] at hDw hDstSt
    exact ebind hDw fun wDw hDwFind hRest0 => ebind hRest0 fun pgi hPgiDec hRest1 => by
      have hDwFind := requireSome_ok_dag hDwFind
      have hCond := guardOk_ok_dag hRest1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨⟨⟨hPgi1, hCC⟩, hCGt1⟩, hOcg0⟩, hNot1x1⟩
      have hCCb : (cin != cout) = false := hCC ▸ bne_self_eq_false _
      have hOcg0b : (ocgU32.toNat != 0) = false := hOcg0 ▸ bne_self_eq_false _
      have hLe1 : decide (cin ≤ 1) = false := decide_eq_false (Nat.not_le_of_gt hCGt1)
      clear hDw hRest0 hRest1
      simp only [hKnown, hDims, hCfg, hTh, hNeCom, hKind, hWide, hF, hNeTile, hOcg, hFat, hWu,
        hDwFind, hPgiDec, hPgi1, hCCb, hOcg0b, hLe1, hNot1x1, hKern, hSrc, hDst, hDisj,
        hSrcSt, hDstSt, hL2, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none => cases kern.quant? with | none => rfl | some q => cases q <;> rfl
      | some s2 => simp only [hSrc2Val s2 hs2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; cases kern.quant? with | none => rfl | some q => cases q <;> rfl

private theorem neConv_write_finish
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {src dst : MemRegion}
    {cin hin win hout kh kw sy sx pt th f effOcg fat hx vy : Nat}
    {outDims : TensorDims} {srcStage? dstStage? : Option L2Range} {stages : List L2Range}
    {st : ProgState} {outT : Tensor UInt16 outDims} {val : Nat → Nat → Nat → Option UInt16}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hTail : NeConvTail info out0 ws src dst cin hin win outDims.c hout outDims.h outDims.w
      kh kw sy sx pt th f effOcg fat hx vy srcStage? dstStage? stages)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hStep : ∀ st', st.writeBuf dst.target dst.port outDims.c outDims.h outDims.w val = .ok st' →
      Machine.stepNeConv hwx info totalTasks taskId ws st = .ok { st' with l2 := poisonRanges st'.l2 stages })
    (hPixelEq : ∀ (oc : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      val oc.val oy.val ox.val = some (outT oc oy ox)) :
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeConv hwx info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  rcases decodeResMemPort_props_dag hTail.hDecDst with ⟨hDstStr, hNotIn⟩
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeBuf_step hOuts hDstV hNotIn hTail.hOutMatch outT val hPixelEq
  have hDstStageDisj := hTail.hStages ▸ neConv_dstStageDisj hTail.hDstSt hTail.hL2
  exact ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages }, hStep st' hWb, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

theorem validateDagNeConv_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {hx vy : Nat} {edgePad : Bool}
    {effBias? : Option (Array UInt16)}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2)
    (hDwC : isDw = true → inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sy = 1 ∧ sx = 1))
    (hActV : act.Valid)
    (hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act = some effBias?)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeConv hwx info out0 totalTasks taskId ws inDims outDims kh kw sy sx pt pl
      isDw weights bias? act srcReg hx vy edgePad = .ok (dst, stages)) :
    let cinW := if isDw then 1 else inDims.c
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (lane ci tp : Nat) : UInt16 :=
      weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
    let biasAt (lane : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD lane 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let qy := r.val / vy
      let py := r.val % vy
      let qx := col.val / hx
      let px := col.val % hx
      let lane := (ch.val * vy + py) * hx + px
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
        readIn (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) ch.val qy qx edgePad)
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeConv hwx info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro cinW taps readIn weightAt biasAt outT
  unfold validateDagNeConv at hVal
  refine ebind6 hVal fun _ _ dTuple _ cfgTuple _ hKnown hHvMod hDims hDimsEq hCfg hCfgEq hVal1 => ?_; clear hVal
  have hKnown := requireNone_ok_dag hKnown
  rcases dTuple with ⟨cin, hin, win, cout, hout, wout⟩
  rcases cfgTuple with ⟨dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy⟩; dsimp only at hDimsEq hCfgEq hVal1
  have hHvMod := guardOk_ok_dag hHvMod; have hDimsEq := guardOk_ok_dag hDimsEq; have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hHvMod hDimsEq hCfgEq
  rcases hHvMod with ⟨⟨⟨_, _⟩, hModY⟩, hModX⟩
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, hHoutEq⟩, hWoutEq⟩
  rcases hCfgEq with ⟨⟨⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩, hHxEq⟩, hVyEq⟩
  subst dkh dkw dsy dsx dpt dpl dhx dvy
  refine neConv_decode_regs hVal1 fun th neComW neTileW fU32 ocgU32 fatU32 wuU32 kern
      hTh hSrc2 hNeComReg hKindDec hWideDec hFDec hNeTileReg hOcgDec hFatDec hWuDec hDwCheck hKern hVal3 => ?_
  clear hVal1
  refine ebind5 hVal3 fun _ _ _ effBias?' _ hQuantNone hEdgeEq hWMatch hEffReq hBiasEq hVal4 => ?_; clear hVal3
  refine ebind4 hVal4 fun _ src _ _ hActOk hDecSrc hSrcEq _ hVal5 => ?_; clear hVal4
  obtain ⟨srcStage?, dstStage?, hTail⟩ := neConv_decode_tail hVal5; clear hVal5
  have hQuantNone : kern.quant? = none := Option.isNone_iff_eq_none.mp (guardOk_ok_dag hQuantNone)
  have hEdgeEq : kern.edgePad = edgePad := beq_iff_eq.mp (guardOk_ok_dag hEdgeEq)
  have hWMatch := guardOk_ok_dag hWMatch
  have hEffEq : effBias?' = effBias? := Option.some.inj ((requireSome_ok_dag hEffReq).symm.trans hEff)
  clear hEffReq; subst effBias?'
  have hBiasEq := beq_iff_eq.mp (guardOk_ok_dag hBiasEq)
  have hSrcEq := guardOk_ok_dag hSrcEq
  rcases decodeNeConvDims_hin_win_pos hDims with ⟨hHinPos, hWinPos⟩
  have hOutHEq : outDims.h / vy * vy = outDims.h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hModY)
  have hOutWEq : outDims.w / hx * hx = outDims.w := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hModX)
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ convDimReg_le inDims.h kh sy pt (outDims.h / vy) edgePad
  have hWinLe : win ≤ inDims.w := hWinEq ▸ convDimReg_le inDims.w kw sx pl (outDims.w / hx) edgePad
  obtain ⟨srcBuf, hReadSrc, hSrcElem, hAllRead⟩ := neConv_src_ready hSrcM hSrcEq hHinLe hWinLe
  have hPostEq := checkDagNeConvAct_sound hActV hActOk
  refine neConv_write_finish hOutPos hTail hOuts
    (fun _ hWb => by
      rw [stepNeConv_eq hKnown hDims hCfg (hHoutEq ▸ hOutHEq) (hWoutEq ▸ hOutWEq) hTh hSrc2
        hNeComReg hKindDec hWideDec hFDec hNeTileReg hOcgDec hFatDec hWuDec hDwCheck hKern
        hDecSrc hTail hReadSrc hAllRead]
      dsimp only; rw [hQuantNone]; exact except_ok_bind hWb)
    (fun oc oy ox => by
      apply congrArg some; rw [hPostEq, hEdgeEq]; dsimp only [outT]; apply congrArg act.eval
      have hQyLt : oy.val / vy < outDims.h / vy :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hOutHEq]; exact oy.isLt)
      have hQxLt : ox.val / hx < outDims.w / hx :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hOutWEq]; exact ox.isLt)
      apply evalNeConvPixel_congr_gen
      · rw [hBiasEq]
        cases hbi : effBias? with
        | none => simp only [biasAt, hbi]; exact array_replicate_getD _ 0x0000 _
        | some b => simp only [biasAt, hbi]
      · intro ci _ tp _ x
        exact weightsMatch_macProd hWMatch ((((oc.val * vy + oy.val % vy) * hx + ox.val % hx) * cinW + ci) * taps + tp) x
      · intro ky hky; rw [hHinEq]; unfold convHinReg; exact convDimReg_bound_iff hSy hQyLt hky
      · intro kx hkx; rw [hWinEq]; unfold convWinReg; exact convDimReg_bound_iff hSx hQxLt hkx
      · intro hEp
        exact ⟨by rw [hHinEq, hEp]; unfold convHinReg; simp only [Bool.or_true, ↓reduceIte],
               by rw [hWinEq, hEp]; unfold convWinReg; simp only [Bool.or_true, ↓reduceIte], hHinPos, hWinPos⟩
      · intro ci hci y hy x hx'
        have hChLt : (if isDw then oc.val else ci) < inDims.c := by
          cases hdw : isDw with
          | false => simpa only [cinW, hdw, Bool.false_eq_true, ↓reduceIte] using hci
          | true => simp only [↓reduceIte]; rw [(hDwC hdw).1]; exact oc.isLt
        rw [hSrcElem _ hChLt y hy x hx', Option.getD_some]
        dsimp only [readIn]
        simp only [hChLt, Nat.lt_of_lt_of_le hy hHinLe, Nat.lt_of_lt_of_le hx' hWinLe, and_self, ↓reduceDIte])

-- ============================================================================
-- Quantized & Palettized NE Convolution Soundness (`validateDagNeConvQuant_sound`)
-- ============================================================================

theorem neNorm_evalNeConvQuantIntPixel
    (hin win cin kh kw pt pl : Nat)
    (wKind : UInt32) (hasZP biasInKernel : Bool)
    (scalePexp biasShift : Nat) (relu : Bool)
    (readIn : Nat → Nat → Nat → UInt16)
    (codeAt : Nat → Nat → Nat → UInt8)
    (zpAt : Nat → UInt8)
    (scaleAt : Nat → UInt16)
    (biasAt : Nat → UInt16)
    (oc oy ox : Nat) :
    neNorm (evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu readIn codeAt zpAt scaleAt biasAt oc oy ox) =
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu readIn codeAt zpAt scaleAt biasAt oc oy ox := by
  unfold evalNeConvQuantIntPixel; dsimp only
  cases relu with
  | false => exact neNorm_extToF16_extMul_quant _ _ _
  | true => exact neNorm_neRelu _

theorem evalNeConvQuantIntPixel_congr
    {hin1 win1 hin2 win2 cin kh kw pt1 pl1 pt2 pl2 : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool}
    {scalePexp biasShift : Nat} {relu : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16}
    {code1 code2 : Nat → Nat → Nat → UInt8}
    {zp1 zp2 : Nat → UInt8}
    {sc1 sc2 bias1 bias2 : Nat → UInt16}
    {oc oy1 ox1 oy2 ox2 : Nat}
    (hBias : biasInKernel = true → bias1 oc = bias2 oc)
    (hSc : sc1 oc = sc2 oc)
    (hInBounds : ∀ ky < kh, ∀ kx < kw,
      (0 ≤ ((oy1 + ky : Nat) : Int) - (pt1 : Int) ∧ ((oy1 + ky : Nat) : Int) - (pt1 : Int) < (hin1 : Int) ∧
       0 ≤ ((ox1 + kx : Nat) : Int) - (pl1 : Int) ∧ ((ox1 + kx : Nat) : Int) - (pl1 : Int) < (win1 : Int)) ↔
      (0 ≤ ((oy2 + ky : Nat) : Int) - (pt2 : Int) ∧ ((oy2 + ky : Nat) : Int) - (pt2 : Int) < (hin2 : Int) ∧
       0 ≤ ((ox2 + kx : Nat) : Int) - (pl2 : Int) ∧ ((ox2 + kx : Nat) : Int) - (pl2 : Int) < (win2 : Int)))
    (hRead : ∀ ci < cin, ∀ ky < kh, ∀ kx < kw,
      (h1 : 0 ≤ ((oy1 + ky : Nat) : Int) - (pt1 : Int) ∧ ((oy1 + ky : Nat) : Int) - (pt1 : Int) < (hin1 : Int) ∧
            0 ≤ ((ox1 + kx : Nat) : Int) - (pl1 : Int) ∧ ((ox1 + kx : Nat) : Int) - (pl1 : Int) < (win1 : Int)) →
      (h2 : 0 ≤ ((oy2 + ky : Nat) : Int) - (pt2 : Int) ∧ ((oy2 + ky : Nat) : Int) - (pt2 : Int) < (hin2 : Int) ∧
            0 ≤ ((ox2 + kx : Nat) : Int) - (pl2 : Int) ∧ ((ox2 + kx : Nat) : Int) - (pl2 : Int) < (win2 : Int)) →
      macProdQuant (read1 ci (((oy1 + ky : Nat) : Int) - (pt1 : Int)).toNat (((ox1 + kx : Nat) : Int) - (pl1 : Int)).toNat)
        (quantDecodeDiff wKind hasZP (code1 oc ci (ky * kw + kx)) (zp1 oc)) =
      macProdQuant (read2 ci (((oy2 + ky : Nat) : Int) - (pt2 : Int)).toNat (((ox2 + kx : Nat) : Int) - (pl2 : Int)).toNat)
        (quantDecodeDiff wKind hasZP (code2 oc ci (ky * kw + kx)) (zp2 oc))) :
    evalNeConvQuantIntPixel hin1 win1 cin kh kw pt1 pl1 wKind hasZP biasInKernel
      scalePexp biasShift relu read1 code1 zp1 sc1 bias1 oc oy1 ox1 =
    evalNeConvQuantIntPixel hin2 win2 cin kh kw pt2 pl2 wKind hasZP biasInKernel
      scalePexp biasShift relu read2 code2 zp2 sc2 bias2 oc oy2 ox2 := by
  unfold evalNeConvQuantIntPixel; dsimp only
  have hPost : ∀ a1 a2, a1 = a2 →
      (if relu = true then neRelu (extToF16 (extMul (q15QuantToExtF16 a1) (scaleToExt (sc1 oc) scalePexp)))
       else extToF16 (extMul (q15QuantToExtF16 a1) (scaleToExt (sc1 oc) scalePexp))) =
      (if relu = true then neRelu (extToF16 (extMul (q15QuantToExtF16 a2) (scaleToExt (sc2 oc) scalePexp)))
       else extToF16 (extMul (q15QuantToExtF16 a2) (scaleToExt (sc2 oc) scalePexp))) := by
    rintro _ _ rfl; rw [hSc]
  apply hPost
  have hAcc0 : (if biasInKernel = true then biasToQ15Quant (bias1 oc) biasShift
                else { val := 0, posInf := false, negInf := false }) =
               (if biasInKernel = true then biasToQ15Quant (bias2 oc) biasShift
                else { val := 0, posInf := false, negInf := false }) := by
    cases biasInKernel with | false => rfl | true => rw [hBias rfl]
  rw [hAcc0]
  apply list_foldl_congr; intro accCi ci hciMem
  have hci : ci < cin := List.mem_range.mp hciMem
  apply array_foldl_congr; intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, hkx, _⟩
    dsimp only; apply ite_bounds_congr (hInBounds (tp / kw) hky (tp % kw) hkx)
    intro h1
    have hP := hRead ci hci (tp / kw) hky (tp % kw) hkx h1 ((hInBounds _ hky _ hkx).mp h1)
    rw [Nat.mul_comm, Nat.div_add_mod] at hP; rw [hP]

private theorem computeBiasShiftExact_le (storedScales : Array UInt16) (scalePexp : Nat)
    (biasWords : Array UInt16) :
    Vane.Quant.computeBiasShiftExact storedScales scalePexp biasWords ≤ maxQuantBiasShift := by
  unfold Vane.Quant.computeBiasShiftExact
  cases (biasWords.isEmpty || storedScales.isEmpty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hAux : ∀ cur, cur ≤ maxQuantBiasShift →
        Vane.Quant.computeBiasShiftExactAux storedScales scalePexp biasWords cur ≤ maxQuantBiasShift := by
      intro cur
      fun_induction Vane.Quant.computeBiasShiftExactAux storedScales scalePexp biasWords cur with
      | case1 _ _ => intro _; exact Nat.le_refl _
      | case2 _ _ _ => intro hle; exact hle
      | case3 _ hng _ ih => intro _; exact ih (Nat.lt_of_not_le hng)
    exact hAux 0 (Nat.zero_le _)
  · simp only [↓reduceIte]; exact Nat.zero_le _

theorem foldQuantBiasesExact_slice
    {storedScales biasWords : Array UInt16} {scalePexp bShift : Nat}
    {forcedShift? : Option Nat} {folded : Array UInt16}
    {cOff dc : Nat}
    (hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp biasWords forcedShift? =
      .ok (bShift, folded))
    (hDcPos : 0 < dc)
    (hBound : cOff + dc ≤ biasWords.size) :
    let scSlice := if storedScales.size > 1 then storedScales.extract cOff (cOff + dc) else storedScales
    Vane.Quant.foldQuantBiasesExact scSlice scalePexp (biasWords.extract cOff (cOff + dc)) (some bShift) =
      .ok (bShift, folded.extract cOff (cOff + dc)) := by
  intro scSlice
  unfold Vane.Quant.foldQuantBiasesExact at hFold; dsimp only at hFold
  obtain ⟨hSzOk, hF1⟩ := except_ite_error_ok hFold
  obtain ⟨hPexpOk, hF2⟩ := except_ite_prop_error_ok hF1
  obtain ⟨hScFin, hF3⟩ := except_ite_error_ok hF2
  obtain ⟨hBFin, hF4⟩ := except_ite_error_ok hF3
  clear hFold hF1 hF2 hF3
  have hScSzCases : storedScales.size = 1 ∨ storedScales.size = biasWords.size := by
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hSzOk; exact hSzOk
  have hScFinT : storedScales.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true :=
    Bool.not_eq_eq_eq_not.mp hScFin
  have hBFinT : biasWords.all f16IsFinite = true := Bool.not_eq_eq_eq_not.mp hBFin
  have hBPos : 0 < biasWords.size := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hDcPos (Nat.le_add_left dc cOff)) hBound
  have hBSliceSz : (biasWords.extract cOff (cOff + dc)).size = dc := by
    rw [Array.size_extract, Nat.min_eq_left hBound, Nat.add_sub_cancel_left]
  have hBFin' : (biasWords.extract cOff (cOff + dc)).all f16IsFinite = true := by
    rw [Array.all_eq_true] at hBFinT ⊢; intro i hi; rw [Array.getElem_extract]
    exact hBFinT (cOff + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hBSliceSz ▸ hi) cOff) hBound)
  obtain ⟨hSzOk', hScFin', hScaleAtEq⟩ :
      (scSlice.size != 1 && scSlice.size != (biasWords.extract cOff (cOff + dc)).size) = false ∧
      scSlice.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true ∧
      ∀ i < dc,
        (if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD i 0x3c00) =
        (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + i) 0x3c00) := by
    by_cases hgt : storedScales.size > 1
    · have hScEx : scSlice = storedScales.extract cOff (cOff + dc) := by dsimp only [scSlice]; simp only [hgt, ↓reduceIte]
      have hScBd : cOff + dc ≤ storedScales.size := hScSzCases.resolve_left (Nat.ne_of_gt hgt) ▸ hBound
      have hScSz : scSlice.size = dc := by rw [hScEx, Array.size_extract, Nat.min_eq_left hScBd, Nat.add_sub_cancel_left]
      refine ⟨by rw [hBSliceSz, hScSz, bne_self_eq_false, Bool.and_false],
        by rw [Array.all_eq_true] at hScFinT ⊢; intro i hi; simp only [hScEx, Array.getElem_extract]
           exact hScFinT (cOff + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hScSz ▸ hi) cOff) hScBd),
        fun i hi => by
          simp only [beq_false_of_ne (Nat.ne_of_gt hgt), Bool.false_eq_true, ↓reduceIte]
          rw [show (if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD i 0x3c00) = scSlice.getD i 0x3c00 by
                cases h1 : (scSlice.size == 1)
                · rfl
                · simp only [↓reduceIte]
                  have hi0 : i = 0 := Nat.lt_one_iff.mp ((hScSz.symm.trans (beq_iff_eq.mp h1)) ▸ hi)
                  rw [hi0], hScEx]
          exact array_extract_getD storedScales cOff (cOff + dc) i 0x3c00 hScBd (by rw [Nat.add_sub_cancel_left]; exact hi)⟩
    · have hSc1 : storedScales.size = 1 :=
        hScSzCases.elim id fun hEq => Nat.le_antisymm (Nat.le_of_not_lt hgt) (hEq ▸ hBPos)
      have hScEq : scSlice = storedScales := by dsimp only [scSlice]; simp only [hgt, ↓reduceIte]
      exact ⟨by rw [hScEq, hSc1]; rfl, hScEq ▸ hScFinT, fun _ _ => by rw [hScEq, hSc1]; rfl⟩
  have hCore : ∀ (bs : Nat), bs ≤ maxQuantBiasShift →
      (let opts := Array.ofFn (n := biasWords.size) fun o =>
         let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD o.val 0x3c00
         Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp bs
       if opts.all Option.isSome = true then Except.ok (bs, opts.map (·.getD 0x0000))
       else Except.error s!"foldQuantBiasesExact: folded bias overflows finite fp16 (pexp={scalePexp}, shift={bs})") =
        .ok (bShift, folded) →
      Vane.Quant.foldQuantBiasesExact scSlice scalePexp (biasWords.extract cOff (cOff + dc)) (some bShift) =
        .ok (bShift, folded.extract cOff (cOff + dc)) := fun bs hBsLe hInner => by
    dsimp only at hInner
    by_cases hOptsAll :
        (Array.ofFn (n := biasWords.size) fun o =>
          let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD o.val 0x3c00
          Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp bs).all Option.isSome = true
    · simp only [hOptsAll, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hInner; rcases hInner with ⟨rfl, rfl⟩
      unfold Vane.Quant.foldQuantBiasesExact; dsimp only
      simp only [hSzOk', hPexpOk, hScFin', hBFin', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.not_lt.mpr hBsLe]
      have hOptsAll' :
          (Array.ofFn (n := (biasWords.extract cOff (cOff + dc)).size) fun o =>
            let s := if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD o.val 0x3c00
            Vane.Quant.divExactToF16Rne (biasWords.extract cOff (cOff + dc))[o] s scalePexp bs).all Option.isSome = true := by
        rw [Array.all_eq_true] at hOptsAll ⊢; intro i hi; simp only [Array.size_ofFn] at hi
        rw [Array.getElem_ofFn]; dsimp only
        simp only [Fin.getElem_fin, Array.getElem_extract, hScaleAtEq i (hBSliceSz ▸ hi)]
        simpa only [Array.getElem_ofFn, Fin.getElem_fin] using hOptsAll (cOff + i)
          (by rw [Array.size_ofFn]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hBSliceSz ▸ hi) cOff) hBound)
      simp only [hOptsAll', ↓reduceIte]
      refine congrArg (fun a => Except.ok (bs, a)) (Array.ext
        (by simp only [Array.size_map, Array.size_ofFn, Array.size_extract, Nat.min_eq_left hBound]) fun i hi1 _ => by
          simp only [Array.size_map, Array.size_ofFn] at hi1
          rw [Array.getElem_map, Array.getElem_ofFn, Array.getElem_extract, Array.getElem_map, Array.getElem_ofFn]
          dsimp only; simp only [Fin.getElem_fin, Array.getElem_extract, hScaleAtEq i (hBSliceSz ▸ hi1)])
    · simp only [hOptsAll] at hInner; cases hInner
  cases forcedShift? with
  | some fs =>
    by_cases hgt : fs > maxQuantBiasShift
    · simp only [hgt, ↓reduceIte] at hF4; cases hF4
    · simp only [hgt, ↓reduceIte] at hF4; exact hCore fs (Nat.le_of_not_lt hgt) hF4
  | none => exact hCore _ (computeBiasShiftExact_le storedScales scalePexp biasWords) hF4

theorem neNorm_evalNeConvQuantTensor
    {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {t : Tensor UInt16 inDims} {outT : Tensor UInt16 outDims}
    (hActV : act.Valid)
    (h : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT) :
    TensorNormed outDims outT := by
  intro ch r col; unfold evalNeConvQuantTensor at h
  cases qWeights with
  | pal _ _ _ => simp only [Option.some.injEq] at h; rw [← h]; exact neNorm_convActDesc hActV (neNorm_q15ToFp16 _)
  | int _ _ storedScales scalePexp _ forcedBiasShift? =>
    cases bias? with
    | none => simp only [Option.some.injEq] at h; rw [← h]; exact neNorm_convActDesc hActV (neNorm_evalNeConvQuantIntPixel ..)
    | some b =>
      dsimp only at h
      cases hf : Vane.Quant.foldQuantBiasesExact storedScales scalePexp b forcedBiasShift? with
      | error _ => rw [hf] at h; cases h
      | ok _ => simp only [hf, Option.some.injEq] at h; rw [← h]; exact neNorm_convActDesc hActV (neNorm_evalNeConvQuantIntPixel ..)

theorem validateDagNeConvQuant_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    {outT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hActV : act.Valid)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeConvQuant hwx info out0 totalTasks taskId ws inDims outDims kh kw pt pl
      qWeights bias? act srcReg = .ok (dst, stages)) :
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeConv hwx info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagNeConvQuant at hVal
  refine ebind5 hVal fun _ dTuple _ cfgTuple _ hKnown hDims hDimsEq hCfg hCfgEq hVal1 => ?_; clear hVal
  have hKnown := requireNone_ok_dag hKnown
  rcases dTuple with ⟨cin, hin, win, cout, hout, wout⟩
  rcases cfgTuple with ⟨dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy⟩; dsimp only at hDimsEq hCfgEq hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq; have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq hCfgEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rcases hCfgEq with ⟨⟨⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩, hHxEq⟩, hVyEq⟩
  subst dkh dkw dsy dsx dpt dpl dhx dvy
  refine neConv_decode_regs hVal1 fun th neComW neTileW fU32 ocgU32 fatU32 wuU32 kern
      hTh hSrc2 hNeComReg hKindDec hWideDec hFDec hNeTileReg hOcgDec hFatDec hWuDec hDwCheck hKern hVal3 => ?_
  clear hVal1
  refine ebind5 hVal3 fun _ _ _ src _ hActSup hActOk hQuantOk hDecSrc hSrcEq hVal4 => ?_; clear hVal3
  obtain ⟨srcStage?, dstStage?, hTail⟩ := neConv_decode_tail hVal4; clear hVal4
  have hActSup := guardOk_ok_dag hActSup; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨srcBuf, hReadSrc, hSrcElem, hAllRead⟩ :=
    neConv_src_ready hSrcM hSrcEq (Nat.le_refl _) (Nat.le_refl _)
  let readIn (ch y x : Nat) : UInt16 :=
    if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
  have hReadEq : ∀ ci < inDims.c, ∀ y < inDims.h, ∀ x < inDims.w,
      (srcBuf.getD (src.port.offset ci y x / 2) none).getD 0x0000 = readIn ci y x := fun ci hci y hy x hx => by
    dsimp only [readIn]; rw [hSrcElem ci hci y hy x hx, Option.getD_some]
    simp only [hci, hy, hx, and_self, ↓reduceDIte]
  have hPostEq := checkDagNeConvAct_sound hActV hActOk
  have hStepCore := stepNeConv_eq hKnown hDims hCfg (Nat.mul_one _) (Nat.mul_one _) hTh hSrc2
    hNeComReg hKindDec hWideDec hFDec hNeTileReg hOcgDec hFatDec hWuDec hDwCheck hKern hDecSrc hTail
    hReadSrc hAllRead
  clear hKnown hDims hCfg hTh hSrc2 hNeComReg hKindDec hWideDec hFDec hNeTileReg hOcgDec hFatDec
    hWuDec hDwCheck hKern hDecSrc hSrcEq hReadSrc hSrcElem hAllRead
  unfold checkNeConvQuantKernel at hQuantOk
  cases hQW : qWeights with
  | pal wWidth pal codes =>
    cases hKQ : kern.quant? with
    | none => simp only [hQW, hKQ] at hQuantOk; cases hQuantOk
    | some qk =>
      cases qk with
      | int _ _ _ _ _ _ _ _ => simp only [hQW, hKQ] at hQuantOk; cases hQuantOk
      | pal dkWidth dkPal dkCodes =>
        simp only [hQW, hKQ] at hQuantOk
        refine ebind hQuantOk fun _ _ hQ1 => ebind hQ1 fun _ hPalW hQ2 => ?_
        have hPalW := beq_iff_eq.mp (guardOk_ok_dag hPalW); have hPalB := beq_iff_eq.mp (guardOk_ok_dag hQ2)
        clear hQuantOk hQ1 hQ2
        unfold evalNeConvQuantTensor at hEvalQ; simp only [hQW, Option.some.injEq] at hEvalQ
        refine neConv_write_finish hOutPos hTail hOuts
          (fun _ hWb => by rw [hStepCore]; dsimp only; rw [hKQ]; exact except_ok_bind hWb)
          (fun oc oy ox => by
            rw [← hEvalQ]; apply congrArg some; rw [hPostEq]; apply congrArg act.eval
            refine evalNeConvPixel_congr
              (by rw [hPalB]; cases bias? with | none => exact array_replicate_getD _ 0x0000 _ | some _ => rfl)
              (fun ci hci tp htp _ => by
                rw [hPalW]; unfold expectedPalWeights; simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
                simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, mul_add_lt_mul (mul_add_lt_mul oc.isLt hci) htp, ↓reduceDIte, Option.getD_some])
              (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
              (fun ci hci y hy x hx => by simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢; exact hReadEq ci hci y hy x hx))
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    cases hKQ : kern.quant? with
    | none => simp only [hQW, hKQ] at hQuantOk; cases hQuantOk
    | some qk =>
      cases qk with
      | pal _ _ _ => simp only [hQW, hKQ] at hQuantOk; cases hQuantOk
      | int dkKind dkHasZP dkBiasInKernel dkCodes dkScales dkPexp dkZps dkBiasShift =>
        simp only [hQW, hKQ] at hQuantOk
        refine ebind3 hQuantOk fun _ _ _ hMeta hScEq hZpEq hQ3 => ?_; clear hQuantOk
        have hMeta := guardOk_ok_dag hMeta; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMeta
        rcases hMeta with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        have hScEq := beq_iff_eq.mp (guardOk_ok_dag hScEq); have hZpEq := beq_iff_eq.mp (guardOk_ok_dag hZpEq)
        have hPostInt : ∀ u, neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16 u = act.eval u := by
          rw [← checkDagNeConvAct_neScale_one hActOk (by simpa only [hQW, QuantConvWeights.isPalette] using hActSup)]; exact hPostEq
        have hScAt : ∀ (oc : Fin outDims.c), dkScales.getD oc.val 0x3c00 =
            (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc.val 0x3c00) := fun oc => by
          rw [hScEq]; cases h1 : (storedScales.size == 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, oc.isLt, Option.getD_some]
        have hZpAt : ∀ (oc : Fin outDims.c), dkZps.getD oc.val 0 =
            match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD oc.val 0 := fun oc => by
          rw [hZpEq]; cases zeroPoints? with | none => exact array_replicate_getD _ 0 _ | some _ => rfl
        obtain ⟨expBShift, bAt, hBShEq, hBiasAt, hOutEq⟩ : ∃ (expBShift : Nat) (bAt : Nat → UInt16),
            dkBiasShift = expBShift ∧ (∀ oc, bias?.isSome = true → kern.bias.getD oc 0x0000 = bAt oc) ∧
            outT = fun ch r col => act.eval (evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl
              dkKind zeroPoints?.isSome bias?.isSome dkPexp expBShift false readIn
              (fun o ci tp => Vane.Spec.Machine.intCodeAt dkCodes ((o * inDims.c + ci) * (kh * kw) + tp))
              (fun o => match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD o 0)
              (fun o => if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD o 0x3c00)
              bAt ch.val r.val col.val) := by
          unfold evalNeConvQuantTensor at hEvalQ; simp only [hQW] at hEvalQ
          cases bias? with
          | none => exact ⟨0, fun _ => 0x0000, beq_iff_eq.mp (guardOk_ok_dag hQ3), (fun _ hc => by cases hc), (Option.some.inj hEvalQ).symm⟩
          | some b =>
            exact ebind hQ3 fun ⟨eSh, eFold⟩ hFold hBM => by
              have hBM := guardOk_ok_dag hBM; simp only [Bool.and_eq_true, beq_iff_eq] at hBM
              dsimp only at hEvalQ; rw [hFold] at hEvalQ
              exact ⟨eSh, fun o => eFold.getD o 0x0000, hBM.1, (fun _ _ => by rw [hBM.2]), (Option.some.inj hEvalQ).symm⟩
        clear hQ3 hEvalQ; subst hBShEq
        refine neConv_write_finish hOutPos hTail hOuts
          (fun _ hWb => by rw [hStepCore]; dsimp only; rw [hKQ]; exact except_ok_bind hWb)
          (fun oc oy ox => by
            rw [hOutEq]; apply congrArg some; rw [hPostInt]; apply congrArg act.eval; simp only [Bool.false_eq_true, ↓reduceIte]
            refine evalNeConvQuantIntPixel_congr (hBiasAt oc.val) (hScAt oc) (fun _ _ _ _ => Iff.rfl) fun ci hci _ _ _ _ h1 _ => ?_
            rw [hReadEq ci hci _ (Int.ofNat_lt.mp ((Int.toNat_of_nonneg h1.1).symm ▸ h1.2.1))
                  _ (Int.ofNat_lt.mp ((Int.toNat_of_nonneg h1.2.2.1).symm ▸ h1.2.2.2)), hZpAt oc])

end Vane.Proofs
