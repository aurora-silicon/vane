module

public import Vane.Proofs.V2.BackendDag.Core
import all Vane.Backend.ValidateDag
import Vane.Proofs.V2.BackendNeAct

public section

/-!
# Soundness of Verified NE Convolution Validator (`validateDagNeConv_sound`)

Proves single-task soundness of `validateDagNeConv` against `Vane.Spec.Machine.stepNeConv`,
together with conv-specific helper lemmas (`convPhaseTapSlots_mem_lt`, `evalNeConvPixel_congr`,
`weightsMatch_macProd`, and `convHinReg`/`convWinReg` crop-equivalence bounds).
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

private theorem decodeNeConvResStage_none_of_l2 {ws : Array DecodedWrite}
    {dst : MemRegion} {f effOcg fat th : Nat} {label : String} {r? : Option L2Range}
    (hDec : decodeNeConvResStage ws dst f effOcg fat th label = .ok r?) (hL2 : dst.target = .l2) :
    r? = none := by
  unfold decodeNeConvResStage at hDec; rw [hL2] at hDec
  simp only [pure, Except.pure, Except.ok.injEq] at hDec; exact hDec.symm

private theorem alignUp_ge_pos {n k : Nat} (hk : 0 < k) : n ≤ alignUp n k := by
  unfold alignUp
  have hne : (k == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem convPhaseTapSlots_mem_lt {kh kw sy sx tp : Nat}
    (hMem : some tp ∈ (convPhaseTapSlots kh kw sy sx).toList) :
    tp / kw < kh ∧ tp % kw < kw ∧ tp < kh * kw := by
  unfold convPhaseTapSlots at hMem
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hMem
  rcases hMem with ⟨p, _, q, _, r, _, c, _, hIf⟩
  split at hIf
  · rename_i hCond
    cases hIf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases hCond with ⟨hky, hkx⟩
    have hkwPos : 0 < kw := Nat.lt_of_le_of_lt (Nat.zero_le _) hkx
    have hDiv : ((r * sy + p) * kw + (c * sx + q)) / kw = r * sy + p := by
      rw [Nat.mul_comm (r * sy + p) kw, Nat.mul_add_div hkwPos, Nat.div_eq_of_lt hkx, Nat.add_zero]
    have hMod : ((r * sy + p) * kw + (c * sx + q)) % kw = c * sx + q := by
      rw [Nat.mul_comm (r * sy + p) kw, Nat.mul_add_mod, Nat.mod_eq_of_lt hkx]
    have hProd : (r * sy + p) * kw + (c * sx + q) < kh * kw := by
      have h1 : (r * sy + p + 1) * kw ≤ kh * kw := Nat.mul_le_mul_right kw hky
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact ⟨by rw [hDiv]; exact hky, by rw [hMod]; exact hkx, hProd⟩
  · cases hIf


private theorem array_foldl_congr {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr h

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
    evalNeConvPixel hin2 win2 cinW kh kw sy sx pt pl isDw readIn2 weightAt2 biasAt2 oc oy ox := by
  unfold evalNeConvPixel
  dsimp only
  rw [hBias]
  congr 1
  apply list_foldl_congr
  intro accCi ci hci
  rw [List.mem_range] at hci
  apply array_foldl_congr
  intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, hkx, htpLt⟩ := convPhaseTapSlots_mem_lt htpMem
    dsimp only
    have hby := hBoundY (tp / kw) hky
    have hbx := hBoundX (tp % kw) hkx
    have hEqX :
        (if 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin1 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win1 : Int)
          then readIn1 (if isDw then oc else ci)
            ((((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) =
        (if 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int)
          then readIn2 (if isDw then oc else ci)
            ((((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) := by
      by_cases h1 : 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin1 : Int) ∧
          0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have h2y := hby.mp ⟨h1.1, h1.2.1⟩
        have h2x := hbx.mp ⟨h1.2.2.1, h1.2.2.2⟩
        have h2 : 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int) :=
          ⟨h2y.1, h2y.2, h2x.1, h2x.2⟩
        simp only [h1, h2]
        exact hRead ci hci _ (by omega) _ (by omega)
      · have h2 : ¬(0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int)) := by
          intro h2'
          have h1y := hby.mpr ⟨h2'.1, h2'.2.1⟩
          have h1x := hbx.mpr ⟨h2'.2.2.1, h2'.2.2.2⟩
          exact h1 ⟨h1y.1, h1y.2, h1x.1, h1x.2⟩
        simp only [h1, h2, ↓reduceIte]
    rw [hEqX, hWeight ci hci tp htpLt]

private theorem macProd_zeroNorm (x w : UInt16) :
    macProd x (zeroNormF16 w) = macProd x w := by
  unfold zeroNormF16
  split
  · rename_i hz
    unfold macProd
    simp [hz]
  · rfl

private theorem weightsMatch_macProd {a b : Array UInt16} (h : weightsMatch a b = true)
    (idx : Nat) (x : UInt16) :
    macProd x (a.getD idx 0x0000) = macProd x (b.getD idx 0x0000) := by
  unfold weightsMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨hsz, hall⟩
  by_cases hi : idx < a.size
  · have hEq := hall idx hi
    rw [← macProd_zeroNorm x (a.getD idx 0x0000), hEq, macProd_zeroNorm]
  · have h1 : a.getD idx 0x0000 = 0x0000 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    have h2 : b.getD idx 0x0000 = 0x0000 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]

private theorem convHinReg_le (h kh sy pt ho : Nat) : convHinReg h kh sy pt ho ≤ h := by
  unfold convHinReg; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

private theorem convWinReg_le (w kw sx pl wo : Nat) : convWinReg w kw sx pl wo ≤ w := by
  unfold convWinReg; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

private theorem convHinReg_bound_iff {h kh sy pt ho oy ky : Nat}
    (hsy : sy = 1 ∨ sy = 2) (hoy : oy < ho) (hky : ky < kh) :
    (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
      ((oy * sy + ky : Nat) : Int) - (pt : Int) < (convHinReg h kh sy pt ho : Int)) ↔
    (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
      ((oy * sy + ky : Nat) : Int) - (pt : Int) < (h : Int)) := by
  unfold convHinReg
  rcases hsy with rfl | rfl
  · simp
  · simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hAlign : kh ≤ alignUp kh 2 := alignUp_ge_pos (by omega)
    have hle : oy * 2 ≤ (ho - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
    omega

private theorem convWinReg_bound_iff {w kw sx pl wo ox kx : Nat}
    (hsx : sx = 1 ∨ sx = 2) (hox : ox < wo) (hkx : kx < kw) :
    (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
      ((ox * sx + kx : Nat) : Int) - (pl : Int) < (convWinReg w kw sx pl wo : Int)) ↔
    (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
      ((ox * sx + kx : Nat) : Int) - (pl : Int) < (w : Int)) := by
  unfold convWinReg
  rcases hsx with rfl | rfl
  · simp
  · simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hAlign : kw ≤ alignUp kw 2 := alignUp_ge_pos (by omega)
    have hle : ox * 2 ≤ (wo - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
    omega


theorem validateDagNeConv_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {effBias? : Option (Array UInt16)}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2)
    (hDwC : isDw = true → inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sy = 1 ∧ sx = 1))
    (hActV : act.Valid)
    (hEff : effectiveConvBias? outDims.c bias? act = some effBias?)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeConv hwx info out0 totalTasks taskId ws inDims outDims kh kw sy sx pt pl
      isDw weights bias? act srcReg = .ok (dst, stages)) :
    let cinW := if isDw then 1 else inDims.c
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 :=
      weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
        readIn weightAt biasAt ch.val r.val col.val)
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
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl⟩, hCfg, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hCfgEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩
  subst dkh dkw dsy dsx dpt dpl
  obtain ⟨th, hTh, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hSrc2, hVal6⟩ := except_bind_ok_dag hVal5
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨neComW, hNeComReg, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨kindV, hKindDec, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨wideV, hWideDec, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨_, hNcOk, hVal10⟩ := except_bind_ok_dag hVal9
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨fU32, hFDec, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨neTileW, hNeTileReg, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨ocgU32, hOcgDec, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨fatU32, hFatDec, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨wuU32, hWuDec, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hDwCheck, hVal16⟩ := except_bind_ok_dag hVal15
  obtain ⟨kern, hKern, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hWMatch, hVal18⟩ := except_bind_ok_dag hVal17; have hWMatch := guardOk_ok_dag hWMatch
  obtain ⟨effBias?', hEffReq, hVal18b⟩ := except_bind_ok_dag hVal18
  have hEffReq := requireSome_ok_dag hEffReq
  have hEffEq : effBias?' = effBias? := Option.some.inj (hEffReq.symm.trans hEff)
  subst effBias?'
  obtain ⟨_, hBiasEq, hVal19⟩ := except_bind_ok_dag hVal18b; have hBiasEq := beq_iff_eq.mp (guardOk_ok_dag hBiasEq)
  obtain ⟨_, hActOk, hVal20⟩ := except_bind_ok_dag hVal19
  have hPostEq : ∀ u : UInt16, neConvPostOp kern.relu kern.lut? kern.neScale u = act.eval u := by
    intro u
    unfold checkDagNeConvAct at hActOk
    cases act with
    | none =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | relu =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | lut actOp =>
      obtain ⟨⟨expTbl, expPreScale, expShift?⟩, hExpCfg, hLutCheck⟩ := except_bind_ok_dag hActOk
      have hExpCfg := requireSome_ok_dag hExpCfg
      have h := guardOk_ok_dag hLutCheck
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [neConvPostOp, ConvActDesc.eval, h.1.2, h.2]
      exact lutTable_eval_eq_opPostConv hActV.1 hExpCfg u
  obtain ⟨src, hDecSrc, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨_, hSrcEq, hVal22⟩ := except_bind_ok_dag hVal21
  have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨_, _, hVal23⟩ := except_bind_ok_dag hVal22
  obtain ⟨dst', hDecDst, hVal24⟩ := except_bind_ok_dag hVal23
  obtain ⟨_, hOutMatch, hVal25⟩ := except_bind_ok_dag hVal24; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal26⟩ := except_bind_ok_dag hVal25
  obtain ⟨srcStage?, hDecSrcSt, hVal27⟩ := except_bind_ok_dag hVal26
  obtain ⟨dstStage?, hDecDstSt, hVal28⟩ := except_bind_ok_dag hVal27
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal28
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ convHinReg_le inDims.h kh sy pt outDims.h
  have hWinLe : win ≤ inDims.w := hWinEq ▸ convWinReg_le inDims.w kw sx pl outDims.w
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx hWinLe⟩
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  have hPixelEq : ∀ (oc : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (neConvPostOp kern.relu kern.lut? kern.neScale
        (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw
          (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
          (fun o ci tp => kern.weights.getD ((o * cinW + ci) * taps + tp) 0x0000)
          (fun o => kern.bias.getD o 0x0000)
          oc.val oy.val ox.val)) =
      some (outT oc oy ox) := by
    intro oc oy ox
    congr 1
    rw [hPostEq]
    dsimp only [outT]
    congr 1
    apply evalNeConvPixel_congr
    · rw [hBiasEq]
      cases hbi : effBias? with
      | none =>
        simp only [biasAt, hbi]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
        split <;> rfl
      | some b => simp [biasAt, hbi]
    · intro ci _ tp _ x
      exact weightsMatch_macProd hWMatch ((oc.val * cinW + ci) * taps + tp) x
    · intro ky hky
      rw [hHinEq]; exact convHinReg_bound_iff hSy oy.isLt hky
    · intro kx hkx
      rw [hWinEq]; exact convWinReg_bound_iff hSx ox.isLt hkx
    · intro ci hci y hy x hx
      have hChLt : (if isDw then oc.val else ci) < inDims.c := by
        cases hdw : isDw with
        | false => simpa [cinW, hdw] using hci
        | true => have ⟨hcc, _, _⟩ := hDwC hdw; simp only [↓reduceIte]; omega
      have hyFull : y < inDims.h := Nat.lt_of_lt_of_le hy hHinLe
      have hxFull : x < inDims.w := Nat.lt_of_lt_of_le hx hWinLe
      rw [hSrcElem _ hChLt y hy x hx]
      simp [readIn, hChLt, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun oc oy ox =>
      some (neConvPostOp kern.relu kern.lut? kern.neScale
        (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw
          (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
          (fun o ci tp => kern.weights.getD ((o * cinW + ci) * taps + tp) 0x0000)
          (fun o => kern.bias.getD o 0x0000)
          oc oy ox)))
    hPixelEq
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeNeConvResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : neConvL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [neConvL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNeConv
    unfold checkDagNeConvDw at hDwCheck
    cases isDw with
    | false =>
      dsimp only [cinW, taps] at hWb
      simp only [Bool.false_eq_true, ↓reduceIte] at hDwCheck hDecDstSt hWb
      have hNoDw := requireNone_ok_dag hDwCheck
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none =>
        simp only [hKnown, hDims, hCfg, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
          hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
      | some s2 =>
        have hv := hSrc2Val s2 hs2
        simp only [hKnown, hDims, hCfg, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
          hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
    | true =>
      dsimp only [cinW, taps] at hWb
      simp only [↓reduceIte] at hDwCheck hDecDstSt hWb
      obtain ⟨wDw, hDwFind, hRest0⟩ := except_bind_ok_dag hDwCheck
      have hDwFind := requireSome_ok_dag hDwFind
      obtain ⟨pgi, hPgiDec, hRest1⟩ := except_bind_ok_dag hRest0
      have hDwCond := guardOk_ok_dag hRest1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hDwCond
      rcases hDwCond with ⟨⟨⟨⟨hPgi1, hCC⟩, hCGt1⟩, hOcg0⟩, hNot1x1⟩
      have hCCb : (inDims.c != outDims.c) = false := by simp [hCC]
      have hOcg0b : (ocgU32.toNat != 0) = false := by simp [hOcg0]
      have hLe1 : decide (inDims.c ≤ 1) = false := by simp; omega
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none =>
        simp only [hKnown, hDims, hCfg, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hDwFind, hPgiDec, hPgi1, hCCb, hOcg0b, hLe1, hNot1x1,
          hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
          bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, hWb, stages']
      | some s2 =>
        have hv := hSrc2Val s2 hs2
        simp only [hKnown, hDims, hCfg, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hDwFind, hPgiDec, hPgi1, hCCb, hOcg0b, hLe1, hNot1x1,
          hKern, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
          bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj


end Vane.Proofs.V2
