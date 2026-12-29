module

public import Vane.Proofs.CoreToHwx.Extract.StepInfra
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract.Fp16Conv
import Vane.Proofs.CoreToHwx.Extract.Fp16SliceConcat

public section

/-!
# Quantized Extraction Core Lemmas (`Vane.Proofs.CoreToHwx.Extract.Quant`)

Split from `Vane.Proofs.CoreToHwx.Extract`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

section StepProofs
variable {allowLogical : Bool}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}


-- ============================================================================
-- 4. Quantized Extraction & Quantized Step Soundness
-- ============================================================================

theorem lookupLogicalShapeList_mem {sEnv : CoreShapeEnv} :
    ∀ {vs : List ValueId} {pairs : List (List Nat × TensorDims)},
      lookupLogicalShapeList sEnv vs = some pairs →
      ∀ v ∈ vs, (lookupLogicalShape sEnv v).isSome = true
  | [], _, _, _, hv => by cases hv
  | u :: rest, _, h, v, hv => by
    unfold lookupLogicalShapeList at h
    cases hu : lookupLogicalShape sEnv u with
    | none => rw [hu] at h; cases h
    | some _ =>
      rw [hu] at h
      cases hr : lookupLogicalShapeList sEnv rest with
      | none => rw [hr] at h; cases h
      | some _ =>
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact isSome_of_eq_some hu
        · exact lookupLogicalShapeList_mem hr v hv'

theorem extractCoreDagNode_inputs_fp16 {res : CoreExtractResult}
    {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
    {mat : CoreMatState} {nextSynthId : ValueId} {op : CoreOp}
    (hNotQConst : ∀ q, op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
      op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, ins = xId :: wId :: r →
        (lookupCoreConst constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, op, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    lookupCoreQuant mat.qEnv outId = none ∧
    ∀ v ∈ ins, (lookupLogicalShape sEnv v).isSome = true ∨ (lookupCoreConst constEnv v).isSome = true := by
  cases op with
  | const payload =>
    have h := extractCoreConst_nonQuant (fun q hq => hNotQConst q (congrArg CoreOp.const hq)) hext
    have hNil := h.2.2.2.1; subst hNil; exact ⟨h.2.2.1, fun _ hv => by cases hv⟩
  | dequantize fmt => exact absurd rfl (hNotDeq fmt)
  | elemUnary _ | slice _ _ _ | reshape _ | transpose _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    exact fp16_single_in_inputs hext
  | lut _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    rcases ins with _ | ⟨inId, _ | _⟩ <;> try cases hext1
    dsimp only at hext1; revert hext1
    cases hl : lookupLogicalShape sEnv inId with
    | none => intro hext1; cases hext1
    | some _ => intro _; exact ⟨hfQ, forall_mem_singleton (Or.inl (isSome_of_eq_some hl))⟩
  | pool _ _ _ _ _ _ _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    obtain ⟨_, _, _, rfl, hl, _⟩ := match_single_in_some (opt_guard_f hext1)
    exact ⟨hfQ, forall_mem_singleton (Or.inl (isSome_of_eq_some hl))⟩
  | reduce _ _ keepDims _ =>
    clear hNotQConst hNotDeq hNotQConv
    cases keepDims with
    | false =>
      dsimp -zeta only [extractCoreDagNode] at hext
      obtain ⟨_, _, _, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext
      cases hext1
    | true =>
      dsimp -zeta only [extractCoreDagNode] at hext
      exact fp16_single_in_inputs hext
  | concat _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    by_cases hLt : (Array.mk ins).size < 2
    · rw [ite_t hLt] at hext1; cases hext1
    · rw [ite_f hLt] at hext1; revert hext1
      cases hll : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nextSynthId ins with
      | none => intro hext1; cases hext1
      | some _ => intro _; exact ⟨hfQ, resolveCoreConcatInputs_inputs_fp16 hll⟩
  | matmul _ _ _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hext1
    dsimp only at hext1; revert hext1
    cases ha : lookupLogicalShape sEnv aId with
    | none => intro hext1; cases hext1
    | some _ =>
      cases hb : lookupLogicalShape sEnv bId with
      | none => intro hext1; cases hext1
      | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some ha)) (Or.inl (isSome_of_eq_some hb))⟩
  | elemBinary _ =>
    clear hNotQConst hNotDeq hNotQConv
    dsimp -zeta only [extractCoreDagNode] at hext
    obtain ⟨_, _, hfQ, _, _, _, _, hext1⟩ := fp16_guard_some sEnv constEnv mat outId outTy hext; clear hext
    rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩ <;> try cases hext1
    dsimp only at hext1; revert hext1
    cases hx : lookupLogicalShape sEnv xId with
    | some _ =>
      cases hz : lookupLogicalShape sEnv zId with
      | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inl (isSome_of_eq_some hz))⟩
      | none =>
        cases hcz : lookupCoreConst constEnv zId with
        | none => intro hext1; cases hext1
        | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hcz))⟩
    | none =>
      cases hz : lookupLogicalShape sEnv zId with
      | none => intro hext1; cases hext1
      | some _ =>
        cases hcx : lookupCoreConst constEnv xId with
        | none => intro hext1; cases hext1
        | some _ => intro _; exact ⟨hfQ, forall_mem_pair (Or.inr (isSome_of_eq_some hcx)) (Or.inl (isSome_of_eq_some hz))⟩
  | conv kh kw sh sw pads groups hasBias act =>
    clear hNotQConst hNotDeq
    rcases extractCoreConv_unpack hext with ⟨_, _, hfQ, _, _, _, _, xId, wId, bId?, rfl, _, _, _, hx, _, _, arm⟩
    rcases arm with ⟨_, _, hwLu, _, _, _, _, _, _, bWords?, hBiasInfo, _⟩ | ⟨hwNone, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    · cases bId? <;> cases bWords? <;> try exact False.elim hBiasInfo
      · exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu))⟩
      · exact ⟨hfQ, forall_mem_triple (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu)) (Or.inr (isSome_of_eq_some hBiasInfo))⟩
    · have hw := hNotQConv kh kw sh sw pads groups hasBias act rfl xId wId (bId?.elim [] (fun b => [b])) (by cases bId? <;> rfl)
      rw [hwNone] at hw; cases hw
  | phaseConv _ _ _ _ _ _ _ _ _ _ _ =>
    clear hNotQConst hNotDeq hNotQConv
    rcases extractCorePhaseConv_unpack hext with ⟨_, _, hfQ, _, _, _, _, _, _, bId?, rfl, _, _, _, hx, _, _, hwLu, _, _, _, _, _, _, _, _, bWords?, hBiasInfo, _⟩
    cases bId? <;> cases bWords? <;> try exact False.elim hBiasInfo
    · exact ⟨hfQ, forall_mem_pair (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu))⟩
    · exact ⟨hfQ, forall_mem_triple (Or.inl (isSome_of_eq_some hx)) (Or.inr (isSome_of_eq_some hwLu)) (Or.inr (isSome_of_eq_some hBiasInfo))⟩

theorem foldQuantBiasesExact_of_scales_eq {s1 s2 biasWords : Array UInt16} {scalePexp : Nat} {forcedShift? : Option Nat}
    (hPos : 0 < biasWords.size) (hSz1 : s1.size = 1 ∨ s1.size = biasWords.size) (hSz2 : s2.size = 1 ∨ s2.size = biasWords.size)
    (hEq : ∀ i < biasWords.size, (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD i 0x3c00) = (if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD i 0x3c00)) :
    Vane.Quant.foldQuantBiasesExact s1 scalePexp biasWords forcedShift? = Vane.Quant.foldQuantBiasesExact s2 scalePexp biasWords forcedShift? := by
  have hPosOf : ∀ {a : Array UInt16}, (a.size = 1 ∨ a.size = biasWords.size) → 0 < a.size := fun h => h.elim (· ▸ Nat.zero_lt_one) (· ▸ hPos)
  have hAllImp : ∀ (a b : Array UInt16) (pred : UInt16 → Bool), (a.size = 1 ∨ a.size = biasWords.size) → (b.size = 1 ∨ b.size = biasWords.size) →
      (∀ i < biasWords.size, (if a.size == 1 then a.getD 0 0x3c00 else a.getD i 0x3c00) = (if b.size == 1 then b.getD 0 0x3c00 else b.getD i 0x3c00)) →
      (∀ i (hi : i < a.size), pred a[i] = true) → ∀ i (hi : i < b.size), pred b[i] = true := by
    intro a b pred hSa hSb hAB h i hi
    have hiLt : i < biasWords.size := hSb.elim (fun h1 => (Nat.lt_one_iff.mp (h1 ▸ hi)).symm ▸ hPos) (· ▸ hi)
    have hElemB : b[i] = (if b.size == 1 then b.getD 0 0x3c00 else b.getD i 0x3c00) := by
      by_cases h1 : b.size = 1
      · have hi0 := Nat.lt_one_iff.mp (h1 ▸ hi); subst hi0; simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, Nat.zero_lt_one, ↓reduceDIte]; rfl
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Array.getD, hi, ↓reduceDIte]; rfl
    rw [hElemB, ← hAB i hiLt]
    by_cases h1 : a.size = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, Nat.zero_lt_one, ↓reduceDIte]; exact h 0 (h1.symm ▸ Nat.zero_lt_one)
    · have hiA : i < a.size := (hSa.resolve_left h1).symm ▸ hiLt
      simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Array.getD, hiA, ↓reduceDIte]; exact h i hiA
  have hMapEq : ∀ {α : Type} (f : Fin biasWords.size → UInt16 → α),
      (Array.ofFn (n := biasWords.size) fun o => f o (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD o.val 0x3c00)) =
      (Array.ofFn (n := biasWords.size) fun o => f o (if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD o.val 0x3c00)) := fun f => by
    apply Array.ext
    · rw [Array.size_ofFn, Array.size_ofFn]
    · intro i hi1 _; rw [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn, hEq i hi1]
  have hAuxEq : ∀ n cur : Nat, maxQuantBiasShift - cur ≤ n →
      Vane.Quant.computeBiasShiftExactAux s1 scalePexp biasWords cur = Vane.Quant.computeBiasShiftExactAux s2 scalePexp biasWords cur := by
    intro n; induction n with
    | zero => intro cur hle; have hge : cur ≥ maxQuantBiasShift := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hle)
              unfold Vane.Quant.computeBiasShiftExactAux; rw [ite_t hge, ite_t hge]
    | succ k ih =>
      intro cur hle; by_cases hge : cur ≥ maxQuantBiasShift
      · unfold Vane.Quant.computeBiasShiftExactAux; rw [ite_t hge, ite_t hge]
      · conv => lhs; unfold Vane.Quant.computeBiasShiftExactAux
        conv => rhs; unfold Vane.Quant.computeBiasShiftExactAux
        have hB : Vane.Quant.biasShiftAllBelow32768 s1 scalePexp cur biasWords = Vane.Quant.biasShiftAllBelow32768 s2 scalePexp cur biasWords :=
          congrArg (Array.all · id) (hMapEq fun o s => Vane.Quant.biasRatioBelow32768 biasWords[o] s scalePexp cur)
        rw [ite_f hge, ite_f hge, ← hB]
        by_cases hAll : Vane.Quant.biasShiftAllBelow32768 s1 scalePexp cur biasWords = true
        · rw [ite_t hAll, ite_t hAll]
        · rw [ite_f hAll, ite_f hAll]
          exact ih (cur + 1) (by rw [Nat.sub_add_eq]; exact Nat.le_of_succ_le_succ (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hge)) ▸ hle))
  have hNotEmpty : ∀ (a : Array UInt16), 0 < a.size → a.isEmpty = false := fun ⟨l⟩ hp => by cases l with | nil => cases hp | cons _ _ => rfl
  have hCompEq : Vane.Quant.computeBiasShiftExact s1 scalePexp biasWords = Vane.Quant.computeBiasShiftExact s2 scalePexp biasWords := by
    unfold Vane.Quant.computeBiasShiftExact
    simp only [hNotEmpty biasWords hPos, hNotEmpty s1 (hPosOf hSz1), hNotEmpty s2 (hPosOf hSz2), Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact hAuxEq maxQuantBiasShift 0 (Nat.le_refl _)
  unfold Vane.Quant.foldQuantBiasesExact; dsimp only
  have hSzOk1 : (s1.size != 1 && s1.size != biasWords.size) = false := by simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]; exact hSz1
  have hSzOk2 : (s2.size != 1 && s2.size != biasWords.size) = false := by simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]; exact hSz2
  rw [hSzOk1, hSzOk2, ite_bf, ite_bf]
  by_cases hPexp : scalePexp > maxQuantScalePexp
  · rw [ite_t hPexp, ite_t hPexp]
  · let scPred := fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0
    have hAllEq : s1.all scPred = s2.all scPred :=
      Bool.eq_iff_iff.mpr (by simp only [Array.all_eq_true]; exact ⟨hAllImp s1 s2 scPred hSz1 hSz2 hEq, hAllImp s2 s1 scPred hSz2 hSz1 (fun i hi => (hEq i hi).symm)⟩)
    rw [ite_f hPexp, ite_f hPexp, hAllEq]
    by_cases hScOk : s2.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true
    · rw [hScOk, Bool.not_true, ite_bf, ite_bf]
      by_cases hBFin : (!biasWords.all f16IsFinite) = true
      · rw [hBFin, ite_bt, ite_bt]
      · rw [Bool.eq_false_iff.mpr hBFin, ite_bf, ite_bf]
        cases forcedShift? with
        | none => dsimp only; rw [hCompEq, hMapEq (fun o s => Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp (Vane.Quant.computeBiasShiftExact s2 scalePexp biasWords))]
        | some bShift =>
          dsimp only; by_cases hLe : bShift ≤ maxQuantBiasShift
          · rw [ite_f (Nat.not_lt_of_ge hLe)]; dsimp only; rw [hMapEq (fun o s => Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp bShift)]
          · rw [ite_t (Nat.lt_of_not_ge hLe)]
    · rw [Bool.eq_false_iff.mpr hScOk, Bool.not_false, ite_bt, ite_bt]

theorem evalNeConvQuantInt_scales_congr {kh kw pt pl scalePexp : Nat} {wKind : UInt32} {act : ConvActDesc} {inD outD : TensorDims}
    {tx : Tensor UInt16 inD} {codes : ByteArray} {s1 storedScales : Array UInt16} {zeroPoints? : Option (Array UInt8)}
    {forcedBiasShift? : Option Nat} {bWords? : Option (Array UInt16)}
    (hOutCPos : 0 < outD.c) (hScSz : storedScales.size = 1 ∨ storedScales.size = outD.c)
    (hBiasOk : neConvQuantBiasOk (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) outD.c bWords? = true)
    (hs1Sz : s1.size = outD.c)
    (hs1Eq : ∀ oc < outD.c, (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD oc 0x3c00) = (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00)) :
    evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind codes s1 scalePexp zeroPoints? forcedBiasShift?) bWords? act tx =
    evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) bWords? act tx := by
  unfold evalNeConvQuantTensor; dsimp only
  have hPxEq : ∀ (bFlag : Bool) (bShift : Nat) (bFn : Nat → UInt16),
      some (fun (ch : Fin outD.c) (r : Fin outD.h) (col : Fin outD.w) => act.eval
        (evalNeConvQuantIntPixel inD.h inD.w inD.c kh kw pt pl wKind zeroPoints?.isSome bFlag scalePexp bShift false
          (fun ci y x => if hc : ci < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          (fun oc ci tp => Vane.Spec.Machine.intCodeAt codes ((oc * inD.c + ci) * (kh * kw) + tp))
          (fun oc => match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD oc 0)
          (fun oc => if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD oc 0x3c00) bFn ch.val r.val col.val)) =
      some (fun (ch : Fin outD.c) (r : Fin outD.h) (col : Fin outD.w) => act.eval
        (evalNeConvQuantIntPixel inD.h inD.w inD.c kh kw pt pl wKind zeroPoints?.isSome bFlag scalePexp bShift false
          (fun ci y x => if hc : ci < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          (fun oc ci tp => Vane.Spec.Machine.intCodeAt codes ((oc * inD.c + ci) * (kh * kw) + tp))
          (fun oc => match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD oc 0)
          (fun oc => if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) bFn ch.val r.val col.val)) := fun _ _ _ => by
    apply congrArg some; funext ch r col
    exact congrArg act.eval (evalNeConvQuantIntPixel_congr (fun _ => rfl) (hs1Eq ch.val ch.isLt) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ _ => rfl))
  cases hbi : bWords? with
  | none => exact hPxEq false 0 (fun _ => 0x0000)
  | some bWords =>
    have hbLen : bWords.size = outD.c := by rw [hbi] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk; exact beq_iff_eq.mp (band_l (band_l hBiasOk))
    dsimp only
    rw [foldQuantBiasesExact_of_scales_eq (hbLen.symm ▸ hOutCPos) (Or.inr (hs1Sz.trans hbLen.symm))
      (hScSz.elim Or.inl (fun hE => Or.inr (hE.trans hbLen.symm))) (fun i hi => hs1Eq i (hbLen ▸ hi))]
    cases Vane.Quant.foldQuantBiasesExact storedScales scalePexp bWords forcedBiasShift? with
    | error _ => rfl
    | ok bf => exact hPxEq true bf.1 (fun oc => bf.2.getD oc 0x0000)

theorem evalCoreConvQuantOutTensor_int_eq {kh kw pt pl scalePexp : Nat} {wKind : UInt32} {act : ConvActDesc}
    {inD outD : TensorDims} {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar} {codes : ByteArray}
    {storedScales : Array UInt16} {zeroPoints? : Option (Array UInt8)} {forcedBiasShift? : Option Nat} {bWords? : Option (Array UInt16)}
    (hPos : 0 < outD.c ∧ 0 < inD.c ∧ 0 < kh ∧ 0 < kw)
    (hQW : (QuantConvWeights.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?).Valid outD.c inD.c (kh * kw))
    (hWSh : w.shape = [outD.c, inD.c, kh, kw])
    (hWData : ∀ (i : Fin (shapeProd w.shape)), w.data i = deqWeightAt inD.c kh kw (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) i.val)
    (hBiasOk : neConvQuantBiasOk (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) outD.c bWords? = true)
    (hActSup : act.quantSupported false = true) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) bWords? act tx := by
  have hNW : shapeProd w.shape = outD.c * inD.c * (kh * kw) := by rw [hWSh]; simp only [shapeProd, Nat.mul_one, Nat.mul_assoc]
  have hInnerPos : 0 < inD.c * (kh * kw) := Nat.mul_pos hPos.2.1 (Nat.mul_pos hPos.2.2.1 hPos.2.2.2)
  have hNWPos : 0 < shapeProd w.shape := by rw [hNW]; exact Nat.mul_pos (Nat.mul_pos hPos.1 hPos.2.1) (Nat.mul_pos hPos.2.2.1 hPos.2.2.2)
  have hSkipB : ∀ (x : Option (Tensor UInt16 outD)),
      (if !(match (generalizing := false) bWords? with | none => true | some bs => bs.all f16IsFinite) then none else x) = x := fun x => by
    cases hb : bWords? with
    | none => rfl | some bs => rw [hb] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk; simp only [band_r (band_l hBiasOk), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold evalCoreConvQuantOutTensor?; dsimp only; refine (hSkipB _).trans ?_; rw [dite_t hNWPos]
  rcases hQW with ⟨hWK, hCodesSz, hScSz, hScFin, hPexpLe, hZpSz, hFbsLe⟩
  have hStrideEq : inD.c * kh * kw = inD.c * (kh * kw) := Nat.mul_assoc _ _ _
  have hStrideNe0 : (inD.c * kh * kw == 0) = false := beq_false_of_ne (Nat.ne_of_gt (hStrideEq.symm ▸ hInnerPos))
  have hDivEq : ∀ oc j, j < inD.c * (kh * kw) → (oc * (inD.c * (kh * kw)) + j) / (inD.c * kh * kw) = oc := fun oc j hj => by
    rw [hStrideEq, Nat.mul_comm oc (inD.c * (kh * kw)), Nat.add_comm, Nat.add_mul_div_left _ _ hInnerPos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hBaseDiv : ∀ oc, (oc * (inD.c * (kh * kw))) / (inD.c * kh * kw) = oc := fun oc => by have h := hDivEq oc 0 hInnerPos; rw [Nat.add_zero] at h; exact h
  have hBaseLtOf : ∀ oc < outD.c, oc * (inD.c * (kh * kw)) < shapeProd w.shape := fun oc hoc => by rw [hNW, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hoc hInnerPos
  dsimp only [deqWeightAt] at hWData
  have h0 := hWData ⟨0, hNWPos⟩; simp only [hStrideNe0, Bool.false_eq_true, ↓reduceIte, Nat.zero_div] at h0; rw [h0]; dsimp only
  have hScAtFin : ∀ oc < outD.c, let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
      (f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true := by
    intro oc hoc; rw [Array.all_eq_true] at hScFin
    by_cases h1 : storedScales.size = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, Nat.zero_lt_one, ↓reduceDIte]; exact hScFin 0 (h1.symm ▸ Nat.zero_lt_one)
    · have hocS : oc < storedScales.size := (hScSz.resolve_left h1).symm ▸ hoc
      simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Array.getD, hocS, ↓reduceDIte]; exact hScFin oc hocS
  refine (ite_f ?_).trans ?_
  · intro hBad
    simp only [hActSup, Bool.not_true, Bool.or_false, Bool.not_eq_true', hWK, hPexpLe, decide_true, Bool.true_and, Bool.and_eq_false_iff, List.all_eq_false] at hBad
    rcases hBad with hFbsBad | ⟨oc, hoc, hOcBad⟩
    · cases hF : forcedBiasShift? with
      | none => rw [hF] at hFbsBad; cases hFbsBad
      | some fbs => rw [hF] at hFbsBad; dsimp only at hFbsBad; rw [decide_eq_true (hFbsLe fbs hF)] at hFbsBad; cases hFbsBad
    · rw [List.mem_range] at hoc; have hBaseLt := hBaseLtOf oc hoc
      simp only [hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv] at hOcBad
      have hZpSome : (Option.map (fun zps => zps.getD oc 0) zeroPoints?).isSome = (Option.map (fun zps => zps.getD 0 0) zeroPoints?).isSome := by cases zeroPoints? <;> rfl
      have hFinOc := hScAtFin oc hoc; dsimp only at hFinOc
      simp only [beq_self_eq_true, hFinOc, hZpSome, Bool.true_and, Bool.and_true] at hOcBad
      apply hOcBad; rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
      have hAddLt : oc * (inD.c * (kh * kw)) + j < shapeProd w.shape := by rw [hNW, Nat.mul_assoc]; exact mul_add_lt_mul hoc hj
      simp only [hAddLt, ↓reduceDIte, hWData ⟨_, hAddLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hDivEq oc j hj, beq_self_eq_true, Bool.and_self]
  let scalesRec : Array UInt16 := Array.ofFn (n := outD.c) fun oc =>
    let baseIdx := oc.val * (inD.c * (kh * kw))
    if hi : baseIdx < shapeProd w.shape then match w.data ⟨baseIdx, hi⟩ with | .deqInt _ _ _ sc _ _ => sc | _ => 0x3c00 else 0x3c00
  have hScRecEq : ∀ oc < outD.c, (if scalesRec.size == 1 then scalesRec.getD 0 0x3c00 else scalesRec.getD oc 0x3c00) =
      (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) := by
    intro oc hoc; have hBaseLt := hBaseLtOf oc hoc
    have hAt : scalesRec.getD oc 0x3c00 = (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) := by
      have hSzR : oc < scalesRec.size := by rw [Array.size_ofFn]; exact hoc
      simp only [Array.getD, hSzR, ↓reduceDIte]; change scalesRec[oc]'hSzR = _; dsimp only [scalesRec]
      simp only [Array.getElem_ofFn, hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv]
    by_cases h1 : outD.c = 1
    · have hoc0 := Nat.lt_one_iff.mp (h1 ▸ hoc); subst hoc0; rw [show scalesRec.size = 1 by rw [Array.size_ofFn, h1], beq_self_eq_true, ite_bt, hAt]
    · rw [beq_false_of_ne (show scalesRec.size ≠ 1 by rw [Array.size_ofFn]; exact h1), ite_bf, hAt]
  refine (congrArg (fun qw => evalNeConvQuantTensor inD outD kh kw pt pl qw bWords? act tx) ?_).trans
    (evalNeConvQuantInt_scales_congr hPos.1 hScSz hBiasOk Array.size_ofFn hScRecEq)
  congr 1
  · apply ByteArray.ext
    apply Array.ext
    · change _ = codes.size
      rw [Array.size_ofFn, hCodesSz]
    · intro i hi1 hi2; rw [Array.size_ofFn] at hi1; have hiW : i < shapeProd w.shape := hNW.symm ▸ hi1
      simp only [Array.getElem_ofFn, hiW, ↓reduceDIte, hWData ⟨i, hiW⟩, Vane.Spec.Machine.intCodeAt, show i < codes.size from hi2, ↓reduceDIte]; rfl
  · cases hzp : zeroPoints? with
    | none => rfl
    | some zps =>
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.some.injEq]
      apply Array.ext
      · rw [Array.size_ofFn, hZpSz zps hzp]
      · intro oc hoc1 hoc2; rw [Array.size_ofFn] at hoc1; have hBaseLt := hBaseLtOf oc hoc1
        simp only [Array.getElem_ofFn, hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv, hzp, Option.map_some, Array.getD, hoc2]; rfl


end StepProofs

end Vane.Proofs
