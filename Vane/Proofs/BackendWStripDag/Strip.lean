module
import Vane.Proofs.StripHelpers
import Vane.Proofs.BackendDag.Conv
public import Vane.Proofs.BackendWStripDag.NeNorm

import Vane.Proofs.ProofHelpers

public section

/-!
# BackendWStripDag — Pointwise W-Strip Equivalence
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag Vane.Backend.ValidateWStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Pointwise W-Strip Evaluation Equivalence (`stripNodeW`)
-- ============================================================================

/-- Slice columns `[w0, w1)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
@[expose] def sliceTensorW (fullD : TensorDims) (t : Tensor UInt16 fullD) (w0 w1 : Nat)
    (hW1 : w1 ≤ fullD.w) : Tensor UInt16 { fullD with w := w1 - w0 } :=
  fun ch r dx => t ch r ⟨w0 + dx.val, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' dx.isLt) hW1⟩

private theorem stripDimsW_of_full {wFull curW : Nat} {d : TensorDims} (h : d.w = wFull) :
    stripDimsW wFull curW d = { d with w := curW } := by
  unfold stripDimsW; rw [h, beq_self_eq_true]; rfl

private theorem stripDimsW_of_one {wFull curW : Nat} {d : TensorDims}
    (hNe1 : wFull ≠ 1) (h : d.w = 1) :
    stripDimsW wFull curW d = d := by
  unfold stripDimsW; rw [h, beq_eq_false_iff_ne.mpr (Ne.symm hNe1)]; rfl

private theorem stripDimsW_c (wFull curW : Nat) (d : TensorDims) :
    (stripDimsW wFull curW d).c = d.c := by
  unfold stripDimsW; split <;> rfl

private theorem stripDimsW_h (wFull curW : Nat) (d : TensorDims) :
    (stripDimsW wFull curW d).h = d.h := by
  unfold stripDimsW; split <;> rfl

private theorem stripDimsW_w_pos {wFull curW : Nat} {d : TensorDims}
    (hCurW : 0 < curW) (hW : d.w = wFull ∨ d.w = 1) (hNe1 : wFull ≠ 1) :
    0 < (stripDimsW wFull curW d).w := by
  rcases hW with hF | h1
  · rw [stripDimsW_of_full hF]; exact hCurW
  · rw [stripDimsW_of_one hNe1 h1, h1]; exact Nat.zero_lt_one

private theorem bcastDims_stripDimsW {wFull curW : Nat} {dx dz : TensorDims}
    (hGt1 : 1 < wFull) (hCurW : 0 < curW)
    (hWx : dx.w = wFull ∨ dx.w = 1) (hWz : dz.w = wFull ∨ dz.w = 1) :
    stripDimsW wFull curW (bcastDims dx dz) =
      bcastDims (stripDimsW wFull curW dx) (stripDimsW wFull curW dz) := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  have hGe1 : 1 ≤ wFull := Nat.le_of_lt hGt1
  rcases hWx with hxf | hx1 <;> rcases hWz with hzf | hz1
  · rw [stripDimsW_of_full hxf, stripDimsW_of_full hzf,
        stripDimsW_of_full (by simp only [bcastDims, hxf, hzf, Nat.max_self])]
    simp only [bcastDims, Nat.max_self]
  · rw [stripDimsW_of_full hxf, stripDimsW_of_one hNe1 hz1,
        stripDimsW_of_full (by simp only [bcastDims, hxf, hz1, Nat.max_eq_left hGe1])]
    simp only [bcastDims, hz1, Nat.max_eq_left hCurW]
  · rw [stripDimsW_of_one hNe1 hx1, stripDimsW_of_full hzf,
        stripDimsW_of_full (by simp only [bcastDims, hx1, hzf, Nat.max_eq_right hGe1])]
    simp only [bcastDims, hx1, Nat.max_eq_right hCurW]
  · rw [stripDimsW_of_one hNe1 hx1, stripDimsW_of_one hNe1 hz1,
        stripDimsW_of_one hNe1 (by simp only [bcastDims, hx1, hz1, Nat.max_self])]

private theorem bcastValid_stripDimsW {wFull curW : Nat} {d outD : TensorDims}
    (hGt1 : 1 < wFull) (hCurW : 0 < curW)
    (hWd : d.w = wFull ∨ d.w = 1)
    (hb : BcastValid d outD) :
    BcastValid (stripDimsW wFull curW d) (stripDimsW wFull curW outD) := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  rcases hb with ⟨hc, hh, _, hbc, hbh, hbw⟩
  refine ⟨by rw [stripDimsW_c]; exact hc, by rw [stripDimsW_h]; exact hh,
    stripDimsW_w_pos hCurW hWd hNe1,
    by rw [stripDimsW_c, stripDimsW_c]; exact hbc,
    by rw [stripDimsW_h, stripDimsW_h]; exact hbh, ?_⟩
  rcases hWd with hdf | hd1
  · rw [stripDimsW_of_full hdf]
    rcases hbw with h1 | hEq
    · exact absurd (hdf.symm.trans h1) hNe1
    · rw [stripDimsW_of_full (hEq.symm.trans hdf)]; exact Or.inr rfl
  · rw [stripDimsW_of_one hNe1 hd1]; exact Or.inl hd1

def stripShapeEnvW (wFull curW : Nat) (sEnv : List (ValueId × TensorDims)) :
    List (ValueId × TensorDims) :=
  sEnv.map fun p => (p.1, stripDimsW wFull curW p.2)

theorem lookupShape_stripShapeEnvW (wFull curW : Nat) (sEnv : List (ValueId × TensorDims))
    (v : ValueId) :
    lookupShape (stripShapeEnvW wFull curW sEnv) v =
      (lookupShape sEnv v).map (stripDimsW wFull curW) := by
  induction sEnv with
  | nil => rfl
  | cons p rest ih =>
    unfold stripShapeEnvW; simp only [List.map_cons, lookupShape]
    by_cases hEq : p.1 == v
    · simp only [hEq, ↓reduceIte, Option.map_some]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem dagNodeValid_stripNodeW {sEnv : List (ValueId × TensorDims)}
    {wFull curW : Nat} {nd : DagAneNode}
    (hGt1 : 1 < wFull) (hCurW : 0 < curW) (hNdV : nd.Valid sEnv)
    (hElig : checkWStripNodeEligible wFull nd = .ok ()) :
    (stripNodeW wFull curW nd).Valid (stripShapeEnvW wFull curW sEnv) := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  rcases checkWStripNodeEligible_cases hElig with
    ⟨_, _, dims, _, rfl, _, hDw⟩ |
    ⟨_, _, _, xDims, zDims, outDims, _, _, rfl, _, hXw, _, hZw, _, hOw⟩ |
    ⟨_, _, inDims, outDims, _, _, _, rfl, _, _, hWs⟩ |
    ⟨_, _, inDims, outDims, _, _, _, rfl, _, _, hWs⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hOpV⟩
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hDw hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hIn, Option.map_some], hOpV⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hX, hZ, hBcast, hBx, hBz⟩
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hOw hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hX, Option.map_some],
      by simp only [lookupShape_stripShapeEnvW, hZ, Option.map_some],
      hBcast ▸ bcastDims_stripDimsW hGt1 hCurW hXw hZw,
      bcastValid_stripDimsW hGt1 hCurW hXw hBx,
      bcastValid_stripDimsW hGt1 hCurW hZw hBz⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hic0, hih0, _, hkh1, hkh16, hkw1, hkw8,
      hsy, hsx, hhx, hvy, _, _, hpt, hpl, hDwC, _, _, hwSz, hbSz, hActV, hEff⟩
    have hInW : inDims.w = wFull ∨ inDims.w = 1 := hWs.imp And.left And.left
    have hOutW : outDims.w = wFull ∨ outDims.w = 1 := hWs.imp And.right And.right
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hOutW hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hIn, Option.map_some],
      by rw [stripDimsW_c]; exact hic0, by rw [stripDimsW_h]; exact hih0,
      stripDimsW_w_pos hCurW hInW hNe1,
      hkh1, hkh16, hkw1, hkw8, hsy, hsx, hhx, hvy, Nat.mod_one _, Nat.mod_one _, hpt, hpl,
      by rw [stripDimsW_c, stripDimsW_c]; exact hDwC,
      (fun hc => by cases hc), (fun hc => by cases hc),
      by rw [stripDimsW_c, stripDimsW_c]; exact hwSz,
      by rw [stripDimsW_c]; exact hbSz, hActV, by rw [stripDimsW_c]; exact hEff⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hic0, hih0, _, hK, hPt, hPl, hQW, hBiasOk, hActV, hActQ⟩
    have hInW : inDims.w = wFull ∨ inDims.w = 1 := hWs.imp And.left And.left
    have hOutW : outDims.w = wFull ∨ outDims.w = 1 := hWs.imp And.right And.right
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hOutW hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hIn, Option.map_some],
      by rw [stripDimsW_c]; exact hic0, by rw [stripDimsW_h]; exact hih0,
      stripDimsW_w_pos hCurW hInW hNe1,
      hK, hPt, hPl, by rw [stripDimsW_c, stripDimsW_c]; exact hQW,
      by rw [stripDimsW_c]; exact hBiasOk, hActV, hActQ⟩

theorem dagNodesValid_stripNodeW {wFull curW : Nat} (hGt1 : 1 < wFull) (hCurW : 0 < curW) :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      DagNodesValid (stripShapeEnvW wFull curW sEnv) (nodes.map (stripNodeW wFull curW))
        (stripShapeEnvW wFull curW sEnvOut)
  | _, _, [], hV, _ => by subst hV; rfl
  | _, _, nd :: rest, ⟨hNdV, hRestV⟩, hEligAll => by
    have hEligNd := hEligAll nd (List.mem_cons_self ..)
    obtain ⟨hOutId, hOutDims⟩ : (stripNodeW wFull curW nd).outId = nd.outId ∧
        (stripNodeW wFull curW nd).outDims = stripDimsW wFull curW nd.outDims := by
      rcases checkWStripNodeEligible_cases hEligNd with
        ⟨_, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ <;> exact ⟨rfl, rfl⟩
    refine ⟨dagNodeValid_stripNodeW hGt1 hCurW hNdV hEligNd, ?_⟩
    rw [hOutId, hOutDims]
    exact dagNodesValid_stripNodeW hGt1 hCurW hRestV (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx))

/-- Invariant relating full-width `vEnvFull` and W-sliced `vEnvStrip` on column band `[w0, w1)`:
    full-width (`w = wFull`) tensors are W-sliced to `[w0, w1)`, while W-broadcast (`w = 1`)
    tensors are identical. -/
@[expose] def WEnvSliceMatch (wFull w0 w1 : Nat) (hW1 : w1 ≤ wFull) (vEnvFull vEnvStrip : DagEnv) : Prop :=
  ∀ v d tFull, lookupDagVal vEnvFull v = some ⟨d, tFull⟩ →
    d.h = 1 ∧
    ((∃ hW : d.w = wFull,
        lookupDagVal vEnvStrip v =
          some ⟨{ d with w := w1 - w0 }, sliceTensorW d tFull w0 w1 (hW.symm ▸ hW1)⟩) ∨
     (d.w = 1 ∧ lookupDagVal vEnvStrip v = some ⟨d, tFull⟩))

theorem WEnvSliceMatch.cons_full {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (outId : ValueId) {outDims : TensorDims} (hOutH : outDims.h = 1) (hOutW : outDims.w = wFull)
    (outT : Tensor UInt16 outDims) :
    WEnvSliceMatch wFull w0 w1 hW1
      ((outId, ⟨outDims, outT⟩) :: vEnvFull)
      ((outId, ⟨{ outDims with w := w1 - w0 }, sliceTensorW outDims outT w0 w1 (hOutW.symm ▸ hW1)⟩) :: vEnvStrip) := by
  intro v dv1 tv1 hlv1; unfold lookupDagVal at hlv1 ⊢
  by_cases hk : outId == v
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢; cases hlv1; exact ⟨hOutH, Or.inl ⟨hOutW, rfl⟩⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢; exact hMatch v dv1 tv1 hlv1

private theorem WEnvSliceMatch.cons_one {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (outId : ValueId) {outDims : TensorDims} (hOutH : outDims.h = 1) (hOutW : outDims.w = 1)
    (outT : Tensor UInt16 outDims) :
    WEnvSliceMatch wFull w0 w1 hW1
      ((outId, ⟨outDims, outT⟩) :: vEnvFull)
      ((outId, ⟨outDims, outT⟩) :: vEnvStrip) := by
  intro v dv1 tv1 hlv1; unfold lookupDagVal at hlv1 ⊢
  by_cases hk : outId == v
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢; cases hlv1; exact ⟨hOutH, Or.inr ⟨hOutW, rfl⟩⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢; exact hMatch v dv1 tv1 hlv1

private theorem bcastIdx_of_lt {n i : Nat} (h : i < n) : bcastIdx n i = i := by
  unfold bcastIdx
  by_cases h1 : (n == 1) = true
  · rw [ite_eq_left h1]; exact (Nat.lt_one_iff.mp (beq_iff_eq.mp h1 ▸ h)).symm
  · exact ite_eq_right h1

private theorem bcastIdx_one (i : Nat) : bcastIdx 1 i = 0 := rfl

theorem wEnvSliceMatch_lookup_full {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} {v : ValueId} {d : TensorDims} {t : Tensor UInt16 d}
    (hGt1 : 1 < wFull) (hW : d.w = wFull)
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hlu : lookupDagVal vEnvFull v = some ⟨d, t⟩) :
    lookupDagVal vEnvStrip v =
      some ⟨{ d with w := w1 - w0 }, sliceTensorW d t w0 w1 (hW.symm ▸ hW1)⟩ := by
  rcases (hMatch v d t hlu).2 with ⟨_, hS⟩ | ⟨h1, _⟩
  · exact hS
  · exact absurd (hW.symm.trans h1) (Nat.ne_of_gt hGt1)

private theorem wEnvSliceMatch_lookup_one {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} {v : ValueId} {d : TensorDims} {t : Tensor UInt16 d}
    (hGt1 : 1 < wFull) (hW : d.w = 1)
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hlu : lookupDagVal vEnvFull v = some ⟨d, t⟩) :
    lookupDagVal vEnvStrip v = some ⟨d, t⟩ := by
  rcases (hMatch v d t hlu).2 with ⟨hF, _⟩ | ⟨_, hS⟩
  · exact absurd (hF.symm.trans hW) (Nat.ne_of_gt hGt1)
  · exact hS

private theorem stripW_neConv1x1_eval_eq
    {inDims : TensorDims} {w0 w1 : Nat} (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hW1 : w1 ≤ inDims.w) (oc oy dx : Nat) (hdx : dx < w1 - w0) :
    evalNeConvPixel inDims.h (w1 - w0) inDims.c 1 1 1 1 0 0 false
      (readTensorW (sliceTensorW inDims t w0 w1 hW1)) weightAt biasAt oc oy dx =
    evalNeConvPixel inDims.h inDims.w inDims.c 1 1 1 1 0 0 false
      (readTensorW t) weightAt biasAt oc oy (w0 + dx) := by
  have hwdx : w0 + dx < inDims.w := StripHelpers.add_lt_of_sub_lt hdx hW1
  unfold evalNeConvPixel; dsimp only; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, _, _⟩
    have htp0 : tp = 0 := Nat.lt_one_iff.mp (Nat.div_one tp ▸ hky)
    subst htp0; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.zero_div, Nat.zero_mod,
      Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.toNat_natCast, Int.natCast_nonneg, true_and,
      Int.ofNat_lt, hdx, hwdx, and_true]
    by_cases hy : oy < inDims.h
    · simp only [hy, ↓reduceIte, readTensorW, sliceTensorW]
      by_cases hch : ci < inDims.c
      · simp only [hch, hdx, hwdx, and_self, ↓reduceDIte]
      · simp only [hch, false_and, ↓reduceDIte]
    · simp only [hy, ↓reduceIte]

private theorem stripW_neConvQuantInt1x1_eval_eq
    {inDims : TensorDims} {w0 w1 : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool} {scalePexp biasShift : Nat} {relu : Bool}
    (t : Tensor UInt16 inDims) {codeAt : Nat → Nat → Nat → UInt8}
    {zpAt : Nat → UInt8} {scAt biasAt : Nat → UInt16}
    (hW1 : w1 ≤ inDims.w) (oc oy dx : Nat) (hdx : dx < w1 - w0) :
    evalNeConvQuantIntPixel inDims.h (w1 - w0) inDims.c 1 1 0 0
      wKind hasZP biasInKernel scalePexp biasShift relu
      (readTensorW (sliceTensorW inDims t w0 w1 hW1)) codeAt zpAt scAt biasAt oc oy dx =
    evalNeConvQuantIntPixel inDims.h inDims.w inDims.c 1 1 0 0
      wKind hasZP biasInKernel scalePexp biasShift relu
      (readTensorW t) codeAt zpAt scAt biasAt oc oy (w0 + dx) := by
  have hwdx : w0 + dx < inDims.w := StripHelpers.add_lt_of_sub_lt hdx hW1
  apply evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl
  · intro ky hky kx hkx
    rw [Nat.lt_one_iff.mp hky, Nat.lt_one_iff.mp hkx]
    simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, Int.ofNat_lt,
      true_and, hdx, hwdx, and_true]
  · intro ci hci ky hky kx hkx h1 _
    rw [Nat.lt_one_iff.mp hky, Nat.lt_one_iff.mp hkx] at h1 ⊢
    simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, Int.ofNat_lt, true_and] at h1
    have hReadEq : readTensorW (sliceTensorW inDims t w0 w1 hW1) ci
        (((oy + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat (((dx + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat =
      readTensorW t ci
        (((oy + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat ((((w0 + dx) + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat := by
      simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.toNat_natCast,
        readTensorW, sliceTensorW, hci, h1.1, hdx, hwdx, and_self, ↓reduceDIte]
    rw [hReadEq]

private theorem bget_strip_full {wFull w0 w1 : Nat} {vEnvFull vEnvStrip : DagEnv}
    {v : ValueId} {d outDims : TensorDims} {t : Tensor UInt16 d}
    (hGt1 : 1 < wFull) (hW1 : w1 ≤ wFull) (hOutW : outDims.w = wFull)
    (hDw : d.w = wFull ∨ d.w = 1) (hbF : BcastValid d outDims)
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hlu : lookupDagVal vEnvFull v = some ⟨d, t⟩) :
    ∃ tS : Tensor UInt16 (stripDimsW wFull (w1 - w0) d),
      lookupDagVal vEnvStrip v = some ⟨stripDimsW wFull (w1 - w0) d, tS⟩ ∧
      ∀ (hbS : BcastValid (stripDimsW wFull (w1 - w0) d) { outDims with w := w1 - w0 })
        (ch : Fin outDims.c) (r : Fin outDims.h) (dx : Fin (w1 - w0)),
        tS.bget hbS ch r dx =
          t.bget hbF ch r ⟨w0 + dx.val, StripHelpers.add_lt_of_sub_lt dx.isLt (hOutW.symm ▸ hW1)⟩ := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  rcases hDw with hF | h1
  · have hSD : stripDimsW wFull (w1 - w0) d = { d with w := w1 - w0 } := stripDimsW_of_full hF
    have hluS := wEnvSliceMatch_lookup_full hGt1 hF hMatch hlu
    rw [hSD]
    refine ⟨sliceTensorW d t w0 w1 (hF.symm ▸ hW1), hluS, fun hbS ch r dx => ?_⟩
    unfold Tensor.bget sliceTensorW; apply congrArg (t _ _); apply Fin.ext; dsimp only
    rw [bcastIdx_of_lt dx.isLt, bcastIdx_of_lt (hF.symm ▸ StripHelpers.add_lt_of_sub_lt dx.isLt (hOutW.symm ▸ hW1))]
  · have hSD : stripDimsW wFull (w1 - w0) d = d := stripDimsW_of_one hNe1 h1
    have hluS := wEnvSliceMatch_lookup_one hGt1 h1 hMatch hlu
    rw [hSD]
    refine ⟨t, hluS, fun hbS ch r dx => ?_⟩
    unfold Tensor.bget; apply congrArg (t _ _); apply Fin.ext; dsimp only
    rw [h1, bcastIdx_one, bcastIdx_one]

private theorem evalDagNode_stripNodeW
    {wFull w0 w1 : Nat} (hGt1 : 1 < wFull) (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFull' : DagEnv} {nd : DagAneNode}
    (hElig : checkWStripNodeEligible wFull nd = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEvFull : evalDagNode vEnvFull nd = some vEnvFull') :
    ∃ vEnvStrip', evalDagNode vEnvStrip (stripNodeW wFull (w1 - w0) nd) = some vEnvStrip' ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull' vEnvStrip' := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  have hCurW : 0 < w1 - w0 := Nat.sub_pos_of_lt hW01
  rcases checkWStripNodeEligible_cases hElig with
    ⟨inId, outId, dims, op, rfl, hH1, hDw⟩ |
    ⟨xId, zId, outId, xDims, zDims, outDims, binOp, rev, rfl, _, hXw, _, hZw, hOutH, hOutW⟩ |
    ⟨inId, outId, inDims, outDims, weights, bias?, act, rfl, _, hOutH, hWs⟩ |
    ⟨inId, outId, inDims, outDims, qWeights, bias?, act, rfl, _, hOutH, hWs⟩
  · exact evalDagNode_unary_elim hEvFull fun t hlu hv => by
      subst hv
      rcases hDw with hWF | hW1d
      · have hluS := wEnvSliceMatch_lookup_full hGt1 hWF hMatch hlu
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_full hWF, hluS]; simp only [↓reduceDIte]; rfl,
          hMatch.cons_full outId hH1 hWF _⟩
      · have hluS := wEnvSliceMatch_lookup_one hGt1 hW1d hMatch hlu
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_one hNe1 hW1d, hluS]; simp only [↓reduceDIte],
          hMatch.cons_one outId hH1 hW1d _⟩
  · exact evalDagNode_binary_elim hEvFull fun tx tz hBcast hb hluX hluZ hv => by
      subst hv
      rcases hOutW with hOWF | hOW1
      · obtain ⟨txS, hluXS, hBgetX⟩ := bget_strip_full hGt1 hW1 hOWF hXw hb.1 hMatch hluX
        obtain ⟨tzS, hluZS, hBgetZ⟩ := bget_strip_full hGt1 hW1 hOWF hZw hb.2 hMatch hluZ
        have hOutSD : stripDimsW wFull (w1 - w0) outDims = { outDims with w := w1 - w0 } :=
          stripDimsW_of_full hOWF
        have hBcastS : { outDims with w := w1 - w0 } =
            bcastDims (stripDimsW wFull (w1 - w0) xDims) (stripDimsW wFull (w1 - w0) zDims) := by
          rw [← hOutSD, hBcast]; exact bcastDims_stripDimsW hGt1 hCurW hXw hZw
        have hBxS : BcastValid (stripDimsW wFull (w1 - w0) xDims) { outDims with w := w1 - w0 } :=
          hOutSD ▸ bcastValid_stripDimsW hGt1 hCurW hXw hb.1
        have hBzS : BcastValid (stripDimsW wFull (w1 - w0) zDims) { outDims with w := w1 - w0 } :=
          hOutSD ▸ bcastValid_stripDimsW hGt1 hCurW hZw hb.2
        refine ⟨_, ?_, hMatch.cons_full outId hOutH hOWF _⟩
        dsimp only [stripNodeW, evalDagNode]; rw [hOutSD, hluXS, hluZS]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, hBcastS⟩),
            dite_eq_left_of_eq_true (eq_true ⟨hBxS, hBzS⟩)]
        refine congrArg (fun f => some ((outId, ⟨{ outDims with w := w1 - w0 }, f⟩) :: vEnvStrip)) ?_
        funext ch r dx; dsimp only [sliceTensorW]; rw [hBgetX hBxS ch r dx, hBgetZ hBzS ch r dx]
      · have hXW1 : xDims.w = 1 := hb.1.2.2.2.2.2.elim id (·.trans hOW1)
        have hZW1 : zDims.w = 1 := hb.2.2.2.2.2.2.elim id (·.trans hOW1)
        have hluXS := wEnvSliceMatch_lookup_one hGt1 hXW1 hMatch hluX
        have hluZS := wEnvSliceMatch_lookup_one hGt1 hZW1 hMatch hluZ
        refine ⟨_, ?_, hMatch.cons_one outId hOutH hOW1 _⟩
        dsimp only [stripNodeW, evalDagNode]
        rw [stripDimsW_of_one hNe1 hXW1, stripDimsW_of_one hNe1 hZW1, stripDimsW_of_one hNe1 hOW1,
            hluXS, hluZS]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, hBcast⟩),
            dite_eq_left_of_eq_true (eq_true hb)]
  · exact evalDagNode_neConv1x1_elim hEvFull fun t effBias? hlu hEff hv => by
      subst hv
      rcases hWs with ⟨hInW, hOutW⟩ | ⟨hInW1, hOutW1⟩
      · have hluS := wEnvSliceMatch_lookup_full hGt1 hInW hMatch hlu
        refine ⟨_, ?_, hMatch.cons_full outId hOutH hOutW _⟩
        dsimp only [stripNodeW, evalDagNode]
        rw [stripDimsW_of_full hInW, stripDimsW_of_full hOutW, hluS]; simp only [Nat.mul_one, hEff, ↓reduceDIte]
        refine congrArg (fun f => some ((outId, ⟨{ outDims with w := w1 - w0 }, f⟩) :: vEnvStrip)) ?_
        funext ch r dx; dsimp only [sliceTensorW]; simp only [Nat.div_one, Nat.mod_one, Nat.add_zero]
        exact congrArg act.eval (stripW_neConv1x1_eval_eq t (hInW.symm ▸ hW1) ch.val r.val dx.val dx.isLt)
      · have hluS := wEnvSliceMatch_lookup_one hGt1 hInW1 hMatch hlu
        refine ⟨_, ?_, hMatch.cons_one outId hOutH hOutW1 _⟩
        dsimp only [stripNodeW, evalDagNode]
        rw [stripDimsW_of_one hNe1 hInW1, stripDimsW_of_one hNe1 hOutW1, hluS]
        simp only [Nat.mul_one, hEff, ↓reduceDIte]; rfl
  · exact evalDagNode_neConvQuant1x1_elim hEvFull fun t outTFull hlu hEqFull hv => by
      subst hv
      rcases hWs with ⟨hInW, hOutW⟩ | ⟨hInW1, hOutW1⟩
      · have hluS := wEnvSliceMatch_lookup_full hGt1 hInW hMatch hlu
        have hW1In : w1 ≤ inDims.w := hInW.symm ▸ hW1
        have hW1Out : w1 ≤ outDims.w := hOutW.symm ▸ hW1
        have hEqStrip := evalNeConvQuantTensor_pointwise_eq (c := inDims.c) (h1 := inDims.h) (w1 := inDims.w)
          (h2 := inDims.h) (w2 := w1 - w0) (outD1 := outDims) (outD2 := { outDims with w := w1 - w0 })
          (fCh := id) (fRow := id) (fCol := fun dx => ⟨w0 + dx.val, StripHelpers.add_lt_of_sub_lt dx.isLt hW1Out⟩)
          (outT2 := sliceTensorW outDims outTFull w0 w1 hW1Out) (t2 := sliceTensorW inDims t w0 w1 hW1In)
          (fun _ _ _ => rfl)
          (fun _ _ oc oy ox => stripW_neConv1x1_eval_eq t hW1In oc.val oy.val ox.val ox.isLt)
          (fun _ _ _ _ _ _ _ _ _ _ oc oy ox => stripW_neConvQuantInt1x1_eval_eq t hW1In oc.val oy.val ox.val ox.isLt)
          hEqFull
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_full hInW, stripDimsW_of_full hOutW, hluS]; simp only [hEqStrip, ↓reduceDIte],
          hMatch.cons_full outId hOutH hOutW outTFull⟩
      · have hluS := wEnvSliceMatch_lookup_one hGt1 hInW1 hMatch hlu
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_one hNe1 hInW1, stripDimsW_of_one hNe1 hOutW1, hluS]; simp only [hEqFull, ↓reduceDIte],
          hMatch.cons_one outId hOutH hOutW1 outTFull⟩

theorem evalDagNodes_stripNodeW
    {wFull w0 w1 : Nat} (hGt1 : 1 < wFull) (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFullF : DagEnv} {nodes : List DagAneNode}
    (hElig : ∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEv : evalDagNodes vEnvFull nodes = some vEnvFullF) :
    ∃ vEnvStripF, evalDagNodes vEnvStrip (nodes.map (stripNodeW wFull (w1 - w0))) = some vEnvStripF ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFullF vEnvStripF :=
  evalDagNodes_rel_pres (fun hE hM h => evalDagNode_stripNodeW hGt1 hW01 hW1 hE hM h) hElig hMatch hEv


end Vane.Proofs
