module

public import Vane.Proofs.ProofHelpers
public import Vane.VerifyTileView
public import Vane.Proofs.VerifyTile.Env

public section

/-! Shared helpers, transpose-conjugation duality, and H-axis spatial-match lemmas for
    `Vane.Proofs.VerifyTileView.Macros{H,W}`. -/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.Hwx Vane.Verify Vane.Pe Vane.Tiling
open Vane.IR Vane.Ane Vane.Backend.SpatialTile Vane.VerifyTile Vane.VerifyTileView
open Vane.Spec Vane.Spec.Machine Vane.Proofs.ProofHelpers

namespace MacrosCommon

scoped instance tensorDimsLawfulBEq : LawfulBEq TensorDims where
  eq_of_beq {a b} h := by
    rcases a with ⟨c1, h1, w1⟩; rcases b with ⟨c2, h2, w2⟩
    have h' : (c1 == c2 && (h1 == h2 && w1 == w2)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'; rcases h' with ⟨rfl, rfl, rfl⟩; rfl
  rfl {a} := by
    rcases a with ⟨c1, h1, w1⟩; change (c1 == c1 && (h1 == h1 && w1 == w1)) = true; simp

end MacrosCommon

open scoped MacrosCommon

-- ============================================================================
-- 1. Arithmetic, Environment Skip & Node Evaluation Helpers
-- ============================================================================

theorem div_mod_3 {a b c B C : Nat} (hb : b < B) (hc : c < C) :
    let flat := (a * B + b) * C + c
    flat / (B * C) = a ∧ (flat % (B * C)) / C = b ∧ (flat % (B * C)) % C = c := by
  intro flat
  have hFlat : flat = a * (B * C) + (b * C + c) := by
    dsimp only [flat]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hRemLt : b * C + c < B * C := mul_add_lt_mul hb hc
  have hDiv : flat / (B * C) = a := by rw [hFlat, mul_add_div hRemLt]
  have hMod : flat % (B * C) = b * C + c := by rw [hFlat, mul_add_mod hRemLt]
  exact ⟨hDiv, by rw [hMod, mul_add_div hc], by rw [hMod, mul_add_mod hc]⟩

private theorem lookupDagVal_append_skip {stEnv : List (ValueId × TileValState)} (env : DagEnv)
    {v : ValueId} {st : TileValState} (hlu : lookupTileState stEnv v = some st) :
    ∀ (skip : List (ValueId × DagVal)),
      (∀ p ∈ skip, lookupTileState stEnv p.1 = none) →
      lookupDagVal (skip ++ env) v = lookupDagVal env v
  | [], _ => rfl
  | (u, val) :: rest, hSkip => by
    have hNone := hSkip (u, val) (List.mem_cons_self ..)
    have hNe : (u == v) = false := by
      cases h : u == v with
      | false => rfl
      | true => exfalso; rw [beq_iff_eq.mp h] at hNone; rw [hlu] at hNone; cases hNone
    change (if (u == v) = true then some val else lookupDagVal (rest ++ env) v) = lookupDagVal env v
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    exact lookupDagVal_append_skip env hlu rest (fun p hp => hSkip p (List.mem_cons_of_mem _ hp))

theorem tileEnvMatches_cons_skip
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {outId : ValueId} {fOut tOut : DagVal} {outSt : TileValState}
    {fSkip tSkip : List (ValueId × DagVal)}
    (hPrev : TileEnvMatches stEnv fEnv tEnv)
    (hFSkip : ∀ p ∈ fSkip, lookupTileState stEnv p.1 = none)
    (hTSkip : ∀ p ∈ tSkip, lookupTileState stEnv p.1 = none)
    (hHead : TileValMatches ((outId, fOut) :: (fSkip ++ fEnv))
                            ((outId, tOut) :: (tSkip ++ tEnv)) outId outSt) :
    TileEnvMatches ((outId, outSt) :: stEnv)
      ((outId, fOut) :: (fSkip ++ fEnv))
      ((outId, tOut) :: (tSkip ++ tEnv)) := by
  intro v st hlu; unfold lookupTileState at hlu
  by_cases hEq : outId == v
  · simp only [hEq, ↓reduceIte, Option.some.injEq] at hlu; subst hlu; rw [← beq_iff_eq.mp hEq]; exact hHead
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hlu
    have hF := lookupDagVal_append_skip fEnv hlu fSkip hFSkip
    have hT := lookupDagVal_append_skip tEnv hlu tSkip hTSkip
    have hOld := hPrev v st hlu
    cases st with
    | constAnchor => trivial
    | broadcast1x1 =>
      intro fd ft td tt hFL hTL
      simp only [lookupDagVal, hEq, Bool.false_eq_true, ↓reduceIte, hF, hT] at hFL hTL
      exact hOld fd ft td tt hFL hTL
    | spatial ySt xSt =>
      refine ⟨hOld.1, hOld.2.1, fun fd ft td tt hFL hTL => ?_⟩
      simp only [lookupDagVal, hEq, Bool.false_eq_true, ↓reduceIte, hF, hT] at hFL hTL
      exact hOld.2.2 fd ft td tt hFL hTL

theorem eval_3nodes_split {env env' : DagEnv} {n0 n1 n2 : DagAneNode}
    (hEv : evalDagNodes env [n0, n1, n2] = some env') :
    ∃ e1 e2, evalDagNode env n0 = some e1 ∧ evalDagNode e1 n1 = some e2 ∧ evalDagNode e2 n2 = some env' := by
  simp only [evalDagNodes] at hEv
  cases h0 : evalDagNode env n0 with | none => simp [h0] at hEv | some e1 =>
  simp only [h0] at hEv
  cases h1 : evalDagNode e1 n1 with | none => simp [h1] at hEv | some e2 =>
  simp only [h1] at hEv
  cases h2 : evalDagNode e2 n2 with | none => simp [h2] at hEv | some e3 =>
  simp only [h2, Option.some.injEq] at hEv; subst hEv; exact ⟨e1, e2, rfl, h1, h2⟩

theorem eval_reshape_step {env env' : DagEnv} {inId outId : ValueId} {inD outD : TensorDims}
    (hEv : evalDagNode env (.reshape inId outId inD outD false) = some env') :
    ∃ (tIn : Tensor UInt16 inD) (tOut : Tensor UInt16 outD),
      lookupDagVal env inId = some ⟨inD, tIn⟩ ∧ env' = (outId, ⟨outD, tOut⟩) :: env ∧
      0 < inD.c ∧ 0 < inD.h ∧ 0 < inD.w ∧
      ∀ (ch : Fin outD.c) (r : Fin outD.h) (col : Fin outD.w),
        let flat := (ch.val * outD.h + r.val) * outD.w + col.val
        ∃ (hc : flat / (inD.h * inD.w) < inD.c)
          (hr : (flat % (inD.h * inD.w)) / inD.w < inD.h)
          (hw : (flat % (inD.h * inD.w)) % inD.w < inD.w),
          tOut ch r col = tIn ⟨flat / (inD.h * inD.w), hc⟩
            ⟨(flat % (inD.h * inD.w)) / inD.w, hr⟩ ⟨(flat % (inD.h * inD.w)) % inD.w, hw⟩ := by
  unfold evalDagNode at hEv
  cases hLu : lookupDagVal env inId with | none => simp [hLu] at hEv | some p =>
  rcases p with ⟨d, tIn⟩; simp only [hLu] at hEv
  obtain ⟨⟨hDEq, hc0, hh0, hw0, hCard⟩, hSome⟩ := option_dite_some hEv
  subst hDEq; cases hSome
  refine ⟨tIn, _, rfl, rfl, hc0, hh0, hw0, fun ch r col => ?_⟩
  dsimp only
  have hhw : 0 < d.h * d.w := Nat.mul_pos hh0 hw0
  have hFlatLt : (ch.val * outD.h + r.val) * outD.w + col.val < d.c * (d.h * d.w) := by
    have h1 := mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt
    rw [← hCard, Nat.mul_assoc] at h1; exact h1
  refine ⟨Nat.div_lt_of_lt_mul (Nat.mul_comm d.c (d.h * d.w) ▸ hFlatLt),
    Nat.div_lt_of_lt_mul (Nat.mul_comm d.h d.w ▸ Nat.mod_lt _ hhw), Nat.mod_lt _ hw0, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem eval_transpose_step {env env' : DagEnv} {inId outId : ValueId}
    {inD outD : TensorDims} {perm : Array Nat}
    (hEv : evalDagNode env (.transpose inId outId inD outD perm) = some env') :
    ∃ (tIn : Tensor UInt16 inD) (tOut : Tensor UInt16 outD),
      lookupDagVal env inId = some ⟨inD, tIn⟩ ∧ env' = (outId, ⟨outD, tOut⟩) :: env ∧
      ∀ (ch : Fin outD.c) (r : Fin outD.h) (col : Fin outD.w),
        let cIn := transposeReadCoord perm ch.val r.val col.val 1
        let yIn := transposeReadCoord perm ch.val r.val col.val 2
        let xIn := transposeReadCoord perm ch.val r.val col.val 3
        tOut ch r col =
          if hc : cIn < inD.c ∧ yIn < inD.h ∧ xIn < inD.w then
            tIn ⟨cIn, hc.1⟩ ⟨yIn, hc.2.1⟩ ⟨xIn, hc.2.2⟩
          else 0x0000 := by
  unfold evalDagNode at hEv
  cases hLu : lookupDagVal env inId with | none => simp [hLu] at hEv | some p =>
  rcases p with ⟨d, tIn⟩; simp only [hLu] at hEv
  obtain ⟨rfl, hSome⟩ := option_dite_some hEv; cases hSome
  exact ⟨tIn, _, rfl, rfl, fun _ _ _ => rfl⟩

theorem eval_rtr_3nodes {env env' : DagEnv} {inId v0 v1 outId : ValueId}
    {inD outD : TensorDims} {mC mH mW : Nat}
    (hEv : evalDagNodes env [
        .reshape inId v0 inD { c := mC, h := mH, w := mW } false,
        .transpose v0 v1 { c := mC, h := mH, w := mW } { c := mH, h := mC, w := mW } #[0, 2, 1, 3],
        .reshape v1 outId { c := mH, h := mC, w := mW } outD false
      ] = some env') :
    ∃ (tIn : Tensor UInt16 inD) (t0 : Tensor UInt16 { c := mC, h := mH, w := mW })
      (t1 : Tensor UInt16 { c := mH, h := mC, w := mW }) (tOut : Tensor UInt16 outD),
      lookupDagVal env inId = some ⟨inD, tIn⟩ ∧
      env' = (outId, ⟨outD, tOut⟩) :: (v1, ⟨{ c := mH, h := mC, w := mW }, t1⟩) ::
             (v0, ⟨{ c := mC, h := mH, w := mW }, t0⟩) :: env ∧
      0 < inD.c ∧
      (∀ (ch : Fin mC) (r : Fin mH) (col : Fin mW),
        let flat := (ch.val * mH + r.val) * mW + col.val
        ∃ hc hr hw, t0 ch r col = tIn ⟨flat / (inD.h * inD.w), hc⟩
          ⟨(flat % (inD.h * inD.w)) / inD.w, hr⟩ ⟨(flat % (inD.h * inD.w)) % inD.w, hw⟩) ∧
      (∀ (ch : Fin mH) (r : Fin mC) (col : Fin mW), t1 ch r col = t0 r ch col) ∧
      (∀ (ch : Fin outD.c) (r : Fin outD.h) (col : Fin outD.w),
        let flat := (ch.val * outD.h + r.val) * outD.w + col.val
        ∃ hc hr hw, tOut ch r col = t1 ⟨flat / (mC * mW), hc⟩
          ⟨(flat % (mC * mW)) / mW, hr⟩ ⟨(flat % (mC * mW)) % mW, hw⟩) := by
  obtain ⟨e1, e2, h0, h1, h2⟩ := eval_3nodes_split hEv
  obtain ⟨tIn, t0, hLu0, rfl, hCinPos, _, _, hR0⟩ := eval_reshape_step h0
  obtain ⟨t0', t1, hLu1, rfl, hTrRaw⟩ := eval_transpose_step h1
  simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hLu1
  cases eq_of_heq hLu1.2
  obtain ⟨t1', tOut, hLu2, rfl, _, _, _, hR2⟩ := eval_reshape_step h2
  simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hLu2
  cases eq_of_heq hLu2.2
  refine ⟨tIn, t0, t1, tOut, hLu0, rfl, hCinPos, hR0, fun ch r col => ?_, hR2⟩
  have h1' : transposeReadCoord #[0, 2, 1, 3] ch.val r.val col.val 1 = r.val := rfl
  have h2' : transposeReadCoord #[0, 2, 1, 3] ch.val r.val col.val 2 = ch.val := rfl
  have h3' : transposeReadCoord #[0, 2, 1, 3] ch.val r.val col.val 3 = col.val := rfl
  have hc : r.val < mC ∧ ch.val < mH ∧ col.val < mW := ⟨r.isLt, ch.isLt, col.isLt⟩
  simpa only [h1', h2', h3', hc, and_self, ↓reduceDIte] using hTrRaw ch r col

theorem evalDagNodes_append {env env' : DagEnv} {xs ys : List DagAneNode}
    (h : evalDagNodes env (xs ++ ys) = some env') :
    ∃ mid, evalDagNodes env xs = some mid ∧ evalDagNodes mid ys = some env' := by
  induction xs generalizing env with
  | nil => exact ⟨env, rfl, h⟩
  | cons x rest ih =>
    simp only [List.cons_append, evalDagNodes] at h ⊢
    cases hx : evalDagNode env x with
    | none => simp [hx] at h
    | some e1 => simp only [hx] at h ⊢; exact ih h

theorem eval_wrap_W5_of_H3
    {env env' : DagEnv} {inId v0 v1 v2 v3 outId : ValueId}
    {cIn cOut H W WOut : Nat} {n1 n2 n3 : DagAneNode}
    {P : Tensor UInt16 { c := cIn, h := W, w := H } → Tensor UInt16 { c := cOut, h := WOut, w := H } → Prop}
    (hTr : ∀ {e e' : DagEnv} {i o : ValueId} {c h w : Nat},
      evalDagNode e (.transpose i o { c := c, h := h, w := w } { c := c, h := w, w := h } #[0, 1, 3, 2]) = some e' →
      ∃ (tI : Tensor UInt16 { c := c, h := h, w := w }) (tO : Tensor UInt16 { c := c, h := w, w := h }),
        lookupDagVal e i = some ⟨{ c := c, h := h, w := w }, tI⟩ ∧
        e' = (o, ⟨{ c := c, h := w, w := h }, tO⟩) :: e ∧
        ∀ (ch : Fin c) (r : Fin w) (col : Fin h), tO ch r col = tI ch col r)
    (hMid : ∀ {e1 e4 : DagEnv},
      evalDagNodes e1 [n1, n2, n3] = some e4 →
      ∃ (t0 : Tensor UInt16 { c := cIn, h := W, w := H }) (v1V v2V : DagVal)
        (t3 : Tensor UInt16 { c := cOut, h := WOut, w := H }),
        lookupDagVal e1 v0 = some ⟨{ c := cIn, h := W, w := H }, t0⟩ ∧
        e4 = (v3, ⟨{ c := cOut, h := WOut, w := H }, t3⟩) :: (v2, v2V) :: (v1, v1V) :: e1 ∧ P t0 t3)
    (hEv : evalDagNodes env [
        .transpose inId v0 { c := cIn, h := H, w := W } { c := cIn, h := W, w := H } #[0, 1, 3, 2],
        n1, n2, n3,
        .transpose v3 outId { c := cOut, h := WOut, w := H } { c := cOut, h := H, w := WOut } #[0, 1, 3, 2]
      ] = some env') :
    ∃ (tIn : Tensor UInt16 { c := cIn, h := H, w := W }) (t0 : Tensor UInt16 { c := cIn, h := W, w := H })
      (v1V v2V : DagVal) (t3 : Tensor UInt16 { c := cOut, h := WOut, w := H })
      (tOut : Tensor UInt16 { c := cOut, h := H, w := WOut }),
      lookupDagVal env inId = some ⟨{ c := cIn, h := H, w := W }, tIn⟩ ∧
      env' = (outId, ⟨{ c := cOut, h := H, w := WOut }, tOut⟩) ::
             (v3, ⟨{ c := cOut, h := WOut, w := H }, t3⟩) :: (v2, v2V) :: (v1, v1V) ::
             (v0, ⟨{ c := cIn, h := W, w := H }, t0⟩) :: env ∧
      (∀ (ch : Fin cIn) (r : Fin W) (col : Fin H), t0 ch r col = tIn ch col r) ∧ P t0 t3 ∧
      (∀ (ch : Fin cOut) (r : Fin H) (col : Fin WOut), tOut ch r col = t3 ch col r) := by
  obtain ⟨e1, hE0, hRest⟩ := evalDagNodes_append (xs := [_]) (ys := [n1, n2, n3, _]) hEv
  obtain ⟨e4, hEMid, hE4⟩ := evalDagNodes_append (xs := [n1, n2, n3]) (ys := [_]) hRest
  dsimp only [evalDagNodes] at hE0 hE4
  cases h0 : evalDagNode env _ with | none => rw [h0] at hE0; cases hE0 | some e1' =>
  rw [h0] at hE0; cases hE0
  cases h4 : evalDagNode e4 _ with | none => rw [h4] at hE4; cases hE4 | some e5' =>
  rw [h4] at hE4; cases hE4
  obtain ⟨tIn, t0, hLu, rfl, hTr0⟩ := hTr h0
  obtain ⟨t0', v1V, v2V, t3, hLu0, rfl, hP⟩ := hMid hEMid
  simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hLu0
  cases eq_of_heq hLu0.2
  obtain ⟨t3', tOut, hLu3, rfl, hTr4⟩ := hTr h4
  simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hLu3
  cases eq_of_heq hLu3.2
  exact ⟨tIn, t0, v1V, v2V, t3, tOut, hLu, rfl, hTr0, hP, hTr4⟩

-- ============================================================================
-- 2. Validator `do`-Block Extractor Helpers
-- ============================================================================

theorem withReshape_ok {β : Type} {err : String} {nd : DagAneNode}
    {k : ValueId → ValueId → TensorDims → TensorDims → Bool → Except String β} {b : β}
    (h : withReshape err nd k = .ok b) :
    ∃ inId outId inDims outDims applyNorm,
      nd = .reshape inId outId inDims outDims applyNorm ∧ k inId outId inDims outDims applyNorm = .ok b := by
  unfold withReshape at h
  cases nd with | reshape _ _ _ _ _ => exact ⟨_, _, _, _, _, rfl, h⟩ | _ => cases h

theorem withTranspose_ok {β : Type} {err : String} {nd : DagAneNode}
    {k : ValueId → ValueId → TensorDims → TensorDims → Array Nat → Except String β} {b : β}
    (h : withTranspose err nd k = .ok b) :
    ∃ inId outId inDims outDims perm,
      nd = .transpose inId outId inDims outDims perm ∧ k inId outId inDims outDims perm = .ok b := by
  unfold withTranspose at h
  cases nd with | transpose _ _ _ _ _ => exact ⟨_, _, _, _, _, rfl, h⟩ | _ => cases h

theorem withHwConcat_ok {β : Type} {err : String} {nd : DagAneNode}
    {k : List ValueId → ValueId → List TensorDims → TensorDims → Nat → Except String β} {b : β}
    (h : withHwConcat err nd k = .ok b) :
    ∃ inIds outId inDims outDims axis,
      nd = .hwConcat inIds outId inDims outDims axis ∧ k inIds outId inDims outDims axis = .ok b := by
  unfold withHwConcat at h
  cases nd with | hwConcat _ _ _ _ _ => exact ⟨_, _, _, _, _, rfl, h⟩ | _ => cases h

theorem except_ite_throw_4 {β : Type} {c1 c2 c3 c4 : Bool} {e1 e2 e3 e4 : String}
    {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      if c4 then throw e4
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false ∧ k = .ok b :=
  let h1 := except_ite_throw_ok h; let h2 := except_ite_throw_3 h1.2
  ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

theorem lookupSpatial_ok {β : Type} {stEnv : List (ValueId × TileValState)} {v : ValueId}
    {eMiss eKind : String} {k : AxisValidState → AxisValidState → Except String β} {b : β}
    (h : (do
      let inSt ← match lookupTileState stEnv v with | some s => pure s | none => throw eMiss
      match inSt with | .spatial yIn xIn => k yIn xIn | _ => throw eKind) = .ok b) :
    ∃ yIn xIn, lookupTileState stEnv v = some (.spatial yIn xIn) ∧ k yIn xIn = .ok b := by
  cases hLu : lookupTileState stEnv v with
  | none => rw [hLu] at h; cases h
  | some s =>
    rw [hLu] at h; have h' := except_bind_pure_ok h
    cases s with | spatial yIn xIn => exact ⟨yIn, xIn, rfl, h'⟩ | _ => cases h'

-- ============================================================================
-- 3. Pure Spatial-Pair Match & Transpose-Conjugation Duality (H-axis ↔ W-axis)
-- ============================================================================

/-- Pure tensor-level spatial match corresponding to `TileValMatches _ _ _ (.spatial ySt xSt)`. -/
@[expose] def SpatialPairMatch (ySt xSt : AxisValidState) {fD tD : TensorDims}
    (fT : Tensor UInt16 fD) (tT : Tensor UInt16 tD) : Prop :=
  AxisStateInv ySt ∧ AxisStateInv xSt ∧
  fD.c = tD.c ∧ fD.h = ySt.fullDim ∧ fD.w = xSt.fullDim ∧ tD.h = ySt.tileDim ∧ tD.w = xSt.tileDim ∧
  ∀ (ch y x : Nat) (hchF : ch < fD.c) (hchT : ch < tD.c),
    ySt.validLo ≤ y → y < ySt.validHi → xSt.validLo ≤ x → x < xSt.validHi →
    ∀ (hyF : y < fD.h) (hxF : x < fD.w) (hyT : y - ySt.origin < tD.h) (hxT : x - xSt.origin < tD.w),
      tT ⟨ch, hchT⟩ ⟨y - ySt.origin, hyT⟩ ⟨x - xSt.origin, hxT⟩ = fT ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩

theorem spatialPairMatch_of_env {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {v : ValueId} {ySt xSt : AxisValidState} {fD tD : TensorDims}
    {fT : Tensor UInt16 fD} {tT : Tensor UInt16 tD}
    (hInv : TileEnvMatches stEnv fEnv tEnv) (hLu : lookupTileState stEnv v = some (.spatial ySt xSt))
    (hF : lookupDagVal fEnv v = some ⟨fD, fT⟩) (hT : lookupDagVal tEnv v = some ⟨tD, tT⟩) :
    SpatialPairMatch ySt xSt fT tT :=
  let hM := hInv v (.spatial ySt xSt) hLu
  ⟨hM.1, hM.2.1, hM.2.2 fD fT tD tT hF hT⟩

theorem spatialPairMatch_to_env {stEnv : List (ValueId × TileValState)} {fEnv' tEnv' : DagEnv}
    {outId : ValueId} {yOut xOut : AxisValidState} {fD tD : TensorDims}
    {fT : Tensor UInt16 fD} {tT : Tensor UInt16 tD}
    (hF : lookupDagVal fEnv' outId = some ⟨fD, fT⟩)
    (hT : lookupDagVal tEnv' outId = some ⟨tD, tT⟩)
    (hSkip : TileValMatches fEnv' tEnv' outId (.spatial yOut xOut) →
      TileEnvMatches ((outId, .spatial yOut xOut) :: stEnv) fEnv' tEnv')
    (hM : SpatialPairMatch yOut xOut fT tT) :
    TileEnvMatches ((outId, .spatial yOut xOut) :: stEnv) fEnv' tEnv' := by
  refine hSkip ⟨hM.1, hM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
  rw [hF] at hF2; rw [hT] at hT2
  simp only [Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
  rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
  cases eq_of_heq hft2; cases eq_of_heq htt2; exact hM.2.2

/-- Transpose-conjugation duality: `transpose #[0, 1, 3, 2]` swaps `ySt` and `xSt` in `SpatialPairMatch`. -/
theorem transpose0132_spatialMatch {ySt xSt : AxisValidState} {c : Nat}
    {fInT : Tensor UInt16 { c := c, h := ySt.fullDim, w := xSt.fullDim }}
    {tInT : Tensor UInt16 { c := c, h := ySt.tileDim, w := xSt.tileDim }}
    {fOutT : Tensor UInt16 { c := c, h := xSt.fullDim, w := ySt.fullDim }}
    {tOutT : Tensor UInt16 { c := c, h := xSt.tileDim, w := ySt.tileDim }}
    (hIn : SpatialPairMatch ySt xSt fInT tInT)
    (hFTr : ∀ (ch : Fin c) (r : Fin xSt.fullDim) (col : Fin ySt.fullDim), fOutT ch r col = fInT ch col r)
    (hTTr : ∀ (ch : Fin c) (r : Fin xSt.tileDim) (col : Fin ySt.tileDim), tOutT ch r col = tInT ch col r) :
    SpatialPairMatch xSt ySt fOutT tOutT :=
  ⟨hIn.2.1, hIn.1, rfl, rfl, rfl, rfl, rfl,
    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => by
      rw [hTTr ⟨ch, hchT⟩ ⟨y - xSt.origin, hyT⟩ ⟨x - ySt.origin, hxT⟩,
          hFTr ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩]
      exact hIn.2.2.2.2.2.2.2 ch x y hchF hchT hxLo hxHi hyLo hyHi hxF hyF hxT hyT⟩

theorem d2sH_spatialMatch {yIn xIn : AxisValidState} {sH cOut : Nat} (hSH : 2 ≤ sH)
    {fInT : Tensor UInt16 { c := sH * cOut, h := yIn.fullDim, w := xIn.fullDim }}
    {tInT : Tensor UInt16 { c := sH * cOut, h := yIn.tileDim, w := xIn.tileDim }}
    {fOutT : Tensor UInt16 { c := cOut, h := yIn.fullDim * sH, w := xIn.fullDim }}
    {tOutT : Tensor UInt16 { c := cOut, h := yIn.tileDim * sH, w := xIn.tileDim }}
    (hIn : SpatialPairMatch yIn xIn fInT tInT)
    (hUp : AxisStateInv (scaleUpAxis yIn sH) ∧
      ∀ y, (scaleUpAxis yIn sH).validLo ≤ y → y < (scaleUpAxis yIn sH).validHi →
        yIn.validLo ≤ y / sH ∧ y / sH < yIn.validHi ∧
        (y - yIn.origin * sH) / sH = y / sH - yIn.origin ∧ (y - yIn.origin * sH) % sH = y % sH)
    (hFPix : ∀ (ch : Fin cOut) (r : Fin (yIn.fullDim * sH)) (col : Fin xIn.fullDim),
      have hq : r.val / sH < yIn.fullDim := Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.fullDim sH ▸ r.isLt)
      have hp : r.val % sH < sH := Nat.mod_lt r.val (by omega)
      fOutT ch r col = fInT ⟨(r.val % sH) * cOut + ch.val, mul_add_lt_mul hp ch.isLt⟩ ⟨r.val / sH, hq⟩ col)
    (hTPix : ∀ (ch : Fin cOut) (r : Fin (yIn.tileDim * sH)) (col : Fin xIn.tileDim),
      have hq : r.val / sH < yIn.tileDim := Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.tileDim sH ▸ r.isLt)
      have hp : r.val % sH < sH := Nat.mod_lt r.val (by omega)
      tOutT ch r col = tInT ⟨(r.val % sH) * cOut + ch.val, mul_add_lt_mul hp ch.isLt⟩ ⟨r.val / sH, hq⟩ col) :
    SpatialPairMatch (scaleUpAxis yIn sH) xIn fOutT tOutT := by
  refine ⟨hUp.1, hIn.2.1, rfl, rfl, rfl, rfl, rfl,
    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
  obtain ⟨hyDivLo, hyDivHi, hySubDiv, hySubMod⟩ := hUp.2 y hyLo hyHi
  dsimp only [scaleUpAxis] at hyT ⊢
  rw [hTPix ⟨ch, hchT⟩ ⟨y - yIn.origin * sH, hyT⟩ ⟨x - xIn.origin, hxT⟩,
      hFPix ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩]
  have hMod := Nat.mod_lt y (by omega : 0 < sH)
  have hqF := Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.fullDim sH ▸ hyF)
  have hqT := Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.tileDim sH ▸ hyT)
  have hInEq := hIn.2.2.2.2.2.2.2 ((y % sH) * cOut + ch) (y / sH) x
    (mul_add_lt_mul hMod hchF) (mul_add_lt_mul hMod hchT)
    hyDivLo hyDivHi hxLo hxHi hqF hxF (hySubDiv ▸ hqT) hxT
  exact (show tInT ⟨((y - yIn.origin * sH) % sH) * cOut + ch, _⟩ ⟨(y - yIn.origin * sH) / sH, _⟩ ⟨x - xIn.origin, hxT⟩ =
      tInT ⟨(y % sH) * cOut + ch, _⟩ ⟨y / sH - yIn.origin, _⟩ ⟨x - xIn.origin, hxT⟩ by
    have h1 : (⟨((y - yIn.origin * sH) % sH) * cOut + ch, mul_add_lt_mul (Nat.mod_lt _ (by omega)) hchT⟩ : Fin (sH * cOut)) =
      ⟨(y % sH) * cOut + ch, mul_add_lt_mul hMod hchT⟩ := Fin.ext (by dsimp only; rw [hySubMod])
    have h2 : (⟨(y - yIn.origin * sH) / sH, hqT⟩ : Fin yIn.tileDim) = ⟨y / sH - yIn.origin, hySubDiv ▸ hqT⟩ := Fin.ext hySubDiv
    rw [h1, h2]).trans hInEq

theorem s2dH_spatialMatch {yIn xIn yOut : AxisValidState} {b cIn : Nat} (hCInPos : 0 < cIn)
    (hYOutInv : AxisStateInv yOut) (hFullEq : yIn.fullDim = yOut.fullDim * b) (hTileEq : yIn.tileDim = yOut.tileDim * b)
    (hDownStep : ∀ y p, yOut.validLo ≤ y → y < yOut.validHi → p < b →
      yIn.validLo ≤ y * b + p ∧ y * b + p < yIn.validHi ∧ (y - yOut.origin) * b + p = y * b + p - yIn.origin)
    {fInT : Tensor UInt16 { c := cIn, h := yIn.fullDim, w := xIn.fullDim }}
    {tInT : Tensor UInt16 { c := cIn, h := yIn.tileDim, w := xIn.tileDim }}
    {fOutT : Tensor UInt16 { c := b * cIn, h := yOut.fullDim, w := xIn.fullDim }}
    {tOutT : Tensor UInt16 { c := b * cIn, h := yOut.tileDim, w := xIn.tileDim }}
    (hIn : SpatialPairMatch yIn xIn fInT tInT)
    (hFPix : ∀ (ch : Fin (b * cIn)) (r : Fin yOut.fullDim) (col : Fin xIn.fullDim),
      have hp : ch.val / cIn < b := Nat.div_lt_of_lt_mul (Nat.mul_comm b cIn ▸ ch.isLt)
      fOutT ch r col = fInT ⟨ch.val % cIn, Nat.mod_lt ch.val hCInPos⟩ ⟨r.val * b + ch.val / cIn, hFullEq ▸ mul_add_lt_mul r.isLt hp⟩ col)
    (hTPix : ∀ (ch : Fin (b * cIn)) (r : Fin yOut.tileDim) (col : Fin xIn.tileDim),
      have hp : ch.val / cIn < b := Nat.div_lt_of_lt_mul (Nat.mul_comm b cIn ▸ ch.isLt)
      tOutT ch r col = tInT ⟨ch.val % cIn, Nat.mod_lt ch.val hCInPos⟩ ⟨r.val * b + ch.val / cIn, hTileEq ▸ mul_add_lt_mul r.isLt hp⟩ col) :
    SpatialPairMatch yOut xIn fOutT tOutT := by
  refine ⟨hYOutInv, hIn.2.1, rfl, rfl, rfl, rfl, rfl,
    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
  have hp : ch / cIn < b := Nat.div_lt_of_lt_mul (Nat.mul_comm b cIn ▸ hchF)
  have hc0 : ch % cIn < cIn := Nat.mod_lt ch hCInPos
  obtain ⟨hyInLo, hyInHi, hyInSub⟩ := hDownStep y (ch / cIn) hyLo hyHi hp
  have hyInF : y * b + ch / cIn < yIn.fullDim := hFullEq ▸ mul_add_lt_mul hyF hp
  have hyInT : (y - yOut.origin) * b + ch / cIn < yIn.tileDim := hTileEq ▸ mul_add_lt_mul hyT hp
  rw [hTPix ⟨ch, hchT⟩ ⟨y - yOut.origin, hyT⟩ ⟨x - xIn.origin, hxT⟩,
      hFPix ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩]
  have hInEq := hIn.2.2.2.2.2.2.2 (ch % cIn) (y * b + ch / cIn) x hc0 hc0
    hyInLo hyInHi hxLo hxHi hyInF hxF (hyInSub ▸ hyInT) hxT
  exact (show tInT ⟨ch % cIn, hc0⟩ ⟨(y - yOut.origin) * b + ch / cIn, hyInT⟩ ⟨x - xIn.origin, hxT⟩ =
      tInT ⟨ch % cIn, hc0⟩ ⟨y * b + ch / cIn - yIn.origin, hyInSub ▸ hyInT⟩ ⟨x - xIn.origin, hxT⟩ by
    rw [show (⟨(y - yOut.origin) * b + ch / cIn, hyInT⟩ : Fin yIn.tileDim) = ⟨y * b + ch / cIn - yIn.origin, hyInSub ▸ hyInT⟩ from Fin.ext hyInSub]).trans hInEq

theorem upsampleH_spatialMatch {yIn xIn : AxisValidState} {sh C : Nat}
    {fInT : Tensor UInt16 { c := C, h := yIn.fullDim, w := xIn.fullDim }}
    {tInT : Tensor UInt16 { c := C, h := yIn.tileDim, w := xIn.tileDim }}
    {fOutT : Tensor UInt16 { c := C, h := yIn.fullDim * sh, w := xIn.fullDim }}
    {tOutT : Tensor UInt16 { c := C, h := yIn.tileDim * sh, w := xIn.tileDim }}
    (hIn : SpatialPairMatch yIn xIn fInT tInT)
    (hUp : AxisStateInv (scaleUpAxis yIn sh) ∧
      ∀ y, (scaleUpAxis yIn sh).validLo ≤ y → y < (scaleUpAxis yIn sh).validHi →
        yIn.validLo ≤ y / sh ∧ y / sh < yIn.validHi ∧
        (y - yIn.origin * sh) / sh = y / sh - yIn.origin ∧ (y - yIn.origin * sh) % sh = y % sh)
    (hFPix : ∀ (ch : Fin C) (r : Fin (yIn.fullDim * sh)) (col : Fin xIn.fullDim),
      fOutT ch r col = fInT ch ⟨r.val / sh, Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.fullDim sh ▸ r.isLt)⟩ col)
    (hTPix : ∀ (ch : Fin C) (r : Fin (yIn.tileDim * sh)) (col : Fin xIn.tileDim),
      tOutT ch r col = tInT ch ⟨r.val / sh, Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.tileDim sh ▸ r.isLt)⟩ col) :
    SpatialPairMatch (scaleUpAxis yIn sh) xIn fOutT tOutT := by
  refine ⟨hUp.1, hIn.2.1, rfl, rfl, rfl, rfl, rfl,
    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
  obtain ⟨hyDivLo, hyDivHi, hySubDiv, _⟩ := hUp.2 y hyLo hyHi
  dsimp only [scaleUpAxis] at hyT ⊢
  rw [hTPix ⟨ch, hchT⟩ ⟨y - yIn.origin * sh, hyT⟩ ⟨x - xIn.origin, hxT⟩,
      hFPix ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩]
  have hqF := Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.fullDim sh ▸ hyF)
  have hqT := Nat.div_lt_of_lt_mul (Nat.mul_comm yIn.tileDim sh ▸ hyT)
  have hInEq := hIn.2.2.2.2.2.2.2 ch (y / sh) x hchF hchT hyDivLo hyDivHi hxLo hxHi hqF hxF (hySubDiv ▸ hqT) hxT
  exact (show tInT ⟨ch, hchT⟩ ⟨(y - yIn.origin * sh) / sh, hqT⟩ ⟨x - xIn.origin, hxT⟩ =
      tInT ⟨ch, hchT⟩ ⟨y / sh - yIn.origin, hySubDiv ▸ hqT⟩ ⟨x - xIn.origin, hxT⟩ by
    rw [show (⟨(y - yIn.origin * sh) / sh, hqT⟩ : Fin yIn.tileDim) = ⟨y / sh - yIn.origin, hySubDiv ▸ hqT⟩ from Fin.ext hySubDiv]).trans hInEq

end Vane.Proofs
