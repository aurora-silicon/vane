module

import all Vane.VerifyChain
import all Vane.View
import Vane.Proofs.Fp16Helpers
public import Vane.Spec.CoreFp16Sem
public import Vane.VerifyChain
import Vane.Proofs.BackendDag.Concat
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Matmul

public section

/-!
# `neNorm`, `isF16NaN`, Shape4D, and DAG `allP` Lemmas (`Vane.Proofs.VerifyChain.DagNorm`)
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.VerifyChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.Fp16Helpers

theorem shape4DToDims_eq_of_parseDims4D
    {ty : TensorType} {ctx : String} {sh : Shape4D} {d : TensorDims}
    (hT : tensorTypeToShape4D ty ctx = .ok sh)
    (hP : parseDims4D? ty.shape = some d) :
    shape4DToDims sh = d := by
  unfold parseDims4D? at hP
  generalize hL : ty.shape.toList = xs at hP
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  · simp at hP
  · simp at hP
  · simp at hP
  · simp at hP
  · cases a0 with
    | zero => simp at hP
    | succ k =>
      cases k with
      | zero =>
        cases hc : (decide (a1 > 0) && decide (a2 > 0) && decide (a3 > 0)) with
        | true =>
          simp only [hc, ↓reduceIte, Option.some.injEq] at hP
          subst hP
          have hArr : ty.shape = #[1, a1, a2, a3] := by
            have := congrArg List.toArray hL
            simpa using this
          have hOf : Shape4D.ofArray #[1, a1, a2, a3] = .ok { n := 1, c := a1, h := a2, w := a3 } := rfl
          unfold tensorTypeToShape4D at hT
          rw [hArr, hOf] at hT
          cases hT
          rfl
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hP
          cases hP
      | succ _ => simp at hP
  · simp at hP

theorem isF16NaN_false_of_neNorm {u : UInt16} (hu : neNorm u = u) :
    isF16NaN u = false := by
  rcases neNorm_cases hu with rfl | rfl | rfl | ⟨hfin, _⟩
  · rfl
  · rfl
  · rfl
  · unfold isF16NaN
    rw [beq_eq_false_iff_ne.mpr hfin]
    rfl

theorem dagOutputsUncondNorm_implies_dagNormFreeAux
    (normed outIds : List ValueId) (nodes : List DagAneNode)
    (h : dagOutputsUncondNorm normed outIds nodes = true) :
    dagNormFreeAux normed outIds nodes = true := by
  induction nodes generalizing normed with
  | nil => exact h
  | cons nd rest ih =>
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih _ h
      | false =>
        unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
        by_cases hEq : inD == outD
        · simp only [hEq, ↓reduceIte] at h ⊢; exact ih _ h
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih _ h.2⟩
    | transpose inId outId inD outD perm =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      by_cases hEq : perm == #[0, 1, 2, 3]
      · simp only [hEq, ↓reduceIte] at h ⊢; exact ih _ h
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih _ h.2⟩
    | cSlice inId outId inD outD cStart =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | cConcat inIds outId inD outD =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | hwConcat inIds outId inD outD ax =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | matmulJoin inIds outId heads totalM n sliceMs =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h
      exact ih _ h.2
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
    | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ =>
      exact ih _ h

/-- Pointwise scalar predicate lifted to a shaped fp16 tensor. -/
@[expose]
def TensorAllP (P : UInt16 → Prop) (d : TensorDims) (t : Tensor UInt16 d) : Prop :=
  ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), P (t ch r col)

/-- Every value bound in `vEnv` whose `ValueId` is in `S` satisfies `P`. -/
@[expose]
def EnvSetAllP (P : UInt16 → Prop) (S : List ValueId) (vEnv : DagEnv) : Prop :=
  ∀ v, S.contains v = true → ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t

/-- Every value bound in `vEnv` satisfies `P`. -/
@[expose]
def EnvAllP (P : UInt16 → Prop) (vEnv : DagEnv) : Prop :=
  ∀ v d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t

private theorem evalConcatPixel_allP {P : UInt16 → Prop} (h0 : P 0x0000) {hOut wOut : Nat} :
    ∀ {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ e ∈ ts, TensorAllP P e.1 e.2) →
      ∀ ch (r : Fin hOut) (col : Fin wOut), P (evalConcatPixel hOut wOut ts ch r col)
  | [], _, _, _, _ => h0
  | ⟨d, t⟩ :: rest, hall, ch, r, col => by
    unfold evalConcatPixel
    split
    · exact hall ⟨d, t⟩ (List.mem_cons_self ..) _ _ _
    · exact evalConcatPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) _ r col

private theorem evalHwConcatPixel_allP {P : UInt16 → Prop} (h0 : P 0x0000)
    {axis : Nat} {outDims : TensorDims} :
    ∀ {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ e ∈ ts, TensorAllP P e.1 e.2) →
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) coord,
        P (evalHwConcatPixel axis outDims ts ch r col coord)
  | [], _, _, _, _, _ => h0
  | ⟨d, t⟩ :: rest, hall, ch, r, col, coord => by
    unfold evalHwConcatPixel
    split
    · split
      · exact hall ⟨d, t⟩ (List.mem_cons_self ..) _ _ _
      · exact evalHwConcatPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) ch r col _
    · split
      · exact hall ⟨d, t⟩ (List.mem_cons_self ..) _ _ _
      · exact evalHwConcatPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) ch r col _

private theorem evalMatmulJoinPixel_allP {P : UInt16 → Prop} (h0 : P 0x0000) {heads n : Nat} :
    ∀ {ts : List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      (∀ e ∈ ts, TensorAllP P { c := heads * e.1, h := 1, w := n } e.2) →
      ∀ bi remM (ni : Fin n), P (evalMatmulJoinPixel heads n ts bi remM ni)
  | [], _, _, _, _ => h0
  | ⟨mi, t⟩ :: rest, hall, bi, remM, ni => by
    unfold evalMatmulJoinPixel
    split
    · exact hall ⟨mi, t⟩ (List.mem_cons_self ..) _ _ _
    · exact evalMatmulJoinPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) bi _ ni

private theorem lookupDagConcatInputs_allP {P : UInt16 → Prop} {vEnv : DagEnv} {hOut wOut : Nat} :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t) →
      lookupDagConcatInputs vEnv hOut wOut inIds inDims = some ts →
      ∀ e ∈ ts, TensorAllP P e.1 e.2
  | [], [], _, _, h => by cases h; intro _ hm; cases hm
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | v :: vs, d :: ds, ts, hall, h => by
    unfold lookupDagConcatInputs at h
    cases hv : lookupDagVal vEnv v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rcases dv with ⟨d', t⟩; rw [hv] at h
      cases hr : lookupDagConcatInputs vEnv hOut wOut vs ds with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; dsimp only at h
        split at h
        · rename_i hc; cases h
          intro e hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · rcases hc with ⟨rfl, _, _⟩
            exact hall v (List.mem_cons_self ..) d' t hv
          · exact lookupDagConcatInputs_allP (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hr e hm'
        · cases h

private theorem lookupDagHwConcatInputs_allP {P : UInt16 → Prop} {vEnv : DagEnv}
    {axis : Nat} {outDims : TensorDims} :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t) →
      lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts →
      ∀ e ∈ ts, TensorAllP P e.1 e.2
  | [], [], _, _, h => by cases h; intro _ hm; cases hm
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | v :: vs, d :: ds, ts, hall, h => by
    unfold lookupDagHwConcatInputs at h
    cases hv : lookupDagVal vEnv v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rcases dv with ⟨d', t⟩
      cases hr : lookupDagHwConcatInputs vEnv axis outDims vs ds with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; dsimp only at h
        by_cases hc : d' = d ∧ d.c = outDims.c ∧ (if axis = 2 then d.w = outDims.w else d.h = outDims.h)
        · rw [dite_eq_left_of_eq_true (eq_true hc)] at h; cases h
          intro e hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · cases hc.1
            exact hall v (List.mem_cons_self ..) d t hv
          · exact lookupDagHwConcatInputs_allP (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hr e hm'
        · rw [dite_eq_right_of_eq_false (eq_false hc)] at h; cases h

private theorem lookupDagMatmulJoinInputs_allP {P : UInt16 → Prop} {vEnv : DagEnv}
    {heads n : Nat} :
    ∀ {inIds : List ValueId} {sliceMs : List Nat}
      {ts : List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      (∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t) →
      lookupDagMatmulJoinInputs vEnv heads n inIds sliceMs = some ts →
      ∀ e ∈ ts, TensorAllP P { c := heads * e.1, h := 1, w := n } e.2
  | [], [], _, _, h => by cases h; intro _ hm; cases hm
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | v :: vs, mi :: ms, ts, hall, h => by
    unfold lookupDagMatmulJoinInputs at h
    cases hv : lookupDagVal vEnv v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rcases dv with ⟨d', t⟩; rw [hv] at h
      cases hr : lookupDagMatmulJoinInputs vEnv heads n vs ms with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; dsimp only at h
        split at h
        · rename_i hc; cases h
          intro e hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · subst hc; exact hall v (List.mem_cons_self ..) _ t hv
          · exact lookupDagMatmulJoinInputs_allP (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hr e hm'
        · cases h

private def ViewInputsAllP (P : UInt16 → Prop) (vEnv : DagEnv) : DagAneNode → Prop
  | .reshape inId _ _ _ false => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .transpose inId _ _ _ _ => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .cSlice inId _ _ _ _ => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .cConcat inIds _ _ _ => ∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t
  | .slice4D inId _ _ _ _ _ _ _ _ => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .hwConcat inIds _ _ _ _ => ∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t
  | .matmulJoin inIds _ _ _ _ _ => ∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t
  | _ => True

private theorem evalDagNode_out_allP
    {P : UInt16 → Prop} (h0 : P 0x0000) (hOfNorm : ∀ u, neNorm u = u → P u)
    {sEnv : List (ValueId × TensorDims)} {vEnv vEnv' : DagEnv} {nd : DagAneNode}
    (hNdV : nd.Valid sEnv)
    (hEv : evalDagNode vEnv nd = some vEnv')
    (hViewIns : ViewInputsAllP P vEnv nd) :
    ∃ (outT : Tensor UInt16 nd.outDims),
      vEnv' = (nd.outId, ⟨nd.outDims, outT⟩) :: vEnv ∧
      TensorAllP P nd.outDims outT := by
  cases nd with
  | unary inId outId dims op =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hd; subst hd; cases hEv
        exact ⟨_, rfl, fun ch r col => hOfNorm _ (neNorm_evalDagUnaryOp hNdV.2.2.2.2.2 _)⟩
      · cases hEv
  | binary xId zId outId xDims zDims outDims op rev =>
    simp only [evalDagNode] at hEv
    cases hx : lookupDagVal vEnv xId with
    | none => rw [hx] at hEv; cases hEv
    | some dvx =>
      cases hz : lookupDagVal vEnv zId with
      | none => rw [hx, hz] at hEv; cases hEv
      | some dvz =>
        rcases dvx with ⟨dx, tx⟩; rcases dvz with ⟨dz, tz⟩
        rw [hx, hz] at hEv; dsimp only at hEv
        split at hEv
        · split at hEv
          · cases hEv
            refine ⟨_, rfl, fun ch r col => ?_⟩
            cases rev <;> exact hOfNorm _ (neNorm_peF16Binary _ _ _)
          · cases hEv
        · cases hEv
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      cases heff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
      | none => rw [hv, heff] at hEv; cases hEv
      | some effB =>
        rcases dv with ⟨d, t⟩; rw [hv, heff] at hEv; dsimp only at hEv
        split at hEv
        · cases hEv
          have hActV : act.Valid := hNdV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_convActDesc hActV (neNorm_q15ToFp16 _))⟩
        · cases hEv
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hd; subst hd
        cases hq : evalNeConvQuantTensor d outDims kh kw pt pl qWeights bias? act t with
        | none => rw [hq] at hEv; cases hEv
        | some outT =>
          rw [hq] at hEv; cases hEv
          have hActV : act.Valid := hNdV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          exact ⟨outT, rfl, fun ch r col => hOfNorm _ (neNorm_evalNeConvQuantTensor hActV hq ch r col)⟩
      · cases hEv
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
      · cases hEv
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
      · cases hEv
  | cSlice inId outId inDims outDims cStart =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hc; rcases hc with ⟨rfl, _, _, _⟩; cases hEv
        exact ⟨_, rfl, fun ch r col => hViewIns d t hv _ _ _⟩
      · cases hEv
  | cConcat inIds outId inDims outDims =>
    simp only [evalDagNode] at hEv
    cases hl : lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; cases hEv
      exact ⟨_, rfl, fun ch r col =>
        evalConcatPixel_allP h0 (lookupDagConcatInputs_allP hViewIns hl) ch.val r col⟩
  | peReduce inId outId inDims outDims rc rh kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalPeReduceCell _ _ _ _ _)⟩
      · cases hEv
  | neChannelReduce inId outId inDims outDims kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNeChannelReducePixel _ _ _ _ _)⟩
      · cases hEv
  | reshape inId outId inDims outDims applyNorm =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hc; rcases hc with ⟨rfl, _, _, _, _⟩; cases hEv
        cases applyNorm with
        | true =>
          exact ⟨_, rfl, fun _ _ _ => by dsimp only; simp only [↓reduceIte]; exact hOfNorm _ (neNorm_neNorm _)⟩
        | false =>
          exact ⟨_, rfl, fun _ _ _ => by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact hViewIns d t hv _ _ _⟩
      · cases hEv
  | transpose inId outId inDims outDims perm =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hd; subst hd; cases hEv
        refine ⟨_, rfl, fun _ _ _ => ?_⟩
        dsimp only; split
        · exact hViewIns d t hv _ _ _
        · exact h0
      · cases hEv
  | matmulTr inId outId heads rows cols =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_neNorm _)⟩
      · cases hEv
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    simp only [evalDagNode] at hEv
    cases ha : lookupDagVal vEnv aId with
    | none => rw [ha] at hEv; cases hEv
    | some dva =>
      cases hb : lookupDagVal vEnv bId with
      | none => rw [ha, hb] at hEv; cases hEv
      | some dvb =>
        rcases dva with ⟨da, ta⟩; rcases dvb with ⟨db, tb⟩
        rw [ha, hb] at hEv; dsimp only at hEv
        split at hEv
        · cases hEv
          exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNeMatmulCell _ _ _ _)⟩
        · cases hEv
  | matmulJoin inIds outId heads totalM n sliceMs =>
    simp only [evalDagNode] at hEv
    cases hl : lookupDagMatmulJoinInputs vEnv heads n inIds sliceMs with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun ch _ ni =>
          evalMatmulJoinPixel_allP h0 (lookupDagMatmulJoinInputs_allP hViewIns hl) _ _ ni⟩
      · cases hEv
  | constAnchor inId outId inDims =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_neNorm _)⟩
      · cases hEv
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hc; rcases hc with ⟨rfl, _, _, _⟩; cases hEv
        exact ⟨_, rfl, fun ch r col => hViewIns d t hv _ _ _⟩
      · cases hEv
  | hwConcat inIds outId inDims outDims axis =>
    simp only [evalDagNode] at hEv
    cases hl : lookupDagHwConcatInputs vEnv axis outDims inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; cases hEv
      exact ⟨_, rfl, fun ch r col =>
        evalHwConcatPixel_allP h0 (lookupDagHwConcatInputs_allP hViewIns hl) ch r col _⟩

theorem evalDagNodes_preserves_allP
    {P : UInt16 → Prop} (h0 : P 0x0000) (hOfNorm : ∀ u, neNorm u = u → P u)
    {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv vEnvOut : DagEnv} {nodes : List DagAneNode}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hAll : EnvAllP P vEnv)
    (hEv : evalDagNodes vEnv nodes = some vEnvOut) :
    EnvAllP P vEnvOut := by
  induction nodes generalizing sEnv vEnv with
  | nil => cases hEv; exact hAll
  | cons nd rest ih =>
    rcases hNodesV with ⟨hNdV, hRestV⟩
    unfold evalDagNodes at hEv
    cases hStep : evalDagNode vEnv nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid =>
      rw [hStep] at hEv
      have hViewIns : ViewInputsAllP P vEnv nd := by
        cases nd with
        | reshape _ _ _ _ b =>
          cases b with
          | true => trivial
          | false => intro _ _ hl; exact hAll _ _ _ hl
        | transpose _ _ _ _ _ | cSlice _ _ _ _ _ | slice4D _ _ _ _ _ _ _ _ _ =>
          intro _ _ hl; exact hAll _ _ _ hl
        | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | matmulJoin _ _ _ _ _ _ =>
          intro _ _ _ _ hl; exact hAll _ _ _ hl
        | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
        | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
        | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ => trivial
      obtain ⟨outT, hMidEq, hOutP⟩ := evalDagNode_out_allP h0 hOfNorm hNdV hStep hViewIns
      dsimp only at hEv
      subst hMidEq
      refine ih hRestV (fun v d t hl => ?_) hEv
      unfold lookupDagVal at hl
      by_cases hEq : nd.outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hl
        rcases hl with ⟨rfl, ht⟩
        exact eq_of_heq ht ▸ hOutP
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl
        exact hAll v d t hl

theorem initMultiDagEnv_allP {P : UInt16 → Prop} {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hXs : ∀ i : Fin desc.inputs.size, TensorAllP P desc.inputs[i].dims (dagInputTensor desc.inputs xs i)) :
    EnvAllP P (initMultiDagEnv desc xs) := by
  intro v d t hl
  unfold initMultiDagEnv at hl
  have hGo : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (∀ i, TensorAllP P (f i).dims (g i)) →
      lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, ⟨(f i).dims, g i⟩)) v = some ⟨d, t⟩ →
      TensorAllP P d t := by
    intro n
    induction n with
    | zero => intro _ _ _ h; cases h
    | succ m ih =>
      intro f g hg h
      rw [List.ofFn_succ] at h
      unfold lookupDagVal at h
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, ht⟩
        exact eq_of_heq ht ▸ hg 0
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
        exact ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hg i.succ) h
  exact hGo (fun i => desc.inputs[i]) (dagInputTensor desc.inputs xs) hXs hl

theorem dagOutputsUncondNorm_sound
    {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv vEnvOut : DagEnv}
    {normed outIds : List ValueId} {nodes : List DagAneNode}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ v, normed.contains v = true → (lookupShape sEnv v).isSome = true)
    (hSet : EnvSetAllP (fun u => neNorm u = u) normed vEnv)
    (hEv : evalDagNodes vEnv nodes = some vEnvOut)
    (hUncond : dagOutputsUncondNorm normed outIds nodes = true) :
    ∀ outId ∈ outIds, ∀ d t, lookupDagVal vEnvOut outId = some ⟨d, t⟩ →
      TensorAllP (fun u => neNorm u = u) d t := by
  induction nodes generalizing sEnv vEnv normed with
  | nil =>
    cases hEv
    intro outId hMem d t hl
    exact hSet outId (List.all_eq_true.mp hUncond outId hMem) d t hl
  | cons nd rest ih =>
    rcases hNodesV with ⟨hNdV, hRestV⟩
    unfold evalDagNodes at hEv
    cases hStep : evalDagNode vEnv nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid =>
      rw [hStep] at hEv
      have hDomCons : ∀ v, (nd.outId :: normed).contains v = true →
          (lookupShape ((nd.outId, nd.outDims) :: sEnv) v).isSome = true := by
        intro v hIn
        unfold lookupShape
        by_cases hEq : nd.outId = v
        · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_some]
        · have hNe1 : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hEq
          have hNe2 : (v == nd.outId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
          simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
          simp only [List.contains_cons, hNe2, Bool.false_or] at hIn
          exact hDom v hIn
      have hDomKeep : ∀ v, normed.contains v = true →
          (lookupShape ((nd.outId, nd.outDims) :: sEnv) v).isSome = true := by
        intro v hIn
        unfold lookupShape
        by_cases hEq : nd.outId == v
        · simp only [hEq, ↓reduceIte, Option.isSome_some]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          exact hDom v hIn
      have hConsSet : ∀ {outT : Tensor UInt16 nd.outDims},
          TensorAllP (fun u => neNorm u = u) nd.outDims outT →
          EnvSetAllP (fun u => neNorm u = u) (nd.outId :: normed) ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) := by
        intro outT hOutP v hIn d t hl
        unfold lookupDagVal at hl
        by_cases hEq : nd.outId = v
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hl
          rcases hl with ⟨rfl, ht⟩
          exact eq_of_heq ht ▸ hOutP
        · have hNe1 : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hEq
          have hNe2 : (v == nd.outId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
          simp only [hNe1, Bool.false_eq_true, ↓reduceIte] at hl
          simp only [List.contains_cons, hNe2, Bool.false_or] at hIn
          exact hSet v hIn d t hl
      have hKeepSet : ∀ {val : DagVal},
          EnvSetAllP (fun u => neNorm u = u) normed ((nd.outId, val) :: vEnv) := by
        intro val v hIn d t hl
        unfold lookupDagVal at hl
        have hNe : nd.outId ≠ v := fun hEq => by
          subst hEq
          have hs := hDom nd.outId hIn
          rw [hNdV.fresh] at hs; cases hs
        have hEqF : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hNe
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hl
        exact hSet v hIn d t hl
      cases nd with
      | reshape inId outId inD outD applyNorm =>
        cases applyNorm with
        | true =>
          obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep trivial
          exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
        | false =>
          unfold dagOutputsUncondNorm at hUncond
          by_cases hDEq : inD == outD
          · simp only [hDEq, ↓reduceIte] at hUncond
            by_cases hInN : normed.contains inId
            · simp only [hInN, ↓reduceIte] at hUncond
              obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
                (fun d t hl => hSet inId hInN d t hl)
              exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
            · simp only [hInN, Bool.false_eq_true, ↓reduceIte] at hUncond
              obtain ⟨val, rfl⟩ := evalDagNode_eq_cons hStep
              exact ih hRestV hDomKeep hKeepSet hEv hUncond
          · simp only [hDEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hUncond
            obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
              (fun d t hl => hSet inId hUncond.1 d t hl)
            exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | transpose inId outId inD outD perm =>
        unfold dagOutputsUncondNorm at hUncond
        by_cases hPEq : perm == #[0, 1, 2, 3]
        · simp only [hPEq, ↓reduceIte] at hUncond
          by_cases hInN : normed.contains inId
          · simp only [hInN, ↓reduceIte] at hUncond
            obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
              (fun d t hl => hSet inId hInN d t hl)
            exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
          · simp only [hInN, Bool.false_eq_true, ↓reduceIte] at hUncond
            obtain ⟨val, rfl⟩ := evalDagNode_eq_cons hStep
            exact ih hRestV hDomKeep hKeepSet hEv hUncond
        · simp only [hPEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hUncond
          obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
            (fun d t hl => hSet inId hUncond.1 d t hl)
          exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | cSlice inId outId inD outD cStart =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun d t hl => hSet inId hUncond.1 d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | cConcat inIds outId inD outD =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun v hv d t hl => hSet v (List.all_eq_true.mp hUncond.1 v hv) d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | slice4D inId outId inD outD c0 h0 w0 cS hS =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun d t hl => hSet inId hUncond.1 d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | hwConcat inIds outId inD outD ax =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun v hv d t hl => hSet v (List.all_eq_true.mp hUncond.1 v hv) d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | matmulJoin inIds outId heads totalM n sliceMs =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun v hv d t hl => hSet v (List.all_eq_true.mp hUncond.1 v hv) d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
      | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
      | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ =>
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep trivial
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond

end Vane.Proofs
