module

import all Vane.VerifyChain
import all Vane.View
import Vane.Proofs.Fp16Helpers
public import Vane.Spec.CoreFp16Sem
public import Vane.VerifyChain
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
  dsimp only [parseDims4D?] at hP
  split at hP
  · rename_i a1 a2 a3 hL
    cases hc : (decide (a1 > 0) && decide (a2 > 0) && decide (a3 > 0)) with
    | true =>
      simp only [hc, ↓reduceIte, Option.some.injEq] at hP
      subst hP
      have hArr : ty.shape = #[1, a1, a2, a3] := by
        cases hS : ty.shape with
        | mk l => rw [hS] at hL; exact congrArg Array.mk hL
      have hOf : Shape4D.ofArray #[1, a1, a2, a3] = .ok { n := 1, c := a1, h := a2, w := a3 } := rfl
      dsimp only [tensorTypeToShape4D] at hT
      rw [hArr, hOf] at hT
      cases hT; rfl
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hP; cases hP
  · cases hP

theorem isF16NaN_false_of_neNorm {u : UInt16} (hu : neNorm u = u) :
    isF16NaN u = false := by
  rcases neNorm_cases hu with rfl | rfl | rfl | ⟨hfin, _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only [isF16NaN]
    rw [beq_eq_false_iff_ne.mpr hfin]; rfl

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
        dsimp only [dagOutputsUncondNorm] at h; dsimp only [dagNormFreeAux]
        by_cases hEq : inD == outD
        · simp only [hEq, ↓reduceIte] at h ⊢; exact ih _ h
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih _ h.2⟩
    | transpose inId outId inD outD perm =>
      dsimp only [dagOutputsUncondNorm] at h; dsimp only [dagNormFreeAux]
      by_cases hEq : perm == #[0, 1, 2, 3]
      · simp only [hEq, ↓reduceIte] at h ⊢; exact ih _ h
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih _ h.2⟩
    | cSlice _ _ _ _ _ | cConcat _ _ _ _ | slice4D _ _ _ _ _ _ _ _ _ | hwConcat _ _ _ _ _ =>
      dsimp only [dagOutputsUncondNorm] at h; dsimp only [dagNormFreeAux]
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | matmulJoin _ _ _ _ _ _ =>
      dsimp only [dagOutputsUncondNorm] at h; dsimp only [dagNormFreeAux]
      simp only [Bool.and_eq_true] at h
      exact ih _ h.2
    | _ => exact ih _ h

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
    dsimp only [evalConcatPixel]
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
    dsimp only [evalHwConcatPixel]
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
    dsimp only [evalMatmulJoinPixel]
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
    dsimp only [lookupDagConcatInputs] at h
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
    dsimp only [lookupDagHwConcatInputs] at h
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
          · cases hc.1; exact hall v (List.mem_cons_self ..) d t hv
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
    dsimp only [lookupDagMatmulJoinInputs] at h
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

private theorem dagNodeValid_unary_opValid {sEnv inId outId dims op}
    (h : (DagAneNode.unary inId outId dims op).Valid sEnv) : op.Valid :=
  h.2.2.2.2.2

private theorem dagNodeValid_neConv_actValid
    {sEnv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad}
    (h : (DagAneNode.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad).Valid sEnv) :
    act.Valid :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dagNodeValid_neConvQuant_actValid
    {sEnv inId outId inDims outDims kh kw pt pl qWeights bias? act}
    (h : (DagAneNode.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act).Valid sEnv) :
    act.Valid :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dite_some_elim {p : Prop} [Decidable p] {α : Type} {Q : Prop}
    {f : p → Option α} {r : α}
    (h : (if hp : p then f hp else none) = some r)
    (k : ∀ hp : p, f hp = some r → Q) : Q := by
  by_cases hp : p
  · rw [dite_eq_left_of_eq_true (eq_true hp)] at h; exact k hp h
  · rw [dite_eq_right_of_eq_false (eq_false hp)] at h; cases h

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
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      exact dite_some_elim hEv fun hd h1 => by
        subst hd; cases h1
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalDagUnaryOp (dagNodeValid_unary_opValid hNdV) _)⟩
  | binary xId zId outId xDims zDims outDims op rev =>
    dsimp only [evalDagNode] at hEv
    cases hx : lookupDagVal vEnv xId with | none => rw [hx] at hEv; cases hEv | some dvx =>
    cases hz : lookupDagVal vEnv zId with | none => rw [hx, hz] at hEv; cases hEv | some dvz =>
    rcases dvx with ⟨dx, tx⟩; rcases dvz with ⟨dz, tz⟩
    rw [hx, hz] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => dite_some_elim h1 fun _ h2 => by
      cases h2; refine ⟨_, rfl, fun _ _ _ => ?_⟩
      cases rev <;> exact hOfNorm _ (neNorm_peF16Binary _ _ _)
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    cases heff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with | none => rw [hv, heff] at hEv; cases hEv | some effB =>
    rcases dv with ⟨d, t⟩; rw [hv, heff] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1
      exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_convActDesc (dagNodeValid_neConv_actValid hNdV) (neNorm_q15ToFp16 _))⟩
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun hd h1 => by
      subst hd
      cases hq : evalNeConvQuantTensor d outDims kh kw pt pl qWeights bias? act t with
      | none => rw [hq] at h1; cases h1
      | some outT =>
        rw [hq] at h1; cases h1
        exact ⟨outT, rfl, fun ch r col => hOfNorm _ (neNorm_evalNeConvQuantTensor (dagNodeValid_neConvQuant_actValid hNdV) hq ch r col)⟩
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1; exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1; exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
  | cSlice inId outId inDims outDims cStart =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun hc h1 => by
      rcases hc with ⟨rfl, _, _, _⟩; cases h1
      exact ⟨_, rfl, fun _ _ _ => hViewIns d t hv _ _ _⟩
  | cConcat inIds outId inDims outDims =>
    dsimp only [evalDagNode] at hEv
    cases hl : lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; cases hEv
      exact ⟨_, rfl, fun ch r col => evalConcatPixel_allP h0 (lookupDagConcatInputs_allP hViewIns hl) ch.val r col⟩
  | peReduce inId outId inDims outDims rc rh kind =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1; exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalPeReduceCell _ _ _ _ _)⟩
  | neChannelReduce inId outId inDims outDims kind =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1; exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNeChannelReducePixel _ _ _ _ _)⟩
  | reshape inId outId inDims outDims applyNorm =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun hc h1 => by
      rcases hc with ⟨rfl, _, _, _, _⟩; cases h1
      cases applyNorm with
      | true => exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_neNorm _)⟩
      | false => exact ⟨_, rfl, fun _ _ _ => hViewIns d t hv _ _ _⟩
  | transpose inId outId inDims outDims perm =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun hd h1 => by
      subst hd; cases h1
      refine ⟨_, rfl, fun _ _ _ => ?_⟩
      dsimp only; split
      · exact hViewIns d t hv _ _ _
      · exact h0
  | matmulTr inId outId heads rows cols =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1; exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_neNorm _)⟩
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    dsimp only [evalDagNode] at hEv
    cases ha : lookupDagVal vEnv aId with | none => rw [ha] at hEv; cases hEv | some dva =>
    cases hb : lookupDagVal vEnv bId with | none => rw [ha, hb] at hEv; cases hEv | some dvb =>
    rcases dva with ⟨da, ta⟩; rcases dvb with ⟨db, tb⟩
    rw [ha, hb] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1; exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNeMatmulCell _ _ _ _)⟩
  | matmulJoin inIds outId heads totalM n sliceMs =>
    dsimp only [evalDagNode] at hEv
    cases hl : lookupDagMatmulJoinInputs vEnv heads n inIds sliceMs with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; dsimp only at hEv
      exact dite_some_elim hEv fun _ h1 => by
        cases h1
        exact ⟨_, rfl, fun _ _ ni => evalMatmulJoinPixel_allP h0 (lookupDagMatmulJoinInputs_allP hViewIns hl) _ _ ni⟩
  | constAnchor inId outId inDims =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun _ h1 => by
      cases h1; exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_neNorm _)⟩
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    dsimp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with | none => rw [hv] at hEv; cases hEv | some dv =>
    rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
    exact dite_some_elim hEv fun hc h1 => by
      rcases hc with ⟨rfl, _, _, _⟩; cases h1
      exact ⟨_, rfl, fun _ _ _ => hViewIns d t hv _ _ _⟩
  | hwConcat inIds outId inDims outDims axis =>
    dsimp only [evalDagNode] at hEv
    cases hl : lookupDagHwConcatInputs vEnv axis outDims inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; cases hEv
      exact ⟨_, rfl, fun ch r col => evalHwConcatPixel_allP h0 (lookupDagHwConcatInputs_allP hViewIns hl) ch r col _⟩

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
    dsimp only [evalDagNodes] at hEv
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
        | _ => trivial
      obtain ⟨outT, hMidEq, hOutP⟩ := evalDagNode_out_allP h0 hOfNorm hNdV hStep hViewIns
      dsimp only at hEv; subst hMidEq
      refine ih hRestV (fun v d t hl => ?_) hEv
      dsimp only [lookupDagVal] at hl
      by_cases hEq : nd.outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hl
        rcases hl with ⟨rfl, ht⟩; exact eq_of_heq ht ▸ hOutP
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl
        exact hAll v d t hl

theorem initMultiDagEnv_allP {P : UInt16 → Prop} {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hXs : ∀ i : Fin desc.inputs.size, TensorAllP P desc.inputs[i].dims (dagInputTensor desc.inputs xs i)) :
    EnvAllP P (initMultiDagEnv desc xs) := by
  intro v d t hl
  dsimp only [initMultiDagEnv] at hl
  have hGo : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (∀ i, TensorAllP P (f i).dims (g i)) →
      lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, ⟨(f i).dims, g i⟩)) v = some ⟨d, t⟩ →
      TensorAllP P d t := by
    intro n
    induction n with
    | zero => intro _ _ _ h; cases h
    | succ m ih =>
      intro f g hg h
      rw [List.ofFn_succ] at h; dsimp only [lookupDagVal] at h
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, ht⟩; exact eq_of_heq ht ▸ hg 0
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
    dsimp only [evalDagNodes] at hEv
    cases hStep : evalDagNode vEnv nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid =>
      rw [hStep] at hEv
      have hDomCons : ∀ v, (nd.outId :: normed).contains v = true →
          (lookupShape ((nd.outId, nd.outDims) :: sEnv) v).isSome = true := by
        intro v hIn; dsimp only [lookupShape]
        by_cases hEq : nd.outId = v
        · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_some]
        · have hNe1 : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hEq
          have hNe2 : (v == nd.outId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
          simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
          simp only [List.contains_cons, hNe2, Bool.false_or] at hIn
          exact hDom v hIn
      have hDomKeep : ∀ v, normed.contains v = true →
          (lookupShape ((nd.outId, nd.outDims) :: sEnv) v).isSome = true := by
        intro v hIn; dsimp only [lookupShape]
        by_cases hEq : nd.outId == v
        · simp only [hEq, ↓reduceIte, Option.isSome_some]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact hDom v hIn
      have hConsSet : ∀ {outT : Tensor UInt16 nd.outDims},
          TensorAllP (fun u => neNorm u = u) nd.outDims outT →
          EnvSetAllP (fun u => neNorm u = u) (nd.outId :: normed) ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) := by
        intro outT hOutP v hIn d t hl; dsimp only [lookupDagVal] at hl
        by_cases hEq : nd.outId = v
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hl
          rcases hl with ⟨rfl, ht⟩; exact eq_of_heq ht ▸ hOutP
        · have hNe1 : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hEq
          have hNe2 : (v == nd.outId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
          simp only [hNe1, Bool.false_eq_true, ↓reduceIte] at hl
          simp only [List.contains_cons, hNe2, Bool.false_or] at hIn
          exact hSet v hIn d t hl
      have hKeepSet : ∀ {val : DagVal},
          EnvSetAllP (fun u => neNorm u = u) normed ((nd.outId, val) :: vEnv) := by
        intro val v hIn d t hl; dsimp only [lookupDagVal] at hl
        have hNe : nd.outId ≠ v := fun hEq => by
          subst hEq; have hs := hDom nd.outId hIn; rw [hNdV.fresh] at hs; cases hs
        simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte] at hl
        exact hSet v hIn d t hl
      cases nd with
      | reshape inId outId inD outD applyNorm =>
        cases applyNorm with
        | true =>
          obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep trivial
          exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
        | false =>
          dsimp only [dagOutputsUncondNorm] at hUncond
          by_cases hDEq : inD == outD
          · simp only [hDEq, ↓reduceIte] at hUncond
            by_cases hInN : normed.contains inId
            · simp only [hInN, ↓reduceIte] at hUncond
              obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep (hSet inId hInN)
              exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
            · simp only [hInN, Bool.false_eq_true, ↓reduceIte] at hUncond
              obtain ⟨val, rfl⟩ := evalDagNode_eq_cons hStep
              exact ih hRestV hDomKeep hKeepSet hEv hUncond
          · simp only [hDEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hUncond
            obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep (hSet inId hUncond.1)
            exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | transpose inId outId inD outD perm =>
        dsimp only [dagOutputsUncondNorm] at hUncond
        by_cases hPEq : perm == #[0, 1, 2, 3]
        · simp only [hPEq, ↓reduceIte] at hUncond
          by_cases hInN : normed.contains inId
          · simp only [hInN, ↓reduceIte] at hUncond
            obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep (hSet inId hInN)
            exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
          · simp only [hInN, Bool.false_eq_true, ↓reduceIte] at hUncond
            obtain ⟨val, rfl⟩ := evalDagNode_eq_cons hStep
            exact ih hRestV hDomKeep hKeepSet hEv hUncond
        · simp only [hPEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hUncond
          obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep (hSet inId hUncond.1)
          exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | cSlice inId _ _ _ _ | slice4D inId _ _ _ _ _ _ _ _ =>
        dsimp only [dagOutputsUncondNorm] at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep (hSet inId hUncond.1)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | cConcat inIds _ _ _ | hwConcat inIds _ _ _ _ | matmulJoin inIds _ _ _ _ _ =>
        dsimp only [dagOutputsUncondNorm] at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun v hv => hSet v (List.all_eq_true.mp hUncond.1 v hv))
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | _ =>
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep trivial
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond

end Vane.Proofs
