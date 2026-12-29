module

public import Vane.Proofs.CoreToHwx.MatmulView.Basic
public import Vane.Proofs.CoreToHwx.MatmulView.ReshapeTranspose
public import Vane.Proofs.CoreToHwx.MatmulView.Matmul
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers

public section

/-!
# CoreIR → `DagAneNode` Semantic Equivalence & Matcher Specs for `reshape`, `transpose`, `matmul`

Helper submodule for `Vane.Proofs.CoreToHwx` proving soundness of
`buildCoreMatmulDagNodes` against `evalCoreMatmulVal` over 3D and 4D shapes (both
head-stacked modes, optional `packA`/`packB`, `trA`/`trB`, single-slice or multi-slice
`buildMatmulSliceNodes` + `matmulJoin`, optional `unpack`). Basic helpers, matcher specs,
`evalReshape`/`evalTranspose` equivalence, and matmul-mode parsing live in
`MatmulView.{Basic,ReshapeTranspose,Matmul}`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.IR
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- Private stage helpers for `buildCoreMatmulDagNodes_sound`

private def NodeOk (cEnv : Env UInt16) (nid synthBase aId bId outId : Nat) (cn : DagAneNode) : Prop :=
  MatmulSubNodeSatisfied cEnv cn ∧ cn.outId < nid ∧ (cn.outId < synthBase → cn.outId = outId) ∧
  (∀ v ∈ cn.inIds, v < nid ∧ (v < synthBase → v = aId ∨ v = bId))
private theorem nodeOk_mono {cEnv1 cEnv2 : Env UInt16} {nid1 nid2 synthBase aId bId outId : Nat}
    {ns : List DagAneNode} (hle : nid1 ≤ nid2) (hAg : ∀ v < nid1, cEnv2 v = cEnv1 v)
    (hAll : ∀ cn ∈ ns, NodeOk cEnv1 nid1 synthBase aId bId outId cn) :
    ∀ cn ∈ ns, NodeOk cEnv2 nid2 synthBase aId bId outId cn := fun cn hcn => by
  rcases hAll cn hcn with ⟨hsat, hoLt, hoBase, hins⟩
  exact ⟨matmulSubNodeSatisfied_of_agree hsat (hAg cn.outId hoLt) (fun v hv => hAg v (hins v hv).1),
    Nat.lt_of_lt_of_le hoLt hle, hoBase, fun v hv => ⟨Nat.lt_of_lt_of_le (hins v hv).1 hle, (hins v hv).2⟩⟩
private def rawMatmulIn (is4D : Bool) (rX : Nat) (xDims : TensorDims) (tx : Tensor UInt16 xDims) (bi ri ci : Nat) : UInt16 :=
  if is4D then if hc : bi < xDims.c ∧ ri < xDims.h ∧ ci < xDims.w then tx ⟨bi, hc.1⟩ ⟨ri, hc.2.1⟩ ⟨ci, hc.2.2⟩ else 0x0000
  else if hc : bi * rX + ri < xDims.c ∧ 0 < xDims.h ∧ ci < xDims.w then tx ⟨bi * rX + ri, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ci, hc.2.2⟩ else 0x0000

private theorem packMatmulInput_sound
    {is4D : Bool} {heads rX cX xId nid synthBase aId bId outId : Nat}
    {xDims : TensorDims} {txVal : TensorVal UInt16} {cEnv0 : Env UInt16} {nodes : List DagAneNode} {curOut nidOut : Nat}
    (hHPos : 0 < heads) (hrPos : 0 < rX) (hcPos : 0 < cX) (hxPos : 0 < xDims.c ∧ 0 < xDims.h ∧ 0 < xDims.w)
    (hxSh : logicalToDims? txVal.shape = some xDims)
    (hxMode : if is4D then xDims = { c := heads, h := rX, w := cX } else xDims = { c := heads * rX, h := 1, w := cX })
    (hBaseLe : synthBase ≤ nid) (hxLt : xId < synthBase) (hxIsAB : xId = aId ∨ xId = bId) (hxEnv : cEnv0 xId = some txVal)
    (hRes : (if is4D && rX != 1 then ([.reshape xId nid xDims { c := heads * rX, h := 1, w := cX } true], nid, nid + 1)
      else ([], xId, nid)) = (nodes, curOut, nidOut)) :
    ∃ (cEnv1 : Env UInt16) (tv1 : TensorVal UInt16) (hsh1 : logicalToDims? tv1.shape = some { c := heads * rX, h := 1, w := cX }),
      nid ≤ nidOut ∧ curOut < nidOut ∧ (curOut < synthBase → curOut = xId) ∧
      (∀ v < nid, cEnv1 v = cEnv0 v) ∧ cEnv1 curOut = some tv1 ∧
      (∀ (ch : Fin (heads * rX)) (r : Fin 1) (ci : Fin cX),
        tensorValToTensorLogical { c := heads * rX, h := 1, w := cX } tv1 hsh1 ch r ci =
          let v := rawMatmulIn is4D rX xDims (tensorValToTensorLogical xDims txVal hxSh) (ch.val / rX) (ch.val % rX) ci.val
          if is4D && rX != 1 then neNorm v else v) ∧
      (∀ cn ∈ nodes, NodeOk cEnv1 nidOut synthBase aId bId outId cn) := by
  have hPos1 : 0 < heads * rX ∧ 0 < 1 ∧ 0 < cX := ⟨Nat.mul_pos hHPos hrPos, Nat.zero_lt_one, hcPos⟩
  by_cases hP : (is4D && rX != 1) = true
  · simp only [hP, ↓reduceIte, Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl, rfl, rfl⟩
    have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hP).1
    have hxEq : xDims = { c := heads, h := rX, w := cX } := by
      simp only [h4, ↓reduceIte] at hxMode; exact hxMode
    let t1 : Tensor UInt16 { c := heads * rX, h := 1, w := cX } := fun ch _ ci =>
      neNorm (rawMatmulIn is4D rX xDims (tensorValToTensorLogical xDims txVal hxSh) (ch.val / rX) (ch.val % rX) ci.val)
    let tv1 := tensorToTensorVal { c := heads * rX, h := 1, w := cX } t1
    have hsh1 : logicalToDims? tv1.shape = some { c := heads * rX, h := 1, w := cX } := logicalToDims_of_4D hPos1
    refine ⟨Env.set cEnv0 nid tv1, tv1, hsh1, Nat.le_succ _, Nat.lt_succ_self _,
      fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe), fun v hv => mv_envSet_ne (Nat.ne_of_lt hv), envSet_eq,
      fun ch r ci => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPos1]; simp only [hP, ↓reduceIte]; rfl,
      fun cn hcn => ?_⟩
    simp only [List.mem_singleton] at hcn; subst hcn
    refine ⟨⟨hxPos, by rw [hxEq]; dsimp only; rw [Nat.mul_one], txVal, tv1, hxSh, hsh1,
        (mv_envSet_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hxLt hBaseLe))).trans hxEnv, envSet_eq, fun ch r ci => ?_⟩,
      Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe),
      fun v hv => by cases List.mem_singleton.mp hv; exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hxLt hBaseLe), fun _ => hxIsAB⟩⟩
    rw [tensorValToTensorLogical_tensorToTensorVal _ hPos1]; dsimp only [t1, rawMatmulIn]
    have hFlat : (ch.val * 1 + r.val) * cX + ci.val = ch.val * cX + ci.val := by
      simp only [Nat.lt_one_iff.mp r.isLt, Nat.mul_one, Nat.add_zero]
    rcases div_mul_decomp (x := ch.val) hrPos ci.isLt with ⟨hDiv1, hMod1⟩
    have hBnd : ch.val / rX < xDims.c ∧ ch.val % rX < xDims.h ∧ ci.val < xDims.w := by
      rw [hxEq]; exact ⟨(Nat.div_lt_iff_lt_mul hrPos).mpr ch.isLt, Nat.mod_lt _ hrPos, ci.isLt⟩
    simp only [h4, ↓reduceIte]; rw [dite_eq_left hBnd]
    simp only [hFlat, congrArg TensorDims.h hxEq, congrArg TensorDims.w hxEq, hDiv1, hMod1, mul_add_div ci.isLt, mul_add_mod ci.isLt]
  · rw [ite_eq_right (fun hp => absurd hp hP)] at hRes; simp only [Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl, rfl, rfl⟩
    have hxEq : xDims = { c := heads * rX, h := 1, w := cX } := by
      cases h4 : is4D with
      | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at hxMode; exact hxMode
      | true =>
        have hr1 : rX = 1 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr fun h => hP (by rw [h4, h]; rfl))
        simp only [h4, ↓reduceIte] at hxMode; rw [hxMode, hr1, Nat.mul_one]
    have hsh1 : logicalToDims? txVal.shape = some { c := heads * rX, h := 1, w := cX } := by rw [hxSh, hxEq]
    refine ⟨cEnv0, txVal, hsh1, Nat.le_refl _, Nat.lt_of_lt_of_le hxLt hBaseLe, fun _ => rfl, fun _ _ => rfl, hxEnv, fun ch r ci => ?_, fun _ hcn => by cases hcn⟩
    dsimp only; rw [ite_eq_right (fun hp => absurd hp hP)]; simp only [rawMatmulIn]
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    cases h4 : is4D with
    | false =>
      have hRec : ch.val / rX * rX + ch.val % rX = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
      have hBnd : ch.val / rX * rX + ch.val % rX < xDims.c ∧ 0 < xDims.h ∧ ci.val < xDims.w := by rw [hRec, hxEq]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hBnd, and_self, ↓reduceDIte]
      exact tensorVal_eq_of_dims hxEq.symm hsh1 hxSh hRec.symm hr0 rfl
    | true =>
      have hr1 : rX = 1 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr fun h => hP (by rw [h4, h]; rfl))
      have hDiv1 : ch.val / rX = ch.val := (congrArg (ch.val / ·) hr1).trans (Nat.div_one _)
      have hMod1 : ch.val % rX = 0 := (congrArg (ch.val % ·) hr1).trans (Nat.mod_one _)
      have hBnd : ch.val / rX < xDims.c ∧ ch.val % rX < xDims.h ∧ ci.val < xDims.w := by rw [hxEq, hDiv1, hMod1]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
      simp only [↓reduceIte, hBnd, and_self, ↓reduceDIte]
      exact tensorVal_eq_of_dims hxEq.symm hsh1 hxSh hDiv1.symm (hr0.trans hMod1.symm) rfl

private theorem trMatmulInput_sound
    {tr packFlag : Bool} {heads outR outC rIn cIn curIn nid synthBase aId bId outId origId : Nat}
    {raw : Nat → Nat → Nat → UInt16} {tvIn : TensorVal UInt16} {cEnv0 : Env UInt16}
    {nodes : List DagAneNode} {curOut nidOut : Nat}
    (hHPos : 0 < heads) (hRPos : 0 < outR) (hCPos : 0 < outC)
    (hrIn : rIn = if tr then outC else outR) (hcIn : cIn = if tr then outR else outC)
    (hshIn : logicalToDims? tvIn.shape = some { c := heads * rIn, h := 1, w := cIn })
    (hBaseLe : synthBase ≤ nid) (hInLt : curIn < nid) (hInBase : curIn < synthBase → curIn = origId)
    (hOrigAB : origId = aId ∨ origId = bId) (hEnvIn : cEnv0 curIn = some tvIn)
    (hValIn : ∀ (ch : Fin (heads * rIn)) (r : Fin 1) (ci : Fin cIn),
      tensorValToTensorLogical { c := heads * rIn, h := 1, w := cIn } tvIn hshIn ch r ci =
        let v := raw (ch.val / rIn) (ch.val % rIn) ci.val
        if packFlag then neNorm v else v)
    (hRes : (if tr then ([.matmulTr curIn nid heads outC outR], nid, nid + 1) else ([], curIn, nid)) =
      (nodes, curOut, nidOut)) :
    ∃ (cEnv1 : Env UInt16) (tvOut : TensorVal UInt16) (hshOut : logicalToDims? tvOut.shape = some { c := heads * outR, h := 1, w := outC }),
      nid ≤ nidOut ∧ curOut < nidOut ∧ (curOut < synthBase → curOut = origId) ∧
      (∀ v < nid, cEnv1 v = cEnv0 v) ∧ cEnv1 curOut = some tvOut ∧
      (∀ (bi : Fin heads) (ri : Fin outR) (ci : Fin outC),
        tensorValToTensorLogical { c := heads * outR, h := 1, w := outC } tvOut hshOut
          ⟨bi.val * outR + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci =
          let v := raw bi.val (if tr then ci.val else ri.val) (if tr then ri.val else ci.val)
          if packFlag || tr then neNorm v else v) ∧
      (∀ cn ∈ nodes, NodeOk cEnv1 nidOut synthBase aId bId outId cn) := by
  cases tr with
  | true =>
    simp only [↓reduceIte, Prod.mk.injEq] at hrIn hcIn hRes; rcases hRes with ⟨rfl, rfl, rfl⟩; subst rIn; subst cIn
    have hPosOut : 0 < heads * outR ∧ 0 < 1 ∧ 0 < outC := ⟨Nat.mul_pos hHPos hRPos, Nat.zero_lt_one, hCPos⟩
    let tOut : Tensor UInt16 { c := heads * outR, h := 1, w := outC } := fun outCh _ ci =>
      neNorm (tensorValToTensorLogical { c := heads * outC, h := 1, w := outR } tvIn hshIn
        ⟨outCh.val / outR * outC + ci.val, mul_add_lt_mul ((Nat.div_lt_iff_lt_mul hRPos).mpr outCh.isLt) ci.isLt⟩
        ⟨0, Nat.zero_lt_one⟩ ⟨outCh.val % outR, Nat.mod_lt _ hRPos⟩)
    let tvOut := tensorToTensorVal { c := heads * outR, h := 1, w := outC } tOut
    have hshOut : logicalToDims? tvOut.shape = some { c := heads * outR, h := 1, w := outC } := logicalToDims_of_4D hPosOut
    refine ⟨Env.set cEnv0 nid tvOut, tvOut, hshOut, Nat.le_succ _, Nat.lt_succ_self _,
      fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe), fun v hv => mv_envSet_ne (Nat.ne_of_lt hv), envSet_eq,
      fun bi ri ci => by
        rw [tensorValToTensorLogical_tensorToTensorVal _ hPosOut]; dsimp only [tOut]
        simp only [mul_add_div ri.isLt, mul_add_mod ri.isLt]
        rw [hValIn ⟨bi.val * outC + ci.val, mul_add_lt_mul bi.isLt ci.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ri]
        simp only [mul_add_div ci.isLt, mul_add_mod ci.isLt, Bool.or_true, ↓reduceIte]
        cases packFlag
        · rfl
        · exact neNorm_idem_mv _,
      fun cn hcn => by
        simp only [List.mem_singleton] at hcn; subst hcn
        exact ⟨⟨⟨hHPos, hCPos, hRPos⟩, tvIn, tvOut, hshIn, hshOut, (mv_envSet_ne (Nat.ne_of_lt hInLt)).trans hEnvIn,
            envSet_eq, fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPosOut]⟩,
          Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe),
          fun v hv => by cases List.mem_singleton.mp hv; exact ⟨Nat.lt_succ_of_lt hInLt, fun h => by rw [hInBase h]; exact hOrigAB⟩⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hrIn hcIn hRes; rcases hRes with ⟨rfl, rfl, rfl⟩; subst rIn; subst cIn
    refine ⟨cEnv0, tvIn, hshIn, Nat.le_refl _, hInLt, hInBase, fun _ _ => rfl, hEnvIn, fun bi ri ci => ?_, fun _ hcn => by cases hcn⟩
    rw [hValIn ⟨bi.val * outR + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci]
    simp only [mul_add_div ri.isLt, mul_add_mod ri.isLt, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

private theorem condNeNorm_congr {b1 b2 : Bool} {x y : UInt16} (hb : b1 = b2) (hxy : x = y) :
    (if b1 then neNorm x else x) = (if b2 then neNorm y else y) := by rw [hb, hxy]
private theorem rawMatmulIn_congr_pixel {is4D : Bool} {rX1 rX2 : Nat} {d : TensorDims} {t1 t2 : Tensor UInt16 d}
    (hr : rX1 = rX2) (h : ∀ ch r col, t1 ch r col = t2 ch r col) (bi ri ci : Nat) :
    rawMatmulIn is4D rX1 d t1 bi ri ci = rawMatmulIn is4D rX2 d t2 bi ri ci := by
  subst hr; unfold rawMatmulIn
  cases is4D with
  | true =>
    simp only [↓reduceIte]; by_cases hc : bi < d.c ∧ ri < d.h ∧ ci < d.w
    · simp only [hc, and_self, ↓reduceDIte, h]
    · simp only [hc, ↓reduceDIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; by_cases hc : bi * rX1 + ri < d.c ∧ 0 < d.h ∧ ci < d.w
    · simp only [hc, and_self, ↓reduceDIte, h]
    · simp only [hc, ↓reduceDIte]
private theorem tensorValToTensorLogical_eq_of_mk {sh : List Nat} {d : TensorDims} {tv : TensorVal UInt16} {t : Tensor UInt16 d}
    (hsh : logicalToDims? sh = some d) (htv : logicalToDims? tv.shape = some d) (heq : tensorToTensorValLogical sh d hsh t = tv) :
    tensorValToTensorLogical d tv htv = t := by subst heq; exact tensorValToTensorLogical_tensorToTensorValLogical sh d hsh t
private theorem eval_opt3_dep_match_eq {α β γ δ : Type}
    {M : ∀ (o1 : Option α) (o2 : Option β) (o3 : Option γ),
      ((a : α) → (b : β) → (c : γ) → o1 = some a → o2 = some b → o3 = some c → δ) →
      ((x1 : Option α) → (x2 : Option β) → (x3 : Option γ) → o1 = x1 → o2 = x2 → o3 = x3 → δ) → δ}
    {x : Option α} {y : Option β} {z : Option γ} {a : α} {b : β} {c : γ} {r : δ}
    {f1 : (a' : α) → (b' : β) → (c' : γ) → x = some a' → y = some b' → z = some c' → δ}
    {f0 : (x1 : Option α) → (x2 : Option β) → (x3 : Option γ) → x = x1 → y = x2 → z = x3 → δ}
    (hx : x = some a) (hy : y = some b) (hz : z = some c) (h : M x y z f1 f0 = r) :
    M (some a) (some b) (some c) (fun a' b' c' h1 h2 h3 => f1 a' b' c' (hx.trans h1) (hy.trans h2) (hz.trans h3))
      (fun x1 x2 x3 h1 h2 h3 => f0 x1 x2 x3 (hx.trans h1) (hy.trans h2) (hz.trans h3)) = r := by subst hx; subst hy; subst hz; exact h

/-- Full soundness of `buildCoreMatmulDagNodes` against `evalCoreMatmulVal` over 3D and 4D shapes
    (allowing cross-rank aliased input tensors `taVal`/`tbVal` that agree pixel-for-pixel with the
    CoreIR inputs `taOrig`/`tbOrig`). -/
theorem buildCoreMatmulDagNodes_sound
    {aId bId outId synthBase nextSynthId : Nat}
    {aDims bDims outDims : TensorDims} {outTy : TensorType}
    {is4D trA trB : Bool} {heads m k n : Nat} {scaleBits : UInt16}
    {taVal tbVal taOrig tbOrig tyVal : TensorVal UInt16} {envBase : Env UInt16}
    (haPos : 0 < aDims.c ∧ 0 < aDims.h ∧ 0 < aDims.w)
    (hbPos : 0 < bDims.c ∧ 0 < bDims.h ∧ 0 < bDims.w)
    (haSh : logicalToDims? taVal.shape = some aDims)
    (hbSh : logicalToDims? tbVal.shape = some bDims)
    (haOrig : logicalToDims? taOrig.shape = some aDims)
    (hbOrig : logicalToDims? tbOrig.shape = some bDims)
    (hAPix : ∀ ch r col, tensorValToTensorLogical aDims taVal haSh ch r col =
      tensorValToTensorLogical aDims taOrig haOrig ch r col)
    (hBPix : ∀ ch r col, tensorValToTensorLogical bDims tbVal hbSh ch r col =
      tensorValToTensorLogical bDims tbOrig hbOrig ch r col)
    (hySh : logicalToDims? tyVal.shape = some outDims)
    (hOutTy : outTy.dtype = .fp16 ∧ logicalToDims? outTy.shape.toList = some outDims ∧ tyVal.shape = outTy.shape.toList)
    (hMode : parseCoreMatmulModeLogical? trA trB scaleBits taOrig.shape tbOrig.shape outTy.shape.toList aDims bDims outDims =
      some (is4D, heads, m, k, n))
    (hEval : evalCoreMatmulVal trA trB scaleBits taOrig tbOrig outTy = some [tyVal])
    (hBaseLe : synthBase ≤ nextSynthId)
    (hALt : aId < synthBase) (hBLt : bId < synthBase) (hOutLt : outId < synthBase)
    (hAEnv : envBase aId = some taVal) (hBEnv : envBase bId = some tbVal) (hOutEnv : envBase outId = some tyVal) :
    let res := buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ res.2 ∧
      (∀ v < nextSynthId, cEnvExt' v = envBase v) ∧
      (∀ cn ∈ res.1,
        MatmulSubNodeSatisfied cEnvExt' cn ∧
        cn.outId < res.2 ∧
        (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < res.2 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
  rcases parseCoreMatmulModeLogical_props haPos hbPos hMode with ⟨_, hHPos, hMPos, hKPos, hNPos, hDimsMode⟩
  let rA := if trA then k else m; let cA := if trA then m else k
  let rB := if trB then n else k; let cB := if trB then k else n
  have hrAPos : 0 < rA := by cases trA; exact hMPos; exact hKPos
  have hcAPos : 0 < cA := by cases trA; exact hKPos; exact hMPos
  have hrBPos : 0 < rB := by cases trB; exact hKPos; exact hNPos
  have hcBPos : 0 < cB := by cases trB; exact hNPos; exact hKPos
  let rawA := rawMatmulIn is4D rA aDims (tensorValToTensorLogical aDims taVal haSh)
  let rawB := rawMatmulIn is4D rB bDims (tensorValToTensorLogical bDims tbVal hbSh)
  let readA (bi mi ki : Nat) : UInt16 :=
    let v := rawA bi (if trA then ki else mi) (if trA then mi else ki)
    if ((is4D && rA != 1) || trA) then neNorm v else v
  let readB (bi ki ni : Nat) : UInt16 :=
    let v := rawB bi (if trB then ni else ki) (if trB then ki else ni)
    if ((is4D && rB != 1) || trB) then neNorm v else v
  have hAMode : if is4D then aDims = { c := heads, h := rA, w := cA } else aDims = { c := heads * rA, h := 1, w := cA } := by
    cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢; exact hDimsMode.1)
  have hBMode : if is4D then bDims = { c := heads, h := rB, w := cB } else bDims = { c := heads * rB, h := 1, w := cB } := by
    cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢; exact hDimsMode.2.1)
  have hOutMode : if is4D then outDims = { c := heads, h := m, w := n } else outDims = { c := heads * m, h := 1, w := n } := by
    cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢; exact hDimsMode.2.2)
  have hTyPixel : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal hySh ch r col =
        evalNeMatmulCell k scaleBits
          (fun ki => readA (if is4D then ch.val else ch.val / m) (if is4D then r.val else ch.val % m) ki)
          (fun ki => readB (if is4D then ch.val else ch.val / m) ki col.val) := fun ch r col => by
    have hNormAEq : ((is4D && aDims.h != 1) || trA) = ((is4D && rA != 1) || trA) := by
      cases h4 : is4D with | false => rfl | true => simp only [h4, ↓reduceIte] at hAMode; rw [hAMode]
    have hNormBEq : ((is4D && bDims.h != 1) || trB) = ((is4D && rB != 1) || trB) := by
      cases h4 : is4D with | false => rfl | true => simp only [h4, ↓reduceIte] at hBMode; rw [hBMode]
    have hRBEq : (if trB then outDims.w else k) = rB := by
      have hw : outDims.w = n := by cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOutMode; rw [hOutMode])
      cases trB with | false => rfl | true => exact hw
    unfold evalCoreMatmulVal at hEval
    simp only [show (outTy.dtype != .fp16) = false by rw [hOutTy.1]; rfl, Bool.false_eq_true, ↓reduceIte] at hEval
    have hEval := eval_opt3_dep_match_eq haOrig hbOrig hOutTy.2.1 hEval
    dsimp only at hEval
    rw [hMode] at hEval; dsimp only at hEval
    have hEq := (List.cons.inj (Option.some.inj hEval)).1
    rw [tensorValToTensorLogical_eq_of_mk hOutTy.2.1 hySh hEq]
    exact evalNeMatmulCell_congr_mv
      (fun _ _ => condNeNorm_congr hNormAEq (rawMatmulIn_congr_pixel rfl (fun c' r' w' => (hAPix c' r' w').symm) _ _ _))
      (fun _ _ => condNeNorm_congr hNormBEq (rawMatmulIn_congr_pixel hRBEq (fun c' r' w' => (hBPix c' r' w').symm) _ _ _))
  clear hEval hMode hAPix hBPix haOrig hbOrig hOutTy hDimsMode
  -- Stages 1–4: generalize each stage tuple to atomic fvars to avoid exponential `if` nesting
  unfold buildCoreMatmulDagNodes; dsimp only
  generalize hpA : (if (is4D && (if trA then k else m) != 1) = true then ([DagAneNode.reshape aId nextSynthId aDims { c := heads * (if trA then k else m), h := 1, w := if trA then m else k } true], nextSynthId, nextSynthId + 1) else ([], aId, nextSynthId)) = pA
  rcases pA with ⟨packANodes, curA1, nid1⟩; dsimp only
  obtain ⟨cEnv1, tvA1, hshA1, hNid1Ge, hCurA1Lt, hCurA1Base, hPres1, hEnvA1, hValA1, hSat1⟩ :=
    packMatmulInput_sound (nid := nextSynthId) (aId := aId) (bId := bId) (outId := outId)
      hHPos hrAPos hcAPos haPos haSh hAMode hBaseLe hALt (Or.inl rfl) hAEnv hpA
  generalize hpB : (if (is4D && (if trB then n else k) != 1) = true then ([DagAneNode.reshape bId nid1 bDims { c := heads * (if trB then n else k), h := 1, w := if trB then k else n } true], nid1, nid1 + 1) else ([], bId, nid1)) = pB
  rcases pB with ⟨packBNodes, curB1, nid2⟩; dsimp only
  have hBaseLe1 : synthBase ≤ nid1 := Nat.le_trans hBaseLe hNid1Ge
  obtain ⟨cEnv2, tvB1, hshB1, hNid2Ge, hCurB1Lt, hCurB1Base, hPres2, hEnvB1, hValB1, hSat2⟩ :=
    packMatmulInput_sound (nid := nid1) (aId := aId) (bId := bId) (outId := outId)
      hHPos hrBPos hcBPos hbPos hbSh hBMode hBaseLe1 hBLt (Or.inr rfl)
      ((hPres1 bId (Nat.lt_of_lt_of_le hBLt hBaseLe)).trans hBEnv) hpB
  generalize htA : (if trA = true then ([DagAneNode.matmulTr curA1 nid2 heads k m], nid2, nid2 + 1) else ([], curA1, nid2)) = tA
  rcases tA with ⟨trANodes, curA2, nid3⟩; dsimp only
  have hBaseLe2 : synthBase ≤ nid2 := Nat.le_trans hBaseLe1 hNid2Ge
  obtain ⟨cEnv3, tvA2, hshA2, hNid3Ge, hCurA2Lt, hCurA2Base, hPres3, hEnvA2, hValA2, hSat3⟩ :=
    trMatmulInput_sound (tr := trA) (packFlag := is4D && rA != 1) (outR := m) (outC := k) (nid := nid2)
      (aId := aId) (bId := bId) (outId := outId) (origId := aId) (raw := rawA)
      hHPos hMPos hKPos rfl rfl hshA1 hBaseLe2 (Nat.lt_of_lt_of_le hCurA1Lt hNid2Ge) hCurA1Base (Or.inl rfl)
      ((hPres2 curA1 hCurA1Lt).trans hEnvA1) hValA1 htA
  generalize htB : (if trB = true then ([DagAneNode.matmulTr curB1 nid3 heads n k], nid3, nid3 + 1) else ([], curB1, nid3)) = tB
  rcases tB with ⟨trBNodes, curB2, nid4⟩; dsimp only
  have hBaseLe3 : synthBase ≤ nid3 := Nat.le_trans hBaseLe2 hNid3Ge
  obtain ⟨cEnv4, tvB2, hshB2, hNid4Ge, hCurB2Lt, hCurB2Base, hPres4, hEnvB2, hValB2, hSat4⟩ :=
    trMatmulInput_sound (tr := trB) (packFlag := is4D && rB != 1) (outR := k) (outC := n) (nid := nid3)
      (aId := aId) (bId := bId) (outId := outId) (origId := bId) (raw := rawB)
      hHPos hKPos hNPos rfl rfl hshB1 hBaseLe3 (Nat.lt_of_lt_of_le hCurB1Lt hNid3Ge) hCurB1Base (Or.inr rfl)
      ((hPres3 curB1 hCurB1Lt).trans hEnvB1) hValB1 htB
  clear hpA hpB htA htB
  have hBaseLe4 : synthBase ≤ nid4 := Nat.le_trans hBaseLe3 hNid4Ge
  have hNid14 : nid1 ≤ nid4 := Nat.le_trans hNid2Ge (Nat.le_trans hNid3Ge hNid4Ge)
  have hNid24 : nid2 ≤ nid4 := Nat.le_trans hNid3Ge hNid4Ge
  have hNid04 : nextSynthId ≤ nid4 := Nat.le_trans hNid1Ge hNid14
  have hEnvA2_4 : cEnv4 curA2 = some tvA2 := (hPres4 curA2 hCurA2Lt).trans hEnvA2
  have hPres24 : ∀ v < nid2, cEnv4 v = cEnv2 v := fun v hv => (hPres4 v (Nat.lt_of_lt_of_le hv hNid3Ge)).trans (hPres3 v hv)
  have hPres14 : ∀ v < nid1, cEnv4 v = cEnv1 v := fun v hv => (hPres24 v (Nat.lt_of_lt_of_le hv hNid2Ge)).trans (hPres2 v hv)
  have hPres4Base : ∀ v < nextSynthId, cEnv4 v = envBase v := fun v hv => (hPres14 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hPres1 v hv)
  have hOutEnv4 : cEnv4 outId = some tyVal := (hPres4Base outId (Nat.lt_of_lt_of_le hOutLt hBaseLe)).trans hOutEnv
  clear hNid1Ge hNid2Ge hNid3Ge hCurA1Lt hCurA1Base hCurB1Lt hCurB1Base hPres1 hPres2 hPres3 hEnvA1 hEnvB1
    hValA1 hValB1 hAEnv hBEnv hALt hBLt hrAPos hcAPos hrBPos hcBPos hBaseLe1 hBaseLe2 hBaseLe3
    haPos hbPos hAMode hBMode
  -- Stage 5: mmNodes (single `.neMatmul` or multi-slice + `.matmulJoin`)
  let needUnpack := is4D && m != 1
  have hPosMm : 0 < heads * m ∧ 0 < 1 ∧ 0 < n := ⟨Nat.mul_pos hHPos hMPos, Nat.zero_lt_one, hNPos⟩
  let tMm : Tensor UInt16 { c := heads * m, h := 1, w := n } := fun outCh _ ni =>
    evalNeMatmulCell k scaleBits (fun ki => readA (outCh.val / m) (outCh.val % m) ki) (fun ki => readB (outCh.val / m) ki ni.val)
  have hTMmEqCell : ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
      tMm outCh r ni =
        have hbi : outCh.val / m < heads := (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then tensorValToTensorLogical { c := heads * m, h := 1, w := k } tvA2 hshA2
              ⟨outCh.val / m * m + outCh.val % m, mul_add_lt_mul hbi (Nat.mod_lt _ hMPos)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then tensorValToTensorLogical { c := heads * k, h := 1, w := n } tvB2 hshB2
              ⟨outCh.val / m * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000) := fun outCh _ ni =>
    evalNeMatmulCell_congr_mv
      (fun ki hki => by simp only [hki, ↓reduceDIte]; exact (hValA2 ⟨outCh.val / m, (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt⟩ ⟨outCh.val % m, Nat.mod_lt _ hMPos⟩ ⟨ki, hki⟩).symm)
      (fun ki hki => by simp only [hki, ↓reduceDIte]; exact (hValB2 ⟨outCh.val / m, (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt⟩ ⟨ki, hki⟩ ni).symm)
  have hChooseMm : ∀ (cEnvPre : Env UInt16) (nidPre : Nat), synthBase ≤ nidPre → cEnvPre outId = some tyVal →
      let mmId := if needUnpack then nidPre else outId; let nidNext := if needUnpack then nidPre + 1 else nidPre
      ∃ (cEnvOut : Env UInt16) (tvOut : TensorVal UInt16) (hshOut : logicalToDims? tvOut.shape = some { c := heads * m, h := 1, w := n }),
        nidPre ≤ nidNext ∧ mmId < nidNext ∧ (needUnpack = true → synthBase ≤ mmId) ∧ (mmId < synthBase → mmId = outId) ∧
        (∀ v < nidPre, cEnvOut v = cEnvPre v) ∧ cEnvOut mmId = some tvOut ∧
        (∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
          tensorValToTensorLogical { c := heads * m, h := 1, w := n } tvOut hshOut outCh r ni = tMm outCh r ni) := by
    intro cEnvPre nidPre hPreGe hOutPre
    cases hNU : needUnpack with
    | true =>
      simp only [↓reduceIte]; let tvMm := tensorToTensorVal { c := heads * m, h := 1, w := n } tMm
      exact ⟨Env.set cEnvPre nidPre tvMm, tvMm, logicalToDims_of_4D hPosMm, Nat.le_succ _, Nat.lt_succ_self _,
        fun _ => hPreGe, fun hc => absurd hc (Nat.not_lt_of_ge hPreGe), fun v hv => mv_envSet_ne (Nat.ne_of_lt hv),
        envSet_eq, fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPosMm]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hOutD : outDims = { c := heads * m, h := 1, w := n } := by
        cases h4 : is4D with
        | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOutMode; exact hOutMode
        | true =>
          have hm1 : m = 1 := bne_eq_false_iff_eq.mp (by dsimp only [needUnpack] at hNU; rwa [h4, Bool.true_and] at hNU)
          simp only [h4, ↓reduceIte] at hOutMode; rw [hOutMode, hm1, Nat.mul_one]
      have hySh' : logicalToDims? tyVal.shape = some { c := heads * m, h := 1, w := n } := by rw [hySh, hOutD]
      refine ⟨cEnvPre, tyVal, hySh', Nat.le_refl _, Nat.lt_of_lt_of_le hOutLt hPreGe, (fun hc => False.elim hc),
        fun _ => trivial, fun _ _ => rfl, hOutPre, fun outCh r ni => ?_⟩
      rw [tensorVal_eq_of_dims hOutD.symm hySh' hySh (ch2 := ⟨outCh.val, hOutD ▸ outCh.isLt⟩)
            (r2 := ⟨r.val, hOutD ▸ r.isLt⟩) (col2 := ⟨ni.val, hOutD ▸ ni.isLt⟩) rfl rfl rfl, hTyPixel]
      cases h4 : is4D with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, tMm]
      | true =>
        have hm1 : m = 1 := bne_eq_false_iff_eq.mp (by dsimp only [needUnpack] at hNU; rwa [h4, Bool.true_and] at hNU)
        simp only [↓reduceIte, hm1, Nat.div_one, Nat.mod_one, Nat.lt_one_iff.mp r.isLt, tMm]
  generalize hmmRes :
    (if m <= 16 then
      let mmId := if needUnpack then nid4 else outId; let nidNext := if needUnpack then nid4 + 1 else nid4
      ([DagAneNode.neMatmul curA2 curB2 mmId heads m k n 0 m scaleBits], mmId, nidNext)
    else
      let (slNodes, slIds, slMs, nidS) :=
        buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) nid4
      let mmId := if needUnpack then nidS else outId; let nidNext := if needUnpack then nidS + 1 else nidS
      (slNodes ++ [.matmulJoin slIds mmId heads m n slMs], mmId, nidNext)) = mmRes
  rcases mmRes with ⟨mmNodes, mmId, nid5⟩; dsimp only
  have hStage5 : ∃ (cEnv5 : Env UInt16) (tvMm : TensorVal UInt16)
      (hshMm : logicalToDims? tvMm.shape = some { c := heads * m, h := 1, w := n }),
      nid4 ≤ nid5 ∧ mmId < nid5 ∧ (needUnpack = true → synthBase ≤ mmId) ∧
      (∀ v < nid4, cEnv5 v = cEnv4 v) ∧ cEnv5 mmId = some tvMm ∧
      (∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
        tensorValToTensorLogical { c := heads * m, h := 1, w := n } tvMm hshMm outCh r ni = tMm outCh r ni) ∧
      (∀ cn ∈ mmNodes, NodeOk cEnv5 nid5 synthBase aId bId outId cn) := by
    have hCurA2Lt4 : curA2 < nid4 := Nat.lt_of_lt_of_le hCurA2Lt hNid4Ge
    have hABInOk : ∀ {nidX : Nat} (hle : nid4 ≤ nidX) (v : Nat), v ∈ [curA2, curB2] →
        v < nidX ∧ (v < synthBase → v = aId ∨ v = bId) := fun hle v hv => by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨Nat.lt_of_lt_of_le hCurA2Lt4 hle, fun h => Or.inl (hCurA2Base h)⟩
      · cases List.mem_singleton.mp hv'
        exact ⟨Nat.lt_of_lt_of_le hCurB2Lt hle, fun h => Or.inr (hCurB2Base h)⟩
    by_cases hm16 : m ≤ 16
    · simp only [hm16, ↓reduceIte, Prod.mk.injEq] at hmmRes; rcases hmmRes with ⟨rfl, rfl, rfl⟩
      obtain ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hMmBase, hPres5, hEnvMm, hValMm⟩ := hChooseMm cEnv4 nid4 hBaseLe4 hOutEnv4
      refine ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hPres5, hEnvMm, hValMm, fun cn hcn => ?_⟩
      cases List.mem_singleton.mp hcn
      exact ⟨⟨⟨hHPos, hMPos, by rw [Nat.zero_add]; exact Nat.le_refl m⟩, tvA2, tvB2, tvMm, hshA2, hshB2, hshMm,
          (hPres5 curA2 hCurA2Lt4).trans hEnvA2_4, (hPres5 curB2 hCurB2Lt).trans hEnvB2, hEnvMm, fun outCh r ni => by
            rw [hValMm outCh r ni, hTMmEqCell outCh r ni]; apply evalNeMatmulCell_congr_mv
            · intro ki hki; simp only [hki, ↓reduceDIte, Nat.zero_add]
            · intro ki hki; simp only [hki, ↓reduceDIte]⟩,
        hMmLt, hMmBase, hABInOk hNidLe⟩
    · simp only [hm16, ↓reduceIte] at hmmRes
      have hSlSound := buildMatmulSliceNodes_sound (curA := curA2) (curB := curB2) (heads := heads) (totalM := m)
        (k := k) (n := n) (scaleBits := scaleBits) ⟨hHPos, hMPos, hKPos, hNPos⟩ hshA2 hshB2
        (Vane.Tiling.ceilDiv m 16) 0 nid4 cEnv4 hCurA2Lt4 hCurB2Lt hEnvA2_4 hEnvB2
        (Or.inr (Nat.zero_add _ ▸ StripHelpers.ceilDiv_pred_mul_lt hMPos (Nat.zero_lt_succ 15)))
      generalize hslRes : buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) nid4 = slRes at hmmRes hSlSound
      rcases slRes with ⟨slNodes, slIds, slMs, nidS⟩; dsimp only at hmmRes hSlSound
      simp only [Prod.mk.injEq] at hmmRes; rcases hmmRes with ⟨rfl, rfl, rfl⟩
      obtain ⟨hSlNidEq, hSlIdsRange, cEnvS, tsSl, hPresS, hSlNodesSat, hJoinInputsS, hJoinPixS⟩ := hSlSound
      have hSlNidGe4 : nid4 ≤ nidS := hSlNidEq.symm ▸ Nat.le_add_right _ _
      obtain ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hMmBase, hPres5S, hEnvMm, hValMm⟩ :=
        hChooseMm cEnvS nidS (Nat.le_trans hBaseLe4 hSlNidGe4) ((hPresS outId (Nat.lt_of_lt_of_le hOutLt hBaseLe4)).trans hOutEnv4)
      have hSlNodesOk : ∀ cn ∈ slNodes, NodeOk cEnvS nidS synthBase aId bId outId cn := fun cn hSl => by
        rcases hSlNodesSat cn hSl with ⟨hsat, hlo, hhi, hins⟩
        exact ⟨hsat, hSlNidEq.symm ▸ hhi, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hlo)),
          fun v hv => hABInOk hSlNidGe4 v (hins ▸ hv)⟩
      refine ⟨cEnv5, tvMm, hshMm, Nat.le_trans hSlNidGe4 hNidLe, hMmLt, hMmGe,
        fun v hv => (hPres5S v (Nat.lt_of_lt_of_le hv hSlNidGe4)).trans (hPresS v hv), hEnvMm, hValMm, fun cn hcn => ?_⟩
      rcases List.mem_append.mp hcn with hSl | hJn
      · exact nodeOk_mono hNidLe hPres5S hSlNodesOk cn hSl
      · cases List.mem_singleton.mp hJn
        refine ⟨⟨hMPos, tvMm, hshMm, tsSl, hEnvMm,
            coreMatmulJoinInputs_of_agree hJoinInputsS (fun v hv => hPres5S v (hSlNidEq.symm ▸ (hSlIdsRange v hv).2)),
            fun outCh r ni => by
              rw [hValMm outCh r ni, hTMmEqCell outCh r ni]
              have hbi : outCh.val / m < heads := (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt; have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
              have h1 := hJoinPixS ⟨outCh.val / m, hbi⟩ (outCh.val % m) ni
                (Nat.zero_mul 16 ▸ Nat.zero_add _ ▸ hmi) (StripHelpers.lt_of_lt_ceilDiv_mul hmi (Nat.zero_lt_succ 15))
              simp only [Nat.zero_mul, Nat.zero_add, hbi, hmi, and_self, ↓reduceDIte] at h1; exact h1.symm⟩,
          hMmLt, hMmBase, fun v hv =>
            ⟨Nat.lt_of_lt_of_le (hSlNidEq.symm ▸ (hSlIdsRange v hv).2) hNidLe,
             fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 (hSlIdsRange v hv).1))⟩⟩
  clear hmmRes hTMmEqCell hChooseMm hOutEnv4 hEnvA2_4 hEnvB2 hValA2 hValB2 hCurA2Lt hCurA2Base hCurB2Lt hCurB2Base hBaseLe4
  obtain ⟨cEnv5, tvMm, hshMm, hNid5Ge, hMmOutLt, hMmOutGe, hPres5, hEnvMm, hValMm, hSat5⟩ := hStage5
  have hNid05 : nextSynthId ≤ nid5 := Nat.le_trans hNid04 hNid5Ge
  have hPres5_all : ∀ v < nextSynthId, cEnv5 v = envBase v := fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid04)).trans (hPres4Base v hv)
  refine ⟨cEnv5, hNid05, hPres5_all, fun cn hcn => ?_⟩
  simp only [List.mem_append] at hcn
  rcases hcn with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact nodeOk_mono (Nat.le_trans hNid14 hNid5Ge) (fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid14)).trans (hPres14 v hv)) hSat1 cn h1
  · exact nodeOk_mono (Nat.le_trans hNid24 hNid5Ge) (fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid24)).trans (hPres24 v hv)) hSat2 cn h2
  · exact nodeOk_mono (Nat.le_trans hNid4Ge hNid5Ge) (fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid4Ge)).trans (hPres4 v hv)) hSat3 cn h3
  · exact nodeOk_mono hNid5Ge hPres5 hSat4 cn h4
  · exact hSat5 cn h5
  · by_cases hNU : needUnpack = true
    · simp only [show (is4D && m != 1) = true from hNU, ↓reduceIte, List.mem_singleton] at h6; subst h6
      have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hNU).1
      have hOut4D : outDims = { c := heads, h := m, w := n } := by
        simp only [h4, ↓reduceIte] at hOutMode; exact hOutMode
      refine ⟨⟨hPosMm, by rw [hOut4D]; dsimp only; rw [Nat.mul_one], tvMm, tyVal, hshMm, hySh,
          hEnvMm, (hPres5_all outId (Nat.lt_of_lt_of_le hOutLt hBaseLe)).trans hOutEnv, fun ch r col => ?_⟩,
        Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hBaseLe hNid05), fun _ => rfl,
        fun v hv => by cases List.mem_singleton.mp hv; exact ⟨hMmOutLt, fun hc => absurd hc (Nat.not_lt_of_ge (hMmOutGe hNU))⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hTyPixel ch r col, hValMm]
      have hOutH : outDims.h = m := congrArg TensorDims.h hOut4D
      have hOutW : outDims.w = n := congrArg TensorDims.w hOut4D
      have hrLtM : r.val < m := hOutH ▸ r.isLt; have hcolLtN : col.val < n := hOutW ▸ col.isLt
      have hDivMod : ((ch.val * outDims.h + r.val) * outDims.w + col.val) / (1 * n) = ch.val * m + r.val ∧
          ((ch.val * outDims.h + r.val) * outDims.w + col.val) % (1 * n) = col.val := by
        have hEq : (ch.val * outDims.h + r.val) * outDims.w + col.val = (ch.val * m + r.val) * n + col.val :=
          (congrArg (fun x => (ch.val * x + r.val) * outDims.w + col.val) hOutH).trans
            (congrArg (fun x => (ch.val * m + r.val) * x + col.val) hOutW)
        rw [hEq, Nat.one_mul]; exact ⟨mul_add_div (a := ch.val * m + r.val) hcolLtN, mul_add_mod (a := ch.val * m + r.val) hcolLtN⟩
      simp only [h4, ↓reduceIte, hDivMod.1, hDivMod.2, mul_add_div hrLtM, mul_add_mod hrLtM, Nat.mod_eq_of_lt hcolLtN,
        tMm, readA, readB, rA, rB, rawA, rawB]
    · rw [ite_eq_right (fun hp => absurd hp hNU)] at h6; cases h6


end Vane.Proofs
