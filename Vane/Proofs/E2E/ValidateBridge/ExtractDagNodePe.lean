module

import Vane.Proofs.E2E.ValidateBridge.ShapePreservation
public import Vane.Proofs.E2E.ValidateBridge.CoreStepInvariants

public section

/-!
# PE invariants for `extractCoreDagNode` and `extractCoreDagNodes`. (`Vane.Proofs.E2E.ValidateBridge.ExtractDagNodePe`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Lut
open Vane.Pool
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.UnifiedChain
open Vane.Spec
open Vane.Float16
open Vane.Tiling

private theorem array_eq_singleton_of_toList {α : Type} {xs : Array α} {a : α}
    (h : xs.toList = [a]) : xs = #[a] := by
  rcases xs with ⟨l⟩; cases h; rfl

private theorem opt_none_elim {α : Type} {P : Prop} {r : α} : (none : Option α) = some r → P :=
  fun h => nomatch h

private theorem opt_if_none {α : Type} {P : Prop} {c : Bool} {e : Option α} {r : α}
    (hk : c = false → e = some r → P) : (if c = true then none else e) = some r → P := by
  cases c with | true => exact opt_none_elim | false => exact hk rfl

private theorem opt_if_some_none {α : Type} {P : Prop} {c : Bool} {e : Option α} {r : α}
    (hk : c = true → e = some r → P) : (if c = true then e else none) = some r → P := by
  cases c with | false => exact opt_none_elim | true => exact hk rfl

private theorem opt_if_prop_some_none {α : Type} {p : Prop} [Decidable p] {P : Prop}
    {e : Option α} {r : α}
    (hk : p → e = some r → P) : (if p then e else none) = some r → P := by
  intro h
  by_cases hp : p
  · rw [ite_eq_then hp] at h; exact hk hp h
  · rw [ite_eq_else hp] at h; cases h

private theorem opt_ite_branch {α : Type} {P : Prop} {c : Bool} {t e : Option α} {r : α}
    (ht : c = true → t = some r → P) (he : c = false → e = some r → P) :
    (if c = true then t else e) = some r → P := by
  cases c with | true => exact ht rfl | false => exact he rfl

private theorem peel_fp16_outDims {α : Type} {P : Prop} {c1 c2 : Bool}
    {outDims? : Option TensorDims} {f : TensorDims → Option α} {r : α}
    (hk : ∀ d, f d = some r → P) :
    (if c1 = true then none else if c2 = true then none
      else match outDims? with | none => none | some d => f d) = some r → P := by
  cases c1 with
  | true => exact opt_none_elim
  | false =>
    cases c2 with
    | true => exact opt_none_elim
    | false =>
      cases outDims? with
      | none => exact opt_none_elim
      | some d => exact hk d

private theorem opt_stepInv_eq
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat mat1 mat' : CoreMatState} {aEnv1 aEnv' : CoreAliasEnv} {cEnv1 cEnv' : CoreConstEnv}
    {envS1 envS' : CoreShapeEnv} {nid nid1 nid' : ValueId} {cNodes0 cNodes1 : List DagAneNode}
    (hInv : CoreStepInv g envOF envCF mat mat1 aEnv1 cEnv1 nid nid1 cNodes0) :
    some (cNodes0, envS1, cEnv1, aEnv1, mat1, nid1) =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  intro h; cases h; exact hInv

private theorem coreStepInv_singleGraph
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat : CoreMatState} {aEnv : CoreAliasEnv} {cEnv : CoreConstEnv}
    {nid outId inId : ValueId} {cNd : DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g) (hInLe : inId ≤ maxGraphValueId g)
    (hInIds : dagNodeInIds cNd = [resolveAlias aEnv inId]) (hOutC : cNd.outId = outId)
    (hStep : envOF inId = envCF inId → envOF outId = envCF outId) :
    CoreStepInv g envOF envCF mat mat aEnv cEnv nid nid [cNd] := by
  have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g := hAliasB inId hInLe
  refine ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨fun u hu => by
        rw [hInIds, List.mem_singleton] at hu; subst hu; exact Nat.lt_of_le_of_lt hRLe hNidGt,
      by rw [hOutC]; exact Nat.lt_of_le_of_lt hOutLe hNidGt⟩
  · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx
    rw [hInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
  · intro x hx _; simp only [List.mem_singleton] at hx; subst hx
    rw [hOutC, hInIds]
    exact Or.inl ⟨hOutLe, fun hIn => hStep (hAliasEq inId (hIn _ List.mem_cons_self hRLe))⟩

private theorem coreStepInv_nonPeList_singleIn
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat : CoreMatState} {aEnv : CoreAliasEnv} {cEnv : CoreConstEnv}
    {nid outId rIn : ValueId} {cNd : DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g) (hRLe : rIn ≤ maxGraphValueId g)
    (hInIds : dagNodeInIds cNd = [rIn]) (hOutC : cNd.outId = outId)
    (hNP1 : ¬IsPurePeDagNode cNd) (hNP2 : ¬IsIdentityViewDagNode cNd) :
    CoreStepInv g envOF envCF mat mat aEnv cEnv nid nid [cNd] := by
  refine ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨fun u hu => by
        rw [hInIds, List.mem_singleton] at hu; subst hu; exact Nat.lt_of_le_of_lt hRLe hNidGt,
      by rw [hOutC]; exact Nat.lt_of_le_of_lt hOutLe hNidGt⟩
  · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx
    rw [hInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
  · intro x hx hPe; simp only [List.mem_singleton] at hx; subst hx
    exact False.elim (hPe.elim hNP1 hNP2)

private theorem coreStepInv_aliasOk
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat : CoreMatState} {aEnv : CoreAliasEnv} {cEnv : CoreConstEnv}
    {nid outId inId : ValueId}
    (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hInLe : inId ≤ maxGraphValueId g)
    (hStep : envOF inId = envCF inId → envOF outId = envCF outId) :
    CoreStepInv g envOF envCF mat mat ((outId, resolveAlias aEnv inId) :: aEnv) cEnv nid nid [] :=
  ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _,
    aliasBound_cons hAliasB (hAliasB inId hInLe),
    aliasImpliesEq_cons hAliasEq (fun hR => hStep (hAliasEq inId hR)),
    hConstEq, (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩

private theorem coreStepInv_qEnvOnly
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat : CoreMatState} {qEnv' : CoreQuantEnv} {aEnv : CoreAliasEnv} {cEnv : CoreConstEnv}
    {nid : ValueId}
    (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF) :
    CoreStepInv g envOF envCF mat { mat with qEnv := qEnv' } aEnv cEnv nid nid [] :=
  ⟨Nat.le_refl _, ⟨hMatAbove.1, hMatAbove.2⟩,
    ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩,
    hAliasB, hAliasEq, hConstEq,
    (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩

private theorem coreStepInv_constFp16
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat : CoreMatState} {aEnv : CoreAliasEnv} {cEnv : CoreConstEnv}
    {nid outId : ValueId} {sh : List Nat} {words : Array UInt16}
    (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutEq : envOF outId = envCF outId) :
    CoreStepInv g envOF envCF mat mat aEnv ((outId, sh, words) :: cEnv) nid nid [] :=
  ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq,
    constEqFinal_cons hConstEq hOutEq,
    (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩

private theorem coreStepInv_concatSingle
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {mat mat1 : CoreMatState} {aEnv : CoreAliasEnv} {cEnv : CoreConstEnv}
    {nid nid1 outId : ValueId} {rIns : List ValueId} {cNd : DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hOutLe : outId ≤ maxGraphValueId g)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hLe1 : nid ≤ nid1) (hMA1 : MatStateAbove g nid1 mat1)
    (hGe1 : MatOnlyAddsGe nid mat mat1)
    (hRInsLt : ∀ u ∈ rIns, u < nid1)
    (hRInsAll : ∀ u ∈ rIns, u ≤ maxGraphValueId g ∨ (∃ inp ∈ mat.staticInputs, inp.id = u) ∨
      (∃ cId d, (cId, d, u) ∈ mat.staticCache) ∨ nid ≤ u)
    (hInIds : dagNodeInIds cNd = rIns) (hOutC : cNd.outId = outId)
    (hNP1 : ¬IsPurePeDagNode cNd) (hNP2 : ¬IsIdentityViewDagNode cNd) :
    CoreStepInv g envOF envCF mat mat1 aEnv cEnv nid nid1 [cNd] := by
  have hOutLt1 : outId < nid1 := Nat.lt_of_le_of_lt hOutLe (Nat.lt_of_lt_of_le hNidGt hLe1)
  refine ⟨hLe1, hMA1, hGe1, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨fun u hu => hRInsLt u (hInIds ▸ hu), hOutC ▸ hOutLt1⟩
  · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx
    exact hRInsAll u (hInIds ▸ hu)
  · intro x hx hPe; simp only [List.mem_singleton] at hx; subst hx
    exact False.elim (hPe.elim hNP1 hNP2)

private theorem extractCoreDagNode_pe_const
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId} {payload : ConstPayload}
    {cNodes1 : List DagAneNode}
    (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hAgree0 : inputs.toList = [] → envOF outId = envCF outId) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .const payload, inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine opt_if_none fun _ => ?_
  cases payload with
  | quant q =>
    refine opt_if_none fun _ => ?_
    generalize outTy.shape.toList = sh
    rcases sh with _ | ⟨cout, _ | ⟨cin, _ | ⟨kh, _ | ⟨kw, _ | _⟩⟩⟩⟩ <;> dsimp -zeta only
    all_goals try exact opt_none_elim
    generalize extractQuantConvWeights? q cout cin (kh * kw) = v; cases v with
    | none => exact opt_none_elim
    | some _ => exact opt_stepInv_eq (coreStepInv_qEnvOnly hMatAbove hAliasB hAliasEq hConstEq)
  | fp16 _ | f32 _ =>
    refine opt_if_none fun hNotBad => ?_
    have hInE : inputs.isEmpty = true := by
      cases hE : inputs.isEmpty with
      | true => rfl
      | false => rw [hE] at hNotBad; cases hNotBad
    have hInNil : inputs.toList = [] := by
      have hSz : inputs.size = 0 := by simpa [Array.isEmpty_iff] using hInE
      exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact hSz)
    generalize constPayloadToF16Words? _ outTy.dtype (shapeProd outTy.shape.toList) = v
    cases v with
    | none => exact opt_none_elim
    | some _ => exact opt_stepInv_eq (coreStepInv_constFp16 hMatAbove hAliasB hAliasEq hConstEq (hAgree0 hInNil))

private theorem extractCoreDagNode_pe_elemUnary
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId} {uop : ElemUnaryOp}
    {cNodes1 : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g)
    (hAgree : (∀ u ∈ inputs.toList, envOF u = envCF u) → envOF outId = envCF outId) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .elemUnary uop, inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine peel_fp16_outDims fun outD => ?_
  generalize hIL : inputs.toList = ins
  rcases ins with _ | ⟨inId, _ | _⟩ <;> dsimp -zeta only
  · exact opt_none_elim
  · have hInIdLe : inId ≤ maxGraphValueId g := hInLe inId (by rw [hIL]; exact List.mem_cons_self)
    have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
      fun hIE => hAgree (fun u hu => by rw [hIL, List.mem_singleton] at hu; subst hu; exact hIE)
    generalize lookupLogicalShape envS inId = lu; cases lu with
    | none => exact opt_none_elim
    | some pIn =>
      rcases pIn with ⟨inLog, inDims⟩; dsimp -zeta only
      refine opt_if_none fun _ => ?_
      generalize coreUnaryToDagOp? uop = cu; cases cu with
      | some dagOp =>
        exact opt_stepInv_eq (coreStepInv_singleGraph hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInIdLe rfl rfl hStepAgree)
      | none =>
        have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g := hAliasB inId hInIdLe
        cases uop with
        | log =>
          dsimp -zeta only; generalize extractNeActOp? (.lut .log2) = a1; cases a1 with
          | none => exact opt_none_elim
          | some _ =>
            exact opt_stepInv_eq (coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
              hRLe hOutLe rfl rfl (.last _ _ rfl rfl) (Or.inl (by rintro (h | h) <;> cases h)))
        | softplus =>
          dsimp -zeta only
          generalize extractNeActOp? (.lut .exp) = a1; generalize extractNeActOp? (.lut .log2) = a2
          cases a1 with
          | none => exact opt_none_elim
          | some _ =>
            cases a2 with
            | none => exact opt_none_elim
            | some _ =>
              exact opt_stepInv_eq (coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
                hRLe hOutLe rfl rfl
                (.step _ _ _ _ rfl rfl (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl)))
                (Or.inl (by rintro (h | h) <;> cases h)))
        | _ => exact opt_none_elim
  · exact opt_none_elim

private theorem extractCoreDagNode_pe_elemBinary
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId} {bop : ElemBinaryOp}
    {cNodes1 : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g)
    (hAgree : (∀ u ∈ inputs.toList, envOF u = envCF u) → envOF outId = envCF outId) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .elemBinary bop, inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine peel_fp16_outDims fun outD => ?_
  generalize hIL : inputs.toList = ins
  rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩ <;> dsimp -zeta only
  · exact opt_none_elim
  · exact opt_none_elim
  · have hRXLe : resolveAlias aEnv xId ≤ maxGraphValueId g :=
      hAliasB xId (hInLe xId (by rw [hIL]; simp))
    have hRZLe : resolveAlias aEnv zId ≤ maxGraphValueId g :=
      hAliasB zId (hInLe zId (by rw [hIL]; simp))
    generalize lookupLogicalShape envS xId = luX; generalize lookupLogicalShape envS zId = luZ
    cases luX with
    | some pX =>
      rcases pX with ⟨xLog, xDims⟩
      cases luZ with
      | some pZ =>
        rcases pZ with ⟨zLog, zDims⟩; dsimp -zeta only
        refine opt_if_none fun _ => ?_
        generalize coreBinaryToPeBinOp? bop = cb; cases cb with
        | some peBin =>
          refine opt_stepInv_eq ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
          · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
            refine ⟨fun u hu => ?_, Nat.lt_of_le_of_lt hOutLe hNidGt⟩
            simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact Nat.lt_of_le_of_lt hRXLe hNidGt
            · exact Nat.lt_of_le_of_lt hRZLe hNidGt
          · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
            simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl; exact Or.inl hRXLe; exact Or.inl hRZLe
          · intro cNd hc _; simp only [List.mem_singleton] at hc; subst hc
            refine Or.inl ⟨hOutLe, fun hIn => ?_⟩
            have hXE := hAliasEq xId (hIn _ List.mem_cons_self hRXLe)
            have hZE := hAliasEq zId (hIn _ (List.mem_cons_of_mem _ List.mem_cons_self) hRZLe)
            exact hAgree fun u hu => by
              rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl; exact hXE; exact hZE
        | none =>
          dsimp -zeta only; generalize extractNeActOp? (.lut .inverse) = inv; cases inv with
          | none => exact opt_none_elim
          | some _ =>
            refine opt_stepInv_eq ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _),
              matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
            · intro cNd hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact ⟨fun u hu => by
                  simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                  exact Nat.lt_trans (Nat.lt_of_le_of_lt hRZLe hNidGt) (Nat.lt_succ_self _),
                  Nat.lt_succ_self _⟩
              · simp only [List.mem_singleton] at hc'; subst hc'
                refine ⟨fun u hu => ?_, Nat.lt_trans (Nat.lt_of_le_of_lt hOutLe hNidGt) (Nat.lt_succ_self _)⟩
                simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl
                · exact Nat.lt_trans (Nat.lt_of_le_of_lt hRXLe hNidGt) (Nat.lt_succ_self _)
                · exact Nat.lt_succ_self _
            · intro cNd hc u hu
              rcases List.mem_cons.mp hc with rfl | hc'
              · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRZLe
              · simp only [List.mem_singleton] at hc'; subst hc'
                simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl; exact Or.inl hRXLe; exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
            · intro cNd hc hPe
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact absurd hPe (by rintro (h | h) <;> cases h)
              · simp only [List.mem_singleton] at hc'; subst hc'
                exact Or.inr (Or.inl ⟨nid, by simp [dagNodeInIds], hNidGt, Nat.lt_succ_self _,
                  fun inp hinp => Nat.ne_of_lt (hMatAbove.1 inp hinp).2⟩)
      | none =>
        dsimp only; generalize hCZ : lookupCoreConst cEnv zId = cz; cases cz with
        | none => exact opt_none_elim
        | some cEnt =>
          rcases cEnt with ⟨cSh, cWords⟩; dsimp only
          generalize hCB : extractCoreConstBinary? bop outId outTy.shape.toList outD
            (resolveAlias aEnv xId) xLog xDims zId cSh cWords false mat nid = cb
          cases cb with
          | none => exact opt_none_elim
          | some res =>
            have hZE : envOF zId = envCF zId := hConstEq zId (by simp [hCZ])
            obtain ⟨h1', h2', h3m, h4, h5, h6⟩ := extractCoreConstBinary_pe_invariants
              hCB hNidGt hMatAbove hRXLe hOutLe
              (fun hRXE => hAgree fun u hu => by
                rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with hU | hU
                · rw [hU]; exact hAliasEq xId hRXE
                · rw [hU]; exact hZE)
            exact opt_stepInv_eq ⟨h1', h2', h3m, hAliasB, hAliasEq, hConstEq, h4, h5, h6⟩
    | none =>
      cases luZ with
      | none => exact opt_none_elim
      | some pZ =>
        rcases pZ with ⟨zLog, zDims⟩; dsimp only
        generalize hCX : lookupCoreConst cEnv xId = cx; cases cx with
        | none => exact opt_none_elim
        | some cEnt =>
          rcases cEnt with ⟨cSh, cWords⟩; dsimp only
          generalize hCB : extractCoreConstBinary? bop outId outTy.shape.toList outD
            (resolveAlias aEnv zId) zLog zDims xId cSh cWords true mat nid = cb
          cases cb with
          | none => exact opt_none_elim
          | some res =>
            have hXE : envOF xId = envCF xId := hConstEq xId (by simp [hCX])
            obtain ⟨h1', h2', h3m, h4, h5, h6⟩ := extractCoreConstBinary_pe_invariants
              hCB hNidGt hMatAbove hRZLe hOutLe
              (fun hRZE => hAgree fun u hu => by
                rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with hU | hU
                · rw [hU]; exact hXE
                · rw [hU]; exact hAliasEq zId hRZE)
            exact opt_stepInv_eq ⟨h1', h2', h3m, hAliasB, hAliasEq, hConstEq, h4, h5, h6⟩
  · exact opt_none_elim

private theorem extractCoreDagNode_pe_conv
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation}
    {cNodes1 : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .conv kh kw sh sw pads groups hasBias act,
        inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine peel_fp16_outDims fun outD => ?_
  generalize hIL : inputs.toList = ins
  rcases ins with _ | ⟨xId, _ | ⟨wId, _ | ⟨bId0, _ | _⟩⟩⟩ <;> dsimp -zeta only
  all_goals try exact opt_none_elim
  · have hRLe : resolveAlias aEnv xId ≤ maxGraphValueId g :=
      hAliasB xId (hInLe xId (by rw [hIL]; exact List.mem_cons_self))
    cases hasBias with
    | true => exact opt_none_elim
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      generalize lookupLogicalShape envS xId = luX; cases luX with
      | none => exact opt_none_elim
      | some pX =>
        rcases pX with ⟨inLog, inDims⟩; dsimp -zeta only
        generalize lookupCoreConst cEnv wId = luW; cases luW with
        | some wEnt =>
          rcases wEnt with ⟨wShape, wWords⟩; dsimp -zeta only
          generalize extractConvAct? act = ea; cases ea with
          | none => exact opt_none_elim
          | some actDesc =>
            dsimp -zeta only; refine opt_if_none fun _ => ?_
            generalize checkCoreConvGeom? inDims outD kh kw sh sw pads groups = cg
            cases cg with
            | none => exact opt_none_elim
            | some geom =>
              rcases geom with ⟨pt, pl, isDw⟩; dsimp -zeta only
              refine opt_if_none fun _ => opt_if_some_none fun _ =>
                opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)
        | none =>
          dsimp -zeta only; generalize lookupCoreQuant mat.qEnv wId = luQ; generalize extractConvAct? act = ea
          cases luQ with
          | none => exact opt_none_elim
          | some qEnt =>
            rcases qEnt with ⟨isD, wShape, qWeights⟩
            cases isD with
            | false => exact opt_none_elim
            | true =>
              cases ea with
              | none => exact opt_none_elim
              | some actDesc =>
                dsimp -zeta only; refine opt_if_none fun _ => ?_
                generalize checkCoreConvGeom? inDims outD kh kw 1 1 pads 1 = cg
                cases cg with
                | none => exact opt_none_elim
                | some geom =>
                  rcases geom with ⟨pt, pl, isDw⟩
                  cases isDw with
                  | true => exact opt_none_elim
                  | false =>
                    exact opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)
  · have hRLe : resolveAlias aEnv xId ≤ maxGraphValueId g :=
      hAliasB xId (hInLe xId (by rw [hIL]; exact List.mem_cons_self))
    cases hasBias with
    | false => exact opt_none_elim
    | true =>
      simp only [↓reduceIte]
      generalize lookupLogicalShape envS xId = luX; cases luX with
      | none => exact opt_none_elim
      | some pX =>
        rcases pX with ⟨inLog, inDims⟩; dsimp -zeta only
        generalize lookupCoreConst cEnv wId = luW; cases luW with
        | some wEnt =>
          rcases wEnt with ⟨wShape, wWords⟩; dsimp -zeta only
          generalize extractConvAct? act = ea; cases ea with
          | none => exact opt_none_elim
          | some actDesc =>
            dsimp -zeta only; refine opt_if_none fun _ => ?_
            generalize checkCoreConvGeom? inDims outD kh kw sh sw pads groups = cg
            cases cg with
            | none => exact opt_none_elim
            | some geom =>
              rcases geom with ⟨pt, pl, isDw⟩; dsimp -zeta only
              refine opt_if_none fun _ => ?_
              generalize lookupCoreConst cEnv bId0 = luB; cases luB with
              | none => exact opt_none_elim
              | some bEnt =>
                rcases bEnt with ⟨bShape, bWords⟩; dsimp -zeta only
                refine opt_if_none fun _ => opt_if_some_none fun _ =>
                  opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)
        | none =>
          dsimp -zeta only; generalize lookupCoreQuant mat.qEnv wId = luQ; generalize extractConvAct? act = ea
          cases luQ with
          | none => exact opt_none_elim
          | some qEnt =>
            rcases qEnt with ⟨isD, wShape, qWeights⟩
            cases isD with
            | false => exact opt_none_elim
            | true =>
              cases ea with
              | none => exact opt_none_elim
              | some actDesc =>
                dsimp -zeta only; refine opt_if_none fun _ => ?_
                generalize checkCoreConvGeom? inDims outD kh kw 1 1 pads 1 = cg
                cases cg with
                | none => exact opt_none_elim
                | some geom =>
                  rcases geom with ⟨pt, pl, isDw⟩
                  cases isDw with
                  | true => exact opt_none_elim
                  | false =>
                    dsimp -zeta only; generalize lookupCoreConst cEnv bId0 = luB; cases luB with
                    | none => exact opt_none_elim
                    | some bEnt =>
                      rcases bEnt with ⟨bShape, bWords⟩; dsimp -zeta only
                      refine opt_if_some_none fun _ =>
                        opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)

private theorem extractCoreDagNode_pe_phaseConv
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups hx vy : Nat} {edgePad hasBias : Bool}
    {act : Conv.ConvActivation} {cNodes1 : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act,
        inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine peel_fp16_outDims fun outD => ?_
  generalize hIL : inputs.toList = ins
  rcases ins with _ | ⟨xId, _ | ⟨wId, _ | ⟨bId0, _ | _⟩⟩⟩ <;> dsimp -zeta only
  all_goals try exact opt_none_elim
  · have hRLe : resolveAlias aEnv xId ≤ maxGraphValueId g :=
      hAliasB xId (hInLe xId (by rw [hIL]; exact List.mem_cons_self))
    cases hasBias with
    | true => exact opt_none_elim
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      generalize lookupLogicalShape envS xId = luX; cases luX with
      | none => exact opt_none_elim
      | some pX =>
        rcases pX with ⟨inLog, inDims⟩; dsimp -zeta only
        generalize lookupCoreConst cEnv wId = luW; generalize extractConvAct? act = ea
        cases luW with
        | none => exact opt_none_elim
        | some wEnt =>
          rcases wEnt with ⟨wShape, wWords⟩
          cases ea with
          | none => exact opt_none_elim
          | some actDesc =>
            dsimp -zeta only; refine opt_if_none fun _ => ?_
            generalize checkCorePhaseConvGeom? inDims outD kh kw sh sw pads groups hx vy = cg
            cases cg with
            | none => exact opt_none_elim
            | some geom =>
              rcases geom with ⟨pt, pl, isDw⟩; dsimp -zeta only
              refine opt_if_none fun _ => opt_if_some_none fun _ =>
                opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)
  · have hRLe : resolveAlias aEnv xId ≤ maxGraphValueId g :=
      hAliasB xId (hInLe xId (by rw [hIL]; exact List.mem_cons_self))
    cases hasBias with
    | false => exact opt_none_elim
    | true =>
      simp only [↓reduceIte]
      generalize lookupLogicalShape envS xId = luX; cases luX with
      | none => exact opt_none_elim
      | some pX =>
        rcases pX with ⟨inLog, inDims⟩; dsimp -zeta only
        generalize lookupCoreConst cEnv wId = luW; generalize extractConvAct? act = ea
        cases luW with
        | none => exact opt_none_elim
        | some wEnt =>
          rcases wEnt with ⟨wShape, wWords⟩
          cases ea with
          | none => exact opt_none_elim
          | some actDesc =>
            dsimp -zeta only; refine opt_if_none fun _ => ?_
            generalize checkCorePhaseConvGeom? inDims outD kh kw sh sw pads groups hx vy = cg
            cases cg with
            | none => exact opt_none_elim
            | some geom =>
              rcases geom with ⟨pt, pl, isDw⟩; dsimp -zeta only
              refine opt_if_none fun _ => ?_
              generalize lookupCoreConst cEnv bId0 = luB; cases luB with
              | none => exact opt_none_elim
              | some bEnt =>
                rcases bEnt with ⟨bShape, bWords⟩; dsimp -zeta only
                refine opt_if_none fun _ => opt_if_some_none fun _ =>
                  opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)

private theorem extractCoreDagNode_pe_reduce
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId}
    {rop : ReduceOp} {axes : Array Nat} {keepDims : Bool} {eps : UInt16}
    {cNodes1 : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g)
    (hAgree : (∀ u ∈ inputs.toList, envOF u = envCF u) → envOF outId = envCF outId) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .reduce rop axes keepDims eps,
        inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine peel_fp16_outDims fun outD => opt_if_none fun _ => ?_
  generalize hIL : inputs.toList = ins
  rcases ins with _ | ⟨inId, _ | _⟩ <;> dsimp -zeta only
  · exact opt_none_elim
  · have hInIdLe : inId ≤ maxGraphValueId g := hInLe inId (by rw [hIL]; exact List.mem_cons_self)
    have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g := hAliasB inId hInIdLe
    have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
      fun hIE => hAgree (fun u hu => by rw [hIL, List.mem_singleton] at hu; subst hu; exact hIE)
    generalize lookupLogicalShape envS inId = lu; cases lu with
    | none => exact opt_none_elim
    | some pIn =>
      rcases pIn with ⟨inLog, inDims⟩; dsimp -zeta only
      generalize parseCoreReduceAxesLogical? inLog.length axes = pa; cases pa with
      | none => exact opt_none_elim
      | some ax =>
        rcases ax with ⟨rc, rh, rw_⟩; dsimp -zeta only
        refine opt_if_none fun _ => opt_if_none fun _ => opt_ite_branch ?_ ?_
        · exact fun _ => opt_if_some_none fun _ =>
            opt_stepInv_eq (coreStepInv_singleGraph hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInIdLe rfl rfl hStepAgree)
        · refine fun _ => opt_if_some_none fun _ => opt_ite_branch ?_ ?_
          · intro _
            cases rop with
            | max | min | sum =>
              dsimp -zeta only
              exact opt_if_prop_some_none fun _ =>
                opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)
            | mean =>
              dsimp -zeta only
              intro h5
              by_cases hC16 : inDims.c ≤ 16384
              · rw [ite_eq_then hC16] at h5
                exact opt_if_prop_some_none (fun _ =>
                  opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)) h5
              · rw [ite_eq_else hC16] at h5; cases h5
            | _ => exact opt_none_elim
          · refine fun _ => opt_if_prop_some_none fun _ => ?_
            cases rop with
            | rsqrtMeanSquare | rsqrtSumSquare =>
              dsimp -zeta only; refine opt_if_none fun _ => ?_
              generalize extractNeActOp? (.lut (.rsqrt 0.0)) = ea; cases ea with
              | none => exact opt_none_elim
              | some _ =>
                dsimp -zeta only; refine opt_ite_branch ?_ ?_
                · exact fun _ => opt_stepInv_eq (coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
                    hRLe hOutLe rfl rfl (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl))
                    (Or.inr (by rintro (h | h) <;> cases h)))
                · exact fun _ => opt_stepInv_eq (coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
                    hRLe hOutLe rfl rfl
                    (.step _ _ _ _ rfl rfl (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl)))
                    (Or.inr (by rintro (h | h) <;> cases h)))
            | sumSquare =>
              exact opt_stepInv_eq (coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
                hRLe hOutLe rfl rfl (.last _ _ rfl rfl) (Or.inr (by rintro (h | h) <;> cases h)))
            | l2 =>
              dsimp -zeta only; generalize extractNeActOp? (.lut .sqrt) = ea; cases ea with
              | none => exact opt_none_elim
              | some _ =>
                exact opt_stepInv_eq (coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
                  hRLe hOutLe rfl rfl (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl))
                  (Or.inr (by rintro (h | h) <;> cases h)))
            | invSum =>
              dsimp -zeta only; generalize extractNeActOp? (.lut .inverse) = ea; cases ea with
              | none => exact opt_none_elim
              | some _ =>
                exact opt_stepInv_eq (coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
                  hRLe hOutLe rfl rfl (.last _ _ rfl rfl) (Or.inl (by rintro (h | h) <;> cases h)))
            | _ => exact opt_none_elim
  · exact opt_none_elim

private theorem extractCoreDagNode_pe_concat
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId} {axis : Nat}
    {cNodes1 : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .concat axis, inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine peel_fp16_outDims fun outD => ?_
  by_cases hLt2 : inputs.size < 2
  · rw [ite_eq_then hLt2]; exact opt_none_elim
  rw [ite_eq_else hLt2]
  generalize hRes : resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid inputs.toList = rc
  cases rc with
  | none => exact opt_none_elim
  | some rC =>
    rcases rC with ⟨rIns, inPairs, mat1, nid1⟩; dsimp -zeta only; intro h1
    obtain ⟨hLe1, hMA1, hGe1, hRInsLt, hRInsAll⟩ :=
      resolveCoreConcatInputs_pe_props hAliasB hRes hInLe hNidGt hMatAbove
    split at h1
    · refine opt_if_none (fun _ => opt_ite_branch
        (fun _ => opt_if_some_none fun _ =>
          opt_stepInv_eq (coreStepInv_concatSingle hNidGt hOutLe hAliasB hAliasEq hConstEq hLe1 hMA1 hGe1 hRInsLt hRInsAll rfl rfl id id))
        (fun _ => opt_if_some_none fun _ => opt_if_some_none fun _ =>
          opt_stepInv_eq (coreStepInv_concatSingle hNidGt hOutLe hAliasB hAliasEq hConstEq hLe1 hMA1 hGe1 hRInsLt hRInsAll rfl rfl id id))) h1
    · refine opt_ite_branch
        (fun _ => opt_stepInv_eq (coreStepInv_concatSingle hNidGt hOutLe hAliasB hAliasEq hConstEq hLe1 hMA1 hGe1 hRInsLt hRInsAll rfl rfl id id))
        (fun _ => opt_if_some_none fun _ =>
          opt_stepInv_eq (coreStepInv_concatSingle hNidGt hOutLe hAliasB hAliasEq hConstEq hLe1 hMA1 hGe1 hRInsLt hRInsAll rfl rfl id id)) h1
    · exact opt_if_some_none (fun _ =>
        opt_stepInv_eq (coreStepInv_concatSingle hNidGt hOutLe hAliasB hAliasEq hConstEq hLe1 hMA1 hGe1 hRInsLt hRInsAll rfl rfl id id)) h1
    · cases h1

private theorem extractCoreDagNode_pe_transpose
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {inputs : Array ValueId} {perm : Array Nat}
    {cNodes1 : List DagAneNode}
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g)
    (hAgree : (∀ u ∈ inputs.toList, envOF u = envCF u) → envOF outId = envCF outId) :
    extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := .transpose perm, inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid') →
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  dsimp -zeta only [extractCoreDagNode]
  refine peel_fp16_outDims fun outD => ?_
  generalize hIL : inputs.toList = ins
  rcases ins with _ | ⟨inId, _ | _⟩ <;> dsimp -zeta only
  · exact opt_none_elim
  · have hInIdLe : inId ≤ maxGraphValueId g := hInLe inId (by rw [hIL]; exact List.mem_cons_self)
    have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g := hAliasB inId hInIdLe
    have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
      fun hIE => hAgree (fun u hu => by rw [hIL, List.mem_singleton] at hu; subst hu; exact hIE)
    generalize lookupLogicalShape envS inId = lu; cases lu with
    | none => exact opt_none_elim
    | some pIn =>
      rcases pIn with ⟨inLog, inDims⟩; dsimp -zeta only; intro h2
      split at h2
      · exact opt_if_some_none (fun _ =>
          opt_stepInv_eq (coreStepInv_aliasOk hMatAbove hAliasB hAliasEq hConstEq hInIdLe hStepAgree)) h2
      · refine opt_ite_branch
          (fun _ => opt_stepInv_eq (coreStepInv_aliasOk hMatAbove hAliasB hAliasEq hConstEq hInIdLe hStepAgree))
          (fun _ => opt_if_some_none fun _ => opt_ite_branch
            (fun _ => opt_if_some_none fun _ =>
              opt_stepInv_eq (coreStepInv_singleGraph hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInIdLe rfl rfl hStepAgree))
            (fun _ => opt_if_some_none fun _ h6 => by
              refine opt_stepInv_eq ?_ h6
              exact coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
                hRLe hOutLe rfl rfl (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl))
                (Or.inr (fun h => h.elim (fun h1 => by cases h1) (fun h2 => absurd h2.1 (by decide)))))) h2
      · exact opt_if_some_none (fun _ => opt_ite_branch
          (fun _ => opt_stepInv_eq (coreStepInv_aliasOk hMatAbove hAliasB hAliasEq hConstEq hInIdLe hStepAgree))
          (fun _ => opt_stepInv_eq (coreStepInv_singleGraph hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInIdLe rfl rfl hStepAgree))) h2
      · cases h2
  · exact opt_none_elim

private theorem extractCoreDagNode_pe_node
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {outTy : TensorType} {ndName : String} {op : CoreOp} {inputs : Array ValueId}
    {cNodes1 : List DagAneNode}
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      { name := ndName, op := op, inputs := inputs, outputs := #[(outId, outTy)] } =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hNidGt : maxGraphValueId g < nid) (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv) (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hInLe : ∀ u ∈ inputs.toList, u ≤ maxGraphValueId g)
    (hAgree : (∀ a, op ≠ .lut a) →
      (∀ u ∈ inputs.toList, envOF u = envCF u) → envOF outId = envCF outId) :
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  cases op with
  | const payload =>
    exact extractCoreDagNode_pe_const hMatAbove hAliasB hAliasEq hConstEq
      (fun hNil => hAgree (fun _ h => by cases h) (fun u hu => by rw [hNil] at hu; cases hu)) hExt
  | dequantize fmt =>
    revert hExt; dsimp -zeta only [extractCoreDagNode]
    refine opt_if_none fun _ => opt_if_none fun _ => ?_
    generalize inputs.toList = ins
    rcases ins with _ | ⟨qId, _ | _⟩ <;> dsimp -zeta only
    · exact opt_none_elim
    · generalize lookupCoreQuant mat.qEnv qId = lq; cases lq with
      | none => exact opt_none_elim
      | some qEnt =>
        rcases qEnt with ⟨isD, qSh, qW⟩
        cases isD with
        | true => exact opt_none_elim
        | false =>
          dsimp -zeta only
          exact opt_if_some_none fun _ => opt_stepInv_eq (coreStepInv_qEnvOnly hMatAbove hAliasB hAliasEq hConstEq)
    · exact opt_none_elim
  | elemUnary uop =>
    exact extractCoreDagNode_pe_elemUnary hNidGt hMatAbove hAliasB hAliasEq hConstEq
      hOutLe hInLe (hAgree (fun _ h => by cases h)) hExt
  | elemBinary bop =>
    exact extractCoreDagNode_pe_elemBinary hNidGt hMatAbove hAliasB hAliasEq hConstEq
      hOutLe hInLe (hAgree (fun _ h => by cases h)) hExt
  | lut actSpec =>
    revert hExt; dsimp -zeta only [extractCoreDagNode]
    refine peel_fp16_outDims fun outD => ?_
    generalize hIL : inputs.toList = ins
    rcases ins with _ | ⟨inId, _ | _⟩ <;> dsimp -zeta only
    · exact opt_none_elim
    · have hRLe := hAliasB inId (hInLe inId (by rw [hIL]; exact List.mem_cons_self))
      generalize lookupLogicalShape envS inId = lu; generalize extractNeActOp? actSpec = ea
      cases lu with
      | none => exact opt_none_elim
      | some pIn =>
        rcases pIn with ⟨inLog, inDims⟩
        cases ea with
        | none => exact opt_none_elim
        | some _ =>
          dsimp -zeta only
          exact opt_if_none fun _ =>
            opt_stepInv_eq (coreStepInv_nonPeList_singleIn hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hRLe rfl rfl id id)
    · exact opt_none_elim
  | conv kh kw sh sw pads groups hasBias act =>
    exact extractCoreDagNode_pe_conv hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInLe hExt
  | phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act =>
    exact extractCoreDagNode_pe_phaseConv hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInLe hExt
  | pool kind kh kw sh sw pad excl =>
    revert hExt; dsimp -zeta only [extractCoreDagNode]
    refine peel_fp16_outDims fun outD => opt_if_none fun _ => ?_
    generalize hIL : inputs.toList = ins
    rcases ins with _ | ⟨inId, _ | _⟩ <;> dsimp -zeta only
    · exact opt_none_elim
    · have hInIdLe := hInLe inId (by rw [hIL]; exact List.mem_cons_self)
      have hStep := fun hIE => hAgree (fun _ h => by cases h)
        (fun u hu => by rw [hIL, List.mem_singleton] at hu; subst hu; exact hIE)
      generalize lookupLogicalShape envS inId = lu; cases lu with
      | none => exact opt_none_elim
      | some pIn =>
        rcases pIn with ⟨inLog, inDims⟩; dsimp -zeta only
        refine opt_if_none fun _ => ?_
        dsimp only
        generalize resolvePoolBackend { target := .h16, op := kind, dims := inDims, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } = rp
        cases rp with
        | error _ => exact opt_none_elim
        | ok bkPair =>
          rcases bkPair with ⟨bk, gh, gw⟩; dsimp -zeta only
          refine opt_if_some_none fun _ => ?_
          cases bk with
          | pePool | nePool | peReduceGlobal =>
            exact opt_if_some_none fun _ =>
              opt_stepInv_eq (coreStepInv_singleGraph hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInIdLe rfl rfl hStep)
    · exact opt_none_elim
  | reduce rop axes keepDims eps =>
    exact extractCoreDagNode_pe_reduce hNidGt hMatAbove hAliasB hAliasEq hConstEq
      hOutLe hInLe (hAgree (fun _ h => by cases h)) hExt
  | slice beg en st =>
    revert hExt; dsimp -zeta only [extractCoreDagNode]
    refine peel_fp16_outDims fun outD => ?_
    generalize hIL : inputs.toList = ins
    rcases ins with _ | ⟨inId, _ | _⟩ <;> dsimp -zeta only
    · exact opt_none_elim
    · have hInIdLe := hInLe inId (by rw [hIL]; exact List.mem_cons_self)
      have hStep := fun hIE => hAgree (fun _ h => by cases h)
        (fun u hu => by rw [hIL, List.mem_singleton] at hu; subst hu; exact hIE)
      generalize lookupLogicalShape envS inId = lu; cases lu with
      | none => exact opt_none_elim
      | some pIn =>
        rcases pIn with ⟨inLog, inDims⟩; dsimp -zeta only
        exact slice_match_elim
          (fun hN hA hC hM hI => by
            subst hN; subst hA; subst hC; subst hM; subst hI
            exact coreStepInv_aliasOk hMatAbove hAliasB hAliasEq hConstEq hInIdLe hStep)
          (fun cNd hN hInIds hOutC hA hC hM hI => by
            subst hN; subst hA; subst hC; subst hM; subst hI
            exact coreStepInv_singleGraph hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInIdLe hInIds hOutC hStep)
          inLog outTy.shape.toList beg.toList en.toList st.toList
    · exact opt_none_elim
  | concat axis =>
    exact extractCoreDagNode_pe_concat hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInLe hExt
  | reshape targetShape =>
    revert hExt; dsimp -zeta only [extractCoreDagNode]
    refine peel_fp16_outDims fun outD => ?_
    generalize hIL : inputs.toList = ins
    rcases ins with _ | ⟨inId, _ | _⟩ <;> dsimp -zeta only
    · exact opt_none_elim
    · have hInIdLe := hInLe inId (by rw [hIL]; exact List.mem_cons_self)
      have hStep := fun hIE => hAgree (fun _ h => by cases h)
        (fun u hu => by rw [hIL, List.mem_singleton] at hu; subst hu; exact hIE)
      generalize lookupLogicalShape envS inId = lu; cases lu with
      | none => exact opt_none_elim
      | some pIn =>
        rcases pIn with ⟨inLog, inDims⟩; dsimp -zeta only
        exact opt_if_some_none fun _ => opt_ite_branch
          (fun _ => opt_stepInv_eq (coreStepInv_aliasOk hMatAbove hAliasB hAliasEq hConstEq hInIdLe hStep))
          (fun _ => opt_stepInv_eq (coreStepInv_singleGraph hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInIdLe rfl rfl hStep))
    · exact opt_none_elim
  | transpose perm =>
    exact extractCoreDagNode_pe_transpose hNidGt hMatAbove hAliasB hAliasEq hConstEq
      hOutLe hInLe (hAgree (fun _ h => by cases h)) hExt
  | matmul trA trB scaleBits =>
    revert hExt; dsimp -zeta only [extractCoreDagNode]
    refine peel_fp16_outDims fun outD => ?_
    generalize hIL : inputs.toList = ins
    rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> dsimp -zeta only
    · exact opt_none_elim
    · exact opt_none_elim
    · have hRALe := hAliasB aId (hInLe aId (by rw [hIL]; simp))
      have hRBLe := hAliasB bId (hInLe bId (by rw [hIL]; simp))
      generalize lookupLogicalShape envS aId = luA; generalize lookupLogicalShape envS bId = luB
      cases luA with
      | none => exact opt_none_elim
      | some pA =>
        rcases pA with ⟨aLog, aDims⟩
        cases luB with
        | none => exact opt_none_elim
        | some pB =>
          rcases pB with ⟨bLog, bDims⟩; dsimp -zeta only
          generalize parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outD = pm
          cases pm with
          | none => exact opt_none_elim
          | some mmSpec =>
            rcases mmSpec with ⟨is4D, heads, m, k', n⟩; dsimp -zeta only
            obtain ⟨hLe, hLt, hIn, hPe⟩ := buildCoreMatmulDagNodes_props g (resolveAlias aEnv aId)
              (resolveAlias aEnv bId) outId aDims bDims outD is4D trA trB heads m k' n
              scaleBits nid hRALe hRBLe hOutLe hNidGt
            refine opt_stepInv_eq ⟨hLe, matStateAbove_mono hMatAbove hLe, matOnlyAddsGe_refl nid mat,
              hAliasB, hAliasEq, hConstEq, hLt, ?_, ?_⟩
            · intro cNd hc u hu
              rcases hIn cNd hc u hu with hL | hG
              · exact Or.inl hL
              · exact Or.inr (Or.inr (Or.inr hG))
            · intro cNd hc hP
              obtain ⟨u, hu, hUGt, hUGe, hULt⟩ := hPe cNd hc hP
              exact Or.inr (Or.inl ⟨u, hu, hUGt, hULt, fun inp hinp =>
                Nat.ne_of_lt (Nat.lt_of_lt_of_le (hMatAbove.1 inp hinp).2 hUGe)⟩)
    · exact opt_none_elim

private theorem extractCoreDagNode_pe_invariants
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {envInit envOF envCF : Env CoreQuantScalar}
    (hEvalO : evalNodes onnxCoreQuantSem envInit g.nodes.toList = some envOF)
    (hEvalC : evalNodes coreFp16QuantSem envInit g.nodes.toList = some envCF)
    {k : Nat} (hk : k < g.nodes.size)
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' : ValueId}
    {cNodes1 : List DagAneNode}
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid g.nodes[k] =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv)
    (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF) :
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  have hNdMem : g.nodes[k] ∈ g.nodes.toList := by
    rw [← Array.getElem_toList hk]; exact List.getElem_mem _
  cases hOutList : g.nodes[k].outputs.toList with
  | nil => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
  | cons o restO =>
    cases restO with
    | cons _ _ => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
    | nil =>
      rcases o with ⟨outId, outTy⟩
      have hOutArr : g.nodes[k].outputs = #[(outId, outTy)] :=
        array_eq_singleton_of_toList hOutList
      have hOutLe : outId ≤ maxGraphValueId g :=
        node_out_le_maxGraphValueId hNdMem (by simp [hOutList])
      have hInLe : ∀ u ∈ g.nodes[k].inputs.toList, u ≤ maxGraphValueId g :=
        fun u hu => node_in_le_maxGraphValueId hNdMem hu
      have hAgree : (∀ a, g.nodes[k].op ≠ .lut a) →
          (∀ u ∈ g.nodes[k].inputs.toList, envOF u = envCF u) → envOF outId = envCF outId :=
        fun hNL hIE => evalNodes_agree_at_node hwf hEvalO hEvalC hk hOutList hNL hIE
      cases hNd : g.nodes[k] with
      | mk ndName op inputs outputs =>
        rw [hNd] at hOutArr; dsimp only at hOutArr; subst hOutArr
        rw [hNd] at hExt hInLe hAgree
        exact extractCoreDagNode_pe_node hExt hNidGt hMatAbove hAliasB hAliasEq hConstEq hOutLe hInLe hAgree

theorem extractCoreDagNodes_pe_invariants
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {envInit envOF envCF : Env CoreQuantScalar}
    (hEvalO : evalNodes onnxCoreQuantSem envInit g.nodes.toList = some envOF)
    (hEvalC : evalNodes coreFp16QuantSem envInit g.nodes.toList = some envCF)
    {allowLogical : Bool} {k : Nat} {envS envSF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {nid nidF : ValueId}
    {cNodes : List DagAneNode}
    (hExt : extractCoreDagNodes allowLogical envS cEnv aEnv mat nid (g.nodes.toList.drop k) =
      some (cNodes, envSF, cEnvF, aEnvF, matF, nidF))
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat)
    (hAliasB : AliasBound g aEnv)
    (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF) :
    nid ≤ nidF ∧
    MatStateAbove g nidF matF ∧
    MatOnlyAddsGe nid mat matF ∧
    AliasBound g aEnvF ∧
    AliasImpliesEq aEnvF envOF envCF ∧
    NodesIdsLt nidF cNodes ∧
    InIdsAllowed g nid mat cNodes ∧
    ∀ cNd ∈ cNodes,
      (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
        (cNd.outId ≤ maxGraphValueId g ∧
          ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g → envOF u = envCF u) →
            envOF cNd.outId = envCF cNd.outId)) ∨
        (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u ∧ u ∉ matF.staticInputs.map (·.id)) ∨
        (nid ≤ cNd.outId ∧ cNd.outId < nidF ∧
          ∀ cNd2 ∈ cNodes, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
            cNd.outId ∉ dagNodeInIds cNd2) := by
  have hAux : ∀ (n : Nat) (k : Nat) (envS : CoreShapeEnv) (cEnv : CoreConstEnv)
      (aEnv : CoreAliasEnv) (mat : CoreMatState) (nid : ValueId) (cNodes : List DagAneNode),
      g.nodes.size - k = n →
      extractCoreDagNodes allowLogical envS cEnv aEnv mat nid (g.nodes.toList.drop k) =
        some (cNodes, envSF, cEnvF, aEnvF, matF, nidF) →
      maxGraphValueId g < nid →
      MatStateAbove g nid mat →
      AliasBound g aEnv →
      AliasImpliesEq aEnv envOF envCF →
      ConstEqFinal cEnv envOF envCF →
      nid ≤ nidF ∧
      MatStateAbove g nidF matF ∧
      MatOnlyAddsGe nid mat matF ∧
      AliasBound g aEnvF ∧
      AliasImpliesEq aEnvF envOF envCF ∧
      NodesIdsLt nidF cNodes ∧
      InIdsAllowed g nid mat cNodes ∧
      ∀ cNd ∈ cNodes,
        (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
          (cNd.outId ≤ maxGraphValueId g ∧
            ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g → envOF u = envCF u) →
              envOF cNd.outId = envCF cNd.outId)) ∨
          (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u ∧ u ∉ matF.staticInputs.map (·.id)) ∨
          (nid ≤ cNd.outId ∧ cNd.outId < nidF ∧
            ∀ cNd2 ∈ cNodes, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
              cNd.outId ∉ dagNodeInIds cNd2) := by
    intro n
    induction n with
    | zero =>
      intro k envS cEnv aEnv mat nid cNodes hDiff hE _ hMA hAB hAE _
      have hGe : g.nodes.toList.length ≤ k := by rw [Array.length_toList]; omega
      rw [List.drop_eq_nil_of_le hGe] at hE
      unfold extractCoreDagNodes at hE; cases hE
      exact ⟨Nat.le_refl _, hMA, matOnlyAddsGe_refl _ _, hAB, hAE, (fun _ hc => by cases hc),
        (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
    | succ m ih =>
      intro k envS cEnv aEnv mat nid cNodes hDiff hE hNG hMA hAB hAE hCE
      have hk : k < g.nodes.size := by omega
      have hkL : k < g.nodes.toList.length := by rw [Array.length_toList]; exact hk
      have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
        rw [← Array.getElem_toList hk]; exact List.drop_eq_getElem_cons hkL
      rw [hDrop] at hE
      unfold extractCoreDagNodes at hE
      revert hE
      generalize h1 : extractCoreDagNode allowLogical envS cEnv aEnv mat nid g.nodes[k] = r1?
      cases r1? with
      | none => dsimp only; intro h; cases h
      | some r1 =>
        rcases r1 with ⟨cN1, envS1, cEnv1, aEnv1, mat1, nid1⟩; dsimp only
        generalize h2 : extractCoreDagNodes allowLogical envS1 cEnv1 aEnv1 mat1 nid1 (g.nodes.toList.drop (k + 1)) = r2?
        cases r2? with
        | none => dsimp only; intro h; cases h
        | some r2 =>
          rcases r2 with ⟨cNR, envS2, cEnv2, aEnv2, mat2, nid2⟩
          dsimp only; intro hE; cases hE
          obtain ⟨hLe1, hMA1, hMatGe1, hAB1, hAE1, hCE1, hLt1, hIn1, hLoc1⟩ :=
            extractCoreDagNode_pe_invariants hwf hEvalO hEvalC hk h1 hNG hMA hAB hAE hCE
          obtain ⟨hLeR, hMAF, hMatGeR, hABF, hAEF, hLtR, hInR, hLocR⟩ :=
            ih (k + 1) envS1 cEnv1 aEnv1 mat1 nid1 cNR (by omega) h2
              (Nat.lt_of_lt_of_le hNG hLe1) hMA1 hAB1 hAE1 hCE1
          refine ⟨Nat.le_trans hLe1 hLeR, hMAF, matOnlyAddsGe_trans hLe1 hMatGe1 hMatGeR, hABF, hAEF, ?_, ?_, ?_⟩
          · intro cNd hc
            rcases List.mem_append.mp hc with hc1 | hcR
            · exact nodesIdsLt_mono hLt1 hLeR cNd hc1
            · exact hLtR cNd hcR
          · intro cNd hc u hu
            rcases List.mem_append.mp hc with hc1 | hcR
            · exact hIn1 cNd hc1 u hu
            · rcases hInR cNd hcR u hu with hU1 | ⟨inp, hU2, rfl⟩ | ⟨cId, d, hU3⟩ | hU4
              · exact Or.inl hU1
              · rcases hMatGe1.1 inp hU2 with hOld | hGe
                · exact Or.inr (Or.inl ⟨inp, hOld, rfl⟩)
                · exact Or.inr (Or.inr (Or.inr hGe))
              · rcases hMatGe1.2 (cId, d, u) hU3 with hOld | hGe
                · exact Or.inr (Or.inr (Or.inl ⟨cId, d, hOld⟩))
                · exact Or.inr (Or.inr (Or.inr hGe))
              · exact Or.inr (Or.inr (Or.inr (Nat.le_trans hLe1 hU4)))
          · intro cNd hc hPe
            rcases List.mem_append.mp hc with hc1 | hcR
            · rcases hLoc1 cNd hc1 hPe with h1' | ⟨u, hu, hUGt, hULt, hUNot1⟩ | ⟨hGe, hLt, hMatEq, hNotIn1⟩
              · exact Or.inl h1'
              · refine Or.inr (Or.inl ⟨u, hu, hUGt, fun hMemF => ?_⟩)
                obtain ⟨inp, hinpF, hEq⟩ := List.mem_map.mp hMemF
                rcases hMatGeR.1 inp hinpF with hIn1' | hGe1'
                · exact hUNot1 inp hIn1' hEq
                · (try dsimp only [ValueId] at *; omega)
              · refine Or.inr (Or.inr ⟨hGe, Nat.lt_of_lt_of_le hLt hLeR, fun cNd2 hc2 hPe2 => ?_⟩)
                rcases List.mem_append.mp hc2 with hc21 | hc2R
                · exact hNotIn1 cNd2 hc21 hPe2
                · intro hMem
                  rcases hInR cNd2 hc2R cNd.outId hMem with hU1 | ⟨inp, hU2, hEq⟩ | ⟨cId, d, hU3⟩ | hU4
                  · (try dsimp only [ValueId] at *; omega)
                  · rw [hMatEq] at hU2; have := (hMA.1 inp hU2).2; (try dsimp only [ValueId] at *; omega)
                  · rw [hMatEq] at hU3; have := (hMA.2 _ hU3).2; (try dsimp only [ValueId] at *; omega)
                  · (try dsimp only [ValueId] at *; omega)
            · rcases hLocR cNd hcR hPe with h1' | h2' | ⟨hGe, hLt, hNotInR⟩
              · exact Or.inl h1'
              · exact Or.inr (Or.inl h2')
              · refine Or.inr (Or.inr ⟨Nat.le_trans hLe1 hGe, hLt, fun cNd2 hc2 hPe2 => ?_⟩)
                rcases List.mem_append.mp hc2 with hc21 | hc2R
                · intro hMem; have := (hLt1 cNd2 hc21).1 cNd.outId hMem; (try dsimp only [ValueId] at *; omega)
                · exact hNotInR cNd2 hc2R hPe2
  exact hAux (g.nodes.size - k) k envS cEnv aEnv mat nid cNodes rfl hExt hNidGt hMatAbove hAliasB hAliasEq hConstEq

end Vane.Proofs.E2E
