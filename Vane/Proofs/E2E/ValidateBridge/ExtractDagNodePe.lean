module

import Vane.Proofs.E2E.ValidateBridge.SameShapeEvalSteps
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
      have hOutLe : outId ≤ maxGraphValueId g :=
        node_out_le_maxGraphValueId hNdMem (by simp [hOutList])
      have hInLe : ∀ u ∈ g.nodes[k].inputs.toList, u ≤ maxGraphValueId g :=
        fun u hu => node_in_le_maxGraphValueId hNdMem hu
      have hAgreeNd : (∀ a, g.nodes[k].op ≠ .lut a) →
          (∀ u ∈ g.nodes[k].inputs.toList, envOF u = envCF u) →
          envOF outId = envCF outId :=
        fun hNL hIE => evalNodes_agree_at_node hwf hEvalO hEvalC hk hOutList hNL hIE
      have hNoOp : cNodes1 = [] → aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro hN hA hC hM hI; subst hN; subst hA; subst hC; subst hM; subst hI
        exact ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq,
          (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
      have hSingleGraph : ∀ (inId : ValueId) (cNd : DagAneNode),
          inId ∈ g.nodes[k].inputs.toList →
          cNodes1 = [cNd] →
          dagNodeInIds cNd = [resolveAlias aEnv inId] →
          cNd.outId = outId →
          (envOF inId = envCF inId → envOF outId = envCF outId) →
          aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro inId cNd hInM hN hInIds hOutC hStep hA hC hM hI
        have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g := hAliasB inId (hInLe inId hInM)
        subst hN; subst hA; subst hC; subst hM; subst hI
        refine ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact ⟨fun u hu => by rw [hInIds] at hu; simp only [List.mem_singleton] at hu; subst hu; exact Nat.lt_of_le_of_lt hRLe hNidGt,
            by rw [hOutC]; exact Nat.lt_of_le_of_lt hOutLe hNidGt⟩
        · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx
          rw [hInIds] at hu; simp only [List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
        · intro x hx _; simp only [List.mem_singleton] at hx; subst hx
          rw [hOutC, hInIds]
          exact Or.inl ⟨hOutLe, fun hIn => hStep (hAliasEq inId (hIn _ List.mem_cons_self hRLe))⟩
      have hNonPeList : ∀ (cNd : DagAneNode),
          cNodes1 = [cNd] →
          (∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g) →
          cNd.outId = outId →
          ¬IsPurePeDagNode cNd → ¬IsIdentityViewDagNode cNd →
          aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro cNd hN hInAll hOutC hNP1 hNP2 hA hC hM hI
        subst hN; subst hA; subst hC; subst hM; subst hI
        refine ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact ⟨fun u hu => Nat.lt_of_le_of_lt (hInAll u hu) hNidGt, by rw [hOutC]; exact Nat.lt_of_le_of_lt hOutLe hNidGt⟩
        · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx; exact Or.inl (hInAll u hu)
        · intro x hx hPe; simp only [List.mem_singleton] at hx; subst hx
          rcases hPe with h1 | h2; exact absurd h1 hNP1; exact absurd h2 hNP2
      have hAliasOk : ∀ (inId : ValueId),
          inId ∈ g.nodes[k].inputs.toList →
          (envOF inId = envCF inId → envOF outId = envCF outId) →
          cNodes1 = [] → aEnv' = (outId, resolveAlias aEnv inId) :: aEnv →
          cEnv' = cEnv → mat' = mat → nid' = nid →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro inId hInM hStep hN hA hC hM hI
        have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g := hAliasB inId (hInLe inId hInM)
        subst hN; subst hA; subst hC; subst hM; subst hI
        exact ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, aliasBound_cons hAliasB hRLe,
          aliasImpliesEq_cons hAliasEq (fun hR => hStep (hAliasEq inId hR)), hConstEq,
          (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
      have hFreshChain : ∀ {rIn : ValueId} {n0 n1 : DagAneNode} {rest : List DagAneNode},
          rIn ≤ maxGraphValueId g →
          cNodes1 = n0 :: n1 :: rest → aEnv' = aEnv → cEnv' = cEnv → mat' = mat →
          dagNodeInIds n0 = [rIn] → n0.outId = nid →
          FreshUnaryTail outId nid nid' (n1 :: rest) →
          (¬(IsPurePeDagNode n0 ∨ IsIdentityViewDagNode n0) ∨
           ¬(IsPurePeDagNode n1 ∨ IsIdentityViewDagNode n1)) →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro rIn n0 n1 rest hRLe hN hA hC hM h0In h0Out hT hNB
        subst hN; subst hA; subst hC; subst hM
        exact coreStepInv_unary_fresh_chain hNidGt hMatAbove hAliasB hAliasEq hConstEq
          hRLe hOutLe h0In h0Out hT hNB
      cases hOp : g.nodes[k].op with
      | const payload =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        cases payload with
        | quant q =>
          dsimp only at hExt
          split at hExt; · cases hExt
          split at hExt
          · split at hExt
            · cases hExt
              exact ⟨Nat.le_refl _, ⟨hMatAbove.1, hMatAbove.2⟩,
                ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩,
                hAliasB, hAliasEq, hConstEq,
                (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
            · cases hExt
          · cases hExt
        | fp16 _ | f32 _ =>
          dsimp only at hExt
          split at hExt
          · cases hExt
          · rename_i hNotBad
            have hInE : g.nodes[k].inputs.isEmpty = true := by
              cases hE : g.nodes[k].inputs.isEmpty with
              | true => rfl
              | false =>
                exfalso; apply hNotBad
                simp [hE]
            have hInNil : g.nodes[k].inputs.toList = [] := by
              have hSz : g.nodes[k].inputs.size = 0 := by
                simpa [Array.isEmpty_iff] using hInE
              exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact hSz)
            split at hExt
            · cases hExt
              have hOutEq : envOF outId = envCF outId :=
                hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by rw [hInNil] at hu; cases hu)
              exact ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq,
                constEqFinal_cons hConstEq hOutEq,
                (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
            · cases hExt
      | dequantize fmt =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        split at hExt
        · split at hExt
          · split at hExt
            · cases hExt
              exact ⟨Nat.le_refl _, ⟨hMatAbove.1, hMatAbove.2⟩,
                ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩, hAliasB, hAliasEq, hConstEq,
                (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
            · cases hExt
          · cases hExt
        · cases hExt
      | elemUnary uop =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        obtain ⟨outD, inId, inLog, inDims, hIL, _, hExt⟩ := unary_extract_elim hExt
        split at hExt; · cases hExt
        cases hC : coreUnaryToDagOp? uop with
        | some dagOp =>
          rw [hC] at hExt; cases hExt
          exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl
            (fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
              (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE))
            rfl rfl rfl rfl
        | none =>
          rw [hC] at hExt; dsimp only at hExt
          have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
            hAliasB inId (hInLe inId (by rw [hIL]; simp))
          cases uop with
          | log =>
            dsimp only at hExt
            split at hExt
            · cases hExt
              exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl (.last _ _ rfl rfl)
                (Or.inl (by rintro (h | h) <;> cases h))
            · cases hExt
          | softplus =>
            dsimp only at hExt
            split at hExt
            · cases hExt
              exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl
                (.step _ _ _ _ rfl rfl (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl)))
                (Or.inl (by rintro (h | h) <;> cases h))
            · cases hExt
          | _ => dsimp only at hExt; cases hExt
      | elemBinary bop =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        obtain ⟨outD, xId, zId, hIL, hExt⟩ := binary_extract_elim hExt
        have hXLe : xId ≤ maxGraphValueId g := hInLe xId (by rw [hIL]; simp)
        have hZLe : zId ≤ maxGraphValueId g := hInLe zId (by rw [hIL]; simp)
        have hRXLe : resolveAlias aEnv xId ≤ maxGraphValueId g := hAliasB xId hXLe
        have hRZLe : resolveAlias aEnv zId ≤ maxGraphValueId g := hAliasB zId hZLe
        cases hXS : lookupLogicalShape envS xId with
                | some pX =>
                  cases hZS : lookupLogicalShape envS zId with
                  | some pZ =>
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    split at hExt; · cases hExt
                    cases hB : coreBinaryToPeBinOp? bop with
                    | some peBin =>
                      rw [hB] at hExt; cases hExt
                      refine ⟨Nat.le_refl _, hMatAbove, matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
                        refine ⟨fun u hu => ?_, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                        simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
                      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
                        simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl | rfl; exact Or.inl hRXLe; exact Or.inl hRZLe
                      · intro cNd hc _; simp only [List.mem_singleton] at hc; subst hc
                        refine Or.inl ⟨hOutLe, fun hIn => ?_⟩
                        have hXE := hAliasEq xId (hIn _ List.mem_cons_self hRXLe)
                        have hZE := hAliasEq zId (hIn _ (List.mem_cons_of_mem _ List.mem_cons_self) hRZLe)
                        exact hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by
                          rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with rfl | rfl; exact hXE; exact hZE)
                    | none =>
                      rw [hB] at hExt; dsimp only at hExt
                      split at hExt
                      · cases hExt
                      · cases hExt
                        refine ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _),
                          matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                        · intro cNd hc
                          rcases List.mem_cons.mp hc with rfl | hc'
                          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                              Nat.lt_succ_self _⟩
                          · simp only [List.mem_singleton] at hc'; subst hc'
                            refine ⟨fun u hu => ?_, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                            simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                            rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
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
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    cases hCZ : lookupCoreConst cEnv zId with
                    | none => rw [hCZ] at hExt; cases hExt
                    | some cEnt =>
                      rw [hCZ] at hExt; dsimp only at hExt
                      cases hCB : extractCoreConstBinary? bop outId outTy.shape.toList outD
                          (resolveAlias aEnv xId) pX.1 pX.2 zId cEnt.1 cEnt.2 false mat nid with
                      | none => rw [hCB] at hExt; cases hExt
                      | some res =>
                        rw [hCB] at hExt; cases hExt
                        have hZE : envOF zId = envCF zId := hConstEq zId (by simp [hCZ])
                        obtain ⟨h1, h2, h3m, h4, h5, h6⟩ := extractCoreConstBinary_pe_invariants
                          hCB hNidGt hMatAbove hRXLe hOutLe
                          (fun hRXE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by
                            rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                            rcases hu with hU | hU
                            · rw [hU]; exact hAliasEq xId hRXE
                            · rw [hU]; exact hZE))
                        exact ⟨h1, h2, h3m, hAliasB, hAliasEq, hConstEq, h4, h5, h6⟩
                | none =>
                  cases hZS : lookupLogicalShape envS zId with
                  | none => rw [hXS, hZS] at hExt; cases hExt
                  | some pZ =>
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    cases hCX : lookupCoreConst cEnv xId with
                    | none => rw [hCX] at hExt; cases hExt
                    | some cEnt =>
                      rw [hCX] at hExt; dsimp only at hExt
                      cases hCB : extractCoreConstBinary? bop outId outTy.shape.toList outD
                          (resolveAlias aEnv zId) pZ.1 pZ.2 xId cEnt.1 cEnt.2 true mat nid with
                      | none => rw [hCB] at hExt; cases hExt
                      | some res =>
                        rw [hCB] at hExt; cases hExt
                        have hXE : envOF xId = envCF xId := hConstEq xId (by simp [hCX])
                        obtain ⟨h1, h2, h3m, h4, h5, h6⟩ := extractCoreConstBinary_pe_invariants
                          hCB hNidGt hMatAbove hRZLe hOutLe
                          (fun hRZE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by
                            rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                            rcases hu with hU | hU
                            · rw [hU]; exact hXE
                            · rw [hU]; exact hAliasEq zId hRZE))
                        exact ⟨h1, h2, h3m, hAliasB, hAliasEq, hConstEq, h4, h5, h6⟩
      | lut actSpec =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        obtain ⟨outD, inId, hIL, hExt⟩ := unary_in_extract_elim hExt
        split at hExt
        · split at hExt; · cases hExt
          cases hExt
          exact hNonPeList _ rfl
            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                            exact hAliasB inId (hInLe inId (by rw [hIL]; simp)))
            rfl id id rfl rfl rfl rfl
        · cases hExt
      | phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          split at hExt; · cases hExt
          rename_i xId wId bId? hParsed
          have hxM : xId ∈ g.nodes[k].inputs.toList := by
            have hIL := (conv_parsed_inputs_elim hParsed).1
            cases bId? <;> simp [hIL]
          have hRLe : resolveAlias aEnv xId ≤ maxGraphValueId g := hAliasB xId (hInLe xId hxM)
          cases hXS : lookupLogicalShape envS xId with
          | none => rw [hXS] at hExt; cases hExt
          | some pX =>
            rw [hXS] at hExt; dsimp only at hExt
            cases hCW : lookupCoreConst cEnv wId with
            | none => rw [hCW] at hExt; cases hExt
            | some wEnt =>
              rw [hCW] at hExt
              cases hAct : extractConvAct? act with
              | none => rw [hAct] at hExt; cases hExt
              | some actDesc =>
                rw [hAct] at hExt; dsimp only at hExt
                obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                cases hGeom : checkCorePhaseConvGeom? pX.2 outD kh kw sh sw pads groups hx vy with
                | none => rw [hGeom] at hExt; cases hExt
                | some geom =>
                  rw [hGeom] at hExt; dsimp only at hExt
                  obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                  cases bId? with
                  | none =>
                    dsimp only at hExt
                    obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                    cases hExt
                    exact hNonPeList _ rfl
                      (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                      rfl id id rfl rfl rfl rfl
                  | some bId =>
                    dsimp only at hExt
                    cases hCB : lookupCoreConst cEnv bId with
                    | none => rw [hCB] at hExt; cases hExt
                    | some bEnt =>
                      rw [hCB] at hExt; dsimp only at hExt
                      obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                      obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                      cases hExt
                      exact hNonPeList _ rfl
                        (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                        rfl id id rfl rfl rfl rfl
      | conv kh kw sh sw pads groups hasBias act =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          split at hExt; · cases hExt
          rename_i xId wId bId? hParsed
          have hxM : xId ∈ g.nodes[k].inputs.toList := by
            have hIL := (conv_parsed_inputs_elim hParsed).1
            cases bId? <;> simp [hIL]
          have hRLe : resolveAlias aEnv xId ≤ maxGraphValueId g := hAliasB xId (hInLe xId hxM)
          cases hXS : lookupLogicalShape envS xId with
          | none => rw [hXS] at hExt; cases hExt
          | some pX =>
            rw [hXS] at hExt; dsimp only at hExt
            cases hCW : lookupCoreConst cEnv wId with
            | some wEnt =>
              rw [hCW] at hExt; dsimp only at hExt
              cases hAct : extractConvAct? act with
              | none => rw [hAct] at hExt; cases hExt
              | some actDesc =>
                rw [hAct] at hExt; dsimp only at hExt
                obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                cases hGeom : checkCoreConvGeom? pX.2 outD kh kw sh sw pads groups with
                | none => rw [hGeom] at hExt; cases hExt
                | some geom =>
                  rw [hGeom] at hExt; dsimp only at hExt
                  obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                  cases bId? with
                  | none =>
                    dsimp only at hExt
                    obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                    cases hExt
                    exact hNonPeList _ rfl
                      (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                      rfl id id rfl rfl rfl rfl
                  | some bId =>
                    dsimp only at hExt
                    cases hCB : lookupCoreConst cEnv bId with
                    | none => rw [hCB] at hExt; cases hExt
                    | some bEnt =>
                      rw [hCB] at hExt; dsimp only at hExt
                      obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                      obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                      cases hExt
                      exact hNonPeList _ rfl
                        (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                        rfl id id rfl rfl rfl rfl
            | none =>
              rw [hCW] at hExt; dsimp only at hExt
              cases hQW : lookupCoreQuant mat.qEnv wId with
              | none => rw [hQW] at hExt; cases hExt
              | some qEnt =>
                rcases qEnt with ⟨isD, wSh, qW⟩
                cases isD with
                | false => rw [hQW] at hExt; cases hExt
                | true =>
                  rw [hQW] at hExt
                  cases hAct : extractConvAct? act with
                  | none => rw [hAct] at hExt; cases hExt
                  | some actDesc =>
                    rw [hAct] at hExt; dsimp only at hExt
                    obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                    cases hGeom : checkCoreConvGeom? pX.2 outD kh kw 1 1 pads 1 with
                    | none => rw [hGeom] at hExt; cases hExt
                    | some geom =>
                      rcases geom with ⟨pt, pl, isDw⟩
                      cases isDw with
                      | true => rw [hGeom] at hExt; cases hExt
                      | false =>
                        rw [hGeom] at hExt; dsimp only at hExt
                        cases bId? with
                        | none =>
                          dsimp only at hExt; cases hExt
                          exact hNonPeList _ rfl
                            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                            rfl id id rfl rfl rfl rfl
                        | some bId =>
                          dsimp only at hExt
                          cases hCB : lookupCoreConst cEnv bId with
                          | none => rw [hCB] at hExt; cases hExt
                          | some bEnt =>
                            rw [hCB] at hExt; dsimp only at hExt
                            obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                            cases hExt
                            exact hNonPeList _ rfl
                              (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                              rfl id id rfl rfl rfl rfl
      | pool kind kh kw sh sw pad excl =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨outD, inId, inLog, inDims, _, hIL, _, hExt⟩ := unary_extract_guard_elim hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hRP : resolvePoolBackend { target := .h16, op := kind, dims := inDims, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
        | error _ => rw [hRP] at hExt; cases hExt
        | ok bkPair =>
          rcases bkPair with ⟨bk, gh, gw⟩
          rw [hRP] at hExt; dsimp only at hExt
          obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
          cases bk with
          | pePool | nePool | peReduceGlobal =>
            dsimp only at hExt
            obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
            cases hExt
            exact hSingleGraph inId _ (by rw [hIL]; exact List.mem_cons_self) rfl rfl rfl
              (fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE))
              rfl rfl rfl rfl
      | reduce rop axes keepDims eps =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨outD, inId, inLog, inDims, _, hIL, _, hExt⟩ := unary_extract_guard_elim hExt
        have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
          hAliasB inId (hInLe inId (by rw [hIL]; simp))
        cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
        | none => rw [hAx] at hExt; cases hExt
        | some ax =>
          rcases ax with ⟨rc, rh, rw_⟩
          rw [hAx] at hExt; dsimp only at hExt
          by_cases hExp : (expectedReduceLogicalShape? inLog rc rh rw_ != some outTy.shape.toList) = true
          · rw [ite_eq_then hExp] at hExt; cases hExt
          · rw [ite_eq_else hExp] at hExt
            by_cases hDimBad : (outD.c != (if rc then 1 else inDims.c) ||
                outD.h != (if rh then 1 else inDims.h) || outD.w != (if rw_ then 1 else inDims.w)) = true
            · rw [ite_eq_then hDimBad] at hExt; cases hExt
            · rw [ite_eq_else hDimBad] at hExt
              by_cases hW : (rw_ || inDims.w == 1) = true
              · rw [ite_eq_then hW] at hExt
                split at hExt
                · cases hExt
                  exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl
                    (fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                      (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE))
                    rfl rfl rfl rfl
                · cases hExt
              · rw [ite_eq_else hW] at hExt
                by_cases hCh : (rc && !rh && !rw_ && inDims.w > 1) = true
                · rw [ite_eq_then hCh] at hExt
                  by_cases hSup : rop.isNeChannelSupported = true
                  · rw [ite_eq_then hSup] at hExt
                    cases rop with
                    | max | min | sum =>
                      dsimp only at hExt
                      split at hExt
                      · cases hExt
                        exact hNonPeList _ rfl
                          (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                          rfl id id rfl rfl rfl rfl
                      · cases hExt
                    | mean =>
                      dsimp only at hExt
                      split at hExt
                      · split at hExt
                        · cases hExt
                          exact hNonPeList _ rfl
                            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                            rfl id id rfl rfl rfl rfl
                        · cases hExt
                      · cases hExt
                    | _ => dsimp only at hExt; cases hExt
                  · rw [ite_eq_else hSup] at hExt
                    by_cases hCLe : inDims.c ≤ 65535
                    · rw [ite_eq_then hCLe] at hExt
                      cases rop with
                      | rsqrtMeanSquare | rsqrtSumSquare =>
                        dsimp only at hExt
                        split at hExt; · cases hExt
                        split at hExt; · cases hExt
                        · split at hExt
                          · cases hExt
                            exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl
                              (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl))
                              (Or.inr (by rintro (h | h) <;> cases h))
                          · cases hExt
                            exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl
                              (.step _ _ _ _ rfl rfl (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl)))
                              (Or.inr (by rintro (h | h) <;> cases h))
                      | sumSquare =>
                        dsimp only at hExt; cases hExt
                        exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl (.last _ _ rfl rfl)
                          (Or.inr (by rintro (h | h) <;> cases h))
                      | l2 =>
                        dsimp only at hExt; split at hExt; · cases hExt
                        cases hExt
                        exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl
                          (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl))
                          (Or.inr (by rintro (h | h) <;> cases h))
                      | invSum =>
                        dsimp only at hExt; split at hExt; · cases hExt
                        cases hExt
                        exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl (.last _ _ rfl rfl)
                          (Or.inl (by rintro (h | h) <;> cases h))
                      | _ => dsimp only at hExt; cases hExt
                    · rw [ite_eq_else hCLe] at hExt; cases hExt
                · rw [ite_eq_else hCh] at hExt; cases hExt
      | slice beg en st =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨outD, inId, inLog, inDims, hIL, _, hExt⟩ := unary_extract_elim hExt
        have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
          fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
            (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE)
        exact slice_match_elim (hAliasOk inId (by rw [hIL]; simp) hStepAgree)
          (fun cNd hN hInIds hOutC hA hC hM hI =>
            hSingleGraph inId cNd (by rw [hIL]; exact List.mem_cons_self) hN hInIds hOutC hStepAgree hA hC hM hI)
          inLog outTy.shape.toList beg.toList en.toList st.toList hExt
      | concat axis =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          split at hExt; · cases hExt
          cases hRes : resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid g.nodes[k].inputs.toList with
          | none => rw [hRes] at hExt; cases hExt
          | some rC =>
            rcases rC with ⟨rIns, inPairs, mat1, nid1⟩
            rw [hRes] at hExt; dsimp only at hExt
            obtain ⟨hLe1, hMA1, hGe1, hRInsLt, hRInsAll⟩ :=
              resolveCoreConcatInputs_pe_props hAliasB hRes hInLe hNidGt hMatAbove
            have hOutLt1 : outId < nid1 := Nat.lt_of_le_of_lt hOutLe (Nat.lt_of_lt_of_le hNidGt hLe1)
            have hMkConcat : ∀ (cNd : DagAneNode),
                cNodes1 = [cNd] → dagNodeInIds cNd = rIns → cNd.outId = outId →
                ¬IsPurePeDagNode cNd → ¬IsIdentityViewDagNode cNd →
                aEnv' = aEnv → cEnv' = cEnv → mat' = mat1 → nid' = nid1 →
                CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
              intro cNd hN hInIds hOutC hNP1 hNP2 hA hC hM hI
              subst hN; subst hA; subst hC; subst hM; subst hI
              refine ⟨hLe1, hMA1, hGe1, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
              · intro x hx; simp only [List.mem_singleton] at hx; subst hx
                exact ⟨fun u hu => hRInsLt u (hInIds ▸ hu), hOutC ▸ hOutLt1⟩
              · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx
                exact hRInsAll u (hInIds ▸ hu)
              · intro x hx hPe; simp only [List.mem_singleton] at hx; subst hx
                rcases hPe with h1 | h2; exact absurd h1 hNP1; exact absurd h2 hNP2
            have hConcatCases :
                ∀ (outL : List Nat),
                  (match outL with
                    | [1, _, _, _] =>
                      if !inPairs.all (fun p => p.1.length == 4) then none
                      else if axis == 1 then
                        if (inPairs.map Prod.snd).all (fun d => d.h == outD.h && d.w == outD.w) &&
                           cConcatSumC (inPairs.map Prod.snd) == outD.c then
                          some ([DagAneNode.cConcat rIns outId (inPairs.map Prod.snd) outD],
                            (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat1, nid1)
                        else none
                      else if axis == 2 || axis == 3 then
                        let compatOk :=
                          if axis == 2 then (inPairs.map Prod.snd).all (fun d => d.c == outD.c && d.w == outD.w)
                          else (inPairs.map Prod.snd).all (fun d => d.c == outD.c && d.h == outD.h) && wConcatPrefixAligned 0 (inPairs.map Prod.snd)
                        let sumOk := hwConcatSumAxis axis (inPairs.map Prod.snd) == (if axis == 2 then outD.h else outD.w)
                        if compatOk && sumOk then
                          some ([DagAneNode.hwConcat rIns outId (inPairs.map Prod.snd) outD axis],
                            (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat1, nid1)
                        else none
                      else none
                    | [hO, mO, kO] =>
                      if axis == 2 &&
                         inPairs.all (fun p => match p.1 with | [hI, mI, _] => hI == hO && mI == mO | _ => false) &&
                         wConcatPrefixAligned 0 (inPairs.map Prod.snd) &&
                         hwConcatSumAxis 3 (inPairs.map Prod.snd) == kO then
                        some ([DagAneNode.hwConcat rIns outId (inPairs.map Prod.snd) outD 3],
                          (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat1, nid1)
                      else if axis == 1 && hO == 1 &&
                         inPairs.all (fun p => match p.1 with | [hI, _, kI] => hI == 1 && kI == kO | _ => false) &&
                         cConcatSumC (inPairs.map Prod.snd) == mO then
                        some ([DagAneNode.cConcat rIns outId (inPairs.map Prod.snd) outD],
                          (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat1, nid1)
                      else none
                    | [1, cO] =>
                      if axis == 1 &&
                         inPairs.all (fun p => p.1.length == 2) &&
                         cConcatSumC (inPairs.map Prod.snd) == cO then
                        some ([DagAneNode.cConcat rIns outId (inPairs.map Prod.snd) outD],
                          (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat1, nid1)
                      else none
                    | _ => none) = some (cNodes1, envS', cEnv', aEnv', mat', nid') →
                  CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
              intro outL hM
              split at hM
              · obtain ⟨_, hM⟩ := if_none_eq_some hM
                split at hM
                · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                  exact hMkConcat _ rfl rfl rfl id id rfl rfl rfl rfl
                · split at hM
                  · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                    exact hMkConcat _ rfl rfl rfl id id rfl rfl rfl rfl
                  · cases hM
              · split at hM
                · cases hM
                  exact hMkConcat _ rfl rfl rfl id id rfl rfl rfl rfl
                · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                  exact hMkConcat _ rfl rfl rfl id id rfl rfl rfl rfl
              · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                exact hMkConcat _ rfl rfl rfl id id rfl rfl rfl rfl
              · cases hM
            exact hConcatCases outTy.shape.toList hExt
      | reshape targetShape =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        obtain ⟨outD, inId, inLog, inDims, hIL, _, hExt⟩ := unary_extract_elim hExt
        have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
          fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
            (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE)
        split at hExt
        · split at hExt
          · cases hExt; exact hAliasOk inId (by rw [hIL]; simp) hStepAgree rfl rfl rfl rfl rfl
          · cases hExt
            exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl hStepAgree rfl rfl rfl rfl
        · cases hExt
      | transpose perm =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        obtain ⟨outD, inId, inLog, inDims, hIL, _, hExt⟩ := unary_extract_elim hExt
        have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
          hAliasB inId (hInLe inId (by rw [hIL]; simp))
        have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
          fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
            (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE)
        have hAlias := hAliasOk inId (by rw [hIL]; simp) hStepAgree
        split at hExt
        · split at hExt
          · cases hExt; exact hAlias rfl rfl rfl rfl rfl
          · cases hExt
        · split at hExt
          · cases hExt; exact hAlias rfl rfl rfl rfl rfl
          · split at hExt
            · split at hExt
              · split at hExt
                · cases hExt; exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl hStepAgree rfl rfl rfl rfl
                · cases hExt
              · split at hExt
                · cases hExt
                  exact hFreshChain hRLe rfl rfl rfl rfl rfl rfl
                    (.step _ _ _ _ rfl rfl (.last _ _ rfl rfl))
                    (Or.inr (fun h => h.elim (fun h1 => by cases h1) (fun h2 => absurd h2.1 (by decide))))
                · cases hExt
            · cases hExt
        · split at hExt
          · split at hExt
            · cases hExt; exact hAlias rfl rfl rfl rfl rfl
            · cases hExt; exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl hStepAgree rfl rfl rfl rfl
          · cases hExt
        · cases hExt
      | matmul trA trB scaleBits =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        obtain ⟨outD, aId, bId, hIL, hExt⟩ := binary_extract_elim hExt
        cases hSA : lookupLogicalShape envS aId with
                | none => rw [hSA] at hExt; cases hExt
                | some pA =>
                  cases hSB : lookupLogicalShape envS bId with
                  | none => rw [hSA, hSB] at hExt; cases hExt
                  | some pB =>
                    rw [hSA, hSB] at hExt; dsimp only at hExt
                    cases hMM : parseCoreMatmulModeLogical? trA trB scaleBits pA.1 pB.1 outTy.shape.toList pA.2 pB.2 outD with
                    | none => rw [hMM] at hExt; cases hExt
                    | some mmSpec =>
                      rcases mmSpec with ⟨is4D, heads, m, k', n⟩
                      rw [hMM] at hExt; cases hExt
                      have hRALe : resolveAlias aEnv aId ≤ maxGraphValueId g :=
                        hAliasB aId (hInLe aId (by rw [hIL]; simp))
                      have hRBLe : resolveAlias aEnv bId ≤ maxGraphValueId g :=
                        hAliasB bId (hInLe bId (by rw [hIL]; simp))
                      have hMP := buildCoreMatmulDagNodes_props g (resolveAlias aEnv aId)
                        (resolveAlias aEnv bId) outId pA.2 pB.2 outD is4D trA trB heads m k' n
                        scaleBits nid hRALe hRBLe hOutLe hNidGt
                      rcases hMP with ⟨hLe, hLt, hIn, hPe⟩
                      refine ⟨hLe, matStateAbove_mono hMatAbove hLe, matOnlyAddsGe_refl nid mat,
                        hAliasB, hAliasEq, hConstEq, hLt, ?_, ?_⟩
                      · intro cNd hc u hu
                        rcases hIn cNd hc u hu with hL | hG
                        · exact Or.inl hL
                        · exact Or.inr (Or.inr (Or.inr hG))
                      · intro cNd hc hP
                        obtain ⟨u, hu, hUGt, hUGe, hULt⟩ := hPe cNd hc hP
                        exact Or.inr (Or.inl ⟨u, hu, hUGt, hULt, fun inp hinp =>
                          Nat.ne_of_lt (Nat.lt_of_lt_of_le (hMatAbove.1 inp hinp).2 hUGe)⟩)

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
      have hGe : g.nodes.toList.length ≤ k := by rw [Array.length_toList]; (try dsimp only [ValueId] at *; omega)
      rw [List.drop_eq_nil_of_le hGe] at hE
      unfold extractCoreDagNodes at hE; cases hE
      exact ⟨Nat.le_refl _, hMA, matOnlyAddsGe_refl _ _, hAB, hAE, (fun _ hc => by cases hc),
        (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
    | succ m ih =>
      intro k envS cEnv aEnv mat nid cNodes hDiff hE hNG hMA hAB hAE hCE
      have hk : k < g.nodes.size := by (try dsimp only [ValueId] at *; omega)
      have hkL : k < g.nodes.toList.length := by rw [Array.length_toList]; exact hk
      have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
        rw [← Array.getElem_toList hk]; exact List.drop_eq_getElem_cons hkL
      rw [hDrop] at hE
      unfold extractCoreDagNodes at hE
      cases h1 : extractCoreDagNode allowLogical envS cEnv aEnv mat nid g.nodes[k] with
      | none => rw [h1] at hE; cases hE
      | some r1 =>
        rcases r1 with ⟨cN1, envS1, cEnv1, aEnv1, mat1, nid1⟩
        rw [h1] at hE; dsimp only at hE
        cases h2 : extractCoreDagNodes allowLogical envS1 cEnv1 aEnv1 mat1 nid1 (g.nodes.toList.drop (k + 1)) with
        | none => rw [h2] at hE; cases hE
        | some r2 =>
          rcases r2 with ⟨cNR, envS2, cEnv2, aEnv2, mat2, nid2⟩
          rw [h2] at hE; cases hE
          obtain ⟨hLe1, hMA1, hMatGe1, hAB1, hAE1, hCE1, hLt1, hIn1, hLoc1⟩ :=
            extractCoreDagNode_pe_invariants hwf hEvalO hEvalC hk h1 hNG hMA hAB hAE hCE
          obtain ⟨hLeR, hMAF, hMatGeR, hABF, hAEF, hLtR, hInR, hLocR⟩ :=
            ih (k + 1) envS1 cEnv1 aEnv1 mat1 nid1 cNR (by (try dsimp only [ValueId] at *; omega)) h2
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

-- ============================================================================

end Vane.Proofs.E2E
