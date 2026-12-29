module

public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Proofs.CoreToHwx
import Vane.Proofs.CoreIR
import Vane.Proofs.E2E.ValidateBridge.ShapePreservation

public section

/-!
# SSA evaluation preservation, `maxGraphValueId` bounds, and pure-PE validator invariant definitions. (`Vane.Proofs.E2E.ValidateBridge.SsaPeInvariants`)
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

-- ============================================================================
-- 2. SSA Evaluation Preservation & Node-Level Semantic Agreement
-- ============================================================================

private theorem evalNodes_append_vb {Op Val : Type} (sem : OpSemantics Op Val)
    (env : Env Val) (ns1 ns2 : List (IRNode Op)) :
    evalNodes sem env (ns1 ++ ns2) =
      (evalNodes sem env ns1).bind (fun env' => evalNodes sem env' ns2) := by
  induction ns1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases h : evalNode sem env nd with
    | none => rfl
    | some env1 => exact ih env1

private theorem bindOutputs_unaffected {Val : Type}
    (env : Env Val) (outs : List (ValueId × TensorType)) (vals : List (TensorVal Val))
    {v : ValueId} (hv : v ∉ outs.map Prod.fst) :
    bindOutputs env outs vals v = env v := by
  induction outs generalizing env vals with
  | nil => rfl
  | cons o rest ih =>
    cases vals with
    | nil => rfl
    | cons val vrest =>
      unfold bindOutputs
      have hNe : o.1 ≠ v := fun hEq => hv (by simp [hEq])
      have hNotRest : v ∉ rest.map Prod.fst := fun hM => hv (List.mem_cons_of_mem _ hM)
      rw [ih _ _ hNotRest]
      simp only [Env.set, beq_iff_eq]
      rw [ite_eq_else (Ne.symm hNe)]

private theorem evalNode_unaffected {Op Val : Type} (sem : OpSemantics Op Val)
    {env env' : Env Val} {nd : IRNode Op}
    (hEval : evalNode sem env nd = some env')
    {v : ValueId} (hv : v ∉ nd.outputIds) :
    env' v = env v := by
  unfold evalNode at hEval
  cases hLu : lookupAll env nd.inputs.toList with
  | none => rw [hLu] at hEval; cases hEval
  | some ins =>
    rw [hLu] at hEval; dsimp only at hEval
    cases hOp : sem.evalOp nd.op ins (nd.outputs.toList.map Prod.snd) with
    | none => rw [hOp] at hEval; cases hEval
    | some vals =>
      rw [hOp] at hEval; dsimp only at hEval
      split at hEval
      · cases hEval
        exact bindOutputs_unaffected env nd.outputs.toList vals (by simpa [IRNode.outputIds] using hv)
      · cases hEval

theorem evalNodes_unaffected {Op Val : Type} (sem : OpSemantics Op Val)
    {env env' : Env Val} {ns : List (IRNode Op)}
    (hEval : evalNodes sem env ns = some env')
    {v : ValueId} (hv : v ∉ ns.flatMap IRNode.outputIds) :
    env' v = env v := by
  induction ns generalizing env with
  | nil => unfold evalNodes at hEval; cases hEval; rfl
  | cons nd rest ih =>
    unfold evalNodes at hEval
    cases h1 : evalNode sem env nd with
    | none => rw [h1] at hEval; cases hEval
    | some env1 =>
      rw [h1] at hEval
      have hvNd : v ∉ nd.outputIds := fun hm => hv (List.mem_flatMap.mpr ⟨nd, List.mem_cons_self, hm⟩)
      have hvRest : v ∉ rest.flatMap IRNode.outputIds := fun hm => by
        obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.mp hm
        exact hv (List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hvx⟩)
      exact (ih hEval hvRest).trans (evalNode_unaffected sem h1 hvNd)

theorem lookupAll_congr_env {Val : Type} {env1 env2 : Env Val} {vs : List ValueId}
    (hEq : ∀ v ∈ vs, env1 v = env2 v) :
    lookupAll env1 vs = lookupAll env2 vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    unfold lookupAll
    rw [hEq v List.mem_cons_self, ih (fun u hu => hEq u (List.mem_cons_of_mem _ hu))]

theorem evalNodes_agree_at_node
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {envInit envOF envCF : Env CoreQuantScalar}
    (hEvalO : evalNodes onnxCoreQuantSem envInit g.nodes.toList = some envOF)
    (hEvalC : evalNodes coreFp16QuantSem envInit g.nodes.toList = some envCF)
    {k : Nat} (hk : k < g.nodes.size)
    {outId : ValueId} {outTy : TensorType}
    (hOut : g.nodes[k].outputs.toList = [(outId, outTy)])
    (hNotLut : ∀ a, g.nodes[k].op ≠ .lut a)
    (hInEq : ∀ u ∈ g.nodes[k].inputs.toList, envOF u = envCF u) :
    envOF outId = envCF outId := by
  have hkLen : k < g.nodes.toList.length := by rw [Array.length_toList]; exact hk
  have hSplit : g.nodes.toList =
      g.nodes.toList.take k ++ g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
    have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
      rw [← Array.getElem_toList hk]; exact List.drop_eq_getElem_cons hkLen
    rw [← hDrop, List.take_append_drop]
  have hO := hEvalO
  rw [hSplit, evalNodes_append_vb] at hO
  cases hOTk : evalNodes onnxCoreQuantSem envInit (g.nodes.toList.take k) with
  | none => rw [hOTk] at hO; cases hO
  | some envOK =>
    rw [hOTk] at hO; dsimp only [Option.bind] at hO
    unfold evalNodes at hO
    cases hONd : evalNode onnxCoreQuantSem envOK g.nodes[k] with
    | none => rw [hONd] at hO; cases hO
    | some envOK1 =>
      rw [hONd] at hO
      have hC := hEvalC
      rw [hSplit, evalNodes_append_vb] at hC
      cases hCTk : evalNodes coreFp16QuantSem envInit (g.nodes.toList.take k) with
      | none => rw [hCTk] at hC; cases hC
      | some envCK =>
        rw [hCTk] at hC; dsimp only [Option.bind] at hC
        unfold evalNodes at hC
        cases hCNd : evalNode coreFp16QuantSem envCK g.nodes[k] with
        | none => rw [hCNd] at hC; cases hC
        | some envCK1 =>
          rw [hCNd] at hC
          have hDropK : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
            rw [← Array.getElem_toList hk]; exact List.drop_eq_getElem_cons hkLen
          have hODropK : evalNodes onnxCoreQuantSem envOK (g.nodes.toList.drop k) = some envOF := by
            rw [hDropK]; unfold evalNodes; rw [hONd]; exact hO
          have hCDropK : evalNodes coreFp16QuantSem envCK (g.nodes.toList.drop k) = some envCF := by
            rw [hDropK]; unfold evalNodes; rw [hCNd]; exact hC
          have hInEqK : ∀ u ∈ g.nodes[k].inputs.toList, envOK u = envCK u := by
            intro u hu
            have hDef := hwf.defBeforeUse k hk u hu
            have hNotDr := Vane.Proofs.wellFormed_not_in_drop hwf hDef
            rw [← evalNodes_unaffected onnxCoreQuantSem hODropK hNotDr,
                ← evalNodes_unaffected coreFp16QuantSem hCDropK hNotDr]
            exact hInEq u hu
          have hLuEq : lookupAll envOK g.nodes[k].inputs.toList =
              lookupAll envCK g.nodes[k].inputs.toList := lookupAll_congr_env hInEqK
          have hOutK1 : envOK1 outId = envCK1 outId := by
            unfold evalNode at hONd hCNd
            rw [hLuEq] at hONd
            cases hLu : lookupAll envCK g.nodes[k].inputs.toList with
            | none => rw [hLu] at hONd; cases hONd
            | some ins =>
              rw [hLu] at hONd hCNd; dsimp only at hONd hCNd
              rw [onnxCoreQuantSem_evalOp_ne_lut g.nodes[k].op ins
                (g.nodes[k].outputs.toList.map Prod.snd) hNotLut] at hONd
              cases hOp : coreFp16QuantSem.evalOp g.nodes[k].op ins
                  (g.nodes[k].outputs.toList.map Prod.snd) with
              | none => rw [hOp] at hONd; cases hONd
              | some vals =>
                rw [hOp] at hONd hCNd; dsimp only at hONd hCNd
                split at hONd
                · rename_i hSm
                  rw [ite_eq_then hSm] at hCNd
                  cases hONd; cases hCNd
                  rw [hOut]
                  cases vals with
                  | nil => simp [hOut, shapesMatch] at hSm
                  | cons y r =>
                    cases r with
                    | cons _ _ => simp [hOut, shapesMatch] at hSm
                    | nil => simp [bindOutputs, Env.set]
                · cases hONd
          have hOutDef : outId ∈ g.allDefinedIdsBefore (k + 1) :=
            Vane.Proofs.mem_allDefinedIdsBefore_of_output (Nat.lt_succ_self k) hk
              (by simp [IRNode.outputIds, hOut])
          have hNotDr1 := Vane.Proofs.wellFormed_not_in_drop hwf hOutDef
          rw [evalNodes_unaffected onnxCoreQuantSem hO hNotDr1,
              evalNodes_unaffected coreFp16QuantSem hC hNotDr1]
          exact hOutK1

-- ============================================================================
-- 3. `maxGraphValueId` Bounds & Pure-PE Validator Invariants
-- ============================================================================

private theorem le_maxValIdList {v : ValueId} {vs : List ValueId} (h : v ∈ vs) :
    v ≤ maxValIdList vs := by
  induction vs with
  | nil => cases h
  | cons a rest ih =>
    unfold maxValIdList
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

private theorem maxGraphNodeValueId_le_nodes {nd : IRNode CoreOp} {ns : List (IRNode CoreOp)}
    (h : nd ∈ ns) : maxGraphNodeValueId nd ≤ maxGraphNodesValueId ns := by
  induction ns with
  | nil => cases h
  | cons a rest ih =>
    unfold maxGraphNodesValueId
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

theorem input_le_maxGraphValueId {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.inputs.toList.map Prod.fst) : v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList h) (Nat.le_max_left _ _)

theorem node_in_le_maxGraphValueId {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (hNd : nd ∈ g.nodes.toList) {v : ValueId} (hIn : v ∈ nd.inputs.toList) :
    v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList hIn)
    (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (maxGraphNodeValueId_le_nodes hNd)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))

theorem node_out_le_maxGraphValueId {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (hNd : nd ∈ g.nodes.toList) {v : ValueId} (hOut : v ∈ nd.outputs.toList.map Prod.fst) :
    v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList hOut)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (maxGraphNodeValueId_le_nodes hNd)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))

theorem output_le_maxGraphValueId {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.outputs.toList) : v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList h)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Pure-PE `DagAneNode` constructors (the only constructors `extractDagNode` can emit
    when `aneProgHasNeNormOp ane = false`). -/
@[expose]
def IsPurePeDagNode : DagAneNode → Prop
  | .unary _ _ _ .peAbs => True
  | .unary _ _ _ .peSquare => True
  | .unary _ _ _ (.peChain _ _ _) => True
  | .binary _ _ _ _ _ _ _ _ => True
  | .pePool _ _ _ _ _ _ _ _ _ _ _ => True
  | .peReduce _ _ _ _ _ _ _ => True
  | _ => False

/-- Identity view `DagAneNode` constructors elided by `closeIdentitySlices`. -/
@[expose]
def IsIdentityViewDagNode : DagAneNode → Prop
  | .cSlice _ _ inD outD cStart => cStart = 0 ∧ outD = inD
  | .reshape _ _ inD outD false => outD = inD
  | .transpose _ _ inD outD perm => perm = #[0, 1, 2, 3] ∧ outD = inD
  | _ => False

/-- All input `ValueId`s of a `DagAneNode`. -/
@[expose]
def dagNodeInIds : DagAneNode → List ValueId
  | .unary inId _ _ _ => [inId]
  | .binary xId zId _ _ _ _ _ _ => [xId, zId]
  | .neConv inId _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => [inId]
  | .neConvQuant inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .pePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .nePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .cSlice inId _ _ _ _ => [inId]
  | .cConcat inIds _ _ _ => inIds
  | .peReduce inId _ _ _ _ _ _ => [inId]
  | .neChannelReduce inId _ _ _ _ => [inId]
  | .reshape inId _ _ _ _ => [inId]
  | .transpose inId _ _ _ _ => [inId]
  | .matmulTr inId _ _ _ _ => [inId]
  | .neMatmul aId bId _ _ _ _ _ _ _ _ => [aId, bId]
  | .matmulJoin inIds _ _ _ _ _ => inIds
  | .constAnchor inId _ _ => [inId]
  | .slice4D inId _ _ _ _ _ _ _ _ => [inId]
  | .hwConcat inIds _ _ _ _ => inIds

/-- A CoreIR `ValueId` is valid in `validateCoreToAne`'s relation `rel` when either:
    - it is a real graph `ValueId` (`≤ maxGraphValueId g`) where ONNX-exact and hardware-exact
      evaluations agree (`envOF v = envCF v`), or
    - it is a bundled static constant input (`v ∈ staticIds`), or
    - it is a transient synthetic `ValueId` (`maxGraphValueId g < v < nextSynthFinal`) that
      is never consumed by any pure-PE or identity-view node in `allCNodes`. -/
@[expose]
def ValidRelVid (g : SSAGraph CoreOp) (allCNodes : List DagAneNode)
    (staticIds : List ValueId) (nextSynthFinal : ValueId)
    (envOF envCF : Env CoreQuantScalar) (v : ValueId) : Prop :=
  (v ≤ maxGraphValueId g ∧ envOF v = envCF v) ∨
  (v ∈ staticIds) ∨
  (maxGraphValueId g < v ∧ v < nextSynthFinal ∧
    ∀ cNd ∈ allCNodes, (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) → v ∉ dagNodeInIds cNd)

@[expose]
def AliasBound (g : SSAGraph CoreOp) (aEnv : CoreAliasEnv) : Prop :=
  ∀ v, v ≤ maxGraphValueId g → resolveAlias aEnv v ≤ maxGraphValueId g

@[expose]
def AliasImpliesEq (aEnv : CoreAliasEnv) (envOF envCF : Env CoreQuantScalar) : Prop :=
  ∀ v, envOF (resolveAlias aEnv v) = envCF (resolveAlias aEnv v) → envOF v = envCF v

@[expose]
def ConstEqFinal (cEnv : CoreConstEnv) (envOF envCF : Env CoreQuantScalar) : Prop :=
  ∀ v, (lookupCoreConst cEnv v).isSome = true → envOF v = envCF v

@[expose]
def MatStateAbove (g : SSAGraph CoreOp) (nid : ValueId) (mat : CoreMatState) : Prop :=
  (∀ inp ∈ mat.staticInputs, maxGraphValueId g < inp.id ∧ inp.id < nid) ∧
  (∀ p ∈ mat.staticCache, maxGraphValueId g < p.2.2 ∧ p.2.2 < nid)

@[expose]
def NodesIdsLt (bound : ValueId) (ns : List DagAneNode) : Prop :=
  ∀ cNd ∈ ns, (∀ u ∈ dagNodeInIds cNd, u < bound) ∧ cNd.outId < bound

@[expose]
def InIdsAllowed (g : SSAGraph CoreOp) (nid : ValueId) (mat : CoreMatState)
    (ns : List DagAneNode) : Prop :=
  ∀ cNd ∈ ns, ∀ u ∈ dagNodeInIds cNd,
    u ≤ maxGraphValueId g ∨ (∃ inp ∈ mat.staticInputs, inp.id = u) ∨
    (∃ cId d, (cId, d, u) ∈ mat.staticCache) ∨ nid ≤ u

/-- Local soundness condition on each emitted `DagAneNode` `cNd` inside a step `cNodes1`. -/
@[expose]
def LocalPeStepOk (g : SSAGraph CoreOp) (nid nid' : ValueId) (mat mat' : CoreMatState)
    (envOF envCF : Env CoreQuantScalar) (cNodes1 : List DagAneNode) (cNd : DagAneNode) : Prop :=
  (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
    (cNd.outId ≤ maxGraphValueId g ∧
      ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g → envOF u = envCF u) →
        envOF cNd.outId = envCF cNd.outId)) ∨
    (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u ∧ u < nid' ∧ ∀ inp ∈ mat'.staticInputs, inp.id ≠ u) ∨
    (nid ≤ cNd.outId ∧ cNd.outId < nid' ∧ mat' = mat ∧
      ∀ cNd2 ∈ cNodes1, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
        cNd.outId ∉ dagNodeInIds cNd2)

theorem matStateAbove_mono {g : SSAGraph CoreOp} {nid nid' : ValueId} {mat : CoreMatState}
    (h : MatStateAbove g nid mat) (hle : nid ≤ nid') : MatStateAbove g nid' mat :=
  ⟨fun inp hinp => ⟨(h.1 inp hinp).1, Nat.lt_of_lt_of_le (h.1 inp hinp).2 hle⟩,
   fun p hp => ⟨(h.2 p hp).1, Nat.lt_of_lt_of_le (h.2 p hp).2 hle⟩⟩

theorem nodesIdsLt_mono {b1 b2 : ValueId} {ns : List DagAneNode}
    (h : NodesIdsLt b1 ns) (hle : b1 ≤ b2) : NodesIdsLt b2 ns :=
  fun cNd hc => ⟨fun u hu => Nat.lt_of_lt_of_le ((h cNd hc).1 u hu) hle,
    Nat.lt_of_lt_of_le (h cNd hc).2 hle⟩

theorem aliasBound_cons {g : SSAGraph CoreOp} {aEnv : CoreAliasEnv}
    {outId rIn : ValueId} (hB : AliasBound g aEnv) (hR : rIn ≤ maxGraphValueId g) :
    AliasBound g ((outId, rIn) :: aEnv) := by
  intro v hv
  unfold resolveAlias
  by_cases hEq : (outId == v) = true
  · rw [ite_eq_then hEq]; exact hR
  · rw [ite_eq_else hEq]; exact hB v hv

theorem aliasImpliesEq_cons {aEnv : CoreAliasEnv} {envOF envCF : Env CoreQuantScalar}
    {outId rIn : ValueId} (hE : AliasImpliesEq aEnv envOF envCF)
    (hStep : envOF rIn = envCF rIn → envOF outId = envCF outId) :
    AliasImpliesEq ((outId, rIn) :: aEnv) envOF envCF := by
  intro v hv
  unfold resolveAlias at hv
  by_cases hEq : (outId == v) = true
  · rw [ite_eq_then hEq] at hv
    have hV : outId = v := beq_iff_eq.mp hEq
    subst hV; exact hStep hv
  · rw [ite_eq_else hEq] at hv; exact hE v hv

theorem constEqFinal_cons {cEnv : CoreConstEnv} {envOF envCF : Env CoreQuantScalar}
    {outId : ValueId} {sh : List Nat} {ws : Array UInt16}
    (hC : ConstEqFinal cEnv envOF envCF) (hOut : envOF outId = envCF outId) :
    ConstEqFinal ((outId, sh, ws) :: cEnv) envOF envCF := by
  intro v hv
  unfold lookupCoreConst at hv
  by_cases hEq : (outId == v) = true
  · have hV : outId = v := beq_iff_eq.mp hEq
    subst hV; exact hOut
  · rw [ite_eq_else hEq] at hv; exact hC v hv

theorem lookupMatConst_mem {cache : List (ValueId × TensorDims × ValueId)}
    {cId mv : ValueId} {d : TensorDims}
    (h : lookupMatConst cache cId d = some mv) : (cId, d, mv) ∈ cache := by
  induction cache with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, dk, v⟩
    unfold lookupMatConst at h
    split at h
    · rename_i hCond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨hK, hD⟩
      have hDEq : dk = d := by cases dk; cases d; simp_all
      rw [← hK, ← hDEq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

-- ============================================================================

end Vane.Proofs.E2E
