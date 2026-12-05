module

public import Vane.Proofs.V2.CoreToHwx.ConstBinary
import all Vane.Pool
import Vane.Proofs.CoreIR
import Vane.Proofs.V2.BackendDag.Conv

public section

/-!
# CoreIR Extraction Soundness (`extractCoreDagNode_step`, `evalCoreNodes_satisfies`)

Proves that extracting `DagAneNode`s from a CoreIR `SSAGraph` preserves exact fp16 semantics
under `coreFp16Sem`.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

private theorem extractCoreDagNode_step
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : List (ValueId × TensorDims)} {constEnv constEnv' : CoreConstEnv}
    {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hext : extractCoreDagNode sEnv constEnv mat nextSynthId nd = some (cNodes1, sEnv', constEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v d, lookupShape sEnv v = some d → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v d, lookupShape sEnv v = some d → lookupShape sEnv' v = some d) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupShape sEnv' v).isSome = true))) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupShape sEnv outId = none := by
          cases hl : lookupShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        -- Common unpacking of `evalNode`
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil] at hev
          cases hopEval : coreFp16Sem.evalOp nd.op inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len nd.op inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  have hcEnv'Eq : bindOutputs cEnv [(outId, outTy)] [tyVal] = Env.set cEnv outId tyVal := rfl
                  have hPresS : ∀ v d, lookupShape sEnv v = some d →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v d, lookupShape sEnv v = some d → v < synthBase := by
                    intro v d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v d, lookupShape sEnv v = some d →
                      lookupShape ((outId, outDims) :: sEnv) v = some d := by
                    intro outDims v d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  have finishSingle :
                      ∀ (outDims : TensorDims) (cn : DagAneNode),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        tyVal.shape = [1, outDims.c, outDims.h, outDims.w] →
                        cn.outId = outId →
                        CoreNodeSatisfied (Env.set cEnv outId tyVal) cn →
                        (∀ v ∈ cn.inIds, (lookupShape sEnv v).isSome = true) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
                          CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v d, lookupShape sEnv v = some d → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v d, lookupShape sEnv v = some d → lookupShape ((outId, outDims) :: sEnv) v = some d) ∧
                          (∀ cn0 ∈ [cn],
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupShape ((outId, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupShape ((outId, outDims) :: sEnv) v).isSome = true))) := by
                    intro outDims cn houtPos htySh hCnOut hSat hInSome
                    have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v d hlv; unfold lookupShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htySh⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v d hlv]; exact htyped v d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, ?_⟩
                    intro cn0 hmem; simp only [List.mem_singleton] at hmem; subst hmem
                    refine ⟨coreNodeSatisfied_of_agree hSat (hExtAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
                        have hs := hInSome v hv
                        cases hlv : lookupShape sEnv v with
                        | none => simp [hlv] at hs
                        | some dv => exact hExtAgree1 v (hLookupLt v dv hlv)),
                      Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hBaseLe,
                      fun _ => by rw [hCnOut]; simp [lookupShape], fun v hv => ?_⟩
                    have hs := hInSome v hv
                    cases hlv : lookupShape sEnv v with
                    | none => simp [hlv] at hs
                    | some dv =>
                      have hvLt := hLookupLt v dv hlv
                      exact ⟨Nat.lt_of_lt_of_le hvLt hBaseLe, fun _ => by rw [hPresShape outDims v dv hlv]; rfl⟩
                  cases hOp : nd.op with
                  | const payload =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hci
                      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hci
                      rcases hci with ⟨hInEmpty, hPosDims⟩
                      have hInNil : nd.inputs.toList = [] := by
                        cases hl : nd.inputs.toList with
                        | nil => rfl
                        | cons a t =>
                          have : nd.inputs.size = (a :: t).length := by rw [← Array.length_toList, hl]
                          have hsz0 : nd.inputs.size = 0 := by simpa [Array.isEmpty] using hInEmpty
                          simp [hsz0] at this
                      simp only [hInNil, lookupAll, Option.some.injEq] at hlu
                      subst hlu
                      cases hcw : constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
                      | none => simp [hcw] at hext
                      | some words =>
                        simp only [hcw, Option.some.injEq, Prod.mk.injEq] at hext
                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                        change coreFp16EvalCompute (.const payload) [] [outTy] = some [tyVal] at hopEval
                        simp only [coreFp16EvalCompute, hPosDims, Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte, hcw, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                        have hTyped' : CoreEnvTyped sEnv (Env.set cEnv outId tyVal) := fun v d hlv => by
                          rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped ((outId, outTy.shape.toList, words) :: constEnv)
                            (Env.set cEnv outId tyVal) := by
                          intro v sh ws hlv
                          unfold lookupCoreConst at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                            rcases hlv with ⟨rfl, rfl⟩
                            have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
                            refine ⟨constPayloadToF16Words?_size hcw, tyVal, by simp [Env.set], htyShRaw, fun idx => ?_⟩
                            subst hopEval; rfl
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hPresConst : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                            lookupCoreConst ((outId, outTy.shape.toList, words) :: constEnv) v = some (sh, ws) := by
                          intro v sh ws hlv
                          have hne : (outId == v) = false := by
                            cases hb : (outId == v) with
                            | false => rfl
                            | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshC] at hlv; cases hlv
                          unfold lookupCoreConst; simp [hne, hlv]
                        exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt, hall, hTyped', hCTyped',
                          coreMatStateValid_mono (Nat.le_refl _) (fun _ _ h => h) hPresConst hPresSynth1 hMatValid,
                          hExtAgree1, hPresS, hPresSynth1, fun _ _ h => h, fun _ hm => by cases hm⟩
                  | elemUnary uop =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              cases hdu : coreUnaryToDagOp? uop with
                              | none => simp [hinSh, hdu] at hext
                              | some dagOp =>
                                simp only [hinSh, hdu] at hext
                                split at hext
                                · cases hext
                                · rename_i hdeq
                                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq
                                  subst hdeq'
                                  cases hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu
                                  cases hlu
                                  change coreFp16EvalCompute (.elemUnary uop) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, hdu, hdims, htxSh, ↓reduceDIte,
                                    Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  refine finishSingle inDims (.unary inId outId inDims dagOp) houtPos htySh rfl ?_ ?_
                                  · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                    · rw [hPresS inId inDims hinSh]; exact htxEnv
                                    · simp [Env.set]
                                    · subst hopEval
                                      exact tensorToTensorVal_data_flatIdx4D inDims _ ch r col
                                  · intro v hv
                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                    subst hv; simp [hinSh]
                  | lut act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              cases hact : extractNeActOp? act with
                              | none => simp [hinSh, hact] at hext
                              | some actOp =>
                                simp only [hinSh, hact] at hext
                                split at hext
                                · cases hext
                                · rename_i hdeq
                                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq
                                  subst hdeq'
                                  cases hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu
                                  cases hlu
                                  change coreFp16EvalCompute (.lut act) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, hact, hdims, htxSh, ↓reduceDIte,
                                    Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  refine finishSingle inDims (.unary inId outId inDims (.neAct actOp)) houtPos htySh rfl ?_ ?_
                                  · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                    · rw [hPresS inId inDims hinSh]; exact htxEnv
                                    · simp [Env.set]
                                    · subst hopEval
                                      exact tensorToTensorVal_data_flatIdx4D inDims _ ch r col
                                  · intro v hv
                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                    subst hv; simp [hinSh]
                  | elemBinary bop =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons xId r1 =>
                          cases r1 with
                          | nil => simp [hInList] at hext
                          | cons zId r2 =>
                            cases r2 with
                            | cons _ _ => simp [hInList] at hext
                            | nil =>
                              simp only [hInList] at hext hlu
                              cases hxSh : lookupShape sEnv xId with
                              | some xDims =>
                                cases hzSh : lookupShape sEnv zId with
                                | some zDims =>
                                  simp only [hxSh, hzSh] at hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId xDims hxSh
                                  obtain ⟨tzVal, htzEnv, htzSh⟩ := htyped zId zDims hzSh
                                  simp only [lookupAll, htxEnv, htzEnv] at hlu
                                  cases hlu
                                  have hxp := lookupShape_pos hall hxSh
                                  have hzp := lookupShape_pos hall hzSh
                                  have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) := by
                                    rw [htxSh]; exact shapeProd_dimsToShape4D xDims
                                  have hZProd : shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) := by
                                    rw [htzSh]; exact shapeProd_dimsToShape4D zDims
                                  have hAlignX : rightAlignTo4D? txVal.shape = some xDims := by
                                    rw [htxSh]; unfold rightAlignTo4D?
                                    have hc : (xDims.c > 0 && xDims.h > 0 && xDims.w > 0) = true := by
                                      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hxp.1, hxp.2.1⟩, hxp.2.2⟩
                                    simp [hc]
                                  have hAlignZ : rightAlignTo4D? tzVal.shape = some zDims := by
                                    rw [htzSh]; unfold rightAlignTo4D?
                                    have hc : (zDims.c > 0 && zDims.h > 0 && zDims.w > 0) = true := by
                                      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hzp.1, hzp.2.1⟩, hzp.2.2⟩
                                    simp [hc]
                                  by_cases hbc : bcastCompatible xDims zDims outDims = true
                                  · simp only [hbc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext
                                    have ⟨houtEq, hbx, hbz⟩ := bcastCompatible_props hxp hzp hbc
                                    have hcond : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) ∧
                                        shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) ∧
                                        outDims = bcastDims xDims zDims := ⟨hXProd, hZProd, houtEq⟩
                                    have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
                                    change evalCoreBinaryVal bop txVal tzVal outTy = some [tyVal] at hopEval
                                    unfold evalCoreBinaryVal at hopEval
                                    simp only [hBneFp16, Bool.false_eq_true, ↓reduceIte, hdims, hAlignX, hAlignZ] at hopEval
                                    rw [dite_eq_left_of_eq_true (h := eq_true hcond),
                                      dite_eq_left_of_eq_true (h := eq_true hb)] at hopEval
                                    cases hbin : coreBinaryToPeBinOp? bop with
                                    | some peBin =>
                                      simp only [hbin, Option.some.injEq, Prod.mk.injEq] at hext
                                      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                      simp only [hbin, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                      refine finishSingle outDims (.binary xId zId outId xDims zDims outDims peBin false) houtPos htySh rfl ?_ ?_
                                      · refine ⟨rfl, txVal, tzVal, tyVal, htxSh, htzSh, htySh, hbx, hbz,
                                          ?_, ?_, ?_, fun ch r col => ?_⟩
                                        · rw [hPresS xId xDims hxSh]; exact htxEnv
                                        · rw [hPresS zId zDims hzSh]; exact htzEnv
                                        · simp [Env.set]
                                        · subst hopEval
                                          exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                      · intro v hv
                                        simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil,
                                          or_false] at hv
                                        rcases hv with rfl | rfl
                                        · simp [hxSh]
                                        · simp [hzSh]
                                    | none =>
                                      simp only [hbin] at hext hopEval
                                      cases hInv : extractNeActOp? (.lut .inverse) with
                                      | none => simp [hInv] at hext
                                      | some invAct =>
                                        simp only [hInv, Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hInv, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        have hXLt := hLookupLt xId xDims hxSh
                                        have hZLt := hLookupLt zId zDims hzSh
                                        have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                          rcases List.mem_cons.mp hm with rfl | hm'
                                          · exact hOutLt
                                          · exact hShapeLt p hm'
                                        let tInv : TensorVal UInt16 := tensorToTensorVal zDims
                                          (fun ch r col => invAct.eval (tensorValToTensor zDims tzVal htzSh ch r col))
                                        let cEnvExt' := Env.set (Env.set cEnvExt nextSynthId tInv) outId tyVal
                                        have hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v := fun v hv => by
                                          unfold cEnvExt' Env.set
                                          by_cases heq : v == outId
                                          · simp [heq]
                                          · simp [heq, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hBaseLe)), hExtAgree v hv]
                                        have hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                          unfold cEnvExt' Env.set
                                          simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)),
                                                beq_false_of_ne (Nat.ne_of_lt hhi)]
                                        refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                          coreMatStateValid_mono (Nat.le_succ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSyn' hMatValid,
                                          hAgree', hPresS, hPresSyn', hPresShape outDims, fun cn hcn => ?_⟩
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                                        rcases hcn with rfl | rfl
                                        · refine ⟨?_, Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe), fun v hv => by
                                            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                            exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hZLt hBaseLe),
                                              fun _ => by rw [hPresShape outDims zId zDims hzSh]; rfl⟩⟩
                                          refine ⟨tzVal, tInv, htzSh, rfl, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hAgree' zId hZLt, hPresS zId zDims hzSh]; exact htzEnv
                                          · unfold cEnvExt' Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hBaseLe))]
                                          · exact tensorToTensorVal_data_flatIdx4D zDims _ ch r col
                                        · refine ⟨?_, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hOutLt hBaseLe),
                                            fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => ?_⟩
                                          · refine ⟨rfl, txVal, tInv, tyVal, htxSh, rfl, htySh, hbx, hbz,
                                              ?_, ?_, by simp [cEnvExt', Env.set], fun ch r col => ?_⟩
                                            · rw [hAgree' xId hXLt, hPresS xId xDims hxSh]; exact htxEnv
                                            · unfold cEnvExt' Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hBaseLe))]
                                            · subst hopEval
                                              change (tensorToTensorVal outDims _).data ⟨flatIdx4D outDims ch.val r.val col.val, _⟩ = _
                                              rw [tensorToTensorVal_data_flatIdx4D]
                                              have hInvBget : (tensorValToTensor zDims tInv rfl).bget hbz ch r col =
                                                  invAct.eval ((tensorValToTensorAligned zDims tzVal hZProd).bget hbz ch r col) := by
                                                unfold Tensor.bget
                                                change (tensorToTensorVal zDims _).data ⟨flatIdx4D zDims _ _ _, _⟩ = _
                                                rw [tensorToTensorVal_data_flatIdx4D]; rfl
                                              rw [hInvBget]; rfl
                                          · simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
                                            rcases hv with rfl | rfl
                                            · exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hXLt hBaseLe),
                                                fun _ => by rw [hPresShape outDims v xDims hxSh]; rfl⟩
                                            · exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe)⟩
                                  · simp [hbc] at hext
                                | none =>
                                  simp only [hxSh, hzSh] at hext
                                  cases hCLu : lookupCoreConst constEnv zId with
                                  | none => simp [hCLu] at hext
                                  | some cPair =>
                                    rcases cPair with ⟨cSh, cWords⟩
                                    simp only [hCLu] at hext
                                    cases hCb : extractCoreConstBinary? bop outId outDims xId xDims zId cSh cWords false mat nextSynthId with
                                    | none => simp [hCb] at hext
                                    | some tup =>
                                      rcases tup with ⟨nodes, mat1, nid1⟩
                                      simp only [hCb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hext
                                      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                      obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId xDims hxSh
                                      obtain ⟨_, tcVal, htcEnv, htcSh, htcData⟩ := hctyped zId cSh cWords hCLu
                                      simp only [lookupAll, htxEnv, htcEnv] at hlu
                                      cases hlu
                                      have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                        rcases List.mem_cons.mp hm with rfl | hm'
                                        · exact hOutLt
                                        · exact hShapeLt p hm'
                                      have hEvalB : evalCoreBinaryVal bop txVal tcVal outTy = some [tyVal] := hopEval
                                      obtain ⟨cEnvExt', hNextLe, hAgree', hPresSyn', hMatValid', hNodesSat⟩ :=
                                        extractCoreConstBinary_step (constOnLeft := false)
                                          hBaseLe hOutLt hfreshS hxSh hCLu hShapeLt hall htyped houtPos hdims hfp16
                                          htxEnv htxSh htcEnv htcSh htcData htySh hExtAgree hPresS (hPresShape outDims)
                                          hMatValid hCb hEvalB
                                      exact ⟨cEnvExt', hNextLe, hShapeLt', hall', hTyped', hCTyped', hMatValid',
                                        hAgree', hPresS, hPresSyn', hPresShape outDims, hNodesSat⟩
                              | none =>
                                cases hzSh : lookupShape sEnv zId with
                                | none => simp [hxSh, hzSh] at hext
                                | some zDims =>
                                  simp only [hxSh, hzSh] at hext
                                  cases hCLu : lookupCoreConst constEnv xId with
                                  | none => simp [hCLu] at hext
                                  | some cPair =>
                                    rcases cPair with ⟨cSh, cWords⟩
                                    simp only [hCLu] at hext
                                    cases hCb : extractCoreConstBinary? bop outId outDims zId zDims xId cSh cWords true mat nextSynthId with
                                    | none => simp [hCb] at hext
                                    | some tup =>
                                      rcases tup with ⟨nodes, mat1, nid1⟩
                                      simp only [hCb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hext
                                      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                      obtain ⟨_, tcVal, htcEnv, htcSh, htcData⟩ := hctyped xId cSh cWords hCLu
                                      obtain ⟨tzVal, htzEnv, htzSh⟩ := htyped zId zDims hzSh
                                      simp only [lookupAll, htcEnv, htzEnv] at hlu
                                      cases hlu
                                      have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                        rcases List.mem_cons.mp hm with rfl | hm'
                                        · exact hOutLt
                                        · exact hShapeLt p hm'
                                      have hEvalB : evalCoreBinaryVal bop tcVal tzVal outTy = some [tyVal] := hopEval
                                      obtain ⟨cEnvExt', hNextLe, hAgree', hPresSyn', hMatValid', hNodesSat⟩ :=
                                        extractCoreConstBinary_step (constOnLeft := true)
                                          hBaseLe hOutLt hfreshS hzSh hCLu hShapeLt hall htyped houtPos hdims hfp16
                                          htzEnv htzSh htcEnv htcSh htcData htySh hExtAgree hPresS (hPresShape outDims)
                                          hMatValid hCb hEvalB
                                      exact ⟨cEnvExt', hNextLe, hShapeLt', hall', hTyped', hCTyped', hMatValid',
                                        hAgree', hPresS, hPresSyn', hPresShape outDims, hNodesSat⟩
                  | conv kh kw sh sw pads groups hasBias act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hact : extractConvAct? act with
                        | none => simp [hact] at hext
                        | some actDesc =>
                          simp only [hact] at hext
                          cases hInList : nd.inputs.toList with
                          | nil => simp [hInList] at hext
                          | cons xId r1 =>
                            cases r1 with
                            | nil => simp [hInList] at hext
                            | cons wId r2 =>
                              cases r2 with
                              | nil =>
                                cases hasBias with
                                | true => simp [hInList] at hext
                                | false =>
                                  simp only [hInList, Bool.not_false, ↓reduceIte] at hext hlu
                                  cases hxSh : lookupShape sEnv xId with
                                  | none => simp [hxSh] at hext
                                  | some inDims =>
                                    cases hwLu : lookupCoreConst constEnv wId with
                                    | none => simp [hxSh, hwLu] at hext
                                    | some wPair =>
                                      rcases wPair with ⟨wShape, wWords⟩
                                      simp only [hxSh, hwLu] at hext
                                      cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                      | none => simp [hGeom] at hext
                                      | some gTriple =>
                                        rcases gTriple with ⟨pt, pl, isDw⟩
                                        simp only [hGeom] at hext
                                        by_cases hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw]
                                        · have hwBneF : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = false := by
                                            simp [bne, hwShEq]
                                          simp only [hwBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                          cases hEff : effectiveConvBias? outDims.c none actDesc with
                                          | none => simp [hEff] at hext
                                          | some effBias? =>
                                            simp only [hEff, Option.isSome_some, ↓reduceIte,
                                              Option.some.injEq, Prod.mk.injEq] at hext
                                            rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                            obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId inDims hxSh
                                            obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                            simp only [lookupAll, htxEnv, htwEnv] at hlu
                                            cases hlu
                                            have hinPos := lookupShape_pos hall hxSh
                                            have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                              parseDims4DList_of_pos hinPos
                                            have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                              htwSh.trans hwShEq
                                            change coreFp16EvalCompute (.conv kh kw sh sw pads groups false act)
                                              [txVal, twVal] [outTy] = some [tyVal] at hopEval
                                            simp only [coreFp16EvalCompute, Bool.false_eq_true, ↓reduceIte,
                                              evalCoreConvVal, coreConvWBShapeOk, hBneFp16, htxSh, hpX, hdims, hact, hGeom,
                                              htwSh', beq_self_eq_true, Bool.and_self, ↓reduceDIte, Option.map_none,
                                              hEff, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                            refine finishSingle outDims (.neConv xId outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc) houtPos htySh rfl ?_ ?_
                                            · refine ⟨effBias?, hEff, txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                              · rw [hPresS xId inDims hxSh]; exact htxEnv
                                              · simp [Env.set]
                                              · subst hopEval
                                                dsimp only [tensorValToTensor]
                                                rw [tensorToTensorVal_data_flatIdx4D]
                                                exact congrArg actDesc.eval (evalNeConvPixel_congr rfl
                                                  (fun ci hci tp htp _ => by
                                                    have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                        shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                      conv_weight_idx_lt ch.isLt hci htp
                                                    simp only [hlt, ↓reduceDIte, htwData])
                                                  (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl))
                                            · intro v hv
                                              simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                              subst hv; simp [hxSh]
                                        · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                            simp [bne, hwShEq]
                                          simp [hwBneT] at hext
                              | cons bId r3 =>
                                cases r3 with
                                | cons _ _ => simp [hInList] at hext
                                | nil =>
                                  cases hasBias with
                                  | false => simp [hInList] at hext
                                  | true =>
                                    simp only [hInList, ↓reduceIte] at hext hlu
                                    cases hxSh : lookupShape sEnv xId with
                                    | none => simp [hxSh] at hext
                                    | some inDims =>
                                      cases hwLu : lookupCoreConst constEnv wId with
                                      | none => simp [hxSh, hwLu] at hext
                                      | some wPair =>
                                        rcases wPair with ⟨wShape, wWords⟩
                                        simp only [hxSh, hwLu] at hext
                                        cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                        | none => simp [hGeom] at hext
                                        | some gTriple =>
                                          rcases gTriple with ⟨pt, pl, isDw⟩
                                          simp only [hGeom] at hext
                                          by_cases hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw]
                                          · have hwBneF : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = false := by
                                              simp [bne, hwShEq]
                                            simp only [hwBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                            cases hbLu : lookupCoreConst constEnv bId with
                                            | none => simp [hbLu] at hext
                                            | some bPair =>
                                              rcases bPair with ⟨bShape, bWords⟩
                                              simp only [hbLu] at hext
                                              by_cases hbShEq : bShape = [outDims.c]
                                              · have hbBneF : (bShape != [outDims.c]) = false := by simp [bne, hbShEq]
                                                simp only [hbBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                                cases hEff : effectiveConvBias? outDims.c (some bWords) actDesc with
                                                | none => simp [hEff] at hext
                                                | some effBias? =>
                                                  simp only [hEff, Option.isSome_some, ↓reduceIte,
                                                    Option.some.injEq, Prod.mk.injEq] at hext
                                                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId inDims hxSh
                                                  obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                                  obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hctyped bId bShape bWords hbLu
                                                  simp only [lookupAll, htxEnv, htwEnv, htbEnv] at hlu
                                                  cases hlu
                                                  have hinPos := lookupShape_pos hall hxSh
                                                  have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                                    parseDims4DList_of_pos hinPos
                                                  have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                    htwSh.trans hwShEq
                                                  cases tbVal with | mk tbSh tbData =>
                                                  dsimp only at htbSh htbData
                                                  have htbSh' : tbSh = [outDims.c] := htbSh.trans hbShEq
                                                  subst htbSh'
                                                  have hbSz' : bWords.size = outDims.c := by
                                                    rw [hbSz, hbShEq, shapeProd_1d_eq]
                                                  change coreFp16EvalCompute (.conv kh kw sh sw pads groups true act)
                                                    [txVal, twVal, ⟨[outDims.c], tbData⟩] [outTy] = some [tyVal] at hopEval
                                                  simp only [coreFp16EvalCompute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                    evalCoreConvVal, coreConvWBShapeOk, hBneFp16, htxSh, hpX, hdims, hact, hGeom,
                                                    htwSh', beq_self_eq_true, Bool.and_self, ↓reduceDIte, Option.map_some] at hopEval
                                                  rw [show (Array.ofFn (n := outDims.c) fun i =>
                                                      if hi : i.val < shapeProd [outDims.c] then
                                                        tbData ⟨i.val, hi⟩
                                                      else 0x0000) = bWords by
                                                    apply Array.ext
                                                    · simp [hbSz']
                                                    · intro i hi1 hi2
                                                      have hiLt : i < outDims.c := by simpa using hi1
                                                      have hiSh : i < shapeProd [outDims.c] := by
                                                        rw [shapeProd_1d_eq]; exact hiLt
                                                      simp only [Array.getElem_ofFn, hiSh, ↓reduceDIte]
                                                      rw [htbData ⟨i, hiSh⟩]
                                                      simp [Array.getD_eq_getD_getElem?, hi2]] at hopEval
                                                  simp only [hEff, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                  refine finishSingle outDims (.neConv xId outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc) houtPos htySh rfl ?_ ?_
                                                  · refine ⟨effBias?, hEff, txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                                    · rw [hPresS xId inDims hxSh]; exact htxEnv
                                                    · simp [Env.set]
                                                    · subst hopEval
                                                      dsimp only [tensorValToTensor]
                                                      rw [tensorToTensorVal_data_flatIdx4D]
                                                      exact congrArg actDesc.eval (evalNeConvPixel_congr rfl
                                                        (fun ci hci tp htp _ => by
                                                          have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                              shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                            conv_weight_idx_lt ch.isLt hci htp
                                                          simp only [hlt, ↓reduceDIte, htwData])
                                                        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl))
                                                  · intro v hv
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                    subst hv; simp [hxSh]
                                              · have hbBneT : (bShape != [outDims.c]) = true := by simp [bne, hbShEq]
                                                simp [hbBneT] at hext
                                          · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                              simp [bne, hwShEq]
                                            simp [hwBneT] at hext
                  | pool kind kh kw sh sw pad excl =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              simp only [hinSh] at hext
                              obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                              simp only [lookupAll, htxEnv] at hlu; cases hlu
                              have hinPos := lookupShape_pos hall hinSh
                              have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                parseDims4DList_of_pos hinPos
                              cases hRes : Vane.Pool.resolvePoolBackend
                                { target := .h16, op := kind, dims := inDims,
                                  kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
                              | error _ => rw [hRes] at hext; cases hext
                              | ok triple =>
                                rcases triple with ⟨backend, gh, gw⟩
                                rw [hRes] at hext; dsimp only at hext
                                split at hext
                                · rename_i hOutOk
                                  change coreFp16EvalCompute (.pool kind kh kw sh sw pad excl) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, evalCorePoolVal, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, htxSh, hpX, hdims, ↓reduceDIte,
                                    hRes, hOutOk] at hopEval
                                  cases backend with
                                  | peReduceGlobal =>
                                    cases kind <;> dsimp only at hext hopEval
                                    all_goals
                                      split at hext
                                      · rename_i hRedOk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hRedOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          subst hv; simp [hinSh]
                                      · cases hext
                                  | pePool =>
                                    cases kind <;> dsimp only at hext hopEval
                                    all_goals
                                      split at hext
                                      · rename_i hPeOk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hPeOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          subst hv; simp [hinSh]
                                      · cases hext
                                  | nePool =>
                                    cases kind <;> dsimp only at hext hopEval
                                    all_goals
                                      split at hext
                                      · rename_i hNeOk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hNeOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          subst hv; simp [hinSh]
                                      · cases hext
                                · cases hext
                  | slice beg en st =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              simp only [hinSh] at hext
                              cases hBeg : beg.toList with
                              | nil => simp [hBeg] at hext
                              | cons b0 br1 =>
                                cases b0 with
                                | succ _ => simp [hBeg] at hext
                                | zero =>
                                  cases br1 with
                                  | nil => simp [hBeg] at hext
                                  | cons c0 br2 =>
                                    cases br2 with
                                    | nil => simp [hBeg] at hext
                                    | cons h0 br3 =>
                                      cases br3 with
                                      | nil => simp [hBeg] at hext
                                      | cons w0 br4 =>
                                        cases br4 with
                                        | cons _ _ => simp [hBeg] at hext
                                        | nil =>
                                          cases hEn : en.toList with
                                          | nil => simp [hBeg, hEn] at hext
                                          | cons e0 er1 =>
                                            cases e0 with
                                            | zero => simp [hBeg, hEn] at hext
                                            | succ e0' =>
                                              cases e0' with
                                              | succ _ => simp [hBeg, hEn] at hext
                                              | zero =>
                                                cases er1 with
                                                | nil => simp [hBeg, hEn] at hext
                                                | cons c1 er2 =>
                                                  cases er2 with
                                                  | nil => simp [hBeg, hEn] at hext
                                                  | cons h1 er3 =>
                                                    cases er3 with
                                                    | nil => simp [hBeg, hEn] at hext
                                                    | cons w1 er4 =>
                                                      cases er4 with
                                                      | cons _ _ => simp [hBeg, hEn] at hext
                                                      | nil =>
                                                        cases hSt : st.toList with
                                                        | nil => simp [hBeg, hEn, hSt] at hext
                                                        | cons s0 sr1 =>
                                                          cases s0 with
                                                          | zero => simp [hBeg, hEn, hSt] at hext
                                                          | succ s0' =>
                                                            cases s0' with
                                                            | succ _ => simp [hBeg, hEn, hSt] at hext
                                                            | zero =>
                                                              cases sr1 with
                                                              | nil => simp [hBeg, hEn, hSt] at hext
                                                              | cons sC sr2 =>
                                                                cases sr2 with
                                                                | nil => simp [hBeg, hEn, hSt] at hext
                                                                | cons sH sr3 =>
                                                                  cases sr3 with
                                                                  | nil => simp [hBeg, hEn, hSt] at hext
                                                                  | cons s3 sr4 =>
                                                                    cases s3 with
                                                                    | zero => simp [hBeg, hEn, hSt] at hext
                                                                    | succ s3' =>
                                                                      cases s3' with
                                                                      | succ _ => simp [hBeg, hEn, hSt] at hext
                                                                      | zero =>
                                                                        cases sr4 with
                                                                        | cons _ _ => simp [hBeg, hEn, hSt] at hext
                                                                        | nil =>
                                                                          simp only [hBeg, hEn, hSt] at hext
                                                                          split at hext
                                                                          · rename_i hSlCond
                                                                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
                                                                            rcases hSlCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsCGe, hsHGe⟩, hw0Mod⟩, hc01⟩, hc1Le⟩, hh01⟩, hh1Le⟩, hw01⟩, hw1Le⟩, hoc⟩, hoh⟩, how⟩
                                                                            obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                                                            simp only [lookupAll, htxEnv] at hlu; cases hlu
                                                                            have hSlLaw := coreFp16Sem_viewLaw.slice_law (.slice beg en st) beg en st txVal outTy rfl
                                                                            rw [hSlLaw] at hopEval
                                                                            cases hEvSl : evalSlice beg en st txVal with
                                                                            | none => simp [hEvSl] at hopEval
                                                                            | some slVal =>
                                                                              simp only [hEvSl, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                                              subst hopEval
                                                                              have hBegArr : beg = #[0, c0, h0, w0] := Array.toList_inj.mp hBeg
                                                                              have hStArr : st = #[1, sC, sH, 1] := Array.toList_inj.mp hSt
                                                                              unfold evalSlice at hEvSl
                                                                              split at hEvSl
                                                                              · dsimp only at hEvSl
                                                                                split at hEvSl
                                                                                · simp only [Option.some.injEq] at hEvSl
                                                                                  have hCeilLt : ∀ {a b s : Nat}, 0 < s → a < b → (ceilDiv (b - a) s - 1) * s < b - a := by
                                                                                    intro a b s hs hab
                                                                                    unfold ceilDiv
                                                                                    have hne : (s == 0) = false := beq_false_of_ne (by omega)
                                                                                    simp only [hne, Bool.false_eq_true, ↓reduceIte]
                                                                                    have hPos : 1 ≤ (b - a + s - 1) / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
                                                                                    have hdm := Nat.div_add_mod (b - a + s - 1) s
                                                                                    rw [Nat.mul_comm s] at hdm
                                                                                    have hmul : ((b - a + s - 1) / s - 1) * s + s = (b - a + s - 1) / s * s := by
                                                                                      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left s hPos)]
                                                                                    omega
                                                                                  let cStep := if outDims.c == 1 then 1 else sC
                                                                                  let hStep := if outDims.h == 1 then 1 else sH
                                                                                  have hCB : c0 + (outDims.c - 1) * cStep < inDims.c := by
                                                                                    by_cases hc1 : outDims.c = 1
                                                                                    · simp [cStep, hc1]; omega
                                                                                    · have h1f : (outDims.c == 1) = false := beq_false_of_ne hc1
                                                                                      simp only [cStep, h1f, Bool.false_eq_true, ↓reduceIte]
                                                                                      have := hCeilLt (a := c0) (b := c1) (s := sC) (by omega) hc01
                                                                                      rw [hoc]; omega
                                                                                  have hHB : h0 + (outDims.h - 1) * hStep < inDims.h := by
                                                                                    by_cases hh1 : outDims.h = 1
                                                                                    · simp [hStep, hh1]; omega
                                                                                    · have h1f : (outDims.h == 1) = false := beq_false_of_ne hh1
                                                                                      simp only [hStep, h1f, Bool.false_eq_true, ↓reduceIte]
                                                                                      have := hCeilLt (a := h0) (b := h1) (s := sH) (by omega) hh01
                                                                                      rw [hoh]; omega
                                                                                  have hPixEq : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                                                                                      have hch : c0 + ch.val * cStep < inDims.c := by
                                                                                        have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
                                                                                        omega
                                                                                      have hr : h0 + r.val * hStep < inDims.h := by
                                                                                        have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
                                                                                        omega
                                                                                      tensorValToTensor outDims slVal htySh ch r col =
                                                                                        tensorValToTensor inDims txVal htxSh ⟨c0 + ch.val * cStep, hch⟩
                                                                                          ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩ := by
                                                                                    intro ch r col
                                                                                    have hch : c0 + ch.val * cStep < inDims.c := by
                                                                                      have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
                                                                                      omega
                                                                                    have hr : h0 + r.val * hStep < inDims.h := by
                                                                                      have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
                                                                                      omega
                                                                                    have hCSMul : ch.val * sC = ch.val * cStep := by
                                                                                      by_cases h1 : outDims.c = 1
                                                                                      · have : ch.val = 0 := by omega
                                                                                        simp [this]
                                                                                      · simp [cStep, beq_false_of_ne h1]
                                                                                    have hHSMul : r.val * sH = r.val * hStep := by
                                                                                      by_cases h1 : outDims.h = 1
                                                                                      · have : r.val = 0 := by omega
                                                                                        simp [this]
                                                                                      · simp [hStep, beq_false_of_ne h1]
                                                                                    subst hEvSl
                                                                                    have hOutShSl : sliceShape txVal.shape beg en st = [1, outDims.c, outDims.h, outDims.w] := htySh
                                                                                    dsimp only [tensorValToTensor]
                                                                                    have hUnf : unflatten (sliceShape txVal.shape beg en st)
                                                                                        (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                                                                      rw [hOutShSl]; exact unflatten_flatIdx4D outDims ch r col
                                                                                    have hInCoords : (List.range txVal.shape.length).map
                                                                                        (fun i => beg.getD i 0 + (unflatten (sliceShape txVal.shape beg en st)
                                                                                          (flatIdx4D outDims ch.val r.val col.val)).getD i 0 * st.getD i 0) =
                                                                                        [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val] := by
                                                                                      rw [hUnf, htxSh, hBegArr, hStArr]
                                                                                      simp [List.range, List.range.loop, hCSMul, hHSMul]
                                                                                    have hFlat : flatIndex txVal.shape [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val] =
                                                                                        flatIdx4D inDims (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val) := by
                                                                                      rw [htxSh]; exact flatIndex_4d inDims (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val)
                                                                                    have hFlt : flatIndex txVal.shape [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val] < shapeProd txVal.shape := by
                                                                                      rw [hFlat, htxSh]
                                                                                      exact flatIdx4D_lt inDims ⟨c0 + ch.val * cStep, hch⟩ ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩
                                                                                    simp only [hInCoords, hFlt, ↓reduceDIte]
                                                                                    congr 1; apply Fin.ext; exact hFlat
                                                                                  by_cases hIsCSlice : (h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w &&
                                                                                      cStep == 1 && hStep == 1) = true
                                                                                  · rw [show (if (outDims.c == 1) = true then 1 else sC) = cStep from rfl,
                                                                                      show (if (outDims.h == 1) = true then 1 else sH) = hStep from rfl] at hext
                                                                                    rw [ite_eq_left hIsCSlice] at hext
                                                                                    simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                                                                    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                                                    simp only [Bool.and_eq_true, beq_iff_eq] at hIsCSlice
                                                                                    rcases hIsCSlice with ⟨⟨⟨⟨⟨hh0Eq, hw0Eq⟩, hohIn⟩, howIn⟩, hcs1⟩, hhs1⟩
                                                                                    have hcs1' : cStep = 1 := hcs1
                                                                                    have hhs1' : hStep = 1 := hhs1
                                                                                    refine finishSingle outDims (.cSlice inId outId inDims outDims c0) houtPos htySh rfl ?_ ?_
                                                                                    · refine ⟨hohIn, howIn, by rw [hcs1', Nat.mul_one] at hCB; omega,
                                                                                        txVal, slVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                                                                      · rw [hPresS inId inDims hinSh]; exact htxEnv
                                                                                      · simp [Env.set]
                                                                                      · have hP := hPixEq ch r col
                                                                                        simpa [hh0Eq, hw0Eq, hcs1', hhs1'] using hP
                                                                                    · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                                                      subst hv; simp [hinSh]
                                                                                  · rw [show (if (outDims.c == 1) = true then 1 else sC) = cStep from rfl,
                                                                                      show (if (outDims.h == 1) = true then 1 else sH) = hStep from rfl] at hext
                                                                                    rw [ite_eq_right hIsCSlice] at hext
                                                                                    simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                                                                    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                                                    refine finishSingle outDims (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep) houtPos htySh rfl ?_ ?_
                                                                                    · refine ⟨hCB, hHB, by omega, txVal, slVal, htxSh, htySh, ?_, ?_, hPixEq⟩
                                                                                      · rw [hPresS inId inDims hinSh]; exact htxEnv
                                                                                      · simp [Env.set]
                                                                                    · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                                                      subst hv; simp [hinSh]
                                                                                · cases hEvSl
                                                                              · cases hEvSl
                                                                          · cases hext
                  | concat axis =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        split at hext
                        · rename_i hAxSz
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAxSz
                          rcases hAxSz with ⟨rfl, hSzGe2⟩
                          cases hInDs : lookupShapeList sEnv nd.inputs.toList with
                          | none => simp [hInDs] at hext
                          | some inDims =>
                            simp only [hInDs] at hext
                            split at hext
                            · rename_i hCatCond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hext
                              rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                              simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hCatCond
                              rcases hCatCond with ⟨hAllHW, hSumC⟩
                              obtain ⟨hMemIn, vals, ts, hLuVals, hCci, ⟨hLenV, hShV⟩, hCatLookup⟩ :=
                                lookupShapeList_props htyped hInDs
                              have hValsEq : inVals = vals := Option.some.inj (hlu.symm.trans hLuVals)
                              subst hValsEq
                              have hCatLaw := coreFp16Sem_viewLaw.concat_law (.concat 1) 1 inVals outTy rfl
                              rw [hCatLaw] at hopEval
                              cases hEvCat : evalConcat 1 inVals with
                              | none => simp [hEvCat] at hopEval
                              | some catVal =>
                                simp only [hEvCat, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                subst hopEval
                                unfold evalConcat at hEvCat
                                cases hInValsCons : inVals with
                                | nil => simp [hInValsCons] at hEvCat
                                | cons v0 vsRest =>
                                  simp only [hInValsCons] at hEvCat
                                  split at hEvCat
                                  · cases hEvCat
                                  · split at hEvCat
                                    · cases hEvCat
                                    · split at hEvCat
                                      · simp only [Option.some.injEq] at hEvCat
                                        have hv0ShLen : v0.shape.length = 4 := by
                                          have h0 : 0 < inVals.length := by rw [hInValsCons]; simp
                                          have := hShV 0 h0 (by omega)
                                          simp only [hInValsCons, List.getElem_cons_zero] at this
                                          rw [this]; rfl
                                        refine finishSingle outDims (.cConcat nd.inputs.toList outId inDims outDims) houtPos htySh rfl ?_ ?_
                                        · refine ⟨catVal, htySh, ts, by simp [Env.set], ?_, fun ch r col => ?_⟩
                                          · exact coreConcatInputs_of_agree hCci fun v hv => by
                                              have hsome := hMemIn v hv
                                              cases hlv : lookupShape sEnv v with
                                              | none => simp [hlv] at hsome
                                              | some dv => exact hPresS v dv hlv
                                          · subst hEvCat
                                            have hOutShCat : ((List.range v0.shape.length).map fun i =>
                                                if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                else v0.shape.getD i 0) = [1, outDims.c, outDims.h, outDims.w] := by
                                              simpa [hInValsCons] using htySh
                                            dsimp only [tensorValToTensor]
                                            have hUnf : unflatten ((List.range v0.shape.length).map fun i =>
                                                if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                else v0.shape.getD i 0)
                                                (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                              rw [hOutShCat]; exact unflatten_flatIdx4D outDims ch r col
                                            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
                                              hCatLookup outDims.h outDims.w ch.val r col hAllHW (by rw [hSumC]; exact ch.isLt)
                                            rw [hInValsCons] at hCL
                                            have hInCoords : (List.range v0.shape.length).map
                                                (fun i => if i == 1 then localAx
                                                  else (unflatten ((List.range v0.shape.length).map fun i =>
                                                    if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                    else v0.shape.getD i 0)
                                                    (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                [0, localAx, r.val, col.val] := by
                                              rw [hUnf, hv0ShLen]; rfl
                                            have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                else v0.shape.getD i 0)
                                                (flatIdx4D outDims ch.val r.val col.val)).getD 1 0 = ch.val := by
                                              rw [hUnf]; rfl
                                            simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                            exact hEqPix
                                        · intro v hv; exact hMemIn v hv
                                      · cases hEvCat
                            · cases hext
                        · by_cases hHwAx : ((axis == 2 || axis == 3) && nd.inputs.size >= 2) = true
                          · simp only [hHwAx, ↓reduceIte] at hext
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hHwAx
                            rcases hHwAx with ⟨hAx23, _⟩
                            cases hInDs : lookupShapeList sEnv nd.inputs.toList with
                            | none => simp [hInDs] at hext
                            | some inDims =>
                              simp only [hInDs] at hext
                              let compatOk :=
                                if axis == 2 then inDims.all (fun d => d.c == outDims.c && d.w == outDims.w)
                                else inDims.all (fun d => d.c == outDims.c && d.h == outDims.h) && wConcatPrefixAligned 0 inDims
                              let sumOk := hwConcatSumAxis axis inDims == (if axis == 2 then outDims.h else outDims.w)
                              change (if (compatOk && sumOk) = true then _ else none) = _ at hext
                              by_cases hCatCond : (compatOk && sumOk) = true
                              · simp only [hCatCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                simp only [Bool.and_eq_true] at hCatCond
                                rcases hCatCond with ⟨hCompat, hSumEq⟩
                                simp only [sumOk, beq_iff_eq] at hSumEq
                                obtain ⟨hMemIn, vals, ts, hLuVals, hCci, ⟨hLenV, hShV⟩, hCatLookup⟩ :=
                                  lookupShapeList_props_hw htyped hInDs
                                have hValsEq : inVals = vals := Option.some.inj (hlu.symm.trans hLuVals)
                                subst hValsEq
                                have hCatLaw := coreFp16Sem_viewLaw.concat_law (.concat axis) axis inVals outTy rfl
                                rw [hCatLaw] at hopEval
                                cases hEvCat : evalConcat axis inVals with
                                | none => simp [hEvCat] at hopEval
                                | some catVal =>
                                  simp only [hEvCat, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  subst hopEval
                                  unfold evalConcat at hEvCat
                                  cases hInValsCons : inVals with
                                  | nil => simp [hInValsCons] at hEvCat
                                  | cons v0 vsRest =>
                                    simp only [hInValsCons] at hEvCat
                                    split at hEvCat
                                    · cases hEvCat
                                    · split at hEvCat
                                      · cases hEvCat
                                      · split at hEvCat
                                        · simp only [Option.some.injEq] at hEvCat
                                          have hv0ShLen : v0.shape.length = 4 := by
                                            have h0 : 0 < inVals.length := by rw [hInValsCons]; simp
                                            have := hShV 0 h0 (by omega)
                                            simp only [hInValsCons, List.getElem_cons_zero] at this
                                            rw [this]; rfl
                                          have hAllD : ∀ d ∈ inDims, d.c = outDims.c ∧
                                              (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h) := by
                                            intro d hd
                                            rcases hAx23 with h2 | h3
                                            · simp only [compatOk, h2, beq_self_eq_true, ↓reduceIte, List.all_eq_true,
                                                Bool.and_eq_true, beq_iff_eq] at hCompat
                                              have ⟨hc, hw⟩ := hCompat d hd
                                              exact ⟨hc, fun _ => hw, fun h => absurd (h2.symm.trans h) (by decide)⟩
                                            · simp only [compatOk, h3, show ((3 : Nat) == 2) = false from rfl,
                                                Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
                                                beq_iff_eq] at hCompat
                                              have ⟨hc, hh⟩ := hCompat.1 d hd
                                              exact ⟨hc, fun h => absurd (h3.symm.trans h) (by decide), fun _ => hh⟩
                                          refine finishSingle outDims (.hwConcat nd.inputs.toList outId inDims outDims axis) houtPos htySh rfl ?_ ?_
                                          · refine ⟨catVal, htySh, ts, by simp [Env.set], ?_, fun ch r col => ?_⟩
                                            · exact coreConcatInputs_of_agree hCci fun v hv => by
                                                have hsome := hMemIn v hv
                                                cases hlv : lookupShape sEnv v with
                                                | none => simp [hlv] at hsome
                                                | some dv => exact hPresS v dv hlv
                                            · subst hEvCat
                                              have hOutShCat : ((List.range v0.shape.length).map fun i =>
                                                  if i == axis then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD axis 0) 0
                                                  else v0.shape.getD i 0) = [1, outDims.c, outDims.h, outDims.w] := by
                                                simpa [hInValsCons] using htySh
                                              dsimp only [tensorValToTensor]
                                              have hUnf : unflatten ((List.range v0.shape.length).map fun i =>
                                                  if i == axis then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD axis 0) 0
                                                  else v0.shape.getD i 0)
                                                  (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                                rw [hOutShCat]; exact unflatten_flatIdx4D outDims ch r col
                                              have hCoordLt : (if axis == 2 then r.val else col.val) < hwConcatSumAxis axis inDims := by
                                                rw [hSumEq]
                                                rcases hAx23 with rfl | rfl
                                                · exact r.isLt
                                                · exact col.isLt
                                              obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
                                                hCatLookup axis outDims ch r col (if axis == 2 then r.val else col.val) hAx23 hAllD hCoordLt
                                              rw [hInValsCons] at hCL
                                              rcases hAx23 with rfl | rfl
                                              · have hInCoords : (List.range v0.shape.length).map
                                                    (fun i => if i == 2 then localAx
                                                      else (unflatten ((List.range v0.shape.length).map fun i =>
                                                        if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                        else v0.shape.getD i 0)
                                                        (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                    [0, ch.val, localAx, col.val] := by
                                                  rw [hUnf, hv0ShLen]; rfl
                                                have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                    if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                    else v0.shape.getD i 0)
                                                    (flatIdx4D outDims ch.val r.val col.val)).getD 2 0 = r.val := by
                                                  rw [hUnf]; rfl
                                                simp only [beq_self_eq_true, ↓reduceIte] at hFlt hCL hEqPix ⊢
                                                simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                                exact hEqPix
                                              · have hInCoords : (List.range v0.shape.length).map
                                                    (fun i => if i == 3 then localAx
                                                      else (unflatten ((List.range v0.shape.length).map fun i =>
                                                        if i == 3 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
                                                        else v0.shape.getD i 0)
                                                        (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                    [0, ch.val, r.val, localAx] := by
                                                  rw [hUnf, hv0ShLen]; rfl
                                                have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                    if i == 3 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
                                                    else v0.shape.getD i 0)
                                                    (flatIdx4D outDims ch.val r.val col.val)).getD 3 0 = col.val := by
                                                  rw [hUnf]; rfl
                                                simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hFlt hCL hEqPix ⊢
                                                simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                                exact hEqPix
                                          · intro v hv; exact hMemIn v hv
                                        · cases hEvCat
                              · simp only [hCatCond] at hext; cases hext
                          · simp only [hHwAx] at hext; cases hext
                  | reduce op axes keepDims eps =>
                    simp only [hOp] at hext hopEval
                    by_cases hdtype : (outTy.dtype != .fp16) = true
                    · rw [ite_eq_left_of_eq_true (h := eq_true hdtype)] at hext; cases hext
                    · rw [ite_eq_right_of_eq_false (h := eq_false hdtype)] at hext
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact hOutLt
                          · exact hShapeLt p hm'
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        cases hKeep : keepDims with
                        | false => simp [hKeep] at hext
                        | true =>
                          simp only [hKeep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                          cases hInList : nd.inputs.toList with
                          | nil => simp [hInList] at hext
                          | cons inId inRest =>
                            cases inRest with
                            | cons _ _ => simp [hInList] at hext
                            | nil =>
                              cases hAx : parseCoreReduceAxes? axes with
                              | none => simp [hInList, hAx] at hext
                              | some axTriple =>
                                rcases axTriple with ⟨rc, rh, rw⟩
                                simp only [hInList, hAx] at hext hlu
                                cases hinSh : lookupShape sEnv inId with
                                | none => simp [hinSh] at hext
                                | some inDims =>
                                  simp only [hinSh] at hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu; cases hlu
                                  have hinPos := lookupShape_pos hall hinSh
                                  have hInLt : inId < synthBase := hLookupLt inId inDims hinSh
                                  have hpX : parseDims4DList? txVal.shape = some inDims := by
                                    rw [htxSh]; exact parseDims4DList_of_pos hinPos
                                  change coreFp16EvalCompute (.reduce op axes true eps) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, evalCoreReduceVal, Bool.not_true, hBneFp16,
                                    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpX, hdims, hAx] at hopEval
                                  rw [dite_eq_left_of_eq_true (eq_true htxSh)] at hopEval
                                  unfold evalCoreReduceTensor? at hopEval
                                  by_cases hBadOut : (outDims.c != (if rc then 1 else inDims.c) ||
                                      outDims.h != (if rh then 1 else inDims.h) ||
                                      outDims.w != (if rw then 1 else inDims.w)) = true
                                  · simp [hBadOut] at hext
                                  · simp only [hBadOut, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                    by_cases hPePath : (rw || inDims.w == 1) = true
                                    · simp only [hPePath, ↓reduceIte] at hext hopEval
                                      by_cases hPeOk : (decide (inDims.c ≤ 65535) && decide (inDims.h ≤ 65535) &&
                                          decide (inDims.w ≤ 65535) && (!op.usesEps ||
                                            (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)))) = true
                                      · simp only [hPeOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hPeOk, ↓reduceIte, Option.map_some, Option.some.injEq,
                                          List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          rw [hv]; simp [hinSh]
                                      · rw [ite_eq_right_of_eq_false (h := eq_false hPeOk)] at hext; cases hext
                                    · simp only [hPePath, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                      by_cases hNeC : (rc && !rh && !rw && decide (inDims.w > 1)) = true
                                      · simp only [hNeC, ↓reduceIte] at hext hopEval
                                        by_cases hSup : op.isNeChannelSupported = true
                                        · simp only [hSup, ↓reduceIte] at hext hopEval
                                          have finishNeChan : ∀ (nKind : NeChannelReduceKind),
                                              (if inDims.c ≤ 65535 then
                                                some ([DagAneNode.neChannelReduce inId outId inDims outDims nKind],
                                                  (outId, outDims) :: sEnv, constEnv, mat, nextSynthId)
                                               else none) = some (cNodes1, sEnv', constEnv', mat', nextSynthId') →
                                              Option.map (fun outT => [tensorToTensorVal outDims outT])
                                                (if inDims.c ≤ 65535 then
                                                  some (fun _ r col =>
                                                    evalNeChannelReducePixel inDims.c nKind
                                                      (fun ch y x =>
                                                        if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                          tensorValToTensor inDims txVal htxSh ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                        else 0x0000)
                                                      r.val col.val)
                                                 else none) = some [tyVal] →
                                              ∃ cEnvExt' : Env UInt16,
                                                nextSynthId ≤ nextSynthId' ∧
                                                (∀ p ∈ sEnv', p.1 < synthBase) ∧
                                                (∀ p ∈ sEnv', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
                                                CoreEnvTyped sEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                CoreConstEnvTyped constEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
                                                (∀ v < synthBase, cEnvExt' v = bindOutputs cEnv [(outId, outTy)] [tyVal] v) ∧
                                                (∀ v d, lookupShape sEnv v = some d → bindOutputs cEnv [(outId, outTy)] [tyVal] v = cEnv v) ∧
                                                (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                                                (∀ v d, lookupShape sEnv v = some d → lookupShape sEnv' v = some d) ∧
                                                (∀ cn ∈ cNodes1,
                                                  CoreNodeSatisfied cEnvExt' cn ∧
                                                  cn.outId < nextSynthId' ∧
                                                  (cn.outId < synthBase → (lookupShape sEnv' cn.outId).isSome = true) ∧
                                                  (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupShape sEnv' v).isSome = true))) := by
                                            intro nKind hextN hopN
                                            by_cases hcLim : inDims.c ≤ 65535
                                            · simp only [hcLim, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextN
                                              rcases hextN with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                              simp only [hcLim, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                List.cons.injEq, and_true] at hopN
                                              refine finishSingle outDims (.neChannelReduce inId outId inDims outDims nKind) houtPos htySh rfl ?_ ?_
                                              · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                                · rw [hPresS inId inDims hinSh]; exact htxEnv
                                                · simp [Env.set]
                                                · subst hopN; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                              · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                rw [hv]; simp [hinSh]
                                            · simp [hcLim] at hextN
                                          cases op with
                                          | max => exact finishNeChan .max hext hopEval
                                          | min => exact finishNeChan .min hext hopEval
                                          | sum => exact finishNeChan (.sum 0x3c00) hext hopEval
                                          | mean =>
                                            by_cases hcMean : inDims.c ≤ 16384
                                            · simp only [hcMean, ↓reduceIte] at hext hopEval
                                              exact finishNeChan (.sum (invF16 inDims.c)) hext hopEval
                                            · simp [hcMean] at hext
                                          | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare =>
                                            simp [Pool.ReduceOp.isNeChannelSupported] at hSup
                                        · simp only [hSup, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                          by_cases hcLim : inDims.c ≤ 65535
                                          · simp only [hcLim, ↓reduceIte] at hext hopEval
                                            have hTxExt1 : Env.set cEnvExt outId tyVal inId = some txVal := by
                                              rw [hExtAgree1 inId hInLt, hPresS inId inDims hinSh]; exact htxEnv
                                            have hNeLt : ∀ {a b : ValueId}, a < b → (a == b) = false :=
                                              fun h => beq_false_of_ne (Nat.ne_of_lt h)
                                            have hBaseLt1 : synthBase < nextSynthId + 1 :=
                                              Nat.lt_succ_of_le hBaseLe
                                            have hBaseLt2 : synthBase < nextSynthId + 2 :=
                                              Nat.lt_trans hBaseLt1 (Nat.lt_succ_self _)
                                            have hBaseLt3 : synthBase < nextSynthId + 3 :=
                                              Nat.lt_trans hBaseLt2 (Nat.lt_succ_self _)
                                            have hInLt0 : inId < nextSynthId := Nat.lt_of_lt_of_le hInLt hBaseLe
                                            have hInLt1 : inId < nextSynthId + 1 := Nat.lt_trans hInLt0 (Nat.lt_succ_self _)
                                            have hInLt2 : inId < nextSynthId + 2 := Nat.lt_trans hInLt1 (Nat.lt_succ_self _)
                                            have hInLt3 : inId < nextSynthId + 3 := Nat.lt_trans hInLt2 (Nat.lt_succ_self _)
                                            have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hBaseLe
                                            have hOutLt1 : outId < nextSynthId + 1 := Nat.lt_trans hOutLt0 (Nat.lt_succ_self _)
                                            have hOutLt2 : outId < nextSynthId + 2 := Nat.lt_trans hOutLt1 (Nat.lt_succ_self _)
                                            have hOutLt3 : outId < nextSynthId + 3 := Nat.lt_trans hOutLt2 (Nat.lt_succ_self _)
                                            have hLt01 : nextSynthId < nextSynthId + 1 := Nat.lt_succ_self _
                                            have hLt12 : nextSynthId + 1 < nextSynthId + 2 := Nat.lt_succ_self _
                                            have hLt23 : nextSynthId + 2 < nextSynthId + 3 := Nat.lt_succ_self _
                                            have hLt02 : nextSynthId < nextSynthId + 2 := Nat.lt_trans hLt01 hLt12
                                            have hLt03 : nextSynthId < nextSynthId + 3 := Nat.lt_trans hLt02 hLt23
                                            have hLt13 : nextSynthId + 1 < nextSynthId + 3 := Nat.lt_trans hLt12 hLt23
                                            have hGe0 : synthBase ≤ nextSynthId := hBaseLe
                                            have hGe1 : synthBase ≤ nextSynthId + 1 := Nat.le_trans hBaseLe (Nat.le_succ _)
                                            have hGe2 : synthBase ≤ nextSynthId + 2 := Nat.le_trans hGe1 (Nat.le_succ _)
                                            let tx := tensorValToTensor inDims txVal htxSh
                                            let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tx ch r col)
                                            let tvSq := tensorToTensorVal inDims tSq
                                            let envBase := Env.set cEnvExt outId tyVal
                                            have finishRsqrt : ∀ (rKind : NeChannelReduceKind),
                                                (match extractNeActOp? (.lut (.rsqrt 0.0)) with
                                                 | none => none
                                                 | some actOp =>
                                                   let vSq := nextSynthId
                                                   let vRd := nextSynthId + 1
                                                   if (eps &&& 0x7fff) == 0 then
                                                     some ([.unary inId vSq inDims .peSquare,
                                                            .neChannelReduce vSq vRd inDims outDims rKind,
                                                            .unary vRd outId outDims (.neAct actOp)],
                                                           (outId, outDims) :: sEnv, constEnv, mat, nextSynthId + 2)
                                                   else
                                                     let vPre := nextSynthId + 2
                                                     some ([.unary inId vSq inDims .peSquare,
                                                            .neChannelReduce vSq vRd inDims outDims rKind,
                                                            .unary vRd vPre outDims (.peChain none (some eps) none),
                                                            .unary vPre outId outDims (.neAct actOp)],
                                                           (outId, outDims) :: sEnv, constEnv, mat, nextSynthId + 3)) =
                                                  some (cNodes1, sEnv', constEnv', mat', nextSynthId') →
                                                Option.map (fun outT => [tensorToTensorVal outDims outT])
                                                  (match extractNeActOp? (.lut (.rsqrt 0.0)) with
                                                   | none => none
                                                   | some actOp =>
                                                     let readSq (ch y x : Nat) : UInt16 :=
                                                       if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                         tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                       else 0x0000
                                                     let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                       evalNeChannelReducePixel inDims.c rKind readSq r.val col.val
                                                     let tPre : Tensor UInt16 outDims :=
                                                       if (eps &&& 0x7fff) == 0 then tRd
                                                       else fun ch r col => evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
                                                     some (fun ch r col => evalDagUnaryOp (.neAct actOp) (tPre ch r col))) =
                                                  some [tyVal] →
                                                ∃ cEnvExt' : Env UInt16,
                                                  nextSynthId ≤ nextSynthId' ∧
                                                  (∀ p ∈ sEnv', p.1 < synthBase) ∧
                                                  (∀ p ∈ sEnv', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
                                                  CoreEnvTyped sEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                  CoreConstEnvTyped constEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                  CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
                                                  (∀ v < synthBase, cEnvExt' v = bindOutputs cEnv [(outId, outTy)] [tyVal] v) ∧
                                                  (∀ v d, lookupShape sEnv v = some d → bindOutputs cEnv [(outId, outTy)] [tyVal] v = cEnv v) ∧
                                                  (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                                                  (∀ v d, lookupShape sEnv v = some d → lookupShape sEnv' v = some d) ∧
                                                  (∀ cn ∈ cNodes1,
                                                    CoreNodeSatisfied cEnvExt' cn ∧
                                                    cn.outId < nextSynthId' ∧
                                                    (cn.outId < synthBase → (lookupShape sEnv' cn.outId).isSome = true) ∧
                                                    (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupShape sEnv' v).isSome = true))) := by
                                              intro rKind hextR hopR
                                              cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with
                                              | none => simp [hAct] at hextR
                                              | some actOp =>
                                                simp only [hAct] at hextR hopR
                                                let readSq (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c rKind readSq r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                by_cases hEps0 : ((eps &&& 0x7fff) == 0) = true
                                                · simp only [hEps0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextR
                                                  rcases hextR with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                  simp only [hEps0, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                    List.cons.injEq, and_true] at hopR
                                                  let cEnvExt' := Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd
                                                  have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                    exact hPresSynth1 v hlo hhi
                                                  refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                    coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                    (fun v hv => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                      exact hExtAgree1 v hv),
                                                    hPresS, hPresSynR,
                                                    hPresShape outDims, ?_⟩
                                                  intro cn0 hm
                                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                  rcases hm with rfl | rfl | rfl
                                                  · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                      hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hInLt2, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvSq, tvRd, rfl, rfl, ?_, ?_, fun ch r col => by
                                                        dsimp only [tvSq, tvRd]
                                                        simp only [tensorValToTensor_tensorToTensorVal, tRd, readSq]⟩,
                                                      hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvRd, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                        subst hopR
                                                        rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                      hOutLt2, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                · simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextR
                                                  rcases hextR with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                  simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                    List.cons.injEq, and_true] at hopR
                                                  let tPre : Tensor UInt16 outDims := fun ch r col =>
                                                    evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
                                                  let tvPre := tensorToTensorVal outDims tPre
                                                  let cEnvExt' := Env.set (Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd) (nextSynthId + 2) tvPre
                                                  have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_trans hhi hLt02),
                                                      hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                    exact hPresSynth1 v hlo hhi
                                                  refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                    coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                    (fun v hv => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe2),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                      exact hExtAgree1 v hv),
                                                    hPresS, hPresSynR,
                                                    hPresShape outDims, ?_⟩
                                                  intro cn0 hm
                                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                  rcases hm with rfl | rfl | rfl | rfl
                                                  · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                      hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hInLt3, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hInLt2, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvSq, tvRd, rfl, rfl, ?_, ?_, fun ch r col => by
                                                        dsimp only [tvSq, tvRd]
                                                        simp only [tensorValToTensor_tensorToTensorVal, tRd, readSq]⟩,
                                                      hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvRd, tvPre, rfl, rfl, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                      hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvPre, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                        subst hopR
                                                        rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                      hOutLt3, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2)⟩⟩
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt2, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            cases op with
                                            | rsqrtMeanSquare =>
                                              have hEqRM : (Pool.ReduceOp.rsqrtMeanSquare == Pool.ReduceOp.rsqrtMeanSquare) = true := rfl
                                              simp only [hEqRM, ↓reduceIte] at hext hopEval
                                              by_cases hBadR : (!(f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)) ||
                                                  (true && decide (inDims.c > 16384))) = true
                                              · rw [ite_eq_left_of_eq_true (h := eq_true hBadR)] at hext; cases hext
                                              · rw [ite_eq_right_of_eq_false (h := eq_false hBadR)] at hext hopEval
                                                exact finishRsqrt (.sum (invF16 inDims.c)) hext hopEval
                                            | rsqrtSumSquare =>
                                              have hNeRS : (Pool.ReduceOp.rsqrtSumSquare == Pool.ReduceOp.rsqrtMeanSquare) = false := rfl
                                              simp only [hNeRS, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                              by_cases hBadR : (!(f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)) ||
                                                  (false && decide (inDims.c > 16384))) = true
                                              · rw [ite_eq_left_of_eq_true (h := eq_true hBadR)] at hext; cases hext
                                              · rw [ite_eq_right_of_eq_false (h := eq_false hBadR)] at hext hopEval
                                                exact finishRsqrt (.sum 0x3c00) hext hopEval
                                            | sumSquare =>
                                              simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                              rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                              simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                              let cEnvExt' := Env.set envBase nextSynthId tvSq
                                              have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                simp only [cEnvExt', Env.set, hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                exact hPresSynth1 v hlo hhi
                                              refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                                coreMatStateValid_mono (Nat.le_succ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                (fun v hv => by
                                                  simp only [cEnvExt', Env.set,
                                                    hNeLt (Nat.lt_of_lt_of_le hv hBaseLe), Bool.false_eq_true, ↓reduceIte]
                                                  exact hExtAgree1 v hv),
                                                hPresS, hPresSynR,
                                                hPresShape outDims, ?_⟩
                                              intro cn0 hm
                                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                              rcases hm with rfl | rfl
                                              · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                    rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                  hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                    exact ⟨hInLt1, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                · simp only [cEnvExt', Env.set, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                              · refine ⟨⟨tvSq, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                    subst hopEval
                                                    dsimp only [tvSq]
                                                    simp only [tensorValToTensor_tensorToTensorVal]
                                                    rfl⟩,
                                                  hOutLt1, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                    exact ⟨hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | l2 =>
                                              cases hAct : extractNeActOp? (.lut .sqrt) with
                                              | none => simp [hAct] at hext
                                              | some actOp =>
                                                simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                let readSq (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c (.sum 0x3c00) readSq r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                let cEnvExt' := Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd
                                                have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                  simp only [cEnvExt', Env.set,
                                                    hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                  exact hPresSynth1 v hlo hhi
                                                refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                  coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                  (fun v hv => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                    exact hExtAgree1 v hv),
                                                  hPresS, hPresSynR,
                                                  hPresShape outDims, ?_⟩
                                                intro cn0 hm
                                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                rcases hm with rfl | rfl | rfl
                                                · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                      rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                    hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hInLt2, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                  · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvSq, tvRd, rfl, rfl, ?_, ?_, fun ch r col => by
                                                      dsimp only [tvSq, tvRd]
                                                      simp only [tensorValToTensor_tensorToTensorVal, tRd, readSq]⟩,
                                                    hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvRd, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                      subst hopEval
                                                      rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                    hOutLt2, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | invSum =>
                                              cases hAct : extractNeActOp? (.lut .inverse) with
                                              | none => simp [hAct] at hext
                                              | some actOp =>
                                                simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                let readIn (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c (.sum 0x3c00) readIn r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                let cEnvExt' := Env.set envBase nextSynthId tvRd
                                                have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                  simp only [cEnvExt', Env.set, hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                  exact hPresSynth1 v hlo hhi
                                                refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                                  coreMatStateValid_mono (Nat.le_succ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                  (fun v hv => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                    exact hExtAgree1 v hv),
                                                  hPresS, hPresSynR,
                                                  hPresShape outDims, ?_⟩
                                                intro cn0 hm
                                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                rcases hm with rfl | rfl
                                                · refine ⟨⟨txVal, tvRd, htxSh, rfl, ?_, ?_, fun ch r col =>
                                                      tensorToTensorVal_data_flatIdx4D outDims tRd ch r col⟩,
                                                    hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hInLt1, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvRd, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                      subst hopEval
                                                      rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                    hOutLt1, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | sum | mean | max | min | l1 => simp at hext
                                          · simp [hcLim] at hext
                                      · simp [hNeC] at hext
                  | reshape targetShape =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hOutD : parseDims4D? outTy.shape with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons inId rIn =>
                          cases rIn with
                          | cons _ _ => simp [hInL] at hext
                          | nil =>
                            simp only [hInL] at hext hlu
                            cases hlsIn : lookupShape sEnv inId with
                            | none => simp [hlsIn] at hext
                            | some inDims =>
                              cases hTd : parseDims4D? targetShape with
                              | none => simp [hlsIn, hTd] at hext
                              | some targetD =>
                                simp only [hlsIn, hTd] at hext
                                split at hext
                                · rename_i hCond
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                  have hTdEq : targetD = outDims := tensorDims_eq_of_beq hCond.1
                                  have hCntEq : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := hCond.2
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                  obtain ⟨houtSh, houtPos⟩ := parseDims4D_props hOutD
                                  have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                                  obtain ⟨txVal, hTxEnv, hTxSh⟩ := htyped inId inDims hlsIn
                                  have hinPos := lookupShape_pos hall hlsIn
                                  simp only [lookupAll, hTxEnv] at hlu
                                  cases hlu
                                  have hEvalResh : evalReshape targetShape txVal = some tyVal := by
                                    simp only [coreFp16Sem, mkCoreSemantics] at hopEval
                                    cases hr : evalReshape targetShape txVal with
                                    | none => simp [hr] at hopEval
                                    | some t => simp [hr] at hopEval; exact congrArg some hopEval
                                  have hPix := evalReshape_pixel_eq hinPos hCntEq hTxSh htySh hEvalResh
                                  exact finishSingle outDims (.reshape inId outId inDims outDims false) houtPos htySh rfl
                                    ⟨hinPos, hCntEq, txVal, tyVal, hTxSh, htySh,
                                      by rw [hPresS inId inDims hlsIn]; exact hTxEnv,
                                      by simp [Env.set], fun ch r col => by
                                        simp only [Bool.false_eq_true, ↓reduceIte]
                                        exact hPix ch r col⟩
                                    (fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; simp [hlsIn])
                                · cases hext
                  | transpose perm =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hOutD : parseDims4D? outTy.shape with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons inId rIn =>
                          cases rIn with
                          | cons _ _ => simp [hInL] at hext
                          | nil =>
                            simp only [hInL] at hext hlu
                            cases hlsIn : lookupShape sEnv inId with
                            | none => simp [hlsIn] at hext
                            | some inDims =>
                              simp only [hlsIn] at hext
                              split at hext
                              · rename_i hCond
                                simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                rcases hCond with ⟨⟨⟨⟨⟨hSz, h0⟩, hV⟩, hOc⟩, hOh⟩, hOw⟩
                                simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                obtain ⟨houtSh, houtPos⟩ := parseDims4D_props hOutD
                                have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                                obtain ⟨txVal, hTxEnv, hTxSh⟩ := htyped inId inDims hlsIn
                                simp only [lookupAll, hTxEnv] at hlu
                                cases hlu
                                have hEvalTr : evalTranspose perm txVal = some tyVal := by
                                  simp only [coreFp16Sem, mkCoreSemantics] at hopEval
                                  cases ht : evalTranspose perm txVal with
                                  | none => simp [ht] at hopEval
                                  | some t => simp [ht] at hopEval; exact congrArg some hopEval
                                have hPix := evalTranspose_pixel_eq hTxSh htySh hSz h0 hV hOc hOh hOw hEvalTr
                                exact finishSingle outDims (.transpose inId outId inDims outDims perm) houtPos htySh rfl
                                  ⟨txVal, tyVal, hTxSh, htySh,
                                    by rw [hPresS inId inDims hlsIn]; exact hTxEnv,
                                    by simp [Env.set], hPix⟩
                                  (fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; simp [hlsIn])
                              · cases hext
                  | matmul trA trB scaleBits =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hNotFp16
                      have hFp16 : outTy.dtype = DType.fp16 := by
                        cases hd : outTy.dtype with
                        | fp16 => rfl
                        | _ => rw [hd] at hNotFp16; exact absurd rfl hNotFp16
                      cases hOutD : parseDims4D? outTy.shape with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons aId r1 =>
                          cases r1 with
                          | nil => simp [hInL] at hext
                          | cons bId r2 =>
                            cases r2 with
                            | cons _ _ => simp [hInL] at hext
                            | nil =>
                              simp only [hInL] at hext hlu
                              cases hlsA : lookupShape sEnv aId with
                              | none => simp [hlsA] at hext
                              | some aDims =>
                                cases hlsB : lookupShape sEnv bId with
                                | none => simp [hlsA, hlsB] at hext
                                | some bDims =>
                                  simp only [hlsA, hlsB] at hext
                                  cases hMode : parseCoreMatmulMode? trA trB scaleBits aDims bDims outDims with
                                  | none => simp [hMode] at hext
                                  | some tup =>
                                    rcases tup with ⟨is4D, heads, m, k, n⟩
                                    simp only [hMode, Option.some.injEq, Prod.mk.injEq] at hext
                                    rcases hext with ⟨hNodesEq, rfl, rfl, rfl, hNextEq⟩
                                    obtain ⟨houtSh, houtPos⟩ := parseDims4D_props hOutD
                                    have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                                    obtain ⟨taVal, hAEnv, hASh⟩ := htyped aId aDims hlsA
                                    obtain ⟨tbVal, hBEnv, hBSh⟩ := htyped bId bDims hlsB
                                    have haPos := lookupShape_pos hall hlsA
                                    have hbPos := lookupShape_pos hall hlsB
                                    have hALt : aId < synthBase := hLookupLt aId aDims hlsA
                                    have hBLt : bId < synthBase := hLookupLt bId bDims hlsB
                                    simp only [lookupAll, hAEnv, hBEnv] at hlu
                                    cases hlu
                                    have hEvalMm : evalCoreMatmulVal trA trB scaleBits taVal tbVal outTy = some [tyVal] := by
                                      simpa [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute] using hopEval
                                    let envBase := Env.set cEnvExt outId tyVal
                                    have hAEnvBase : envBase aId = some taVal := by
                                      dsimp only [envBase]; rw [hExtAgree1 aId hALt, hPresS aId aDims hlsA]; exact hAEnv
                                    have hBEnvBase : envBase bId = some tbVal := by
                                      dsimp only [envBase]; rw [hExtAgree1 bId hBLt, hPresS bId bDims hlsB]; exact hBEnv
                                    have hOutEnvBase : envBase outId = some tyVal := by simp [envBase, Env.set]
                                    obtain ⟨cEnvExt', hNextLe, hPresBase, hMmSat⟩ :=
                                      buildCoreMatmulDagNodes_sound haPos hbPos hASh hBSh htySh ⟨hFp16, hOutD⟩
                                        hMode hEvalMm hBaseLe hALt hBLt hOutLt hAEnvBase hBEnvBase hOutEnvBase
                                    have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                      rcases List.mem_cons.mp hm with rfl | hm'
                                      · exact hOutLt
                                      · exact hShapeLt p hm'
                                    have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := fun p hm => by
                                      rcases List.mem_cons.mp hm with rfl | hm'
                                      · exact houtPos
                                      · exact hall p hm'
                                    have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                                      intro v d hlv; unfold lookupShape at hlv
                                      by_cases heq : outId == v
                                      · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                                        exact ⟨tyVal, by simp [Env.set], htySh⟩
                                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                                        rw [hPresS v d hlv]; exact htyped v d hlv
                                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                                    have hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v := fun v hv => by
                                      rw [hPresBase v (Nat.lt_of_lt_of_le hv hBaseLe)]; exact hExtAgree1 v hv
                                    have hPresSynth' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                      rw [hPresBase v hhi]; exact hPresSynth1 v hlo hhi
                                    refine ⟨cEnvExt', hNextEq ▸ hNextLe, hShapeLt', hall', hTyped', hCTyped',
                                      coreMatStateValid_mono (hNextEq ▸ hNextLe) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth' hMatValid,
                                      hAgree', hPresS, hPresSynth', hPresShape outDims, fun cn hcn => ?_⟩
                                    have ⟨hSubSat, hOutLt', hOutBase, hInsProps⟩ := hMmSat cn (hNodesEq ▸ hcn)
                                    have hCoreSat : CoreNodeSatisfied cEnvExt' cn := by
                                      cases cn with
                                      | reshape _ _ _ _ _ => exact hSubSat
                                      | matmulTr _ _ _ _ _ => exact hSubSat
                                      | neMatmul _ _ _ _ _ _ _ _ _ _ => exact hSubSat
                                      | matmulJoin _ _ _ _ _ _ => exact hSubSat
                                      | _ => exact False.elim hSubSat
                                    refine ⟨hCoreSat, hNextEq ▸ hOutLt', fun hlt => by
                                        rw [hOutBase hlt]; simp [lookupShape],
                                      fun v hv => let ⟨hvLt, hvBase⟩ := hInsProps v hv
                                        ⟨hNextEq ▸ hvLt, fun hlt => by
                                          rcases hvBase hlt with hEqA | hEqB
                                          · rw [hEqA, hPresShape outDims aId aDims hlsA]; rfl
                                          · rw [hEqB, hPresShape outDims bId bDims hlsB]; rfl⟩⟩
                  | dequantize _ =>
                    simp only [hOp] at hext
                    split at hext
                    · cases hext
                    · split at hext <;> cases hext
            · cases hev

theorem evalCoreNodes_satisfies :
    ∀ {synthBase nextSynthId nextSynthIdFinal : ValueId}
      {sEnv sEnvFinal : List (ValueId × TensorDims)} {constEnv constEnvFinal : CoreConstEnv}
      {mat matFinal : CoreMatState}
      {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode} {cEnv cEnvFinal cEnvExt : Env UInt16},
      synthBase ≤ nextSynthId →
      (∀ nd ∈ rawNodes, maxGraphNodeValueId nd < synthBase) →
      (∀ p ∈ sEnv, p.1 < synthBase) →
      (∀ p ∈ sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) →
      CoreEnvTyped sEnv cEnv →
      CoreConstEnvTyped constEnv cEnv →
      CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat →
      (∀ v < synthBase, cEnvExt v = cEnv v) →
      extractCoreDagNodes sEnv constEnv mat nextSynthId rawNodes =
        some (cNodes, sEnvFinal, constEnvFinal, matFinal, nextSynthIdFinal) →
      evalNodes coreFp16Sem cEnv rawNodes = some cEnvFinal →
      ∃ cEnvExtFinal : Env UInt16,
        (∀ v < synthBase, cEnvExtFinal v = cEnvFinal v) ∧
        (∀ v d, lookupShape sEnv v = some d → cEnvFinal v = cEnv v) ∧
        (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v) ∧
        (∀ cn ∈ cNodes, CoreNodeSatisfied cEnvExtFinal cn)
  | _, _, _, _, _, _, _, _, _, [], _, _, _, cEnvExt, _, _, _, _, _, _, _, hExtAgree, hext, hev => by
    cases hext; cases hev
    exact ⟨cEnvExt, hExtAgree, (fun _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ hm => by cases hm)⟩
  | synthBase, nextSynthId, nextSynthIdFinal, sEnv, sEnvFinal, constEnv, constEnvFinal, mat, matFinal,
    nd :: rest, cNodes, cEnv, cEnvFinal, cEnvExt, hBaseLe, hNdsLt, hShapeLt, hall, htyped, hctyped, hMatValid, hExtAgree, hext, hev => by
    unfold extractCoreDagNodes at hext
    cases h1 : extractCoreDagNode sEnv constEnv mat nextSynthId nd with
    | none => simp [h1] at hext
    | some quint1 =>
      rcases quint1 with ⟨cNodes1, sEnv', constEnv', mat', nextSynthId'⟩
      simp only [h1] at hext
      cases h2 : extractCoreDagNodes sEnv' constEnv' mat' nextSynthId' rest with
      | none => simp [h2] at hext
      | some quint2 =>
        rcases quint2 with ⟨cRest, sEnvF, constEnvF, matF, nextSynthF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl⟩
        unfold evalNodes at hev
        cases hev1 : evalNode coreFp16Sem cEnv nd with
        | none => simp [hev1] at hev
        | some cEnv' =>
          simp only [hev1] at hev
          obtain ⟨cEnvExt', hNextLe, hShapeLt', hall', htyped', hctyped', hMatValid', hAgree', hPresS1, hPresSynth1,
            hPresShape1, hSat1⟩ :=
            extractCoreDagNode_step hBaseLe (hNdsLt nd (List.mem_cons_self ..)) hShapeLt hall htyped hctyped
              hMatValid hExtAgree h1 hev1
          obtain ⟨cEnvExtFinal, hAgreeFinal, hPresS2, hPresSynth2, hSatRest⟩ :=
            evalCoreNodes_satisfies (Nat.le_trans hBaseLe hNextLe)
              (fun m hm => hNdsLt m (List.mem_cons_of_mem _ hm))
              hShapeLt' hall' htyped' hctyped' hMatValid' hAgree' h2 hev
          have hPresAll : ∀ v d, lookupShape sEnv v = some d → cEnvFinal v = cEnv v := fun v d hlv =>
            (hPresS2 v d (hPresShape1 v d hlv)).trans (hPresS1 v d hlv)
          have hPresSynthAll : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v := fun v hlo hhi =>
            (hPresSynth2 v hlo (Nat.lt_of_lt_of_le hhi hNextLe)).trans (hPresSynth1 v hlo hhi)
          refine ⟨cEnvExtFinal, hAgreeFinal, hPresAll, hPresSynthAll, ?_⟩
          intro cn0 hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · obtain ⟨hsat0, houtLt, houtShape, hinProps⟩ := hSat1 cn0 hm1
            have hAgreeVal : ∀ v, v < nextSynthId' → (v < synthBase → (lookupShape sEnv' v).isSome = true) →
                cEnvExtFinal v = cEnvExt' v := by
              intro v hvLt hvSh
              by_cases hlt : v < synthBase
              · rw [hAgreeFinal v hlt, hAgree' v hlt]
                have hs := hvSh hlt
                cases hlv : lookupShape sEnv' v with
                | none => simp [hlv] at hs
                | some dv => exact hPresS2 v dv hlv
              · exact hPresSynth2 v (Nat.le_of_not_lt hlt) hvLt
            exact coreNodeSatisfied_of_agree hsat0
              (hAgreeVal cn0.outId houtLt houtShape)
              (fun v hv => let ⟨h1, h2⟩ := hinProps v hv; hAgreeVal v h1 h2)
          · exact hSatRest cn0 hm2


end Vane.Proofs.V2
