module

public import Vane.Proofs.LayoutLift.SoundInv
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.LayoutLift.Compute
import Vane.Proofs.LayoutLift.Helpers
import Vane.Proofs.LayoutLift.WellFormed

public section

/-!
# Step Soundness — StepSoundRest.lean (`Vane.Proofs.LayoutLift.StepSoundRest`)

Per-op `layoutLiftStep` soundness helpers for the non-matmul branch.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem layoutLiftStep_sound_none_concat {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
    (axis) (hOpEq : nd.op = .concat axis)
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    let st' := layoutLiftStep wantsCF st nd
    ∃ newNds envLift',
      st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
      evalNodes sem envLift newNds = some envLift' ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
  dsimp only
  unfold layoutLiftStep
  cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some tup => rw [hMatch] at hNone; simp at hNone
  | none =>
    obtain ⟨envLift1, hEvNdLift, hBase⟩ := liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    have hKeepOnly : ∀ (stFinal : LayoutLiftState),
        stFinal.revNodes = nd :: st.revNodes →
        LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
        ∃ newNds envLift',
          stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
          evalNodes sem envLift newNds = some envLift' ∧
          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal :=
      fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩
    have hBaseDone := hKeepOnly _ rfl hBase
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase hBaseDone ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase hBaseDone ⊢
    let stBase : LayoutLiftState := {
      st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes
    }
    have hBase' : LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stBase := hBase
    have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
      intro v hv
      obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
      exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
        validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
          (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
    have hPresOrig1 : ∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v :=
      fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
    cases hOp : nd.op with
    | concat axis =>
      cases axis with
      | zero => exact hBaseDone
      | succ a1 => cases a1 with
        | zero => exact hBaseDone
        | succ a2 => cases a2 with
          | zero => exact hBaseDone
          | succ a3 => cases a3 with
            | succ _ => exact hBaseDone
            | zero =>
              cases hInL : nd.inputs.toList with
              | nil => exact hBaseDone
              | cons firstId restIds =>
                cases hOutL : nd.outputs.toList with
                | nil => exact hBaseDone
                | cons out0 restOut =>
                  cases restOut with
                  | cons _ _ => exact hBaseDone
                  | nil =>
                    rcases out0 with ⟨outId, outTy⟩
                    simp only [Nat.zero_add, Nat.reduceAdd]
                    have hHwFallback :
                        let stFin := match vidMapGet stBase.trHWChunkMap firstId with
                          | some (vSrc, c, w, s, 0, endOff0) =>
                            match outTy.shape.toList with
                            | [1, cO, wO, sO] =>
                              if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
                                 cO == c && wO == w && sO == s &&
                                 0 < endOff0 && endOff0 <= s &&
                                 checkContigHWChunks stBase.trHWChunkMap vSrc c w s restIds endOff0 then
                                let idNode : IRNode CoreOp := {
                                  name := s!"{nd.name}_id"
                                  op := .reshape #[1, c, w, s]
                                  inputs := #[vSrc]
                                  outputs := #[(outId, outTy)]
                                }
                                { st with tyMap := tyM, staticMap := stM, revNodes := idNode :: st.revNodes }
                              else stBase
                            | _ => stBase
                          | _ => stBase
                        ∃ newNds envLift',
                          stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                          evalNodes sem envLift newNds = some envLift' ∧
                          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                      dsimp only [stBase]
                      split
                      · rename_i vSrc c w s endOff0 hHw
                        split
                        · rename_i cO wO sO hOSh
                          split
                          · rename_i hCond
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                            rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hc⟩, hw⟩, hs⟩, hcO⟩, hwO⟩, hsO⟩, _⟩, _⟩, hChk⟩
                            obtain ⟨_, hValSrc, tSrc, tCh0, hEnvSrc, hEnvCh0, hChRel0⟩ :=
                              hInv.trHWChunkSound firstId vSrc c w s 0 endOff0 hHw
                            obtain ⟨tsRest, hLuRest, hContigRest⟩ :=
                              checkContigHWChunks_spec (fun vid vSrc' c' w' s' o' e' hG =>
                                let ⟨_, _, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound vid vSrc' c' w' s' o' e' hG
                                ⟨t1, t2, h1, h2, hR⟩) hEnvSrc hChk
                            have hContig : ContigHWChunks c w s tSrc 0 (tCh0 :: tsRest) := .cons hChRel0 hContigRest
                            obtain ⟨hCatEqRsh, hRshSome⟩ :=
                              evalConcat_w3_contigHWChunks_eq_reshape hc hw hs hChRel0.2.2.2.2.2.1 hContig
                            obtain ⟨inVals, tOut, hLuL, hOpEv, hSmOut, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                            rw [hInL] at hLuL
                            have hLuAll : lookupAll envLift (firstId :: restIds) = some (tCh0 :: tsRest) := by
                              simp [lookupAll, hEnvCh0, hLuRest]
                            have hInValsEq : inVals = tCh0 :: tsRest := some_eq_of_eq_some hLuL hLuAll
                            rcases hInValsEq with rfl
                            rw [hOp, hsem.viewLaw.concat_law _ _ _ _ rfl, hCatEqRsh, hRshSome] at hOpEv
                            simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                            rcases hOpEv with rfl
                            let idNode : IRNode CoreOp := {
                              name := s!"{nd.name}_id"
                              op := .reshape #[1, c, w, s]
                              inputs := #[vSrc]
                              outputs := #[(outId, outTy)]
                            }
                            have hEvIdNd : evalNode sem envLift idNode = some envLift1 := by
                              rw [hEnvL1]
                              exact evalNode_single (inVals := [tSrc]) rfl
                                (by dsimp only [idNode]; simp [lookupAll, hEnvSrc])
                                (by rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRshSome]; rfl)
                                (by simpa [shapesMatch] using hSmOut)
                            refine ⟨[idNode], envLift1, by simp [idNode], by simp [evalNodes, hEvIdNd], ?_⟩
                            exact {
                              nextGe := hBase'.nextGe
                              origLt := hBase'.origLt
                              agreeOrig := hBase'.agreeOrig
                              tySound := hBase'.tySound
                              staticSound := hBase'.staticSound
                              cfSound := hBase'.cfSound
                              tr0321Sound := hBase'.tr0321Sound
                              sliceSound := hBase'.sliceSound
                              trChunkSound := hBase'.trChunkSound
                              qkvViewSound := hBase'.qkvViewSound
                              tr0132Sound := hBase'.tr0132Sound
                              sliceH2Sound := hBase'.sliceH2Sound
                              trHWChunkSound := hBase'.trHWChunkSound
                            }
                          · exact hBaseDone
                        · exact hBaseDone
                      · exact hBaseDone
                    cases hTc : vidMapGet st.trChunkMap firstId with
                    | none => exact hHwFallback
                    | some entry =>
                      rcases entry with ⟨v4d, off0, endOff0, d, s⟩
                      cases off0 with
                      | succ _ => exact hHwFallback
                      | zero =>
                        cases hOSh : outTy.shape.toList with
                        | nil => exact hBaseDone
                        | cons d0 r0 => cases d0 with
                          | zero => exact hBaseDone
                          | succ d0' => cases d0' with
                            | succ _ => exact hBaseDone
                            | zero => cases r0 with
                              | nil => exact hBaseDone
                              | cons sO r1 => cases r1 with
                                | nil => exact hBaseDone
                                | cons d2 r2 => cases d2 with
                                  | zero => exact hBaseDone
                                  | succ d2' => cases d2' with
                                    | succ _ => exact hBaseDone
                                    | zero => cases r2 with
                                      | nil => exact hBaseDone
                                      | cons dO r3 => cases r3 with
                                        | cons _ _ => exact hBaseDone
                                        | nil =>
                                          by_cases hCond : (outTy.dtype == .fp16 && s > 0 && d > 0 && sO == s && dO == d &&
                                              0 < endOff0 && endOff0 <= d &&
                                              checkContigTrChunks st.trChunkMap v4d d s restIds endOff0) = true
                                          · simp only [hCond, ↓reduceIte]
                                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                                            rcases hCond with ⟨⟨⟨⟨⟨⟨⟨_, hs⟩, hd⟩, hsO⟩, hdO⟩, _⟩, _⟩, hChk⟩
                                            obtain ⟨_, hVal4, t4, tTr0, hEnv4, hEnvTr0, hTcRel0⟩ :=
                                              hInv.trChunkSound firstId v4d 0 endOff0 d s hTc
                                            obtain ⟨tsRest, hLuRest, hContigRest⟩ :=
                                              checkContigTrChunks_spec (fun vid v4' o' e' d' s' hG =>
                                                let ⟨_, _, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound vid v4' o' e' d' s' hG
                                                ⟨t1, t2, h1, h2, hR⟩) hEnv4 hChk
                                            have hContig : ContigTrChunks d s t4 0 (tTr0 :: tsRest) := .cons hTcRel0 hContigRest
                                            obtain ⟨tCat, hCatEv, hTrRel⟩ := evalConcat_w3_contigTrChunks hs hd hTcRel0.2.2.2.2.1 hContig
                                            obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                            rw [hInL] at hLuL
                                            have hLuAll : lookupAll envLift (firstId :: restIds) = some (tTr0 :: tsRest) := by
                                              simp [lookupAll, hEnvTr0, hLuRest]
                                            have hInValsEq : inVals = tTr0 :: tsRest := some_eq_of_eq_some hLuL hLuAll
                                            rcases hInValsEq with rfl
                                            rw [hOp, hsem.viewLaw.concat_law _ _ _ _ rfl, hCatEv] at hOpEv
                                            simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                                            rcases hOpEv with rfl
                                            refine hKeepOnly { stBase with tr0321Map := vidMapSet st.tr0321Map outId (v4d, s, d) } rfl
                                              { hBase' with tr0321Sound := fun v v4 s' d' hGet => ?_ }
                                            by_cases heq : v = outId
                                            · subst heq
                                              by_cases hlt : v < st.tr0321Map.size
                                              · rw [vidMapGet_set_eq st.tr0321Map v (v4d, s, d) hlt] at hGet
                                                have hT := Option.some.inj hGet
                                                rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                                rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                                                refine ⟨by simp [IRNode.outputIds, hOutL],
                                                  validLiftId_mono hVal4 (Nat.le_refl _),
                                                  t4, tCat, (hPresVal1 v4d hVal4).trans hEnv4, ?_, hTrRel⟩
                                                rw [hEnvL1, bindOutputs_single_self]
                                              · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                                            · rw [vidMapGet_set_ne st.tr0321Map outId v (v4d, s, d) heq] at hGet
                                              exact hBase'.tr0321Sound v v4 s' d' hGet
                                          · simp only [ite_eq_right (fun h => absurd h hCond)]; exact hBaseDone
    | _ => rw [hOp] at hOpEq; cases hOpEq

theorem layoutLiftStep_sound_none_reshape {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
    (targetSh) (hOpEq : nd.op = .reshape targetSh)
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    let st' := layoutLiftStep wantsCF st nd
    ∃ newNds envLift',
      st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
      evalNodes sem envLift newNds = some envLift' ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
  dsimp only
  unfold layoutLiftStep
  cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some tup => rw [hMatch] at hNone; simp at hNone
  | none =>
    obtain ⟨envLift1, hEvNdLift, hBase⟩ := liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    have hKeepOnly : ∀ (stFinal : LayoutLiftState),
        stFinal.revNodes = nd :: st.revNodes →
        LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
        ∃ newNds envLift',
          stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
          evalNodes sem envLift newNds = some envLift' ∧
          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal :=
      fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩
    have hBaseDone := hKeepOnly _ rfl hBase
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase hBaseDone ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase hBaseDone ⊢
    let stBase : LayoutLiftState := {
      st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes
    }
    have hBase' : LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stBase := hBase
    have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
      intro v hv
      obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
      exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
        validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
          (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
    have hPresOrig1 : ∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v :=
      fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
    cases hOp : nd.op with
    | reshape targetSh =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              have hAfterRshSt1 : ∀ (st1 : LayoutLiftState),
                  st1.revNodes = nd :: st.revNodes →
                  st1.nextVid = st.nextVid →
                  LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                  let stFin := match targetSh.toList, outTy.shape.toList with
                    | [1, s, a, b], [1, sO, aO, bO] =>
                      if outTy.dtype == .fp16 && s > 0 && a > 0 && b > 0 && sO == s && aO == a && bO == b then
                        match vidMapGet st.cfTwin inId with
                        | some (vCF, s', f) =>
                          if s' == s && f == a * b then
                            { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, 0, a, b) }
                          else st1
                        | none =>
                          match vidMapGet st.qkvViewMap inId with
                          | some (vCF, s', f, off, a', b') =>
                            if s' == s && a' * b' == a * b then
                              { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off, a, b) }
                            else st1
                          | none => st1
                      else st1
                    | _, _ => st1
                  ∃ newNds envLift',
                    stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                    evalNodes sem envLift newNds = some envLift' ∧
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                intro st1 hSt1Rev hSt1Nv hSt1Inv
                dsimp only
                split
                · rename_i s a b sO aO bO hTShL hOShL
                  split
                  · rename_i hCond
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                    rcases hCond with ⟨⟨⟨⟨⟨⟨_, hs⟩, ha⟩, hb⟩, _⟩, _⟩, _⟩
                    have hTShEq : targetSh = #[1, s, a, b] := Array.toList_inj.mp (by simpa using hTShL)
                    cases hCf : vidMapGet st.cfTwin inId with
                    | some cEntry =>
                      rcases cEntry with ⟨vCF, s', f⟩
                      dsimp only
                      split
                      · rename_i hCfCond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hCfCond
                        rcases hCfCond with ⟨rfl, hfEq⟩
                        obtain ⟨_, hValCF, tSD, tCF, hEnvSD, hEnvCF, hSdRel⟩ := hInv.cfSound inId vCF s' f hCf
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvSD] at hLuL; rcases hLuL with rfl
                        rw [hOp, hTShEq, hsem.viewLaw.reshape_law _ _ _ _ rfl] at hOpEv
                        cases hRshEv : evalReshape #[1, s', a, b] tSD with
                        | none => rw [hRshEv] at hOpEv; cases hOpEv
                        | some t4 =>
                          rw [hRshEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                          rcases hOpEv with rfl
                          have hQvRel := qkvViewRel_of_sdcf_reshape ha hb hfEq hSdRel hRshEv
                          refine hKeepOnly _ hSt1Rev { hSt1Inv with qkvViewSound := fun v vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                          by_cases heq : v = outId
                          · subst heq
                            by_cases hlt : v < st1.qkvViewMap.size
                            · rw [vidMapGet_set_eq st1.qkvViewMap v (vCF, s', f, 0, a, b) hlt] at hGet
                              have hT := Option.some.inj hGet
                              rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                              rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                              rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                              rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                              rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                              refine ⟨by simp [IRNode.outputIds, hOutL],
                                hSt1Nv.symm ▸ validLiftId_mono hValCF (Nat.le_refl _),
                                tCF, t4, (hPresVal1 vCF hValCF).trans hEnvCF, ?_, hQvRel⟩
                              rw [hEnvL1, bindOutputs_single_self]
                            · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                          · rw [vidMapGet_set_ne st1.qkvViewMap outId v (vCF, s', f, 0, a, b) heq] at hGet
                            exact hSt1Inv.qkvViewSound v vCF' s'' f'' off'' a'' b'' hGet
                      · exact hKeepOnly st1 hSt1Rev hSt1Inv
                    | none =>
                      dsimp only
                      cases hQv : vidMapGet st.qkvViewMap inId with
                      | none => exact hKeepOnly st1 hSt1Rev hSt1Inv
                      | some qEntry =>
                        rcases qEntry with ⟨vCF, s', f, off, a', b'⟩
                        dsimp only
                        split
                        · rename_i hQvCond
                          simp only [Bool.and_eq_true, beq_iff_eq] at hQvCond
                          rcases hQvCond with ⟨rfl, hProdEq⟩
                          obtain ⟨_, hValCF, tCF, tIn, hEnvCF, hEnvIn, hQvRel0⟩ := hInv.qkvViewSound inId vCF s' f off a' b' hQv
                          obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                          rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                          rw [hOp, hTShEq, hsem.viewLaw.reshape_law _ _ _ _ rfl] at hOpEv
                          cases hRshEv : evalReshape #[1, s', a, b] tIn with
                          | none => rw [hRshEv] at hOpEv; cases hOpEv
                          | some t4 =>
                            rw [hRshEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                            rcases hOpEv with rfl
                            have hQvRel := qkvViewRel_of_reshape ha hb hProdEq.symm hQvRel0 hRshEv
                            refine hKeepOnly _ hSt1Rev { hSt1Inv with qkvViewSound := fun v vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                            by_cases heq : v = outId
                            · subst heq
                              by_cases hlt : v < st1.qkvViewMap.size
                              · rw [vidMapGet_set_eq st1.qkvViewMap v (vCF, s', f, off, a, b) hlt] at hGet
                                have hT := Option.some.inj hGet
                                rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                                rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                                rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                                refine ⟨by simp [IRNode.outputIds, hOutL],
                                  hSt1Nv.symm ▸ validLiftId_mono hValCF (Nat.le_refl _),
                                  tCF, t4, (hPresVal1 vCF hValCF).trans hEnvCF, ?_, hQvRel⟩
                                rw [hEnvL1, bindOutputs_single_self]
                              · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                            · rw [vidMapGet_set_ne st1.qkvViewMap outId v (vCF, s', f, off, a, b) heq] at hGet
                              exact hSt1Inv.qkvViewSound v vCF' s'' f'' off'' a'' b'' hGet
                        · exact hKeepOnly st1 hSt1Rev hSt1Inv
                  · exact hKeepOnly st1 hSt1Rev hSt1Inv
                · exact hKeepOnly st1 hSt1Rev hSt1Inv
              apply hAfterRshSt1
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => rfl
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only; split <;> rfl
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => rfl
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only; split <;> rfl
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => exact hBase'
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only
                  split
                  · rename_i hCond
                    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                    rcases hCond with ⟨⟨_, hTSh⟩, _⟩
                    rcases hTSh with rfl
                    obtain ⟨_, hVal4, t4, t4t, hEnv4, hEnv4t, hTrRel⟩ := hInv.tr0321Sound inId v4 s d hTr
                    obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                    rw [hInL] at hLuL; simp [lookupAll, hEnv4t] at hLuL; rcases hLuL with rfl
                    rw [hOp, hsem.viewLaw.reshape_law _ _ _ _ rfl] at hOpEv
                    cases hRsh : evalReshape #[1, s, d] t4t with
                    | none => rw [hRsh] at hOpEv; cases hOpEv
                    | some tSD =>
                      rw [hRsh] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                      rcases hOpEv with rfl
                      have hRel := evalReshape_sd_of_tr0321 hTrRel hRsh
                      refine { hBase' with cfSound := fun v vCF s' d' hGet => ?_ }
                      by_cases heq : v = outId
                      · subst heq
                        by_cases hlt : v < st.cfTwin.size
                        · rw [vidMapGet_set_eq st.cfTwin v (v4, s, d) hlt] at hGet
                          have hT := Option.some.inj hGet
                          rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                          rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                          refine ⟨by simp [IRNode.outputIds, hOutL],
                            validLiftId_mono hVal4 (Nat.le_refl _),
                            tSD, t4, ?_, (hPresVal1 v4 hVal4).trans hEnv4, hRel⟩
                          rw [hEnvL1, bindOutputs_single_self]
                        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                      · rw [vidMapGet_set_ne st.cfTwin outId v (v4, s, d) heq] at hGet
                        exact hBase'.cfSound v vCF s' d' hGet
                  · exact hBase'
    | _ => rw [hOp] at hOpEq; cases hOpEq

theorem layoutLiftStep_sound_none_elemUnary {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
    (uop) (hOpEq : nd.op = .elemUnary uop)
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    let st' := layoutLiftStep wantsCF st nd
    ∃ newNds envLift',
      st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
      evalNodes sem envLift newNds = some envLift' ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
  dsimp only
  unfold layoutLiftStep
  cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some tup => rw [hMatch] at hNone; simp at hNone
  | none =>
    obtain ⟨envLift1, hEvNdLift, hBase⟩ := liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    have hKeepOnly : ∀ (stFinal : LayoutLiftState),
        stFinal.revNodes = nd :: st.revNodes →
        LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
        ∃ newNds envLift',
          stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
          evalNodes sem envLift newNds = some envLift' ∧
          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal :=
      fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩
    have hBaseDone := hKeepOnly _ rfl hBase
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase hBaseDone ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase hBaseDone ⊢
    let stBase : LayoutLiftState := {
      st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes
    }
    have hBase' : LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stBase := hBase
    have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
      intro v hv
      obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
      exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
        validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
          (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
    have hPresOrig1 : ∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v :=
      fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
    cases hOp : nd.op with
    | elemUnary uop =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              by_cases hWants : (vidFlagGet wantsCF outId && outTy.dtype == .fp16) = true
              · simp only [hWants, ↓reduceIte]
                have hOutDt : outTy.dtype = .fp16 := by
                  have h2 := (Bool.and_eq_true _ _ |>.mp hWants).2
                  cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at h2; cases h2
                cases hOSh : outTy.shape.toList with
                | nil => exact hBaseDone
                | cons d0 r0 => cases d0 with
                  | zero => exact hBaseDone
                  | succ d0' => cases d0' with
                    | succ _ => exact hBaseDone
                    | zero => cases r0 with
                      | nil => exact hBaseDone
                      | cons s r1 => cases r1 with
                        | nil => exact hBaseDone
                        | cons d r2 => cases r2 with
                          | cons _ _ => exact hBaseDone
                          | nil =>
                            cases hCf : vidMapGet st.cfTwin inId with
                            | none => exact hBaseDone
                            | some entry =>
                              rcases entry with ⟨inCF, s', d'⟩
                              by_cases hCond : (s > 0 && d > 0 && s' == s && d' == d) = true
                              · simp only [hCond, ↓reduceIte]
                                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                                rcases hCond with ⟨⟨⟨hs, hd⟩, hsEq⟩, hdEq⟩
                                rcases hsEq.symm with rfl; rcases hdEq.symm with rfl
                                obtain ⟨_, hValCF, tSD, tCF, hEnvSD, hEnvCF, hRelIn⟩ := hInv.cfSound inId inCF s d hCf
                                obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                rw [hInL] at hLuL; simp [lookupAll, hEnvSD] at hLuL; rcases hLuL with rfl
                                have hOutTyEq : outTy = { shape := #[1, s, d], dtype := .fp16 } :=
                                  tensorType_eq_of_toList hOSh hOutDt
                                rw [hOp, hOutTyEq] at hOpEv
                                obtain ⟨xF, yF, rfl, rfl, hUEv⟩ := sem_evalOp_elemUnary_extract hsem hOpEv
                                obtain ⟨xCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelIn
                                obtain ⟨yCF, hUCF, hRelOut⟩ := evalCoreUnary_cf hRelIn hUEv
                                let cfNode : IRNode CoreOp := {
                                  name := s!"{nd.name}_cf"
                                  op := .elemUnary uop
                                  inputs := #[inCF]
                                  outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                }
                                let envLift2 := bindOutputs envLift1
                                  [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                have hEnvL1_CF : envLift1 inCF = some (liftFp16Tensor xCFF) :=
                                  (hPresVal1 inCF hValCF).trans hEnvCF
                                have hEvCF : evalNode sem envLift1 cfNode = some envLift2 :=
                                  evalNode_single (inVals := [liftFp16Tensor xCFF]) rfl
                                    (by dsimp only [cfNode]; simp [lookupAll, hEnvL1_CF])
                                    (sem_evalOp_elemUnary_mk hsem hUCF) hRelOut.2.2.2.1
                                have hOutLtNv : outId < st.nextVid :=
                                  Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                                refine ⟨[nd, cfNode], envLift2, by simp [cfNode], by simp [evalNodes, hEvNdLift, hEvCF], ?_⟩
                                simpa only [hOp] using liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                                  (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                                  (by simp [IRNode.outputIds, hOutL])
                                  ⟨hInv.nextGe, by omega⟩
                                  (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                                  (bindOutputs_single_self ..) hRelOut
                              · simp only [ite_eq_right (fun h => absurd h hCond)]; exact hBaseDone
              · simp only [ite_eq_right (fun h => absurd h hWants)]; exact hBaseDone
    | _ => rw [hOp] at hOpEq; cases hOpEq

theorem layoutLiftStep_sound_none_lut {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
    (act) (hOpEq : nd.op = .lut act)
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    let st' := layoutLiftStep wantsCF st nd
    ∃ newNds envLift',
      st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
      evalNodes sem envLift newNds = some envLift' ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
  dsimp only
  unfold layoutLiftStep
  cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some tup => rw [hMatch] at hNone; simp at hNone
  | none =>
    obtain ⟨envLift1, hEvNdLift, hBase⟩ := liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    have hKeepOnly : ∀ (stFinal : LayoutLiftState),
        stFinal.revNodes = nd :: st.revNodes →
        LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
        ∃ newNds envLift',
          stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
          evalNodes sem envLift newNds = some envLift' ∧
          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal :=
      fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩
    have hBaseDone := hKeepOnly _ rfl hBase
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase hBaseDone ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase hBaseDone ⊢
    let stBase : LayoutLiftState := {
      st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes
    }
    have hBase' : LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stBase := hBase
    have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
      intro v hv
      obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
      exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
        validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
          (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
    have hPresOrig1 : ∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v :=
      fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
    cases hOp : nd.op with
    | lut act =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              by_cases hWants : (vidFlagGet wantsCF outId && outTy.dtype == .fp16) = true
              · simp only [hWants, ↓reduceIte]
                have hOutDt : outTy.dtype = .fp16 := by
                  have h2 := (Bool.and_eq_true _ _ |>.mp hWants).2
                  cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at h2; cases h2
                cases hOSh : outTy.shape.toList with
                | nil => exact hBaseDone
                | cons d0 r0 => cases d0 with
                  | zero => exact hBaseDone
                  | succ d0' => cases d0' with
                    | succ _ => exact hBaseDone
                    | zero => cases r0 with
                      | nil => exact hBaseDone
                      | cons s r1 => cases r1 with
                        | nil => exact hBaseDone
                        | cons d r2 => cases r2 with
                          | cons _ _ => exact hBaseDone
                          | nil =>
                            cases hCf : vidMapGet st.cfTwin inId with
                            | none => exact hBaseDone
                            | some entry =>
                              rcases entry with ⟨inCF, s', d'⟩
                              by_cases hCond : (s > 0 && d > 0 && s' == s && d' == d) = true
                              · simp only [hCond, ↓reduceIte]
                                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                                rcases hCond with ⟨⟨⟨hs, hd⟩, hsEq⟩, hdEq⟩
                                rcases hsEq.symm with rfl; rcases hdEq.symm with rfl
                                obtain ⟨_, hValCF, tSD, tCF, hEnvSD, hEnvCF, hRelIn⟩ := hInv.cfSound inId inCF s d hCf
                                obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                rw [hInL] at hLuL; simp [lookupAll, hEnvSD] at hLuL; rcases hLuL with rfl
                                have hOutTyEq : outTy = { shape := #[1, s, d], dtype := .fp16 } :=
                                  tensorType_eq_of_toList hOSh hOutDt
                                rw [hOp, hOutTyEq] at hOpEv
                                obtain ⟨xF, rfl⟩ := sem_evalOp_lut_extract_fp16 hsem hOpEv
                                obtain ⟨xCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelIn
                                obtain ⟨yCF, hLutCF, hRelOut⟩ := evalCoreLut_cf hsem hRelIn hOpEv
                                let cfNode : IRNode CoreOp := {
                                  name := s!"{nd.name}_cf"
                                  op := .lut act
                                  inputs := #[inCF]
                                  outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                }
                                let envLift2 := bindOutputs envLift1
                                  [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [yCF]
                                have hEnvL1_CF : envLift1 inCF = some (liftFp16Tensor xCFF) :=
                                  (hPresVal1 inCF hValCF).trans hEnvCF
                                have hEvCF : evalNode sem envLift1 cfNode = some envLift2 :=
                                  evalNode_single (inVals := [liftFp16Tensor xCFF]) rfl
                                    (by dsimp only [cfNode]; simp [lookupAll, hEnvL1_CF])
                                    hLutCF hRelOut.2.2.2.1
                                have hOutLtNv : outId < st.nextVid :=
                                  Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                                refine ⟨[nd, cfNode], envLift2, by simp [cfNode], by simp [evalNodes, hEvNdLift, hEvCF], ?_⟩
                                simpa only [hOp] using liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                                  (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                                  (by simp [IRNode.outputIds, hOutL])
                                  ⟨hInv.nextGe, by omega⟩
                                  (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                                  (bindOutputs_single_self ..) hRelOut
                              · simp only [ite_eq_right (fun h => absurd h hCond)]; exact hBaseDone
              · simp only [ite_eq_right (fun h => absurd h hWants)]; exact hBaseDone
    | _ => rw [hOp] at hOpEq; cases hOpEq

theorem layoutLiftStep_sound_none_elemBinary {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
    (bop) (hOpEq : nd.op = .elemBinary bop)
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    let st' := layoutLiftStep wantsCF st nd
    ∃ newNds envLift',
      st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
      evalNodes sem envLift newNds = some envLift' ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
  dsimp only
  unfold layoutLiftStep
  cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some tup => rw [hMatch] at hNone; simp at hNone
  | none =>
    obtain ⟨envLift1, hEvNdLift, hBase⟩ := liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    have hKeepOnly : ∀ (stFinal : LayoutLiftState),
        stFinal.revNodes = nd :: st.revNodes →
        LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
        ∃ newNds envLift',
          stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
          evalNodes sem envLift newNds = some envLift' ∧
          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal :=
      fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩
    have hBaseDone := hKeepOnly _ rfl hBase
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase hBaseDone ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase hBaseDone ⊢
    let stBase : LayoutLiftState := {
      st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes
    }
    have hBase' : LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stBase := hBase
    have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
      intro v hv
      obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
      exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
        validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
          (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
    have hPresOrig1 : ∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v :=
      fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
    cases hOp : nd.op with
    | elemBinary bop =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons aId rIn1 => cases rIn1 with
        | nil => exact hBaseDone
        | cons bId rIn2 => cases rIn2 with
          | cons _ _ => exact hBaseDone
          | nil =>
            cases hOutL : nd.outputs.toList with
            | nil => exact hBaseDone
            | cons out0 restOut => cases restOut with
              | cons _ _ => exact hBaseDone
              | nil =>
                rcases out0 with ⟨outId, outTy⟩
                dsimp only
                by_cases hWants : (vidFlagGet wantsCF outId && outTy.dtype == .fp16) = true
                · simp only [hWants, ↓reduceIte]
                  have hOutDt : outTy.dtype = .fp16 := by
                    have h2 := (Bool.and_eq_true _ _ |>.mp hWants).2
                    cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at h2; cases h2
                  cases hOSh : outTy.shape.toList with
                  | nil => exact hBaseDone
                  | cons d0 r0 => cases d0 with
                    | zero => exact hBaseDone
                    | succ d0' => cases d0' with
                      | succ _ => exact hBaseDone
                      | zero => cases r0 with
                        | nil => exact hBaseDone
                        | cons s r1 => cases r1 with
                          | nil => exact hBaseDone
                          | cons d r2 => cases r2 with
                            | cons _ _ => exact hBaseDone
                            | nil =>
                              by_cases hPosSD : (s > 0 && d > 0) = true
                              · simp only [hPosSD, ↓reduceIte]
                                have hOutTyEq : outTy = { shape := #[1, s, d], dtype := .fp16 } :=
                                  tensorType_eq_of_toList hOSh hOutDt
                                have hOutLtNv : outId < st.nextVid :=
                                  Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                                cases hCfA : vidMapGet st.cfTwin aId with
                                | some eA =>
                                  rcases eA with ⟨aCF, sA, dA⟩
                                  cases hCfB : vidMapGet st.cfTwin bId with
                                  | some eB =>
                                    rcases eB with ⟨bCF, sB, dB⟩
                                    by_cases hEqAB : (sA == s && dA == d && sB == s && dB == d) = true
                                    · simp only [hEqAB, ↓reduceIte]
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hEqAB
                                      rcases hEqAB with ⟨⟨⟨hSA, hDA⟩, hSB⟩, hDB⟩
                                      rcases hSA.symm with rfl; rcases hDA.symm with rfl
                                      rcases hSB.symm with rfl; rcases hDB.symm with rfl
                                      obtain ⟨_, hValA, tASD, tACF, hEnvASD, hEnvACF, hRelA⟩ := hInv.cfSound aId aCF s d hCfA
                                      obtain ⟨_, hValB, tBSD, tBCF, hEnvBSD, hEnvBCF, hRelB⟩ := hInv.cfSound bId bCF s d hCfB
                                      obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                      rw [hInL] at hLuL; simp [lookupAll, hEnvASD, hEnvBSD] at hLuL; rcases hLuL with rfl
                                      rw [hOp, hOutTyEq] at hOpEv
                                      obtain ⟨aF, bF, yF, rfl, rfl, rfl, hBEv⟩ := sem_evalOp_elemBinary_extract hsem hOpEv
                                      obtain ⟨aCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelA
                                      obtain ⟨bCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelB
                                      obtain ⟨yCF, hBCF, hRelOut⟩ := evalCoreBinary_cf_both hRelA hRelB hBEv
                                      let cfNode : IRNode CoreOp := {
                                        name := s!"{nd.name}_cf"
                                        op := .elemBinary bop
                                        inputs := #[aCF, bCF]
                                        outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                      }
                                      let envLift2 := bindOutputs envLift1
                                        [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                      have hEnvL1_A : envLift1 aCF = some (liftFp16Tensor aCFF) :=
                                        (hPresVal1 aCF hValA).trans hEnvACF
                                      have hEnvL1_B : envLift1 bCF = some (liftFp16Tensor bCFF) :=
                                        (hPresVal1 bCF hValB).trans hEnvBCF
                                      have hEvCF : evalNode sem envLift1 cfNode = some envLift2 :=
                                        evalNode_single (inVals := [liftFp16Tensor aCFF, liftFp16Tensor bCFF]) rfl
                                          (by dsimp only [cfNode]; simp [lookupAll, hEnvL1_A, hEnvL1_B])
                                          (sem_evalOp_elemBinary_mk hsem hBCF) hRelOut.2.2.2.1
                                      refine ⟨[nd, cfNode], envLift2, by simp [cfNode], by simp [evalNodes, hEvNdLift, hEvCF], ?_⟩
                                      exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                                        (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                                        (by simp [IRNode.outputIds, hOutL])
                                        ⟨hInv.nextGe, by omega⟩
                                        (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                                        (bindOutputs_single_self ..) hRelOut
                                    · simp only [ite_eq_right (fun h => absurd h hEqAB)]; exact hBaseDone
                                  | none =>
                                    by_cases hEqA : (sA == s && dA == d) = true
                                    · simp only [hEqA, ↓reduceIte]
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hEqA
                                      rcases hEqA with ⟨hSA, hDA⟩
                                      rcases hSA.symm with rfl; rcases hDA.symm with rfl
                                      cases hStB : vidMapGet st.staticMap bId with
                                      | none => exact hBaseDone
                                      | some bInfo =>
                                        dsimp only
                                        cases hCls : classifyBinaryConstCF s d bInfo with
                                        | none => exact hBaseDone
                                        | some clsRes =>
                                          rcases clsRes with ⟨kind, cSh, cBytes⟩
                                          dsimp only
                                          obtain ⟨_, hValA, tASD, tACF, hEnvASD, hEnvACF, hRelA⟩ := hInv.cfSound aId aCF s d hCfA
                                          obtain ⟨_, tBSD, hEnvBSD, hRelStB⟩ := hInv.staticSound bId bInfo hStB
                                          obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                          rw [hInL] at hLuL; simp [lookupAll, hEnvASD, hEnvBSD] at hLuL; rcases hLuL with rfl
                                          rw [hOp, hOutTyEq] at hOpEv
                                          obtain ⟨aF, bF, yF, rfl, rfl, rfl, hBEv⟩ := sem_evalOp_elemBinary_extract hsem hOpEv
                                          obtain ⟨aCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelA
                                          obtain ⟨_, _, hCPos⟩ := classifyBinaryConstCF_pos hCls
                                          obtain ⟨_, _, _, _, hCSz, _⟩ := classifyBinaryConstCF_spec hCls hRelStB
                                          obtain ⟨yCF, hBCF, hRelOut⟩ := evalCoreBinary_cf_constRight hRelA hRelStB hCls hBEv
                                          let cCF : TensorVal UInt16 := {
                                            shape := cSh.toList
                                            data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
                                          }
                                          let cNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cfb"
                                            op := .const (.fp16 cBytes)
                                            inputs := #[]
                                            outputs := #[(st.nextVid, { shape := cSh, dtype := .fp16 })]
                                          }
                                          let cfNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cf"
                                            op := .elemBinary bop
                                            inputs := #[aCF, st.nextVid]
                                            outputs := #[(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                          }
                                          let envLift2 := bindOutputs envLift1 [(st.nextVid, { shape := cSh, dtype := .fp16 })] [liftFp16Tensor cCF]
                                          let envLift3 := bindOutputs envLift2 [(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                          have hEvC : evalNode sem envLift1 cNode = some envLift2 :=
                                            evalNode_single rfl rfl (sem_evalOp_const_fp16 hsem cBytes cSh hCPos hCSz) rfl
                                          have hACFNe : aCF ≠ st.nextVid := Nat.ne_of_lt hValA.1
                                          have hEnv2_A : envLift2 aCF = some (liftFp16Tensor aCFF) := by
                                            dsimp only [envLift2]
                                            rw [bindOutputs_single_ne _ st.nextVid _ _ hACFNe, hPresVal1 aCF hValA, hEnvACF]
                                          have hEnv2_C : envLift2 st.nextVid = some (liftFp16Tensor cCF) := bindOutputs_single_self ..
                                          have hEvCF : evalNode sem envLift2 cfNode = some envLift3 :=
                                            evalNode_single (inVals := [liftFp16Tensor aCFF, liftFp16Tensor cCF]) rfl
                                              (by dsimp only [cfNode]; simp [lookupAll, hEnv2_A, hEnv2_C])
                                              (sem_evalOp_elemBinary_mk hsem hBCF) hRelOut.2.2.2.1
                                          have hPres3 : ∀ v : Nat, v < stBase.nextVid → envLift3 v = envLift1 v := fun v hlt => by
                                            dsimp only [stBase] at hlt
                                            dsimp only [envLift3, envLift2]
                                            rw [bindOutputs_single_ne _ (st.nextVid + 1) _ _ (by omega),
                                                bindOutputs_single_ne _ st.nextVid _ _ (by omega)]
                                          refine ⟨[nd, cNode, cfNode], envLift3, by simp [cNode, cfNode],
                                            by simp [evalNodes, hEvNdLift, hEvC, hEvCF], ?_⟩
                                          exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega) hPres3
                                            (by simp [IRNode.outputIds, hOutL])
                                            ⟨by have := hInv.nextGe; omega, by omega⟩
                                            (by rw [hPres3 outId hOutLtNv, hEnvL1, bindOutputs_single_self])
                                            (bindOutputs_single_self ..) hRelOut
                                    · simp only [ite_eq_right (fun h => absurd h hEqA)]; exact hBaseDone
                                | none =>
                                  cases hCfB : vidMapGet st.cfTwin bId with
                                  | none => exact hBaseDone
                                  | some eB =>
                                    rcases eB with ⟨bCF, sB, dB⟩
                                    by_cases hEqB : (sB == s && dB == d) = true
                                    · simp only [hEqB, ↓reduceIte]
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hEqB
                                      rcases hEqB with ⟨hSB, hDB⟩
                                      rcases hSB.symm with rfl; rcases hDB.symm with rfl
                                      cases hStA : vidMapGet st.staticMap aId with
                                      | none => exact hBaseDone
                                      | some aInfo =>
                                        dsimp only
                                        cases hCls : classifyBinaryConstCF s d aInfo with
                                        | none => exact hBaseDone
                                        | some clsRes =>
                                          rcases clsRes with ⟨kind, cSh, cBytes⟩
                                          dsimp only
                                          obtain ⟨_, hValB, tBSD, tBCF, hEnvBSD, hEnvBCF, hRelB⟩ := hInv.cfSound bId bCF s d hCfB
                                          obtain ⟨_, tASD, hEnvASD, hRelStA⟩ := hInv.staticSound aId aInfo hStA
                                          obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                          rw [hInL] at hLuL; simp [lookupAll, hEnvASD, hEnvBSD] at hLuL; rcases hLuL with rfl
                                          rw [hOp, hOutTyEq] at hOpEv
                                          obtain ⟨aF, bF, yF, rfl, rfl, rfl, hBEv⟩ := sem_evalOp_elemBinary_extract hsem hOpEv
                                          obtain ⟨bCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelB
                                          obtain ⟨_, _, hCPos⟩ := classifyBinaryConstCF_pos hCls
                                          obtain ⟨_, _, _, _, hCSz, _⟩ := classifyBinaryConstCF_spec hCls hRelStA
                                          obtain ⟨yCF, hBCF, hRelOut⟩ := evalCoreBinary_cf_constLeft hRelB hRelStA hCls hBEv
                                          let cCF : TensorVal UInt16 := {
                                            shape := cSh.toList
                                            data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
                                          }
                                          let cNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cfa"
                                            op := .const (.fp16 cBytes)
                                            inputs := #[]
                                            outputs := #[(st.nextVid, { shape := cSh, dtype := .fp16 })]
                                          }
                                          let cfNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cf"
                                            op := .elemBinary bop
                                            inputs := #[st.nextVid, bCF]
                                            outputs := #[(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                          }
                                          let envLift2 := bindOutputs envLift1 [(st.nextVid, { shape := cSh, dtype := .fp16 })] [liftFp16Tensor cCF]
                                          let envLift3 := bindOutputs envLift2 [(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                          have hEvC : evalNode sem envLift1 cNode = some envLift2 :=
                                            evalNode_single rfl rfl (sem_evalOp_const_fp16 hsem cBytes cSh hCPos hCSz) rfl
                                          have hBCFNe : bCF ≠ st.nextVid := Nat.ne_of_lt hValB.1
                                          have hEnv2_B : envLift2 bCF = some (liftFp16Tensor bCFF) := by
                                            dsimp only [envLift2]
                                            rw [bindOutputs_single_ne _ st.nextVid _ _ hBCFNe, hPresVal1 bCF hValB, hEnvBCF]
                                          have hEnv2_C : envLift2 st.nextVid = some (liftFp16Tensor cCF) := bindOutputs_single_self ..
                                          have hEvCF : evalNode sem envLift2 cfNode = some envLift3 :=
                                            evalNode_single (inVals := [liftFp16Tensor cCF, liftFp16Tensor bCFF]) rfl
                                              (by dsimp only [cfNode]; simp [lookupAll, hEnv2_C, hEnv2_B])
                                              (sem_evalOp_elemBinary_mk hsem hBCF) hRelOut.2.2.2.1
                                          have hPres3 : ∀ v : Nat, v < stBase.nextVid → envLift3 v = envLift1 v := fun v hlt => by
                                            dsimp only [stBase] at hlt
                                            dsimp only [envLift3, envLift2]
                                            rw [bindOutputs_single_ne _ (st.nextVid + 1) _ _ (by omega),
                                                bindOutputs_single_ne _ st.nextVid _ _ (by omega)]
                                          refine ⟨[nd, cNode, cfNode], envLift3, by simp [cNode, cfNode],
                                            by simp [evalNodes, hEvNdLift, hEvC, hEvCF], ?_⟩
                                          exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega) hPres3
                                            (by simp [IRNode.outputIds, hOutL])
                                            ⟨by have := hInv.nextGe; omega, by omega⟩
                                            (by rw [hPres3 outId hOutLtNv, hEnvL1, bindOutputs_single_self])
                                            (bindOutputs_single_self ..) hRelOut
                                    · simp only [ite_eq_right (fun h => absurd h hEqB)]; exact hBaseDone
                              · simp only [ite_eq_right (fun h => absurd h hPosSD)]; exact hBaseDone
                · simp only [ite_eq_right (fun h => absurd h hWants)]; exact hBaseDone
    | _ => rw [hOp] at hOpEq; cases hOpEq

end Vane.Proofs
