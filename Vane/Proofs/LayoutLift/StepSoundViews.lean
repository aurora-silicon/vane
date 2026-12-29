module

public import Vane.Proofs.LayoutLift.SoundInv
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.LayoutLift.Emitter
import Vane.Proofs.LayoutLift.Helpers

public section

/-!
# Step Soundness — StepSoundViews.lean (`Vane.Proofs.LayoutLift.StepSoundViews`)

Per-op `layoutLiftStep` soundness helpers for the non-matmul branch.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem layoutLiftStep_sound_none_slice {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
    (beg en step) (hOpEq : nd.op = .slice beg en step)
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
    | slice beg en step =>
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
              have hAfterSlSt2 : ∀ (st2 : LayoutLiftState),
                  st2.revNodes = nd :: st.revNodes →
                  st2.nextVid = st.nextVid →
                  LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st2 →
                  let stFin := match vidMapGet st.tr0132Map inId with
                    | some (vSrc, c, w, s) =>
                      match beg.toList, en.toList, step.toList, outTy.shape.toList with
                      | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                        if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
                           cE == c && cO == c && wE == w && wO == w &&
                           off < endOff && endOff <= s && chunk == endOff - off then
                          { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                        else st2
                      | _, _, _, _ => st2
                    | none => st2
                  ∃ newNds envLift',
                    stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                    evalNodes sem envLift newNds = some envLift' ∧
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                intro st2 hSt2Rev hSt2Nv hSt2Inv
                dsimp only
                cases hTr : vidMapGet st.tr0132Map inId with
                | none => exact hKeepOnly st2 hSt2Rev hSt2Inv
                | some tEntry =>
                  rcases tEntry with ⟨vSrc, c, w, s⟩
                  dsimp only
                  split
                  · rename_i off cE endOff wE cO chunk wO hBegL hEnL hStpL hOSh
                    split
                    · rename_i hCond
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hcE⟩, _⟩, hwE⟩, _⟩, hOffLt⟩, hEndLe⟩, _⟩
                      rcases hcE.symm with rfl; rcases hwE.symm with rfl
                      have hBegEq : beg = #[0, 0, off, 0] := Array.toList_inj.mp (by simpa using hBegL)
                      have hEnEq : en = #[1, c, endOff, w] := Array.toList_inj.mp (by simpa using hEnL)
                      have hStpEq : step = #[1, 1, 1, 1] := Array.toList_inj.mp (by simpa using hStpL)
                      obtain ⟨_, hValSrc, tSrc, tIn, hEnvSrc, hEnvIn, hTrRel⟩ := hInv.tr0132Sound inId vSrc c w s hTr
                      obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                      rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                      rw [hOp, hBegEq, hEnEq, hStpEq, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
                      cases hSlEv : evalSlice #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] tIn with
                      | none => rw [hSlEv] at hOpEv; cases hOpEv
                      | some tSl =>
                        rw [hSlEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                        rcases hOpEv with rfl
                        have hSlRel := evalSlice_h2_of_tr0132 hOffLt hEndLe hTrRel hSlEv
                        refine hKeepOnly _ hSt2Rev { hSt2Inv with sliceH2Sound := fun v vSrc' c' w' s' off' endOff' hGet => ?_ }
                        by_cases heq : v = outId
                        · subst heq
                          by_cases hlt : v < st2.sliceH2Map.size
                          · rw [vidMapGet_set_eq st2.sliceH2Map v (vSrc, c, w, s, off, endOff) hlt] at hGet
                            have hT := Option.some.inj hGet
                            rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                            rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                            rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                            rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                            rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                            refine ⟨by simp [IRNode.outputIds, hOutL],
                              hSt2Nv.symm ▸ validLiftId_mono hValSrc (Nat.le_refl _),
                              tSrc, tSl, (hPresVal1 vSrc hValSrc).trans hEnvSrc, ?_, hSlRel⟩
                            rw [hEnvL1, bindOutputs_single_self]
                          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                        · rw [vidMapGet_set_ne st2.sliceH2Map outId v (vSrc, c, w, s, off, endOff) heq] at hGet
                          exact hSt2Inv.sliceH2Sound v vSrc' c' w' s' off' endOff' hGet
                    · exact hKeepOnly st2 hSt2Rev hSt2Inv
                  · exact hKeepOnly st2 hSt2Rev hSt2Inv
              have hAfterSlSt1 : ∀ (st1 : LayoutLiftState),
                  st1.revNodes = nd :: st.revNodes →
                  st1.nextVid = st.nextVid →
                  LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                  let st2 := match vidMapGet st.qkvViewMap inId with
                    | some (vCF, s, f, off, a, b) =>
                      match beg.toList, en.toList, step.toList, outTy.shape.toList with
                      | [0, 0, idx, 0], [1, sE, endIdx, bE], [1, 1, 1, 1], [1, sO, 1, bO] =>
                        if outTy.dtype == .fp16 && sE == s && sO == s && bE == b && bO == b &&
                           idx < a && endIdx == idx + 1 then
                          { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off + idx * b, 1, b) }
                        else st1
                      | _, _, _, _ => st1
                    | none => st1
                  let stFin := match vidMapGet st.tr0132Map inId with
                    | some (vSrc, c, w, s) =>
                      match beg.toList, en.toList, step.toList, outTy.shape.toList with
                      | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                        if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
                           cE == c && cO == c && wE == w && wO == w &&
                           off < endOff && endOff <= s && chunk == endOff - off then
                          { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                        else st2
                      | _, _, _, _ => st2
                    | none => st2
                  ∃ newNds envLift',
                    stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                    evalNodes sem envLift newNds = some envLift' ∧
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                intro st1 hSt1Rev hSt1Nv hSt1Inv
                dsimp only
                apply hAfterSlSt2
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Rev
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only; split
                    · split <;> exact hSt1Rev
                    · exact hSt1Rev
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Nv
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only; split
                    · split <;> exact hSt1Nv
                    · exact hSt1Nv
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Inv
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only
                    split
                    · rename_i idx sE endIdx bE sO bO hBegL hEnL hStpL hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨⟨_, hsE⟩, hsO⟩, hbE⟩, hbO⟩, hIdxLt⟩, hEndEq⟩
                        rcases hsE.symm with rfl; rcases hbE.symm with rfl; rcases hEndEq.symm with rfl
                        have hBegEq : beg = #[0, 0, idx, 0] := Array.toList_inj.mp (by simpa using hBegL)
                        have hEnEq : en = #[1, s, idx + 1, b] := Array.toList_inj.mp (by simpa using hEnL)
                        have hStpEq : step = #[1, 1, 1, 1] := Array.toList_inj.mp (by simpa using hStpL)
                        obtain ⟨_, hValCF, tCF, tIn, hEnvCF, hEnvIn, hQvRel⟩ := hInv.qkvViewSound inId vCF s f off a b hQv
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                        rw [hOp, hBegEq, hEnEq, hStpEq, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
                        cases hSlEv : evalSlice #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] tIn with
                        | none => rw [hSlEv] at hOpEv; cases hOpEv
                        | some tSl =>
                          rw [hSlEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                          rcases hOpEv with rfl
                          have hQvRel' := qkvViewRel_of_slice_axis2 hIdxLt hQvRel hSlEv
                          refine { hSt1Inv with qkvViewSound := fun v vCF' s' f' off' a' b' hGet => ?_ }
                          by_cases heq : v = outId
                          · subst heq
                            by_cases hlt : v < st1.qkvViewMap.size
                            · rw [vidMapGet_set_eq st1.qkvViewMap v (vCF, s, f, off + idx * b, 1, b) hlt] at hGet
                              have hT := Option.some.inj hGet
                              rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                              rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                              rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                              rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                              rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                              refine ⟨by simp [IRNode.outputIds, hOutL],
                                hSt1Nv.symm ▸ validLiftId_mono hValCF (Nat.le_refl _),
                                tCF, tSl, (hPresVal1 vCF hValCF).trans hEnvCF, ?_, hQvRel'⟩
                              rw [hEnvL1, bindOutputs_single_self]
                            · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                          · rw [vidMapGet_set_ne st1.qkvViewMap outId v (vCF, s, f, off + idx * b, 1, b) heq] at hGet
                            exact hSt1Inv.qkvViewSound v vCF' s' f' off' a' b' hGet
                      · exact hSt1Inv
                    · exact hSt1Inv
              apply hAfterSlSt1
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => rfl
                | some inTy =>
                  dsimp only; split
                  · split <;> rfl
                  · rfl
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => rfl
                | some inTy =>
                  dsimp only; split
                  · split <;> rfl
                  · rfl
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => exact hBase'
                | some inTy =>
                  dsimp only
                  split
                  · rename_i d s chunk sO off endOff sE hInSh hOSh hBegL hEnL hStpL
                    split
                    · rename_i hCond
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hs⟩, hd⟩, hsO⟩, hsE⟩, hOffLt⟩, hEndLe⟩, hChunkEq⟩
                      rcases hsO.symm with rfl; rcases hsE.symm with rfl; rcases hChunkEq.symm with rfl
                      have hBegEq : beg = #[0, off, 0, 0] := Array.toList_inj.mp (by simpa using hBegL)
                      have hEnEq : en = #[1, endOff, 1, s] := Array.toList_inj.mp (by simpa using hEnL)
                      have hStpEq : step = #[1, 1, 1, 1] := Array.toList_inj.mp (by simpa using hStpL)
                      obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                      obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                      rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                      rw [hOp, hBegEq, hEnEq, hStpEq, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
                      obtain ⟨tSl, hSlEv, hSlRel⟩ := evalSlice_c1_rel hs hd hOffLt hEndLe tIn (hTInSh.trans hInSh)
                      rw [hSlEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                      rcases hOpEv with rfl
                      refine { hBase' with sliceSound := fun v v4 off' endOff' d' s' hGet => ?_ }
                      by_cases heq : v = outId
                      · subst heq
                        by_cases hlt : v < st.sliceC1Map.size
                        · rw [vidMapGet_set_eq st.sliceC1Map v (inId, off, endOff, d, s) hlt] at hGet
                          have hT := Option.some.inj hGet
                          rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                          rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                          rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                          rcases Prod.mk.inj hT4 with ⟨rfl, rfl⟩
                          refine ⟨by simp [IRNode.outputIds, hOutL],
                            validLiftId_mono (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hInMem) (Nat.le_refl _),
                            tIn, tSl, (hPresOrig1 inId hInMem).trans hEnvIn, ?_, hSlRel⟩
                          rw [hEnvL1, bindOutputs_single_self]
                        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                      · rw [vidMapGet_set_ne st.sliceC1Map outId v (inId, off, endOff, d, s) heq] at hGet
                        exact hBase'.sliceSound v v4 off' endOff' d' s' hGet
                    · exact hBase'
                  · exact hBase'
    | _ => rw [hOp] at hOpEq; cases hOpEq

theorem layoutLiftStep_sound_none_transpose {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hNone : matchLiftableMatmul st.tyMap st.staticMap nd = none)
    (perm) (hOpEq : nd.op = .transpose perm)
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
    | transpose perm =>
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
              by_cases hP1 : (perm == #[0, 3, 2, 1]) = true
              · simp only [hP1, ↓reduceIte]
                have hPermEq : perm = #[0, 3, 2, 1] := beq_iff_eq.mp hP1
                have hAfterSt1 : ∀ (st1 : LayoutLiftState),
                    st1.revNodes = nd :: st.revNodes →
                    st1.nextVid = st.nextVid →
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                    let stFin := match vidMapGet st.sliceC1Map inId with
                      | some (v4d, off, endOff, d, s) =>
                        match outTy.shape.toList with
                        | [1, sO, 1, chunk] =>
                          if outTy.dtype == .fp16 && sO == s && chunk == endOff - off then
                            { st1 with trChunkMap := vidMapSet st1.trChunkMap outId (v4d, off, endOff, d, s) }
                          else st1
                        | _ => st1
                      | none => st1
                    ∃ newNds envLift',
                      stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                      evalNodes sem envLift newNds = some envLift' ∧
                      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                  intro st1 hSt1Rev hSt1Nv hSt1Inv
                  dsimp only
                  cases hSl : vidMapGet st.sliceC1Map inId with
                  | none => exact hKeepOnly st1 hSt1Rev hSt1Inv
                  | some entry =>
                    rcases entry with ⟨v4d, off, endOff, d, s⟩
                    dsimp only
                    split
                    · rename_i sO chunk hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                        obtain ⟨hInMem, hVal4, t4, tSl, hEnv4, hEnvSl, hSlRel⟩ := hInv.sliceSound inId v4d off endOff d s hSl
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvSl] at hLuL; rcases hLuL with rfl
                        rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                        obtain ⟨tTr, hTrEv, hTrRel⟩ := evalTranspose_0321_rel (Nat.sub_pos_of_lt hSlRel.2.2.1) hSlRel.1 tSl hSlRel.2.2.2.2.2.1
                        rw [hTrEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                        rcases hOpEv with rfl
                        have hTcRel := trChunkRel_of_slice_tr hSlRel hTrEv
                        refine hKeepOnly _ hSt1Rev { hSt1Inv with trChunkSound := fun v v4' off' endOff' d' s' hGet => ?_ }
                        by_cases heq : v = outId
                        · subst heq
                          by_cases hlt : v < st1.trChunkMap.size
                          · rw [vidMapGet_set_eq st1.trChunkMap v (v4d, off, endOff, d, s) hlt] at hGet
                            have hT := Option.some.inj hGet
                            rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                            rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                            rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                            rcases Prod.mk.inj hT4 with ⟨rfl, rfl⟩
                            refine ⟨by simp [IRNode.outputIds, hOutL],
                              hSt1Nv.symm ▸ validLiftId_mono hVal4 (Nat.le_refl _),
                              t4, tTr, (hPresVal1 v4d hVal4).trans hEnv4, ?_, hTcRel⟩
                            rw [hEnvL1, bindOutputs_single_self]
                          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                        · rw [vidMapGet_set_ne st1.trChunkMap outId v (v4d, off, endOff, d, s) heq] at hGet
                          exact hSt1Inv.trChunkSound v v4' off' endOff' d' s' hGet
                      · exact hKeepOnly st1 hSt1Rev hSt1Inv
                    · exact hKeepOnly st1 hSt1Rev hSt1Inv
                apply hAfterSt1
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => rfl
                  | some inTy =>
                    dsimp only; split
                    · split <;> rfl
                    · rfl
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => rfl
                  | some inTy =>
                    dsimp only; split
                    · split <;> rfl
                    · rfl
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => exact hBase'
                  | some inTy =>
                    dsimp only
                    split
                    · rename_i d s sO dO hInSh hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨_, _⟩, hs⟩, hd⟩, hsO⟩, hdO⟩
                        obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                        rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                        obtain ⟨t4t, hTrEv, hTrRel⟩ := evalTranspose_0321_rel hd hs tIn (hTInSh.trans hInSh)
                        rw [hTrEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                        rcases hOpEv with rfl
                        refine { hBase' with tr0321Sound := fun v v4 s' d' hGet => ?_ }
                        by_cases heq : v = outId
                        · subst heq
                          by_cases hlt : v < st.tr0321Map.size
                          · rw [vidMapGet_set_eq st.tr0321Map v (inId, s, d) hlt] at hGet
                            have hT := Option.some.inj hGet
                            rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                            rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                            refine ⟨by simp [IRNode.outputIds, hOutL],
                              validLiftId_mono (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hInMem) (Nat.le_refl _),
                              tIn, t4t, (hPresOrig1 inId hInMem).trans hEnvIn, ?_, hTrRel⟩
                            rw [hEnvL1, bindOutputs_single_self]
                          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                        · rw [vidMapGet_set_ne st.tr0321Map outId v (inId, s, d) heq] at hGet
                          exact hBase'.tr0321Sound v v4 s' d' hGet
                      · exact hBase'
                    · exact hBase'
              · rw [ite_eq_right (fun h => absurd h hP1)]
                by_cases hP2 : (perm == #[0, 2, 1] && vidFlagGet wantsCF outId) = true
                · simp only [hP2, ↓reduceIte]
                  have hPermEq : perm = #[0, 2, 1] := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hP2).1
                  cases hInTy : vidMapGet st.tyMap inId with
                  | none => exact hBaseDone
                  | some inTy =>
                    dsimp only
                    split
                    · rename_i d s sO dO hInSh hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨_, _⟩, hs⟩, hd⟩, hsO⟩, hdO⟩
                        obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                        rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                        cases hTrEv : evalTranspose #[0, 2, 1] tIn with
                        | none => rw [hTrEv] at hOpEv; cases hOpEv
                        | some tSD =>
                          rw [hTrEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                          rcases hOpEv with rfl
                          have hTr21 := evalTranspose_021_rel hd hs (hTInSh.trans hInSh) hTrEv
                          have hProd : shapeProd (#[1, d, 1, s] : Array Nat).toList = shapeProd tIn.shape := by
                            rw [hTInSh, hInSh]; simp [shapeProd]
                          have hPos : (#[1, d, 1, s] : Array Nat).all (· > 0) = true := by
                            rw [← Array.all_toList]; simp [hd, hs]
                          let tCF : TensorVal CoreQuantScalar :=
                            { shape := [1, d, 1, s], data := fun i => tIn.data ⟨i.val, hProd ▸ i.isLt⟩ }
                          have hRsh : evalReshape #[1, d, 1, s] tIn = some tCF := by
                            unfold evalReshape; rw [dite_eq_left hProd, ite_eq_left hPos]
                          let rNode : IRNode CoreOp := {
                            name := s!"{nd.name}_cf"
                            op := .reshape #[1, d, 1, s]
                            inputs := #[inId]
                            outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                          }
                          let envLift2 := bindOutputs envLift1 [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [tCF]
                          have hEnvL1_In : envLift1 inId = some tIn := (hPresOrig1 inId hInMem).trans hEnvIn
                          have hEvR : evalNode sem envLift1 rNode = some envLift2 := by
                            refine evalNode_single (inVals := [tIn]) rfl (by dsimp only [rNode]; simp [lookupAll, hEnvL1_In]) ?_ rfl
                            rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRsh]; rfl
                          have hRel : SDCFRel s d tSD tCF := by
                            refine ⟨hs, hd, hTr21.1, rfl, fun si di hsi hdi h1 h2 => ?_⟩
                            have hInIdx : di * s + si < shapeProd tIn.shape := by
                              rw [hTInSh, hInSh, shapeProd_1_a_b]; exact mul_add_lt_mul hdi hsi
                            exact (hTr21.2 si di hsi hdi h2 hInIdx).symm
                          have hOutLtNv : outId < st.nextVid :=
                            Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                          refine ⟨[nd, rNode], envLift2, by simp [rNode], by simp [evalNodes, hEvNdLift, hEvR], ?_⟩
                          exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                            (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                            (by simp [IRNode.outputIds, hOutL])
                            ⟨hInv.nextGe, by omega⟩
                            (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                            (bindOutputs_single_self ..) hRel
                      · exact hBaseDone
                    · exact hBaseDone
                · rw [ite_eq_right (fun h => absurd h hP2)]
                  by_cases hP3 : (perm == #[0, 2, 1, 3]) = true
                  · simp only [hP3, ↓reduceIte]
                    have hPermEq : perm = #[0, 2, 1, 3] := beq_iff_eq.mp hP3
                    cases hQv : vidMapGet st.qkvViewMap inId with
                    | none => exact hBaseDone
                    | some qEntry =>
                      rcases qEntry with ⟨vCF, s, f, off, h, dh⟩
                      dsimp only
                      split
                      · rename_i hO sO dhO hOSh
                        split
                        · rename_i hCond
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hs⟩, hf⟩, hh⟩, hdh⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                          obtain ⟨_, hValCF, tCF, tIn, hEnvCF, hEnvIn, hQvRel⟩ := hInv.qkvViewSound inId vCF s f off h dh hQv
                          obtain ⟨inVals, tOut, hLuL, hOpEv, hSmOut, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                          rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                          rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                          cases hTrOrig : evalTranspose #[0, 2, 1, 3] tIn with
                          | none => rw [hTrOrig] at hOpEv; cases hOpEv
                          | some tOrigOut =>
                            rw [hTrOrig] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                            rcases hOpEv with rfl
                            obtain ⟨tSl, tRsh, hSlEv, hSlSh, hRshEv, hRshSh, hTrCF⟩ :=
                              evalQkvCFExtract_eq_transpose0213 hQvRel hTrOrig
                            let slNode : IRNode CoreOp := {
                              name := s!"{nd.name}_cfsl"
                              op := .slice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1]
                              inputs := #[vCF]
                              outputs := #[(st.nextVid, { shape := #[1, h * dh, 1, s], dtype := .fp16 })]
                            }
                            let rshNode : IRNode CoreOp := {
                              name := s!"{nd.name}_cfrsh"
                              op := .reshape #[1, h, dh, s]
                              inputs := #[st.nextVid]
                              outputs := #[(st.nextVid + 1, { shape := #[1, h, dh, s], dtype := .fp16 })]
                            }
                            let trNode : IRNode CoreOp := {
                              name := nd.name
                              op := .transpose #[0, 1, 3, 2]
                              inputs := #[st.nextVid + 1]
                              outputs := #[(outId, outTy)]
                            }
                            let env1 := bindOutputs envLift [(st.nextVid, { shape := #[1, h * dh, 1, s], dtype := .fp16 })] [tSl]
                            let env2 := bindOutputs env1 [(st.nextVid + 1, { shape := #[1, h, dh, s], dtype := .fp16 })] [tRsh]
                            let env3 := bindOutputs env2 [(outId, outTy)] [tOrigOut]
                            have hEvSlNd : evalNode sem envLift slNode = some env1 :=
                              evalNode_single (inVals := [tCF]) rfl (by dsimp only [slNode]; simp [lookupAll, hEnvCF])
                                (by rw [hsem.viewLaw.slice_law _ _ _ _ _ _ rfl, hSlEv]; rfl) (by simpa using hSlSh)
                            have hEvRshNd : evalNode sem env1 rshNode = some env2 :=
                              evalNode_single (inVals := [tSl]) rfl (by dsimp only [rshNode, env1]; simp [lookupAll, bindOutputs_single_self])
                                (by rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRshEv]; rfl) (by simpa using hRshSh)
                            have hEvTrNd : evalNode sem env2 trNode = some env3 :=
                              evalNode_single (inVals := [tRsh]) rfl (by dsimp only [trNode, env2]; simp [lookupAll, bindOutputs_single_self])
                                (by rw [hsem.viewLaw.transpose_law _ _ _ _ rfl, hTrCF]; rfl) (by simpa [shapesMatch] using hSmOut)
                            have hOutLt : outId < maxId := hNdLt outId (by simp [IRNode.outputIds, hOutL])
                            have hOutNotOrig : outId ∉ origAvail := hNdDisj outId (by simp [IRNode.outputIds, hOutL])
                            have hPresVal3 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → env3 v = envLift v := by
                              intro v hv
                              have hNeOut : v ≠ outId := validLiftId_ne_new_orig hv hOutLt hOutNotOrig
                              have hNe1 : v ≠ st.nextVid := validLiftId_ne_fresh hv (Nat.le_refl _)
                              have hNe2 : v ≠ st.nextVid + 1 := validLiftId_ne_fresh hv (Nat.le_succ _)
                              dsimp only [env3, env2, env1]
                              rw [bindOutputs_single_ne _ _ _ _ hNeOut, bindOutputs_single_ne _ _ _ _ hNe2,
                                  bindOutputs_single_ne _ _ _ _ hNe1]
                            have hPresOrig3 : ∀ v : Nat, v ∈ origAvail → env3 v = envLift v :=
                              fun v hv => hPresVal3 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
                            have hOrigEq3 : ∀ v : Nat, v ∈ origAvail ++ nd.outputIds → env3 v = envLift1 v := by
                              intro v hv
                              rcases List.mem_append.mp hv with hOld | hNew
                              · rw [hPresOrig3 v hOld, hPresOrig1 v hOld]
                              · simp [IRNode.outputIds, hOutL] at hNew; subst hNew
                                rw [hEnvL1]; dsimp only [env3]; rw [bindOutputs_single_self, bindOutputs_single_self]
                            refine ⟨[slNode, rshNode, trNode], env3,
                              by dsimp only; simp [slNode, rshNode, trNode, List.reverse_cons, List.append_assoc],
                              by simp [evalNodes, hEvSlNd, hEvRshNd, hEvTrNd], ?_⟩
                            refine {
                              nextGe := Nat.le_trans hInv.nextGe (by dsimp only; omega)
                              origLt := hBase'.origLt
                              agreeOrig := fun v hv => (hOrigEq3 v hv).trans (hBase'.agreeOrig v hv)
                              tySound := fun v ty hGet => by
                                obtain ⟨hMem, t, hEv, hSh⟩ := hBase'.tySound v ty hGet
                                exact ⟨hMem, t, (hOrigEq3 v hMem).trans hEv, hSh⟩
                              staticSound := fun v info hGet => by
                                obtain ⟨hMem, t, hEv, hRelS⟩ := hBase'.staticSound v info hGet
                                exact ⟨hMem, t, (hOrigEq3 v hMem).trans hEv, hRelS⟩
                              cfSound := fun v vCF' s' d' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.cfSound v vCF' s' d' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresOrig3 v hMem).trans h1, (hPresVal3 vCF' hVal).trans h2, hR⟩
                              tr0321Sound := fun v v4 s' d' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0321Sound v v4 s' d' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 v4 hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              sliceSound := fun v v4 off' endOff' d' s' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceSound v v4 off' endOff' d' s' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 v4 hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              trChunkSound := fun v v4 off' endOff' d' s' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound v v4 off' endOff' d' s' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 v4 hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              qkvViewSound := fun v vCF' s' f' off' a' b' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.qkvViewSound v vCF' s' f' off' a' b' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 vCF' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              tr0132Sound := fun v vSrc' c' w' s' hGet => by
                                by_cases heq : v = outId
                                · subst heq
                                  by_cases hlt : v < st.tr0132Map.size
                                  · rw [vidMapGet_set_eq st.tr0132Map v (st.nextVid + 1, h, dh, s) hlt] at hGet
                                    have hT := Option.some.inj hGet
                                    rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                    rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                    rcases Prod.mk.inj hT3 with ⟨rfl, rfl⟩
                                    obtain ⟨tTr', hTrEv', hTrRel'⟩ := evalTranspose_0132_rel hh hdh hs tRsh hRshSh
                                    obtain rfl := some_eq_of_eq_some hTrEv' hTrCF
                                    have hNeRshOut : st.nextVid + 1 ≠ v := by
                                      have hGe := hInv.nextGe; have hVLt : v < maxId := hOutLt; omega
                                    have hEnv3Rsh : env3 (st.nextVid + 1) = some tRsh := by
                                      dsimp only [env3, env2]
                                      rw [bindOutputs_single_ne _ _ _ _ hNeRshOut, bindOutputs_single_self]
                                    have hEnv3Out : env3 v = some tTr' := by
                                      dsimp only [env3]; rw [bindOutputs_single_self]
                                    exact ⟨by simp [IRNode.outputIds, hOutL],
                                      validLiftId_of_fresh (by have := hInv.nextGe; omega) (by dsimp only; omega),
                                      tRsh, tTr', hEnv3Rsh, hEnv3Out, hTrRel'⟩
                                  · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                                · rw [vidMapGet_set_ne st.tr0132Map outId v (st.nextVid + 1, h, dh, s) heq] at hGet
                                  obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0132Sound v vSrc' c' w' s' hGet
                                  exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                    t1, t2, (hPresVal3 vSrc' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              sliceH2Sound := fun v vSrc' c' w' s' off' endOff' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceH2Sound v vSrc' c' w' s' off' endOff' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 vSrc' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              trHWChunkSound := fun v vSrc' c' w' s' off' endOff' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound v vSrc' c' w' s' off' endOff' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 vSrc' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                            }
                        · exact hBaseDone
                      · exact hBaseDone
                  · rw [ite_eq_right (fun h => absurd h hP3)]
                    by_cases hP4 : (perm == #[0, 1, 3, 2]) = true
                    · simp only [hP4, ↓reduceIte]
                      have hPermEq : perm = #[0, 1, 3, 2] := beq_iff_eq.mp hP4
                      have hAfterTr4 : ∀ (st1 : LayoutLiftState),
                          st1.revNodes = nd :: st.revNodes →
                          st1.nextVid = st.nextVid →
                          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                          let stFin := match vidMapGet st.sliceH2Map inId with
                            | some (vSrc, c, w, s, off, endOff) =>
                              match outTy.shape.toList with
                              | [1, cO, wO, chunk] =>
                                if outTy.dtype == .fp16 && cO == c && wO == w && chunk == endOff - off then
                                  { st1 with trHWChunkMap := vidMapSet st1.trHWChunkMap outId (vSrc, c, w, s, off, endOff) }
                                else st1
                              | _ => st1
                            | none => st1
                          ∃ newNds envLift',
                            stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                            evalNodes sem envLift newNds = some envLift' ∧
                            LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                        intro st1 hSt1Rev hSt1Nv hSt1Inv
                        dsimp only
                        cases hSl : vidMapGet st.sliceH2Map inId with
                        | none => exact hKeepOnly st1 hSt1Rev hSt1Inv
                        | some slEntry =>
                          rcases slEntry with ⟨vSrc, c, w, s, off, endOff⟩
                          dsimp only
                          split
                          · rename_i cO wO chunk hOSh
                            split
                            · obtain ⟨_, hValSrc, tSrc, tSl, hEnvSrc, hEnvSl, hSlRel⟩ :=
                                hInv.sliceH2Sound inId vSrc c w s off endOff hSl
                              obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                              rw [hInL] at hLuL; simp [lookupAll, hEnvSl] at hLuL; rcases hLuL with rfl
                              rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                              cases hTrEv : evalTranspose #[0, 1, 3, 2] tSl with
                              | none => rw [hTrEv] at hOpEv; cases hOpEv
                              | some tCh =>
                                rw [hTrEv] at hOpEv
                                simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                                rcases hOpEv with rfl
                                have hChRel := trHWChunkRel_of_sliceH2_tr hSlRel hTrEv
                                refine hKeepOnly _ hSt1Rev { hSt1Inv with trHWChunkSound := fun v vSrc' c' w' s' off' endOff' hGet => ?_ }
                                by_cases heq : v = outId
                                · subst heq
                                  by_cases hlt : v < st1.trHWChunkMap.size
                                  · rw [vidMapGet_set_eq st1.trHWChunkMap v (vSrc, c, w, s, off, endOff) hlt] at hGet
                                    have hT := Option.some.inj hGet
                                    rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                    rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                    rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                                    rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                                    rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                                    refine ⟨by simp [IRNode.outputIds, hOutL],
                                      hSt1Nv.symm ▸ validLiftId_mono hValSrc (Nat.le_refl _),
                                      tSrc, tCh, (hPresVal1 vSrc hValSrc).trans hEnvSrc, ?_, hChRel⟩
                                    rw [hEnvL1, bindOutputs_single_self]
                                  · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                                · rw [vidMapGet_set_ne st1.trHWChunkMap outId v (vSrc, c, w, s, off, endOff) heq] at hGet
                                  exact hSt1Inv.trHWChunkSound v vSrc' c' w' s' off' endOff' hGet
                            · exact hKeepOnly st1 hSt1Rev hSt1Inv
                          · exact hKeepOnly st1 hSt1Rev hSt1Inv
                      apply hAfterTr4
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => rfl
                        | some inTy =>
                          dsimp only; split
                          · split <;> rfl
                          · rfl
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => rfl
                        | some inTy =>
                          dsimp only; split
                          · split <;> rfl
                          · rfl
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => exact hBase'
                        | some inTy =>
                          dsimp only
                          split
                          · rename_i c w s cO sO wO hInSh hOSh
                            split
                            · rename_i hCond
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                              rcases hCond with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hc⟩, hw⟩, hs⟩, _⟩, _⟩, _⟩
                              obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                              rw [hInSh] at hTInSh
                              obtain ⟨tTr, hTrEv, hTrRel⟩ := evalTranspose_0132_rel hc hw hs tIn hTInSh
                              obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                              rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                              rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl, hTrEv] at hOpEv
                              simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                              rcases hOpEv with rfl
                              refine { hBase' with tr0132Sound := fun v vSrc' c' w' s' hGet => ?_ }
                              by_cases heq : v = outId
                              · subst heq
                                by_cases hlt : v < st.tr0132Map.size
                                · rw [vidMapGet_set_eq st.tr0132Map v (inId, c, w, s) hlt] at hGet
                                  have hT := Option.some.inj hGet
                                  rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                  rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                  rcases Prod.mk.inj hT3 with ⟨rfl, rfl⟩
                                  refine ⟨by simp [IRNode.outputIds, hOutL],
                                    validLiftId_mono (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hInMem) (Nat.le_refl _),
                                    tIn, tTr, (hPresOrig1 inId hInMem).trans hEnvIn, ?_, hTrRel⟩
                                  rw [hEnvL1, bindOutputs_single_self]
                                · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                              · rw [vidMapGet_set_ne st.tr0132Map outId v (inId, c, w, s) heq] at hGet
                                exact hBase'.tr0132Sound v vSrc' c' w' s' hGet
                            · exact hBase'
                          · exact hBase'
                    · rw [ite_eq_right (fun h => absurd h hP4)]; exact hBaseDone
    | _ => rw [hOp] at hOpEq; cases hOpEq

end Vane.Proofs
