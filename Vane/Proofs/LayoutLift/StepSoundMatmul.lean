module

public import Vane.Proofs.LayoutLift.SoundInv
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify
import Vane.Proofs.LayoutLift.Compute
import Vane.Proofs.LayoutLift.Helpers
import Vane.Proofs.LayoutLift.WellFormed

public section

/-!
# Step Soundness — Matmul (`Vane.Proofs.LayoutLift.StepSoundMatmul`)

Soundness helper for the liftable-matmul branch of `layoutLiftStep`.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem layoutLiftStep_sound_matmul {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (aId outId : ValueId) (s d f : Nat) (bBytes : ByteArray)
    (hSome : matchLiftableMatmul st.tyMap st.staticMap nd = some (aId, outId, s, d, f, bBytes))
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (_hNdNodup : nd.outputIds.Nodup)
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
  | none => rw [hMatch] at hSome; simp at hSome
  | some tup =>
    rcases tup with ⟨aId, outId, s, d, f, bBytes⟩
    obtain ⟨bId, aTy, bInfo, outTy, hOp, hInL, hOutL, hOutDt, hOSh, hATy, _, hASh,
            hBInfo, hBSh, hBBytesEq, hs, hd, hf, hBSize⟩ := matchLiftableMatmul_spec hMatch
    rcases hBBytesEq with rfl
    have hOutIds : nd.outputIds = [outId] := by simp [IRNode.outputIds, hOutL]
    have hOutDisj : outId ∉ origAvail := hNdDisj outId (by simp [hOutIds])
    have hOutLt : outId < maxId := hNdLt outId (by simp [hOutIds])
    have hAMem : aId ∈ origAvail := hNdIn aId (by simp [hInL])
    have hBMem : bId ∈ origAvail := hNdIn bId (by simp [hInL])
    have hALt : aId < maxId := hInv.origLt aId hAMem
    have hOutTyEq : outTy = { shape := #[1, s, f], dtype := .fp16 } :=
      tensorType_eq_of_toList hOSh hOutDt
    obtain ⟨inVals, tY, hLuOrig, hOpEv, hYSh, hEnvOrig1⟩ := evalNode_single_extract hOutL hEvOrig
    rw [hInL] at hLuOrig
    cases hAEvO : envOrig aId with
    | none => simp [lookupAll, hAEvO] at hLuOrig
    | some tA =>
      cases hBEvO : envOrig bId with
      | none => simp [lookupAll, hAEvO, hBEvO] at hLuOrig
      | some tB =>
        simp [lookupAll, hAEvO, hBEvO] at hLuOrig
        rcases hLuOrig with rfl
        have hAEvL : envLift aId = some tA := (hInv.agreeOrig aId hAMem).trans hAEvO
        have hBEvL : envLift bId = some tB := (hInv.agreeOrig bId hBMem).trans hBEvO
        obtain ⟨_, tA', hAEvL', hATSh⟩ := hInv.tySound aId aTy hATy
        have htAEq : tA' = tA := some_eq_of_eq_some hAEvL' hAEvL
        rcases htAEq with rfl
        obtain ⟨_, tB', hBEvL', hStB⟩ := hInv.staticSound bId bInfo hBInfo
        have htBEq : tB' = tB := some_eq_of_eq_some hBEvL' hBEvL
        rcases htBEq with rfl
        rw [hOp, hOutTyEq] at hOpEv
        obtain ⟨aF, bF, yF, htA, htB, htY, hMm⟩ := sem_evalOp_matmul_extract hsem hOpEv
        rcases htA with rfl; rcases htB with rfl; rcases htY with rfl
        have hAFSh : (liftFp16Tensor aF).shape = [1, s, d] := hATSh.trans hASh
        have hBFSh : bF.shape = [1, d, f] := by
          have h1 : bF.shape = bInfo.shape.toList := hStB.2.1
          rw [h1]; exact hBSh
        have hBData : ∀ (di fi : Nat) (_hdi : di < d) (_hfi : fi < f)
            (hi : di * f + fi < shapeProd bF.shape),
            bF.data ⟨di * f + fi, hi⟩ = (f16BytesToWords bInfo.bytes).getD (di * f + fi) 0x0000 := by
          intro di fi _ _ hi
          exact CoreQuantScalar.fp16.inj (hStB.2.2.2 ⟨di * f + fi, hi⟩)
        have hStaticUnch : updateStaticMap st.staticMap nd = st.staticMap := by
          unfold updateStaticMap
          rw [hOp]
        have hAfterIn : ∀ (nv1 aCFUse : Nat) (inNds : List (IRNode CoreOp))
            (env1 : Env CoreQuantScalar) (tACF : TensorVal CoreQuantScalar),
            st.nextVid ≤ nv1 →
            ValidLiftId maxId origAvail nv1 aCFUse →
            evalNodes sem envLift inNds = some env1 →
            (∀ v : Nat, v < st.nextVid → env1 v = envLift v) →
            env1 aCFUse = some tACF →
            SDCFRel s d (liftFp16Tensor aF) tACF →
            let wVid := nv1
            let y4Vid := nv1 + 1
            let wNode : IRNode CoreOp := {
              name := s!"{nd.name}_w"
              op := .const (.fp16 (transposeFp162D bInfo.bytes d f))
              inputs := #[]
              outputs := #[(wVid, { shape := #[f, d, 1, 1], dtype := .fp16 })]
            }
            let convNode : IRNode CoreOp := {
              name := s!"{nd.name}_conv"
              op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
              inputs := #[aCFUse, wVid]
              outputs := #[(y4Vid, { shape := #[1, f, 1, s], dtype := .fp16 })]
            }
            let outRes := emitCFTo3D nd.name y4Vid f s outId (nv1 + 2)
            let emitted := inNds ++ [wNode, convNode] ++ outRes.2
            let st' : LayoutLiftState := {
              st with
              nextVid := outRes.1
              tyMap := recordNodeTypes st.tyMap nd.outputs.toList
              staticMap := updateStaticMap st.staticMap nd
              cfTwin := vidMapSet st.cfTwin outId (y4Vid, s, f)
              revNodes := emitted.reverse ++ st.revNodes
            }
            ∃ newNds envLift',
              st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
              evalNodes sem envLift newNds = some envLift' ∧
              LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
          intro nv1 aCFUse inNds env1 tACF hNv1Ge hValCF hEvIn hPresIn hEnv1CF hRelA
          dsimp only
          obtain ⟨aCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelA
          let wT : TensorVal UInt16 := {
            shape := [f, d, 1, 1]
            data := fun idx => (f16BytesToWords (transposeFp162D bInfo.bytes d f)).getD idx.val 0x0000
          }
          have hWSz : (transposeFp162D bInfo.bytes d f).size = 2 * shapeProd (#[f, d, 1, 1] : Array Nat).toList := by
            rw [transposeFp162D_size bInfo.bytes d f hd hf hBSize]; simp [shapeProd]
          have hWPos : ∀ dim ∈ (#[f, d, 1, 1] : Array Nat).toList, dim > 0 := by
            intro dim hdim; simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega
          let wNode : IRNode CoreOp := {
            name := s!"{nd.name}_w"
            op := .const (.fp16 (transposeFp162D bInfo.bytes d f))
            inputs := #[]
            outputs := #[(nv1, { shape := #[f, d, 1, 1], dtype := .fp16 })]
          }
          let envW := bindOutputs env1 [(nv1, { shape := #[f, d, 1, 1], dtype := .fp16 })] [liftFp16Tensor wT]
          have hEvW : evalNode sem env1 wNode = some envW :=
            evalNode_single (inVals := []) rfl rfl (sem_evalOp_const_fp16 hsem _ _ hWPos hWSz) rfl
          obtain ⟨yCF, hConv, hRelY⟩ := evalCoreMatmul_to_conv1x1 hs hd hf hRelA hBSize hBData hBFSh hMm
          let convNode : IRNode CoreOp := {
            name := s!"{nd.name}_conv"
            op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
            inputs := #[aCFUse, nv1]
            outputs := #[(nv1 + 1, { shape := #[1, f, 1, s], dtype := .fp16 })]
          }
          let envC := bindOutputs envW [(nv1 + 1, { shape := #[1, f, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
          have hACFNeW : aCFUse ≠ nv1 := by have := hValCF.1; omega
          have hEnvW_CF : envW aCFUse = some (liftFp16Tensor aCFF) := by
            dsimp only [envW]; rw [bindOutputs_single_ne _ nv1 _ _ hACFNeW]; exact hEnv1CF
          have hEnvW_W : envW nv1 = some (liftFp16Tensor wT) := bindOutputs_single_self ..
          have hEvC : evalNode sem envW convNode = some envC :=
            evalNode_single (inVals := [liftFp16Tensor aCFF, liftFp16Tensor wT]) rfl
              (by dsimp only [convNode]; simp [lookupAll, hEnvW_CF, hEnvW_W])
              (sem_evalOp_conv_1x1 hsem hConv) hRelY.2.2.2.1
          have hEnvC_Y4 : envC (nv1 + 1) = some (liftFp16Tensor yCF) := bindOutputs_single_self ..
          have hOutLtNv1 : (outId : Nat) < nv1 := Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hInv.nextGe hNv1Ge)
          have hOutEv := emitCFTo3D_eval hsem nd.name (nv1 + 1) f s outId (nv1 + 2) envC hf hs
            hRelY.2.2.2.1 (by omega) hEnvC_Y4
          have hOutWf := emitCFTo3D_wf nd.name (nv1 + 1) f s outId (nv1 + 2) [nv1 + 1] hf hs
            (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
            (fun hm => by simp at hm; exact Nat.ne_of_lt (Nat.lt_trans hOutLtNv1 (Nat.lt_succ_self nv1)) hm)
            (Nat.lt_trans hOutLtNv1 (by omega))
          cases hOutEq : emitCFTo3D nd.name (nv1 + 1) f s outId (nv1 + 2) with
          | mk nv2 outNds =>
          rw [hOutEq] at hOutEv hOutWf
          dsimp only at hOutEv hOutWf ⊢
          obtain ⟨env2, tOut, hEvOut, hPresOut, hEnv2Out, hRelOut⟩ := hOutEv
          have hNv2Ge : nv1 + 2 ≤ nv2 := hOutWf.1
          have htOutEq : tOut = liftFp16Tensor yF := sdcfRel_left_unique hRelOut hRelY
          rcases htOutEq with rfl
          have hPresPre : ∀ v : Nat, v < st.nextVid → v ≠ outId → env2 v = envLift v := by
            intro v hlt hne
            have h1 : env2 v = envC v := hPresOut v (Or.inl (by omega)) hne
            have h2 : envC v = envW v := bindOutputs_single_ne envW (nv1 + 1) _ _ (by omega)
            have h3 : envW v = env1 v := bindOutputs_single_ne env1 nv1 _ _ (by omega)
            exact h1.trans (h2.trans (h3.trans (hPresIn v hlt)))
          have hPresOrig : ∀ v : Nat, v ∈ origAvail → env2 v = envLift v := fun v hv =>
            hPresPre v (Nat.lt_of_lt_of_le (hInv.origLt v hv) hInv.nextGe) (fun h => hOutDisj (h ▸ hv))
          have hPresVal : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → env2 v = envLift v :=
            fun v hv => hPresPre v hv.1 (validLiftId_ne_new_orig hv hOutLt hOutDisj)
          have hEnv2Y4 : env2 (nv1 + 1) = some (liftFp16Tensor yCF) := by
            have hNe : nv1 + 1 ≠ outId := Nat.ne_of_gt (Nat.lt_trans hOutLtNv1 (Nat.lt_succ_self nv1))
            rw [hPresOut (nv1 + 1) (Or.inl (by omega)) hNe, hEnvC_Y4]
          have hEvalEmitted : evalNodes sem envLift (inNds ++ [wNode, convNode] ++ outNds) = some env2 := by
            rw [evalNodes_append, evalNodes_append, hEvIn]
            simp only [evalNodes, hEvW, hEvC, hEvOut]
          refine ⟨inNds ++ [wNode, convNode] ++ outNds, env2, ?_, hEvalEmitted, {
            nextGe := by dsimp only; have := hInv.nextGe; omega
            origLt := fun v hv => by
              rw [hOutIds] at hv
              rcases List.mem_append.mp hv with h1 | h2
              · exact hInv.origLt v h1
              · simp at h2; subst h2; exact hOutLt
            agreeOrig := fun v hv => by
              rw [hOutIds] at hv
              rcases List.mem_append.mp hv with hOld | hNew
              · have hNe : v ≠ outId := fun h => hOutDisj (h ▸ hOld)
                rw [hPresOrig v hOld, hEnvOrig1, bindOutputs_single_ne envOrig outId _ _ hNe]
                exact hInv.agreeOrig v hOld
              · simp at hNew; subst hNew
                rw [hEnv2Out, hEnvOrig1, bindOutputs_single_self]
            tySound := fun v ty hGet => by
              rw [hOutL] at hGet
              simp only [recordNodeTypes] at hGet
              by_cases heq : v = outId
              · subst heq
                by_cases hlt : v < st.tyMap.size
                · rw [vidMapGet_set_eq st.tyMap v outTy hlt] at hGet
                  obtain rfl := Option.some.inj hGet
                  exact ⟨by rw [hOutIds]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl),
                    liftFp16Tensor yF, hEnv2Out, hYSh⟩
                · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
              · rw [vidMapGet_set_ne st.tyMap outId v outTy heq] at hGet
                obtain ⟨hMem, t, hEv, hSh⟩ := hInv.tySound v ty hGet
                exact ⟨List.mem_append_left _ hMem, t, (hPresOrig v hMem).trans hEv, hSh⟩
            staticSound := fun v info hGet => by
              rw [hStaticUnch] at hGet
              obtain ⟨hMem, t, hEv, hRelS⟩ := hInv.staticSound v info hGet
              exact ⟨List.mem_append_left _ hMem, t, (hPresOrig v hMem).trans hEv, hRelS⟩
            cfSound := fun v vCF s' d' hGet => by
              by_cases heq : v = outId
              · subst heq
                by_cases hlt : v < st.cfTwin.size
                · rw [vidMapGet_set_eq st.cfTwin v (nv1 + 1, s, f) hlt] at hGet
                  have hTup := Option.some.inj hGet
                  rcases Prod.mk.inj hTup with ⟨rfl, hT2⟩
                  rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                  exact ⟨by rw [hOutIds]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl),
                    validLiftId_of_fresh (by have := hInv.nextGe; omega) (by dsimp only; omega),
                    liftFp16Tensor yF, liftFp16Tensor yCF, hEnv2Out, hEnv2Y4, hRelY⟩
                · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
              · rw [vidMapGet_set_ne st.cfTwin outId v (nv1 + 1, s, f) heq] at hGet
                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.cfSound v vCF s' d' hGet
                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                  t1, t2, (hPresOrig v hMem).trans h1, (hPresVal vCF hVal).trans h2, hR⟩
            tr0321Sound := fun v v4 s' d' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0321Sound v v4 s' d' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            sliceSound := fun v v4 off endOff d' s' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceSound v v4 off endOff d' s' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            trChunkSound := fun v v4 off endOff d' s' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound v v4 off endOff d' s' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            qkvViewSound := fun v vCF s' f' off' a' b' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.qkvViewSound v vCF s' f' off' a' b' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vCF hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            tr0132Sound := fun v vSrc c w s' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0132Sound v vSrc c w s' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            sliceH2Sound := fun v vSrc c w s' off endOff hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceH2Sound v vSrc c w s' off endOff hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            trHWChunkSound := fun v vSrc c w s' off endOff hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound v vSrc c w s' off endOff hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
          }⟩
          · simp [List.reverse_append, List.append_assoc, wNode, convNode]
        have hEmitInCase :
            let inRes := emit3DToCF nd.name aId s d st.nextVid
            let wVid := inRes.1
            let y4Vid := inRes.1 + 1
            let wNode : IRNode CoreOp := {
              name := s!"{nd.name}_w"
              op := .const (.fp16 (transposeFp162D bInfo.bytes d f))
              inputs := #[]
              outputs := #[(wVid, { shape := #[f, d, 1, 1], dtype := .fp16 })]
            }
            let convNode : IRNode CoreOp := {
              name := s!"{nd.name}_conv"
              op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
              inputs := #[inRes.2.1, wVid]
              outputs := #[(y4Vid, { shape := #[1, f, 1, s], dtype := .fp16 })]
            }
            let outRes := emitCFTo3D nd.name y4Vid f s outId (inRes.1 + 2)
            let emitted := inRes.2.2 ++ [wNode, convNode] ++ outRes.2
            let st' : LayoutLiftState := {
              st with
              nextVid := outRes.1
              tyMap := recordNodeTypes st.tyMap nd.outputs.toList
              staticMap := updateStaticMap st.staticMap nd
              cfTwin := vidMapSet st.cfTwin outId (y4Vid, s, f)
              revNodes := emitted.reverse ++ st.revNodes
            }
            ∃ newNds envLift',
              st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
              evalNodes sem envLift newNds = some envLift' ∧
              LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
          have hInEv := emit3DToCF_eval hsem nd.name aId s d st.nextVid envLift hs hd hAFSh
            (Nat.lt_of_lt_of_le hALt hInv.nextGe) hAEvL
          have hInWf := emit3DToCF_wf nd.name aId s d st.nextVid [aId] hs hd
            (fun u hu => by simp at hu; subst hu; exact Nat.lt_of_lt_of_le hALt hInv.nextGe)
            (List.mem_singleton.mpr rfl)
          dsimp only
          cases hInEq : emit3DToCF nd.name aId s d st.nextVid with
          | mk nv1 rest =>
          cases rest with | mk aCFUse inNds =>
          rw [hInEq] at hInEv hInWf
          dsimp only at hInEv hInWf ⊢
          obtain ⟨env1, tACF, hEvIn, hPresIn, hEnv1CF, hRelA⟩ := hInEv
          exact hAfterIn nv1 aCFUse inNds env1 tACF hInWf.1
            (validLiftId_of_fresh (Nat.le_trans hInv.nextGe hInWf.2.1) hInWf.2.2.1)
            hEvIn (fun v hlt => hPresIn v (Or.inl hlt)) hEnv1CF hRelA
        dsimp only
        cases hCf : vidMapGet st.cfTwin aId with
        | none =>
          dsimp only; exact hEmitInCase
        | some entry =>
          rcases entry with ⟨aCF, s', d'⟩
          dsimp only
          by_cases hSD : (s' == s && d' == d) = true
          · simp only [hSD, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hSD
            rcases hSD with ⟨rfl, rfl⟩
            obtain ⟨_, hValCF, tSD, tACF, hEvSD, hEvCF, hRelA⟩ := hInv.cfSound aId aCF s' d' hCf
            have hTSEq : tSD = liftFp16Tensor aF := some_eq_of_eq_some hEvSD hAEvL
            rcases hTSEq with rfl
            exact hAfterIn st.nextVid aCF [] envLift tACF (Nat.le_refl _) hValCF rfl (fun _ _ => rfl) hEvCF hRelA
          · simp only [ite_eq_right (fun h => absurd h hSD)]
            exact hEmitInCase

end Vane.Proofs
