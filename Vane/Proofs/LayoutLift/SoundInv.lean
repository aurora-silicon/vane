module

public import Vane.IR.Passes.LayoutLift
public import Vane.Proofs.LayoutLift.Sem
public import Vane.Proofs.LayoutLift.Rels
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.LayoutLift.Emitter
import Vane.Proofs.LayoutLift.Helpers

public section

/-!
# Semantic Invariant (`Vane.Proofs.LayoutLift.SoundInv`)

`ValidLiftId`, `LiftSemInv` invariant, static-map soundness, and
`sem_evalOp_*` extraction lemmas. Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

@[expose]
def ValidLiftId (maxId : Nat) (origAvail : List Nat) (nextVid : Nat) (v : Nat) : Prop :=
  v < nextVid ∧ (v < maxId → v ∈ origAvail)

theorem validLiftId_of_mem_orig {maxId : Nat} {origAvail : List Nat} {nextVid v : Nat}
    (hOrigLt : ∀ u : Nat, u ∈ origAvail → u < maxId) (hGe : maxId ≤ nextVid) (hv : v ∈ origAvail) :
    ValidLiftId maxId origAvail nextVid v :=
  ⟨Nat.lt_of_lt_of_le (hOrigLt v hv) hGe, fun _ => hv⟩

theorem validLiftId_of_fresh {maxId : Nat} {origAvail : List Nat} {nextVid v : Nat}
    (hLo : maxId ≤ v) (hHi : v < nextVid) :
    ValidLiftId maxId origAvail nextVid v :=
  ⟨hHi, fun hlt => absurd (Nat.lt_of_lt_of_le hlt hLo) (Nat.lt_irrefl _)⟩

theorem validLiftId_mono {maxId : Nat} {origAvail extra : List Nat} {nv1 nv2 v : Nat}
    (h : ValidLiftId maxId origAvail nv1 v) (hle : nv1 ≤ nv2) :
    ValidLiftId maxId (origAvail ++ extra) nv2 v :=
  ⟨Nat.lt_of_lt_of_le h.1 hle, fun hlt => List.mem_append_left _ (h.2 hlt)⟩

theorem validLiftId_ne_new_orig {maxId : Nat} {origAvail : List Nat} {nextVid v o : Nat}
    (hv : ValidLiftId maxId origAvail nextVid v) (hoLt : o < maxId) (hoNot : o ∉ origAvail) :
    v ≠ o := by
  intro heq; subst heq; exact hoNot (hv.2 hoLt)

theorem validLiftId_ne_fresh {maxId : Nat} {origAvail : List Nat} {nextVid v fv : Nat}
    (hv : ValidLiftId maxId origAvail nextVid v) (hfv : nextVid ≤ fv) :
    v ≠ fv := by
  have := hv.1; omega

structure LiftSemInv (maxId : Nat) (origAvail : List Nat)
    (envOrig envLift : Env CoreQuantScalar) (st : LayoutLiftState) : Prop where
  nextGe : maxId ≤ st.nextVid
  origLt : ∀ v : Nat, v ∈ origAvail → v < maxId
  agreeOrig : ∀ v : Nat, v ∈ origAvail → envLift v = envOrig v
  tySound : ∀ (v : Nat) (ty : TensorType), vidMapGet st.tyMap v = some ty →
    v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ t.shape = ty.shape.toList
  staticSound : ∀ (v : Nat) (info : StaticFp16Info), vidMapGet st.staticMap v = some info →
    v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ StaticRel info.shape.toList info.bytes t
  cfSound : ∀ (v vCF s d : Nat), vidMapGet st.cfTwin v = some (vCF, s, d) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vCF ∧
    ∃ tSD tCF, envLift v = some tSD ∧ envLift vCF = some tCF ∧ SDCFRel s d tSD tCF
  tr0321Sound : ∀ (v v4 s d : Nat), vidMapGet st.tr0321Map v = some (v4, s, d) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid v4 ∧
    ∃ t4 t4t, envLift v4 = some t4 ∧ envLift v = some t4t ∧ Tr0321Rel s d t4 t4t
  sliceSound : ∀ (v v4 off endOff d s : Nat), vidMapGet st.sliceC1Map v = some (v4, off, endOff, d, s) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid v4 ∧
    ∃ t4 tSl, envLift v4 = some t4 ∧ envLift v = some tSl ∧ SliceC1Rel off endOff d s t4 tSl
  trChunkSound : ∀ (v v4 off endOff d s : Nat), vidMapGet st.trChunkMap v = some (v4, off, endOff, d, s) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid v4 ∧
    ∃ t4 tTr, envLift v4 = some t4 ∧ envLift v = some tTr ∧ TrChunkRel off endOff d s t4 tTr
  qkvViewSound : ∀ (v vCF s f off a b : Nat), vidMapGet st.qkvViewMap v = some (vCF, s, f, off, a, b) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vCF ∧
    ∃ tCF t4, envLift vCF = some tCF ∧ envLift v = some t4 ∧ QkvViewRel s f off a b tCF t4
  tr0132Sound : ∀ (v vSrc c w s : Nat), vidMapGet st.tr0132Map v = some (vSrc, c, w, s) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vSrc ∧
    ∃ tSrc tTr, envLift vSrc = some tSrc ∧ envLift v = some tTr ∧ Tr0132Rel c w s tSrc tTr
  sliceH2Sound : ∀ (v vSrc c w s off endOff : Nat), vidMapGet st.sliceH2Map v = some (vSrc, c, w, s, off, endOff) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vSrc ∧
    ∃ tSrc tSl, envLift vSrc = some tSrc ∧ envLift v = some tSl ∧ SliceH2Rel c w s off endOff tSrc tSl
  trHWChunkSound : ∀ (v vSrc c w s off endOff : Nat), vidMapGet st.trHWChunkMap v = some (vSrc, c, w, s, off, endOff) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vSrc ∧
    ∃ tSrc tCh, envLift vSrc = some tSrc ∧ envLift v = some tCh ∧ TrHWChunkRel c w s off endOff tSrc tCh

theorem shapesMatch_bindOutputs_mem {α : Type} (env : Env α)
    (outs : List (ValueId × TensorType)) (vals : List (TensorVal α))
    (hsm : shapesMatch outs vals = true) (hnd : (outs.map Prod.fst).Nodup) :
    ∀ v ty, (v, ty) ∈ outs → ∃ t, bindOutputs env outs vals v = some t ∧ t.shape = ty.shape.toList := by
  induction outs generalizing env vals with
  | nil => intro _ _ h; cases h
  | cons o rest ih =>
    rcases o with ⟨oid, oty⟩
    cases vals with
    | nil => simp [shapesMatch] at hsm
    | cons val vrest =>
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [List.map_cons, List.nodup_cons] at hnd
      intro v ty hv
      rcases List.mem_cons.mp hv with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hNotIn : ∀ p ∈ rest, p.1 ≠ v := fun p hp heq =>
          hnd.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
        refine ⟨val, ?_, hsm.1⟩
        unfold bindOutputs
        rw [bindOutputs_not_mem (env.set v val) rest vrest v hNotIn]
        simp [Env.set]
      · exact ih (env.set oid val) vrest hsm.2 hnd.2 v ty hMem

theorem recordNodeTypes_sound {origAvail : List Nat}
    {envLift : Env CoreQuantScalar} {tyMap : Array (Option TensorType)}
    {outs : List (ValueId × TensorType)} {vals : List (TensorVal CoreQuantScalar)}
    (hTyPrev : ∀ (v : Nat) (ty : TensorType), vidMapGet tyMap v = some ty →
      v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ t.shape = ty.shape.toList)
    (hDisj : ∀ o ∈ outs, o.1 ∉ origAvail)
    (hSm : shapesMatch outs vals = true)
    (hNodup : (outs.map Prod.fst).Nodup) :
    ∀ (v : Nat) (ty : TensorType), vidMapGet (recordNodeTypes tyMap outs) v = some ty →
      v ∈ origAvail ++ outs.map Prod.fst ∧
      ∃ t, bindOutputs envLift outs vals v = some t ∧ t.shape = ty.shape.toList := by
  induction outs generalizing tyMap envLift vals origAvail with
  | nil =>
    intro v ty hGet
    cases vals with
    | nil =>
      obtain ⟨hMem, t, hEv, hSh⟩ := hTyPrev v ty hGet
      exact ⟨by simpa using hMem, t, hEv, hSh⟩
    | cons _ _ => simp [shapesMatch] at hSm
  | cons o rest ih =>
    rcases o with ⟨oid, oty⟩
    cases vals with
    | nil => simp [shapesMatch] at hSm
    | cons val vrest =>
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hSm
      simp only [List.map_cons, List.nodup_cons] at hNodup
      unfold recordNodeTypes bindOutputs
      have hStep : ∀ (v : Nat) (ty : TensorType), vidMapGet (vidMapSet tyMap oid oty) v = some ty →
          v ∈ origAvail ++ [oid] ∧ ∃ t, (envLift.set oid val) v = some t ∧ t.shape = ty.shape.toList := by
        intro v ty hGet
        by_cases heq : v = oid
        · subst heq
          by_cases hlt : v < tyMap.size
          · rw [vidMapGet_set_eq tyMap v oty hlt] at hGet
            obtain rfl := Option.some.inj hGet
            exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), val, by simp [Env.set], hSm.1⟩
          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
        · rw [vidMapGet_set_ne tyMap oid v oty heq] at hGet
          obtain ⟨hMem, t, hEv, hSh⟩ := hTyPrev v ty hGet
          exact ⟨List.mem_append_left _ hMem, t, by simp [Env.set, heq, hEv], hSh⟩
      have hDisjRest : ∀ p ∈ rest, p.1 ∉ origAvail ++ [oid] := by
        intro p hp hm
        rcases List.mem_append.mp hm with hO | hS
        · exact hDisj p (List.mem_cons_of_mem _ hp) hO
        · simp only [List.mem_singleton] at hS
          exact hNodup.1 (List.mem_map.mpr ⟨p, hp, hS⟩)
      intro v ty hGet
      have hRec := ih (origAvail := origAvail ++ [oid]) hStep hDisjRest hSm.2 hNodup.2 v ty hGet
      simpa [List.append_assoc] using hRec

theorem initInputTypes_sound {env : Env CoreQuantScalar} {maxId : Nat} :
    ∀ (ins : List (ValueId × String × TensorType)),
      inputShapesMatch env ins = true →
      (ins.map Prod.fst).Nodup →
      ∀ (v : Nat) (ty : TensorType), vidMapGet (initInputTypes maxId ins) v = some ty →
        v ∈ ins.map Prod.fst ∧ ∃ t, env v = some t ∧ t.shape = ty.shape.toList := by
  intro ins
  induction ins with
  | nil =>
    intro _ _ v ty hGet
    simp [initInputTypes, vidMapGet_replicate_none] at hGet
  | cons entry rest ih =>
    rcases entry with ⟨vid, nm, ty0⟩
    intro hMatch hNodup v ty hGet
    unfold inputShapesMatch at hMatch
    cases hv : env vid with
    | none => rw [hv] at hMatch; cases hMatch
    | some t0 =>
      rw [hv] at hMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      simp only [List.map_cons, List.nodup_cons] at hNodup
      unfold initInputTypes at hGet
      by_cases heq : v = vid
      · subst heq
        by_cases hlt : v < (initInputTypes maxId rest).size
        · rw [vidMapGet_set_eq _ v ty0 hlt] at hGet
          obtain rfl := Option.some.inj hGet
          exact ⟨List.mem_cons_self .., t0, hv, hMatch.1⟩
        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
      · rw [vidMapGet_set_ne _ vid v ty0 heq] at hGet
        obtain ⟨hMem, t, hEv, hSh⟩ := ih hMatch.2 hNodup.2 v ty hGet
        exact ⟨List.mem_cons_of_mem _ hMem, t, hEv, hSh⟩

theorem updateStaticMap_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {origAvail : List Nat}
    {envLift envLift1 : Env CoreQuantScalar} {staticMap : Array (Option StaticFp16Info)}
    {nd : IRNode CoreOp}
    (hStPrev : ∀ (v : Nat) (info : StaticFp16Info), vidMapGet staticMap v = some info →
      v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ StaticRel info.shape.toList info.bytes t)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hEv : evalNode sem envLift nd = some envLift1) :
    ∀ (v : Nat) (info : StaticFp16Info), vidMapGet (updateStaticMap staticMap nd) v = some info →
      v ∈ origAvail ++ nd.outputIds ∧ ∃ t, envLift1 v = some t ∧ StaticRel info.shape.toList info.bytes t := by
  obtain ⟨inVals, outVals, hLu, hOpEv, hSm, rfl⟩ := evalNode_some hEv
  have hOldPres : ∀ (v : Nat) (info : StaticFp16Info), vidMapGet staticMap v = some info →
      v ∈ origAvail ++ nd.outputIds ∧
      ∃ t, bindOutputs envLift nd.outputs.toList outVals v = some t ∧ StaticRel info.shape.toList info.bytes t := by
    intro v info hGet
    obtain ⟨hMem, t, hEvV, hRel⟩ := hStPrev v info hGet
    refine ⟨List.mem_append_left _ hMem, t, ?_, hRel⟩
    rw [bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
      hNdDisj v (List.mem_map.mpr ⟨o, ho, heq⟩) hMem), hEvV]
  have hSetCase : ∀ (outId : ValueId) (outTy : TensorType) (newInfo : StaticFp16Info) (outT : TensorVal CoreQuantScalar),
      nd.outputs.toList = [(outId, outTy)] →
      outVals = [outT] →
      StaticRel newInfo.shape.toList newInfo.bytes outT →
      ∀ (v : Nat) (info : StaticFp16Info), vidMapGet (vidMapSet staticMap outId newInfo) v = some info →
        v ∈ origAvail ++ nd.outputIds ∧
        ∃ t, bindOutputs envLift nd.outputs.toList outVals v = some t ∧ StaticRel info.shape.toList info.bytes t := by
    intro outId outTy newInfo outT hOutL hOV hRel v info hGet
    by_cases heq : v = outId
    · subst heq
      by_cases hlt : v < staticMap.size
      · rw [vidMapGet_set_eq staticMap v newInfo hlt] at hGet
        obtain rfl := Option.some.inj hGet
        rw [hOutL, hOV]
        exact ⟨List.mem_append_right _ (by simp [IRNode.outputIds, hOutL]), outT, bindOutputs_single_self .., hRel⟩
      · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
    · rw [vidMapGet_set_ne staticMap outId v newInfo heq] at hGet
      exact hOldPres v info hGet
  unfold updateStaticMap
  split
  · rename_i bs outId outTy hOp hInL hOutL
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨hDt, hPos⟩, hSz⟩
      rw [hInL] at hLu; cases hLu
      rw [hOutL] at hOpEv hSm
      cases outVals with
      | nil => simp [shapesMatch] at hSm
      | cons outT restO =>
        cases restO with
        | cons _ _ => simp [shapesMatch] at hSm
        | nil =>
          rw [hOp] at hOpEv
          simp only [List.map_cons, List.map_nil] at hOpEv
          have hDtEq : outTy.dtype = .fp16 := by
            cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at hDt; cases hDt
          have hRel := staticRel_of_const_fp16 hsem hDtEq hPos hSz hOpEv
          exact hSetCase outId outTy { shape := outTy.shape, bytes := bs } outT hOutL rfl hRel
    · exact hOldPres
  · rename_i c0 c1 outId outTy hOp hInL hOutL
    split
    · rename_i i0 i1 hG0 hG1
      split
      · rename_i r0 f0 r1 f1 rO fO hSh0 hSh1 hShO
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨_, hr0⟩, hr1⟩, hf0⟩, hf01⟩, hfO⟩, hrO⟩, _⟩, _⟩
          rcases hf01 with rfl; rcases hfO.symm with rfl; rcases hrO.symm with rfl
          obtain ⟨_, t0, ht0, hSt0⟩ := hStPrev c0 i0 hG0
          obtain ⟨_, t1, ht1, hSt1⟩ := hStPrev c1 i1 hG1
          rw [hSh0] at hSt0; rw [hSh1] at hSt1
          rw [hInL] at hLu; simp [lookupAll, ht0, ht1] at hLu; subst hLu
          rw [hOutL] at hOpEv hSm
          cases outVals with
          | nil => simp [shapesMatch] at hSm
          | cons outT restO =>
            cases restO with
            | cons _ _ => simp [shapesMatch] at hSm
            | nil =>
              simp only [List.map_cons, List.map_nil] at hOpEv
              rw [hOp, hsem.viewLaw.concat_law _ _ _ _ rfl] at hOpEv
              cases hCat : evalConcat 1 [t0, t1] with
              | none => rw [hCat] at hOpEv; cases hOpEv
              | some tO =>
                rw [hCat] at hOpEv; simp at hOpEv; subst hOpEv
                have hRel := staticRel_of_concat1 hr0 hr1 hf0 hSt0 hSt1 hCat
                exact hSetCase outId outTy { shape := #[1, r0 + r1, f0], bytes := i0.bytes ++ i1.bytes } tO hOutL rfl hRel
        · exact hOldPres
      · exact hOldPres
    · exact hOldPres
  · rename_i beg en stp srcId outId outTy hOp hInL hOutL
    split
    · rename_i srcInfo hGSrc
      split
      · rename_i fS fO hSrcSh hOSh
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨_, hfS⟩, hfO⟩, hBeg⟩, hEn⟩, hStp⟩, _⟩
          rcases hfO.symm with rfl; subst hBeg; subst hEn; subst hStp
          obtain ⟨_, tSrc, htSrc, hStSrc⟩ := hStPrev srcId srcInfo hGSrc
          rw [hSrcSh] at hStSrc
          rw [hInL] at hLu; simp [lookupAll, htSrc] at hLu; subst hLu
          rw [hOutL] at hOpEv hSm
          cases outVals with
          | nil => simp [shapesMatch] at hSm
          | cons outT restO =>
            cases restO with
            | cons _ _ => simp [shapesMatch] at hSm
            | nil =>
              simp only [List.map_cons, List.map_nil] at hOpEv
              rw [hOp, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
              cases hSl : evalSlice #[0, 0, 0] #[1, 1, fS] #[1, 1, 1] tSrc with
              | none => rw [hSl] at hOpEv; cases hOpEv
              | some tO =>
                rw [hSl] at hOpEv; simp at hOpEv; subst hOpEv
                have hRel := staticRel_of_slice1 hfS hStSrc hSl
                exact hSetCase outId outTy { shape := #[1, 1, fS], bytes := srcInfo.bytes.extract 0 (2 * fS) } tO hOutL rfl hRel
        · exact hOldPres
      · exact hOldPres
    · exact hOldPres
  · exact hOldPres

theorem lookupAll_congr_mem {α : Type} {env1 env2 : Env α} {ids : List ValueId}
    (h : ∀ v ∈ ids, env1 v = env2 v) :
    lookupAll env1 ids = lookupAll env2 ids := by
  induction ids with
  | nil => rfl
  | cons x rest ih =>
    simp only [lookupAll, h x (List.mem_cons_self ..), ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

theorem shapesMatch_length {α : Type} :
    ∀ (os : List (ValueId × TensorType)) (vs : List (TensorVal α)),
      shapesMatch os vs = true → os.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [shapesMatch] at h
  | _ :: _, [], h => by simp [shapesMatch] at h
  | _ :: os, _ :: vs, h => by
    simp only [shapesMatch, Bool.and_eq_true] at h
    exact congrArg Nat.succ (shapesMatch_length os vs h.2)

theorem bindOutputs_mem_eq {α : Type} :
    ∀ (os : List (ValueId × TensorType)) (vs : List (TensorVal α)) (e1 e2 : Env α) (v : ValueId),
      os.length = vs.length → v ∈ os.map Prod.fst →
      bindOutputs e1 os vs v = bindOutputs e2 os vs v
  | [], _, _, _, _, _, hm => by cases hm
  | _ :: _, [], _, _, _, hlen, _ => by cases hlen
  | o :: rest, val :: vrest, e1, e2, v, hlen, hm => by
    unfold bindOutputs
    by_cases hRest : v ∈ rest.map Prod.fst
    · exact bindOutputs_mem_eq rest vrest (e1.set o.1 val) (e2.set o.1 val) v (Nat.succ.inj hlen) hRest
    · have hEqV : v = o.1 := by
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with rfl | h2
        · rfl
        · exact absurd h2 hRest
      rw [hEqV]
      rw [bindOutputs_not_mem (e1.set o.1 val) rest vrest o.1 (fun p hp heq => hRest (List.mem_map.mpr ⟨p, hp, hEqV ▸ heq⟩)),
          bindOutputs_not_mem (e2.set o.1 val) rest vrest o.1 (fun p hp heq => hRest (List.mem_map.mpr ⟨p, hp, hEqV ▸ heq⟩))]
      simp [Env.set]

theorem liftSemInv_keep_node {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    ∃ envLift1,
      evalNode sem envLift nd = some envLift1 ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 {
        st with
        tyMap := recordNodeTypes st.tyMap nd.outputs.toList
        staticMap := updateStaticMap st.staticMap nd
        revNodes := nd :: st.revNodes
      } := by
  obtain ⟨inVals, outVals, hLu, hOpEv, hSm, rfl⟩ := evalNode_some hEvOrig
  have hLuLift : lookupAll envLift nd.inputs.toList = some inVals := by
    rw [lookupAll_congr_mem (fun v hv => hInv.agreeOrig v (hNdIn v hv))]; exact hLu
  have hEvLift : evalNode sem envLift nd = some (bindOutputs envLift nd.outputs.toList outVals) := by
    unfold evalNode
    rw [hLuLift]; dsimp only; rw [hOpEv]; dsimp only; rw [hSm]; rfl
  have hPresValid : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v →
      bindOutputs envLift nd.outputs.toList outVals v = envLift v := by
    intro v hv
    exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
      validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
        (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
  have hPresOrig : ∀ v : Nat, v ∈ origAvail →
      bindOutputs envLift nd.outputs.toList outVals v = envLift v :=
    fun v hv => hPresValid v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
  refine ⟨bindOutputs envLift nd.outputs.toList outVals, hEvLift, {
    nextGe := hInv.nextGe
    origLt := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact hInv.origLt v h1
      · exact hNdLt v h2
    agreeOrig := fun v hv => by
      rcases List.mem_append.mp hv with hOld | hNew
      · rw [hPresOrig v hOld,
            bindOutputs_not_mem envOrig nd.outputs.toList outVals v (fun o ho heq =>
              hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩) (heq ▸ hOld))]
        exact hInv.agreeOrig v hOld
      · exact bindOutputs_mem_eq nd.outputs.toList outVals envLift envOrig v (shapesMatch_length _ _ hSm) hNew
    tySound := recordNodeTypes_sound hInv.tySound
      (fun o ho => hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) hSm hNdNodup
    staticSound := updateStaticMap_sound hsem hInv.staticSound hNdDisj hEvLift
    cfSound := fun v vCF s d hGet => by
      obtain ⟨hMem, hValCF, tSD, tCF, hEvSD, hEvCF, hRel⟩ := hInv.cfSound v vCF s d hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValCF (Nat.le_refl _),
        tSD, tCF, by rw [hPresOrig v hMem, hEvSD], by rw [hPresValid vCF hValCF, hEvCF], hRel⟩
    tr0321Sound := fun v v4 s d hGet => by
      obtain ⟨hMem, hVal4, t4, t4t, hEv4, hEvT, hRel⟩ := hInv.tr0321Sound v v4 s d hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal4 (Nat.le_refl _),
        t4, t4t, by rw [hPresValid v4 hVal4, hEv4], by rw [hPresOrig v hMem, hEvT], hRel⟩
    sliceSound := fun v v4 off endOff d s hGet => by
      obtain ⟨hMem, hVal4, t4, tSl, hEv4, hEvSl, hRel⟩ := hInv.sliceSound v v4 off endOff d s hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal4 (Nat.le_refl _),
        t4, tSl, by rw [hPresValid v4 hVal4, hEv4], by rw [hPresOrig v hMem, hEvSl], hRel⟩
    trChunkSound := fun v v4 off endOff d s hGet => by
      obtain ⟨hMem, hVal4, t4, tTr, hEv4, hEvTr, hRel⟩ := hInv.trChunkSound v v4 off endOff d s hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal4 (Nat.le_refl _),
        t4, tTr, by rw [hPresValid v4 hVal4, hEv4], by rw [hPresOrig v hMem, hEvTr], hRel⟩
    qkvViewSound := fun v vCF s f off a b hGet => by
      obtain ⟨hMem, hValCF, tCF, t4, hEvCF, hEv4, hRel⟩ := hInv.qkvViewSound v vCF s f off a b hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValCF (Nat.le_refl _),
        tCF, t4, by rw [hPresValid vCF hValCF, hEvCF], by rw [hPresOrig v hMem, hEv4], hRel⟩
    tr0132Sound := fun v vSrc c w s hGet => by
      obtain ⟨hMem, hValSrc, tSrc, tTr, hEvSrc, hEvTr, hRel⟩ := hInv.tr0132Sound v vSrc c w s hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValSrc (Nat.le_refl _),
        tSrc, tTr, by rw [hPresValid vSrc hValSrc, hEvSrc], by rw [hPresOrig v hMem, hEvTr], hRel⟩
    sliceH2Sound := fun v vSrc c w s off endOff hGet => by
      obtain ⟨hMem, hValSrc, tSrc, tSl, hEvSrc, hEvSl, hRel⟩ := hInv.sliceH2Sound v vSrc c w s off endOff hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValSrc (Nat.le_refl _),
        tSrc, tSl, by rw [hPresValid vSrc hValSrc, hEvSrc], by rw [hPresOrig v hMem, hEvSl], hRel⟩
    trHWChunkSound := fun v vSrc c w s off endOff hGet => by
      obtain ⟨hMem, hValSrc, tSrc, tCh, hEvSrc, hEvCh, hRel⟩ := hInv.trHWChunkSound v vSrc c w s off endOff hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValSrc (Nat.le_refl _),
        tSrc, tCh, by rw [hPresValid vSrc hValSrc, hEvSrc], by rw [hPresOrig v hMem, hEvCh], hRel⟩
  }⟩

theorem liftSemInv_add_fresh_cf {maxId : Nat} {origAvail : List Nat}
    {envOrig envLift envLift' : Env CoreQuantScalar} {st : LayoutLiftState}
    {outId : ValueId} {s d : Nat} {tSD tCF : TensorVal CoreQuantScalar}
    {newRev : List (IRNode CoreOp)} {nv' : Nat}
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNvLe : st.nextVid ≤ nv')
    (hPres : ∀ v : Nat, v < st.nextVid → envLift' v = envLift v)
    (hOutMem : outId ∈ origAvail)
    {cfVid : Nat} (hCfRange : maxId ≤ cfVid ∧ cfVid < nv')
    (hEvSD : envLift' outId = some tSD)
    (hEvCF : envLift' cfVid = some tCF)
    (hRel : SDCFRel s d tSD tCF) :
    LiftSemInv maxId origAvail envOrig envLift' {
      st with
      nextVid := nv'
      cfTwin := vidMapSet st.cfTwin outId (cfVid, s, d)
      revNodes := newRev
    } := by
  have hPresOrig : ∀ v : Nat, v ∈ origAvail → envLift' v = envLift v :=
    fun v hv => hPres v (Nat.lt_of_lt_of_le (hInv.origLt v hv) hInv.nextGe)
  have hPresVal : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift' v = envLift v :=
    fun v hv => hPres v hv.1
  have hMono : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → ValidLiftId maxId origAvail nv' v :=
    fun v hv => ⟨Nat.lt_of_lt_of_le hv.1 hNvLe, hv.2⟩
  refine {
    nextGe := Nat.le_trans hInv.nextGe hNvLe
    origLt := hInv.origLt
    agreeOrig := fun v hv => (hPresOrig v hv).trans (hInv.agreeOrig v hv)
    tySound := fun v ty hGet => by
      obtain ⟨hMem, t, hEv, hSh⟩ := hInv.tySound v ty hGet
      exact ⟨hMem, t, (hPresOrig v hMem).trans hEv, hSh⟩
    staticSound := fun v info hGet => by
      obtain ⟨hMem, t, hEv, hRelS⟩ := hInv.staticSound v info hGet
      exact ⟨hMem, t, (hPresOrig v hMem).trans hEv, hRelS⟩
    cfSound := fun v vCF s' d' hGet => by
      by_cases heq : v = outId
      · subst heq
        by_cases hlt : v < st.cfTwin.size
        · rw [vidMapGet_set_eq st.cfTwin v (cfVid, s, d) hlt] at hGet
          have hTup := Option.some.inj hGet
          rcases Prod.mk.inj hTup with ⟨rfl, hT2⟩
          rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
          exact ⟨hOutMem, validLiftId_of_fresh hCfRange.1 hCfRange.2, tSD, tCF, hEvSD, hEvCF, hRel⟩
        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
      · rw [vidMapGet_set_ne st.cfTwin outId v (cfVid, s, d) heq] at hGet
        obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.cfSound v vCF s' d' hGet
        exact ⟨hMem, hMono vCF hVal, t1, t2, (hPresOrig v hMem).trans h1, (hPresVal vCF hVal).trans h2, hR⟩
    tr0321Sound := fun v v4 s' d' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0321Sound v v4 s' d' hGet
      exact ⟨hMem, hMono v4 hVal, t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    sliceSound := fun v v4 off endOff d' s' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceSound v v4 off endOff d' s' hGet
      exact ⟨hMem, hMono v4 hVal, t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    trChunkSound := fun v v4 off endOff d' s' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound v v4 off endOff d' s' hGet
      exact ⟨hMem, hMono v4 hVal, t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    qkvViewSound := fun v vCF s' f' off' a' b' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.qkvViewSound v vCF s' f' off' a' b' hGet
      exact ⟨hMem, hMono vCF hVal, t1, t2, (hPresVal vCF hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    tr0132Sound := fun v vSrc c w s' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0132Sound v vSrc c w s' hGet
      exact ⟨hMem, hMono vSrc hVal, t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    sliceH2Sound := fun v vSrc c w s' off endOff hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceH2Sound v vSrc c w s' off endOff hGet
      exact ⟨hMem, hMono vSrc hVal, t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    trHWChunkSound := fun v vSrc c w s' off endOff hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound v vSrc c w s' off endOff hGet
      exact ⟨hMem, hMono vSrc hVal, t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
  }

theorem tensorType_eq_of_toList {ty : TensorType} {l : List Nat} {dt : DType}
    (hSh : ty.shape.toList = l) (hDt : ty.dtype = dt) :
    ty = { shape := l.toArray, dtype := dt } := by
  cases ty with | mk sh d =>
  dsimp only at hSh hDt
  subst hDt
  congr 1
  exact Array.toList_inj.mp (by simpa using hSh)

theorem unliftFp16Tensors_liftFp16_single (x : TensorVal UInt16) :
    unliftFp16Tensors? [liftFp16Tensor x] = some [x] := by
  simp [unliftFp16Tensors?, unliftFp16Tensor_lift_self]

theorem unliftFp16Tensors_liftFp16_pair (x1 x2 : TensorVal UInt16) :
    unliftFp16Tensors? [liftFp16Tensor x1, liftFp16Tensor x2] = some [x1, x2] := by
  simp [unliftFp16Tensors?, unliftFp16Tensor_lift_self]

theorem sem_evalOp_const_fp16 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (bs : ByteArray) (sh : Array Nat)
    (hPos : ∀ d ∈ sh.toList, d > 0) (hSz : bs.size = 2 * shapeProd sh.toList) :
    sem.evalOp (.const (.fp16 bs)) [] [{ shape := sh, dtype := .fp16 }] =
      some [liftFp16Tensor {
        shape := sh.toList
        data := fun idx => (f16BytesToWords bs).getD idx.val 0x0000
      }] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  have hAllPos : ({ shape := sh, dtype := .fp16 } : TensorType).hasPositiveDims = true := by
    unfold TensorType.hasPositiveDims
    rw [← Array.all_toList]; exact List.all_eq_true.mpr (fun d hd => decide_eq_true (hPos d hd))
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  dsimp only
  rw [show unliftFp16Tensors? [] = some [] from rfl]
  dsimp only [coreFp16EvalCompute, constPayloadToF16Words?]
  simp only [hAllPos, hSz, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, List.map_cons, List.map_nil]

theorem sem_evalOp_conv_1x1 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {aCF wT yCF : TensorVal UInt16} {outTy : TensorType}
    (hConv : evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none aCF wT none outTy = some [yCF]) :
    sem.evalOp (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)
      [liftFp16Tensor aCF, liftFp16Tensor wT] [outTy] = some [liftFp16Tensor yCF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  simp only [unliftFp16Tensor_lift_self, hConv, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, List.map_cons, List.map_nil]

theorem sem_evalOp_matmul_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {tA tB tY : TensorVal CoreQuantScalar} {outTy : TensorType}
    (hEv : sem.evalOp (.matmul false false 0x3c00) [tA, tB] [outTy] = some [tY]) :
    ∃ aF bF yF : TensorVal UInt16,
      tA = liftFp16Tensor aF ∧ tB = liftFp16Tensor bF ∧ tY = liftFp16Tensor yF ∧
      evalCoreMatmulVal false false 0x3c00 aF bF outTy = some [yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hEv
  dsimp only at hEv
  cases hu : unliftFp16Tensors? [tA, tB] with
  | none => rw [hu] at hEv; cases hEv
  | some xs =>
    rw [hu] at hEv
    obtain ⟨aF, bF, rfl, htA, htB⟩ := unliftFp16Tensors_pair hu
    dsimp only [coreFp16EvalCompute] at hEv
    cases hm : evalCoreMatmulVal false false 0x3c00 aF bF outTy with
    | none => rw [hm] at hEv; cases hEv
    | some ys =>
      rw [hm] at hEv
      cases ys with
      | nil => simp at hEv
      | cons yF rest =>
        cases rest with
        | cons _ _ => simp at hEv
        | nil =>
          simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq,
            List.cons.injEq, and_true] at hEv
          exact ⟨aF, bF, yF, htA, htB, hEv.symm, hm⟩

theorem sem_evalOp_elemUnary_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {uop : ElemUnaryOp} {tIn tOut : TensorVal CoreQuantScalar}
    {outTy : TensorType}
    (hEv : sem.evalOp (.elemUnary uop) [tIn] [outTy] = some [tOut]) :
    ∃ xF yF : TensorVal UInt16,
      tIn = liftFp16Tensor xF ∧ tOut = liftFp16Tensor yF ∧
      evalCoreUnaryVal uop xF outTy = some [yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hEv
  dsimp only at hEv
  cases hu : unliftFp16Tensors? [tIn] with
  | none => rw [hu] at hEv; cases hEv
  | some xs =>
    rw [hu] at hEv
    obtain ⟨xF, rfl, htIn⟩ := unliftFp16Tensors_single hu
    dsimp only [coreFp16EvalCompute] at hEv
    cases hm : evalCoreUnaryVal uop xF outTy with
    | none => rw [hm] at hEv; cases hEv
    | some ys =>
      rw [hm] at hEv
      cases ys with
      | nil => simp at hEv
      | cons yF rest =>
        cases rest with
        | cons _ _ => simp at hEv
        | nil =>
          simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq,
            List.cons.injEq, and_true] at hEv
          exact ⟨xF, yF, htIn, hEv.symm, hm⟩

theorem sem_evalOp_elemUnary_mk {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {uop : ElemUnaryOp} {xF yF : TensorVal UInt16} {outTy : TensorType}
    (hU : evalCoreUnaryVal uop xF outTy = some [yF]) :
    sem.evalOp (.elemUnary uop) [liftFp16Tensor xF] [outTy] = some [liftFp16Tensor yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  dsimp only
  rw [unliftFp16Tensors_liftFp16_single]
  dsimp only [coreFp16EvalCompute]
  rw [hU]; rfl

theorem sem_evalOp_elemBinary_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {bop : ElemBinaryOp} {tA tB tOut : TensorVal CoreQuantScalar}
    {outTy : TensorType}
    (hEv : sem.evalOp (.elemBinary bop) [tA, tB] [outTy] = some [tOut]) :
    ∃ aF bF yF : TensorVal UInt16,
      tA = liftFp16Tensor aF ∧ tB = liftFp16Tensor bF ∧ tOut = liftFp16Tensor yF ∧
      evalCoreBinaryVal bop aF bF outTy = some [yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hEv
  dsimp only at hEv
  cases hu : unliftFp16Tensors? [tA, tB] with
  | none => rw [hu] at hEv; cases hEv
  | some xs =>
    rw [hu] at hEv
    obtain ⟨aF, bF, rfl, htA, htB⟩ := unliftFp16Tensors_pair hu
    dsimp only [coreFp16EvalCompute] at hEv
    cases hm : evalCoreBinaryVal bop aF bF outTy with
    | none => rw [hm] at hEv; cases hEv
    | some ys =>
      rw [hm] at hEv
      cases ys with
      | nil => simp at hEv
      | cons yF rest =>
        cases rest with
        | cons _ _ => simp at hEv
        | nil =>
          simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq,
            List.cons.injEq, and_true] at hEv
          exact ⟨aF, bF, yF, htA, htB, hEv.symm, hm⟩

theorem sem_evalOp_elemBinary_mk {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {bop : ElemBinaryOp} {aF bF yF : TensorVal UInt16}
    {outTy : TensorType}
    (hB : evalCoreBinaryVal bop aF bF outTy = some [yF]) :
    sem.evalOp (.elemBinary bop) [liftFp16Tensor aF, liftFp16Tensor bF] [outTy] =
      some [liftFp16Tensor yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  dsimp only
  rw [unliftFp16Tensors_liftFp16_pair]
  dsimp only [coreFp16EvalCompute]
  rw [hB]; rfl

theorem sem_evalOp_lut_extract_fp16 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {act : Vane.Lut.NeActSpec} {tIn tOut : TensorVal CoreQuantScalar}
    {outTy : TensorType}
    (hEv : sem.evalOp (.lut act) [tIn] [outTy] = some [tOut]) :
    ∃ xF : TensorVal UInt16, tIn = liftFp16Tensor xF := by
  obtain ⟨insF, hu⟩ := hsem.lutUnlift act [tIn] [outTy] [tOut] hEv
  obtain ⟨xF, _, htIn⟩ := unliftFp16Tensors_single hu
  exact ⟨xF, htIn⟩

theorem evalNode_single_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    {env env1 : Env CoreQuantScalar} {nd : IRNode CoreOp}
    {outId : ValueId} {outTy : TensorType}
    (hOutL : nd.outputs.toList = [(outId, outTy)])
    (hEv : evalNode sem env nd = some env1) :
    ∃ inVals outVal,
      lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals [outTy] = some [outVal] ∧
      outVal.shape = outTy.shape.toList ∧
      env1 = bindOutputs env [(outId, outTy)] [outVal] := by
  obtain ⟨inVals, outVals, hLu, hOpEv, hSm, rfl⟩ := evalNode_some hEv
  rw [hOutL] at hOpEv hSm
  cases outVals with
  | nil => simp [shapesMatch] at hSm
  | cons outVal restO =>
    cases restO with
    | cons _ _ => simp [shapesMatch] at hSm
    | nil =>
      simp only [shapesMatch, Bool.and_true, beq_iff_eq] at hSm
      simp only [List.map_cons, List.map_nil] at hOpEv
      exact ⟨inVals, outVal, hLu, hOpEv, hSm, by rw [hOutL]⟩

theorem liftSemInv_keep_node_setup {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    ∃ envLift1,
      evalNode sem envLift nd = some envLift1 ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 {
        st with
        tyMap := recordNodeTypes st.tyMap nd.outputs.toList
        staticMap := updateStaticMap st.staticMap nd
        revNodes := nd :: st.revNodes
      } ∧
      (∀ (stFinal : LayoutLiftState),
        stFinal.revNodes = nd :: st.revNodes →
        LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
        ∃ newNds envLift',
          stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
          evalNodes sem envLift newNds = some envLift' ∧
          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal) ∧
      (∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v) ∧
      (∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v) := by
  obtain ⟨envLift1, hEvNdLift, hBase⟩ :=
    liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
  have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
    intro v hv
    obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
    exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
      validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
        (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
  exact ⟨envLift1, hEvNdLift, hBase,
    fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩,
    hPresVal1, fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)⟩

end Vane.Proofs
