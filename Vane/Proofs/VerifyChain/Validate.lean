module

import all Vane.VerifyChain
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag
import Vane.Proofs.BackendStripDag
public import Vane.Spec.ConcurrentMachine
public import Vane.VerifyChain
import Vane.Proofs.BackendDag.PackedInput

public section

/-!
# Elimination Lemmas for `Vane.VerifyChain` (`Vane.Proofs.VerifyChain.Validate`)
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
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.VerifyChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

theorem eb_ok {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with
  | error _ => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact k a hm h

private theorem guardChain_ok {c : Bool} {msg : String} (h : guardChain c msg = .ok ()) :
    c = true := by
  unfold guardChain at h; cases c <;> first | rfl | cases h

theorem eb_guard {β : Type} {P : Prop} {c : Bool} {msg : String}
    {f : Unit → Except String β} {r : β}
    (h : (guardChain c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P :=
  eb_ok h fun ⟨⟩ hg hf => k (guardChain_ok hg) hf

theorem eb_guard_beq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop}
    {a b : α} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardChain (a == b) msg >>= f) = .ok r) (k : a = b → f () = .ok r → P) : P :=
  eb_guard h fun hc hf => k (beq_iff_eq.mp hc) hf

private theorem eb_guard_decide {β : Type} {P Q : Prop} [Decidable Q]
    {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardChain (decide Q) msg >>= f) = .ok r) (k : Q → f () = .ok r → P) : P :=
  eb_guard h fun hc hf => k (of_decide_eq_true hc) hf

private theorem nodeOutputsMatchShape_elim
    {outs : List (ValueId × TensorType)} {vid : ValueId} {sh : Shape4D}
    (h : nodeOutputsMatchShape outs vid sh = true) :
    ∃ oty, (vid, oty) ∈ outs ∧ tensorTypeToShape4D oty "verifyChain: node output" = .ok sh := by
  induction outs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨ov, oty⟩
    unfold nodeOutputsMatchShape at h
    rcases Bool.or_eq_true _ _ |>.mp h with hHit | hRest
    · by_cases hEq : ov == vid
      · simp only [hEq, ↓reduceIte] at hHit
        cases hT : tensorTypeToShape4D oty "verifyChain: node output" with
        | error _ => rw [hT] at hHit; cases hHit
        | ok osh =>
          rw [hT] at hHit
          have hSh : osh = sh := of_decide_eq_true hHit
          have hVid : ov = vid := beq_iff_eq.mp hEq
          subst hSh; subst hVid
          exact ⟨oty, List.mem_cons_self .., hT⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hHit
    · obtain ⟨oty', hMem, hT⟩ := ih hRest
      exact ⟨oty', List.mem_cons_of_mem _ hMem, hT⟩

theorem findNodeOutputShape_elim
    {nodes : Array (IRNode AneOp)} {lo hi : Nat} {vid : ValueId} {sh : Shape4D}
    (h : findNodeOutputShape nodes lo hi vid sh = true) :
    ∃ (ni : Nat) (hLt : ni < nodes.size),
      lo ≤ ni ∧ ni < hi ∧
      ∃ oty, (vid, oty) ∈ nodes[ni].outputs.toList ∧
        tensorTypeToShape4D oty "verifyChain: node output" = .ok sh := by
  unfold findNodeOutputShape at h
  have hGo : ∀ (rem ni : Nat), rem = hi - ni →
      findNodeOutputShape.go nodes hi vid sh ni = true →
      ∃ (k : Nat) (hLt : k < nodes.size),
        ni ≤ k ∧ k < hi ∧
        ∃ oty, (vid, oty) ∈ nodes[k].outputs.toList ∧
          tensorTypeToShape4D oty "verifyChain: node output" = .ok sh := by
    intro rem
    induction rem with
    | zero =>
      intro ni hrem hg
      unfold findNodeOutputShape.go at hg
      have hGe : hi ≤ ni := Nat.sub_eq_zero_iff_le.mp hrem.symm
      simp only [Nat.not_lt.mpr hGe, ↓reduceDIte] at hg; cases hg
    | succ r ih =>
      intro ni hrem hg
      unfold findNodeOutputShape.go at hg
      have hni : ni < hi := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hni, ↓reduceDIte] at hg
      rcases Bool.or_eq_true _ _ |>.mp hg with hHit | hNext
      · by_cases hN : ni < nodes.size
        · simp only [hN, ↓reduceDIte] at hHit
          obtain ⟨oty, hMem, hT⟩ := nodeOutputsMatchShape_elim hHit
          exact ⟨ni, hN, Nat.le_refl _, hni, oty, hMem, hT⟩
        · simp only [hN, ↓reduceDIte] at hHit; cases hHit
      · have hrem' : r = hi - (ni + 1) := by
          rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
        obtain ⟨k, hLt, hLe, hKHi, oty, hMem, hT⟩ := ih (ni + 1) hrem' hNext
        exact ⟨k, hLt, Nat.le_trans (Nat.le_succ _) hLe, hKHi, oty, hMem, hT⟩
  exact hGo (hi - lo) lo rfl h

@[expose]
def ValidLeafRef (rtGraphInps : Array (ValueId × String × TensorType))
    (part : PartitionedProgram) (i : Nat) (sIn : ValueId × String × TensorType)
    (leaf : StageInputLeafRef) : Prop :=
  match leaf with
  | .graphInput gi =>
    ∃ hgi : gi < rtGraphInps.size,
      sIn.1 = rtGraphInps[gi].1 ∧
      sIn.2.2 = rtGraphInps[gi].2.2
  | .stageOutput srcStage srcOut =>
    srcStage < i ∧
    ∃ (hsrcSz : srcStage < part.stages.size)
      (hso : srcOut < part.stages[srcStage].outputs.size)
      (ctx : String),
      sIn.1 = part.stages[srcStage].outputs[srcOut].vid ∧
      tensorTypeToShape4D sIn.2.2 ctx = .ok part.stages[srcStage].outputs[srcOut].shape

theorem validateStageInputLeaf_elim
    {rtGraphInps : Array (ValueId × String × TensorType)}
    {part : PartitionedProgram} {i : Nat} {st : CompiledStage}
    {sIn : ValueId × String × TensorType} {leaf : StageInputLeafRef} {ctx : String}
    (h : validateStageInputLeaf rtGraphInps part i st sIn leaf ctx = .ok ()) :
    ValidLeafRef rtGraphInps part i sIn leaf := by
  unfold validateStageInputLeaf at h
  cases leaf with
  | graphInput gi =>
    dsimp only at h
    split at h
    · rename_i hgi
      refine eb_guard_beq h fun hId h1 => ?_
      unfold guardChain at h1
      split at h1
      · rename_i hTy; exact ⟨hgi, hId, of_decide_eq_true hTy⟩
      · cases h1
    · cases h
  | stageOutput srcStage srcOut =>
    dsimp only at h
    split at h
    · rename_i hsrc
      split at h
      · rename_i hso
        refine eb_guard_beq h fun hId h1 => eb_ok h1 fun sInSh hT h2 => ?_
        unfold guardChain at h2
        split at h2
        · rename_i hSh
          have hShEq := of_decide_eq_true hSh
          exact ⟨hsrc.1, hsrc.2, hso, _, hId, hShEq ▸ hT⟩
        · cases h2
      · cases h
    · cases h

theorem validateStageInputRefsAux_elim
    {rtGraphInps : Array (ValueId × String × TensorType)}
    {part : PartitionedProgram} {i : Nat} {st : CompiledStage}
    {stRtInps : Array (ValueId × String × TensorType)}
    (h : validateStageInputRefsAux rtGraphInps part i st stRtInps 0 = .ok ()) :
    ∀ (j : Nat) (hj : j < stRtInps.size),
      ∃ hjRef : j < st.inputRefs.size,
        let sIn := stRtInps[j]
        match st.inputRefs[j] with
        | .graphInput gi => ValidLeafRef rtGraphInps part i sIn (.graphInput gi)
        | .stageOutput srcStage srcOut => ValidLeafRef rtGraphInps part i sIn (.stageOutput srcStage srcOut)
        | .staticConst _ _ => False
        | .packed _ _ => False := by
  have hAux : ∀ (rem k : Nat), rem = stRtInps.size - k →
      validateStageInputRefsAux rtGraphInps part i st stRtInps k = .ok () →
      ∀ (j : Nat) (hj : j < stRtInps.size),
        k ≤ j →
        ∃ hjRef : j < st.inputRefs.size,
          let sIn := stRtInps[j]
          match st.inputRefs[j] with
          | .graphInput gi => ValidLeafRef rtGraphInps part i sIn (.graphInput gi)
          | .stageOutput srcStage srcOut => ValidLeafRef rtGraphInps part i sIn (.stageOutput srcStage srcOut)
          | .staticConst _ _ => False
          | .packed _ _ => False := by
    intro rem
    induction rem with
    | zero =>
      intro k hrem _ j hj hkj
      have hGe : stRtInps.size ≤ k := Nat.sub_eq_zero_iff_le.mp hrem.symm
      omega
    | succ r ih =>
      intro k hrem hk j hj hkj
      unfold validateStageInputRefsAux at hk
      have hkLt : k < stRtInps.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hkLt, ↓reduceDIte] at hk
      split at hk
      · rename_i hRefK
        have hrem' : r = stRtInps.size - (k + 1) := by
          rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
        cases hRefVal : st.inputRefs[k] with
        | graphInput gi =>
          rw [hRefVal] at hk; dsimp only at hk
          split at hk
          · rename_i hgi
            refine eb_guard_beq hk fun hId hk1 => eb_guard_decide hk1 fun hTy hkNext => ?_
            by_cases hEq : j = k
            · subst hEq; refine ⟨hRefK, ?_⟩; simp only [hRefVal]; exact ⟨hgi, hId, hTy⟩
            · exact ih (k + 1) hrem' hkNext j hj (by omega)
          · cases hk
        | stageOutput srcStage srcOut =>
          rw [hRefVal] at hk; dsimp only at hk
          split at hk
          · rename_i hsrc
            split at hk
            · rename_i hso
              refine eb_guard_beq hk fun hId hk1 => eb_ok hk1 fun sInSh hT hk2 =>
                eb_guard_decide hk2 fun hSh hkNext => ?_
              subst hSh
              by_cases hEq : j = k
              · subst hEq; refine ⟨hRefK, ?_⟩; simp only [hRefVal]; exact ⟨hsrc.1, hsrc.2, hso, _, hId, hT⟩
              · exact ih (k + 1) hrem' hkNext j hj (by omega)
            · cases hk
          · cases hk
        | staticConst off bytes =>
          rw [hRefVal] at hk; cases hk
        | packed _ _ =>
          rw [hRefVal] at hk; cases hk
      · cases hk
  intro j hj
  exact hAux stRtInps.size 0 (Nat.sub_zero _) h j hj (Nat.zero_le _)

theorem validateDedicatedInputRefsAux_elim
    {rtGraphInps : Array (ValueId × String × TensorType)}
    {part : PartitionedProgram} {i : Nat} {st : CompiledStage}
    {stRtInps : Array (ValueId × String × TensorType)} :
    ∀ {dedIdxs : List Nat} {k : Nat},
      validateDedicatedInputRefsAux rtGraphInps part i st stRtInps dedIdxs k = .ok () →
      ∀ (m : Nat) (hm : m < dedIdxs.length),
        ∃ (hRt : dedIdxs[m] < stRtInps.size) (hRef : k + m < st.inputRefs.size),
          match st.inputRefs[k + m]'hRef with
          | .graphInput gi => ValidLeafRef rtGraphInps part i (stRtInps[dedIdxs[m]]'hRt) (.graphInput gi)
          | .stageOutput srcStage srcOut =>
            ValidLeafRef rtGraphInps part i (stRtInps[dedIdxs[m]]'hRt) (.stageOutput srcStage srcOut)
          | .staticConst _ _ => False
          | .packed _ _ => False
  | [], _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | rtIdx :: rest, k, h, m, hm => by
    unfold validateDedicatedInputRefsAux at h
    split at h
    · rename_i hRt
      split at h
      · rename_i hRef
        cases hRefVal : st.inputRefs[k]'hRef with
        | graphInput gi =>
          rw [hRefVal] at h; dsimp only at h
          refine eb_ok h fun ⟨⟩ hLeaf hRest => ?_
          cases m with
          | zero =>
            refine ⟨hRt, by simpa using hRef, ?_⟩
            simpa only [Nat.add_zero, List.getElem_cons_zero, hRefVal] using validateStageInputLeaf_elim hLeaf
          | succ m' =>
            have hSub := validateDedicatedInputRefsAux_elim hRest m' (Nat.lt_of_succ_lt_succ hm)
            simpa only [Nat.add_succ, Nat.succ_add, List.getElem_cons_succ] using hSub
        | stageOutput srcStage srcOut =>
          rw [hRefVal] at h; dsimp only at h
          refine eb_ok h fun ⟨⟩ hLeaf hRest => ?_
          cases m with
          | zero =>
            refine ⟨hRt, by simpa using hRef, ?_⟩
            simpa only [Nat.add_zero, List.getElem_cons_zero, hRefVal] using validateStageInputLeaf_elim hLeaf
          | succ m' =>
            have hSub := validateDedicatedInputRefsAux_elim hRest m' (Nat.lt_of_succ_lt_succ hm)
            simpa only [Nat.add_succ, Nat.succ_add, List.getElem_cons_succ] using hSub
        | staticConst _ _ => rw [hRefVal] at h; cases h
        | packed _ _ => rw [hRefVal] at h; cases h
      · cases h
    · cases h

theorem validatePackedInputSlotsAux_elim
    {rtGraphInps : Array (ValueId × String × TensorType)}
    {part : PartitionedProgram} {i : Nat} {st : CompiledStage}
    {stRtInps : Array (ValueId × String × TensorType)}
    {physBytes : Nat} {slots : Array StageInputSlot} :
    ∀ {planSlots : List PackedRuntimeSlot} {k prevEnd : Nat},
      validatePackedInputSlotsAux rtGraphInps part i st stRtInps physBytes slots planSlots k prevEnd = .ok () →
      slots.size = k + planSlots.length ∧
      ∀ (m : Nat) (hm : m < planSlots.length),
        ∃ (hSlot : k + m < slots.size) (hRt : (planSlots[m]'hm).rtIdx < stRtInps.size),
          (slots[k + m]'hSlot).offsetBytes = (planSlots[m]'hm).byteOff ∧
          (slots[k + m]'hSlot).byteSize = surfSpan (planSlots[m]'hm).inp.dims ∧
          ValidLeafRef rtGraphInps part i (stRtInps[(planSlots[m]'hm).rtIdx]'hRt)
            (slots[k + m]'hSlot).src
  | [], k, _, h => by
    unfold validatePackedInputSlotsAux at h
    unfold guardChain at h
    split at h
    · rename_i hEq
      exact ⟨(beq_iff_eq.mp hEq).symm, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
    · cases h
  | psl :: rest, k, prevEnd, h => by
    unfold validatePackedInputSlotsAux at h
    split at h
    · rename_i hSlot
      split at h
      · rename_i hRt
        refine eb_guard_beq h fun hOff h1 => eb_guard_beq h1 fun hBytes h2 =>
          eb_guard h2 fun _ h3 => eb_ok h3 fun ⟨⟩ hLeaf hRest => ?_
        obtain ⟨hSz, hSub⟩ := validatePackedInputSlotsAux_elim hRest
        refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_⟩
        cases m with
        | zero =>
          exact ⟨by simpa using hSlot, hRt, by simpa using hOff, by simpa using hBytes,
            by simpa using validateStageInputLeaf_elim hLeaf⟩
        | succ m' =>
          simpa only [Nat.add_succ, Nat.succ_add, List.getElem_cons_succ] using
            hSub m' (Nat.lt_of_succ_lt_succ hm)
      · cases h
    · cases h

private theorem mem_insertNatAsc_vc :
    ∀ (x : Nat) (l : List Nat) (y : Nat),
      y ∈ insertNatAsc x l ↔ y = x ∨ y ∈ l
  | x, [], y => by simp [insertNatAsc]
  | x, z :: zs, y => by
    unfold insertNatAsc
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertNatAsc_vc]
      constructor
      · intro h; rcases h with rfl | h1 | h2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · intro h; rcases h with h1 | rfl | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h2)

private theorem mem_sortNatAsc_vc :
    ∀ (l : List Nat) (y : Nat), y ∈ sortNatAsc l ↔ y ∈ l
  | [], _ => by simp [sortNatAsc]
  | x :: xs, y => by
    unfold sortNatAsc
    rw [mem_insertNatAsc_vc, mem_sortNatAsc_vc, List.mem_cons]

private theorem mem_layoutPackedRuntimeSlotsAux_vc :
    ∀ (curOff : Nat) (cands : List (Nat × DagAneInput × Bool)) (rtIdx : Nat) (inp : DagAneInput) (nu : Bool),
      (rtIdx, inp, nu) ∈ cands ↔ ∃ sl ∈ (layoutPackedRuntimeSlotsAux curOff cands).1,
        sl.rtIdx = rtIdx ∧ sl.inp = inp ∧ sl.needsUnpack = nu
  | _, [], _, _, _ => by simp [layoutPackedRuntimeSlotsAux]
  | curOff, (r, i, b) :: rest, rtIdx, inp, nu => by
    unfold layoutPackedRuntimeSlotsAux; dsimp only
    rw [List.mem_cons]
    constructor
    · intro h
      rcases h with hEq | hRest
      · rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
      · obtain ⟨sl, hMem, h1, h2, h3⟩ := (mem_layoutPackedRuntimeSlotsAux_vc _ rest rtIdx inp nu).mp hRest
        exact ⟨sl, List.mem_cons_of_mem _ hMem, h1, h2, h3⟩
    · intro ⟨sl, hMem, h1, h2, h3⟩
      rcases List.mem_cons.mp hMem with rfl | hRest
      · cases h1; cases h2; cases h3; exact Or.inl rfl
      · exact Or.inr ((mem_layoutPackedRuntimeSlotsAux_vc _ rest rtIdx inp nu).mpr ⟨sl, hRest, h1, h2, h3⟩)

theorem packRuntimeInputPlan_covers_vc
    (inps : List DagAneInput) (nodes : List DagAneNode)
    (j : Nat) (hj : j < (inps.filter (!·.isStatic)).length) :
    let plan := packRuntimeInputPlan inps nodes
    j ∈ plan.dedicatedRtIdxs ∨ ∃ sl ∈ plan.packedSlots, sl.rtIdx = j := by
  unfold packRuntimeInputPlan packRuntimeInputPlanList; dsimp only
  by_cases hLe : (inps.filter (!·.isStatic)).length ≤ (if !(inps.filter (·.isStatic)).isEmpty then 2 else 3)
  · simp only [hLe, ↓reduceIte]
    exact Or.inl (List.mem_range.mpr hj)
  · simp only [hLe, ↓reduceIte]
    let rtInps := inps.filter (!·.isStatic)
    let avail := if !(inps.filter (·.isStatic)).isEmpty then 2 else 3
    let numDed := avail - 1
    let indexed := (List.zipIdx rtInps).map fun (inp, idx) => (idx, inp, classifyRuntimeInputTier inp.id nodes)
    let ranked := sortDedicatedCands indexed
    have hMemZip : (rtInps[j]'hj, j) ∈ List.zipIdx rtInps := by
      have hLen : (List.zipIdx rtInps).length = rtInps.length := List.length_zipIdx
      have hjZ : j < (List.zipIdx rtInps).length := hLen.symm ▸ hj
      have hAt : (List.zipIdx rtInps)[j]'hjZ = (rtInps[j]'hj, j) := by
        simp [List.getElem_zipIdx]
      exact hAt ▸ List.getElem_mem hjZ
    have hMemIdx : (j, rtInps[j]'hj, classifyRuntimeInputTier (rtInps[j]'hj).id nodes) ∈ indexed :=
      List.mem_map.mpr ⟨(rtInps[j]'hj, j), hMemZip, rfl⟩
    have hMemRanked : (j, rtInps[j]'hj, classifyRuntimeInputTier (rtInps[j]'hj).id nodes) ∈ ranked :=
      mem_sortDedicatedCands.mpr hMemIdx
    have hSplit : ranked = ranked.take numDed ++ ranked.drop numDed := (List.take_append_drop numDed ranked).symm
    rw [hSplit, List.mem_append] at hMemRanked
    rcases hMemRanked with hDed | hPack
    · left
      rw [mem_sortNatAsc_vc]
      exact List.mem_map.mpr ⟨_, hDed, rfl⟩
    · right
      have hMemPC : (j, rtInps[j]'hj, decide (classifyRuntimeInputTier (rtInps[j]'hj).id nodes > 0)) ∈
          (ranked.drop numDed).map (fun (idx, inp, tier) => (idx, inp, tier > 0)) :=
        List.mem_map.mpr ⟨_, hPack, rfl⟩
      have hMemSP := mem_sortPackedCands.mpr hMemPC
      obtain ⟨sl, hSlMem, hSlRt, _, _⟩ := (mem_layoutPackedRuntimeSlotsAux_vc 0 _ _ _ _).mp hMemSP
      exact ⟨sl, hSlMem, hSlRt⟩

private theorem validateStageStaticInputsAux_elim
    {fullStaticInps : List DagAneInput} {stName : String} {stStaticInps : List DagAneInput}
    (h : validateStageStaticInputsAux fullStaticInps stName stStaticInps = .ok ()) :
    ∀ stInp ∈ stStaticInps, ∃ f ∈ fullStaticInps,
      f.id = stInp.id ∧ f.dims = stInp.dims ∧ f.staticData? = stInp.staticData? := by
  induction stStaticInps with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    unfold validateStageStaticInputsAux at h
    refine eb_guard h fun hAny hRest => ?_
    intro stInp hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [List.any_eq_true] at hAny
      rcases hAny with ⟨f, hfMem, hfEq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hfEq
      have hDims : f.dims = stInp.dims := by
        cases hf1 : f.dims with
        | mk c1 h1 w1 =>
          cases hs1 : stInp.dims with
          | mk c2 h2 w2 =>
            rw [hf1, hs1] at hfEq
            have hD := hfEq.1.2
            simp only [BEq.beq, instBEqTensorDims.beq, Bool.and_eq_true, decide_eq_true_eq] at hD
            rcases hD with ⟨rfl, rfl, rfl⟩; rfl
      exact ⟨f, hfMem, hfEq.1.1, hDims, hfEq.2⟩
    · exact ih hRest stInp hm'

theorem validateStageOutputsAux_elim
    {prog : AneProgram} {st : CompiledStage}
    (h : validateStageOutputsAux prog st 0 = .ok ()) :
    ∀ (oi : Nat) (hoi : oi < st.outputs.size),
      findNodeOutputShape prog.graph.nodes st.startIdx st.endIdx
        st.outputs[oi].vid st.outputs[oi].shape = true := by
  have hAux : ∀ (rem k : Nat), rem = st.outputs.size - k →
      validateStageOutputsAux prog st k = .ok () →
      ∀ (oi : Nat) (hoi : oi < st.outputs.size), k ≤ oi →
        findNodeOutputShape prog.graph.nodes st.startIdx st.endIdx
          st.outputs[oi].vid st.outputs[oi].shape = true := by
    intro rem
    induction rem with
    | zero =>
      intro k hrem _ oi hoi hkoi
      have hGe : st.outputs.size ≤ k := Nat.sub_eq_zero_iff_le.mp hrem.symm
      omega
    | succ r ih =>
      intro k hrem hk oi hoi hkoi
      unfold validateStageOutputsAux at hk
      have hkLt : k < st.outputs.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hkLt, ↓reduceDIte] at hk
      refine eb_guard hk fun _ hk1 => eb_guard hk1 fun hFind hkNext => ?_
      have hrem' : r = st.outputs.size - (k + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      by_cases hEq : oi = k
      · subst hEq; exact hFind
      · exact ih (k + 1) hrem' hkNext oi hoi (by omega)
  intro oi hoi
  exact hAux st.outputs.size 0 (Nat.sub_zero _) h oi hoi (Nat.zero_le _)

private theorem targetEq_eq {a b : Target} (h : targetEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem surfaceDirEq_eq {a b : SurfaceDirection} (h : surfaceDirEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem optEqWith_eq {α : Type} {eq : α → α → Bool}
    (hEq : ∀ x y, eq x y = true → x = y) {a b : Option α}
    (h : optEqWith eq a b = true) : a = b := by
  cases a <;> cases b <;> unfold optEqWith at h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (hEq _ _ h)

private theorem listEqWith_eq {α : Type} {eq : α → α → Bool}
    (hEq : ∀ x y, eq x y = true → x = y) :
    ∀ {a b : List α}, listEqWith eq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold listEqWith at h
    rcases Bool.and_eq_true _ _ |>.mp h with ⟨hxy, hrest⟩
    rw [hEq x y hxy, listEqWith_eq hEq hrest]

private theorem arrayEqWith_eq {α : Type} {eq : α → α → Bool}
    (hEq : ∀ x y, eq x y = true → x = y) {a b : Array α}
    (h : arrayEqWith eq a b = true) : a = b := by
  unfold arrayEqWith at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨_, hList⟩
  cases a; cases b
  exact congrArg Array.mk (listEqWith_eq hEq hList)

private theorem sectionInfoEq_eq {a b : SectionInfo} (h : sectionInfoEq a b = true) : a = b := by
  cases a; cases b
  unfold sectionInfoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl

private theorem validatedSurfaceEq_eq {a b : ValidatedSurface}
    (h : validatedSurfaceEq a b = true) : a = b := by
  cases a; cases b
  unfold validatedSurfaceEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  have h3' := surfaceDirEq_eq h3
  have h12' := sectionInfoEq_eq h12
  subst h1 h2 h3' h4 h5 h6 h7 h8 h9 h10 h11 h12' h13
  rfl

private theorem taskStreamInfoEq_eq {a b : TaskStreamInfo}
    (h : taskStreamInfoEq a b = true) : a = b := by
  cases a; cases b
  unfold taskStreamInfoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- Exact propositional soundness of `hwxInfoEq`: structural equality implies exact Lean equality
    of every field of `HwxInfo`. -/
private theorem hwxInfoEq_eq {a b : HwxInfo} (h : hwxInfoEq a b = true) : a = b := by
  cases a with
  | mk t1 tx1 cx1 kx1 sx1 svm1 sus1 sf1 pdo1 pds1 pdb1 bto1 ts1 rec1 wh1 rc1 rpo1 id1 nv1 =>
  cases b with
  | mk t2 tx2 cx2 kx2 sx2 svm2 sus2 sf2 pdo2 pds2 pdb2 bto2 ts2 rec2 wh2 rc2 rpo2 id2 nv2 =>
  unfold hwxInfoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  have h1' := targetEq_eq h1
  have h2' := sectionInfoEq_eq h2
  have h3' := sectionInfoEq_eq h3
  have h4' := optEqWith_eq (fun _ _ => sectionInfoEq_eq) h4
  have h5' := optEqWith_eq (fun _ _ => sectionInfoEq_eq) h5
  have h8' := arrayEqWith_eq (fun _ _ => validatedSurfaceEq_eq) h8
  have h11' : pdb1 = pdb2 := by cases pdb1; cases pdb2; exact congrArg ByteArray.mk h11
  have h13' := taskStreamInfoEq_eq h13
  subst h1' h2' h3' h4' h5' h6 h7 h8' h9 h10 h11' h12 h13' h14 h15 h16 h17 h18 h19
  rfl

theorem validateStageHwx_elim
    {st : CompiledStage} (h : validateStageHwx st = .ok ()) :
    validateHwx st.compiled.hwx = .ok st.compiled.info ∧
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints st.compiled.hwx st.compiled.info true = .ok (summary, fps) ∧
      ScratchDepDistFresh fps ∧
      ((st.aneProgram.stripCount = 1 ∧
          validateMultiDagHwx st.slicedProgram st.compiled.hwx st.compiled.info true = .ok ()) ∨
       (st.aneProgram.stripAxis = 2 ∧ st.aneProgram.stripCount > 1 ∧
          validateMultiStripDagHwx st.slicedProgram st.aneProgram st.compiled.hwx st.compiled.info true = .ok ()) ∨
       (st.aneProgram.stripAxis = 3 ∧ st.aneProgram.stripCount > 1 ∧
          validateWStripDagHwx st.slicedProgram st.aneProgram st.compiled.hwx st.compiled.info true = .ok ())) := by
  unfold validateStageHwx at h
  refine eb_ok h fun parsedInfo hValHwx h1 =>
    eb_guard h1 fun hInfoEqB h2 =>
    eb_guard h2 fun _ h3 => ?_
  have hInfoEq : parsedInfo = st.compiled.info := hwxInfoEq_eq hInfoEqB
  subst hInfoEq
  refine eb_ok h3 fun pair hFp h4 => ?_
  rcases pair with ⟨summary, fps⟩
  refine eb_ok h4 fun ⟨⟩ hFresh h5 =>
    eb_ok h5 fun ⟨⟩ _ h6 => ?_
  refine ⟨hValHwx, summary, fps, hFp, validateScratchDepDistFresh_sound hFresh hFp, ?_⟩
  cases h1c : (st.aneProgram.stripCount == 1) with
  | true =>
    rw [h1c] at h6; simp only [↓reduceIte] at h6
    exact Or.inl ⟨beq_iff_eq.mp h1c, h6⟩
  | false =>
    rw [h1c] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
    cases h2c : (st.aneProgram.stripAxis == 2 && st.aneProgram.stripCount > 1 &&
        summary.total > st.slicedProgram.graph.nodes.size) with
    | true =>
      rw [h2c] at h6; simp only [↓reduceIte] at h6
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2c
      exact Or.inr (Or.inl ⟨h2c.1.1, h2c.1.2, h6⟩)
    | false =>
      rw [h2c] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
      cases h3c : (st.aneProgram.stripAxis == 3 && st.aneProgram.stripCount > 1 &&
          summary.total > st.slicedProgram.graph.nodes.size) with
      | true =>
        rw [h3c] at h6; simp only [↓reduceIte] at h6
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3c
        exact Or.inr (Or.inr ⟨h3c.1.1, h3c.1.2, h6⟩)
      | false =>
        rw [h3c] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6; cases h6

@[expose]
def StageRtInputRefsOk (prog : AneProgram) (part : PartitionedProgram)
    (i : Nat) (hi : i < part.stages.size) (d : MultiDagAneDesc) (physRtCount : Nat) : Prop :=
  let st := part.stages[i]'hi
  let stRtInps := runtimeGraphInputs st.slicedProgram
  let plan := packRuntimeInputPlan d.inputs.toList d.nodes.toList
  (plan.isPacked = false ∧ physRtCount = stRtInps.size ∧
    validateStageInputRefsAux (runtimeGraphInputs prog) part i st stRtInps 0 = .ok ()) ∨
  (plan.isPacked = true ∧ physRtCount = plan.dedicatedRtIdxs.length + 1 ∧
    validateDedicatedInputRefsAux (runtimeGraphInputs prog) part i st stRtInps plan.dedicatedRtIdxs 0 = .ok () ∧
    ∃ (hPackRef : plan.dedicatedRtIdxs.length < st.inputRefs.size) (slots : Array StageInputSlot),
      st.inputRefs[plan.dedicatedRtIdxs.length]'hPackRef = .packed (surfSpan plan.packedSurfDims) slots ∧
      surfSpan plan.packedSurfDims > 0 ∧
      surfSpan plan.packedSurfDims % 64 = 0 ∧
      slots.isEmpty = false ∧
      validatePackedInputSlotsAux (runtimeGraphInputs prog) part i st stRtInps
        (surfSpan plan.packedSurfDims) slots plan.packedSlots 0 0 = .ok ())

structure ValidStageFacts (prog : AneProgram) (part : PartitionedProgram)
    (fullStaticInps : List DagAneInput) (fullDNodes : Array DagAneNode)
    (i : Nat) (hi : i < part.stages.size) : Prop where
  startLtEnd : part.stages[i].startIdx < part.stages[i].endIdx
  endLeNodes : part.stages[i].endIdx ≤ prog.graph.nodes.size
  contiguous : ∀ hNext : i + 1 < part.stages.size,
    part.stages[i].endIdx = part.stages[i + 1].startIdx
  outVidsEq : part.stages[i].slicedProgram.graph.outputs = part.stages[i].outputs.map (·.vid)
  outsOk : validateStageOutputsAux prog part.stages[i] 0 = .ok ()
  hwxOk : validateStageHwx part.stages[i] = .ok ()
  stDesc : ∃ d physRtCount, extractMultiDagAne? part.stages[i].slicedProgram = some d ∧
    d.runtimeInputs.size = (runtimeGraphInputs part.stages[i].slicedProgram).size ∧
    StageRtInputRefsOk prog part i hi d physRtCount ∧
    ((d.staticInputs.isEmpty = true ∧ part.stages[i].inputRefs.size = physRtCount) ∨
     (d.staticInputs.isEmpty = false ∧
        part.stages[i].inputRefs.size = physRtCount + 1 ∧
        ∃ (hConst : physRtCount < part.stages[i].inputRefs.size)
          (off bytes : Nat),
          part.stages[i].inputRefs[physRtCount]'hConst =
            .staticConst off bytes ∧
          off + bytes ≤ part.constantsBlob.size ∧
          part.constantsBlob.extract off (off + bytes) =
            encodeStaticConstSurfaceBytes d.staticInputs.toList ∧
          (∀ stInp ∈ d.staticInputs.toList, ∃ f ∈ fullStaticInps,
            f.id = stInp.id ∧ f.dims = stInp.dims ∧ f.staticData? = stInp.staticData?) ∧
          dagOutputsUncondNorm
            (d.runtimeInputs.toList.map (·.id) ++ staticNormedIds d.inputs.toList)
            (d.outputs.toList.map (·.id)) d.nodes.toList = true)) ∧
    d.nodes = fullDNodes.extract part.stages[i].startIdx part.stages[i].endIdx

private theorem validateStagesAux_elim
    {prog : AneProgram} {part : PartitionedProgram}
    {fullStaticInps : List DagAneInput} {fullDNodes : Array DagAneNode}
    (h : validateStagesAux prog part (runtimeGraphInputs prog) fullStaticInps fullDNodes 0 = .ok ()) :
    ∀ (i : Nat) (hi : i < part.stages.size),
      ValidStageFacts prog part fullStaticInps fullDNodes i hi := by
  have hAux : ∀ (rem k : Nat), rem = part.stages.size - k →
      validateStagesAux prog part (runtimeGraphInputs prog) fullStaticInps fullDNodes k = .ok () →
      ∀ (i : Nat) (hi : i < part.stages.size), k ≤ i →
        ValidStageFacts prog part fullStaticInps fullDNodes i hi := by
    intro rem
    induction rem with
    | zero =>
      intro k hrem _ i hi hki
      have hGe : part.stages.size ≤ k := Nat.sub_eq_zero_iff_le.mp hrem.symm
      omega
    | succ r ih =>
      intro k hrem hk i hi hki
      unfold validateStagesAux at hk
      have hkLt : k < part.stages.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hkLt, ↓reduceDIte] at hk
      refine eb_guard hk fun _ hk1 => eb_guard hk1 fun _ hk2 =>
        eb_guard hk2 fun hLtB hk3 => eb_guard hk3 fun hLeB hk4 => ?_
      let stK : CompiledStage := part.stages[k]
      let stRtInps := runtimeGraphInputs stK.slicedProgram
      have hContig : (∀ hNext : k + 1 < part.stages.size,
          stK.endIdx = part.stages[k + 1].startIdx) ∧
          (do
            guardChain (stK.slicedProgram.graph.target == prog.graph.target)
              s!"verifyChain: {stK.name} target mismatch"
            guardChain (stK.slicedProgram.graph.nodes == prog.graph.nodes.extract stK.startIdx stK.endIdx)
              s!"verifyChain: {stK.name} slicedProgram nodes do not match prog.graph.nodes[{stK.startIdx}:{stK.endIdx}]"
            guardChain (stK.inputRefs.size > 0)
              s!"verifyChain: {stK.name} must have at least one input"
            guardChain (stK.slicedProgram.graph.outputs == stK.outputs.map StageOutputInfo.vid)
              s!"verifyChain: {stK.name} slicedProgram outputs do not match stage output ValueIds"
            guardChain (allUniqueVids (stK.outputs.map StageOutputInfo.vid).toList)
              s!"verifyChain: {stK.name} has duplicate output ValueIds"
            guardChain (stK.compiled.machine.outputs.size == stK.outputs.size)
              s!"verifyChain: {stK.name} compiled.machine.outputs count {stK.compiled.machine.outputs.size} != stage outputs {stK.outputs.size}"
            validateStageOutputsAux prog stK 0
            validateStageMachineOutputsAux stK 0
            validateStageHwx stK
            match extractMultiDagAne? stK.slicedProgram with
            | none =>
              .error s!"verifyChain: {stK.name} slicedProgram failed MultiDagAne extraction"
            | some stDesc =>
              guardChain (stDesc.runtimeInputs.size == stRtInps.size)
                s!"verifyChain: {stK.name} runtime input count mismatch ({stDesc.runtimeInputs.size} != {stRtInps.size})"
              let plan := packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList
              let physRtCount ←
                if !plan.isPacked then do
                  validateStageInputRefsAux (runtimeGraphInputs prog) part k stK stRtInps 0
                  pure stRtInps.size
                else do
                  let numDed := plan.dedicatedRtIdxs.length
                  validateDedicatedInputRefsAux (runtimeGraphInputs prog) part k stK stRtInps plan.dedicatedRtIdxs 0
                  if hPackRef : numDed < stK.inputRefs.size then
                    match stK.inputRefs[numDed] with
                    | .packed physBytes slots =>
                      let expPhysBytes := surfSpan plan.packedSurfDims
                      guardChain (physBytes == expPhysBytes && physBytes > 0 && physBytes % 64 == 0 && !slots.isEmpty)
                        s!"verifyChain: {stK.name} packed input ref physBytes={physBytes} (expected {expPhysBytes}) or empty slots"
                      validatePackedInputSlotsAux (runtimeGraphInputs prog) part k stK stRtInps physBytes slots plan.packedSlots 0 0
                      pure (numDed + 1)
                    | _ =>
                      .error s!"verifyChain: {stK.name} expected .packed ref at inputRefs[{numDed}]"
                  else
                    .error s!"verifyChain: {stK.name} missing .packed ref at inputRefs[{numDed}]"
              if stDesc.staticInputs.isEmpty then
                guardChain (stK.inputRefs.size == physRtCount)
                  s!"verifyChain: {stK.name} inputRefs count {stK.inputRefs.size} != physical runtime inputs {physRtCount}"
              else
                guardChain (stK.inputRefs.size == physRtCount + 1)
                  s!"verifyChain: {stK.name} inputRefs count {stK.inputRefs.size} != runtime+const {physRtCount + 1}"
                if hConstRef : physRtCount < stK.inputRefs.size then
                  match stK.inputRefs[physRtCount] with
                  | .staticConst off bytes =>
                    let expBytes := encodeStaticConstSurfaceBytes stDesc.staticInputs.toList
                    guardChain (off % 64 == 0 && off + bytes <= part.constantsBlob.size &&
                                bytes == expBytes.size &&
                                (part.constantsBlob.extract off (off + bytes)).data == expBytes.data)
                      s!"verifyChain: {stK.name} static constant surface bytes at [{off}, {off + bytes}) do not match encoded static constants"
                  | _ =>
                    .error s!"verifyChain: {stK.name} expected .staticConst ref at inputRefs[{physRtCount}]"
                else
                  .error s!"verifyChain: {stK.name} missing .staticConst ref"
                validateStageStaticInputsAux fullStaticInps stK.name stDesc.staticInputs.toList
                guardChain (dagOutputsUncondNorm
                    (stDesc.runtimeInputs.toList.map DagAneInput.id ++ staticNormedIds stDesc.inputs.toList)
                    (stDesc.outputs.toList.map DagAneOutput.id) stDesc.nodes.toList)
                  s!"verifyChain: {stK.name} outputs depend on non-neNorm static constant through a view/alias op"
              guardChain (decide (stDesc.nodes = fullDNodes.extract stK.startIdx stK.endIdx))
                s!"verifyChain: {stK.name} extracted DagAneNodes do not match full program slice [{stK.startIdx}, {stK.endIdx})"
              validateStagesAux prog part (runtimeGraphInputs prog) fullStaticInps fullDNodes (k + 1)) = .ok () := by
        by_cases hNext : k + 1 < part.stages.size
        · simp only [hNext, ↓reduceDIte] at hk4
          exact eb_guard_beq hk4 fun hEq hk5 => ⟨fun _ => hEq, hk5⟩
        · simp only [hNext, ↓reduceDIte] at hk4
          exact ⟨fun h => absurd h hNext, hk4⟩
      rcases hContig with ⟨hC, hk5⟩
      refine eb_guard hk5 fun _ hk6 => eb_guard hk6 fun _ hk6b =>
        eb_guard hk6b fun _ hk7 =>
        eb_guard_beq hk7 fun hOutV hk9 =>
        eb_guard hk9 fun _ hk10 => eb_guard hk10 fun _ hk10b =>
        eb_ok hk10b fun ⟨⟩ hOuts hk12 => eb_ok hk12 fun ⟨⟩ _ hk12b =>
        eb_ok hk12b fun ⟨⟩ hHwx hk13 => ?_
      cases hExt : extractMultiDagAne? stK.slicedProgram with
      | none => rw [hExt] at hk13; cases hk13
      | some stDesc =>
        rw [hExt] at hk13; dsimp only at hk13
        refine eb_guard_beq hk13 fun hRtSz hk14 => ?_
        let afterPhys (physRtCount : Nat) : Except String Unit :=
          if stDesc.staticInputs.isEmpty then do
            guardChain (stK.inputRefs.size == physRtCount)
              s!"verifyChain: {stK.name} inputRefs count {stK.inputRefs.size} != physical runtime inputs {physRtCount}"
            guardChain (decide (stDesc.nodes = fullDNodes.extract stK.startIdx stK.endIdx))
              s!"verifyChain: {stK.name} extracted DagAneNodes do not match full program slice [{stK.startIdx}, {stK.endIdx})"
            validateStagesAux prog part (runtimeGraphInputs prog) fullStaticInps fullDNodes (k + 1)
          else do
            guardChain (stK.inputRefs.size == physRtCount + 1)
              s!"verifyChain: {stK.name} inputRefs count {stK.inputRefs.size} != runtime+const {physRtCount + 1}"
            if hConstRef : physRtCount < stK.inputRefs.size then
              match stK.inputRefs[physRtCount]'hConstRef with
              | .staticConst off bytes =>
                let expectedBytes := encodeStaticConstSurfaceBytes stDesc.staticInputs.toList
                guardChain
                  (off % 64 == 0 && off + bytes ≤ part.constantsBlob.size &&
                    bytes == expectedBytes.size &&
                    (part.constantsBlob.extract off (off + bytes)).data == expectedBytes.data)
                  s!"verifyChain: {stK.name} static constant surface bytes at [{off}, {off + bytes}) do not match encoded static constants"
                validateStageStaticInputsAux fullStaticInps stK.name stDesc.staticInputs.toList
                guardChain
                  (dagOutputsUncondNorm
                    (stDesc.runtimeInputs.toList.map (·.id) ++ staticNormedIds stDesc.inputs.toList)
                    (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList)
                  s!"verifyChain: {stK.name} outputs depend on non-neNorm static constant through a view/alias op"
                guardChain (decide (stDesc.nodes = fullDNodes.extract stK.startIdx stK.endIdx))
                  s!"verifyChain: {stK.name} extracted DagAneNodes do not match full program slice [{stK.startIdx}, {stK.endIdx})"
                validateStagesAux prog part (runtimeGraphInputs prog) fullStaticInps fullDNodes (k + 1)
              | _ => .error s!"verifyChain: {stK.name} expected .staticConst ref at inputRefs[{physRtCount}]"
            else .error s!"verifyChain: {stK.name} missing .staticConst ref"
        have hPhysAndRest : ∃ physRtCount,
            StageRtInputRefsOk prog part k hkLt stDesc physRtCount ∧ afterPhys physRtCount = .ok () := by
          cases hPacked : (packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList).isPacked with
          | false =>
            simp only [hPacked, Bool.not_false, ↓reduceIte] at hk14
            refine eb_ok hk14 fun ⟨⟩ hUnp hk14a => eb_ok hk14a fun physRtCount hPure hk14b => ?_
            cases hPure
            exact ⟨_, Or.inl ⟨hPacked, rfl, hUnp⟩, hk14b⟩
          | true =>
            simp only [hPacked, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk14
            refine eb_ok hk14 fun ⟨⟩ hDed hP1 => ?_
            split at hP1
            · rename_i hPackRef
              cases hRefP : stK.inputRefs[(packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList).dedicatedRtIdxs.length]'hPackRef with
              | graphInput _ => rw [hRefP] at hP1; cases hP1
              | stageOutput _ _ => rw [hRefP] at hP1; cases hP1
              | staticConst _ _ => rw [hRefP] at hP1; cases hP1
              | packed physBytes slots =>
                rw [hRefP] at hP1; dsimp only at hP1
                refine eb_guard hP1 fun hPGuard hP2 => eb_ok hP2 fun ⟨⟩ hSlotsOk hP3 =>
                  eb_ok hP3 fun physRtCount hPure hk14b => ?_
                cases hPure
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hPGuard
                rcases hPGuard with ⟨⟨⟨hBytesEq, hPos⟩, hMod⟩, hNotEmpty⟩
                subst hBytesEq
                exact ⟨_, Or.inr ⟨hPacked, rfl, hDed, hPackRef, slots, hRefP, hPos, hMod, hNotEmpty, hSlotsOk⟩, hk14b⟩
            · cases hP1
        rcases hPhysAndRest with ⟨physRtCount, hRtInOk, hk14b⟩
        dsimp only [afterPhys] at hk14b
        have hAfterConst :
            ((stDesc.staticInputs.isEmpty = true ∧ stK.inputRefs.size = physRtCount) ∨
             (stDesc.staticInputs.isEmpty = false ∧ stK.inputRefs.size = physRtCount + 1 ∧
              ∃ (hConst : physRtCount < stK.inputRefs.size) (off bytes : Nat),
                stK.inputRefs[physRtCount]'hConst = .staticConst off bytes ∧
                off + bytes ≤ part.constantsBlob.size ∧
                part.constantsBlob.extract off (off + bytes) =
                  encodeStaticConstSurfaceBytes stDesc.staticInputs.toList ∧
                (∀ stInp ∈ stDesc.staticInputs.toList, ∃ f ∈ fullStaticInps,
                  f.id = stInp.id ∧ f.dims = stInp.dims ∧ f.staticData? = stInp.staticData?) ∧
                dagOutputsUncondNorm
                  (stDesc.runtimeInputs.toList.map (·.id) ++ staticNormedIds stDesc.inputs.toList)
                  (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true)) ∧
            (do
              guardChain (decide (stDesc.nodes = fullDNodes.extract stK.startIdx stK.endIdx))
                s!"verifyChain: {stK.name} extracted DagAneNodes do not match full program slice [{stK.startIdx}, {stK.endIdx})"
              validateStagesAux prog part (runtimeGraphInputs prog) fullStaticInps fullDNodes (k + 1)) = .ok () := by
          cases hStEmpty : stDesc.staticInputs.isEmpty with
          | true =>
            simp only [hStEmpty, ↓reduceIte] at hk14b
            exact eb_guard_beq hk14b fun hSz hk15 => ⟨Or.inl ⟨rfl, hSz⟩, hk15⟩
          | false =>
            simp only [hStEmpty, Bool.false_eq_true, ↓reduceIte] at hk14b
            refine eb_guard_beq hk14b fun hSz hk15 => ?_
            have hConst : physRtCount < stK.inputRefs.size := by omega
            simp only [hConst, ↓reduceDIte] at hk15
            cases hRefC : stK.inputRefs[physRtCount]'hConst with
            | graphInput _ => rw [hRefC] at hk15; cases hk15
            | stageOutput _ _ => rw [hRefC] at hk15; cases hk15
            | packed _ _ => rw [hRefC] at hk15; cases hk15
            | staticConst off bytes =>
              rw [hRefC] at hk15; dsimp only at hk15
              refine eb_guard hk15 fun hBytesOk hk16 =>
                eb_ok hk16 fun ⟨⟩ hStInpsOk hk17 =>
                eb_guard hk17 fun hUncondSt hk18 => ?_
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBytesOk
              have hBytesEq : part.constantsBlob.extract off (off + bytes) =
                  encodeStaticConstSurfaceBytes stDesc.staticInputs.toList := by
                cases hA : part.constantsBlob.extract off (off + bytes)
                cases hB : encodeStaticConstSurfaceBytes stDesc.staticInputs.toList
                have hD := hBytesOk.2
                rw [hA, hB] at hD
                exact congrArg ByteArray.mk hD
              exact ⟨Or.inr ⟨rfl, hSz, hConst, off, bytes, hRefC, hBytesOk.1.1.2, hBytesEq,
                validateStageStaticInputsAux_elim hStInpsOk, hUncondSt⟩, hk18⟩
        rcases hAfterConst with ⟨hConstSpec, hk19⟩
        refine eb_guard_decide hk19 fun hNodesEq hkNext => ?_
        have hrem' : r = part.stages.size - (k + 1) := by
          rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
        by_cases hEq : i = k
        · subst hEq
          exact {
            startLtEnd := of_decide_eq_true hLtB
            endLeNodes := of_decide_eq_true hLeB
            contiguous := hC
            outVidsEq := hOutV
            outsOk := hOuts
            hwxOk := hHwx
            stDesc := ⟨stDesc, physRtCount, hExt, hRtSz, hRtInOk, hConstSpec, hNodesEq⟩
          }
        · exact ih (k + 1) hrem' hkNext i hi (by omega)
  intro i hi
  exact hAux part.stages.size 0 (Nat.sub_zero _) h i hi (Nat.zero_le _)

private theorem validateChainOutputsAux_elim
    {prog : AneProgram} {part : PartitionedProgram}
    (h : validateChainOutputsAux prog part 0 = .ok ()) :
    ∀ (goi : Nat) (hgoi : goi < prog.graph.outputs.size) (hp : goi < part.outputs.size),
      let o := part.outputs[goi]
      ∃ (hs : o.stageIdx < part.stages.size) (ho : o.outputIdx < part.stages[o.stageIdx].outputs.size),
        part.stages[o.stageIdx].outputs[o.outputIdx].vid = prog.graph.outputs[goi] := by
  have hAux : ∀ (rem k : Nat), rem = prog.graph.outputs.size - k →
      validateChainOutputsAux prog part k = .ok () →
      ∀ (goi : Nat) (hgoi : goi < prog.graph.outputs.size) (hp : goi < part.outputs.size),
        k ≤ goi →
        let o := part.outputs[goi]
        ∃ (hs : o.stageIdx < part.stages.size) (ho : o.outputIdx < part.stages[o.stageIdx].outputs.size),
          part.stages[o.stageIdx].outputs[o.outputIdx].vid = prog.graph.outputs[goi] := by
    intro rem
    induction rem with
    | zero =>
      intro k hrem _ goi hgoi _ hk
      have hGe : prog.graph.outputs.size ≤ k := Nat.sub_eq_zero_iff_le.mp hrem.symm
      omega
    | succ r ih =>
      intro k hrem hk goi hgoi hp hkg
      unfold validateChainOutputsAux at hk
      have hkLt : k < prog.graph.outputs.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hkLt, ↓reduceDIte] at hk
      split at hk
      · rename_i hpk
        split at hk
        · rename_i hs
          refine eb_guard hk fun _ hk1 => ?_
          split at hk1
          · rename_i ho
            refine eb_guard_beq hk1 fun hVid hkNext => ?_
            have hrem' : r = prog.graph.outputs.size - (k + 1) := by
              rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
            by_cases hEq : goi = k
            · subst hEq; exact ⟨hs, ho, hVid⟩
            · exact ih (k + 1) hrem' hkNext goi hgoi hp (by omega)
          · cases hk1
        · cases hk
      · cases hk
  intro goi hgoi hp
  exact hAux prog.graph.outputs.size 0 (Nat.sub_zero _) h goi hgoi hp (Nat.zero_le _)

structure ValidChainFacts (prog : AneProgram) (part : PartitionedProgram)
    (fullDesc : MultiDagAneDesc) : Prop where
  stagesNonEmpty : part.stages.size ≥ 1
  startZero : (part.stages[0]'(by omega)).startIdx = 0
  endFull : (part.stages[part.stages.size - 1]'(by omega)).endIdx = prog.graph.nodes.size
  stagesOk : ∀ (i : Nat) (hi : i < part.stages.size),
    ValidStageFacts prog part fullDesc.staticInputs.toList fullDesc.nodes i hi
  outSizeEq : part.outputs.size = prog.graph.outputs.size
  chainOutsOk : ∀ (goi : Nat) (hgoi : goi < prog.graph.outputs.size) (hp : goi < part.outputs.size),
    let o := part.outputs[goi]
    ∃ (hs : o.stageIdx < part.stages.size) (ho : o.outputIdx < part.stages[o.stageIdx].outputs.size),
      part.stages[o.stageIdx].outputs[o.outputIdx].vid = prog.graph.outputs[goi]

theorem validatePartitionedChain_elim
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hVal : validatePartitionedChain prog part = .ok ())
    (hFull : extractMultiDagAne? prog = some fullDesc) :
    ValidChainFacts prog part fullDesc := by
  unfold validatePartitionedChain at hVal
  refine eb_guard hVal fun _ h0 => eb_guard h0 fun _ h1 => ?_
  by_cases hNE : part.stages.size ≥ 1
  · simp only [hNE, ↓reduceDIte] at h1
    refine eb_guard h1 fun _ h2 => eb_ok h2 fun ⟨⟩ _ h3 =>
      eb_guard_beq h3 fun hStart0 h4 => eb_guard_beq h4 fun hEndN h5 => ?_
    unfold extractMultiDagAne? at hFull
    split at hFull
    · cases hFull
    · cases hInps : extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList with
      | none => rw [hInps] at hFull; cases hFull
      | some fullInps =>
        rw [hInps] at hFull h5; dsimp only at hFull h5
        split at hFull
        · cases hFull
        · cases hNds : extractDagNodes (dagInputShapeEnv fullInps) prog.graph.nodes.toList with
          | none => rw [hNds] at hFull; cases hFull
          | some pair =>
            rcases pair with ⟨fullDNodes, fullEnvF⟩
            rw [hNds] at hFull h5; dsimp only at hFull h5
            cases hOuts : extractDagOutputs (dagInputShapeEnv fullInps) fullEnvF prog.graph.outputs.toList with
            | none => rw [hOuts] at hFull; cases hFull
            | some fullOuts =>
              rw [hOuts] at hFull; cases hFull
              refine eb_ok h5 fun ⟨⟩ hStages h6 =>
                eb_guard_beq h6 fun hOutSz h7 => ?_
              have hFullStEq : fullInps.filter (·.isStatic) =
                  (staticDagInputs fullInps.toArray).toList := by
                simp only [staticDagInputs, Array.toList_filter]
              rw [hFullStEq] at hStages
              exact {
                stagesNonEmpty := hNE
                startZero := hStart0
                endFull := hEndN
                stagesOk := validateStagesAux_elim hStages
                outSizeEq := hOutSz
                chainOutsOk := validateChainOutputsAux_elim h7
              }
  · simp only [hNE, ↓reduceDIte] at h1; cases h1

end Vane.Proofs
