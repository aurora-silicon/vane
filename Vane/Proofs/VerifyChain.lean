module

public import Vane.Spec.FrozenVerifyChain
import all Vane.VerifyChain
import all Vane.View
import all Vane.Pe
import Vane.Proofs.CoreIR
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.BackendStripDag
import Vane.Proofs.CoreToHwx
import Vane.Proofs.MachineFootprint.Refinement

public section

/-!
# Formal End-to-End Multi-Stage Concurrent Chain Soundness Proof

Proves against the frozen multi-stage concurrent execution semantics (`Vane.Spec.runChainConcurrent`)
and specifications in `Vane.Spec.FrozenVerifyChain`:

1. `verifyChain_e2e_concurrent_sound` & `verifyChain_e2e_concurrent_spec`: For any sealed
   `vc : VerifiedChain` and any `hProg : MultiDagAneProgram vc.prog`, executing `runChainConcurrent`
   over ANY complete per-stage concurrent hardware traces permitted by `verifyHwxTasksWithFootprints`
   produces bit-for-bit `multiDagAneSem vc.prog hProg xs` on every whole-graph output and every coordinate.
2. `compileVerifiedPartitionedAneProgramWithMaxTasks_e2e_concurrent_sound` and
   `compileVerifiedPartitionedAneProgram_e2e_concurrent_sound`: Direct corollaries for
   `compileVerifiedPartitionedAneProgramWithMaxTasks` and `compileVerifiedPartitionedAneProgram`.
3. `e2e_core_to_chain_concurrent_sound` & `e2e_core_to_chain_concurrent_spec`: Unbroken end-to-end
   CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` → sealed multi-stage chain →
   `runChainConcurrent` soundness against `evalCoreFp16Outputs g0 env`.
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
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Surface Unpacking & Packed Output Offset Lemmas
-- ============================================================================

private theorem unpackOutputSurface_eq_surfaceOf
    {d : TensorDims} {byteOff : Nat} {yHwx : Machine.Surface UInt16} {t : Tensor UInt16 d}
    (hElems : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      elemAt d byteOff yHwx ch r col = some (t ch r col)) :
    unpackOutputSurface d byteOff yHwx = surfaceOf d t := by
  unfold unpackOutputSurface surfaceOf
  apply Array.ext (by simp)
  intro idx h1 h2
  simp only [Array.getElem_ofFn]
  let b := 2 * idx
  let ch := b / surfPlane d
  let r := b % surfPlane d / surfRow d
  let xb := b % surfPlane d % surfRow d
  change (if ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then yHwx.getD ((byteOff + b) / 2) none else none) =
    if h : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then some (t ⟨ch, h.1⟩ ⟨r, h.2.1⟩ ⟨xb / 2, h.2.2⟩) else none
  split
  · rename_i hc
    have hR2 : surfRow d % 2 = 0 := by
      unfold surfRow Vane.Binary.alignUp
      dsimp only
      split
      · omega
      · split <;> omega
    have hP2 : surfPlane d % 2 = 0 := by
      unfold surfPlane
      exact mul_mod_zero_of_right hR2
    have hb2 : b % 2 = 0 := Nat.mul_mod_right 2 idx
    have hModP2 : (b % surfPlane d) % 2 = 0 := by
      have hdm := Nat.div_add_mod b (surfPlane d)
      have hMul2 : (surfPlane d * (b / surfPlane d)) % 2 = 0 := by
        rw [Nat.mul_comm]; exact mul_mod_zero_of_right hP2
      omega
    have hXb2 : xb % 2 = 0 := by
      have hdm := Nat.div_add_mod (b % surfPlane d) (surfRow d)
      have hMul2 : (surfRow d * (b % surfPlane d / surfRow d)) % 2 = 0 := by
        rw [Nat.mul_comm]; exact mul_mod_zero_of_right hR2
      omega
    have hbEq : b = surfOffset d ch r (xb / 2) := by
      unfold surfOffset
      have h1 : ch * surfPlane d + b % surfPlane d = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b (surfPlane d)
      have h2 : r * surfRow d + xb = b % surfPlane d := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (b % surfPlane d) (surfRow d)
      have h3 : 2 * (xb / 2) = xb := by
        have := Nat.div_add_mod xb 2; omega
      omega
    rw [hbEq]
    exact hElems ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩
  · rfl

private theorem stagePackedOutOffset_eq_packedOutOffset
    {sOuts : Array StageOutputInfo} {dOuts : Array DagAneOutput}
    (hSz : sOuts.size = dOuts.size)
    (hDims : ∀ j : Fin dOuts.size,
      shape4DToDims (sOuts[j.val]'(hSz.symm ▸ j.isLt)).shape = dOuts[j].dims)
    (oi : Nat) :
    stagePackedOutOffset sOuts oi = packedOutOffset dOuts oi := by
  unfold stagePackedOutOffset packedOutOffset
  have hGo : ∀ (rem j acc : Nat), rem = min oi dOuts.size - j →
      stagePackedOutOffset.go sOuts oi j acc = packedOutOffset.go dOuts oi j acc := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem
      unfold stagePackedOutOffset.go packedOutOffset.go
      have hGe : min oi dOuts.size ≤ j := Nat.sub_eq_zero_iff_le.mp hrem.symm
      have hGeS : min oi sOuts.size ≤ j := by rwa [hSz]
      simp only [Nat.not_lt.mpr hGe, Nat.not_lt.mpr hGeS, ↓reduceDIte]
    | succ r ih =>
      intro j acc hrem
      unfold stagePackedOutOffset.go packedOutOffset.go
      have hj : j < min oi dOuts.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      have hjS : j < min oi sOuts.size := by rwa [hSz]
      have hjD : j < dOuts.size := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
      simp only [hj, hjS, ↓reduceDIte]
      have hrem' : r = min oi dOuts.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      have hDimJ := hDims ⟨j, hjD⟩
      simp only [Fin.getElem_fin] at hDimJ
      rw [hDimJ]
      exact ih (j + 1) (acc + surfSpan dOuts[j].dims) hrem'
  exact hGo (min oi dOuts.size) 0 0 (Nat.sub_zero _).symm

private theorem elem_surfaceOf (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elem d (surfaceOf d t) ch r col = some (t ch r col) := by
  have h := surfaceOf_getD_inputPort d t ch r col
  simpa only [elem, MemPort.offset, surfOffset, Nat.zero_add] using h

private theorem surfaceOf_eq_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    surfaceOf d2 (h ▸ t) = surfaceOf d1 t := by
  subst h; rfl

private theorem tensor_cast_apply_vc {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1)
    (ch : Fin d1.c) (r : Fin d1.h) (col : Fin d1.w) :
    (h ▸ t : Tensor UInt16 d2) ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ =
      t ch r col := by
  subst h; rfl

private theorem elem_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (s : Machine.Surface UInt16)
    (ch : Fin d1.c) (r : Fin d1.h) (col : Fin d1.w) :
    elem d2 s ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ =
      elem d1 s ch r col := by
  subst h; rfl

-- ============================================================================
-- 3. Elimination Lemmas for `Vane.VerifyChain`
-- ============================================================================

private theorem eb_ok {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with
  | error _ => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact k a hm h

private theorem guardChain_ok {c : Bool} {msg : String} (h : guardChain c msg = .ok ()) :
    c = true := by
  unfold guardChain at h; cases c <;> first | rfl | cases h

private theorem eb_guard {β : Type} {P : Prop} {c : Bool} {msg : String}
    {f : Unit → Except String β} {r : β}
    (h : (guardChain c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P :=
  eb_ok h fun ⟨⟩ hg hf => k (guardChain_ok hg) hf

private theorem eb_guard_beq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop}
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

private theorem findNodeOutputShape_elim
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

private theorem validateStageInputRefsAux_elim
    {prog : AneProgram} {part : PartitionedProgram} {i : Nat} {st : CompiledStage}
    (h : validateStageInputRefsAux prog part i st 0 = .ok ()) :
    ∀ (j : Nat) (hj : j < st.inputRefs.size) (hIn : j < st.slicedProgram.graph.inputs.size),
      let sIn := st.slicedProgram.graph.inputs[j]
      match st.inputRefs[j] with
      | .graphInput gi =>
        ∃ hgi : gi < prog.graph.inputs.size,
          sIn.1 = prog.graph.inputs[gi].1 ∧
          sIn.2.2 = prog.graph.inputs[gi].2.2
      | .stageOutput srcStage srcOut =>
        srcStage < i ∧
        ∃ (hsrcSz : srcStage < part.stages.size)
          (hso : srcOut < part.stages[srcStage].outputs.size),
          sIn.1 = part.stages[srcStage].outputs[srcOut].vid ∧
          tensorTypeToShape4D sIn.2.2 s!"verifyChain: {st.name}.inputRefs[{j}]" =
            .ok part.stages[srcStage].outputs[srcOut].shape := by
  have hAux : ∀ (rem k : Nat), rem = st.inputRefs.size - k →
      validateStageInputRefsAux prog part i st k = .ok () →
      ∀ (j : Nat) (hj : j < st.inputRefs.size) (hIn : j < st.slicedProgram.graph.inputs.size),
        k ≤ j →
        let sIn := st.slicedProgram.graph.inputs[j]
        match st.inputRefs[j] with
        | .graphInput gi =>
          ∃ hgi : gi < prog.graph.inputs.size,
            sIn.1 = prog.graph.inputs[gi].1 ∧
            sIn.2.2 = prog.graph.inputs[gi].2.2
        | .stageOutput srcStage srcOut =>
          srcStage < i ∧
          ∃ (hsrcSz : srcStage < part.stages.size)
            (hso : srcOut < part.stages[srcStage].outputs.size),
            sIn.1 = part.stages[srcStage].outputs[srcOut].vid ∧
            tensorTypeToShape4D sIn.2.2 s!"verifyChain: {st.name}.inputRefs[{j}]" =
              .ok part.stages[srcStage].outputs[srcOut].shape := by
    intro rem
    induction rem with
    | zero =>
      intro k hrem _ j hj _ hkj
      have hGe : st.inputRefs.size ≤ k := Nat.sub_eq_zero_iff_le.mp hrem.symm
      omega
    | succ r ih =>
      intro k hrem hk j hj hIn hkj
      unfold validateStageInputRefsAux at hk
      have hkLt : k < st.inputRefs.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hkLt, ↓reduceDIte] at hk
      split at hk
      · rename_i hInK
        have hrem' : r = st.inputRefs.size - (k + 1) := by
          rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
        cases hRefK : st.inputRefs[k] with
        | graphInput gi =>
          rw [hRefK] at hk; dsimp only at hk
          split at hk
          · rename_i hgi
            refine eb_guard_beq hk fun hId hk1 => eb_guard_decide hk1 fun hTy hkNext => ?_
            by_cases hEq : j = k
            · subst hEq; simp only [hRefK]; exact ⟨hgi, hId, hTy⟩
            · exact ih (k + 1) hrem' hkNext j hj hIn (by omega)
          · cases hk
        | stageOutput srcStage srcOut =>
          rw [hRefK] at hk; dsimp only at hk
          split at hk
          · rename_i hsrc
            split at hk
            · rename_i hso
              refine eb_guard_beq hk fun hId hk1 => eb_ok hk1 fun sInSh hT hk2 =>
                eb_guard_decide hk2 fun hSh hkNext => ?_
              subst hSh
              by_cases hEq : j = k
              · subst hEq; simp only [hRefK]; exact ⟨hsrc.1, hsrc.2, hso, hId, hT⟩
              · exact ih (k + 1) hrem' hkNext j hj hIn (by omega)
            · cases hk
          · cases hk
      · cases hk
  intro j hj hIn
  exact hAux st.inputRefs.size 0 (Nat.sub_zero _) h j hj hIn (Nat.zero_le _)

private theorem validateStageOutputsAux_elim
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

private theorem validateStageHwx_elim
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

private structure ValidStageFacts (prog : AneProgram) (part : PartitionedProgram)
    (fullDNodes : Array DagAneNode) (i : Nat) (hi : i < part.stages.size) : Prop where
  startLtEnd : part.stages[i].startIdx < part.stages[i].endIdx
  endLeNodes : part.stages[i].endIdx ≤ prog.graph.nodes.size
  contiguous : ∀ hNext : i + 1 < part.stages.size,
    part.stages[i].endIdx = part.stages[i + 1].startIdx
  inSizeEq : part.stages[i].slicedProgram.graph.inputs.size = part.stages[i].inputRefs.size
  outVidsEq : part.stages[i].slicedProgram.graph.outputs = part.stages[i].outputs.map (·.vid)
  inRefsOk : validateStageInputRefsAux prog part i part.stages[i] 0 = .ok ()
  outsOk : validateStageOutputsAux prog part.stages[i] 0 = .ok ()
  hwxOk : validateStageHwx part.stages[i] = .ok ()
  stDesc : ∃ d, extractMultiDagAne? part.stages[i].slicedProgram = some d ∧
    d.nodes = fullDNodes.extract part.stages[i].startIdx part.stages[i].endIdx

private theorem validateStagesAux_elim
    {prog : AneProgram} {part : PartitionedProgram} {fullDNodes : Array DagAneNode}
    (h : validateStagesAux prog part fullDNodes 0 = .ok ()) :
    ∀ (i : Nat) (hi : i < part.stages.size), ValidStageFacts prog part fullDNodes i hi := by
  have hAux : ∀ (rem k : Nat), rem = part.stages.size - k →
      validateStagesAux prog part fullDNodes k = .ok () →
      ∀ (i : Nat) (hi : i < part.stages.size), k ≤ i →
        ValidStageFacts prog part fullDNodes i hi := by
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
      have hContig : (∀ hNext : k + 1 < part.stages.size,
          stK.endIdx = part.stages[k + 1].startIdx) ∧
          (do
            guardChain (stK.slicedProgram.graph.target == prog.graph.target)
              s!"verifyChain: {stK.name} target mismatch"
            guardChain (stK.slicedProgram.graph.nodes == prog.graph.nodes.extract stK.startIdx stK.endIdx)
              s!"verifyChain: {stK.name} slicedProgram nodes do not match prog.graph.nodes[{stK.startIdx}:{stK.endIdx}]"
            guardChain (stK.inputRefs.size > 0)
              s!"verifyChain: {stK.name} must have at least one input"
            guardChain (stK.slicedProgram.graph.inputs.size == stK.inputRefs.size)
              s!"verifyChain: {stK.name} slicedProgram input count {stK.slicedProgram.graph.inputs.size} != inputRefs {stK.inputRefs.size}"
            guardChain (stK.slicedProgram.graph.outputs == stK.outputs.map StageOutputInfo.vid)
              s!"verifyChain: {stK.name} slicedProgram outputs do not match stage output ValueIds"
            guardChain (allUniqueVids (stK.outputs.map StageOutputInfo.vid).toList)
              s!"verifyChain: {stK.name} has duplicate output ValueIds"
            guardChain (stK.compiled.machine.outputs.size == stK.outputs.size)
              s!"verifyChain: {stK.name} compiled.machine.outputs count {stK.compiled.machine.outputs.size} != stage outputs {stK.outputs.size}"
            validateStageInputRefsAux prog part k stK 0
            validateStageOutputsAux prog stK 0
            validateStageMachineOutputsAux stK 0
            validateStageHwx stK
            match extractMultiDagAne? stK.slicedProgram with
            | none =>
              .error s!"verifyChain: {stK.name} slicedProgram failed MultiDagAne extraction"
            | some stDesc =>
              guardChain (decide (stDesc.nodes = fullDNodes.extract stK.startIdx stK.endIdx))
                s!"verifyChain: {stK.name} extracted DagAneNodes do not match full program slice [{stK.startIdx}, {stK.endIdx})"
              validateStagesAux prog part fullDNodes (k + 1)) = .ok () := by
        by_cases hNext : k + 1 < part.stages.size
        · simp only [hNext, ↓reduceDIte] at hk4
          exact eb_guard_beq hk4 fun hEq hk5 => ⟨fun _ => hEq, hk5⟩
        · simp only [hNext, ↓reduceDIte] at hk4
          exact ⟨fun h => absurd h hNext, hk4⟩
      rcases hContig with ⟨hC, hk5⟩
      refine eb_guard hk5 fun _ hk6 => eb_guard hk6 fun _ hk6b =>
        eb_guard hk6b fun _ hk7 =>
        eb_guard_beq hk7 fun hInSz hk8 => eb_guard_beq hk8 fun hOutV hk9 =>
        eb_guard hk9 fun _ hk10 => eb_guard hk10 fun _ hk10b =>
        eb_ok hk10b fun ⟨⟩ hInRefs hk11 =>
        eb_ok hk11 fun ⟨⟩ hOuts hk12 => eb_ok hk12 fun ⟨⟩ _ hk12b =>
        eb_ok hk12b fun ⟨⟩ hHwx hk13 => ?_
      cases hExt : extractMultiDagAne? stK.slicedProgram with
      | none => rw [hExt] at hk13; cases hk13
      | some stDesc =>
        rw [hExt] at hk13; dsimp only at hk13
        refine eb_guard_decide hk13 fun hNodesEq hkNext => ?_
        have hrem' : r = part.stages.size - (k + 1) := by
          rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
        by_cases hEq : i = k
        · subst hEq
          exact {
            startLtEnd := of_decide_eq_true hLtB
            endLeNodes := of_decide_eq_true hLeB
            contiguous := hC
            inSizeEq := hInSz
            outVidsEq := hOutV
            inRefsOk := hInRefs
            outsOk := hOuts
            hwxOk := hHwx
            stDesc := ⟨stDesc, hExt, hNodesEq⟩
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

private structure ValidChainFacts (prog : AneProgram) (part : PartitionedProgram)
    (fullDesc : MultiDagAneDesc) : Prop where
  stagesNonEmpty : part.stages.size ≥ 1
  startZero : (part.stages[0]'(by omega)).startIdx = 0
  endFull : (part.stages[part.stages.size - 1]'(by omega)).endIdx = prog.graph.nodes.size
  stagesOk : ∀ (i : Nat) (hi : i < part.stages.size),
    ValidStageFacts prog part fullDesc.nodes i hi
  outSizeEq : part.outputs.size = prog.graph.outputs.size
  chainOutsOk : ∀ (goi : Nat) (hgoi : goi < prog.graph.outputs.size) (hp : goi < part.outputs.size),
    let o := part.outputs[goi]
    ∃ (hs : o.stageIdx < part.stages.size) (ho : o.outputIdx < part.stages[o.stageIdx].outputs.size),
      part.stages[o.stageIdx].outputs[o.outputIdx].vid = prog.graph.outputs[goi]

private theorem validatePartitionedChain_elim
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
    · cases hInps : extractDagInputs prog.graph.inputs.toList with
      | none => rw [hInps] at hFull; cases hFull
      | some fullInps =>
        rw [hInps] at hFull h5; dsimp only at hFull h5
        cases hNds : extractDagNodes (dagInputShapeEnv fullInps) prog.graph.nodes.toList with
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
            exact {
              stagesNonEmpty := hNE
              startZero := hStart0
              endFull := hEndN
              stagesOk := validateStagesAux_elim hStages
              outSizeEq := hOutSz
              chainOutsOk := validateChainOutputsAux_elim h7
            }
  · simp only [hNE, ↓reduceDIte] at h1; cases h1

-- ============================================================================
-- 4. `neNorm`, `isF16NaN`, Shape4D, and `DagAneNode` Sub-Environment Lemmas
-- ============================================================================

private theorem shape4DToDims_eq_of_parseDims4D
    {ty : TensorType} {ctx : String} {sh : Shape4D} {d : TensorDims}
    (hT : tensorTypeToShape4D ty ctx = .ok sh)
    (hP : parseDims4D? ty.shape = some d) :
    shape4DToDims sh = d := by
  unfold parseDims4D? at hP
  generalize hL : ty.shape.toList = xs at hP
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  · simp at hP
  · simp at hP
  · simp at hP
  · simp at hP
  · cases a0 with
    | zero => simp at hP
    | succ k =>
      cases k with
      | zero =>
        cases hc : (decide (a1 > 0) && decide (a2 > 0) && decide (a3 > 0)) with
        | true =>
          simp only [hc, ↓reduceIte, Option.some.injEq] at hP
          subst hP
          have hArr : ty.shape = #[1, a1, a2, a3] := by
            have := congrArg List.toArray hL
            simpa using this
          have hOf : Shape4D.ofArray #[1, a1, a2, a3] = .ok { n := 1, c := a1, h := a2, w := a3 } := rfl
          unfold tensorTypeToShape4D at hT
          rw [hArr, hOf] at hT
          cases hT
          rfl
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hP
          cases hP
      | succ _ => simp at hP
  · simp at hP

private theorem isF16NaN_false_of_neNorm {u : UInt16} (hu : neNorm u = u) :
    isF16NaN u = false := by
  rcases neNorm_cases hu with rfl | rfl | rfl | ⟨hfin, _⟩
  · rfl
  · rfl
  · rfl
  · unfold isF16NaN
    rw [beq_eq_false_iff_ne.mpr hfin]
    rfl

private theorem dagOutputsUncondNorm_implies_dagNormFreeAux
    (normed outIds : List ValueId) (nodes : List DagAneNode)
    (h : dagOutputsUncondNorm normed outIds nodes = true) :
    dagNormFreeAux normed outIds nodes = true := by
  induction nodes generalizing normed with
  | nil => exact h
  | cons nd rest ih =>
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih _ h
      | false =>
        unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
        by_cases hEq : inD == outD
        · simp only [hEq, ↓reduceIte] at h ⊢; exact ih _ h
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih _ h.2⟩
    | transpose inId outId inD outD perm =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      by_cases hEq : perm == #[0, 1, 2, 3]
      · simp only [hEq, ↓reduceIte] at h ⊢; exact ih _ h
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih _ h.2⟩
    | cSlice inId outId inD outD cStart =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | cConcat inIds outId inD outD =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | hwConcat inIds outId inD outD ax =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih _ h.2⟩
    | matmulJoin inIds outId heads totalM n sliceMs =>
      unfold dagOutputsUncondNorm at h; unfold dagNormFreeAux
      simp only [Bool.and_eq_true] at h
      exact ih _ h.2
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
    | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ =>
      exact ih _ h

/-- Pointwise scalar predicate lifted to a shaped fp16 tensor. -/
private def TensorAllP (P : UInt16 → Prop) (d : TensorDims) (t : Tensor UInt16 d) : Prop :=
  ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), P (t ch r col)

/-- Every value bound in `vEnv` whose `ValueId` is in `S` satisfies `P`. -/
private def EnvSetAllP (P : UInt16 → Prop) (S : List ValueId) (vEnv : DagEnv) : Prop :=
  ∀ v, S.contains v = true → ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t

/-- Every value bound in `vEnv` satisfies `P`. -/
private def EnvAllP (P : UInt16 → Prop) (vEnv : DagEnv) : Prop :=
  ∀ v d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t

private theorem evalConcatPixel_allP {P : UInt16 → Prop} (h0 : P 0x0000) {hOut wOut : Nat} :
    ∀ {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ e ∈ ts, TensorAllP P e.1 e.2) →
      ∀ ch (r : Fin hOut) (col : Fin wOut), P (evalConcatPixel hOut wOut ts ch r col)
  | [], _, _, _, _ => h0
  | ⟨d, t⟩ :: rest, hall, ch, r, col => by
    unfold evalConcatPixel
    split
    · exact hall ⟨d, t⟩ (List.mem_cons_self ..) _ _ _
    · exact evalConcatPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) _ r col

private theorem evalHwConcatPixel_allP {P : UInt16 → Prop} (h0 : P 0x0000)
    {axis : Nat} {outDims : TensorDims} :
    ∀ {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ e ∈ ts, TensorAllP P e.1 e.2) →
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) coord,
        P (evalHwConcatPixel axis outDims ts ch r col coord)
  | [], _, _, _, _, _ => h0
  | ⟨d, t⟩ :: rest, hall, ch, r, col, coord => by
    unfold evalHwConcatPixel
    split
    · split
      · exact hall ⟨d, t⟩ (List.mem_cons_self ..) _ _ _
      · exact evalHwConcatPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) ch r col _
    · split
      · exact hall ⟨d, t⟩ (List.mem_cons_self ..) _ _ _
      · exact evalHwConcatPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) ch r col _

private theorem evalMatmulJoinPixel_allP {P : UInt16 → Prop} (h0 : P 0x0000) {heads n : Nat} :
    ∀ {ts : List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      (∀ e ∈ ts, TensorAllP P { c := heads * e.1, h := 1, w := n } e.2) →
      ∀ bi remM (ni : Fin n), P (evalMatmulJoinPixel heads n ts bi remM ni)
  | [], _, _, _, _ => h0
  | ⟨mi, t⟩ :: rest, hall, bi, remM, ni => by
    unfold evalMatmulJoinPixel
    split
    · exact hall ⟨mi, t⟩ (List.mem_cons_self ..) _ _ _
    · exact evalMatmulJoinPixel_allP h0 (fun e hm => hall e (List.mem_cons_of_mem _ hm)) bi _ ni

private theorem lookupDagConcatInputs_allP {P : UInt16 → Prop} {vEnv : DagEnv} {hOut wOut : Nat} :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t) →
      lookupDagConcatInputs vEnv hOut wOut inIds inDims = some ts →
      ∀ e ∈ ts, TensorAllP P e.1 e.2
  | [], [], _, _, h => by cases h; intro _ hm; cases hm
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | v :: vs, d :: ds, ts, hall, h => by
    unfold lookupDagConcatInputs at h
    cases hv : lookupDagVal vEnv v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rcases dv with ⟨d', t⟩; rw [hv] at h
      cases hr : lookupDagConcatInputs vEnv hOut wOut vs ds with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; dsimp only at h
        split at h
        · rename_i hc; cases h
          intro e hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · rcases hc with ⟨rfl, _, _⟩
            exact hall v (List.mem_cons_self ..) d' t hv
          · exact lookupDagConcatInputs_allP (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hr e hm'
        · cases h

private theorem lookupDagHwConcatInputs_allP {P : UInt16 → Prop} {vEnv : DagEnv}
    {axis : Nat} {outDims : TensorDims} :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      (∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t) →
      lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts →
      ∀ e ∈ ts, TensorAllP P e.1 e.2
  | [], [], _, _, h => by cases h; intro _ hm; cases hm
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | v :: vs, d :: ds, ts, hall, h => by
    unfold lookupDagHwConcatInputs at h
    cases hv : lookupDagVal vEnv v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rcases dv with ⟨d', t⟩
      cases hr : lookupDagHwConcatInputs vEnv axis outDims vs ds with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; dsimp only at h
        by_cases hc : d' = d ∧ d.c = outDims.c ∧ (if axis = 2 then d.w = outDims.w else d.h = outDims.h)
        · rw [dite_eq_left_of_eq_true (eq_true hc)] at h; cases h
          intro e hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · cases hc.1
            exact hall v (List.mem_cons_self ..) d t hv
          · exact lookupDagHwConcatInputs_allP (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hr e hm'
        · rw [dite_eq_right_of_eq_false (eq_false hc)] at h; cases h

private theorem lookupDagMatmulJoinInputs_allP {P : UInt16 → Prop} {vEnv : DagEnv}
    {heads n : Nat} :
    ∀ {inIds : List ValueId} {sliceMs : List Nat}
      {ts : List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      (∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t) →
      lookupDagMatmulJoinInputs vEnv heads n inIds sliceMs = some ts →
      ∀ e ∈ ts, TensorAllP P { c := heads * e.1, h := 1, w := n } e.2
  | [], [], _, _, h => by cases h; intro _ hm; cases hm
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | v :: vs, mi :: ms, ts, hall, h => by
    unfold lookupDagMatmulJoinInputs at h
    cases hv : lookupDagVal vEnv v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rcases dv with ⟨d', t⟩; rw [hv] at h
      cases hr : lookupDagMatmulJoinInputs vEnv heads n vs ms with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; dsimp only at h
        split at h
        · rename_i hc; cases h
          intro e hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · subst hc; exact hall v (List.mem_cons_self ..) _ t hv
          · exact lookupDagMatmulJoinInputs_allP (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hr e hm'
        · cases h

private def ViewInputsAllP (P : UInt16 → Prop) (vEnv : DagEnv) : DagAneNode → Prop
  | .reshape inId _ _ _ false => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .transpose inId _ _ _ _ => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .cSlice inId _ _ _ _ => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .cConcat inIds _ _ _ => ∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t
  | .slice4D inId _ _ _ _ _ _ _ _ => ∀ d t, lookupDagVal vEnv inId = some ⟨d, t⟩ → TensorAllP P d t
  | .hwConcat inIds _ _ _ _ => ∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t
  | .matmulJoin inIds _ _ _ _ _ => ∀ v ∈ inIds, ∀ d t, lookupDagVal vEnv v = some ⟨d, t⟩ → TensorAllP P d t
  | _ => True

private theorem evalDagNode_out_allP
    {P : UInt16 → Prop} (h0 : P 0x0000) (hOfNorm : ∀ u, neNorm u = u → P u)
    {sEnv : List (ValueId × TensorDims)} {vEnv vEnv' : DagEnv} {nd : DagAneNode}
    (hNdV : nd.Valid sEnv)
    (hEv : evalDagNode vEnv nd = some vEnv')
    (hViewIns : ViewInputsAllP P vEnv nd) :
    ∃ (outT : Tensor UInt16 nd.outDims),
      vEnv' = (nd.outId, ⟨nd.outDims, outT⟩) :: vEnv ∧
      TensorAllP P nd.outDims outT := by
  cases nd with
  | unary inId outId dims op =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hd; subst hd; cases hEv
        exact ⟨_, rfl, fun ch r col => hOfNorm _ (neNorm_evalDagUnaryOp hNdV.2.2.2.2.2 _)⟩
      · cases hEv
  | binary xId zId outId xDims zDims outDims op rev =>
    simp only [evalDagNode] at hEv
    cases hx : lookupDagVal vEnv xId with
    | none => rw [hx] at hEv; cases hEv
    | some dvx =>
      cases hz : lookupDagVal vEnv zId with
      | none => rw [hx, hz] at hEv; cases hEv
      | some dvz =>
        rcases dvx with ⟨dx, tx⟩; rcases dvz with ⟨dz, tz⟩
        rw [hx, hz] at hEv; dsimp only at hEv
        split at hEv
        · split at hEv
          · cases hEv
            refine ⟨_, rfl, fun ch r col => ?_⟩
            cases rev <;> exact hOfNorm _ (neNorm_peF16Binary _ _ _)
          · cases hEv
        · cases hEv
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      cases heff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
      | none => rw [hv, heff] at hEv; cases hEv
      | some effB =>
        rcases dv with ⟨d, t⟩; rw [hv, heff] at hEv; dsimp only at hEv
        split at hEv
        · cases hEv
          have hActV : act.Valid := hNdV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_convActDesc hActV (neNorm_q15ToFp16 _))⟩
        · cases hEv
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hd; subst hd
        cases hq : evalNeConvQuantTensor d outDims kh kw pt pl qWeights bias? act t with
        | none => rw [hq] at hEv; cases hEv
        | some outT =>
          rw [hq] at hEv; cases hEv
          have hActV : act.Valid := hNdV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          exact ⟨outT, rfl, fun ch r col => hOfNorm _ (neNorm_evalNeConvQuantTensor hActV hq ch r col)⟩
      · cases hEv
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
      · cases hEv
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)⟩
      · cases hEv
  | cSlice inId outId inDims outDims cStart =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hc; rcases hc with ⟨rfl, _, _, _⟩; cases hEv
        exact ⟨_, rfl, fun ch r col => hViewIns d t hv _ _ _⟩
      · cases hEv
  | cConcat inIds outId inDims outDims =>
    simp only [evalDagNode] at hEv
    cases hl : lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; cases hEv
      exact ⟨_, rfl, fun ch r col =>
        evalConcatPixel_allP h0 (lookupDagConcatInputs_allP hViewIns hl) ch.val r col⟩
  | peReduce inId outId inDims outDims rc rh kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalPeReduceCell _ _ _ _ _)⟩
      · cases hEv
  | neChannelReduce inId outId inDims outDims kind =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNeChannelReducePixel _ _ _ _ _)⟩
      · cases hEv
  | reshape inId outId inDims outDims applyNorm =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hc; rcases hc with ⟨rfl, _, _, _, _⟩; cases hEv
        cases applyNorm with
        | true =>
          exact ⟨_, rfl, fun _ _ _ => by dsimp only; simp only [↓reduceIte]; exact hOfNorm _ (neNorm_neNorm _)⟩
        | false =>
          exact ⟨_, rfl, fun _ _ _ => by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact hViewIns d t hv _ _ _⟩
      · cases hEv
  | transpose inId outId inDims outDims perm =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hd; subst hd; cases hEv
        refine ⟨_, rfl, fun _ _ _ => ?_⟩
        dsimp only; split
        · exact hViewIns d t hv _ _ _
        · exact h0
      · cases hEv
  | matmulTr inId outId heads rows cols =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_neNorm _)⟩
      · cases hEv
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    simp only [evalDagNode] at hEv
    cases ha : lookupDagVal vEnv aId with
    | none => rw [ha] at hEv; cases hEv
    | some dva =>
      cases hb : lookupDagVal vEnv bId with
      | none => rw [ha, hb] at hEv; cases hEv
      | some dvb =>
        rcases dva with ⟨da, ta⟩; rcases dvb with ⟨db, tb⟩
        rw [ha, hb] at hEv; dsimp only at hEv
        split at hEv
        · cases hEv
          exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_evalNeMatmulCell _ _ _ _)⟩
        · cases hEv
  | matmulJoin inIds outId heads totalM n sliceMs =>
    simp only [evalDagNode] at hEv
    cases hl : lookupDagMatmulJoinInputs vEnv heads n inIds sliceMs with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun ch _ ni =>
          evalMatmulJoinPixel_allP h0 (lookupDagMatmulJoinInputs_allP hViewIns hl) _ _ ni⟩
      · cases hEv
  | constAnchor inId outId inDims =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · cases hEv
        exact ⟨_, rfl, fun _ _ _ => hOfNorm _ (neNorm_neNorm _)⟩
      · cases hEv
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    simp only [evalDagNode] at hEv
    cases hv : lookupDagVal vEnv inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rcases dv with ⟨d, t⟩; rw [hv] at hEv; dsimp only at hEv
      split at hEv
      · rename_i hc; rcases hc with ⟨rfl, _, _, _⟩; cases hEv
        exact ⟨_, rfl, fun ch r col => hViewIns d t hv _ _ _⟩
      · cases hEv
  | hwConcat inIds outId inDims outDims axis =>
    simp only [evalDagNode] at hEv
    cases hl : lookupDagHwConcatInputs vEnv axis outDims inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; cases hEv
      exact ⟨_, rfl, fun ch r col =>
        evalHwConcatPixel_allP h0 (lookupDagHwConcatInputs_allP hViewIns hl) ch r col _⟩

private theorem evalDagNodes_preserves_allP
    {P : UInt16 → Prop} (h0 : P 0x0000) (hOfNorm : ∀ u, neNorm u = u → P u)
    {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv vEnvOut : DagEnv} {nodes : List DagAneNode}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hAll : EnvAllP P vEnv)
    (hEv : evalDagNodes vEnv nodes = some vEnvOut) :
    EnvAllP P vEnvOut := by
  induction nodes generalizing sEnv vEnv with
  | nil => cases hEv; exact hAll
  | cons nd rest ih =>
    rcases hNodesV with ⟨hNdV, hRestV⟩
    unfold evalDagNodes at hEv
    cases hStep : evalDagNode vEnv nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid =>
      rw [hStep] at hEv
      have hViewIns : ViewInputsAllP P vEnv nd := by
        cases nd with
        | reshape _ _ _ _ b =>
          cases b with
          | true => trivial
          | false => intro _ _ hl; exact hAll _ _ _ hl
        | transpose _ _ _ _ _ | cSlice _ _ _ _ _ | slice4D _ _ _ _ _ _ _ _ _ =>
          intro _ _ hl; exact hAll _ _ _ hl
        | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | matmulJoin _ _ _ _ _ _ =>
          intro _ _ _ _ hl; exact hAll _ _ _ hl
        | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
        | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
        | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ => trivial
      obtain ⟨outT, hMidEq, hOutP⟩ := evalDagNode_out_allP h0 hOfNorm hNdV hStep hViewIns
      dsimp only at hEv
      subst hMidEq
      refine ih hRestV (fun v d t hl => ?_) hEv
      unfold lookupDagVal at hl
      by_cases hEq : nd.outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hl
        rcases hl with ⟨rfl, ht⟩
        exact eq_of_heq ht ▸ hOutP
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl
        exact hAll v d t hl

private theorem initMultiDagEnv_allP {P : UInt16 → Prop} {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hXs : ∀ i : Fin desc.inputs.size, TensorAllP P desc.inputs[i].dims (xs i)) :
    EnvAllP P (initMultiDagEnv desc xs) := by
  intro v d t hl
  unfold initMultiDagEnv at hl
  have hGo : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (∀ i, TensorAllP P (f i).dims (g i)) →
      lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, ⟨(f i).dims, g i⟩)) v = some ⟨d, t⟩ →
      TensorAllP P d t := by
    intro n
    induction n with
    | zero => intro _ _ _ h; cases h
    | succ m ih =>
      intro f g hg h
      rw [List.ofFn_succ] at h
      unfold lookupDagVal at h
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, ht⟩
        exact eq_of_heq ht ▸ hg 0
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
        exact ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hg i.succ) h
  exact hGo (fun i => desc.inputs[i]) xs hXs hl

private theorem dagOutputsUncondNorm_sound
    {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv vEnvOut : DagEnv}
    {normed outIds : List ValueId} {nodes : List DagAneNode}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ v, normed.contains v = true → (lookupShape sEnv v).isSome = true)
    (hSet : EnvSetAllP (fun u => neNorm u = u) normed vEnv)
    (hEv : evalDagNodes vEnv nodes = some vEnvOut)
    (hUncond : dagOutputsUncondNorm normed outIds nodes = true) :
    ∀ outId ∈ outIds, ∀ d t, lookupDagVal vEnvOut outId = some ⟨d, t⟩ →
      TensorAllP (fun u => neNorm u = u) d t := by
  induction nodes generalizing sEnv vEnv normed with
  | nil =>
    cases hEv
    intro outId hMem d t hl
    exact hSet outId (List.all_eq_true.mp hUncond outId hMem) d t hl
  | cons nd rest ih =>
    rcases hNodesV with ⟨hNdV, hRestV⟩
    unfold evalDagNodes at hEv
    cases hStep : evalDagNode vEnv nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid =>
      rw [hStep] at hEv
      have hDomCons : ∀ v, (nd.outId :: normed).contains v = true →
          (lookupShape ((nd.outId, nd.outDims) :: sEnv) v).isSome = true := by
        intro v hIn
        unfold lookupShape
        by_cases hEq : nd.outId = v
        · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_some]
        · have hNe1 : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hEq
          have hNe2 : (v == nd.outId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
          simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
          simp only [List.contains_cons, hNe2, Bool.false_or] at hIn
          exact hDom v hIn
      have hDomKeep : ∀ v, normed.contains v = true →
          (lookupShape ((nd.outId, nd.outDims) :: sEnv) v).isSome = true := by
        intro v hIn
        unfold lookupShape
        by_cases hEq : nd.outId == v
        · simp only [hEq, ↓reduceIte, Option.isSome_some]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          exact hDom v hIn
      have hConsSet : ∀ {outT : Tensor UInt16 nd.outDims},
          TensorAllP (fun u => neNorm u = u) nd.outDims outT →
          EnvSetAllP (fun u => neNorm u = u) (nd.outId :: normed) ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) := by
        intro outT hOutP v hIn d t hl
        unfold lookupDagVal at hl
        by_cases hEq : nd.outId = v
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hl
          rcases hl with ⟨rfl, ht⟩
          exact eq_of_heq ht ▸ hOutP
        · have hNe1 : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hEq
          have hNe2 : (v == nd.outId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
          simp only [hNe1, Bool.false_eq_true, ↓reduceIte] at hl
          simp only [List.contains_cons, hNe2, Bool.false_or] at hIn
          exact hSet v hIn d t hl
      have hKeepSet : ∀ {val : DagVal},
          EnvSetAllP (fun u => neNorm u = u) normed ((nd.outId, val) :: vEnv) := by
        intro val v hIn d t hl
        unfold lookupDagVal at hl
        have hNe : nd.outId ≠ v := fun hEq => by
          subst hEq
          have hs := hDom nd.outId hIn
          rw [hNdV.fresh] at hs; cases hs
        have hEqF : (nd.outId == v) = false := beq_eq_false_iff_ne.mpr hNe
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hl
        exact hSet v hIn d t hl
      cases nd with
      | reshape inId outId inD outD applyNorm =>
        cases applyNorm with
        | true =>
          obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep trivial
          exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
        | false =>
          unfold dagOutputsUncondNorm at hUncond
          by_cases hDEq : inD == outD
          · simp only [hDEq, ↓reduceIte] at hUncond
            by_cases hInN : normed.contains inId
            · simp only [hInN, ↓reduceIte] at hUncond
              obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
                (fun d t hl => hSet inId hInN d t hl)
              exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
            · simp only [hInN, Bool.false_eq_true, ↓reduceIte] at hUncond
              obtain ⟨val, rfl⟩ := evalDagNode_eq_cons hStep
              exact ih hRestV hDomKeep hKeepSet hEv hUncond
          · simp only [hDEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hUncond
            obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
              (fun d t hl => hSet inId hUncond.1 d t hl)
            exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | transpose inId outId inD outD perm =>
        unfold dagOutputsUncondNorm at hUncond
        by_cases hPEq : perm == #[0, 1, 2, 3]
        · simp only [hPEq, ↓reduceIte] at hUncond
          by_cases hInN : normed.contains inId
          · simp only [hInN, ↓reduceIte] at hUncond
            obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
              (fun d t hl => hSet inId hInN d t hl)
            exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond
          · simp only [hInN, Bool.false_eq_true, ↓reduceIte] at hUncond
            obtain ⟨val, rfl⟩ := evalDagNode_eq_cons hStep
            exact ih hRestV hDomKeep hKeepSet hEv hUncond
        · simp only [hPEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hUncond
          obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
            (fun d t hl => hSet inId hUncond.1 d t hl)
          exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | cSlice inId outId inD outD cStart =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun d t hl => hSet inId hUncond.1 d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | cConcat inIds outId inD outD =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun v hv d t hl => hSet v (List.all_eq_true.mp hUncond.1 v hv) d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | slice4D inId outId inD outD c0 h0 w0 cS hS =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun d t hl => hSet inId hUncond.1 d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | hwConcat inIds outId inD outD ax =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun v hv d t hl => hSet v (List.all_eq_true.mp hUncond.1 v hv) d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | matmulJoin inIds outId heads totalM n sliceMs =>
        unfold dagOutputsUncondNorm at hUncond
        simp only [Bool.and_eq_true] at hUncond
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep
          (fun v hv d t hl => hSet v (List.all_eq_true.mp hUncond.1 v hv) d t hl)
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond.2
      | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
      | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
      | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ =>
        obtain ⟨outT, rfl, hOutP⟩ := evalDagNode_out_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hNdV hStep trivial
        exact ih hRestV hDomCons (hConsSet hOutP) hEv hUncond

/-- Sub-environment inclusion for pure DAG value environments. -/
private def SubValEnv (vEnv1 vEnv2 : DagEnv) : Prop :=
  ∀ v dv, lookupDagVal vEnv1 v = some dv → lookupDagVal vEnv2 v = some dv

private theorem lookupDagConcatInputs_subenv {vEnv1 vEnv2 : DagEnv} {hOut wOut : Nat}
    (hSub : SubValEnv vEnv1 vEnv2) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      lookupDagConcatInputs vEnv1 hOut wOut inIds inDims = some ts →
      lookupDagConcatInputs vEnv2 hOut wOut inIds inDims = some ts
  | [], [], _, h => h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, d :: ds, ts, h => by
    unfold lookupDagConcatInputs at h ⊢
    cases hv : lookupDagVal vEnv1 v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rw [hSub v dv hv]
      cases hr : lookupDagConcatInputs vEnv1 hOut wOut vs ds with
      | none => rw [hr] at h; cases h
      | some rest => rw [hr] at h; rw [lookupDagConcatInputs_subenv hSub hr]; exact h

private theorem lookupDagHwConcatInputs_subenv {vEnv1 vEnv2 : DagEnv}
    {axis : Nat} {outDims : TensorDims} (hSub : SubValEnv vEnv1 vEnv2) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {ts : List (Σ d : TensorDims, Tensor UInt16 d)},
      lookupDagHwConcatInputs vEnv1 axis outDims inIds inDims = some ts →
      lookupDagHwConcatInputs vEnv2 axis outDims inIds inDims = some ts
  | [], [], _, h => h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, d :: ds, ts, h => by
    unfold lookupDagHwConcatInputs at h ⊢
    cases hv : lookupDagVal vEnv1 v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rw [hSub v dv hv]
      cases hr : lookupDagHwConcatInputs vEnv1 axis outDims vs ds with
      | none => rw [hr] at h; cases h
      | some rest => rw [hr] at h; rw [lookupDagHwConcatInputs_subenv hSub hr]; exact h

private theorem lookupDagMatmulJoinInputs_subenv {vEnv1 vEnv2 : DagEnv} {heads n : Nat}
    (hSub : SubValEnv vEnv1 vEnv2) :
    ∀ {inIds : List ValueId} {sliceMs : List Nat}
      {ts : List (Σ mi : Nat, Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      lookupDagMatmulJoinInputs vEnv1 heads n inIds sliceMs = some ts →
      lookupDagMatmulJoinInputs vEnv2 heads n inIds sliceMs = some ts
  | [], [], _, h => h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, mi :: ms, ts, h => by
    unfold lookupDagMatmulJoinInputs at h ⊢
    cases hv : lookupDagVal vEnv1 v with
    | none => rw [hv] at h; cases h
    | some dv =>
      rw [hv] at h; rw [hSub v dv hv]
      cases hr : lookupDagMatmulJoinInputs vEnv1 heads n vs ms with
      | none => rw [hr] at h; cases h
      | some rest => rw [hr] at h; rw [lookupDagMatmulJoinInputs_subenv hSub hr]; exact h

private theorem evalDagNode_subenv {vEnv1 vEnv2 vEnv1' : DagEnv} {nd : DagAneNode}
    (hSub : SubValEnv vEnv1 vEnv2)
    (hEv : evalDagNode vEnv1 nd = some vEnv1') :
    ∃ val : DagVal,
      vEnv1' = (nd.outId, val) :: vEnv1 ∧
      evalDagNode vEnv2 nd = some ((nd.outId, val) :: vEnv2) := by
  cases nd with
  | unary inId outId dims op =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | binary xId zId outId xDims zDims outDims op rev =>
    simp only [evalDagNode] at hEv ⊢
    cases hx : lookupDagVal vEnv1 xId with
    | none => rw [hx] at hEv; cases hEv
    | some dvx =>
      cases hz : lookupDagVal vEnv1 zId with
      | none => rw [hx, hz] at hEv; cases hEv
      | some dvz =>
        rw [hx, hz] at hEv; rw [hSub xId dvx hx, hSub zId dvz hz]; dsimp only at hEv ⊢
        split at hEv
        · rename_i h1
          split at hEv
          · rename_i h2; cases hEv
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
            exact ⟨_, rfl, rfl⟩
          · cases hEv
        · cases hEv
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      cases heff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
      | none => rw [hv, heff] at hEv; cases hEv
      | some effB =>
        rw [hv, heff] at hEv; dsimp only at hEv
        split at hEv
        · rename_i hd; cases hEv
          refine ⟨_, rfl, ?_⟩
          rw [hSub inId dv hv]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hd)]
          rfl
        · cases hEv
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; rw [dite_eq_left_of_eq_true (eq_true hd)]
        cases hq : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act (hd ▸ dv.2) with
        | none => rw [hq] at hEv; cases hEv
        | some outT => rw [hq] at hEv; cases hEv; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | cSlice inId outId inDims outDims cStart =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | cConcat inIds outId inDims outDims =>
    simp only [evalDagNode] at hEv ⊢
    cases hl : lookupDagConcatInputs vEnv1 outDims.h outDims.w inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts => rw [hl] at hEv; cases hEv; rw [lookupDagConcatInputs_subenv hSub hl]; exact ⟨_, rfl, rfl⟩
  | peReduce inId outId inDims outDims rc rh kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | neChannelReduce inId outId inDims outDims kind =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | reshape inId outId inDims outDims applyNorm =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | transpose inId outId inDims outDims perm =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hd; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hd)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | matmulTr inId outId heads rows cols =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    simp only [evalDagNode] at hEv ⊢
    cases ha : lookupDagVal vEnv1 aId with
    | none => rw [ha] at hEv; cases hEv
    | some dva =>
      cases hb : lookupDagVal vEnv1 bId with
      | none => rw [ha, hb] at hEv; cases hEv
      | some dvb =>
        rw [ha, hb] at hEv; rw [hSub aId dva ha, hSub bId dvb hb]; dsimp only at hEv ⊢
        split at hEv
        · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
        · cases hEv
  | matmulJoin inIds outId heads totalM n sliceMs =>
    simp only [evalDagNode] at hEv ⊢
    cases hl : lookupDagMatmulJoinInputs vEnv1 heads n inIds sliceMs with
    | none => rw [hl] at hEv; cases hEv
    | some ts =>
      rw [hl] at hEv; rw [lookupDagMatmulJoinInputs_subenv hSub hl]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | constAnchor inId outId inDims =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    simp only [evalDagNode] at hEv ⊢
    cases hv : lookupDagVal vEnv1 inId with
    | none => rw [hv] at hEv; cases hEv
    | some dv =>
      rw [hv] at hEv; rw [hSub inId dv hv]; dsimp only at hEv ⊢
      split at hEv
      · rename_i hc; cases hEv; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl, rfl⟩
      · cases hEv
  | hwConcat inIds outId inDims outDims axis =>
    simp only [evalDagNode] at hEv ⊢
    cases hl : lookupDagHwConcatInputs vEnv1 axis outDims inIds inDims with
    | none => rw [hl] at hEv; cases hEv
    | some ts => rw [hl] at hEv; cases hEv; rw [lookupDagHwConcatInputs_subenv hSub hl]; exact ⟨_, rfl, rfl⟩

private theorem evalDagNodes_subenv {vEnv1 vEnv2 vEnv1' : DagEnv} {dNodes : List DagAneNode}
    (hSub : SubValEnv vEnv1 vEnv2)
    (hEv : evalDagNodes vEnv1 dNodes = some vEnv1') :
    ∃ vEnv2', evalDagNodes vEnv2 dNodes = some vEnv2' ∧ SubValEnv vEnv1' vEnv2' := by
  induction dNodes generalizing vEnv1 vEnv2 with
  | nil => cases hEv; exact ⟨vEnv2, rfl, hSub⟩
  | cons nd rest ih =>
    unfold evalDagNodes at hEv ⊢
    cases hStep : evalDagNode vEnv1 nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid1 =>
      rw [hStep] at hEv
      obtain ⟨val, rfl, hStep2⟩ := evalDagNode_subenv hSub hStep
      rw [hStep2]
      have hSub' : SubValEnv ((nd.outId, val) :: vEnv1) ((nd.outId, val) :: vEnv2) := by
        intro v dv hl
        unfold lookupDagVal at hl ⊢
        by_cases hEq : nd.outId == v
        · simp only [hEq, ↓reduceIte] at hl ⊢; exact hl
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact hSub v dv hl
      exact ih hSub' hEv

private theorem evalDagNodes_append_vc {vEnv vMid : DagEnv} {l1 l2 : List DagAneNode}
    (h1 : evalDagNodes vEnv l1 = some vMid) :
    evalDagNodes vEnv (l1 ++ l2) = evalDagNodes vMid l2 := by
  induction l1 generalizing vEnv with
  | nil => cases h1; rfl
  | cons nd rest ih =>
    unfold evalDagNodes at h1
    cases hStep : evalDagNode vEnv nd with
    | none => rw [hStep] at h1; cases h1
    | some vNext =>
      rw [hStep] at h1
      change (match evalDagNode vEnv nd with | none => none | some env' => evalDagNodes env' (rest ++ l2)) = _
      rw [hStep]
      exact ih h1

private theorem dagNodesValid_append_split
    {sEnv0 sEnvFinal : List (ValueId × TensorDims)} {l1 l2 : List DagAneNode}
    (h : DagNodesValid sEnv0 (l1 ++ l2) sEnvFinal) :
    ∃ sEnvMid, DagNodesValid sEnv0 l1 sEnvMid ∧ DagNodesValid sEnvMid l2 sEnvFinal := by
  induction l1 generalizing sEnv0 with
  | nil => exact ⟨sEnv0, rfl, h⟩
  | cons nd rest ih =>
    rcases h with ⟨hNd, hRest⟩
    obtain ⟨sEnvMid, h1, h2⟩ := ih hRest
    exact ⟨sEnvMid, ⟨hNd, h1⟩, h2⟩

private theorem dagNodesValid_preserves_shape
    {sEnv0 sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode}
    (hV : DagNodesValid sEnv0 nodes sEnvOut)
    {v : ValueId} {d : TensorDims} (hl : lookupShape sEnv0 v = some d) :
    lookupShape sEnvOut v = some d := by
  induction nodes generalizing sEnv0 with
  | nil => subst hV; exact hl
  | cons nd rest ih =>
    rcases hV with ⟨hNd, hRest⟩
    have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hNd.fresh] at hl; cases hl
    refine ih hRest ?_
    unfold lookupShape
    simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hl]

private theorem dagNodesValid_lookup_at
    {sEnv0 sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode}
    (hV : DagNodesValid sEnv0 nodes sEnvOut)
    {k : Nat} (hk : k < nodes.length) :
    lookupShape sEnvOut nodes[k].outId = some nodes[k].outDims := by
  induction nodes generalizing sEnv0 k with
  | nil => cases hk
  | cons nd rest ih =>
    rcases hV with ⟨_, hRest⟩
    cases k with
    | zero =>
      exact dagNodesValid_preserves_shape hRest (by simp [lookupShape])
    | succ k' =>
      exact ih hRest (Nat.lt_of_succ_lt_succ hk)

private theorem evalDagNodes_preserves_lookup_vc
    {sEnv0 sEnvOut : List (ValueId × TensorDims)} {vEnv0 vEnvOut : DagEnv} {nodes : List DagAneNode}
    (hV : DagNodesValid sEnv0 nodes sEnvOut)
    (hEv : evalDagNodes vEnv0 nodes = some vEnvOut)
    {v : ValueId} {d : TensorDims} (hl : lookupShape sEnv0 v = some d) :
    lookupDagVal vEnvOut v = lookupDagVal vEnv0 v := by
  induction nodes generalizing sEnv0 vEnv0 with
  | nil => cases hEv; rfl
  | cons nd rest ih =>
    rcases hV with ⟨hNd, hRest⟩
    unfold evalDagNodes at hEv
    cases hStep : evalDagNode vEnv0 nd with
    | none => rw [hStep] at hEv; cases hEv
    | some vMid =>
      rw [hStep] at hEv; dsimp only at hEv
      obtain ⟨val, hMidEq⟩ := evalDagNode_eq_cons hStep
      subst hMidEq
      have hNe : nd.outId ≠ v := fun hEq => by subst hEq; rw [hNd.fresh] at hl; cases hl
      have hl' : lookupShape ((nd.outId, nd.outDims) :: sEnv0) v = some d := by
        unfold lookupShape
        simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hl]
      rw [ih hRest hEv hl']
      rw [lookupDagVal]
      simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte]

private theorem extractDagInputs_getElem
    {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput}
    (h : extractDagInputs raw = some inps) :
    ∃ hLen : inps.length = raw.length,
      ∀ (j : Nat) (hj : j < raw.length),
        (inps[j]'(hLen.symm ▸ hj)).id = raw[j].1 ∧
        parseDims4D? raw[j].2.2.shape = some (inps[j]'(hLen.symm ▸ hj)).dims := by
  induction raw generalizing inps with
  | nil =>
    cases h; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons hd tl ih =>
    rcases hd with ⟨id, nm, ty⟩
    unfold extractDagInputs at h
    split at h
    · cases h
    · cases hp : parseDims4D? ty.shape with
      | none => rw [hp] at h; cases h
      | some d =>
        cases hr : extractDagInputs tl with
        | none => rw [hp, hr] at h; cases h
        | some rest =>
          rw [hp, hr] at h; dsimp only at h
          split at h
          · cases h
          · cases h
            obtain ⟨hLen, hAll⟩ := ih hr
            refine ⟨by simp [hLen], fun j hj => ?_⟩
            cases j with
            | zero => exact ⟨rfl, hp⟩
            | succ j' => exact hAll j' (Nat.lt_of_succ_lt_succ hj)

private theorem tensorDims_beq_eq {a b : TensorDims} (h : (a == b) = true) : a = b := by
  cases a with | mk c1 h1 w1 =>
  cases b with | mk c2 h2 w2 =>
  by_cases hc : c1 = c2 <;> by_cases hh : h1 = h2 <;> by_cases hw : w1 = w2 <;>
    simp_all [BEq.beq, instBEqTensorDims.beq]

private theorem opt_ite_some {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c then a else none) = some x) : c = true ∧ a = some x := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

private theorem opt_ite_none {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c then none else a) = some x) : c = false ∧ a = some x := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem extractDagHwConcatNode_out_props
    {env env' : List (ValueId × TensorDims)} {inputs : Array ValueId}
    {outId : ValueId} {outDims : TensorDims} {desc : DmaViewSpec} {dNd : DagAneNode}
    (h : extractDagHwConcatNode env inputs outId outDims desc = some (dNd, env')) :
    dNd.outId = outId ∧ dNd.outDims = outDims ∧ env' = (outId, outDims) :: env := by
  unfold extractDagHwConcatNode at h
  dsimp only at h
  cases hL : lookupShapeList env inputs.toList with
  | none => rw [hL] at h; cases h
  | some inDims =>
    rw [hL] at h; dsimp only at h
    obtain ⟨_, hSome⟩ := opt_ite_some h
    cases hSome; exact ⟨rfl, rfl, rfl⟩

private theorem extractDagSliceNode_out_props
    {env env' : List (ValueId × TensorDims)} {inputs : Array ValueId}
    {outId : ValueId} {outDims : TensorDims} {desc : DmaViewSpec} {dNd : DagAneNode}
    (h : extractDagSliceNode env inputs outId outDims desc = some (dNd, env')) :
    dNd.outId = outId ∧ dNd.outDims = outDims ∧ env' = (outId, outDims) :: env := by
  unfold extractDagSliceNode at h
  generalize inputs.toList = ins at h
  rcases ins with _ | ⟨inId, _ | _⟩
  · cases h
  · dsimp only at h
    cases hL : lookupShape env inId with
    | none => rw [hL] at h; cases h
    | some inDims =>
      rw [hL] at h; dsimp only at h
      obtain ⟨_, h1⟩ := opt_ite_some h
      obtain ⟨_, h2⟩ := opt_ite_some h1
      cases hb : (desc.srcBaseOff % surfPlane inDims / surfRow inDims == 0 &&
          desc.srcBaseOff % surfPlane inDims % surfRow inDims / 2 == 0 &&
          outDims.h == inDims.h && outDims.w == inDims.w &&
          (if outDims.c == 1 then 1 else desc.srcStrides.getD 1 0 / surfPlane inDims) == 1 &&
          (if outDims.h == 1 then 1 else desc.srcStrides.getD 2 0 / surfRow inDims) == 1) with
      | true => simp only [hb, ↓reduceIte] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
      | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
  · cases h

private theorem extractDagDmaViewNode_out_props
    {env env' : List (ValueId × TensorDims)} {inputs : Array ValueId}
    {outId : ValueId} {outDims : TensorDims} {desc : DmaViewSpec} {lbl : String} {dNd : DagAneNode}
    (h : extractDagDmaViewNode env inputs outId outDims desc lbl = some (dNd, env')) :
    dNd.outId = outId ∧ dNd.outDims = outDims ∧ env' = (outId, outDims) :: env := by
  unfold extractDagDmaViewNode at h
  by_cases h1 : lbl = "concat"
  · subst h1; dsimp only at h
    cases hc1 : (desc.concatAxis? == some 1 && decide (inputs.size ≥ 2) && !desc.transposeCW && desc.batchN == 1) with
    | true =>
      simp only [hc1, ↓reduceIte] at h
      cases hL : lookupShapeList env inputs.toList with
      | none => rw [hL] at h; cases h
      | some inDims =>
        rw [hL] at h; dsimp only at h
        obtain ⟨_, hS⟩ := opt_ite_some h
        cases hS; exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, hS⟩ := opt_ite_some h
      exact extractDagHwConcatNode_out_props hS
  · by_cases h2 : lbl = "const_cat"
    · subst h2; dsimp only at h
      obtain ⟨_, hS⟩ := opt_ite_some h
      exact extractDagHwConcatNode_out_props hS
    · by_cases h3 : lbl = "matmul_join"
      · subst h3; dsimp only at h
        obtain ⟨hmj, hS1⟩ := opt_ite_some h
        cases hL : lookupShapeList env inputs.toList with
        | none => rw [hL] at hS1; cases hS1
        | some inDims =>
          rw [hL] at hS1; dsimp only at hS1
          obtain ⟨hc, hS2⟩ := opt_ite_some hS1
          cases hS2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmj hc
          have hMul : desc.batchN * (outDims.c / desc.batchN) = outDims.c :=
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.1.1.1.1.1.1)
          have hDimsEq : ({ c := desc.batchN * (outDims.c / desc.batchN), h := 1, w := outDims.w } : TensorDims) = outDims := by
            cases outDims; simp only [TensorDims.mk.injEq] at hmj hMul ⊢
            exact ⟨hMul, hmj.2.symm, trivial⟩
          exact ⟨rfl, hDimsEq, rfl⟩
      · by_cases h4 : lbl = "slice"
        · subst h4; dsimp only at h
          obtain ⟨_, hS⟩ := opt_ite_some h
          exact extractDagSliceNode_out_props hS
        · by_cases h5 : lbl = "reshape" ∨ lbl = "matmul_pack"
          · rcases h5 with rfl | rfl <;> (
              dsimp only at h
              obtain ⟨_, hS1⟩ := opt_ite_some h
              generalize inputs.toList = ins at hS1
              rcases ins with _ | ⟨inId, _ | _⟩
              · cases hS1
              · dsimp only at hS1
                cases hL : lookupShape env inId with
                | none => rw [hL] at hS1; cases hS1
                | some inDims =>
                  rw [hL] at hS1; dsimp only at hS1
                  obtain ⟨_, hS2⟩ := opt_ite_some hS1
                  cases hP : planReshape { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
                      { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } with
                  | error _ => rw [hP] at hS2; cases hS2
                  | ok vp =>
                    rw [hP] at hS2; dsimp only at hS2
                    obtain ⟨_, hS3⟩ := opt_ite_some hS2
                    cases hS3; exact ⟨rfl, rfl, rfl⟩
              · cases hS1)
          · by_cases h6 : lbl = "transpose"
            · subst h6; dsimp only at h
              obtain ⟨_, hS1⟩ := opt_ite_some h
              generalize inputs.toList = ins at hS1
              rcases ins with _ | ⟨inId, _ | _⟩
              · cases hS1
              · dsimp only at hS1
                cases hL : lookupShape env inId with
                | none => rw [hL] at hS1; cases hS1
                | some inDims =>
                  rw [hL] at hS1; dsimp only at hS1
                  obtain ⟨_, hS2⟩ := opt_ite_some hS1
                  cases hM : matchTransposePerm? inDims outDims desc with
                  | none => rw [hM] at hS2; cases hS2
                  | some perm => rw [hM] at hS2; cases hS2; exact ⟨rfl, rfl, rfl⟩
              · cases hS1
            · by_cases h7 : lbl = "matmul_trA" ∨ lbl = "matmul_trB"
              · rcases h7 with rfl | rfl <;> (
                  dsimp only at h
                  obtain ⟨hmt, hS1⟩ := opt_ite_some h
                  generalize inputs.toList = ins at hS1
                  rcases ins with _ | ⟨inId, _ | _⟩
                  · cases hS1
                  · dsimp only at hS1
                    cases hL : lookupShape env inId with
                    | none => rw [hL] at hS1; cases hS1
                    | some inDims =>
                      rw [hL] at hS1; dsimp only at hS1
                      obtain ⟨hc, hS2⟩ := opt_ite_some hS1
                      cases hP : Vane.Matmul.planMatmulScratchTranspose desc.batchN outDims.w inDims.w with
                      | error _ => rw [hP] at hS2; cases hS2
                      | ok p =>
                        rw [hP] at hS2; dsimp only at hS2
                        obtain ⟨_, hS3⟩ := opt_ite_some hS2
                        cases hS3
                        simp only [Bool.and_eq_true, beq_iff_eq] at hmt hc
                        have hDimsEq : ({ c := desc.batchN * inDims.w, h := 1, w := outDims.w } : TensorDims) = outDims := by
                          cases outDims; simp only [TensorDims.mk.injEq] at hmt hc ⊢
                          exact ⟨hc.1.1.2.symm, hmt.1.2.symm, trivial⟩
                        exact ⟨rfl, hDimsEq, rfl⟩
                  · cases hS1)
              · by_cases h8 : lbl = "const_anchor"
                · subst h8; dsimp only at h
                  obtain ⟨hca, hS1⟩ := opt_ite_some h
                  generalize inputs.toList = ins at hS1
                  rcases ins with _ | ⟨inId, _ | _⟩
                  · cases hS1
                  · dsimp only at hS1
                    cases hL : lookupShape env inId with
                    | none => rw [hL] at hS1; cases hS1
                    | some inDims =>
                      rw [hL] at hS1; dsimp only at hS1
                      obtain ⟨_, hS2⟩ := opt_ite_some hS1
                      cases hS2
                      simp only [Bool.and_eq_true] at hca
                      exact ⟨rfl, (tensorDims_beq_eq hca.2).symm, rfl⟩
                  · cases hS1
                · split at h
                  · exact absurd rfl h1
                  · exact absurd rfl h2
                  · exact absurd rfl h3
                  · exact absurd rfl h4
                  · exact absurd (Or.inl rfl) h5
                  · exact absurd (Or.inr rfl) h5
                  · exact absurd rfl h6
                  · exact absurd (Or.inl rfl) h7
                  · exact absurd (Or.inr rfl) h7
                  · exact absurd rfl h8
                  · cases h

private theorem extractDagNode_out_props
    {sEnv sEnv' : List (ValueId × TensorDims)} {irNd : IRNode AneOp} {dNd : DagAneNode}
    (h : extractDagNode sEnv irNd = some (dNd, sEnv')) :
    ∃ outId outTy outDims,
      irNd.outputs.toList = [(outId, outTy)] ∧
      parseDims4D? outTy.shape = some outDims ∧
      dNd.outId = outId ∧
      dNd.outDims = outDims ∧
      sEnv' = (outId, outDims) :: sEnv := by
  unfold extractDagNode at h
  generalize hOuts : irNd.outputs.toList = outs at h
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩
  · cases h
  · dsimp only at h
    obtain ⟨_, h1⟩ := opt_ite_none h
    obtain ⟨_, h2⟩ := opt_ite_none h1
    cases hp : parseDims4D? outTy.shape with
    | none => rw [hp] at h2; cases h2
    | some outDims =>
      rw [hp] at h2; dsimp only at h2
      refine ⟨outId, outTy, outDims, rfl, hp, ?_⟩
      cases hOp : irNd.op with
      | pe peOp _ =>
        rw [hOp] at h2
        cases peOp with
        | unary uop =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := opt_ite_none h2
              cases uop with
              | abs | square => cases h3; exact ⟨rfl, rfl, rfl⟩
              | chain _ _ _ => obtain ⟨_, h4⟩ := opt_ite_some h3; cases h4; exact ⟨rfl, rfl, rfl⟩
              | binary _ => cases h3
          · cases h2
        | binary bop rev =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩
          · cases h2
          · cases h2
          · dsimp only at h2
            cases hLx : lookupShape sEnv xId with
            | none => rw [hLx] at h2; cases h2
            | some xDims =>
              cases hLz : lookupShape sEnv zId with
              | none => rw [hLx, hLz] at h2; cases h2
              | some zDims =>
                rw [hLx, hLz] at h2; dsimp only at h2
                obtain ⟨_, h3⟩ := opt_ite_some h2
                cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | pool op kh kw sh sw pad excl =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              cases hGh : Vane.Pool.poolAxisGeom inDims.h kh sh pad true with
              | error _ => rw [hGh] at h2; cases h2
              | ok gh =>
                cases hGw : Vane.Pool.poolAxisGeom inDims.w kw sw pad false with
                | error _ => rw [hGh, hGw] at h2; cases h2
                | ok gw =>
                  rw [hGh, hGw] at h2; dsimp only at h2
                  obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | reduce op axes eps =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := opt_ite_some h2
              cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
      | neAct actOp _ _ =>
        rw [hOp] at h2
        cases actOp with
        | act spec =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := opt_ite_none h2
              cases hA : extractNeActOp? spec with
              | none => rw [hA] at h3; cases h3
              | some op => rw [hA] at h3; cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | nePool op kh kw sh sw pad excl =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              cases hGh : Vane.Pool.poolAxisGeom inDims.h kh sh pad true with
              | error _ => rw [hGh] at h2; cases h2
              | ok gh =>
                cases hGw : Vane.Pool.poolAxisGeom inDims.w kw sw pad false with
                | error _ => rw [hGh, hGw] at h2; cases h2
                | ok gw =>
                  rw [hGh, hGw] at h2; dsimp only at h2
                  obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | channelReduce op =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              cases op with
              | max | min | sum =>
                dsimp only at h2
                obtain ⟨_, h3⟩ := opt_ite_some h2
                cases h3; exact ⟨rfl, rfl, rfl⟩
              | mean =>
                dsimp only at h2
                split at h2
                · obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
                · cases h2
              | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare =>
                cases h2
          · cases h2
      | neConv kh kw sh sw pad mode cin cout wSrc bias? act _ _ _ hx vy edgePad =>
        rw [hOp] at h2
        cases wSrc with
        | fp16 wBytes =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              cases hM : mode.toConv3x3Mode? with
              | none => rw [hL, hM] at h2; cases h2
              | some cMode =>
                cases hA : extractConvAct? act with
                | none => rw [hL, hM, hA] at h2; cases h2
                | some actDesc =>
                  rw [hL, hM, hA] at h2; dsimp only at h2
                  obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | quant q =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              cases hA : extractConvAct? act with
              | none => rw [hL, hA] at h2; cases h2
              | some actDesc =>
                rw [hL, hA] at h2; dsimp only at h2
                obtain ⟨_, h3⟩ := opt_ite_some h2
                obtain ⟨_, h4⟩ := opt_ite_some h3
                cases hQ : extractQuantConvWeights? q cout cin (kh * kw) with
                | none => rw [hQ] at h4; cases h4
                | some qWeights =>
                  rw [hQ] at h4; dsimp only at h4
                  obtain ⟨_, h5⟩ := opt_ite_some h4
                  cases h5; exact ⟨rfl, rfl, rfl⟩
          · cases h2
      | neMatmul heads m k n trA trB scaleBits m0 totalM =>
        rw [hOp] at h2; dsimp only at h2
        generalize irNd.inputs.toList = ins at h2
        rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩
        · cases h2
        · cases h2
        · dsimp only at h2
          cases hLa : lookupShape sEnv aId with
          | none => rw [hLa] at h2; cases h2
          | some aDims =>
            cases hLb : lookupShape sEnv bId with
            | none => rw [hLa, hLb] at h2; cases h2
            | some bDims =>
              rw [hLa, hLb] at h2; dsimp only at h2
              obtain ⟨hc, h3⟩ := opt_ite_some h2
              cases h3
              simp only [Bool.and_eq_true] at hc
              exact ⟨rfl, (tensorDims_beq_eq hc.2).symm, rfl⟩
        · cases h2
      | dmaView desc lbl =>
        rw [hOp] at h2; dsimp only at h2
        exact extractDagDmaViewNode_out_props h2
  · cases h

private theorem extractDagNodes_getElem
    {sEnv sEnvOut : List (ValueId × TensorDims)} {raw : List (IRNode AneOp)} {dNodes : List DagAneNode}
    (h : extractDagNodes sEnv raw = some (dNodes, sEnvOut)) :
    ∃ hLen : dNodes.length = raw.length,
      ∀ (ni : Nat) (hni : ni < raw.length),
        ∃ outId outTy outDims,
          raw[ni].outputs.toList = [(outId, outTy)] ∧
          parseDims4D? outTy.shape = some outDims ∧
          (dNodes[ni]'(hLen.symm ▸ hni)).outId = outId ∧
          (dNodes[ni]'(hLen.symm ▸ hni)).outDims = outDims := by
  induction raw generalizing sEnv dNodes with
  | nil =>
    cases h; exact ⟨rfl, fun ni hni => absurd hni (Nat.not_lt_zero _)⟩
  | cons irNd rest ih =>
    unfold extractDagNodes at h
    cases h1 : extractDagNode sEnv irNd with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      rcases p1 with ⟨dNd, sEnv1⟩
      cases h2 : extractDagNodes sEnv1 rest with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; dsimp only at h
        rcases p2 with ⟨dRest, sEnv2⟩
        cases h
        obtain ⟨outId, outTy, outDims, hOuts, hP, hId, hD, _⟩ := extractDagNode_out_props h1
        obtain ⟨hLen, hAll⟩ := ih h2
        refine ⟨by simp [hLen], fun ni hni => ?_⟩
        cases ni with
        | zero => exact ⟨outId, outTy, outDims, hOuts, hP, hId, hD⟩
        | succ ni' => exact hAll ni' (Nat.lt_of_succ_lt_succ hni)

private theorem extractDagOutputs_getElem
    {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput}
    (h : extractDagOutputs env0 envFinal raw = some outs) :
    ∃ hLen : outs.length = raw.length,
      ∀ (oi : Nat) (hoi : oi < raw.length),
        (outs[oi]'(hLen.symm ▸ hoi)).id = raw[oi] := by
  induction raw generalizing outs with
  | nil =>
    cases h; exact ⟨rfl, fun oi hoi => absurd hoi (Nat.not_lt_zero _)⟩
  | cons vid rest ih =>
    unfold extractDagOutputs at h
    split at h
    · cases h
    · cases hl : lookupShape envFinal vid with
      | none => rw [hl] at h; cases h
      | some d =>
        cases hr : extractDagOutputs env0 envFinal rest with
        | none => rw [hl, hr] at h; cases h
        | some restOuts =>
          rw [hl, hr] at h; cases h
          obtain ⟨hLen, hAll⟩ := ih hr
          refine ⟨by simp [hLen], fun oi hoi => ?_⟩
          cases oi with
          | zero => rfl
          | succ oi' => exact hAll oi' (Nat.lt_of_succ_lt_succ hoi)

-- ============================================================================
-- 5. Per-Stage Concurrent Bridge & Multi-Stage Induction
-- ============================================================================

private theorem extractMultiDagAne_components
    {prog : AneProgram} {desc : MultiDagAneDesc}
    (h : extractMultiDagAne? prog = some desc) :
    ∃ (inps : List DagAneInput) (dNodes : List DagAneNode) (envFinal : List (ValueId × TensorDims))
      (outs : List DagAneOutput),
      extractDagInputs prog.graph.inputs.toList = some inps ∧
      extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList = some (dNodes, envFinal) ∧
      extractDagOutputs (dagInputShapeEnv inps) envFinal prog.graph.outputs.toList = some outs ∧
      desc.inputs = inps.toArray ∧
      desc.nodes = dNodes.toArray ∧
      desc.outputs = outs.toArray := by
  unfold extractMultiDagAne? at h
  split at h
  · cases h
  · cases hi : extractDagInputs prog.graph.inputs.toList with
    | none => rw [hi] at h; cases h
    | some inps =>
      rw [hi] at h; dsimp only at h
      cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
      | none => rw [hn] at h; cases h
      | some p =>
        rw [hn] at h; dsimp only at h
        rcases p with ⟨dNodes, envFinal⟩
        cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal prog.graph.outputs.toList with
        | none => rw [ho] at h; cases h
        | some outs =>
          rw [ho] at h; cases h
          exact ⟨inps, dNodes, envFinal, outs, rfl, hn, ho, rfl, rfl, rfl⟩

private theorem stage_outputs_dims_match
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc stDesc : MultiDagAneDesc}
    {i : Nat} (hi : i < part.stages.size)
    (hFull : extractMultiDagAne? prog = some fullDesc)
    (hStage : ValidStageFacts prog part fullDesc.nodes i hi)
    (hStExt : extractMultiDagAne? part.stages[i].slicedProgram = some stDesc) :
    ∃ hOutSz : part.stages[i].outputs.size = stDesc.outputs.size,
      ∀ (oi : Nat) (hoi : oi < stDesc.outputs.size),
        stDesc.outputs[oi].id = (part.stages[i].outputs[oi]'(hOutSz.symm ▸ hoi)).vid ∧
        shape4DToDims (part.stages[i].outputs[oi]'(hOutSz.symm ▸ hoi)).shape = stDesc.outputs[oi].dims := by
  let st := part.stages[i]
  obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ := extractMultiDagAne_components hFull
  obtain ⟨stInps, stDNodes, stEnvF, stOuts, _, hStNds, hStOuts, _, hStNdsArr, hStOutsArr⟩ :=
    extractMultiDagAne_components hStExt
  obtain ⟨hFullLen, hFullAt⟩ := extractDagNodes_getElem hFullNds
  obtain ⟨hStOutLen, hStOutAt⟩ := extractDagOutputs_getElem hStOuts
  have hStOutSz : st.outputs.size = stDesc.outputs.size := by
    have h1 : stDesc.outputs.size = st.slicedProgram.graph.outputs.size := by
      rw [hStOutsArr, List.size_toArray, hStOutLen, Array.length_toList]
    have h2 : st.slicedProgram.graph.outputs.size = st.outputs.size := by
      rw [hStage.outVidsEq, Array.size_map]
    omega
  refine ⟨hStOutSz, fun oi hoi => ?_⟩
  have hoiS : oi < st.outputs.size := hStOutSz.symm ▸ hoi
  have hoiRaw : oi < st.slicedProgram.graph.outputs.toList.length := by
    rw [Array.length_toList, hStage.outVidsEq, Array.size_map]; exact hoiS
  have hIdEq : stDesc.outputs[oi].id = st.outputs[oi].vid := by
    have hA := hStOutAt oi hoiRaw
    have hB : stDesc.outputs[oi] = stOuts[oi]'(by rw [hStOutLen]; exact hoiRaw) := by
      simp only [hStOutsArr, List.getElem_toArray]
    rw [hB, hA]
    simp only [Array.getElem_toList, hStage.outVidsEq, Array.getElem_map]
    rfl
  refine ⟨hIdEq, ?_⟩
  have hFind := validateStageOutputsAux_elim hStage.outsOk oi hoiS
  obtain ⟨ni, hNiLt, hLoLe, hNiHi, oty, hMemOty, hShape4D⟩ := findNodeOutputShape_elim hFind
  have hNiRaw : ni < prog.graph.nodes.toList.length := by simpa using hNiLt
  obtain ⟨outId, outTy, outDims, hNdOuts, hParse, hFullId, hFullDims⟩ := hFullAt ni hNiRaw
  rw [Array.getElem_toList] at hNdOuts
  rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
  rcases hMemOty with ⟨hVidEq, hTyEq⟩
  subst hTyEq
  have hShEq : shape4DToDims st.outputs[oi].shape = outDims :=
    shape4DToDims_eq_of_parseDims4D hShape4D hParse
  obtain ⟨stDesc', hStExt', hNodesSlice⟩ := hStage.stDesc
  rw [hStExt] at hStExt'; cases hStExt'
  have hFullNodesSz : fullDesc.nodes.size = prog.graph.nodes.size := by
    rw [hFullNdsArr, List.size_toArray, hFullLen, Array.length_toList]
  have hStStartEq : st.startIdx = part.stages[i].startIdx := rfl
  have hStEndEq : st.endIdx = part.stages[i].endIdx := rfl
  have hK : ni - st.startIdx < stDesc.nodes.size := by
    rw [hNodesSlice, Array.size_extract, Nat.min_eq_left (hFullNodesSz.symm ▸ hStage.endLeNodes)]
    omega
  have hNodeAtK : stDesc.nodes[ni - st.startIdx]'hK = fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) := by
    have hGet : (fullDesc.nodes.extract st.startIdx st.endIdx)[ni - st.startIdx]'(by
        rw [Array.size_extract, Nat.min_eq_left (hFullNodesSz.symm ▸ hStage.endLeNodes)]; omega) =
        fullDesc.nodes[st.startIdx + (ni - st.startIdx)]'(by omega) := Array.getElem_extract ..
    simp only [hNodesSlice]
    rw [hGet]
    congr 1; omega
  have hFullNdEq : fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) = fullDNodes[ni]'(by rw [hFullLen]; exact hNiRaw) := by
    simp only [hFullNdsArr, List.getElem_toArray]
  have hValidSt := extractMultiDagAne_valid hStExt
  rcases hValidSt with ⟨_, _, _, _, _, _, stEnvF', hStNodesV, hStOutProps⟩
  have hKLen : ni - st.startIdx < stDesc.nodes.toList.length := by simpa using hK
  have hLu1 := dagNodesValid_lookup_at hStNodesV hKLen
  simp only [Array.getElem_toList] at hLu1
  rw [hNodeAtK, hFullNdEq, hFullId, hFullDims] at hLu1
  have hLu2 := (hStOutProps stDesc.outputs[oi] (Array.getElem_mem_toList hoi)).2
  rw [hIdEq, hVidEq] at hLu2
  rw [hLu1] at hLu2
  cases hLu2
  exact hShEq

private theorem stage_concurrent_sound
    {st : CompiledStage} {stDesc : MultiDagAneDesc}
    (hHwx : validateStageHwx st = .ok ())
    (hStExt : extractMultiDagAne? st.slicedProgram = some stDesc) :
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      validateHwx st.compiled.hwx = .ok st.compiled.info ∧
      verifyHwxTasksWithFootprints st.compiled.hwx st.compiled.info true = .ok (summary, fps) ∧
      ScratchDepDistFresh fps ∧
      ∀ (xs : stDesc.Inputs),
        (st.aneProgram.stripAxis = 3 →
          ∀ (ii : Fin stDesc.inputs.size) (ch : Fin stDesc.inputs[ii].dims.c)
            (r : Fin stDesc.inputs[ii].dims.h) (col : Fin stDesc.inputs[ii].dims.w),
            isF16NaN (xs ii ch r col) = false) →
        (stDesc.needsInputNeNorm = true →
          ∀ (ii : Fin stDesc.inputs.size) (ch : Fin stDesc.inputs[ii].dims.c)
            (r : Fin stDesc.inputs[ii].dims.h) (col : Fin stDesc.inputs[ii].dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) →
        ∃ (yHwx : Machine.Surface UInt16),
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent st.compiled.hwx st.compiled.info (stDesc.inputSurfaces xs) tr = .ok #[yHwx]) ∧
          ∀ (oi : Fin stDesc.outputs.size)
            (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
            (col : Fin stDesc.outputs[oi].dims.w),
            elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
              some (stDesc.eval (extractMultiDagAne_valid hStExt) xs oi ch r col) := by
  obtain ⟨hValHwx, summary, fps, hFp, hFresh, hBranch⟩ := validateStageHwx_elim hHwx
  refine ⟨summary, fps, hValHwx, hFp, hFresh, fun xs hNonNaN hNorm => ?_⟩
  have hSeq : ∃ yHwx,
      Machine.runProgram st.compiled.hwx st.compiled.info (stDesc.inputSurfaces xs) = .ok #[yHwx] ∧
      ∀ (oi : Fin stDesc.outputs.size)
        (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
        (col : Fin stDesc.outputs[oi].dims.w),
        elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
          some (stDesc.eval (extractMultiDagAne_valid hStExt) xs oi ch r col) := by
    rcases hBranch with ⟨_, hMulti⟩ | ⟨_, _, hStrip⟩ | ⟨hAx3, _, hWStrip⟩
    · exact validateMultiDagHwx_sound st.slicedProgram st.compiled.hwx st.compiled.info true stDesc hStExt hMulti xs hNorm
    · exact validateMultiStripDagHwx_sound st.slicedProgram st.aneProgram st.compiled.hwx st.compiled.info true stDesc hStExt hStrip xs
    · exact validateWStripDagHwx_sound st.slicedProgram st.aneProgram st.compiled.hwx st.compiled.info true stDesc hStExt hWStrip xs (hNonNaN hAx3)
  obtain ⟨yHwx, hRun, hElems⟩ := hSeq
  exact ⟨yHwx, fun tr stEnd hTr hDone =>
    runProgramConcurrent_eq_runProgram st.compiled.hwx st.compiled.info summary fps
      (stDesc.inputSurfaces xs) #[yHwx] hFp hRun tr stEnd hTr hDone, hElems⟩

private theorem resolveStageInputs_eq_ofFn
    {graphInputs : Array (Machine.Surface UInt16)}
    {prevStageOuts : Array (Array (Machine.Surface UInt16))}
    {refs : Array StageInputRef}
    (target : (j : Fin refs.size) → Machine.Surface UInt16)
    (hMatch : ∀ j : Fin refs.size,
      match refs[j] with
      | .graphInput gi => graphInputs[gi]? = some (target j)
      | .stageOutput srcStage srcOut =>
        prevStageOuts[srcStage]?.bind (·[srcOut]?) = some (target j)) :
    resolveStageInputs graphInputs prevStageOuts refs = .ok (Array.ofFn target) := by
  unfold resolveStageInputs
  have hGo : ∀ (rem j : Nat) (acc : Array (Machine.Surface UInt16)),
      rem = refs.size - j → (hjLe : j ≤ refs.size) →
      (hAccSz : acc.size = j) →
      (∀ (k : Nat) (hk : k < j), acc[k]'(by omega) = target ⟨k, by omega⟩) →
      resolveStageInputs.go graphInputs prevStageOuts refs j acc = .ok (Array.ofFn target) := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjEq : j = refs.size := by omega
      unfold resolveStageInputs.go
      simp only [hjEq, Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq]
      apply Array.ext (by simp [hAccSz, hjEq])
      intro k hk1 hk2
      simp only [Array.getElem_ofFn]
      exact hAccEq k (by omega)
    | succ r ih =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjLt : j < refs.size := by omega
      unfold resolveStageInputs.go
      simp only [hjLt, ↓reduceDIte]
      have hM := hMatch ⟨j, hjLt⟩
      simp only [Fin.getElem_fin] at hM
      have hrem' : r = refs.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      have hPushEq : ∀ (k : Nat) (hk : k < j + 1),
          (acc.push (target ⟨j, hjLt⟩))[k]'(by simp [hAccSz]; omega) = target ⟨k, by omega⟩ := by
        intro k hk
        by_cases hkj : k < j
        · rw [Array.getElem_push_lt (by omega)]; exact hAccEq k hkj
        · have hkEq : k = j := by omega
          subst hkEq
          simpa only [hAccSz] using Array.getElem_push_eq (xs := acc) (x := target ⟨k, hjLt⟩)
      cases hRef : refs[j] with
      | graphInput gi =>
        rw [hRef] at hM; dsimp only at hM ⊢; rw [hM]
        exact ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) hPushEq
      | stageOutput srcStage srcOut =>
        rw [hRef] at hM; dsimp only at hM ⊢; rw [hM]
        exact ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) hPushEq
  exact hGo refs.size 0 (Array.mkEmpty refs.size) (Nat.sub_zero _) (Nat.zero_le _) rfl
    (fun k hk => absurd hk (Nat.not_lt_zero _))

private theorem collectChainOutputs_eq_ofFn
    {stageOuts : Array (Array (Machine.Surface UInt16))}
    {outRefs : Array ChainOutputRef}
    (target : (j : Fin outRefs.size) → Machine.Surface UInt16)
    (hMatch : ∀ j : Fin outRefs.size,
      stageOuts[outRefs[j].stageIdx]?.bind (·[outRefs[j].outputIdx]?) = some (target j)) :
    collectChainOutputs stageOuts outRefs = .ok (Array.ofFn target) := by
  unfold collectChainOutputs
  have hGo : ∀ (rem j : Nat) (acc : Array (Machine.Surface UInt16)),
      rem = outRefs.size - j → (hjLe : j ≤ outRefs.size) →
      (hAccSz : acc.size = j) →
      (∀ (k : Nat) (hk : k < j), acc[k]'(by omega) = target ⟨k, by omega⟩) →
      collectChainOutputs.go stageOuts outRefs j acc = .ok (Array.ofFn target) := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjEq : j = outRefs.size := by omega
      unfold collectChainOutputs.go
      simp only [hjEq, Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq]
      apply Array.ext (by simp [hAccSz, hjEq])
      intro k hk1 hk2
      simp only [Array.getElem_ofFn]
      exact hAccEq k (by omega)
    | succ r ih =>
      intro j acc hrem hjLe hAccSz hAccEq
      have hjLt : j < outRefs.size := by omega
      unfold collectChainOutputs.go
      simp only [hjLt, ↓reduceDIte]
      have hM := hMatch ⟨j, hjLt⟩
      simp only [Fin.getElem_fin] at hM
      rw [hM]
      have hrem' : r = outRefs.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      refine ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) fun k hk => ?_
      by_cases hkj : k < j
      · rw [Array.getElem_push_lt (by omega)]; exact hAccEq k hkj
      · have hkEq : k = j := by omega
        subst hkEq
        simpa only [hAccSz] using Array.getElem_push_eq (xs := acc) (x := target ⟨k, hjLt⟩)
  exact hGo outRefs.size 0 (Array.mkEmpty outRefs.size) (Nat.sub_zero _) (Nat.zero_le _) rfl
    (fun k hk => absurd hk (Nat.not_lt_zero _))

private theorem stage_bounds_prefix
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFacts : ValidChainFacts prog part fullDesc) :
    ∀ (s i : Nat) (hs : s < part.stages.size) (hi : i < part.stages.size),
      s < i → part.stages[s].endIdx ≤ part.stages[i].startIdx := by
  intro s i hs hi hsi
  induction i with
  | zero => cases hsi
  | succ m ih =>
    have hmLt : m < part.stages.size := by omega
    have hContig := (hFacts.stagesOk m hmLt).contiguous hi
    by_cases hsm : s = m
    · subst hsm; exact Nat.le_of_eq hContig
    · have hLtM : s < m := by omega
      have hLe := ih hmLt hLtM
      have hStartLt := (hFacts.stagesOk m hmLt).startLtEnd
      omega

private theorem list_take_add_extract {α : Type} (a : Array α) {lo hi : Nat}
    (hLoHi : lo ≤ hi) (hHiLe : hi ≤ a.size) :
    a.toList.take hi = a.toList.take lo ++ (a.extract lo hi).toList := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hHiLe]; omega
  · intro idx h1 h2
    simp only [List.getElem_take, Array.getElem_toList]
    by_cases hlt : idx < lo
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take, Array.getElem_toList]
    · have hLenTake : (a.toList.take lo).length = lo := by simp; omega
      rw [List.getElem_append_right (by omega)]
      simp only [hLenTake, Array.getElem_toList, Array.getElem_extract]
      congr 1; omega

private theorem array_any_false_elim {α : Type} {a : Array α} {p : α → Bool}
    (h : a.any p = false) {i : Nat} (hi : i < a.size) : p a[i] = false := by
  cases hp : p a[i] with
  | false => rfl
  | true =>
    have hT : a.any p = true := Array.any_iff_exists.mpr ⟨i, hi, Nat.zero_le _, hi, hp⟩
    rw [hT] at h; cases h

private theorem array_any_true_of_elem {α : Type} {a : Array α} {p : α → Bool}
    {i : Nat} (hi : i < a.size) (hp : p a[i] = true) : a.any p = true :=
  Array.any_iff_exists.mpr ⟨i, hi, Nat.zero_le _, hi, hp⟩

/-- Stage-prefix invariant maintained across `runChainStagesConcurrent`:
    every completed stage `s < i` has unpacked output surfaces equal to `surfaceOf d t`
    where `t` is the exact tensor bound to `o.vid` in the full program's `fullVEnvFinal`,
    and is unconditionally `neNorm`-normalized whenever `chainNeedsInputNeNorm part = false`. -/
private def ChainPrefixInv
    (part : PartitionedProgram)
    (fullVEnvFinal : DagEnv)
    (completed : Array (Array (Machine.Surface UInt16)))
    (i : Nat) : Prop :=
  ∃ hSz : completed.size = i,
    ∀ (s : Nat) (hs : s < i) (hsP : s < part.stages.size),
      ∃ hOutSz : (completed[s]'(hSz.symm ▸ hs)).size = part.stages[s].outputs.size,
        ∀ (oi : Nat) (hoi : oi < part.stages[s].outputs.size),
          let o := part.stages[s].outputs[oi]
          let d := shape4DToDims o.shape
          ∃ t : Tensor UInt16 d,
            lookupDagVal fullVEnvFinal o.vid = some ⟨d, t⟩ ∧
            (completed[s]'(hSz.symm ▸ hs))[oi]'(hOutSz.symm ▸ hoi) = surfaceOf d t ∧
            (chainNeedsInputNeNorm part = false → TensorAllP (fun u => neNorm u = u) d t)

-- ============================================================================
-- 6. Top-Level End-to-End Multi-Stage Concurrent Chain Soundness Theorems
-- ============================================================================

/-- Concurrent soundness contract for a single compiled stage. -/
private def StageConcurrentSpec
    (st : CompiledStage) (stDesc : MultiDagAneDesc)
    (hStExt : extractMultiDagAne? st.slicedProgram = some stDesc)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint) : Prop :=
  validateHwx st.compiled.hwx = .ok st.compiled.info ∧
  verifyHwxTasksWithFootprints st.compiled.hwx st.compiled.info true = .ok (summary, fps) ∧
  ScratchDepDistFresh fps ∧
  ∀ (xsI : stDesc.Inputs),
    (st.aneProgram.stripAxis = 3 →
      ∀ (ii : Fin stDesc.inputs.size) (ch : Fin stDesc.inputs[ii].dims.c)
        (r : Fin stDesc.inputs[ii].dims.h) (col : Fin stDesc.inputs[ii].dims.w),
        isF16NaN (xsI ii ch r col) = false) →
    (stDesc.needsInputNeNorm = true →
      ∀ (ii : Fin stDesc.inputs.size) (ch : Fin stDesc.inputs[ii].dims.c)
        (r : Fin stDesc.inputs[ii].dims.h) (col : Fin stDesc.inputs[ii].dims.w),
        neNorm (xsI ii ch r col) = xsI ii ch r col) →
    ∃ (yHwx : Machine.Surface UInt16),
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        runProgramConcurrent st.compiled.hwx st.compiled.info
          (stDesc.inputSurfaces xsI) tr = .ok #[yHwx]) ∧
      ∀ (oi : Fin stDesc.outputs.size)
        (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
        (col : Fin stDesc.outputs[oi].dims.w),
        elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
          some (stDesc.eval (extractMultiDagAne_valid hStExt) xsI oi ch r col)

private theorem verifyChain_graphInput_lookup
    {fullDesc : MultiDagAneDesc} {xs : fullDesc.Inputs}
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    {sEnvMid : List (ValueId × TensorDims)} {vEnvMid : DagEnv} {prefixNds : List DagAneNode}
    (hPrefV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList) prefixNds sEnvMid)
    (hPrefEv : evalDagNodes (initMultiDagEnv fullDesc xs) prefixNds = some vEnvMid)
    (gi : Fin fullDesc.inputs.size) :
    lookupDagVal vEnvMid fullDesc.inputs[gi].id = some ⟨fullDesc.inputs[gi].dims, xs gi⟩ := by
  have hLu0 : lookupDagVal (initMultiDagEnv fullDesc xs) fullDesc.inputs[gi].id =
      some ⟨fullDesc.inputs[gi].dims, xs gi⟩ := by
    have hMem : (fullDesc.inputs[gi].id, (⟨fullDesc.inputs[gi].dims, xs gi⟩ : DagVal)) ∈
        initMultiDagEnv fullDesc xs := by
      unfold initMultiDagEnv
      exact List.mem_ofFn.mpr ⟨gi, rfl⟩
    have hNd : ((initMultiDagEnv fullDesc xs).map Prod.fst).Nodup := by
      have hEq : (initMultiDagEnv fullDesc xs).map Prod.fst = fullDesc.inputs.toList.map (·.id) := by
        unfold initMultiDagEnv
        apply List.ext_getElem (by simp)
        intro k hk1 hk2; simp
      rw [hEq]; exact hFullInNd
    exact lookupDagVal_of_mem_nodup hNd hMem
  have hSh0 : lookupShape (dagInputShapeEnv fullDesc.inputs.toList) fullDesc.inputs[gi].id =
      some fullDesc.inputs[gi].dims := by
    have hDom := initMultiDagEnv_dom fullDesc xs fullDesc.inputs[gi].id
    rw [hLu0] at hDom
    cases hS : lookupShape (dagInputShapeEnv fullDesc.inputs.toList) fullDesc.inputs[gi].id with
    | none => rw [hS] at hDom; cases hDom
    | some d =>
      obtain ⟨t, ht⟩ := initMultiDagEnv_shapesMatch fullDesc xs _ _ hS
      rw [hLu0, Option.some.injEq, Sigma.mk.injEq] at ht
      rcases ht with ⟨rfl, _⟩; rfl
  rw [evalDagNodes_preserves_lookup_vc hPrefV hPrefEv hSh0]
  exact hLu0

private theorem array_getElem_congr_vc {α : Type} {a b : Array α} (h : a = b) {i : Nat}
    (ha : i < a.size) (hb : i < b.size) : a[i]'ha = b[i]'hb := by
  cases h; rfl

private theorem elemAt_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (byteOff : Nat)
    (y : Machine.Surface UInt16) (ch : Fin d1.c) (r : Fin d1.h) (col : Fin d1.w) :
    elemAt d1 byteOff y ch r col =
      elemAt d2 byteOff y ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ := by
  cases h; rfl

private theorem sigma_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    (⟨d1, t⟩ : DagVal) = ⟨d2, h ▸ t⟩ := by
  cases h; rfl

private theorem tensorAllP_cast_vc {P : UInt16 → Prop} {d1 d2 : TensorDims} (h : d1 = d2)
    {t : Tensor UInt16 d1} (ht : TensorAllP P d1 t) : TensorAllP P d2 (h ▸ t) := by
  cases h; exact ht

private theorem surfaceOf_heq_vc {d1 d2 : TensorDims} (hD : d1 = d2)
    {t1 : Tensor UInt16 d1} {t2 : Tensor UInt16 d2} (hT : t1 ≍ t2) :
    surfaceOf d1 t1 = surfaceOf d2 t2 := by
  cases hD; rw [eq_of_heq hT]

private theorem verifyChain_stage_inputs_at
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFullExt : extractMultiDagAne? prog = some fullDesc)
    {fullSEnvFinal sEnvPre' sEnvPost : List (ValueId × TensorDims)}
    {fullVEnvFinal vEnvPre vEnvPost : DagEnv}
    (xs : fullDesc.Inputs)
    (hFacts : ValidChainFacts prog part fullDesc)
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    (hFullNodesV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      fullDesc.nodes.toList fullSEnvFinal)
    (hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal)
    (i : Nat) (hiLt : i < part.stages.size)
    {stDesc : MultiDagAneDesc}
    (hStExt : extractMultiDagAne? (part.stages[i]'hiLt).slicedProgram = some stDesc)
    (hPrefV' : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      (fullDesc.nodes.toList.take (part.stages[i]'hiLt).startIdx) sEnvPre')
    (hSliceV : DagNodesValid sEnvPre' stDesc.nodes.toList sEnvPost)
    (hDropPostV : DagNodesValid sEnvPost
      (fullDesc.nodes.toList.drop (part.stages[i]'hiLt).endIdx) fullSEnvFinal)
    (hEvPre : evalDagNodes (initMultiDagEnv fullDesc xs)
      (fullDesc.nodes.toList.take (part.stages[i]'hiLt).startIdx) = some vEnvPre)
    (hEvPost : evalDagNodes vEnvPre stDesc.nodes.toList = some vEnvPost)
    (hEvDrop : evalDagNodes vEnvPost (fullDesc.nodes.toList.drop (part.stages[i]'hiLt).endIdx) = some fullVEnvFinal)
    {completed : Array (Array (Machine.Surface UInt16))}
    (hInv : ChainPrefixInv part fullVEnvFinal completed i)
    (hStInSz : stDesc.inputs.size = (part.stages[i]'hiLt).inputRefs.size)
    (j : Fin stDesc.inputs.size) :
    let inp := stDesc.inputs[j.val]'j.isLt
    ∃ (t : Tensor UInt16 inp.dims),
      lookupDagVal vEnvPre inp.id = some ⟨inp.dims, t⟩ ∧
      lookupDagVal fullVEnvFinal inp.id = some ⟨inp.dims, t⟩ ∧
      (match (part.stages[i]'hiLt).inputRefs[j.val]'(hStInSz ▸ j.isLt) with
       | .graphInput gi => (fullDesc.inputSurfaces xs)[gi]? = some (surfaceOf inp.dims t)
       | .stageOutput srcStage srcOut =>
         completed[srcStage]?.bind (·[srcOut]?) = some (surfaceOf inp.dims t)) ∧
      (chainNeedsInputNeNorm part = false → stageHasGraphInput (part.stages[i]'hiLt) = false →
        TensorAllP (fun u => neNorm u = u) inp.dims t) := by
  dsimp only
  let inp := stDesc.inputs[j.val]'j.isLt
  obtain ⟨fullInps, fullDNodes, _, _, hFullInps, hFullNds, _,
    hFullInpsArr, hFullNdsArr, _⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullInLen, hFullInAt⟩ := extractDagInputs_getElem hFullInps
  obtain ⟨hFullNdLen, hFullNdAt⟩ := extractDagNodes_getElem hFullNds
  have hFullNodesSz : fullDesc.nodes.size = prog.graph.nodes.size := by
    rw [hFullNdsArr, List.size_toArray, hFullNdLen, Array.length_toList]
  have hFullInsSz : fullDesc.inputs.size = prog.graph.inputs.size := by
    rw [hFullInpsArr, List.size_toArray, hFullInLen, Array.length_toList]
  let st := part.stages[i]'hiLt
  have hStFacts := hFacts.stagesOk i hiLt
  obtain ⟨stInps, _, _, _, hStInps, _, _, hStInpsArr, _, _⟩ := extractMultiDagAne_components hStExt
  obtain ⟨hStInLen, hStInAt⟩ := extractDagInputs_getElem hStInps
  have hEndLeFull : st.endIdx ≤ fullDesc.nodes.size := hFullNodesSz.symm ▸ hStFacts.endLeNodes
  have hStartLeEnd : st.startIdx ≤ st.endIdx := Nat.le_of_lt hStFacts.startLtEnd
  have hInRefProps := validateStageInputRefsAux_elim hStFacts.inRefsOk
  have hjRef : j.val < st.inputRefs.size := hStInSz ▸ j.isLt
  have hjSIn : j.val < st.slicedProgram.graph.inputs.size := hStFacts.inSizeEq.symm ▸ hjRef
  have hjRaw : j.val < st.slicedProgram.graph.inputs.toList.length := by simpa using hjSIn
  have hStInJ := hStInAt j.val hjRaw
  have hStDescInJ : inp = stInps[j.val]'(by rw [hStInLen]; exact hjRaw) := by
    simp only [inp, hStInpsArr, List.getElem_toArray]
  have hRefP := hInRefProps j.val hjRef hjSIn
  cases hRefVal : st.inputRefs[j.val]'hjRef with
  | graphInput gi =>
    rw [hRefVal] at hRefP
    rcases hRefP with ⟨hgi, hIdEq, hTyEq⟩
    have hgiFull : gi < fullDesc.inputs.size := hFullInsSz.symm ▸ hgi
    have hgiRaw : gi < prog.graph.inputs.toList.length := by simpa using hgi
    have hFullInG := hFullInAt gi hgiRaw
    have hFullDescInG : fullDesc.inputs[gi]'hgiFull = fullInps[gi]'(by rw [hFullInLen]; exact hgiRaw) := by
      simp only [hFullInpsArr, List.getElem_toArray]
    have hIdMatch : inp.id = (fullDesc.inputs[gi]'hgiFull).id := by
      rw [hStDescInJ, hStInJ.1, Array.getElem_toList, hIdEq, hFullDescInG, hFullInG.1, Array.getElem_toList]
    have hDimMatch : (fullDesc.inputs[gi]'hgiFull).dims = inp.dims := by
      have hp1 := hStInJ.2
      have hp2 := hFullInG.2
      simp only [Array.getElem_toList] at hp1 hp2
      rw [hTyEq, hp2] at hp1
      have hD := Option.some.inj hp1
      rw [hStDescInJ, hFullDescInG, hD]
    let t : Tensor UInt16 inp.dims := hDimMatch ▸ xs ⟨gi, hgiFull⟩
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · rw [hIdMatch]
      have hLu := verifyChain_graphInput_lookup hFullInNd hPrefV' hEvPre ⟨gi, hgiFull⟩
      simp only [Fin.getElem_fin] at hLu
      rw [hLu]
      exact congrArg some (sigma_cast_vc hDimMatch (xs ⟨gi, hgiFull⟩))
    · rw [hIdMatch]
      have hLu := verifyChain_graphInput_lookup hFullInNd hFullNodesV hFullEv ⟨gi, hgiFull⟩
      simp only [Fin.getElem_fin] at hLu
      rw [hLu]
      exact congrArg some (sigma_cast_vc hDimMatch (xs ⟨gi, hgiFull⟩))
    · simp only [MultiDagAneDesc.inputSurfaces, getElem?_pos,
        Array.size_ofFn, hgiFull, Array.getElem_ofFn, Option.some.injEq]
      exact (surfaceOf_eq_cast_vc hDimMatch (xs ⟨gi, hgiFull⟩)).symm
    · intro _ hNoGraphIn
      have hHas : stageHasGraphInput st = true := by
        unfold stageHasGraphInput
        exact array_any_true_of_elem hjRef (by rw [hRefVal])
      rw [hHas] at hNoGraphIn; cases hNoGraphIn
  | stageOutput srcStage srcOut =>
    rw [hRefVal] at hRefP
    rcases hRefP with ⟨hSrcLt, hSrcSz, hSoLt, hIdEq, hShEq⟩
    have hSrcDone := hInv.2 srcStage hSrcLt hSrcSz
    obtain ⟨tSrc, hSrcLuFinal, hSrcSurf, hSrcNorm⟩ := hSrcDone.2 srcOut hSoLt
    let prodOut := (part.stages[srcStage]'hSrcSz).outputs[srcOut]'hSoLt
    have hIdMatch : inp.id = prodOut.vid := by
      rw [hStDescInJ, hStInJ.1, Array.getElem_toList, hIdEq]
    have hDimMatch : shape4DToDims prodOut.shape = inp.dims := by
      have hp1 := hStInJ.2
      simp only [Array.getElem_toList] at hp1
      rw [← hStDescInJ] at hp1
      exact shape4DToDims_eq_of_parseDims4D hShEq hp1
    have hProdFind := validateStageOutputsAux_elim (hFacts.stagesOk srcStage hSrcSz).outsOk srcOut hSoLt
    obtain ⟨ni, hNiLt, _, hNiLtSrcEnd, oty, hMemOty, _⟩ := findNodeOutputShape_elim hProdFind
    have hNiLtStart : ni < st.startIdx :=
      Nat.lt_of_lt_of_le hNiLtSrcEnd (stage_bounds_prefix hFacts srcStage i hSrcSz hiLt hSrcLt)
    have hNiTake : ni < (fullDesc.nodes.toList.take st.startIdx).length := by
      simp only [List.length_take, Array.length_toList, hFullNodesSz]; omega
    have hNiRaw : ni < prog.graph.nodes.toList.length := by simpa using hNiLt
    obtain ⟨outId, _, _, hNdOuts, _, hFullId, _⟩ := hFullNdAt ni hNiRaw
    rw [Array.getElem_toList] at hNdOuts
    rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
    have hOutIdEq : ((fullDesc.nodes.toList.take st.startIdx)[ni]'hNiTake).outId = prodOut.vid := by
      simp only [List.getElem_take, Array.getElem_toList]
      have hArr : fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) = fullDNodes[ni]'(by rw [hFullNdLen]; exact hNiRaw) := by
        simp only [hFullNdsArr, List.getElem_toArray]
      rw [hArr, hFullId, hMemOty.1]
    have hShPre : lookupShape sEnvPre' prodOut.vid = some ((fullDesc.nodes.toList.take st.startIdx)[ni]'hNiTake).outDims := by
      rw [← hOutIdEq]
      exact dagNodesValid_lookup_at hPrefV' hNiTake
    have hPresPost : lookupDagVal vEnvPost prodOut.vid = lookupDagVal vEnvPre prodOut.vid :=
      evalDagNodes_preserves_lookup_vc hSliceV hEvPost hShPre
    have hPresFinal : lookupDagVal fullVEnvFinal prodOut.vid = lookupDagVal vEnvPost prodOut.vid :=
      evalDagNodes_preserves_lookup_vc hDropPostV hEvDrop (dagNodesValid_preserves_shape hSliceV hShPre)
    have hSrcLuPre : lookupDagVal vEnvPre prodOut.vid = some ⟨shape4DToDims prodOut.shape, tSrc⟩ := by
      rw [← hPresPost, ← hPresFinal]; exact hSrcLuFinal
    let t : Tensor UInt16 inp.dims := hDimMatch ▸ tSrc
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · rw [hIdMatch, hSrcLuPre]
      exact congrArg some (sigma_cast_vc hDimMatch tSrc)
    · rw [hIdMatch, hSrcLuFinal]
      exact congrArg some (sigma_cast_vc hDimMatch tSrc)
    · dsimp only
      have hC1 : completed[srcStage]? = some (completed[srcStage]'(hInv.1.symm ▸ hSrcLt)) :=
        getElem?_pos completed srcStage (hInv.1.symm ▸ hSrcLt)
      have hC2 : (completed[srcStage]'(hInv.1.symm ▸ hSrcLt))[srcOut]? =
          some ((completed[srcStage]'(hInv.1.symm ▸ hSrcLt))[srcOut]'(hSrcDone.1.symm ▸ hSoLt)) :=
        getElem?_pos _ srcOut (hSrcDone.1.symm ▸ hSoLt)
      rw [hC1, Option.bind_some, hC2, hSrcSurf, Option.some.injEq]
      exact (surfaceOf_eq_cast_vc hDimMatch tSrc).symm
    · intro hNoNeed _
      exact tensorAllP_cast_vc hDimMatch (hSrcNorm hNoNeed)

private theorem verifyChain_stage_inputs
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFullExt : extractMultiDagAne? prog = some fullDesc)
    {fullSEnvFinal sEnvPre' sEnvPost : List (ValueId × TensorDims)}
    {fullVEnvFinal vEnvPre vEnvPost : DagEnv}
    (xs : fullDesc.Inputs)
    (hFacts : ValidChainFacts prog part fullDesc)
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    (hFullNodesV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      fullDesc.nodes.toList fullSEnvFinal)
    (hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal)
    (i : Nat) (hiLt : i < part.stages.size)
    {stDesc : MultiDagAneDesc}
    (hStExt : extractMultiDagAne? (part.stages[i]'hiLt).slicedProgram = some stDesc)
    (hPrefV' : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      (fullDesc.nodes.toList.take (part.stages[i]'hiLt).startIdx) sEnvPre')
    (hSliceV : DagNodesValid sEnvPre' stDesc.nodes.toList sEnvPost)
    (hDropPostV : DagNodesValid sEnvPost
      (fullDesc.nodes.toList.drop (part.stages[i]'hiLt).endIdx) fullSEnvFinal)
    (hEvPre : evalDagNodes (initMultiDagEnv fullDesc xs)
      (fullDesc.nodes.toList.take (part.stages[i]'hiLt).startIdx) = some vEnvPre)
    (hEvPost : evalDagNodes vEnvPre stDesc.nodes.toList = some vEnvPost)
    (hEvDrop : evalDagNodes vEnvPost (fullDesc.nodes.toList.drop (part.stages[i]'hiLt).endIdx) = some fullVEnvFinal)
    {completed : Array (Array (Machine.Surface UInt16))}
    (hInv : ChainPrefixInv part fullVEnvFinal completed i) :
    ∃ (xsI : stDesc.Inputs),
      SubValEnv (initMultiDagEnv stDesc xsI) vEnvPre ∧
      resolveStageInputs (fullDesc.inputSurfaces xs) completed (part.stages[i]'hiLt).inputRefs =
        .ok (stDesc.inputSurfaces xsI) ∧
      (∀ j : Fin stDesc.inputs.size,
        lookupDagVal fullVEnvFinal (stDesc.inputs[j.val]'j.isLt).id =
          some ⟨(stDesc.inputs[j.val]'j.isLt).dims, xsI j⟩) ∧
      (∀ j : Fin stDesc.inputs.size,
        chainNeedsInputNeNorm part = false → stageHasGraphInput (part.stages[i]'hiLt) = false →
        TensorAllP (fun u => neNorm u = u) (stDesc.inputs[j.val]'j.isLt).dims (xsI j)) := by
  let st := part.stages[i]'hiLt
  have hStFacts := hFacts.stagesOk i hiLt
  obtain ⟨stInps, _, _, _, hStInps, _, _, hStInpsArr, _, _⟩ := extractMultiDagAne_components hStExt
  obtain ⟨hStInLen, _⟩ := extractDagInputs_getElem hStInps
  have hStInSz : stDesc.inputs.size = st.inputRefs.size := by
    rw [hStInpsArr, List.size_toArray, hStInLen, Array.length_toList, hStFacts.inSizeEq]
  have hStageInMatch := verifyChain_stage_inputs_at hFullExt xs hFacts hFullInNd hFullNodesV hFullEv
    i hiLt hStExt hPrefV' hSliceV hDropPostV hEvPre hEvPost hEvDrop hInv hStInSz
  obtain ⟨xsI, hXsSpec⟩ :
      ∃ xsI : stDesc.Inputs,
        ∀ j : Fin stDesc.inputs.size,
          let inp := stDesc.inputs[j.val]'j.isLt
          lookupDagVal vEnvPre inp.id = some ⟨inp.dims, xsI j⟩ ∧
          lookupDagVal fullVEnvFinal inp.id = some ⟨inp.dims, xsI j⟩ ∧
          (match st.inputRefs[j.val]'(hStInSz ▸ j.isLt) with
           | .graphInput gi => (fullDesc.inputSurfaces xs)[gi]? = some (surfaceOf inp.dims (xsI j))
           | .stageOutput srcStage srcOut =>
             completed[srcStage]?.bind (·[srcOut]?) = some (surfaceOf inp.dims (xsI j))) ∧
          (chainNeedsInputNeNorm part = false → stageHasGraphInput st = false →
            TensorAllP (fun u => neNorm u = u) inp.dims (xsI j)) :=
    ⟨fun j => Classical.choose (hStageInMatch j),
     fun j => Classical.choose_spec (hStageInMatch j)⟩
  have hXsPre := fun j => (hXsSpec j).1
  have hXsFinal := fun j => (hXsSpec j).2.1
  have hXsSurf := fun j => (hXsSpec j).2.2.1
  have hXsNormNoGraph := fun j => (hXsSpec j).2.2.2

  have hSubInit : SubValEnv (initMultiDagEnv stDesc xsI) vEnvPre := by
    intro v dv hl
    unfold initMultiDagEnv at hl
    have hGo : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (k : Fin n) → Tensor UInt16 (f k).dims),
        (∀ k, lookupDagVal vEnvPre (f k).id = some ⟨(f k).dims, g k⟩) →
        lookupDagVal (List.ofFn fun k : Fin n => ((f k).id, ⟨(f k).dims, g k⟩)) v = some dv →
        lookupDagVal vEnvPre v = some dv := by
      intro n
      induction n with
      | zero => intro _ _ _ h; cases h
      | succ m ih =>
        intro f g hg h
        rw [List.ofFn_succ] at h
        unfold lookupDagVal at h
        by_cases hEq : (f 0).id == v
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
          rw [← beq_iff_eq.mp hEq, ← h]; exact hg 0
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun k => f k.succ) (fun k => g k.succ) (fun k => hg k.succ) h
    exact hGo (fun k => stDesc.inputs[k.val]'k.isLt) xsI hXsPre hl

  have hResolve : resolveStageInputs (fullDesc.inputSurfaces xs) completed st.inputRefs =
      .ok (stDesc.inputSurfaces xsI) := by
    have hRes := resolveStageInputs_eq_ofFn
      (graphInputs := fullDesc.inputSurfaces xs)
      (prevStageOuts := completed) (refs := st.inputRefs)
      (fun j : Fin st.inputRefs.size =>
        let jD : Fin stDesc.inputs.size := ⟨j.val, hStInSz.symm ▸ j.isLt⟩
        surfaceOf (stDesc.inputs[jD.val]'jD.isLt).dims (xsI jD))
      (fun j => hXsSurf ⟨j.val, hStInSz.symm ▸ j.isLt⟩)
    rw [hRes]; congr 1
    unfold MultiDagAneDesc.inputSurfaces
    apply Array.ext (by simp [hStInSz])
    intro k hk1 hk2; simp

  exact ⟨xsI, hSubInit, hResolve, hXsFinal, hXsNormNoGraph⟩

private theorem verifyChain_stage_step
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFullExt : extractMultiDagAne? prog = some fullDesc)
    {fullSEnvFinal : List (ValueId × TensorDims)} {fullVEnvFinal : DagEnv}
    (xs : fullDesc.Inputs)
    (hFacts : ValidChainFacts prog part fullDesc)
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    (hFullNodesV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      fullDesc.nodes.toList fullSEnvFinal)
    (hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal)
    (hFullAllNorm : chainNeedsInputNeNorm part = true → EnvAllP (fun u => neNorm u = u) fullVEnvFinal)
    (hFullAllNonNaN : chainHasWStrip part = true → EnvAllP (fun u => isF16NaN u = false) fullVEnvFinal)
    (i : Nat) (hiLt : i < part.stages.size)
    {stDesc : MultiDagAneDesc}
    (hStExt : extractMultiDagAne? (part.stages[i]'hiLt).slicedProgram = some stDesc)
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hStSpec : StageConcurrentSpec (part.stages[i]'hiLt) stDesc hStExt summary fps)
    {completed : Array (Array (Machine.Surface UInt16))}
    (hInv : ChainPrefixInv part fullVEnvFinal completed i) :
    ∃ (yHwx : Machine.Surface UInt16) (stageInSurfs : Array (Machine.Surface UInt16)),
      resolveStageInputs (fullDesc.inputSurfaces xs) completed (part.stages[i]'hiLt).inputRefs =
        .ok stageInSurfs ∧
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        runProgramConcurrent (part.stages[i]'hiLt).compiled.hwx (part.stages[i]'hiLt).compiled.info
          stageInSurfs tr = .ok #[yHwx]) ∧
      ChainPrefixInv part fullVEnvFinal
        (completed.push (unpackStageOutputs (part.stages[i]'hiLt) yHwx)) (i + 1) := by
  obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullNdLen, hFullNdAt⟩ := extractDagNodes_getElem hFullNds
  have hFullNodesSz : fullDesc.nodes.size = prog.graph.nodes.size := by
    rw [hFullNdsArr, List.size_toArray, hFullNdLen, Array.length_toList]
  let st := part.stages[i]'hiLt
  have hStFacts := hFacts.stagesOk i hiLt
  have hStNodesSlice : stDesc.nodes = fullDesc.nodes.extract st.startIdx st.endIdx := by
    obtain ⟨d', hExt', hSl⟩ := hStFacts.stDesc
    rw [hStExt] at hExt'; cases hExt'; exact hSl

  -- Split `fullDesc.nodes.toList` at `st.startIdx` and `st.endIdx`
  have hEndLeFull : st.endIdx ≤ fullDesc.nodes.size := hFullNodesSz.symm ▸ hStFacts.endLeNodes
  have hStartLeEnd : st.startIdx ≤ st.endIdx := Nat.le_of_lt hStFacts.startLtEnd
  have hSplit2 : fullDesc.nodes.toList = fullDesc.nodes.toList.take st.endIdx ++
      fullDesc.nodes.toList.drop st.endIdx := (List.take_append_drop st.endIdx _).symm
  have hTakeEnd : fullDesc.nodes.toList.take st.endIdx =
      fullDesc.nodes.toList.take st.startIdx ++ stDesc.nodes.toList := by
    rw [hStNodesSlice]
    exact list_take_add_extract fullDesc.nodes hStartLeEnd hEndLeFull

  obtain ⟨sEnvPost, hPostV, hDropPostV⟩ := dagNodesValid_append_split (hSplit2 ▸ hFullNodesV)
  obtain ⟨sEnvPre', hPrefV', hSliceV⟩ := dagNodesValid_append_split (hTakeEnd ▸ hPostV)
  obtain ⟨vEnvPre, hEvPre, hShapesPre⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc xs) hPrefV'
  obtain ⟨vEnvPost, hEvPost, hShapesPost⟩ := evalDagNodes_valid hShapesPre hSliceV
  obtain ⟨vEnvDrop, hEvDrop, _⟩ := evalDagNodes_valid hShapesPost hDropPostV
  have hFullEvSplit : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some vEnvDrop := by
    rw [hSplit2, evalDagNodes_append_vc (by rw [hTakeEnd, evalDagNodes_append_vc hEvPre]; exact hEvPost)]
    exact hEvDrop
  rw [hFullEv] at hFullEvSplit; cases hFullEvSplit

  obtain ⟨xsI, hSubInit, hResolve, hXsFinal, hXsNormNoGraph⟩ :=
    verifyChain_stage_inputs hFullExt xs hFacts hFullInNd hFullNodesV hFullEv
      i hiLt hStExt hPrefV' hSliceV hDropPostV hEvPre hEvPost hEvDrop hInv

  have hStValid := extractMultiDagAne_valid hStExt
  rcases hStValid with ⟨_, _, _, _, _, _, stSEnvF, hStNodesV, hStOutSpecs⟩
  obtain ⟨stVEnvF, hStEv, hStShapes⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch stDesc xsI) hStNodesV
  obtain ⟨vEnvPost', hEvPost', hSubPost⟩ := evalDagNodes_subenv hSubInit hStEv
  rw [hEvPost] at hEvPost'; cases hEvPost'

  have hStageNonNaN : st.aneProgram.stripAxis = 3 →
      ∀ (ii : Fin stDesc.inputs.size) (ch : Fin (stDesc.inputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (stDesc.inputs[ii.val]'ii.isLt).dims.h) (col : Fin (stDesc.inputs[ii.val]'ii.isLt).dims.w),
        isF16NaN (xsI ii ch r col) = false := by
    intro hAx3 ii ch r col
    have hChainW : chainHasWStrip part = true := by
      unfold chainHasWStrip
      exact array_any_true_of_elem hiLt (beq_iff_eq.mpr hAx3)
    exact hFullAllNonNaN hChainW (stDesc.inputs[ii.val]'ii.isLt).id (stDesc.inputs[ii.val]'ii.isLt).dims (xsI ii)
      (hXsFinal ii) ch r col

  have hStageNorm : stDesc.needsInputNeNorm = true →
      ∀ (ii : Fin stDesc.inputs.size) (ch : Fin (stDesc.inputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (stDesc.inputs[ii.val]'ii.isLt).dims.h) (col : Fin (stDesc.inputs[ii.val]'ii.isLt).dims.w),
        neNorm (xsI ii ch r col) = xsI ii ch r col := by
    intro hStNeed ii ch r col
    cases hChainNeed : chainNeedsInputNeNorm part with
    | true =>
      exact hFullAllNorm hChainNeed (stDesc.inputs[ii.val]'ii.isLt).id (stDesc.inputs[ii.val]'ii.isLt).dims (xsI ii)
        (hXsFinal ii) ch r col
    | false =>
      have hStFalse := array_any_false_elim hChainNeed hiLt
      simp only [Bool.and_eq_false_iff] at hStFalse
      rcases hStFalse with hNoG | hUncond
      · exact hXsNormNoGraph ii hChainNeed hNoG ch r col
      · rw [hStExt] at hUncond; dsimp only at hUncond
        have hUncondT : dagOutputsUncondNorm [] (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
          cases hU : dagOutputsUncondNorm [] (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
          | true => rfl
          | false => rw [hU] at hUncond; cases hUncond
        have hFreeT := dagOutputsUncondNorm_implies_dagNormFreeAux [] _ _ hUncondT
        unfold MultiDagAneDesc.needsInputNeNorm dagNeedsInputNeNorm at hStNeed
        rw [hFreeT] at hStNeed; cases hStNeed

  obtain ⟨yHwx, hStConc, hStElems⟩ := hStSpec.2.2.2 xsI hStageNonNaN hStageNorm

  obtain ⟨hStOutSz, hStOutDims⟩ := stage_outputs_dims_match hiLt hFullExt hStFacts hStExt
  refine ⟨yHwx, stDesc.inputSurfaces xsI, hResolve, hStConc, ?_⟩
  refine ⟨by simp [hInv.1], fun s hs hsP => ?_⟩
  have hCSz : completed.size = i := hInv.1
  by_cases hsi : s < i
  · have hPushLt : (completed.push (unpackStageOutputs st yHwx))[s]'(by simp [hCSz]; omega) =
        completed[s]'(by omega) := Array.getElem_push_lt (by omega)
    have hPrev := hInv.2 s hsi hsP
    refine ⟨by rw [hPushLt]; exact hPrev.1, fun oi hoi => ?_⟩
    obtain ⟨t, hLu, hSurf, hNm⟩ := hPrev.2 oi hoi
    exact ⟨t, hLu, (array_getElem_congr_vc hPushLt _ _).trans hSurf, hNm⟩
  · have hEq : s = i := by omega
    subst s
    have hPushEq : (completed.push (unpackStageOutputs st yHwx))[i]'(by simp [hCSz]) =
        unpackStageOutputs st yHwx := by
      have := Array.getElem_push_eq (xs := completed) (x := unpackStageOutputs st yHwx)
      simpa only [hCSz] using this
    refine ⟨by rw [hPushEq]; unfold unpackStageOutputs; simp; rfl, fun oi hoi => ?_⟩
    have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
    obtain ⟨hOutIdEq, hOutDimEq⟩ := hStOutDims oi hoiD
    let oiFin : Fin stDesc.outputs.size := ⟨oi, hoiD⟩
    let outD := stDesc.outputs[oi]'hoiD
    let tEval : Tensor UInt16 outD.dims :=
      stDesc.eval (extractMultiDagAne_valid hStExt) xsI oiFin
    let t : Tensor UInt16 (shape4DToDims (st.outputs[oi]'hoi).shape) := hOutDimEq.symm ▸ tEval
    have hOutSpec := (hStOutSpecs outD (Array.getElem_mem_toList hoiD)).2
    obtain ⟨tOut, htOutLu⟩ := hStShapes outD.id outD.dims hOutSpec
    have htEvalEq : tEval = tOut := by
      unfold tEval MultiDagAneDesc.eval
      have hEvT : stDesc.evalTensor xsI oiFin = some tOut := by
        unfold MultiDagAneDesc.evalTensor; rw [hStEv]; dsimp only [oiFin]
        simp only [Fin.getElem_fin]; dsimp only [outD] at htOutLu; rw [htOutLu]; simp only [↓reduceDIte]
      simp only [hEvT, Option.get_some]
    have hLuPost : lookupDagVal vEnvPost outD.id = some ⟨outD.dims, tEval⟩ := by
      rw [htEvalEq]; exact hSubPost _ _ htOutLu
    have hFindO := validateStageOutputsAux_elim hStFacts.outsOk oi hoi
    obtain ⟨ni, hNiLt, _, hNiEnd, oty, hMemOty, _⟩ := findNodeOutputShape_elim hFindO
    have hStEndEq : st.endIdx = (part.stages[i]'hiLt).endIdx := rfl
    have hNiTakePost : ni < (fullDesc.nodes.toList.take st.endIdx).length := by
      simp only [List.length_take, Array.length_toList, hFullNodesSz]; omega
    have hNiRaw : ni < prog.graph.nodes.toList.length := by simpa using hNiLt
    obtain ⟨outId, _, _, hNdOuts, _, hFullId, _⟩ := hFullNdAt ni hNiRaw
    rw [Array.getElem_toList] at hNdOuts
    rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
    have hOutIdAtPost : ((fullDesc.nodes.toList.take st.endIdx)[ni]'hNiTakePost).outId = (st.outputs[oi]'hoi).vid := by
      simp only [List.getElem_take, Array.getElem_toList]
      have hArr : fullDesc.nodes[ni]'(hFullNodesSz.symm ▸ hNiLt) = fullDNodes[ni]'(by rw [hFullNdLen]; exact hNiRaw) := by
        simp only [hFullNdsArr, List.getElem_toArray]
      rw [hArr, hFullId, hMemOty.1]
    have hShPost : lookupShape sEnvPost (st.outputs[oi]'hoi).vid = some ((fullDesc.nodes.toList.take st.endIdx)[ni]'hNiTakePost).outDims := by
      rw [← hOutIdAtPost]
      exact dagNodesValid_lookup_at hPostV hNiTakePost
    have hLuFinal : lookupDagVal fullVEnvFinal (st.outputs[oi]'hoi).vid = some ⟨shape4DToDims (st.outputs[oi]'hoi).shape, t⟩ := by
      rw [evalDagNodes_preserves_lookup_vc hDropPostV hEvDrop hShPost, ← hOutIdEq, hLuPost]
      exact congrArg some (sigma_cast_vc hOutDimEq.symm tEval)
    have hOffEq : stagePackedOutOffset st.outputs oi = packedOutOffset stDesc.outputs oi :=
      stagePackedOutOffset_eq_packedOutOffset hStOutSz (fun j => (hStOutDims j.val j.isLt).2) oi
    have hUnpackSurf : ((completed.push (unpackStageOutputs st yHwx))[i]'(by simp [hCSz]))[oi]'(by rw [hPushEq]; unfold unpackStageOutputs; simp; exact hoi) =
        surfaceOf (shape4DToDims (st.outputs[oi]'hoi).shape) t := by
      rw [array_getElem_congr_vc hPushEq _ (by unfold unpackStageOutputs; simp; exact hoi)]
      simp only [unpackStageOutputs, Array.getElem_ofFn, Fin.getElem_fin, hOffEq]
      apply unpackOutputSurface_eq_surfaceOf
      intro ch r col
      have hE := hStElems oiFin ⟨ch.val, hOutDimEq ▸ ch.isLt⟩ ⟨r.val, hOutDimEq ▸ r.isLt⟩ ⟨col.val, hOutDimEq ▸ col.isLt⟩
      have hElemCast : elemAt (shape4DToDims (st.outputs[oi]'hoi).shape) (packedOutOffset stDesc.outputs oi) yHwx ch r col =
          elemAt outD.dims (packedOutOffset stDesc.outputs oi) yHwx
            ⟨ch.val, hOutDimEq ▸ ch.isLt⟩ ⟨r.val, hOutDimEq ▸ r.isLt⟩ ⟨col.val, hOutDimEq ▸ col.isLt⟩ :=
        elemAt_cast_vc hOutDimEq (packedOutOffset stDesc.outputs oi) yHwx ch r col
      exact hElemCast.trans (hE.trans (congrArg some
        (tensor_cast_apply_vc hOutDimEq.symm tEval
          ⟨ch.val, hOutDimEq ▸ ch.isLt⟩ ⟨r.val, hOutDimEq ▸ r.isLt⟩ ⟨col.val, hOutDimEq ▸ col.isLt⟩).symm))
    have hOutNorm : chainNeedsInputNeNorm part = false → TensorAllP (fun u => neNorm u = u) (shape4DToDims (st.outputs[oi]'hoi).shape) t := by
      intro hNoNeed
      have hStFalse := array_any_false_elim hNoNeed hiLt
      simp only [Bool.and_eq_false_iff] at hStFalse
      have hTEvalNorm : TensorAllP (fun u => neNorm u = u) outD.dims tEval := by
        rcases hStFalse with hNoG | hUncond
        · have hAllInN : EnvAllP (fun u => neNorm u = u) (initMultiDagEnv stDesc xsI) :=
            initMultiDagEnv_allP fun ii => hXsNormNoGraph ii hNoNeed hNoG
          have hAllOutN := evalDagNodes_preserves_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hStNodesV hAllInN hStEv
          rw [htEvalEq]; exact hAllOutN _ _ _ htOutLu
        · rw [hStExt] at hUncond; dsimp only at hUncond
          have hUncondT : dagOutputsUncondNorm [] (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
            cases hU : dagOutputsUncondNorm [] (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
            | true => rfl
            | false => rw [hU] at hUncond; cases hUncond
          have hMemId : outD.id ∈ stDesc.outputs.toList.map (·.id) :=
            List.mem_map.mpr ⟨outD, Array.getElem_mem_toList hoiD, rfl⟩
          rw [htEvalEq]
          exact dagOutputsUncondNorm_sound hStNodesV (fun _ h => by cases h)
            (fun _ h => by cases h) hStEv hUncondT _ hMemId _ _ htOutLu
      exact tensorAllP_cast_vc hOutDimEq.symm hTEvalNorm
    exact ⟨t, hLuFinal, hUnpackSurf, hOutNorm⟩

private theorem verifyChain_collect_outputs
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFullExt : extractMultiDagAne? prog = some fullDesc)
    {fullSEnvFinal : List (ValueId × TensorDims)} {fullVEnvFinal : DagEnv}
    (xs : fullDesc.Inputs)
    (hFacts : ValidChainFacts prog part fullDesc)
    (hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal)
    (hFullShapes : EnvShapesMatch fullSEnvFinal fullVEnvFinal)
    (hFullOutSpecs : ∀ out ∈ fullDesc.outputs.toList,
      lookupShape (dagInputShapeEnv fullDesc.inputs.toList) out.id = none ∧
      lookupShape fullSEnvFinal out.id = some out.dims)
    {finalStageOuts : Array (Array (Machine.Surface UInt16))}
    (hFinalInv : ChainPrefixInv part fullVEnvFinal finalStageOuts part.stages.size) :
    ∃ (targetOutSurfs : Array (Machine.Surface UInt16)),
      collectChainOutputs finalStageOuts part.outputs = .ok targetOutSurfs ∧
      ∃ (hOutSz : targetOutSurfs.size = fullDesc.outputs.size),
        ∀ (goi : Fin fullDesc.outputs.size)
          (ch : Fin (fullDesc.outputs[goi.val]'goi.isLt).dims.c)
          (r : Fin (fullDesc.outputs[goi.val]'goi.isLt).dims.h)
          (col : Fin (fullDesc.outputs[goi.val]'goi.isLt).dims.w),
          elem (fullDesc.outputs[goi.val]'goi.isLt).dims
            (targetOutSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
            some (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goi ch r col) := by
  obtain ⟨_, _, _, fullOuts, _, _, hFullOuts, _, _, hFullOutsArr⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullOutLen, hFullOutAt⟩ := extractDagOutputs_getElem hFullOuts
  have hFullOutsSz : fullDesc.outputs.size = prog.graph.outputs.size := by
    rw [hFullOutsArr, List.size_toArray, hFullOutLen, Array.length_toList]
  have hPartOutSz : part.outputs.size = prog.graph.outputs.size := hFacts.outSizeEq
  have hPartEqFull : part.outputs.size = fullDesc.outputs.size := hPartOutSz.trans hFullOutsSz.symm
  have hOutCollect : ∀ goi : Fin part.outputs.size,
      let hGoiF : goi.val < fullDesc.outputs.size := hPartEqFull ▸ goi.isLt
      let goiFull : Fin fullDesc.outputs.size := ⟨goi.val, hGoiF⟩
      let o := part.outputs[goi.val]'goi.isLt
      finalStageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) =
        some (surfaceOf (fullDesc.outputs[goi.val]'hGoiF).dims (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goiFull)) := by
    intro goi
    dsimp only
    have hGoiF : goi.val < fullDesc.outputs.size := hPartEqFull ▸ goi.isLt
    let goiFull : Fin fullDesc.outputs.size := ⟨goi.val, hGoiF⟩
    have hgoiRaw : goi.val < prog.graph.outputs.size := hFacts.outSizeEq ▸ goi.isLt
    obtain ⟨hs, ho, hVidEq⟩ := hFacts.chainOutsOk goi.val hgoiRaw goi.isLt
    let o := part.outputs[goi.val]'goi.isLt
    have hSInv := hFinalInv.2 o.stageIdx hs hs
    obtain ⟨t, hLuFinal, hSurfEq, _⟩ := hSInv.2 o.outputIdx ho
    have hC1 : finalStageOuts[o.stageIdx]? = some (finalStageOuts[o.stageIdx]'(by rw [hFinalInv.1]; exact hs)) :=
      getElem?_pos finalStageOuts o.stageIdx (by rw [hFinalInv.1]; exact hs)
    have hC2 : (finalStageOuts[o.stageIdx]'(by rw [hFinalInv.1]; exact hs))[o.outputIdx]? =
        some ((finalStageOuts[o.stageIdx]'(by rw [hFinalInv.1]; exact hs))[o.outputIdx]'(by rw [hSInv.1]; exact ho)) :=
      getElem?_pos _ o.outputIdx (by rw [hSInv.1]; exact ho)
    rw [hC1, Option.bind_some, hC2, hSurfEq, Option.some.injEq]
    have hFullOutId : (fullDesc.outputs[goi.val]'hGoiF).id = ((part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).vid := by
      have hA := hFullOutAt goi.val (by simpa using hgoiRaw)
      have hB : fullDesc.outputs[goi.val]'hGoiF = fullOuts[goi.val]'(by rw [hFullOutLen]; simpa using hgoiRaw) := by
        simp only [hFullOutsArr, List.getElem_toArray]
      rw [hB, hA, Array.getElem_toList]
      exact hVidEq.symm
    have hOutSpec := (hFullOutSpecs (fullDesc.outputs[goi.val]'hGoiF) (Array.getElem_mem_toList hGoiF)).2
    obtain ⟨tFull, htFullLu⟩ := hFullShapes (fullDesc.outputs[goi.val]'hGoiF).id (fullDesc.outputs[goi.val]'hGoiF).dims hOutSpec
    have hEvalFullEq : fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goiFull = tFull := by
      unfold MultiDagAneDesc.eval
      have hEvT : fullDesc.evalTensor xs goiFull = some tFull := by
        unfold MultiDagAneDesc.evalTensor; rw [hFullEv]; dsimp only [goiFull]
        simp only [Fin.getElem_fin]; rw [htFullLu]; simp only [↓reduceDIte]
      simp only [hEvT, Option.get_some]
    rw [hFullOutId] at htFullLu
    rw [hLuFinal, Option.some.injEq, Sigma.mk.injEq] at htFullLu
    rcases htFullLu with ⟨hDEq, hTEq⟩
    rw [hEvalFullEq]
    exact surfaceOf_heq_vc hDEq hTEq
  let targetOutSurfs : Array (Machine.Surface UInt16) :=
    Array.ofFn (n := part.outputs.size) fun goi =>
      let hGoiF : goi.val < fullDesc.outputs.size := hPartEqFull ▸ goi.isLt
      let goiFull : Fin fullDesc.outputs.size := ⟨goi.val, hGoiF⟩
      surfaceOf (fullDesc.outputs[goi.val]'hGoiF).dims (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goiFull)
  have hCollectOk : collectChainOutputs finalStageOuts part.outputs = .ok targetOutSurfs :=
    collectChainOutputs_eq_ofFn _ hOutCollect
  have hOutSz : targetOutSurfs.size = fullDesc.outputs.size := by
    simp only [targetOutSurfs, Array.size_ofFn, hPartEqFull]
  refine ⟨targetOutSurfs, hCollectOk, hOutSz, fun goi ch r col => ?_⟩
  have hGet : targetOutSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt) =
      surfaceOf (fullDesc.outputs[goi.val]'goi.isLt).dims (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goi) := by
    simp only [targetOutSurfs, Array.getElem_ofFn]
  rw [hGet]
  exact elem_surfaceOf (fullDesc.outputs[goi.val]'goi.isLt).dims _ ch r col

private theorem verifyChain_e2e_concurrent_sound_aux
    (vc : VerifiedChain)
    (fullDesc : MultiDagAneDesc)
    (hFullExt : extractMultiDagAne? vc.prog = some fullDesc) :
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : fullDesc.Inputs),
        (chainHasWStrip vc.part = true →
          ∀ (ii : Fin fullDesc.inputs.size) (ch : Fin fullDesc.inputs[ii].dims.c)
            (r : Fin fullDesc.inputs[ii].dims.h) (col : Fin fullDesc.inputs[ii].dims.w),
            isF16NaN (xs ii ch r col) = false) →
        (chainNeedsInputNeNorm vc.part = true →
          ∀ (ii : Fin fullDesc.inputs.size) (ch : Fin fullDesc.inputs[ii].dims.c)
            (r : Fin fullDesc.inputs[ii].dims.h) (col : Fin fullDesc.inputs[ii].dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (fullDesc.inputSurfaces xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = fullDesc.outputs.size),
            ∀ (goi : Fin fullDesc.outputs.size)
              (ch : Fin fullDesc.outputs[goi].dims.c)
              (r : Fin fullDesc.outputs[goi].dims.h)
              (col : Fin fullDesc.outputs[goi].dims.w),
              elem fullDesc.outputs[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (fullDesc.eval (extractMultiDagAne_valid hFullExt) xs goi ch r col) := by
  have hFacts : ValidChainFacts vc.prog vc.part fullDesc := validatePartitionedChain_elim vc.valid hFullExt
  have hFullValid := extractMultiDagAne_valid hFullExt

  -- Extract per-stage verified footprints and sound stage bridges
  obtain ⟨stageDescs, hStageExt⟩ :
      ∃ stageDescs : (i : Fin vc.part.stages.size) → MultiDagAneDesc,
        ∀ i : Fin vc.part.stages.size,
          extractMultiDagAne? vc.part.stages[i.val].slicedProgram = some (stageDescs i) :=
    ⟨fun i => Classical.choose (hFacts.stagesOk i.val i.isLt).stDesc,
     fun i => (Classical.choose_spec (hFacts.stagesOk i.val i.isLt).stDesc).1⟩
  have hStageBundle : ∀ i : Fin vc.part.stages.size,
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        StageConcurrentSpec vc.part.stages[i.val] (stageDescs i) (hStageExt i) summary fps := by
    intro i
    exact stage_concurrent_sound (hFacts.stagesOk i.val i.isLt).hwxOk (hStageExt i)
  obtain ⟨stageSummaries, stageFps, hStageSpec⟩ :
      ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
        (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
        ∀ i : Fin vc.part.stages.size,
          StageConcurrentSpec vc.part.stages[i.val] (stageDescs i) (hStageExt i) (stageSummaries i) (stageFps i) :=
    ⟨fun i => Classical.choose (hStageBundle i),
     fun i => Classical.choose (Classical.choose_spec (hStageBundle i)),
     fun i => Classical.choose_spec (Classical.choose_spec (hStageBundle i))⟩
  refine ⟨stageSummaries, stageFps, fun i => ⟨(hStageSpec i).1, (hStageSpec i).2.1, (hStageSpec i).2.2.1⟩,
    fun xs hWNonNaN hNeedNorm => ?_⟩

  -- Full pure DAG evaluation of `vc.prog` on `xs`
  rcases hFullValid with ⟨_, _, _, _, hFullInNd, _, fullSEnvFinal, hFullNodesV, hFullOutSpecs⟩
  obtain ⟨fullVEnvFinal, hFullEv, hFullShapes⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc xs) hFullNodesV

  have hFullAllNorm : chainNeedsInputNeNorm vc.part = true → EnvAllP (fun u => neNorm u = u) fullVEnvFinal := by
    intro hNeed
    have hXsN := hNeedNorm hNeed
    exact evalDagNodes_preserves_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hFullNodesV
      (initMultiDagEnv_allP fun ii ch r col => hXsN ii ch r col) hFullEv

  have hFullAllNonNaN : chainHasWStrip vc.part = true → EnvAllP (fun u => isF16NaN u = false) fullVEnvFinal := by
    intro hW
    have hXsNN := hWNonNaN hW
    exact evalDagNodes_preserves_allP (P := fun u => isF16NaN u = false) rfl
      (fun _ hu => isF16NaN_false_of_neNorm hu) hFullNodesV
      (initMultiDagEnv_allP fun ii ch r col => hXsNN ii ch r col) hFullEv

  -- Stage-by-stage deterministic execution induction
  have hStageInd : ∀ (rem i : Nat) (completed : Array (Array (Machine.Surface UInt16))),
      rem = vc.part.stages.size - i → i ≤ vc.part.stages.size →
      ChainPrefixInv vc.part fullVEnvFinal completed i →
      ∃ finalStageOuts : Array (Array (Machine.Surface UInt16)),
        ChainPrefixInv vc.part fullVEnvFinal finalStageOuts vc.part.stages.size ∧
        ∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
          (∀ s : Fin vc.part.stages.size,
            ∃ stEnd : ConcState,
              ConcTrace (stageFps s) initConcState (stageTraces[s.val]'(hTrSz.symm ▸ s.isLt)) stEnd ∧
              allDone (stageFps s).size stEnd) →
          runChainStagesConcurrent vc.part.stages (fullDesc.inputSurfaces xs) stageTraces i completed =
            .ok finalStageOuts := by
    intro rem
    induction rem with
    | zero =>
      intro i completed hrem hiLe hInv
      have hiEq : i = vc.part.stages.size := by omega
      subst hiEq
      refine ⟨completed, hInv, fun stageTraces _ _ => ?_⟩
      unfold runChainStagesConcurrent
      simp only [Nat.lt_irrefl, ↓reduceDIte]
    | succ r ih =>
      intro i completed hrem hiLe hInv
      have hiLt : i < vc.part.stages.size := by omega
      let iFin : Fin vc.part.stages.size := ⟨i, hiLt⟩
      obtain ⟨yHwx, stageInSurfs, hResolve, hStConc, hNextInv⟩ :=
        verifyChain_stage_step hFullExt xs hFacts hFullInNd hFullNodesV hFullEv
          hFullAllNorm hFullAllNonNaN i hiLt (hStageExt iFin) (hStageSpec iFin) hInv
      have hrem' : r = vc.part.stages.size - (i + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      obtain ⟨finalStageOuts, hFinalInv, hRestRun⟩ :=
        ih (i + 1) (completed.push (unpackStageOutputs vc.part.stages[i] yHwx)) hrem' (by omega) hNextInv
      refine ⟨finalStageOuts, hFinalInv, fun stageTraces hTrSz hTrs => ?_⟩
      unfold runChainStagesConcurrent
      simp only [hiLt, ↓reduceDIte]
      have hTrGet : stageTraces[i]? = some (stageTraces[i]'(hTrSz.symm ▸ hiLt)) :=
        getElem?_pos stageTraces i (hTrSz.symm ▸ hiLt)
      rw [hTrGet, hResolve, (hStageSpec iFin).1]; dsimp only
      obtain ⟨stEnd, hConcTr, hDone⟩ := hTrs iFin
      have hRunI := hStConc (stageTraces[i]'(hTrSz.symm ▸ hiLt)) stEnd hConcTr hDone
      rw [hRunI]; dsimp only
      exact hRestRun stageTraces hTrSz hTrs

  -- Instantiate stage induction from `i = 0, completed = #[]`
  obtain ⟨finalStageOuts, hFinalInv, hStagesRun⟩ :=
    hStageInd vc.part.stages.size 0 #[] (Nat.sub_zero _) (Nat.zero_le _)
      ⟨rfl, fun _ hs => absurd hs (Nat.not_lt_zero _)⟩

  obtain ⟨targetOutSurfs, hCollectOk, hOutSz, hElems⟩ :=
    verifyChain_collect_outputs hFullExt xs hFacts hFullEv hFullShapes hFullOutSpecs hFinalInv
  refine ⟨targetOutSurfs, fun stageTraces hTrSz hTrs => ?_, hOutSz, hElems⟩
  unfold runChainConcurrent
  have hNeF : (stageTraces.size != vc.part.stages.size) = false := by
    simp [hTrSz]
  simp only [hNeF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  rw [hStagesRun stageTraces hTrSz hTrs]
  exact hCollectOk

/-- End-to-End Multi-Stage Concurrent Chain Soundness:
    For any sealed `vc : VerifiedChain` and any `hProg : MultiDagAneProgram vc.prog`:
    1. Every stage `i` parses cleanly via `validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info`
       and has independently verified footprints `(stageSummaries i, stageFps i)`
       satisfying `verifyHwxTasksWithFootprints ... true = .ok (stageSummaries i, stageFps i)`
       and `ScratchDepDistFresh (stageFps i)`.
    2. For any whole-graph inputs `xs` (under the minimal non-NaN hypothesis when some stage is
       W-stripped and the minimal `neNorm` hypothesis when some graph-input-reading stage requires
       it), executing `runChainConcurrent` over ANY complete per-stage concurrent hardware traces
       permitted by `stageFps` deterministically yields `outSurfs` agreeing bit-for-bit with
       `multiDagAneSem vc.prog hProg xs` on every output and every coordinate. -/
theorem verifyChain_e2e_concurrent_sound
    (vc : VerifiedChain)
    (hProg : MultiDagAneProgram vc.prog) :
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : MultiDagAneInputs vc.prog hProg),
        (chainHasWStrip vc.part = true → MultiDagInputsNonNaN vc.prog hProg xs) →
        (chainNeedsInputNeNorm vc.part = true → MultiDagInputsNeNorm vc.prog hProg xs) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (multiDagAneInputSurfaces vc.prog hProg xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = (multiDagAneOuts vc.prog hProg).size),
            ∀ (goi : Fin (multiDagAneOuts vc.prog hProg).size)
              (ch : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.c)
              (r : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.h)
              (col : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.w),
              elem (multiDagAneOuts vc.prog hProg)[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (multiDagAneSem vc.prog hProg xs goi ch r col) :=
  verifyChain_e2e_concurrent_sound_aux vc (multiDagAneDesc vc.prog hProg) (Option.some_get hProg).symm

/-- Frozen specification form of `verifyChain_e2e_concurrent_sound`. -/
theorem verifyChain_e2e_concurrent_spec : Vane.Spec.S_verifyChain_e2e_concurrent :=
  verifyChain_e2e_concurrent_sound

private def dagNormedAfter (normed : List ValueId) : List DagAneNode → List ValueId
  | [] => normed
  | nd :: rest =>
    match nd with
    | .reshape inId outId inD outD false =>
      if inD == outD then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagNormedAfter normed' rest
      else
        dagNormedAfter (outId :: normed) rest
    | .transpose inId outId _ _ perm =>
      if perm == #[0, 1, 2, 3] then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagNormedAfter normed' rest
      else
        dagNormedAfter (outId :: normed) rest
    | _ => dagNormedAfter (nd.outId :: normed) rest

private theorem dagNormedAfter_sub (normed : List ValueId) (nodes : List DagAneNode) :
    ∀ v ∈ normed, v ∈ dagNormedAfter normed nodes := by
  induction nodes generalizing normed with
  | nil => intro v hv; exact hv
  | cons nd rest ih =>
    intro v hv
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih _ v (List.mem_cons_of_mem _ hv)
      | false =>
        unfold dagNormedAfter
        by_cases hEq : inD == outD
        · simp only [hEq, ↓reduceIte]
          by_cases hC : normed.contains inId
          · simp only [hC, ↓reduceIte]; exact ih _ v (List.mem_cons_of_mem _ hv)
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]; exact ih _ v hv
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          exact ih _ v (List.mem_cons_of_mem _ hv)
    | transpose inId outId inD outD perm =>
      unfold dagNormedAfter
      by_cases hEq : perm == #[0, 1, 2, 3]
      · simp only [hEq, ↓reduceIte]
        by_cases hC : normed.contains inId
        · simp only [hC, ↓reduceIte]; exact ih _ v (List.mem_cons_of_mem _ hv)
        · simp only [hC, Bool.false_eq_true, ↓reduceIte]; exact ih _ v hv
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        exact ih _ v (List.mem_cons_of_mem _ hv)
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | cSlice _ _ _ _ _ | cConcat _ _ _ _ | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _
    | matmulTr _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _
    | constAnchor _ _ _ | slice4D _ _ _ _ _ _ _ _ _ | hwConcat _ _ _ _ _ =>
      exact ih _ v (List.mem_cons_of_mem _ hv)

private theorem dagOutputsUncondNorm_step (m normed stOuts outIds : List ValueId)
    (stNodes rest : List DagAneNode)
    (hSub : ∀ v ∈ m, v ∈ normed)
    (hU : dagOutputsUncondNorm m stOuts stNodes = true) :
    dagNormFreeAux normed outIds (stNodes ++ rest) =
      dagNormFreeAux (dagNormedAfter normed stNodes) outIds rest ∧
    ∀ o ∈ stOuts, o ∈ dagNormedAfter normed stNodes := by
  induction stNodes generalizing m normed with
  | nil =>
    unfold dagOutputsUncondNorm at hU
    refine ⟨rfl, fun o ho => ?_⟩
    have hCm := List.all_eq_true.mp hU o ho
    exact hSub o (by simpa [List.contains_eq_mem] using hCm)
  | cons nd tl ih =>
    have hConsSub : ∀ (x : ValueId), ∀ v ∈ x :: m, v ∈ x :: normed := fun x v hv =>
      (List.mem_cons.mp hv).elim (fun h => h ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (hSub v h))
    have hInNorm : ∀ v, m.contains v = true → normed.contains v = true := fun v hv => by
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hv ⊢
      exact hSub v hv
    have hAllNorm : ∀ vs : List ValueId, vs.all (m.contains ·) = true → vs.all (normed.contains ·) = true :=
      fun vs hvs => List.all_eq_true.mpr fun v hv => hInNorm v (List.all_eq_true.mp hvs v hv)
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU
      | false =>
        unfold dagOutputsUncondNorm at hU
        rw [List.cons_append, dagNormFreeAux, dagNormedAfter]
        by_cases hEq : (inD == outD) = true
        · simp only [hEq, ↓reduceIte] at hU ⊢
          by_cases hCm : m.contains inId = true
          · have hCn := hInNorm inId hCm
            simp only [hCm, hCn, ↓reduceIte] at hU ⊢
            exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU
          · have hCmF : m.contains inId = false := Bool.eq_false_iff.mpr hCm
            simp only [hCmF, Bool.false_eq_true, ↓reduceIte] at hU
            by_cases hCn : normed.contains inId = true
            · simp only [hCn, ↓reduceIte]
              exact ih m (outId :: normed) (fun v hv => List.mem_cons_of_mem _ (hSub v hv)) hU
            · have hCnF : normed.contains inId = false := Bool.eq_false_iff.mpr hCn
              simp only [hCnF, Bool.false_eq_true, ↓reduceIte]
              exact ih m normed hSub hU
        · have hEqF : (inD == outD) = false := Bool.eq_false_iff.mpr hEq
          simp only [hEqF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hU ⊢
          simp only [hInNorm inId hU.1, Bool.true_and]
          exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | transpose inId outId inD outD perm =>
      unfold dagOutputsUncondNorm at hU
      rw [List.cons_append, dagNormFreeAux, dagNormedAfter]
      by_cases hEq : (perm == #[0, 1, 2, 3]) = true
      · simp only [hEq, ↓reduceIte] at hU ⊢
        by_cases hCm : m.contains inId = true
        · have hCn := hInNorm inId hCm
          simp only [hCm, hCn, ↓reduceIte] at hU ⊢
          exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU
        · have hCmF : m.contains inId = false := Bool.eq_false_iff.mpr hCm
          simp only [hCmF, Bool.false_eq_true, ↓reduceIte] at hU
          by_cases hCn : normed.contains inId = true
          · simp only [hCn, ↓reduceIte]
            exact ih m (outId :: normed) (fun v hv => List.mem_cons_of_mem _ (hSub v hv)) hU
          · have hCnF : normed.contains inId = false := Bool.eq_false_iff.mpr hCn
            simp only [hCnF, Bool.false_eq_true, ↓reduceIte]
            exact ih m normed hSub hU
      · have hEqF : (perm == #[0, 1, 2, 3]) = false := Bool.eq_false_iff.mpr hEq
        simp only [hEqF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hU ⊢
        simp only [hInNorm inId hU.1, Bool.true_and]
        exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | cSlice inId outId inD outD cStart =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInNorm inId hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | cConcat inIds outId inD outD =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllNorm inIds hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInNorm inId hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | hwConcat inIds outId inD outD ax =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllNorm inIds hU.1, Bool.true_and]
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | matmulJoin inIds outId heads totalM n sliceMs =>
      unfold dagOutputsUncondNorm at hU
      simp only [Bool.and_eq_true] at hU
      exact ih (outId :: m) (outId :: normed) (hConsSub outId) hU.2
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
    | neMatmul _ _ _ _ _ _ _ _ _ _ | constAnchor _ _ _ =>
      exact ih (_ :: m) (_ :: normed) (hConsSub _) hU

private theorem dagNodesValid_normed_step
    {sEnv sEnvF : List (ValueId × TensorDims)}
    {normed outIds : List ValueId} {stNodes rest : List DagAneNode}
    (hV : DagNodesValid sEnv stNodes sEnvF)
    (hCov : ∀ v d, lookupShape sEnv v = some d → v ∈ normed) :
    dagNormFreeAux normed outIds (stNodes ++ rest) =
      dagNormFreeAux (dagNormedAfter normed stNodes) outIds rest ∧
    ∀ v d, lookupShape sEnvF v = some d → v ∈ dagNormedAfter normed stNodes := by
  induction stNodes generalizing sEnv normed with
  | nil =>
    cases hV
    exact ⟨rfl, hCov⟩
  | cons nd tl ih =>
    rcases hV with ⟨hNdV, hRestV⟩
    have hCovCons : ∀ v d, lookupShape ((nd.outId, nd.outDims) :: sEnv) v = some d → v ∈ nd.outId :: normed := by
      intro v d hLu
      unfold lookupShape at hLu
      by_cases hEq : (nd.outId == v) = true
      · exact (beq_iff_eq.mp hEq) ▸ List.mem_cons_self
      · have hF : (nd.outId == v) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        exact List.mem_cons_of_mem _ (hCov v d hLu)
    have hZipAll : ∀ {inIds : List ValueId} {inDs : List TensorDims},
        inIds.length = inDs.length →
        (∀ p ∈ inIds.zip inDs, lookupShape sEnv p.1 = some p.2) →
        inIds.all (normed.contains ·) = true := by
      intro inIds inDs hLen hAll
      refine List.all_eq_true.mpr fun v hv => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hkD : k < inDs.length := hLen ▸ hk
      have hMemZip : (inIds[k]'hk, inDs[k]'hkD) ∈ inIds.zip inDs := by
        have hZipLt : k < (inIds.zip inDs).length := by simp only [List.length_zip]; omega
        have hGet : (inIds.zip inDs)[k]'hZipLt = (inIds[k]'hk, inDs[k]'hkD) := List.getElem_zip
        exact hGet ▸ List.getElem_mem hZipLt
      have hVIn := hCov _ _ (hAll _ hMemZip)
      simpa [List.contains_eq_mem] using hVIn
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih hRestV hCovCons
      | false =>
        have hInMem : normed.contains inId = true := by
          simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
        rw [List.cons_append, dagNormFreeAux, dagNormedAfter]
        by_cases hEq : (inD == outD) = true
        · simp only [hEq, hInMem, ↓reduceIte]
          exact ih hRestV hCovCons
        · have hF : (inD == outD) = false := Bool.eq_false_iff.mpr hEq
          simp only [hF, hInMem, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          exact ih hRestV hCovCons
    | transpose inId outId inD outD perm =>
      have hInMem : normed.contains inId = true := by
        simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
      rw [List.cons_append, dagNormFreeAux, dagNormedAfter]
      by_cases hEq : (perm == #[0, 1, 2, 3]) = true
      · simp only [hEq, hInMem, ↓reduceIte]
        exact ih hRestV hCovCons
      · have hF : (perm == #[0, 1, 2, 3]) = false := Bool.eq_false_iff.mpr hEq
        simp only [hF, hInMem, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        exact ih hRestV hCovCons
    | cSlice inId outId inD outD cStart =>
      have hInMem : normed.contains inId = true := by
        simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInMem, Bool.true_and]
      exact ih hRestV hCovCons
    | cConcat inIds outId inDs outD =>
      have hAllMem : inIds.all (normed.contains ·) = true :=
        hZipAll hNdV.2.2.2.2.2.1 (fun p hp => (hNdV.2.2.2.2.2.2.1 p hp).1)
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllMem, Bool.true_and]
      exact ih hRestV hCovCons
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      have hInMem : normed.contains inId = true := by
        simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
      rw [List.cons_append, dagNormFreeAux]
      simp only [hInMem, Bool.true_and]
      exact ih hRestV hCovCons
    | hwConcat inIds outId inDs outD ax =>
      have hAllMem : inIds.all (normed.contains ·) = true :=
        hZipAll hNdV.2.2.2.2.2.2.1 (fun p hp => (hNdV.2.2.2.2.2.2.2.1 p hp).1)
      rw [List.cons_append, dagNormFreeAux]
      simp only [hAllMem, Bool.true_and]
      exact ih hRestV hCovCons
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
    | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ | constAnchor _ _ _ =>
      exact ih hRestV hCovCons

private theorem list_drop_eq_extract_append_drop {α : Type} (a : Array α) {lo hi : Nat}
    (hLoHi : lo ≤ hi) (hHiLe : hi ≤ a.size) :
    a.toList.drop lo = (a.extract lo hi).toList ++ a.toList.drop hi := by
  have hExtLen : (a.extract lo hi).toList.length = hi - lo := by
    simp only [Array.length_toList, Array.size_extract]; omega
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_append, hExtLen, Array.length_toList]; omega
  · intro idx h1 h2
    simp only [List.getElem_drop, Array.getElem_toList]
    by_cases hlt : idx < hi - lo
    · rw [List.getElem_append_left (by omega)]
      simp only [Array.getElem_toList, Array.getElem_extract]
    · rw [List.getElem_append_right (by omega)]
      simp only [hExtLen, List.getElem_drop, Array.getElem_toList]
      congr 1; omega

private theorem dagNormedAfter_append (normed : List ValueId) (l1 l2 : List DagAneNode) :
    dagNormedAfter normed (l1 ++ l2) = dagNormedAfter (dagNormedAfter normed l1) l2 := by
  induction l1 generalizing normed with
  | nil => rfl
  | cons nd rest ih =>
    rw [List.cons_append]
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih _
      | false =>
        by_cases hEq : (inD == outD) = true
        · rw [dagNormedAfter, dagNormedAfter]; simp only [hEq, ↓reduceIte]; exact ih _
        · have hF : (inD == outD) = false := Bool.eq_false_iff.mpr hEq
          rw [dagNormedAfter, dagNormedAfter]; simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact ih _
    | transpose inId outId inD outD perm =>
      by_cases hEq : (perm == #[0, 1, 2, 3]) = true
      · rw [dagNormedAfter, dagNormedAfter]; simp only [hEq, ↓reduceIte]; exact ih _
      · have hF : (perm == #[0, 1, 2, 3]) = false := Bool.eq_false_iff.mpr hEq
        rw [dagNormedAfter, dagNormedAfter]; simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact ih _
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | cSlice _ _ _ _ _ | cConcat _ _ _ _ | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _
    | matmulTr _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _
    | constAnchor _ _ _ | slice4D _ _ _ _ _ _ _ _ _ | hwConcat _ _ _ _ _ =>
      exact ih _

private theorem lookupShape_dagInputShapeEnv_mem (inps : List DagAneInput)
    {v : ValueId} {d : TensorDims} (h : lookupShape (dagInputShapeEnv inps) v = some d) :
    ∃ inp ∈ inps, inp.id = v := by
  induction inps with
  | nil => unfold dagInputShapeEnv lookupShape at h; cases h
  | cons hd tl ih =>
    unfold dagInputShapeEnv lookupShape at h
    by_cases hEq : (hd.id == v) = true
    · exact ⟨hd, List.mem_cons_self, beq_iff_eq.mp hEq⟩
    · have hF : (hd.id == v) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨inp, hMem, hId⟩ := ih h
      exact ⟨inp, List.mem_cons_of_mem _ hMem, hId⟩

/-- Any sealed `VerifiedChain` whose whole-graph `MultiDagAneDesc` requires `neNorm`-normalized raw
    inputs (`needsInputNeNorm = true`) also has `chainNeedsInputNeNorm vc.part = true`. -/
theorem verifiedChain_needsInputNeNorm_implies_chainNeedsInputNeNorm
    (vc : VerifiedChain) (hProg : MultiDagAneProgram vc.prog) :
    (multiDagAneDesc vc.prog hProg).needsInputNeNorm = true →
    chainNeedsInputNeNorm vc.part = true := by
  intro hNeed
  cases hChain : chainNeedsInputNeNorm vc.part with
  | true => rfl
  | false =>
    exfalso
    let fullDesc := multiDagAneDesc vc.prog hProg
    have hFullExt : extractMultiDagAne? vc.prog = some fullDesc := (Option.some_get hProg).symm
    have hFacts := validatePartitionedChain_elim vc.valid hFullExt
    obtain ⟨_, fullDNodes, _, fullOuts, _, hFullNds, hFullOuts, _, hFullNdsArr, hFullOutsArr⟩ :=
      extractMultiDagAne_components hFullExt
    have hFullNdLen : fullDNodes.length = vc.prog.graph.nodes.toList.length :=
      (extractDagNodes_getElem hFullNds).1
    have hFullNodesSz : fullDesc.nodes.size = vc.prog.graph.nodes.size := by
      rw [hFullNdsArr, List.size_toArray, hFullNdLen, Array.length_toList]
    have hStageInd : ∀ (i : Nat), (hiLe : i ≤ vc.part.stages.size) →
        let cutIdx := if hLt : i < vc.part.stages.size then (vc.part.stages[i]'hLt).startIdx else fullDesc.nodes.size
        let pref := fullDesc.nodes.toList.take cutIdx
        let normed := dagNormedAfter [] pref
        dagNormFreeAux [] (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux normed (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop cutIdx) ∧
        ∀ (s : Nat) (hs : s < i) (hsP : s < vc.part.stages.size) (oi : Nat) (hoi : oi < (vc.part.stages[s]'hsP).outputs.size),
          ((vc.part.stages[s]'hsP).outputs[oi]'hoi).vid ∈ normed := by
      intro i
      induction i with
      | zero =>
        intro _
        have h0Lt : 0 < vc.part.stages.size := by have := hFacts.stagesNonEmpty; omega
        have hCut0 : (if hLt : 0 < vc.part.stages.size then (vc.part.stages[0]'hLt).startIdx else fullDesc.nodes.size) = 0 := by
          simp only [h0Lt, ↓reduceDIte]; exact hFacts.startZero
        show dagNormFreeAux [] (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux (dagNormedAfter [] (fullDesc.nodes.toList.take _)) (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop _) ∧ _
        rw [hCut0]
        exact ⟨by simp [dagNormedAfter], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hkSuccLe
        have hkLt : k < vc.part.stages.size := by omega
        obtain ⟨hFreeK, hOutK⟩ := ih (Nat.le_of_succ_le hkSuccLe)
        simp only [hkLt, ↓reduceDIte] at hFreeK hOutK
        let st := vc.part.stages[k]'hkLt
        have hStFacts := hFacts.stagesOk k hkLt
        obtain ⟨stDesc, hStExt, hStNodesEq⟩ := hStFacts.stDesc
        have hCutNext : (if hLt : k + 1 < vc.part.stages.size then (vc.part.stages[k + 1]'hLt).startIdx else fullDesc.nodes.size) =
            st.endIdx := by
          by_cases hNext : k + 1 < vc.part.stages.size
          · simp only [hNext, ↓reduceDIte]; exact (hStFacts.contiguous hNext).symm
          · simp only [hNext, ↓reduceDIte]
            have hkLast : k = vc.part.stages.size - 1 := by omega
            have hEnd := hFacts.endFull
            have hStEq : st = vc.part.stages[vc.part.stages.size - 1]'(by omega) := by
              simp only [st, hkLast]
            rw [hStEq]
            exact hFullNodesSz.trans hEnd.symm
        show dagNormFreeAux [] (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux (dagNormedAfter [] (fullDesc.nodes.toList.take _)) (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop _) ∧ _
        rw [hCutNext]
        have hTakeSplit : fullDesc.nodes.toList.take st.endIdx =
            fullDesc.nodes.toList.take st.startIdx ++ stDesc.nodes.toList := by
          rw [hStNodesEq]
          exact list_take_add_extract fullDesc.nodes (Nat.le_of_lt hStFacts.startLtEnd)
            (hFullNodesSz.symm ▸ hStFacts.endLeNodes)
        have hNormedNext : dagNormedAfter [] (fullDesc.nodes.toList.take st.endIdx) =
            dagNormedAfter (dagNormedAfter [] (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList := by
          rw [hTakeSplit, dagNormedAfter_append]
        have hDropSplit : fullDesc.nodes.toList.drop st.startIdx =
            stDesc.nodes.toList ++ fullDesc.nodes.toList.drop st.endIdx := by
          rw [hStNodesEq]
          exact list_drop_eq_extract_append_drop fullDesc.nodes (Nat.le_of_lt hStFacts.startLtEnd)
            (hFullNodesSz.symm ▸ hStFacts.endLeNodes)
        rw [hDropSplit] at hFreeK
        obtain ⟨hStOutSz, hStOutDims⟩ := stage_outputs_dims_match hkLt hFullExt hStFacts hStExt
        have hStepBoth :
            dagNormFreeAux (dagNormedAfter [] (fullDesc.nodes.toList.take st.startIdx))
              (fullDesc.outputs.toList.map (·.id))
              (stDesc.nodes.toList ++ fullDesc.nodes.toList.drop st.endIdx) =
            dagNormFreeAux (dagNormedAfter (dagNormedAfter [] (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList)
              (fullDesc.outputs.toList.map (·.id))
              (fullDesc.nodes.toList.drop st.endIdx) ∧
            ∀ (oi : Nat) (hoi : oi < st.outputs.size),
              (st.outputs[oi]'hoi).vid ∈
                dagNormedAfter (dagNormedAfter [] (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList := by
          have hStFalse := array_any_false_elim hChain hkLt
          simp only [Bool.and_eq_false_iff] at hStFalse
          rcases hStFalse with hNoG | hUncond
          · have hStValid := extractMultiDagAne_valid hStExt
            rcases hStValid with ⟨_, _, _, _, _, _, stEnvF, hStNodesV, hStOutProps⟩
            obtain ⟨stInps, _, _, _, hStInps, _, _, hStInpsArr, _, _⟩ :=
              extractMultiDagAne_components hStExt
            obtain ⟨hStInLen, hStInAt⟩ := extractDagInputs_getElem hStInps
            have hInRefProps := validateStageInputRefsAux_elim hStFacts.inRefsOk
            have hCov : ∀ v d, lookupShape (dagInputShapeEnv stDesc.inputs.toList) v = some d →
                v ∈ dagNormedAfter [] (fullDesc.nodes.toList.take st.startIdx) := by
              intro v d hLu
              obtain ⟨inp, hInpMem, hInpId⟩ := lookupShape_dagInputShapeEnv_mem stDesc.inputs.toList hLu
              obtain ⟨j, hjLt, hInpAt⟩ := List.getElem_of_mem hInpMem
              have hjRaw : j < st.slicedProgram.graph.inputs.toList.length := by
                have hLenEq : stDesc.inputs.toList.length = st.slicedProgram.graph.inputs.toList.length := by
                  simpa [hStInpsArr] using hStInLen
                omega
              have hjRawArr : j < st.slicedProgram.graph.inputs.size := by simpa using hjRaw
              have hjRef : j < st.inputRefs.size := hStFacts.inSizeEq ▸ hjRawArr
              have hVId : v = (st.slicedProgram.graph.inputs[j]'hjRawArr).1 := by
                have hAt := (hStInAt j hjRaw).1
                have hGetEq : stDesc.inputs.toList[j]'hjLt = stInps[j]'(hStInLen.symm ▸ hjRaw) := by
                  simp [hStInpsArr]
                rw [← hInpId, ← hInpAt, hGetEq, hAt]
                rfl
              have hRefJ := hInRefProps j hjRef hjRawArr
              cases hRef : st.inputRefs[j]'hjRef with
              | graphInput gi =>
                have hHasG : stageHasGraphInput st = true := by
                  unfold stageHasGraphInput
                  exact array_any_true_of_elem hjRef (by simp [hRef])
                rw [hHasG] at hNoG; cases hNoG
              | stageOutput srcStage srcOut =>
                rw [hRef] at hRefJ
                obtain ⟨hSrcLt, hSrcSz, hSrcOutLt, hVidEq, _⟩ := hRefJ
                rw [hVId, hVidEq]
                exact hOutK srcStage hSrcLt hSrcSz srcOut hSrcOutLt
            obtain ⟨hStepFree, hStepEnv⟩ := dagNodesValid_normed_step hStNodesV hCov
            refine ⟨hStepFree, fun oi hoi => ?_⟩
            have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
            have hOutIdEq := (hStOutDims oi hoiD).1
            have hOutShape := (hStOutProps (stDesc.outputs[oi]'hoiD) (Array.getElem_mem_toList hoiD)).2
            rw [← hOutIdEq]
            exact hStepEnv _ _ hOutShape
          · rw [hStExt] at hUncond; dsimp only at hUncond
            have hUncondT : dagOutputsUncondNorm [] (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
              cases hU : dagOutputsUncondNorm [] (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
              | true => rfl
              | false => rw [hU] at hUncond; cases hUncond
            obtain ⟨hStepFree, hStepOuts⟩ :=
              dagOutputsUncondNorm_step [] (dagNormedAfter [] (fullDesc.nodes.toList.take st.startIdx))
                (stDesc.outputs.toList.map (·.id)) (fullDesc.outputs.toList.map (·.id))
                stDesc.nodes.toList (fullDesc.nodes.toList.drop st.endIdx)
                (fun _ h => by cases h) hUncondT
            refine ⟨hStepFree, fun oi hoi => ?_⟩
            have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
            have hOutIdEq := (hStOutDims oi hoiD).1
            have hMemMap : (stDesc.outputs[oi]'hoiD).id ∈ stDesc.outputs.toList.map (·.id) :=
              List.mem_map.mpr ⟨stDesc.outputs[oi]'hoiD, Array.getElem_mem_toList hoiD, rfl⟩
            rw [← hOutIdEq]
            exact hStepOuts _ hMemMap
        rw [hNormedNext]
        refine ⟨hFreeK.trans hStepBoth.1, fun s hs hsP oi hoi => ?_⟩
        by_cases hsk : s < k
        · exact dagNormedAfter_sub _ _ _ (hOutK s hsk hsP oi hoi)
        · have hsEq : s = k := by omega
          subst hsEq
          exact hStepBoth.2 oi hoi
    obtain ⟨hFreeEnd, hOutEnd⟩ := hStageInd vc.part.stages.size (Nat.le_refl _)
    simp only [Nat.lt_irrefl, ↓reduceDIte] at hFreeEnd hOutEnd
    have hDropNil : fullDesc.nodes.toList.drop fullDesc.nodes.size = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hDropNil] at hFreeEnd
    change dagNormFreeAux [] (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
      (fullDesc.outputs.toList.map (·.id)).all
        (fun id => (dagNormedAfter [] (fullDesc.nodes.toList.take fullDesc.nodes.size)).contains id) at hFreeEnd
    obtain ⟨hFullOutLen, hFullOutAt⟩ := extractDagOutputs_getElem hFullOuts
    have hAllIn : (fullDesc.outputs.toList.map (·.id)).all
        (fun id => (dagNormedAfter [] (fullDesc.nodes.toList.take fullDesc.nodes.size)).contains id) = true := by
      refine List.all_eq_true.mpr fun v hv => ?_
      simp only [List.contains_eq_mem, decide_eq_true_eq]
      rw [List.mem_map] at hv
      rcases hv with ⟨outD, hOutMem, rfl⟩
      obtain ⟨goi, hGoiLt, hOutAt⟩ := List.getElem_of_mem hOutMem
      have hGoiRaw : goi < vc.prog.graph.outputs.toList.length := by
        have hLenEq : fullDesc.outputs.toList.length = vc.prog.graph.outputs.toList.length := by
          simpa [hFullOutsArr] using hFullOutLen
        omega
      have hGoiRawArr : goi < vc.prog.graph.outputs.size := by simpa using hGoiRaw
      have hGoiPart : goi < vc.part.outputs.size := hFacts.outSizeEq.symm ▸ hGoiRawArr
      have hIdEq : outD.id = vc.prog.graph.outputs[goi]'hGoiRawArr := by
        have hGetEq : fullDesc.outputs.toList[goi]'hGoiLt = fullOuts[goi]'(hFullOutLen.symm ▸ hGoiRaw) := by
          simp [hFullOutsArr]
        rw [← hOutAt, hGetEq, hFullOutAt goi hGoiRaw]
        rfl
      obtain ⟨hSrcSz, hSrcOutLt, hVidEq⟩ := hFacts.chainOutsOk goi hGoiRawArr hGoiPart
      rw [hIdEq, ← hVidEq]
      exact hOutEnd _ hSrcSz hSrcSz _ hSrcOutLt
    rw [hAllIn] at hFreeEnd
    have hNeedFalse : fullDesc.needsInputNeNorm = false := by
      unfold MultiDagAneDesc.needsInputNeNorm dagNeedsInputNeNorm
      rw [hFreeEnd]; rfl
    exact absurd (hNeedFalse.symm.trans hNeed) (by decide)

/-- Direct corollary for `compileVerifiedPartitionedAneProgramWithMaxTasks`: any `vc` returned by
    `compileVerifiedPartitionedAneProgramWithMaxTasks prog mode stripMode allowW maxTasks? = .ok vc`
    executes bit-for-bit identically to `multiDagAneSem prog hProg xs` across all valid concurrent traces. -/
theorem compileVerifiedPartitionedAneProgramWithMaxTasks_e2e_concurrent_sound
    (prog : AneProgram) (mode : PartitionMode) (stripMode : StripMode) (allowW : Bool)
    (maxTasks? : Option Nat)
    (vc : VerifiedChain)
    (hComp : compileVerifiedPartitionedAneProgramWithMaxTasks prog mode stripMode allowW maxTasks? = .ok vc)
    (hProg : MultiDagAneProgram prog) :
    vc.prog = prog ∧
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : MultiDagAneInputs prog hProg),
        (chainHasWStrip vc.part = true → MultiDagInputsNonNaN prog hProg xs) →
        (chainNeedsInputNeNorm vc.part = true → MultiDagInputsNeNorm prog hProg xs) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (multiDagAneInputSurfaces prog hProg xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = (multiDagAneOuts prog hProg).size),
            ∀ (goi : Fin (multiDagAneOuts prog hProg).size)
              (ch : Fin (multiDagAneOuts prog hProg)[goi].dims.c)
              (r : Fin (multiDagAneOuts prog hProg)[goi].dims.h)
              (col : Fin (multiDagAneOuts prog hProg)[goi].dims.w),
              elem (multiDagAneOuts prog hProg)[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (multiDagAneSem prog hProg xs goi ch r col) := by
  unfold compileVerifiedPartitionedAneProgramWithMaxTasks at hComp
  refine eb_ok hComp fun part _ hSeal => ?_
  unfold verifyAndSealChain at hSeal
  split at hSeal
  · cases hSeal
    exact ⟨rfl, verifyChain_e2e_concurrent_sound ⟨prog, part, _⟩ hProg⟩
  · cases hSeal

/-- Direct corollary for `compileVerifiedPartitionedAneProgram`: any `vc` returned by
    `compileVerifiedPartitionedAneProgram prog mode stripMode allowW = .ok vc` executes
    bit-for-bit identically to `multiDagAneSem prog hProg xs` across all valid concurrent traces. -/
theorem compileVerifiedPartitionedAneProgram_e2e_concurrent_sound
    (prog : AneProgram) (mode : PartitionMode) (stripMode : StripMode) (allowW : Bool)
    (vc : VerifiedChain)
    (hComp : compileVerifiedPartitionedAneProgram prog mode stripMode allowW = .ok vc)
    (hProg : MultiDagAneProgram prog) :
    vc.prog = prog ∧
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : MultiDagAneInputs prog hProg),
        (chainHasWStrip vc.part = true → MultiDagInputsNonNaN prog hProg xs) →
        (chainNeedsInputNeNorm vc.part = true → MultiDagInputsNeNorm prog hProg xs) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (multiDagAneInputSurfaces prog hProg xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = (multiDagAneOuts prog hProg).size),
            ∀ (goi : Fin (multiDagAneOuts prog hProg).size)
              (ch : Fin (multiDagAneOuts prog hProg)[goi].dims.c)
              (r : Fin (multiDagAneOuts prog hProg)[goi].dims.h)
              (col : Fin (multiDagAneOuts prog hProg)[goi].dims.w),
              elem (multiDagAneOuts prog hProg)[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (multiDagAneSem prog hProg xs goi ch r col) :=
  compileVerifiedPartitionedAneProgramWithMaxTasks_e2e_concurrent_sound
    prog mode stripMode allowW none vc hComp hProg

private theorem e2e_core_to_chain_concurrent_sound_aux
    (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (vc : VerifiedChain)
    (hLower : lowerCoreToAne g opts = .ok vc.prog) :
    ∃ (hCore : MultiCoreDagGraph g)
      (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (chainHasWStrip vc.part = true → EnvNonNaN env) →
        (((multiCoreDagDesc g hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16))
          (outSurfs : Array (Machine.Surface UInt16)),
          multiCoreInputSurfaces g hCore env = some inSurfs ∧
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part inSurfs stageTraces = .ok outSurfs) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size)
            (hOutSz : outSurfs.size = (multiCoreDagOuts g hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
              let outSpec := (multiCoreDagOuts g hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elem outSpec.dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  have hCore := lowerCoreToAne_strict_multiCoreDag g opts vc.prog hLower
  obtain ⟨hDag, hOutSzA, hDims, _, hLow⟩ := lowerCoreToAne_multi_sound g opts vc.prog hCore hLower
  obtain ⟨stageSummaries, stageFps, hStageVer, hChainRun⟩ := verifyChain_e2e_concurrent_sound vc hDag
  refine ⟨hCore, stageSummaries, stageFps, hStageVer, fun env ysCore hNonNaN hNeNorm hEval => ?_⟩
  obtain ⟨xs, hLen, hSurfs, hNonNaNxs, hNeNormXs, hOutAll⟩ :=
    hLow env ysCore (fun hC => hNeNorm (by simp [hC])) hEval
  obtain ⟨outSurfs, hRun, hOutSz, hElems⟩ :=
    hChainRun xs (fun hW => hNonNaNxs (hNonNaN hW)) (fun hN => hNeNormXs (hNeNorm (by simp [hN])))
  refine ⟨multiDagAneInputSurfaces vc.prog hDag xs, outSurfs, hSurfs, hRun, hLen,
    hOutSz.trans hOutSzA, fun oi => ?_⟩
  obtain ⟨hsh, hCoreElem⟩ := hOutAll oi
  refine ⟨hsh, fun ch r col => ?_⟩
  let oiA : Fin (multiDagAneOuts vc.prog hDag).size := ⟨oi.val, hOutSzA.symm ▸ oi.isLt⟩
  have hDimOi : (multiDagAneOuts vc.prog hDag)[oiA].dims = (multiCoreDagOuts g hCore)[oi].dims := hDims oi
  have h1 := hElems oiA ⟨ch.val, hDimOi.symm ▸ ch.isLt⟩ ⟨r.val, hDimOi.symm ▸ r.isLt⟩ ⟨col.val, hDimOi.symm ▸ col.isLt⟩
  rw [← elem_cast_vc hDimOi.symm _ ch r col]
  exact h1.trans (congrArg some (hCoreElem ch r col))

/-- Unbroken End-to-End CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` →
    Sealed Multi-Stage Chain → `runChainConcurrent` Soundness:
    For ANY `WellFormed g0`, letting `g2 := viewSimplify (dce g0) fuel` lowered via
    `lowerCoreToAne g2 opts = .ok prog` and sealed into ANY verified multi-stage chain
    `vc : VerifiedChain` (`vc.prog = prog`), running `runChainConcurrent` on ANY complete
    per-stage concurrent hardware traces permitted by `verifyHwxTasksWithFootprints` produces
    exact bit-for-bit `evalCoreFp16Outputs g0 env` on every output tensor and every coordinate. -/
theorem e2e_core_to_chain_concurrent_sound
    (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (prog : AneProgram) (vc : VerifiedChain)
    (hwf0 : WellFormed g0) :
    let g2 := viewSimplify (dce g0) fuel
    lowerCoreToAne g2 opts = .ok prog →
    vc.prog = prog →
    ∃ (hCore : MultiCoreDagGraph g2)
      (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (chainHasWStrip vc.part = true → EnvNonNaN env) →
        (((multiCoreDagDesc g2 hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env) →
        evalCoreFp16Outputs g0 env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16))
          (outSurfs : Array (Machine.Surface UInt16)),
          multiCoreInputSurfaces g2 hCore env = some inSurfs ∧
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part inSurfs stageTraces = .ok outSurfs) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size)
            (hOutSz : outSurfs.size = (multiCoreDagOuts g2 hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elem outSpec.dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  intro g2 hLower hVcProg
  obtain ⟨hCore, stageSummaries, stageFps, hStageVer, hRun⟩ :=
    e2e_core_to_chain_concurrent_sound_aux g2 opts vc (hVcProg.symm ▸ hLower)
  refine ⟨hCore, stageSummaries, stageFps, hStageVer, fun env ysCore hNonNaN hNeNorm hEval0 => ?_⟩
  have hEval2 : evalCoreFp16Outputs g2 env = some ysCore :=
    evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
      (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hEval0)
  exact hRun env ysCore hNonNaN hNeNorm hEval2

/-- Frozen specification form of `e2e_core_to_chain_concurrent_sound`. -/
theorem e2e_core_to_chain_concurrent_spec : Vane.Spec.S_e2e_core_to_chain_concurrent :=
  e2e_core_to_chain_concurrent_sound

end Vane.Proofs
