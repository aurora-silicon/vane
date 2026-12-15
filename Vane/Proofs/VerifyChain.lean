module

public import Vane.Spec.FrozenVerifyChain
import all Vane.VerifyChain
import all Vane.Backend.Partition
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

private def ValidLeafRef (rtGraphInps : Array (ValueId × String × TensorType))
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

private theorem validateStageInputLeaf_elim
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

private theorem validateStageInputRefsAux_elim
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

private theorem validateDedicatedInputRefsAux_elim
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

private theorem validatePackedInputSlotsAux_elim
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

private theorem mem_insertDedicatedCand_vc :
    ∀ (x : Nat × DagAneInput × Nat) (l : List (Nat × DagAneInput × Nat)) (y : Nat × DagAneInput × Nat),
      y ∈ insertDedicatedCand x l ↔ y = x ∨ y ∈ l
  | (xi, xinp, xtier), [], y => by simp [insertDedicatedCand]
  | (xi, xinp, xtier), (yi, yinp, ytier) :: ys, y => by
    unfold insertDedicatedCand; dsimp only
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertDedicatedCand_vc]
      constructor
      · intro h; rcases h with rfl | h1 | h2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · intro h; rcases h with h1 | rfl | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h2)

private theorem mem_sortDedicatedCands_vc :
    ∀ (l : List (Nat × DagAneInput × Nat)) (y : Nat × DagAneInput × Nat),
      y ∈ sortDedicatedCands l ↔ y ∈ l
  | [], _ => by simp [sortDedicatedCands]
  | x :: xs, y => by
    unfold sortDedicatedCands
    rw [mem_insertDedicatedCand_vc, mem_sortDedicatedCands_vc, List.mem_cons]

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

private theorem mem_insertPackedCand_vc :
    ∀ (x : Nat × DagAneInput × Bool) (l : List (Nat × DagAneInput × Bool)) (y : Nat × DagAneInput × Bool),
      y ∈ insertPackedCand x l ↔ y = x ∨ y ∈ l
  | (xi, xinp, xb), [], y => by simp [insertPackedCand]
  | (xi, xinp, xb), (yi, yinp, yb) :: ys, y => by
    unfold insertPackedCand; dsimp only
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertPackedCand_vc]
      constructor
      · intro h; rcases h with rfl | h1 | h2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · intro h; rcases h with h1 | rfl | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h2)

private theorem mem_sortPackedCands_vc :
    ∀ (l : List (Nat × DagAneInput × Bool)) (y : Nat × DagAneInput × Bool),
      y ∈ sortPackedCands l ↔ y ∈ l
  | [], _ => by simp [sortPackedCands]
  | x :: xs, y => by
    unfold sortPackedCands
    rw [mem_insertPackedCand_vc, mem_sortPackedCands_vc, List.mem_cons]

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

private theorem packRuntimeInputPlan_covers_vc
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
      (mem_sortDedicatedCands_vc indexed _).mpr hMemIdx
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
      have hMemSP := (mem_sortPackedCands_vc _ _).mpr hMemPC
      obtain ⟨sl, hSlMem, hSlRt, _, _⟩ := (mem_layoutPackedRuntimeSlotsAux_vc 0 _ _ _ _).mp hMemSP
      exact ⟨sl, hSlMem, hSlRt⟩

private theorem packRuntimeInputPlan_slot_rtIdx_vc
    (inps : List DagAneInput) (nodes : List DagAneNode)
    (sl : PackedRuntimeSlot) (hMem : sl ∈ (packRuntimeInputPlan inps nodes).packedSlots) :
    ∃ hLt : sl.rtIdx < (inps.filter (!·.isStatic)).length,
      sl.inp = (inps.filter (!·.isStatic))[sl.rtIdx]'hLt := by
  unfold packRuntimeInputPlan packRuntimeInputPlanList at hMem; dsimp only at hMem
  by_cases hLe : (inps.filter (!·.isStatic)).length ≤ (if !(inps.filter (·.isStatic)).isEmpty then 2 else 3)
  · simp only [hLe, ↓reduceIte] at hMem; cases hMem
  · simp only [hLe, ↓reduceIte] at hMem
    have hMemSP := (mem_layoutPackedRuntimeSlotsAux_vc 0 _ sl.rtIdx sl.inp sl.needsUnpack).mpr
      ⟨sl, hMem, rfl, rfl, rfl⟩
    have hMemPC := (mem_sortPackedCands_vc _ _).mp hMemSP
    rcases List.mem_map.mp hMemPC with ⟨⟨idx, inp, tier⟩, hDrop, hEq⟩
    have hIdxEq : idx = sl.rtIdx := congrArg Prod.fst hEq
    have hInpEq : inp = sl.inp := congrArg (fun p => p.2.1) hEq
    subst hIdxEq; subst hInpEq
    have hMemRanked := List.mem_of_mem_drop hDrop
    have hMemIdx := (mem_sortDedicatedCands_vc _ _).mp hMemRanked
    rcases List.mem_map.mp hMemIdx with ⟨⟨inp', idx'⟩, hZip, hEq2⟩
    have hIdxEq2 : idx' = sl.rtIdx := congrArg Prod.fst hEq2
    have hInpEq2 : inp' = sl.inp := congrArg (fun p => p.2.1) hEq2
    subst hIdxEq2; subst hInpEq2
    obtain ⟨m, hm, hAt⟩ := List.getElem_of_mem hZip
    rw [List.getElem_zipIdx] at hAt
    rcases Prod.mk.inj hAt with ⟨hI, hM⟩
    simp only [Nat.zero_add] at hM
    subst hM
    have hLt : sl.rtIdx < (inps.filter (!·.isStatic)).length := by simpa [List.length_zipIdx] using hm
    exact ⟨hLt, hI.symm⟩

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

private def StageRtInputRefsOk (prog : AneProgram) (part : PartitionedProgram)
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

private structure ValidStageFacts (prog : AneProgram) (part : PartitionedProgram)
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

private structure ValidChainFacts (prog : AneProgram) (part : PartitionedProgram)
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
    (hXs : ∀ i : Fin desc.inputs.size, TensorAllP P desc.inputs[i].dims (dagInputTensor desc.inputs xs i)) :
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
  exact hGo (fun i => desc.inputs[i]) (dagInputTensor desc.inputs xs) hXs hl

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

private theorem lookupStaticConstWords_isSome_iff_any
    (sc : List (ValueId × Array UInt16)) (v : ValueId) :
    (lookupStaticConstWords sc v).isSome = sc.any (fun p => p.1 == v) := by
  induction sc with
  | nil => rfl
  | cons hd tl ih =>
    unfold lookupStaticConstWords
    simp only [List.any_cons]
    cases hEq : (hd.1 == v) with
    | true => simp
    | false => simp [ih]

private theorem extractDagInputsWithStatic_runtime_getElem
    {sc : List (ValueId × Array UInt16)}
    {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput}
    (h : extractDagInputsWithStatic sc raw = some inps) :
    let rtInps := inps.filter (!·.isStatic)
    let rtRaw := raw.filter (fun e => !sc.any (fun p => p.1 == e.1))
    ∃ hLen : rtInps.length = rtRaw.length,
      ∀ (j : Nat) (hj : j < rtRaw.length),
        (rtInps[j]'(hLen.symm ▸ hj)).id = rtRaw[j].1 ∧
        parseDims4D? rtRaw[j].2.2.shape = some (rtInps[j]'(hLen.symm ▸ hj)).dims := by
  induction raw generalizing inps with
  | nil =>
    cases h; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons hd tl ih =>
    rcases hd with ⟨id, nm, ty⟩
    unfold extractDagInputsWithStatic at h
    split at h
    · cases h
    · cases hp : parseDims4D? ty.shape with
      | none => rw [hp] at h; cases h
      | some d =>
        cases hr : extractDagInputsWithStatic sc tl with
        | none => rw [hp, hr] at h; cases h
        | some rest =>
          rw [hp, hr] at h; dsimp only at h
          split at h
          · cases h
          · obtain ⟨hLen, hAll⟩ := ih hr
            cases hLu : lookupStaticConstWords sc id with
            | none =>
              rw [hLu] at h; cases h
              have hAnyF : sc.any (fun p => p.1 == id) = false := by
                rw [← lookupStaticConstWords_isSome_iff_any, hLu]; rfl
              dsimp only
              have hHdNotSt : (!({ id := id, dims := d, staticData? := none } : DagAneInput).isStatic) = true := rfl
              rw [List.filter_cons, List.filter_cons, hHdNotSt, hAnyF]
              simp only [Bool.not_false, ↓reduceIte]
              refine ⟨by simp [hLen], fun j hj => ?_⟩
              cases j with
              | zero => exact ⟨rfl, hp⟩
              | succ j' => exact hAll j' (Nat.lt_of_succ_lt_succ hj)
            | some ws =>
              rw [hLu] at h; dsimp only at h
              split at h
              · cases h
                have hAnyT : sc.any (fun p => p.1 == id) = true := by
                  rw [← lookupStaticConstWords_isSome_iff_any, hLu]; rfl
                dsimp only
                simp only [List.filter_cons, DagAneInput.isStatic, Bool.not_true, hAnyT,
                  Bool.false_eq_true, ↓reduceIte]
                exact ⟨hLen, hAll⟩
              · cases h

private theorem runtimeGraphInputs_toList_eq (prog : AneProgram) :
    (runtimeGraphInputs prog).toList =
      prog.graph.inputs.toList.filter (fun e => !prog.staticConsts.toList.any (fun p => p.1 == e.1)) := by
  unfold runtimeGraphInputs
  rw [Array.toList_filter]
  congr 1; funext e
  unfold isStaticInputVid
  rw [← Array.any_toList]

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
      extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList = some inps ∧
      extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList = some (dNodes, envFinal) ∧
      extractDagOutputs (dagInputShapeEnv inps) envFinal prog.graph.outputs.toList = some outs ∧
      desc.inputs = inps.toArray ∧
      desc.nodes = dNodes.toArray ∧
      desc.outputs = outs.toArray := by
  unfold extractMultiDagAne? at h
  split at h
  · cases h
  · cases hi : extractDagInputsWithStatic prog.staticConsts.toList prog.graph.inputs.toList with
    | none => rw [hi] at h; cases h
    | some inps =>
      rw [hi] at h; dsimp only at h
      split at h
      · cases h
      · cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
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
    (hStage : ValidStageFacts prog part fullDesc.staticInputs.toList fullDesc.nodes i hi)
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
  obtain ⟨stDesc', _, hStExt', _, _, _, hNodesSlice⟩ := hStage.stDesc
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
          ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
            (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
            isF16NaN (xs ii ch r col) = false) →
        (stDesc.needsInputNeNorm = true →
          ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
            (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) →
        ∃ (yHwx : Machine.Surface UInt16),
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent st.compiled.hwx st.compiled.info (stDesc.hwxInputSurfaces xs) tr = .ok #[yHwx]) ∧
          ∀ (oi : Fin stDesc.outputs.size)
            (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
            (col : Fin stDesc.outputs[oi].dims.w),
            elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
              some (stDesc.eval (extractMultiDagAne_valid hStExt) xs oi ch r col) := by
  obtain ⟨hValHwx, summary, fps, hFp, hFresh, hBranch⟩ := validateStageHwx_elim hHwx
  refine ⟨summary, fps, hValHwx, hFp, hFresh, fun xs hNonNaN hNorm => ?_⟩
  have hSeq : ∃ yHwx,
      Machine.runProgram st.compiled.hwx st.compiled.info (stDesc.hwxInputSurfaces xs) = .ok #[yHwx] ∧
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
      (stDesc.hwxInputSurfaces xs) #[yHwx] hFp hRun tr stEnd hTr hDone, hElems⟩

private theorem resolvePackedInputSlots_go_eq_blit
    {rtGraphInps : Array (ValueId × String × TensorType)}
    {part : PartitionedProgram} {i : Nat} {st : CompiledStage}
    {stRtInps : Array (ValueId × String × TensorType)}
    {graphInputs : Array (Machine.Surface UInt16)}
    {prevStageOuts : Array (Array (Machine.Surface UInt16))}
    {physBytes : Nat} {slots : Array StageInputSlot}
    {rtSurfs : Array (Machine.Surface UInt16)} :
    ∀ (planSlots : List PackedRuntimeSlot) (k prevEnd : Nat) (acc : Machine.Surface UInt16),
      validatePackedInputSlotsAux rtGraphInps part i st stRtInps physBytes slots planSlots k prevEnd = .ok () →
      (∀ (m : Nat) (hm : m < planSlots.length) (hk : k + m < slots.size),
        resolveStageInputLeaf graphInputs prevStageOuts (slots[k + m]'hk).src =
          .ok (rtSurfs.getD (planSlots[m]'hm).rtIdx #[]) ∧
        (rtSurfs.getD (planSlots[m]'hm).rtIdx #[]).size * 2 = surfSpan (planSlots[m]'hm).inp.dims) →
      resolvePackedInputSlots.go graphInputs prevStageOuts physBytes slots k prevEnd acc =
        .ok (blitSurfaceSlots acc (planSlots.map fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[])))
  | [], k, prevEnd, acc, hVal, _ => by
    unfold validatePackedInputSlotsAux guardChain at hVal
    split at hVal
    · rename_i hEq
      have hK : k = slots.size := beq_iff_eq.mp hEq
      unfold resolvePackedInputSlots.go
      simp only [hK, Nat.lt_irrefl, ↓reduceDIte]
      rfl
    · cases hVal
  | psl :: rest, k, prevEnd, acc, hVal, hLeaf => by
    unfold validatePackedInputSlotsAux at hVal
    split at hVal
    · rename_i hSlot
      split at hVal
      · rename_i hRt
        refine eb_guard_beq hVal fun hOff h1 => eb_guard_beq h1 fun hBytes h2 =>
          eb_guard h2 fun hBounds h3 => eb_ok h3 fun ⟨⟩ _ hRest => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBounds
        rcases hBounds with ⟨⟨hMod, hMono⟩, hBound⟩
        obtain ⟨hRes0, hSz0⟩ := hLeaf 0 (Nat.zero_lt_succ _) (by simpa using hSlot)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hRes0 hSz0
        unfold resolvePackedInputSlots.go
        simp only [hSlot, ↓reduceDIte]
        have hBadF : ((slots[k]'hSlot).offsetBytes % 64 != 0 ||
            prevEnd > (slots[k]'hSlot).offsetBytes ||
            (slots[k]'hSlot).offsetBytes + (slots[k]'hSlot).byteSize > physBytes) = false := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
          exact ⟨⟨hMod, by omega⟩, by omega⟩
        simp only [hBadF, Bool.false_eq_true, ↓reduceIte, hRes0]
        have hSzNeF : ((rtSurfs.getD psl.rtIdx #[]).size * 2 != (slots[k]'hSlot).byteSize) = false := by
          rw [bne_eq_false_iff_eq, hSz0, hBytes]
        simp only [hSzNeF, Bool.false_eq_true, ↓reduceIte]
        have hRec := resolvePackedInputSlots_go_eq_blit rest (k + 1)
          ((slots[k]'hSlot).offsetBytes + (slots[k]'hSlot).byteSize)
          (writeSurfaceSlice acc ((slots[k]'hSlot).offsetBytes / 2) (rtSurfs.getD psl.rtIdx #[]))
          hRest (fun m hm hk => by
            simpa only [Nat.add_succ, Nat.succ_add, List.getElem_cons_succ] using
              hLeaf (m + 1) (Nat.succ_lt_succ hm) (by omega))
        rw [hRec, hOff]; rfl
      · cases hVal
    · cases hVal

private theorem surfaceOf_size_mul_two (d : TensorDims) (t : Tensor UInt16 d) :
    (surfaceOf d t).size * 2 = surfSpan d := by
  have hSz : (surfaceOf d t).size = surfSpan d / 2 := by
    unfold surfaceOf surfSpan; simp only [Array.size_ofFn]
  have hEven : surfSpan d % 2 = 0 := by
    unfold surfSpan surfPlane surfRow
    have h64 : alignUp (2 * d.w) 64 % 64 = 0 := by
      unfold alignUp
      have h64nz : (64 == 0) = false := rfl
      rw [h64nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : 2 * d.w % 64 = 0
      · have hb : (2 * d.w % 64 == 0) = true := beq_iff_eq.mpr h0
        rw [hb]; simp only [↓reduceIte]; exact h0
      · have hb : (2 * d.w % 64 == 0) = false := beq_false_of_ne h0
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have h2 : alignUp (2 * d.w) 64 % 2 = 0 := by omega
    rw [Nat.mul_mod, Nat.mul_mod d.h, h2]
    simp
  rw [hSz]; omega

private theorem resolveStageInputs_eq_ofFn
    {constantsBlob : ByteArray}
    {graphInputs : Array (Machine.Surface UInt16)}
    {prevStageOuts : Array (Array (Machine.Surface UInt16))}
    {refs : Array StageInputRef}
    (target : (j : Fin refs.size) → Machine.Surface UInt16)
    (hMatch : ∀ j : Fin refs.size,
      match refs[j] with
      | .graphInput gi => graphInputs[gi]? = some (target j)
      | .stageOutput srcStage srcOut =>
        prevStageOuts[srcStage]?.bind (·[srcOut]?) = some (target j)
      | .staticConst off bytes =>
        off + bytes ≤ constantsBlob.size ∧
        decodeBytesToSurface (constantsBlob.extract off (off + bytes)) = target j
      | .packed physBytes slots =>
        resolvePackedInputSlots graphInputs prevStageOuts physBytes slots = .ok (target j)) :
    resolveStageInputs constantsBlob graphInputs prevStageOuts refs = .ok (Array.ofFn target) := by
  unfold resolveStageInputs
  have hGo : ∀ (rem j : Nat) (acc : Array (Machine.Surface UInt16)),
      rem = refs.size - j → (hjLe : j ≤ refs.size) →
      (hAccSz : acc.size = j) →
      (∀ (k : Nat) (hk : k < j), acc[k]'(by omega) = target ⟨k, by omega⟩) →
      resolveStageInputs.go constantsBlob graphInputs prevStageOuts refs j acc = .ok (Array.ofFn target) := by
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
      | staticConst off bytes =>
        rw [hRef] at hM; dsimp only at hM ⊢
        rcases hM with ⟨hLe, hDec⟩
        simp only [hLe, ↓reduceIte, hDec]
        exact ih (j + 1) (acc.push (target ⟨j, hjLt⟩)) hrem' (by omega) (by simp [hAccSz]) hPushEq
      | packed physBytes slots =>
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
            TensorAllP (fun u => neNorm u = u) d t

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
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
        (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
        isF16NaN (xsI ii ch r col) = false) →
    (stDesc.needsInputNeNorm = true →
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin stDesc.runtimeInputs[ii].dims.c)
        (r : Fin stDesc.runtimeInputs[ii].dims.h) (col : Fin stDesc.runtimeInputs[ii].dims.w),
        neNorm (xsI ii ch r col) = xsI ii ch r col) →
    ∃ (yHwx : Machine.Surface UInt16),
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        runProgramConcurrent st.compiled.hwx st.compiled.info
          (stDesc.hwxInputSurfaces xsI) tr = .ok #[yHwx]) ∧
      ∀ (oi : Fin stDesc.outputs.size)
        (ch : Fin stDesc.outputs[oi].dims.c) (r : Fin stDesc.outputs[oi].dims.h)
        (col : Fin stDesc.outputs[oi].dims.w),
        elemAt stDesc.outputs[oi].dims (packedOutOffset stDesc.outputs oi.val) yHwx ch r col =
          some (stDesc.eval (extractMultiDagAne_valid hStExt) xsI oi ch r col)

private theorem runtimeBeforeStatic_prefix
    {inps : List DagAneInput} (hRbs : runtimeBeforeStatic inps = true) :
    inps.filter (!·.isStatic) = inps.take (inps.filter (!·.isStatic)).length ∧
    ∀ k (hk : k < (inps.filter (!·.isStatic)).length),
      ¬(inps[k]'(by have := List.length_filter_le (!·.isStatic) inps; omega)).isStatic := by
  have hAllSt : ∀ l : List DagAneInput, runtimeBeforeStaticAux true l = true →
      l.filter (!·.isStatic) = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold runtimeBeforeStaticAux at hl
      cases hx : x.isStatic with
      | true =>
        simp only [hx, ↓reduceIte] at hl
        simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih hl
      | false => simp only [hx, Bool.false_eq_true, ↓reduceIte] at hl; cases hl
  have hGo : ∀ l : List DagAneInput, runtimeBeforeStaticAux false l = true →
      l.filter (!·.isStatic) = l.take (l.filter (!·.isStatic)).length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold runtimeBeforeStaticAux at hl
      cases hx : x.isStatic with
      | true =>
        simp only [hx, ↓reduceIte] at hl
        have hNil := hAllSt xs hl
        simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNil,
          List.length_nil, List.take_zero]
      | false =>
        simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at hl
        simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte, List.length_cons, List.take_succ_cons]
        exact congrArg (x :: ·) (ih hl)
  have hEq := hGo inps hRbs
  refine ⟨hEq, fun k hk => ?_⟩
  have hMem : (inps.filter (!·.isStatic))[k]'hk ∈ inps.filter (!·.isStatic) := List.getElem_mem hk
  have hF := (List.mem_filter.mp hMem).2
  have hGetEq : (inps.filter (!·.isStatic))[k]'hk = inps[k]'(by have := List.length_filter_le (!·.isStatic) inps; omega) := by
    have h1 := congrArg (fun l : List DagAneInput => l[k]?) hEq
    rw [List.getElem?_eq_getElem hk, List.getElem?_take_of_lt hk,
      List.getElem?_eq_getElem (by have := List.length_filter_le (!·.isStatic) inps; omega)] at h1
    exact Option.some.inj h1
  rw [hGetEq] at hF
  simpa using hF

private theorem dagInputTensor_at_runtime_vc {inps : Array DagAneInput}
    (hRbs : runtimeBeforeStatic inps.toList = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims)
    (gi : Fin (runtimeDagInputs inps).size) :
    ∃ (hgiIn : gi.val < inps.size) (hEq : (runtimeDagInputs inps)[gi]'gi.isLt = inps[gi.val]'hgiIn),
      dagInputTensor inps xs ⟨gi.val, hgiIn⟩ = congrArg DagAneInput.dims hEq ▸ xs gi := by
  have hPref := runtimeBeforeStatic_prefix hRbs
  have hRtList : (runtimeDagInputs inps).toList = inps.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hgiFilt : gi.val < (inps.toList.filter (!·.isStatic)).length := by
    rw [← hRtList, Array.length_toList]; exact gi.isLt
  have hgiIn : gi.val < inps.size := by
    have hLe := List.length_filter_le (fun x : DagAneInput => !x.isStatic) inps.toList
    rw [Array.length_toList] at hLe
    exact Nat.lt_of_lt_of_le hgiFilt hLe
  have hElemEq : (runtimeDagInputs inps)[gi]'gi.isLt = inps[gi.val]'hgiIn := by
    have h1 := congrArg (fun l : List DagAneInput => l[gi.val]?) (hRtList.trans hPref.1)
    rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact gi.isLt),
      List.getElem?_take_of_lt hgiFilt, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hgiIn)] at h1
    exact Option.some.inj h1
  have hNotSt : !(inps[gi.val]'hgiIn).isStatic := by
    have h := hPref.2 gi.val hgiFilt
    simp only [Array.getElem_toList] at h
    cases hb : (inps[gi.val]'hgiIn).isStatic with
    | false => rfl
    | true => exact absurd hb h
  have hNone : (inps[gi.val]'hgiIn).staticData? = none := by
    cases hsd : (inps[gi.val]'hgiIn).staticData? with
    | none => rfl
    | some _ => unfold DagAneInput.isStatic at hNotSt; rw [hsd] at hNotSt; simp at hNotSt
  have hTakeFilt : ((inps.toList.take gi.val).filter (!·.isStatic)).length = gi.val := by
    have hAllT : ∀ x ∈ inps.toList.take gi.val, (!x.isStatic) = true := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hkLt : k < gi.val := by rw [List.length_take] at hk; omega
      rw [List.getElem_take]
      have hK := hPref.2 k (Nat.lt_trans hkLt hgiFilt)
      cases hb : (inps.toList[k]'(by rw [Array.length_toList]; omega)).isStatic with
      | false => rfl
      | true => exact absurd hb hK
    rw [List.filter_eq_self.mpr hAllT, List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt hgiIn)]
  refine ⟨hgiIn, hElemEq, ?_⟩
  unfold dagInputTensor
  split
  · rename_i ws hWs; simp only [Fin.getElem_fin] at hWs; rw [hNone] at hWs; cases hWs
  · rename_i _
    dsimp only
    have hAux : ∀ (k : Nat) (hk : k < (runtimeDagInputs inps).size)
        (he1 : (runtimeDagInputs inps)[k]'hk = inps[gi.val]'hgiIn)
        (hd2 : ((runtimeDagInputs inps)[gi]'gi.isLt).dims = (inps[gi.val]'hgiIn).dims),
        k = gi.val →
        he1 ▸ xs ⟨k, hk⟩ = hd2 ▸ xs gi := by
      intro k hk he1 hd2 hkEq; subst hkEq
      have hC : ∀ (a b : DagAneInput) (he : a = b) (hd : a.dims = b.dims) (t : Tensor UInt16 a.dims),
          he ▸ t = hd ▸ t := fun _ _ he _ _ => by cases he; rfl
      exact hC _ _ he1 hd2 (xs ⟨gi.val, hk⟩)
    exact hAux _ _ _ _ hTakeFilt

private theorem verifyChain_graphInput_lookup
    {fullDesc : MultiDagAneDesc} {xs : fullDesc.Inputs}
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    {sEnvMid : List (ValueId × TensorDims)} {vEnvMid : DagEnv} {prefixNds : List DagAneNode}
    (hPrefV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList) prefixNds sEnvMid)
    (hPrefEv : evalDagNodes (initMultiDagEnv fullDesc xs) prefixNds = some vEnvMid)
    (gi : Fin fullDesc.inputs.size) :
    lookupDagVal vEnvMid fullDesc.inputs[gi].id =
      some ⟨fullDesc.inputs[gi].dims, dagInputTensor fullDesc.inputs xs gi⟩ := by
  have hLu0 : lookupDagVal (initMultiDagEnv fullDesc xs) fullDesc.inputs[gi].id =
      some ⟨fullDesc.inputs[gi].dims, dagInputTensor fullDesc.inputs xs gi⟩ := by
    have hMem : (fullDesc.inputs[gi].id, (⟨fullDesc.inputs[gi].dims, dagInputTensor fullDesc.inputs xs gi⟩ : DagVal)) ∈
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

private theorem initMultiDagEnv_lookup_at_vc {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hInNd : (desc.inputs.toList.map (·.id)).Nodup) (i : Fin desc.inputs.size) :
    lookupDagVal (initMultiDagEnv desc xs) desc.inputs[i].id =
      some ⟨desc.inputs[i].dims, dagInputTensor desc.inputs xs i⟩ :=
  verifyChain_graphInput_lookup hInNd (prefixNds := []) (by constructor) rfl i

private theorem wordsToTensor_neNorm_of_staticWordsNeNorm {d : TensorDims} {ws : Array UInt16}
    (hNorm : staticWordsNeNorm (some ws) = true) :
    TensorAllP (fun u => neNorm u = u) d (wordsToTensor d ws) := by
  intro ch r col
  unfold wordsToTensor Array.getD
  split
  · rename_i hLt
    simp only [staticWordsNeNorm, Array.all_eq_true, beq_iff_eq] at hNorm
    exact hNorm _ hLt
  · rfl

private theorem initMultiDagEnv_staticNormed_setAllP {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hInNd : (desc.inputs.toList.map (·.id)).Nodup) :
    EnvSetAllP (fun u => neNorm u = u) (staticNormedIds desc.inputs.toList) (initMultiDagEnv desc xs) := by
  intro v hv d t hl
  simp only [staticNormedIds, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_filter] at hv
  rcases hv with ⟨inp, ⟨hMem, hSw⟩, rfl⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hMem
  have hkArr : k < desc.inputs.size := by simpa using hk
  have hLu := initMultiDagEnv_lookup_at_vc (xs := xs) hInNd ⟨k, hkArr⟩
  change lookupDagVal (initMultiDagEnv desc xs) (desc.inputs.toList[k]'hk).id = _ at hLu
  rw [hLu, Option.some.injEq, Sigma.mk.injEq] at hl
  rcases hl with ⟨rfl, htEq⟩
  have htEq' := eq_of_heq htEq; subst htEq'
  cases hsd : (desc.inputs[k]'hkArr).staticData? with
  | none => simp only [Array.getElem_toList, hsd, staticWordsNeNorm] at hSw; cases hSw
  | some ws =>
    have hDagW : dagInputTensor desc.inputs xs ⟨k, hkArr⟩ = wordsToTensor (desc.inputs[k]'hkArr).dims ws := by
      unfold dagInputTensor
      split
      · rename_i ws' hWs'; simp only [Fin.getElem_fin] at hWs'; rw [hsd] at hWs'; cases hWs'; rfl
      · rename_i hNone; simp only [Fin.getElem_fin] at hNone; rw [hsd] at hNone; cases hNone
    rw [hDagW]
    exact wordsToTensor_neNorm_of_staticWordsNeNorm (by simpa only [Array.getElem_toList, hsd] using hSw)

private theorem initMultiDagEnv_rt_and_staticNormed_setAllP {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hRbs : runtimeBeforeStatic desc.inputs.toList = true)
    (hInNd : (desc.inputs.toList.map (·.id)).Nodup)
    (hRt : ∀ i : Fin desc.runtimeInputs.size, TensorAllP (fun u => neNorm u = u) desc.runtimeInputs[i].dims (xs i)) :
    EnvSetAllP (fun u => neNorm u = u)
      (desc.runtimeInputs.toList.map (·.id) ++ staticNormedIds desc.inputs.toList)
      (initMultiDagEnv desc xs) := by
  intro v hv d t hl
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_append] at hv
  rcases hv with hRtM | hStM
  · rw [List.mem_map] at hRtM
    rcases hRtM with ⟨inp, hMem, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hMem
    have hkArr : k < desc.runtimeInputs.size := by simpa using hk
    obtain ⟨hgiIn, hEq, hDagEq⟩ := dagInputTensor_at_runtime_vc hRbs xs ⟨k, hkArr⟩
    have hLu := initMultiDagEnv_lookup_at_vc (xs := xs) hInNd ⟨k, hgiIn⟩
    have hIdEq : (desc.inputs[k]'hgiIn).id = (desc.runtimeInputs.toList[k]'hk).id :=
      congrArg DagAneInput.id hEq.symm
    simp only [Fin.getElem_fin] at hLu
    rw [hIdEq, hDagEq] at hLu
    rw [hLu, Option.some.injEq, Sigma.mk.injEq] at hl
    rcases hl with ⟨rfl, htEq⟩
    have htEq' := eq_of_heq htEq; subst htEq'
    have hCastP : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t1 : Tensor UInt16 d1),
        TensorAllP (fun u => neNorm u = u) d1 t1 → TensorAllP (fun u => neNorm u = u) d2 (hd ▸ t1) :=
      fun hd _ ht => by cases hd; exact ht
    exact hCastP (congrArg DagAneInput.dims hEq) (xs ⟨k, hkArr⟩) (hRt ⟨k, hkArr⟩)
  · exact initMultiDagEnv_staticNormed_setAllP hInNd v (by simpa [List.contains_eq_mem] using hStM) d t hl

private theorem initMultiDagEnv_dom_staticNormed {desc : MultiDagAneDesc}
    (v : ValueId) (hv : (staticNormedIds desc.inputs.toList).contains v = true) :
    (lookupShape (dagInputShapeEnv desc.inputs.toList) v).isSome = true := by
  simp only [staticNormedIds, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_filter] at hv
  rcases hv with ⟨inp, ⟨hMem, _⟩, rfl⟩
  have hGo : ∀ l : List DagAneInput, inp ∈ l → (lookupShape (dagInputShapeEnv l) inp.id).isSome = true := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons hd tl ih =>
      unfold dagInputShapeEnv lookupShape
      by_cases hEq : hd.id == inp.id
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hl with rfl | hl'
        · simp at hEq
        · exact ih hl'
  exact hGo desc.inputs.toList hMem

private theorem initMultiDagEnv_dom_rt_and_staticNormed {desc : MultiDagAneDesc}
    (v : ValueId)
    (hv : (desc.runtimeInputs.toList.map (·.id) ++ staticNormedIds desc.inputs.toList).contains v = true) :
    (lookupShape (dagInputShapeEnv desc.inputs.toList) v).isSome = true := by
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_append] at hv
  rcases hv with hRtM | hStM
  · rw [List.mem_map] at hRtM
    rcases hRtM with ⟨inp, hMem, rfl⟩
    have hMemIn : inp ∈ desc.inputs.toList := by
      change inp ∈ (desc.inputs.filter (!·.isStatic)).toList at hMem
      rw [Array.toList_filter] at hMem
      exact (List.mem_filter.mp hMem).1
    have hGo : ∀ l : List DagAneInput, inp ∈ l → (lookupShape (dagInputShapeEnv l) inp.id).isSome = true := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons hd tl ih =>
        unfold dagInputShapeEnv lookupShape
        by_cases hEq : hd.id == inp.id
        · simp [hEq]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hl with rfl | hl'
          · simp at hEq
          · exact ih hl'
    exact hGo desc.inputs.toList hMemIn
  · exact initMultiDagEnv_dom_staticNormed v (by simpa [List.contains_eq_mem] using hStM)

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

private theorem runtimeBeforeStatic_lt_of_not_static
    {inps : List DagAneInput} (hRbs : runtimeBeforeStatic inps = true)
    {k : Nat} (hk : k < inps.length) (hNotSt : (inps[k]'hk).isStatic = false) :
    k < (inps.filter (!·.isStatic)).length := by
  have hAllSt : ∀ l : List DagAneInput, runtimeBeforeStaticAux true l = true →
      ∀ m (hm : m < l.length), (l[m]'hm).isStatic = true := by
    intro l hl
    induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      unfold runtimeBeforeStaticAux at hl
      cases hx : x.isStatic with
      | true =>
        simp only [hx, ↓reduceIte] at hl
        intro m hm
        cases m with
        | zero => exact hx
        | succ m' => exact ih hl m' (Nat.lt_of_succ_lt_succ hm)
      | false => simp only [hx, Bool.false_eq_true, ↓reduceIte] at hl; cases hl
  have hGo : ∀ l : List DagAneInput, runtimeBeforeStaticAux false l = true →
      ∀ m (hm : m < l.length), (l[m]'hm).isStatic = false → m < (l.filter (!·.isStatic)).length := by
    intro l hl
    induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      unfold runtimeBeforeStaticAux at hl
      cases hx : x.isStatic with
      | true =>
        simp only [hx, ↓reduceIte] at hl
        intro m hm hF
        cases m with
        | zero => simp [hx] at hF
        | succ m' =>
          have hT := hAllSt xs hl m' (Nat.lt_of_succ_lt_succ hm)
          simp [hT] at hF
      | false =>
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at hl
        simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte, List.length_cons]
        intro m hm hF
        cases m with
        | zero => exact Nat.zero_lt_succ _
        | succ m' => exact Nat.succ_lt_succ (ih hl m' (Nat.lt_of_succ_lt_succ hm) hF)
  exact hGo inps hRbs k hk hNotSt

private theorem stage_valid_leaf_for_rt
    {prog : AneProgram} {part : PartitionedProgram}
    {i : Nat} {hiLt : i < part.stages.size}
    {stDesc : MultiDagAneDesc} {physRtCount : Nat}
    (hStRtSz : stDesc.runtimeInputs.size = (runtimeGraphInputs (part.stages[i]'hiLt).slicedProgram).size)
    (hRtInOk : StageRtInputRefsOk prog part i hiLt stDesc physRtCount)
    (j : Nat) (hj : j < stDesc.runtimeInputs.size) :
    let st := part.stages[i]'hiLt
    ∃ leaf : StageInputLeafRef,
      ValidLeafRef (runtimeGraphInputs prog) part i
        ((runtimeGraphInputs st.slicedProgram)[j]'(hStRtSz ▸ hj)) leaf ∧
      (stageHasGraphInput st = false →
        match leaf with
        | .graphInput _ => False
        | .stageOutput _ _ => True) := by
  dsimp only
  let st := part.stages[i]'hiLt
  have hjSIn : j < (runtimeGraphInputs st.slicedProgram).size := hStRtSz ▸ hj
  rcases hRtInOk with ⟨_, _, hUnpOk⟩ | ⟨_, _, hDedOk, hPackRef, slots, hRefPack, _, _, _, hSlotsOk⟩
  · obtain ⟨hjRef, hRefP⟩ := validateStageInputRefsAux_elim hUnpOk j hjSIn
    cases hRef : st.inputRefs[j]'hjRef with
    | graphInput gi =>
      rw [hRef] at hRefP
      refine ⟨.graphInput gi, hRefP, fun hNoG => ?_⟩
      have hHas : stageHasGraphInput st = true := by
        unfold stageHasGraphInput
        exact array_any_true_of_elem hjRef (by rw [hRef])
      rw [hHas] at hNoG; cases hNoG
    | stageOutput srcStage srcOut =>
      rw [hRef] at hRefP
      exact ⟨.stageOutput srcStage srcOut, hRefP, fun _ => trivial⟩
    | staticConst _ _ => rw [hRef] at hRefP; exact False.elim hRefP
    | packed _ _ => rw [hRef] at hRefP; exact False.elim hRefP
  · have hjList : j < (stDesc.inputs.toList.filter (!·.isStatic)).length := by
      have hLen : stDesc.runtimeInputs.size = (stDesc.inputs.toList.filter (!·.isStatic)).length := by
        rw [← Array.length_toList, MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
      omega
    rcases packRuntimeInputPlan_covers_vc stDesc.inputs.toList stDesc.nodes.toList j hjList with hMemDed | ⟨sl, hSlMem, hSlRt⟩
    · obtain ⟨m, hm, hAt⟩ := List.getElem_of_mem hMemDed
      obtain ⟨hRtM, hRefM, hRefP⟩ := validateDedicatedInputRefsAux_elim hDedOk m hm
      have hAt' : (packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList).dedicatedRtIdxs[m]'hm = j := hAt
      cases hRef : st.inputRefs[0 + m]'hRefM with
      | graphInput gi =>
        rw [hRef] at hRefP
        have hValid : ValidLeafRef (runtimeGraphInputs prog) part i
            ((runtimeGraphInputs st.slicedProgram)[j]'hjSIn) (.graphInput gi) := by
          simpa only [hAt'] using hRefP
        refine ⟨.graphInput gi, hValid, fun hNoG => ?_⟩
        have hHas : stageHasGraphInput st = true := by
          unfold stageHasGraphInput
          exact array_any_true_of_elem hRefM (by rw [hRef])
        rw [hHas] at hNoG; cases hNoG
      | stageOutput srcStage srcOut =>
        rw [hRef] at hRefP
        have hValid : ValidLeafRef (runtimeGraphInputs prog) part i
            ((runtimeGraphInputs st.slicedProgram)[j]'hjSIn) (.stageOutput srcStage srcOut) := by
          simpa only [hAt'] using hRefP
        exact ⟨.stageOutput srcStage srcOut, hValid, fun _ => trivial⟩
      | staticConst _ _ => rw [hRef] at hRefP; exact False.elim hRefP
      | packed _ _ => rw [hRef] at hRefP; exact False.elim hRefP
    · obtain ⟨m, hm, hSlAt⟩ := List.getElem_of_mem hSlMem
      obtain ⟨hSlotM, hRtM, _, _, hValidLeaf⟩ := (validatePackedInputSlotsAux_elim hSlotsOk).2 m hm
      have hRtEq : ((packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList).packedSlots[m]'hm).rtIdx = j := by
        rw [hSlAt, hSlRt]
      have hValid : ValidLeafRef (runtimeGraphInputs prog) part i
          ((runtimeGraphInputs st.slicedProgram)[j]'hjSIn) (slots[0 + m]'hSlotM).src := by
        simpa only [hRtEq] using hValidLeaf
      refine ⟨(slots[0 + m]'hSlotM).src, hValid, fun hNoG => ?_⟩
      cases hSrc : (slots[0 + m]'hSlotM).src with
      | graphInput gi =>
        have hHas : stageHasGraphInput st = true := by
          unfold stageHasGraphInput
          refine array_any_true_of_elem hPackRef ?_
          rw [hRefPack]; dsimp only
          exact array_any_true_of_elem hSlotM (by rw [hSrc])
        rw [hHas] at hNoG; cases hNoG
      | stageOutput _ _ => trivial

set_option maxHeartbeats 400000 in
private theorem verifyChain_stage_input_leaf
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFullExt : extractMultiDagAne? prog = some fullDesc)
    {fullSEnvFinal sEnvPre' sEnvPost : List (ValueId × TensorDims)}
    {fullVEnvFinal vEnvPre vEnvPost : DagEnv}
    (xs : fullDesc.Inputs)
    (hFacts : ValidChainFacts prog part fullDesc)
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    (hFullRbs : runtimeBeforeStatic fullDesc.inputs.toList = true)
    (hFullNodesV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      fullDesc.nodes.toList fullSEnvFinal)
    (hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal)
    (hWNonNaN : chainHasWStrip part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
        (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
        isF16NaN (xs ii ch r col) = false)
    (hNeedNorm : chainNeedsInputNeNorm part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
        (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col)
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
    (j : Fin stDesc.runtimeInputs.size)
    (hjSIn : j.val < (runtimeGraphInputs (part.stages[i]'hiLt).slicedProgram).size)
    (leaf : StageInputLeafRef)
    (hLeaf : ValidLeafRef (runtimeGraphInputs prog) part i
      ((runtimeGraphInputs (part.stages[i]'hiLt).slicedProgram)[j.val]'hjSIn) leaf) :
    let inp := stDesc.runtimeInputs[j.val]'j.isLt
    ∃ (t : Tensor UInt16 inp.dims),
      lookupDagVal vEnvPre inp.id = some ⟨inp.dims, t⟩ ∧
      lookupDagVal fullVEnvFinal inp.id = some ⟨inp.dims, t⟩ ∧
      resolveStageInputLeaf (fullDesc.inputSurfaces xs) completed leaf = .ok (surfaceOf inp.dims t) ∧
      (chainHasWStrip part = true → TensorAllP (fun u => isF16NaN u = false) inp.dims t) ∧
      (chainNeedsInputNeNorm part = true → TensorAllP (fun u => neNorm u = u) inp.dims t) ∧
      ((match leaf with | .graphInput _ => False | .stageOutput _ _ => True) →
        TensorAllP (fun u => neNorm u = u) inp.dims t) := by
  dsimp only
  let st := part.stages[i]'hiLt
  let inp := stDesc.runtimeInputs[j.val]'j.isLt
  obtain ⟨fullInps, fullDNodes, _, _, hFullInps, hFullNds, _,
    hFullInpsArr, hFullNdsArr, _⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullRtLen, hFullRtAt⟩ := extractDagInputsWithStatic_runtime_getElem hFullInps
  obtain ⟨hFullNdLen, hFullNdAt⟩ := extractDagNodes_getElem hFullNds
  have hFullNodesSz : fullDesc.nodes.size = prog.graph.nodes.size := by
    rw [hFullNdsArr, List.size_toArray, hFullNdLen, Array.length_toList]
  have hFullRtListEq : fullDesc.runtimeInputs.toList = fullInps.filter (!·.isStatic) := by
    simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, hFullInpsArr, Array.toList_filter]
  have hFullRtRawEq := runtimeGraphInputs_toList_eq prog
  have hFullRtSz : fullDesc.runtimeInputs.size = (runtimeGraphInputs prog).size := by
    have h1 : fullDesc.runtimeInputs.toList.length = (runtimeGraphInputs prog).toList.length := by
      rw [hFullRtListEq, hFullRtRawEq]; exact hFullRtLen
    simpa only [Array.length_toList] using h1
  obtain ⟨stInps, _, _, _, hStInps, _, _, hStInpsArr, _, _⟩ := extractMultiDagAne_components hStExt
  obtain ⟨hStRtLen, hStRtAt⟩ := extractDagInputsWithStatic_runtime_getElem hStInps
  have hStRtListEq : stDesc.runtimeInputs.toList = stInps.filter (!·.isStatic) := by
    simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, hStInpsArr, Array.toList_filter]
  have hStRtRawEq := runtimeGraphInputs_toList_eq st.slicedProgram
  have hjRtRaw : j.val < (st.slicedProgram.graph.inputs.toList.filter
      (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1))).length := by
    rw [← hStRtRawEq, Array.length_toList]; exact hjSIn
  have hStInJ := hStRtAt j.val hjRtRaw
  have hStDescInJ : inp = (stInps.filter (!·.isStatic))[j.val]'(by rw [hStRtLen]; exact hjRtRaw) := by
    have h1 := congrArg (fun l : List DagAneInput => l[j.val]?) hStRtListEq
    rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact j.isLt),
      List.getElem?_eq_getElem (by rw [hStRtLen]; exact hjRtRaw)] at h1
    exact Option.some.inj h1
  have hStRawAt : (st.slicedProgram.graph.inputs.toList.filter
      (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1)))[j.val]'hjRtRaw =
      (runtimeGraphInputs st.slicedProgram)[j.val]'hjSIn := by
    have h1 := congrArg (fun l => l[j.val]?) hStRtRawEq.symm
    rw [List.getElem?_eq_getElem (by rw [← hStRtRawEq, Array.length_toList]; exact hjSIn),
      List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hjSIn)] at h1
    exact Option.some.inj h1
  cases leaf with
  | graphInput gi =>
    rcases hLeaf with ⟨hgi, hIdEq, hTyEq⟩
    have hgiFull : gi < fullDesc.runtimeInputs.size := hFullRtSz.symm ▸ hgi
    have hgiRtRaw : gi < (prog.graph.inputs.toList.filter
        (fun e => !prog.staticConsts.toList.any (fun p => p.1 == e.1))).length := by
      rw [← hFullRtRawEq, Array.length_toList]; exact hgi
    have hFullInG := hFullRtAt gi hgiRtRaw
    have hFullDescInG : fullDesc.runtimeInputs[gi]'hgiFull =
        (fullInps.filter (!·.isStatic))[gi]'(by rw [hFullRtLen]; exact hgiRtRaw) := by
      have h1 := congrArg (fun l : List DagAneInput => l[gi]?) hFullRtListEq
      rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hgiFull),
        List.getElem?_eq_getElem (by rw [hFullRtLen]; exact hgiRtRaw)] at h1
      exact Option.some.inj h1
    have hFullRawAt : (prog.graph.inputs.toList.filter
        (fun e => !prog.staticConsts.toList.any (fun p => p.1 == e.1)))[gi]'hgiRtRaw =
        (runtimeGraphInputs prog)[gi]'hgi := by
      have h1 := congrArg (fun l => l[gi]?) hFullRtRawEq.symm
      rw [List.getElem?_eq_getElem (by rw [← hFullRtRawEq, Array.length_toList]; exact hgi),
        List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hgi)] at h1
      exact Option.some.inj h1
    have hIdMatch : inp.id = (fullDesc.runtimeInputs[gi]'hgiFull).id := by
      rw [hStDescInJ, hStInJ.1, hStRawAt, hIdEq, hFullDescInG, hFullInG.1, hFullRawAt]
    have hDimMatch : (fullDesc.runtimeInputs[gi]'hgiFull).dims = inp.dims := by
      have hp1 := hStInJ.2
      have hp2 := hFullInG.2
      rw [hStRawAt, hTyEq, ← hFullRawAt, hp2] at hp1
      have hD := Option.some.inj hp1
      rw [hStDescInJ, hFullDescInG, hD]
    obtain ⟨hgiIn, hEqIn, hDagEq⟩ := dagInputTensor_at_runtime_vc hFullRbs xs ⟨gi, hgiFull⟩
    have hFullRtId : (fullDesc.inputs[gi]'hgiIn).id = (fullDesc.runtimeInputs[gi]'hgiFull).id :=
      congrArg DagAneInput.id hEqIn.symm
    let t : Tensor UInt16 inp.dims := hDimMatch ▸ xs ⟨gi, hgiFull⟩
    have hSigCast : (⟨(fullDesc.inputs[gi]'hgiIn).dims, dagInputTensor fullDesc.inputs xs ⟨gi, hgiIn⟩⟩ : DagVal) =
        ⟨inp.dims, t⟩ := by
      rw [hDagEq]
      have hAux : ∀ {d0 d1 d2 : TensorDims} (h1 : d0 = d1) (h2 : d0 = d2) (v : Tensor UInt16 d0),
          (⟨d1, h1 ▸ v⟩ : DagVal) = ⟨d2, h2 ▸ v⟩ := by
        intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
      exact hAux (congrArg DagAneInput.dims hEqIn) hDimMatch (xs ⟨gi, hgiFull⟩)
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hIdMatch, ← hFullRtId]
      have hLu := verifyChain_graphInput_lookup hFullInNd hPrefV' hEvPre ⟨gi, hgiIn⟩
      simp only [Fin.getElem_fin] at hLu
      rw [hLu, hSigCast]
    · rw [hIdMatch, ← hFullRtId]
      have hLu := verifyChain_graphInput_lookup hFullInNd hFullNodesV hFullEv ⟨gi, hgiIn⟩
      simp only [Fin.getElem_fin] at hLu
      rw [hLu, hSigCast]
    · unfold resolveStageInputLeaf; dsimp only
      have hGet : (fullDesc.inputSurfaces xs)[gi]? = some (surfaceOf inp.dims t) := by
        simp only [MultiDagAneDesc.inputSurfaces, getElem?_pos,
          Array.size_ofFn, hgiFull, Array.getElem_ofFn, Option.some.injEq]
        exact (surfaceOf_eq_cast_vc hDimMatch (xs ⟨gi, hgiFull⟩)).symm
      rw [hGet]
    · intro hW
      exact tensorAllP_cast_vc hDimMatch (hWNonNaN hW ⟨gi, hgiFull⟩)
    · intro hN
      exact tensorAllP_cast_vc hDimMatch (hNeedNorm hN ⟨gi, hgiFull⟩)
    · intro hFalse
      exact False.elim hFalse
  | stageOutput srcStage srcOut =>
    rcases hLeaf with ⟨hSrcLt, hSrcSz, hSoLt, _, hIdEq, hShEq⟩
    have hSrcDone := hInv.2 srcStage hSrcLt hSrcSz
    obtain ⟨tSrc, hSrcLuFinal, hSrcSurf, hSrcNorm⟩ := hSrcDone.2 srcOut hSoLt
    let prodOut := (part.stages[srcStage]'hSrcSz).outputs[srcOut]'hSoLt
    have hIdMatch : inp.id = prodOut.vid := by
      rw [hStDescInJ, hStInJ.1, hStRawAt, hIdEq]
    have hDimMatch : shape4DToDims prodOut.shape = inp.dims := by
      have hp1 := hStInJ.2
      rw [hStRawAt, ← hStDescInJ] at hp1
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
    have hTNorm : TensorAllP (fun u => neNorm u = u) inp.dims t := tensorAllP_cast_vc hDimMatch hSrcNorm
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hIdMatch, hSrcLuPre]
      exact congrArg some (sigma_cast_vc hDimMatch tSrc)
    · rw [hIdMatch, hSrcLuFinal]
      exact congrArg some (sigma_cast_vc hDimMatch tSrc)
    · unfold resolveStageInputLeaf; dsimp only
      have hC1 : completed[srcStage]? = some (completed[srcStage]'(hInv.1.symm ▸ hSrcLt)) :=
        getElem?_pos completed srcStage (hInv.1.symm ▸ hSrcLt)
      have hC2 : (completed[srcStage]'(hInv.1.symm ▸ hSrcLt))[srcOut]? =
          some ((completed[srcStage]'(hInv.1.symm ▸ hSrcLt))[srcOut]'(hSrcDone.1.symm ▸ hSoLt)) :=
        getElem?_pos _ srcOut (hSrcDone.1.symm ▸ hSoLt)
      rw [hC1, Option.bind_some, hC2, hSrcSurf]
      exact congrArg Except.ok (surfaceOf_eq_cast_vc hDimMatch tSrc).symm
    · intro _ ch r col
      exact isF16NaN_false_of_neNorm (hTNorm ch r col)
    · intro _
      exact hTNorm
    · intro _
      exact hTNorm

set_option maxHeartbeats 600000 in
private theorem verifyChain_stage_inputs
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFullExt : extractMultiDagAne? prog = some fullDesc)
    {fullSEnvFinal sEnvPre' sEnvPost : List (ValueId × TensorDims)}
    {fullVEnvFinal vEnvPre vEnvPost : DagEnv}
    (xs : fullDesc.Inputs)
    (hFacts : ValidChainFacts prog part fullDesc)
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    (hFullRbs : runtimeBeforeStatic fullDesc.inputs.toList = true)
    (hFullNodesV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      fullDesc.nodes.toList fullSEnvFinal)
    (hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal)
    (hWNonNaN : chainHasWStrip part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
        (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
        isF16NaN (xs ii ch r col) = false)
    (hNeedNorm : chainNeedsInputNeNorm part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
        (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col)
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
    let st := part.stages[i]'hiLt
    ∃ (xsI : stDesc.Inputs),
      SubValEnv (initMultiDagEnv stDesc xsI) vEnvPre ∧
      resolveStageInputs part.constantsBlob (fullDesc.inputSurfaces xs) completed st.inputRefs =
        .ok (stDesc.hwxInputSurfaces xsI) ∧
      (∀ j : Fin stDesc.runtimeInputs.size,
        chainHasWStrip part = true →
        TensorAllP (fun u => isF16NaN u = false) (stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) ∧
      (∀ j : Fin stDesc.runtimeInputs.size,
        chainNeedsInputNeNorm part = true →
        TensorAllP (fun u => neNorm u = u) (stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) ∧
      (∀ j : Fin stDesc.runtimeInputs.size,
        stageHasGraphInput st = false →
        TensorAllP (fun u => neNorm u = u) (stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) := by
  dsimp only
  let st := part.stages[i]'hiLt
  have hStFacts := hFacts.stagesOk i hiLt
  obtain ⟨d', physRtCount, hExt', hStRtSz, hRtInOk, hConstSpec, _⟩ := hStFacts.stDesc
  rw [hStExt] at hExt'; cases hExt'
  have hStValid := extractMultiDagAne_valid hStExt
  have hStRbs : runtimeBeforeStatic stDesc.inputs.toList = true := hStValid.2.1.2
  have hStageInMatch : ∀ j : Fin stDesc.runtimeInputs.size,
      let inp := stDesc.runtimeInputs[j.val]'j.isLt
      ∃ (t : Tensor UInt16 inp.dims),
        lookupDagVal vEnvPre inp.id = some ⟨inp.dims, t⟩ ∧
        lookupDagVal fullVEnvFinal inp.id = some ⟨inp.dims, t⟩ ∧
        (chainHasWStrip part = true → TensorAllP (fun u => isF16NaN u = false) inp.dims t) ∧
        (chainNeedsInputNeNorm part = true → TensorAllP (fun u => neNorm u = u) inp.dims t) ∧
        (stageHasGraphInput st = false → TensorAllP (fun u => neNorm u = u) inp.dims t) := by
    intro j
    obtain ⟨leaf, hLeaf, hNoGraphLeaf⟩ := stage_valid_leaf_for_rt hStRtSz hRtInOk j.val j.isLt
    obtain ⟨t, hPre, hFin, _, hW, hN, hNG⟩ :=
      verifyChain_stage_input_leaf hFullExt xs hFacts hFullInNd hFullRbs hFullNodesV hFullEv
        hWNonNaN hNeedNorm i hiLt hStExt hPrefV' hSliceV hDropPostV hEvPre hEvPost hEvDrop hInv
        j (hStRtSz ▸ j.isLt) leaf hLeaf
    exact ⟨t, hPre, hFin, hW, hN, fun hNoG => hNG (by cases leaf <;> exact hNoGraphLeaf hNoG)⟩
  obtain ⟨xsI, hXsSpec⟩ :
      ∃ xsI : stDesc.Inputs,
        ∀ j : Fin stDesc.runtimeInputs.size,
          let inp := stDesc.runtimeInputs[j.val]'j.isLt
          lookupDagVal vEnvPre inp.id = some ⟨inp.dims, xsI j⟩ ∧
          lookupDagVal fullVEnvFinal inp.id = some ⟨inp.dims, xsI j⟩ ∧
          (chainHasWStrip part = true → TensorAllP (fun u => isF16NaN u = false) inp.dims (xsI j)) ∧
          (chainNeedsInputNeNorm part = true → TensorAllP (fun u => neNorm u = u) inp.dims (xsI j)) ∧
          (stageHasGraphInput st = false → TensorAllP (fun u => neNorm u = u) inp.dims (xsI j)) :=
    ⟨fun j => Classical.choose (hStageInMatch j),
     fun j => Classical.choose_spec (hStageInMatch j)⟩

  have hLeafResolveEq : ∀ (j : Fin stDesc.runtimeInputs.size)
      (hjSIn : j.val < (runtimeGraphInputs st.slicedProgram).size)
      (leaf : StageInputLeafRef),
      ValidLeafRef (runtimeGraphInputs prog) part i
        ((runtimeGraphInputs st.slicedProgram)[j.val]'hjSIn) leaf →
      resolveStageInputLeaf (fullDesc.inputSurfaces xs) completed leaf =
        .ok (surfaceOf (stDesc.runtimeInputs[j.val]'j.isLt).dims (xsI j)) := by
    intro j hjSIn leaf hLeaf
    obtain ⟨t, hPre, _, hRes, _, _, _⟩ :=
      verifyChain_stage_input_leaf hFullExt xs hFacts hFullInNd hFullRbs hFullNodesV hFullEv
        hWNonNaN hNeedNorm i hiLt hStExt hPrefV' hSliceV hDropPostV hEvPre hEvPost hEvDrop hInv
        j hjSIn leaf hLeaf
    have hPreXs := (hXsSpec j).1
    rw [hPreXs, Option.some.injEq, Sigma.mk.injEq] at hPre
    have htEq : t = xsI j := (eq_of_heq hPre.2).symm
    subst htEq
    exact hRes

  have hAllStPre : ∀ k : Fin stDesc.inputs.size,
      lookupDagVal vEnvPre stDesc.inputs[k].id =
        some ⟨stDesc.inputs[k].dims, dagInputTensor stDesc.inputs xsI k⟩ := by
    intro k
    cases hIsSt : (stDesc.inputs[k.val]'k.isLt).isStatic with
    | false =>
      have hkLtRt : k.val < stDesc.runtimeInputs.size := by
        have hLen : stDesc.runtimeInputs.size = (stDesc.inputs.toList.filter (!·.isStatic)).length := by
          rw [← Array.length_toList, MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
        rw [hLen]
        exact runtimeBeforeStatic_lt_of_not_static hStRbs
          (k := k.val) (by rw [Array.length_toList]; exact k.isLt)
          (by simpa [Array.getElem_toList] using hIsSt)
      obtain ⟨hkiIn, hEqIn, hDagEq⟩ := dagInputTensor_at_runtime_vc hStRbs xsI ⟨k.val, hkLtRt⟩
      have hPreK := (hXsSpec ⟨k.val, hkLtRt⟩).1
      have hIdEq : (stDesc.inputs[k.val]'k.isLt).id = (stDesc.runtimeInputs[k.val]'hkLtRt).id :=
        congrArg DagAneInput.id hEqIn.symm
      have hDagEq' : dagInputTensor stDesc.inputs xsI k = congrArg DagAneInput.dims hEqIn ▸ xsI ⟨k.val, hkLtRt⟩ :=
        hDagEq
      have hGoal : lookupDagVal vEnvPre (stDesc.inputs[k.val]'k.isLt).id =
          some ⟨(stDesc.inputs[k.val]'k.isLt).dims, congrArg DagAneInput.dims hEqIn ▸ xsI ⟨k.val, hkLtRt⟩⟩ := by
        rw [hIdEq, hPreK]
        exact congrArg some (sigma_cast_vc (congrArg DagAneInput.dims hEqIn) (xsI ⟨k.val, hkLtRt⟩))
      simpa only [Fin.getElem_fin, hDagEq'] using hGoal
    | true =>
      have hMemSt : stDesc.inputs[k.val]'k.isLt ∈ stDesc.staticInputs.toList := by
        change stDesc.inputs[k.val]'k.isLt ∈ (stDesc.inputs.filter (·.isStatic)).toList
        rw [Array.toList_filter, List.mem_filter]
        exact ⟨Array.getElem_mem_toList k.isLt, hIsSt⟩
      have hNotEmpty : stDesc.staticInputs.isEmpty = false := by
        cases hE : stDesc.staticInputs.isEmpty with
        | false => rfl
        | true =>
          have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hE
          have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
          rw [hNil] at hMemSt; cases hMemSt
      rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, hStaticSub, _⟩
      · rw [hNotEmpty] at hEmp; cases hEmp
      · obtain ⟨f, hfMem, hfId, hfDims, hfData⟩ := hStaticSub (stDesc.inputs[k.val]'k.isLt) hMemSt
        have hfMemIn : f ∈ fullDesc.inputs.toList := by
          change f ∈ (fullDesc.inputs.filter (·.isStatic)).toList at hfMem
          rw [Array.toList_filter] at hfMem
          exact (List.mem_filter.mp hfMem).1
        obtain ⟨m, hmLt, hfAt⟩ := List.mem_iff_getElem.mp hfMemIn
        have hmArr : m < fullDesc.inputs.size := by simpa using hmLt
        have hLu := verifyChain_graphInput_lookup hFullInNd hPrefV' hEvPre ⟨m, hmArr⟩
        simp only [Fin.getElem_fin] at hLu ⊢
        have hfArr : fullDesc.inputs[m]'hmArr = f := by simpa [Array.getElem_toList] using hfAt
        cases hsd : (stDesc.inputs[k.val]'k.isLt).staticData? with
        | none => unfold DagAneInput.isStatic at hIsSt; rw [hsd] at hIsSt; cases hIsSt
        | some ws =>
          have hfSd : (fullDesc.inputs[m]'hmArr).staticData? = some ws := by
            rw [hfArr, hfData, hsd]
          have hDagF : dagInputTensor fullDesc.inputs xs ⟨m, hmArr⟩ = wordsToTensor (fullDesc.inputs[m]'hmArr).dims ws := by
            unfold dagInputTensor
            split
            · rename_i ws' hWs'; simp only [Fin.getElem_fin] at hWs'; rw [hfSd] at hWs'; cases hWs'; rfl
            · rename_i hNone; simp only [Fin.getElem_fin] at hNone; rw [hfSd] at hNone; cases hNone
          have hDagSt : dagInputTensor stDesc.inputs xsI k = wordsToTensor (stDesc.inputs[k.val]'k.isLt).dims ws := by
            unfold dagInputTensor
            split
            · rename_i ws' hWs'; simp only [Fin.getElem_fin] at hWs'; rw [hsd] at hWs'; cases hWs'; rfl
            · rename_i hNone; simp only [Fin.getElem_fin] at hNone; rw [hsd] at hNone; cases hNone
          rw [hDagF] at hLu
          rw [hDagSt, ← hfId, ← hfDims, ← hfArr, hLu]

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
    exact hGo (fun k => stDesc.inputs[k.val]'k.isLt) (fun k => dagInputTensor stDesc.inputs xsI k) hAllStPre hl

  let plan := packRuntimeInputPlan stDesc.inputs.toList stDesc.nodes.toList
  let rtSurfs := stDesc.inputSurfaces xsI
  have hRtSurfsAt : ∀ (rtIdx : Nat) (hRt : rtIdx < stDesc.runtimeInputs.size),
      rtSurfs.getD rtIdx #[] = surfaceOf (stDesc.runtimeInputs[rtIdx]'hRt).dims (xsI ⟨rtIdx, hRt⟩) := by
    intro rtIdx hRt
    have hSz : rtSurfs.size = stDesc.runtimeInputs.size := by
      unfold rtSurfs MultiDagAneDesc.inputSurfaces; exact Array.size_ofFn
    have hGetD : rtSurfs.getD rtIdx #[] = rtSurfs[rtIdx]'(hSz.symm ▸ hRt) := by
      simp [Array.getD, hSz, hRt]
    rw [hGetD]
    unfold rtSurfs MultiDagAneDesc.inputSurfaces
    rw [Array.getElem_ofFn]; rfl
  have hLeafOkUnpack : ∀ {leaf : StageInputLeafRef} {surf : Machine.Surface UInt16},
      resolveStageInputLeaf (fullDesc.inputSurfaces xs) completed leaf = .ok surf →
      match leaf with
      | .graphInput gi => (fullDesc.inputSurfaces xs)[gi]? = some surf
      | .stageOutput srcStage srcOut => completed[srcStage]?.bind (·[srcOut]?) = some surf := by
    intro leaf surf hOk
    unfold resolveStageInputLeaf at hOk
    cases leaf with
    | graphInput gi =>
      dsimp only at hOk ⊢
      cases hG : (fullDesc.inputSurfaces xs)[gi]? with
      | none => rw [hG] at hOk; cases hOk
      | some s => rw [hG] at hOk; cases hOk; rfl
    | stageOutput srcStage srcOut =>
      dsimp only at hOk ⊢
      cases hG : completed[srcStage]?.bind (·[srcOut]?) with
      | none => rw [hG] at hOk; cases hOk
      | some s => rw [hG] at hOk; cases hOk; rfl

  have hResolve : resolveStageInputs part.constantsBlob (fullDesc.inputSurfaces xs) completed st.inputRefs =
      .ok (stDesc.hwxInputSurfaces xsI) := by
    have hPhysRtTarget : ∃ (physRtSurfs : Array (Machine.Surface UInt16))
        (hPhysRtSz : physRtSurfs.size = physRtCount),
        physRtSurfs =
          (let ded := if !plan.isPacked then rtSurfs
            else (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
           if plan.isPacked then ded.push (packRuntimeInputSurface plan rtSurfs) else ded) ∧
        ∀ (k : Nat) (hk : k < physRtCount) (hkRef : k < st.inputRefs.size),
          match st.inputRefs[k]'hkRef with
          | .graphInput gi => (fullDesc.inputSurfaces xs)[gi]? = some (physRtSurfs[k]'(hPhysRtSz.symm ▸ hk))
          | .stageOutput srcStage srcOut =>
            completed[srcStage]?.bind (·[srcOut]?) = some (physRtSurfs[k]'(hPhysRtSz.symm ▸ hk))
          | .staticConst off bytes =>
            off + bytes ≤ part.constantsBlob.size ∧
            decodeBytesToSurface (part.constantsBlob.extract off (off + bytes)) = physRtSurfs[k]'(hPhysRtSz.symm ▸ hk)
          | .packed physBytes slots =>
            resolvePackedInputSlots (fullDesc.inputSurfaces xs) completed physBytes slots =
              .ok (physRtSurfs[k]'(hPhysRtSz.symm ▸ hk)) := by
      rcases hRtInOk with ⟨hNotPacked, hPhysEq, hUnpOk⟩ |
        ⟨hPacked, hPhysEq, hDedOk, hPackRef, slots, hRefPack, hPos, hMod, hNotEmpty, hSlotsOk⟩
      · have hNotPacked' : plan.isPacked = false := hNotPacked
        have hRtSzEq : rtSurfs.size = physRtCount := by
          simp only [rtSurfs, MultiDagAneDesc.inputSurfaces, Array.size_ofFn]
          exact hStRtSz.trans hPhysEq.symm
        refine ⟨rtSurfs, hRtSzEq, by dsimp only; rw [hNotPacked']; simp, fun k hk hkRef => ?_⟩
        have hkSIn : k < (runtimeGraphInputs st.slicedProgram).size := hPhysEq ▸ hk
        have hkRt : k < stDesc.runtimeInputs.size := hStRtSz.symm ▸ hkSIn
        obtain ⟨_, hRefP⟩ := validateStageInputRefsAux_elim hUnpOk k hkSIn
        have hTargetAt : rtSurfs[k]'(hRtSzEq.symm ▸ hk) =
            surfaceOf (stDesc.runtimeInputs[k]'hkRt).dims (xsI ⟨k, hkRt⟩) := by
          unfold rtSurfs MultiDagAneDesc.inputSurfaces
          rw [Array.getElem_ofFn]; rfl
        rw [hTargetAt]
        cases hR : st.inputRefs[k]'hkRef with
        | graphInput gi =>
          rw [hR] at hRefP
          exact hLeafOkUnpack (hLeafResolveEq ⟨k, hkRt⟩ hkSIn (.graphInput gi) hRefP)
        | stageOutput srcStage srcOut =>
          rw [hR] at hRefP
          exact hLeafOkUnpack (hLeafResolveEq ⟨k, hkRt⟩ hkSIn (.stageOutput srcStage srcOut) hRefP)
        | staticConst _ _ => rw [hR] at hRefP; exact False.elim hRefP
        | packed _ _ => rw [hR] at hRefP; exact False.elim hRefP
      · have hPacked' : plan.isPacked = true := hPacked
        have hPhysEq' : plan.dedicatedRtIdxs.length + 1 = physRtCount := hPhysEq.symm
        let ded := (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
        let physArr := ded.push (packRuntimeInputSurface plan rtSurfs)
        have hDedSz : ded.size = plan.dedicatedRtIdxs.length := by simp [ded]
        have hPhysSz : physArr.size = physRtCount := by
          simp only [physArr, Array.size_push, hDedSz, hPhysEq']
        refine ⟨physArr, hPhysSz, by dsimp only; rw [hPacked']; simp [physArr, ded], fun k hk hkRef => ?_⟩
        by_cases hkDed : k < plan.dedicatedRtIdxs.length
        · have hAt : physArr[k]'(hPhysSz.symm ▸ hk) = rtSurfs.getD (plan.dedicatedRtIdxs[k]'hkDed) #[] := by
            simp only [physArr]
            rw [Array.getElem_push_lt (by omega)]
            simp [ded]
          obtain ⟨hRtK, hRefK, hRefP⟩ := validateDedicatedInputRefsAux_elim hDedOk k hkDed
          have hRtK' : plan.dedicatedRtIdxs[k]'hkDed < stDesc.runtimeInputs.size := hStRtSz.symm ▸ hRtK
          rw [hAt, hRtSurfsAt _ hRtK']
          have hRefP' : match st.inputRefs[k]'hkRef with
              | .graphInput gi =>
                ValidLeafRef (runtimeGraphInputs prog) part i
                  ((runtimeGraphInputs st.slicedProgram)[plan.dedicatedRtIdxs[k]'hkDed]'hRtK) (.graphInput gi)
              | .stageOutput srcStage srcOut =>
                ValidLeafRef (runtimeGraphInputs prog) part i
                  ((runtimeGraphInputs st.slicedProgram)[plan.dedicatedRtIdxs[k]'hkDed]'hRtK) (.stageOutput srcStage srcOut)
              | .staticConst _ _ => False
              | .packed _ _ => False := by
            simpa only [Nat.zero_add] using hRefP
          cases hR : st.inputRefs[k]'hkRef with
          | graphInput gi =>
            rw [hR] at hRefP'
            exact hLeafOkUnpack (hLeafResolveEq ⟨plan.dedicatedRtIdxs[k]'hkDed, hRtK'⟩ hRtK (.graphInput gi) hRefP')
          | stageOutput srcStage srcOut =>
            rw [hR] at hRefP'
            exact hLeafOkUnpack (hLeafResolveEq ⟨plan.dedicatedRtIdxs[k]'hkDed, hRtK'⟩ hRtK (.stageOutput srcStage srcOut) hRefP')
          | staticConst _ _ => rw [hR] at hRefP'; exact False.elim hRefP'
          | packed _ _ => rw [hR] at hRefP'; exact False.elim hRefP'
        · have hkEq : k = plan.dedicatedRtIdxs.length := by omega
          have hAt : physArr[k]'(hPhysSz.symm ▸ hk) = packRuntimeInputSurface plan rtSurfs := by
            simp only [physArr]
            have hGetEq : (ded.push (packRuntimeInputSurface plan rtSurfs))[k]'(by simp [hDedSz]; omega) =
                (ded.push (packRuntimeInputSurface plan rtSurfs))[ded.size]'(by simp) := by
              congr 1; omega
            rw [hGetEq, Array.getElem_push_eq]
          have hRefAtK : st.inputRefs[k]'hkRef = .packed (surfSpan plan.packedSurfDims) slots := by
            simpa only [hkEq] using hRefPack
          rw [hRefAtK, hAt]
          unfold resolvePackedInputSlots packRuntimeInputSurface
          have hPos' : 0 < surfSpan plan.packedSurfDims := hPos
          have hMod' : surfSpan plan.packedSurfDims % 64 = 0 := hMod
          have hGuardF : (surfSpan plan.packedSurfDims == 0 ||
              surfSpan plan.packedSurfDims % 64 != 0 || slots.isEmpty) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
            exact ⟨⟨by omega, hMod'⟩, hNotEmpty⟩
          simp only [hGuardF, Bool.false_eq_true, ↓reduceIte]
          apply resolvePackedInputSlots_go_eq_blit (rtGraphInps := runtimeGraphInputs prog)
            (part := part) (i := i) (st := st) (stRtInps := runtimeGraphInputs st.slicedProgram)
            plan.packedSlots 0 0 (zeroSurface (surfSpan plan.packedSurfDims)) hSlotsOk
          intro m hm hkSlot
          obtain ⟨hSlotM, hRtM, _, _, hLeafM⟩ := (validatePackedInputSlotsAux_elim hSlotsOk).2 m hm
          have hRtM' : (plan.packedSlots[m]'hm).rtIdx < stDesc.runtimeInputs.size := hStRtSz.symm ▸ hRtM
          have hResM := hLeafResolveEq ⟨(plan.packedSlots[m]'hm).rtIdx, hRtM'⟩ hRtM
            (slots[0 + m]'hkSlot).src hLeafM
          rw [hRtSurfsAt _ hRtM']
          refine ⟨hResM, ?_⟩
          rw [surfaceOf_size_mul_two]
          obtain ⟨hSlRtLt, hSlInpEq⟩ := packRuntimeInputPlan_slot_rtIdx_vc
            stDesc.inputs.toList stDesc.nodes.toList (plan.packedSlots[m]'hm) (List.getElem_mem hm)
          have hInpEq : (plan.packedSlots[m]'hm).inp = stDesc.runtimeInputs[(plan.packedSlots[m]'hm).rtIdx]'hRtM' := by
            rw [hSlInpEq]
            have hListEq : stDesc.runtimeInputs.toList = stDesc.inputs.toList.filter (!·.isStatic) := by
              simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
            have h1 := congrArg (fun l : List DagAneInput => l[(plan.packedSlots[m]'hm).rtIdx]?) hListEq.symm
            rw [List.getElem?_eq_getElem hSlRtLt,
              List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hRtM')] at h1
            exact Option.some.inj h1
          rw [hInpEq]

    obtain ⟨physRtSurfs, hPhysRtSz, hPhysRtDef, hPhysRtMatch⟩ := hPhysRtTarget
    rcases hConstSpec with ⟨hEmpty, hRefSz⟩ | ⟨hNotEmpty, hRefSz, hConst, off, bytes, hRefC, hOffLe, hBytesEq, _, _⟩
    · have hRefSz' : st.inputRefs.size = physRtCount := hRefSz
      have hRes := resolveStageInputs_eq_ofFn
        (constantsBlob := part.constantsBlob)
        (graphInputs := fullDesc.inputSurfaces xs)
        (prevStageOuts := completed) (refs := st.inputRefs)
        (fun j : Fin st.inputRefs.size => physRtSurfs[j.val]'(by omega))
        (fun j => by
          have hjLt : j.val < physRtCount := hRefSz' ▸ j.isLt
          simpa only [Fin.getElem_fin] using hPhysRtMatch j.val hjLt j.isLt)
      rw [hRes]; congr 1
      unfold MultiDagAneDesc.hwxInputSurfaces packPhysicalInputSurfaces
      have hStListEmpty : stDesc.staticInputs.toList.isEmpty = true := by
        have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmpty
        have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
        simp [hNil]
      simp only [hStListEmpty, ↓reduceIte]
      change Array.ofFn (fun j : Fin st.inputRefs.size => physRtSurfs[j.val]'(by omega)) =
        (let ded := if !plan.isPacked then rtSurfs
          else (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
         if plan.isPacked then ded.push (packRuntimeInputSurface plan rtSurfs) else ded)
      rw [← hPhysRtDef]
      apply Array.ext (by simp [hRefSz', hPhysRtSz])
      intro k hk1 hk2; simp
    · have hRefSz' : st.inputRefs.size = physRtCount + 1 := hRefSz
      let target : Fin st.inputRefs.size → Machine.Surface UInt16 := fun j =>
        if hj : j.val < physRtCount then
          physRtSurfs[j.val]'(by omega)
        else
          packStaticConstSurface stDesc.staticInputs.toList
      have hRes := resolveStageInputs_eq_ofFn
        (constantsBlob := part.constantsBlob)
        (graphInputs := fullDesc.inputSurfaces xs)
        (prevStageOuts := completed) (refs := st.inputRefs)
        target
        (fun j => by
          by_cases hj : j.val < physRtCount
          · simp only [target, hj, ↓reduceDIte, Fin.getElem_fin]
            exact hPhysRtMatch j.val hj j.isLt
          · have hjEq : j.val = physRtCount := by have := j.isLt; omega
            have hGetC : st.inputRefs[j] = .staticConst off bytes := by
              simpa only [Fin.getElem_fin, hjEq] using hRefC
            rw [hGetC]
            simp only [target, hj, ↓reduceDIte]
            exact ⟨hOffLe, by rw [hBytesEq]; rfl⟩)
      rw [hRes]; congr 1
      unfold MultiDagAneDesc.hwxInputSurfaces packPhysicalInputSurfaces
      have hStListNotEmpty : stDesc.staticInputs.toList.isEmpty = false := by
        cases hE : stDesc.staticInputs.toList.isEmpty with
        | false => rfl
        | true =>
          have hNil : stDesc.staticInputs.toList = [] := List.isEmpty_iff.mp hE
          have hSz0 : stDesc.staticInputs.size = 0 := by rw [← Array.length_toList, hNil]; rfl
          have hArrE : stDesc.staticInputs.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr hSz0
          rw [hNotEmpty] at hArrE; cases hArrE
      simp only [hStListNotEmpty, Bool.false_eq_true, ↓reduceIte]
      change Array.ofFn target =
        (let ded := if !plan.isPacked then rtSurfs
          else (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
         if plan.isPacked then ded.push (packRuntimeInputSurface plan rtSurfs) else ded).push
          (packStaticConstSurface stDesc.staticInputs.toList)
      rw [← hPhysRtDef]
      apply Array.ext (by simp [hRefSz', hPhysRtSz])
      intro k hk1 hk2
      simp only [Array.getElem_ofFn, target]
      by_cases hk : k < physRtCount
      · simp only [hk, ↓reduceDIte]
        rw [Array.getElem_push_lt (by omega)]
      · have hkEq : k = physRtCount := by simp [hRefSz'] at hk1; omega
        simp only [hk, ↓reduceDIte]
        have hGetEq : (physRtSurfs.push (packStaticConstSurface stDesc.staticInputs.toList))[k]'(by simp [hPhysRtSz]; omega) =
            (physRtSurfs.push (packStaticConstSurface stDesc.staticInputs.toList))[physRtSurfs.size]'(by simp) := by
          congr 1; omega
        rw [hGetEq, Array.getElem_push_eq]

  exact ⟨xsI, hSubInit, hResolve,
    fun j => (hXsSpec j).2.2.1,
    fun j => (hXsSpec j).2.2.2.1,
    fun j => (hXsSpec j).2.2.2.2⟩

private theorem verifyChain_stage_step
    {prog : AneProgram} {part : PartitionedProgram} {fullDesc : MultiDagAneDesc}
    (hFullExt : extractMultiDagAne? prog = some fullDesc)
    {fullSEnvFinal : List (ValueId × TensorDims)} {fullVEnvFinal : DagEnv}
    (xs : fullDesc.Inputs)
    (hFacts : ValidChainFacts prog part fullDesc)
    (hFullInNd : (fullDesc.inputs.toList.map (·.id)).Nodup)
    (hFullRbs : runtimeBeforeStatic fullDesc.inputs.toList = true)
    (hFullNodesV : DagNodesValid (dagInputShapeEnv fullDesc.inputs.toList)
      fullDesc.nodes.toList fullSEnvFinal)
    (hFullEv : evalDagNodes (initMultiDagEnv fullDesc xs) fullDesc.nodes.toList = some fullVEnvFinal)
    (hWNonNaN : chainHasWStrip part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
        (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
        isF16NaN (xs ii ch r col) = false)
    (hNeedNorm : chainNeedsInputNeNorm part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
        (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col)
    (i : Nat) (hiLt : i < part.stages.size)
    {stDesc : MultiDagAneDesc}
    (hStExt : extractMultiDagAne? (part.stages[i]'hiLt).slicedProgram = some stDesc)
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hStSpec : StageConcurrentSpec (part.stages[i]'hiLt) stDesc hStExt summary fps)
    {completed : Array (Array (Machine.Surface UInt16))}
    (hInv : ChainPrefixInv part fullVEnvFinal completed i) :
    ∃ (yHwx : Machine.Surface UInt16) (stageInSurfs : Array (Machine.Surface UInt16)),
      resolveStageInputs part.constantsBlob (fullDesc.inputSurfaces xs) completed (part.stages[i]'hiLt).inputRefs =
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
  obtain ⟨d', _, hExt', _, _, hConstSpec, hStNodesSlice⟩ := hStFacts.stDesc
  rw [hStExt] at hExt'; cases hExt'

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

  obtain ⟨xsI, hSubInit, hResolve, hXsNonNaN, hXsNeedNorm, hXsNormNoGraph⟩ :=
    verifyChain_stage_inputs hFullExt xs hFacts hFullInNd hFullRbs hFullNodesV hFullEv
      hWNonNaN hNeedNorm i hiLt hStExt hPrefV' hSliceV hDropPostV hEvPre hEvPost hEvDrop hInv

  have hStValid := extractMultiDagAne_valid hStExt
  rcases hStValid with ⟨_, ⟨_, hStRbs⟩, _, _, hStInNd, _, stSEnvF, hStNodesV, hStOutSpecs⟩
  obtain ⟨stVEnvF, hStEv, hStShapes⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch stDesc xsI) hStNodesV
  obtain ⟨vEnvPost', hEvPost', hSubPost⟩ := evalDagNodes_subenv hSubInit hStEv
  rw [hEvPost] at hEvPost'; cases hEvPost'

  have hStageNonNaN : st.aneProgram.stripAxis = 3 →
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        isF16NaN (xsI ii ch r col) = false := by
    intro hAx3 ii ch r col
    have hChainW : chainHasWStrip part = true := by
      unfold chainHasWStrip
      exact array_any_true_of_elem hiLt (beq_iff_eq.mpr hAx3)
    exact hXsNonNaN ii hChainW ch r col

  have hStageNorm : stDesc.needsInputNeNorm = true →
      ∀ (ii : Fin stDesc.runtimeInputs.size) (ch : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (stDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        neNorm (xsI ii ch r col) = xsI ii ch r col := by
    intro hStNeed ii ch r col
    cases hChainNeed : chainNeedsInputNeNorm part with
    | true => exact hXsNeedNorm ii hChainNeed ch r col
    | false =>
      have hStFalse := array_any_false_elim hChainNeed hiLt
      simp only [Bool.and_eq_false_iff] at hStFalse
      rcases hStFalse with hNoG | hUncond
      · exact hXsNormNoGraph ii hNoG ch r col
      · rw [hStExt] at hUncond; dsimp only at hUncond
        rcases Bool.or_eq_false_iff.mp hUncond with ⟨hU1, hU2⟩
        have hUncondT : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
            (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
          cases hU : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
              (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
          | true => rfl
          | false => rw [hU] at hU1; cases hU1
        have hFreeT := dagOutputsUncondNorm_implies_dagNormFreeAux (staticNormedIds stDesc.inputs.toList) _ _ hUncondT
        unfold MultiDagAneDesc.needsInputNeNorm dagNeedsInputNeNorm at hStNeed
        rw [hFreeT] at hStNeed
        simp only [Bool.not_true, Bool.false_or, hU2] at hStNeed
        cases hStNeed

  obtain ⟨yHwx, hStConc, hStElems⟩ := hStSpec.2.2.2 xsI hStageNonNaN hStageNorm

  obtain ⟨hStOutSz, hStOutDims⟩ := stage_outputs_dims_match hiLt hFullExt hStFacts hStExt
  refine ⟨yHwx, stDesc.hwxInputSurfaces xsI, hResolve, hStConc, ?_⟩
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
    have hNiTakePost : ni < (fullDesc.nodes.toList.take st.endIdx).length := by
      have hStEndEq : st.endIdx = (part.stages[i]'hiLt).endIdx := rfl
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
    have hMemOutId : outD.id ∈ stDesc.outputs.toList.map (·.id) :=
      List.mem_map.mpr ⟨outD, Array.getElem_mem_toList hoiD, rfl⟩
    have hOutNormOfRt : (∀ ii : Fin stDesc.runtimeInputs.size,
        TensorAllP (fun u => neNorm u = u) (stDesc.runtimeInputs[ii.val]'ii.isLt).dims (xsI ii)) →
        TensorAllP (fun u => neNorm u = u) outD.dims tEval := by
      intro hRtN
      rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hUncondRtSt⟩
      · have hAllInN : EnvAllP (fun u => neNorm u = u) (initMultiDagEnv stDesc xsI) := by
          apply initMultiDagEnv_allP
          intro k
          have hNotSt : (stDesc.inputs[k.val]'k.isLt).isStatic = false := by
            cases hb : (stDesc.inputs[k.val]'k.isLt).isStatic with
            | false => rfl
            | true =>
              have hMem : stDesc.inputs[k.val]'k.isLt ∈ stDesc.staticInputs.toList := by
                change stDesc.inputs[k.val]'k.isLt ∈ (stDesc.inputs.filter (·.isStatic)).toList
                rw [Array.toList_filter, List.mem_filter]
                exact ⟨Array.getElem_mem_toList k.isLt, hb⟩
              have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
              have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
              rw [hNil] at hMem; cases hMem
          have hkLtRt : k.val < stDesc.runtimeInputs.size := by
            have hLen : stDesc.runtimeInputs.size = (stDesc.inputs.toList.filter (!·.isStatic)).length := by
              rw [← Array.length_toList, MultiDagAneDesc.runtimeInputs, runtimeDagInputs, Array.toList_filter]
            rw [hLen]
            exact runtimeBeforeStatic_lt_of_not_static hStRbs
              (k := k.val) (by rw [Array.length_toList]; exact k.isLt)
              (by simpa [Array.getElem_toList] using hNotSt)
          obtain ⟨_, hEqIn, hDagEq⟩ := dagInputTensor_at_runtime_vc hStRbs xsI ⟨k.val, hkLtRt⟩
          have hDagEq' : dagInputTensor stDesc.inputs xsI k = congrArg DagAneInput.dims hEqIn ▸ xsI ⟨k.val, hkLtRt⟩ :=
            hDagEq
          rw [hDagEq']
          exact tensorAllP_cast_vc (congrArg DagAneInput.dims hEqIn) (hRtN ⟨k.val, hkLtRt⟩)
        have hAllOutN := evalDagNodes_preserves_allP (P := fun u => neNorm u = u) rfl (fun _ h => h) hStNodesV hAllInN hStEv
        rw [htEvalEq]; exact hAllOutN _ _ _ htOutLu
      · rw [htEvalEq]
        exact dagOutputsUncondNorm_sound hStNodesV
          initMultiDagEnv_dom_rt_and_staticNormed
          (initMultiDagEnv_rt_and_staticNormed_setAllP hStRbs hStInNd hRtN)
          hStEv hUncondRtSt _ hMemOutId _ _ htOutLu
    have hTEvalNorm : TensorAllP (fun u => neNorm u = u) outD.dims tEval := by
      cases hChainNeed : chainNeedsInputNeNorm part with
      | true => exact hOutNormOfRt (fun ii => hXsNeedNorm ii hChainNeed)
      | false =>
        have hStFalse := array_any_false_elim hChainNeed hiLt
        simp only [Bool.and_eq_false_iff] at hStFalse
        rcases hStFalse with hNoG | hUncond
        · exact hOutNormOfRt (fun ii => hXsNormNoGraph ii hNoG)
        · rw [hStExt] at hUncond; dsimp only at hUncond
          have hU1 := (Bool.or_eq_false_iff.mp hUncond).1
          have hUncondT : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
              (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
            cases hU : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
                (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
            | true => rfl
            | false => rw [hU] at hU1; cases hU1
          rw [htEvalEq]
          exact dagOutputsUncondNorm_sound hStNodesV
            initMultiDagEnv_dom_staticNormed
            (initMultiDagEnv_staticNormed_setAllP hStInNd)
            hStEv hUncondT _ hMemOutId _ _ htOutLu
    exact ⟨t, hLuFinal, hUnpackSurf, tensorAllP_cast_vc hOutDimEq.symm hTEvalNorm⟩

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
          ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
            (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
            isF16NaN (xs ii ch r col) = false) →
        (chainNeedsInputNeNorm vc.part = true →
          ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
            (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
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
     fun i => (Classical.choose_spec (Classical.choose_spec (hFacts.stagesOk i.val i.isLt).stDesc)).1⟩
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
  rcases hFullValid with ⟨_, ⟨_, hFullRbs⟩, _, _, hFullInNd, _, fullSEnvFinal, hFullNodesV, hFullOutSpecs⟩
  obtain ⟨fullVEnvFinal, hFullEv, hFullShapes⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc xs) hFullNodesV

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
          runChainStagesConcurrent vc.part.constantsBlob vc.part.stages (fullDesc.inputSurfaces xs) stageTraces i completed =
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
        verifyChain_stage_step hFullExt xs hFacts hFullInNd hFullRbs hFullNodesV hFullEv
          hWNonNaN hNeedNorm i hiLt (hStageExt iFin) (hStageSpec iFin) hInv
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

private def dagNormedAfterStep (normed : List ValueId) (nd : DagAneNode) : List ValueId :=
  match nd with
  | .reshape inId outId inD outD false =>
    if inD == outD then
      if normed.contains inId then outId :: normed else normed
    else
      outId :: normed
  | .transpose inId outId _ _ perm =>
    if perm == #[0, 1, 2, 3] then
      if normed.contains inId then outId :: normed else normed
    else
      outId :: normed
  | _ => nd.outId :: normed

private def dagNormedAfter (normed : List ValueId) (nodes : List DagAneNode) : List ValueId :=
  nodes.foldl dagNormedAfterStep normed

private theorem dagNormedAfterStep_sub (normed : List ValueId) (nd : DagAneNode) :
    ∀ v ∈ normed, v ∈ dagNormedAfterStep normed nd := by
  intro v hv
  unfold dagNormedAfterStep
  split
  · split
    · split
      · exact List.mem_cons_of_mem _ hv
      · exact hv
    · exact List.mem_cons_of_mem _ hv
  · split
    · split
      · exact List.mem_cons_of_mem _ hv
      · exact hv
    · exact List.mem_cons_of_mem _ hv
  · exact List.mem_cons_of_mem _ hv

private theorem dagNormedAfter_sub (normed : List ValueId) (nodes : List DagAneNode) :
    ∀ v ∈ normed, v ∈ dagNormedAfter normed nodes := by
  induction nodes generalizing normed with
  | nil => intro v hv; exact hv
  | cons nd rest ih => intro v hv; exact ih _ v (dagNormedAfterStep_sub normed nd v hv)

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
        rw [List.cons_append, dagNormFreeAux]
        simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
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
      rw [List.cons_append, dagNormFreeAux]
      simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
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
        rw [List.cons_append, dagNormFreeAux]
        simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
        by_cases hEq : (inD == outD) = true
        · simp only [hEq, hInMem, ↓reduceIte]
          exact ih hRestV hCovCons
        · have hF : (inD == outD) = false := Bool.eq_false_iff.mpr hEq
          simp only [hF, hInMem, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          exact ih hRestV hCovCons
    | transpose inId outId inD outD perm =>
      have hInMem : normed.contains inId = true := by
        simpa [List.contains_eq_mem] using hCov inId inD hNdV.2.2.2.2.1
      rw [List.cons_append, dagNormFreeAux]
      simp only [dagNormedAfter, List.foldl_cons, dagNormedAfterStep]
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
    dagNormedAfter normed (l1 ++ l2) = dagNormedAfter (dagNormedAfter normed l1) l2 :=
  List.foldl_append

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

/-- Any sealed `VerifiedChain` whose whole-graph pure DAG normalization check
    `dagNeedsInputNeNorm` is `true` also has `chainNeedsInputNeNorm vc.part = true`. -/
theorem verifiedChain_dagNeedsInputNeNorm_implies_chainNeedsInputNeNorm
    (vc : VerifiedChain) (hProg : MultiDagAneProgram vc.prog) :
    dagNeedsInputNeNorm (multiDagAneDesc vc.prog hProg).nodes.toList
      ((multiDagAneDesc vc.prog hProg).outputs.toList.map (·.id))
      (staticNormedIds (multiDagAneDesc vc.prog hProg).inputs.toList) = true →
    chainNeedsInputNeNorm vc.part = true := by
  intro hNeed
  cases hChain : chainNeedsInputNeNorm vc.part with
  | true => rfl
  | false =>
    exfalso
    let fullDesc := multiDagAneDesc vc.prog hProg
    let m0 := staticNormedIds fullDesc.inputs.toList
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
        let normed := dagNormedAfter m0 pref
        dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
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
        show dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux (dagNormedAfter m0 (fullDesc.nodes.toList.take _)) (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop _) ∧ _
        rw [hCut0]
        exact ⟨by simp [dagNormedAfter], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hkSuccLe
        have hkLt : k < vc.part.stages.size := by omega
        obtain ⟨hFreeK, hOutK⟩ := ih (Nat.le_of_succ_le hkSuccLe)
        simp only [hkLt, ↓reduceDIte] at hFreeK hOutK
        let st := vc.part.stages[k]'hkLt
        have hStFacts := hFacts.stagesOk k hkLt
        obtain ⟨stDesc, physRtCount, hStExt, hStRtSz, hRtInOk, hConstSpec, hStNodesEq⟩ := hStFacts.stDesc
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
        show dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
          dagNormFreeAux (dagNormedAfter m0 (fullDesc.nodes.toList.take _)) (fullDesc.outputs.toList.map (·.id)) (fullDesc.nodes.toList.drop _) ∧ _
        rw [hCutNext]
        have hTakeSplit : fullDesc.nodes.toList.take st.endIdx =
            fullDesc.nodes.toList.take st.startIdx ++ stDesc.nodes.toList := by
          rw [hStNodesEq]
          exact list_take_add_extract fullDesc.nodes (Nat.le_of_lt hStFacts.startLtEnd)
            (hFullNodesSz.symm ▸ hStFacts.endLeNodes)
        have hNormedNext : dagNormedAfter m0 (fullDesc.nodes.toList.take st.endIdx) =
            dagNormedAfter (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList := by
          rw [hTakeSplit, dagNormedAfter_append]
        have hDropSplit : fullDesc.nodes.toList.drop st.startIdx =
            stDesc.nodes.toList ++ fullDesc.nodes.toList.drop st.endIdx := by
          rw [hStNodesEq]
          exact list_drop_eq_extract_append_drop fullDesc.nodes (Nat.le_of_lt hStFacts.startLtEnd)
            (hFullNodesSz.symm ▸ hStFacts.endLeNodes)
        rw [hDropSplit] at hFreeK
        obtain ⟨hStOutSz, hStOutDims⟩ := stage_outputs_dims_match hkLt hFullExt hStFacts hStExt
        have hStStaticSubM0 : ∀ v ∈ staticNormedIds stDesc.inputs.toList, v ∈ m0 := by
          intro v hv
          simp only [m0, staticNormedIds, List.mem_map, List.mem_filter] at hv ⊢
          rcases hv with ⟨stInp, ⟨hMemIn, hSw⟩, rfl⟩
          have hIsSt : stInp.isStatic = true := by
            cases hsd : stInp.staticData? with
            | none => rw [hsd] at hSw; cases hSw
            | some _ => unfold DagAneInput.isStatic; rw [hsd]; rfl
          have hMemSt : stInp ∈ stDesc.staticInputs.toList := by
            change stInp ∈ (stDesc.inputs.filter (·.isStatic)).toList
            rw [Array.toList_filter, List.mem_filter]
            exact ⟨hMemIn, hIsSt⟩
          rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, hStaticSub, _⟩
          · have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
            have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
            rw [hNil] at hMemSt; cases hMemSt
          · obtain ⟨f, hfMem, hfId, _, hfData⟩ := hStaticSub stInp hMemSt
            have hfMemIn : f ∈ fullDesc.inputs.toList := by
              change f ∈ (fullDesc.inputs.filter (·.isStatic)).toList at hfMem
              rw [Array.toList_filter] at hfMem
              exact (List.mem_filter.mp hfMem).1
            exact ⟨f, ⟨hfMemIn, hfData ▸ hSw⟩, hfId⟩
        have hStepBoth :
            dagNormFreeAux (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx))
              (fullDesc.outputs.toList.map (·.id))
              (stDesc.nodes.toList ++ fullDesc.nodes.toList.drop st.endIdx) =
            dagNormFreeAux (dagNormedAfter (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList)
              (fullDesc.outputs.toList.map (·.id))
              (fullDesc.nodes.toList.drop st.endIdx) ∧
            ∀ (oi : Nat) (hoi : oi < st.outputs.size),
              (st.outputs[oi]'hoi).vid ∈
                dagNormedAfter (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx)) stDesc.nodes.toList := by
          have hStFalse := array_any_false_elim hChain hkLt
          simp only [Bool.and_eq_false_iff] at hStFalse
          rcases hStFalse with hNoG | hUncond
          · obtain ⟨stInps, _, _, _, hStInps, _, _, hStInpsArr, _, _⟩ :=
              extractMultiDagAne_components hStExt
            obtain ⟨hStRtLen, hStRtAt⟩ := extractDagInputsWithStatic_runtime_getElem hStInps
            have hStRtListEq : stDesc.runtimeInputs.toList = stInps.filter (!·.isStatic) := by
              simp only [MultiDagAneDesc.runtimeInputs, runtimeDagInputs, hStInpsArr, Array.toList_filter]
            have hStRtRawEq := runtimeGraphInputs_toList_eq st.slicedProgram
            have hRtInNorm : ∀ v ∈ stDesc.runtimeInputs.toList.map (·.id),
                v ∈ dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx) := by
              intro v hv
              rw [List.mem_map] at hv
              rcases hv with ⟨inp, hInpMem, rfl⟩
              obtain ⟨j, hjLt, hInpAt⟩ := List.getElem_of_mem hInpMem
              have hjRtDesc : j < stDesc.runtimeInputs.size := by simpa using hjLt
              have hjRtArr : j < (runtimeGraphInputs st.slicedProgram).size := hStRtSz ▸ hjRtDesc
              have hjRtRaw : j < (st.slicedProgram.graph.inputs.toList.filter
                  (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1))).length := by
                rw [← hStRtRawEq, Array.length_toList]; exact hjRtArr
              have hStRawAt : (st.slicedProgram.graph.inputs.toList.filter
                  (fun e => !st.slicedProgram.staticConsts.toList.any (fun p => p.1 == e.1)))[j]'hjRtRaw =
                  (runtimeGraphInputs st.slicedProgram)[j]'hjRtArr := by
                have h1 := congrArg (fun l => l[j]?) hStRtRawEq.symm
                rw [List.getElem?_eq_getElem (by rw [← hStRtRawEq, Array.length_toList]; exact hjRtArr),
                  List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hjRtArr)] at h1
                exact Option.some.inj h1
              have hGetEq : stDesc.runtimeInputs.toList[j]'hjLt =
                  (stInps.filter (!·.isStatic))[j]'(by rw [hStRtLen]; exact hjRtRaw) := by
                have h1 := congrArg (fun l : List DagAneInput => l[j]?) hStRtListEq
                rw [List.getElem?_eq_getElem hjLt,
                  List.getElem?_eq_getElem (by rw [hStRtLen]; exact hjRtRaw)] at h1
                exact Option.some.inj h1
              have hVId : inp.id = ((runtimeGraphInputs st.slicedProgram)[j]'hjRtArr).1 := by
                rw [← hInpAt, hGetEq, (hStRtAt j hjRtRaw).1, hStRawAt]
              obtain ⟨leaf, hLeaf, hNoGraphLeaf⟩ := stage_valid_leaf_for_rt hStRtSz hRtInOk j hjRtDesc
              cases leaf with
              | graphInput _ => exact False.elim (hNoGraphLeaf hNoG)
              | stageOutput srcStage srcOut =>
                obtain ⟨hSrcLt, hSrcSz, hSrcOutLt, _, hVidEq, _⟩ := hLeaf
                rw [hVId, hVidEq]
                exact hOutK srcStage hSrcLt hSrcSz srcOut hSrcOutLt
            rcases hConstSpec with ⟨hEmp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hUncondRtSt⟩
            · have hStValid := extractMultiDagAne_valid hStExt
              rcases hStValid with ⟨_, _, _, _, _, _, stEnvF, hStNodesV, hStOutProps⟩
              have hCov : ∀ v d, lookupShape (dagInputShapeEnv stDesc.inputs.toList) v = some d →
                  v ∈ dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx) := by
                intro v d hLu
                obtain ⟨inp, hInpMem, hInpId⟩ := lookupShape_dagInputShapeEnv_mem stDesc.inputs.toList hLu
                have hNotSt : inp.isStatic = false := by
                  cases hb : inp.isStatic with
                  | false => rfl
                  | true =>
                    have hMem : inp ∈ stDesc.staticInputs.toList := by
                      change inp ∈ (stDesc.inputs.filter (·.isStatic)).toList
                      rw [Array.toList_filter, List.mem_filter]
                      exact ⟨hInpMem, hb⟩
                    have hSz0 : stDesc.staticInputs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
                    have hNil : stDesc.staticInputs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz0)
                    rw [hNil] at hMem; cases hMem
                have hMemRt : inp ∈ stDesc.runtimeInputs.toList := by
                  change inp ∈ (stDesc.inputs.filter (!·.isStatic)).toList
                  rw [Array.toList_filter, List.mem_filter]
                  exact ⟨hInpMem, by simp [hNotSt]⟩
                exact hRtInNorm v (List.mem_map.mpr ⟨inp, hMemRt, hInpId⟩)
              obtain ⟨hStepFree, hStepEnv⟩ := dagNodesValid_normed_step hStNodesV hCov
              refine ⟨hStepFree, fun oi hoi => ?_⟩
              have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
              have hOutIdEq := (hStOutDims oi hoiD).1
              have hOutShape := (hStOutProps (stDesc.outputs[oi]'hoiD) (Array.getElem_mem_toList hoiD)).2
              rw [← hOutIdEq]
              exact hStepEnv _ _ hOutShape
            · obtain ⟨hStepFree, hStepOuts⟩ :=
                dagOutputsUncondNorm_step
                  (stDesc.runtimeInputs.toList.map (·.id) ++ staticNormedIds stDesc.inputs.toList)
                  (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx))
                  (stDesc.outputs.toList.map (·.id)) (fullDesc.outputs.toList.map (·.id))
                  stDesc.nodes.toList (fullDesc.nodes.toList.drop st.endIdx)
                  (fun v hv => by
                    rcases List.mem_append.mp hv with hRt | hSt
                    · exact hRtInNorm v hRt
                    · exact dagNormedAfter_sub _ _ _ (hStStaticSubM0 v hSt))
                  hUncondRtSt
              refine ⟨hStepFree, fun oi hoi => ?_⟩
              have hoiD : oi < stDesc.outputs.size := hStOutSz ▸ hoi
              have hOutIdEq := (hStOutDims oi hoiD).1
              have hMemMap : (stDesc.outputs[oi]'hoiD).id ∈ stDesc.outputs.toList.map (·.id) :=
                List.mem_map.mpr ⟨stDesc.outputs[oi]'hoiD, Array.getElem_mem_toList hoiD, rfl⟩
              rw [← hOutIdEq]
              exact hStepOuts _ hMemMap
          · rw [hStExt] at hUncond; dsimp only at hUncond
            have hU1 := (Bool.or_eq_false_iff.mp hUncond).1
            have hUncondT : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
                (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList = true := by
              cases hU : dagOutputsUncondNorm (staticNormedIds stDesc.inputs.toList)
                  (stDesc.outputs.toList.map (·.id)) stDesc.nodes.toList with
              | true => rfl
              | false => rw [hU] at hU1; cases hU1
            obtain ⟨hStepFree, hStepOuts⟩ :=
              dagOutputsUncondNorm_step (staticNormedIds stDesc.inputs.toList)
                (dagNormedAfter m0 (fullDesc.nodes.toList.take st.startIdx))
                (stDesc.outputs.toList.map (·.id)) (fullDesc.outputs.toList.map (·.id))
                stDesc.nodes.toList (fullDesc.nodes.toList.drop st.endIdx)
                (fun v hv => dagNormedAfter_sub _ _ _ (hStStaticSubM0 v hv)) hUncondT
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
    change dagNormFreeAux m0 (fullDesc.outputs.toList.map (·.id)) fullDesc.nodes.toList =
      (fullDesc.outputs.toList.map (·.id)).all
        (fun id => (dagNormedAfter m0 (fullDesc.nodes.toList.take fullDesc.nodes.size)).contains id) at hFreeEnd
    obtain ⟨hFullOutLen, hFullOutAt⟩ := extractDagOutputs_getElem hFullOuts
    have hAllIn : (fullDesc.outputs.toList.map (·.id)).all
        (fun id => (dagNormedAfter m0 (fullDesc.nodes.toList.take fullDesc.nodes.size)).contains id) = true := by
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
    have hNeedFalse : dagNeedsInputNeNorm fullDesc.nodes.toList (fullDesc.outputs.toList.map (·.id)) m0 = false := by
      unfold dagNeedsInputNeNorm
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
        ((dagNeedsInputNeNorm (multiCoreDagDesc g hCore).nodes.toList
            ((multiCoreDagDesc g hCore).outputs.toList.map (·.id))
            (staticNormedIds (multiCoreDagDesc g hCore).staticInputs.toList) ||
          chainNeedsInputNeNorm vc.part) = true →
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
  obtain ⟨hDag, hOutSzA, hDims, _, hLow⟩ := lowerCoreToAne_multi_sound_dagNorm g opts vc.prog hCore hLower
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
  have hNeNorm' :
      (dagNeedsInputNeNorm (multiCoreDagDesc g2 hCore).nodes.toList
        ((multiCoreDagDesc g2 hCore).outputs.toList.map (·.id))
        (staticNormedIds (multiCoreDagDesc g2 hCore).staticInputs.toList) ||
        chainNeedsInputNeNorm vc.part) = true → EnvNeNorm env := by
    intro hFlag
    apply hNeNorm
    rcases Bool.or_eq_true _ _ |>.mp hFlag with hD | hC
    · simp [MultiCoreDagDesc.needsInputNeNorm, hD]
    · simp [hC]
  exact hRun env ysCore hNonNaN hNeNorm' hEval2

/-- Frozen specification form of `e2e_core_to_chain_concurrent_sound`. -/
theorem e2e_core_to_chain_concurrent_spec : Vane.Spec.S_e2e_core_to_chain_concurrent :=
  e2e_core_to_chain_concurrent_sound

end Vane.Proofs
