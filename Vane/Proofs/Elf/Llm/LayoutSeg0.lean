module

public import Vane.Proofs.Elf.Llm.LayoutBundle
import all Vane.Elf.LlmBundle
import all Vane.Elf.LlmServerEmit
import all Vane.Proofs.Elf.Core.Layout
import all Vane.Proofs.Elf.Llm.StepRules
public section

/-!
# LLM Server Segment 0 Assembly (`Vane.Proofs.Elf.LlmLayoutSeg0`)

Private `.rodata` emission/layout helpers, `llmSeg0Buf`,
`assembleLlmServerRaw_layout`, and `compileLlmToServerElf_layout`.
Submodule of `Vane.Proofs.Elf.LlmLayout`.
-/
namespace Vane.Proofs.Elf.LlmLayout

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.LlmStepRules
private def toLlmStepInfo (s : LlmStepRodataLayout) : LlmStepRodataInfo :=
  ⟨s.progIdx, s.bufTableOff, s.bufCount, s.copyTableOff, s.copyCount, s.bufs, s.copies⟩

private def toLlmChunkInfo (c : LlmChunkRodataLayout) : LlmChunkRodataInfo :=
  ⟨c.stepTableOff, c.numSteps, c.outCopyTableOff, c.outCopyCount, c.xOutBssOff, c.startIdx, c.count,
   c.steps.map toLlmStepInfo, c.outCopies⟩

private theorem baBytes_emitLlmProgTableAux (buf : ByteArray) (ps : List LlmProgBundleLayout) :
    baBytes (emitLlmProgTableAux buf ps) = baBytes buf ++ ps.flatMap llmProgEntryBytes := by
  induction ps generalizing buf with
  | nil => simp [emitLlmProgTableAux]
  | cons p rest ih =>
    simp only [emitLlmProgTableAux, ih, baBytes_pushU64LE, List.flatMap_cons, llmProgEntryBytes, List.append_assoc]

private theorem baBytes_emitLlmBufDescsAux (buf : ByteArray) (seg1Vaddr : Nat) (bs : List LlmBufDesc) :
    baBytes (emitLlmBufDescsAux buf seg1Vaddr bs) = baBytes buf ++ bs.flatMap (llmBufDescBytes seg1Vaddr) := by
  induction bs generalizing buf with
  | nil => simp [emitLlmBufDescsAux]
  | cons b rest ih =>
    simp only [emitLlmBufDescsAux, ih, baBytes_pushU64LE, List.flatMap_cons, llmBufDescBytes, List.append_assoc]

private theorem baBytes_emitLlmCopyOpsAux (buf : ByteArray) (seg1Vaddr : Nat) (cps : List LlmCopyOp) :
    baBytes (emitLlmCopyOpsAux buf seg1Vaddr cps) = baBytes buf ++ cps.flatMap (llmCopyOpBytes seg1Vaddr) := by
  induction cps generalizing buf with
  | nil => simp [emitLlmCopyOpsAux]
  | cons cp rest ih =>
    simp only [emitLlmCopyOpsAux, ih, baBytes_pushU64LE, List.flatMap_cons, llmCopyOpBytes, List.append_assoc]

private theorem baBytes_emitLlmStepTableAux (buf : ByteArray) (sts : List LlmStepRodataLayout) :
    baBytes (emitLlmStepTableAux buf sts) =
      baBytes buf ++ (sts.map toLlmStepInfo).flatMap llmStepDescBytes := by
  induction sts generalizing buf with
  | nil => simp [emitLlmStepTableAux]
  | cons st rest ih =>
    simp only [emitLlmStepTableAux, ih, baBytes_pushU64LE, List.map_cons, List.flatMap_cons,
      llmStepDescBytes, toLlmStepInfo, List.append_assoc]

private theorem baBytes_emitOneLlmChunkDesc (buf : ByteArray) (seg1Vaddr : Nat) (c : LlmChunkRodataLayout) :
    baBytes (emitOneLlmChunkDesc buf seg1Vaddr c) =
      baBytes buf ++ llmChunkDescBytes seg1Vaddr (toLlmChunkInfo c) := by
  simp [emitOneLlmChunkDesc, baBytes_pushU64LE, llmChunkDescBytes, toLlmChunkInfo, List.append_assoc]

private theorem baBytes_emitLlmChunkTableAux (buf : ByteArray) (seg1Vaddr : Nat) (cs : List LlmChunkRodataLayout) :
    baBytes (emitLlmChunkTableAux buf seg1Vaddr cs) =
      baBytes buf ++ (cs.map toLlmChunkInfo).flatMap (llmChunkDescBytes seg1Vaddr) := by
  induction cs generalizing buf with
  | nil => simp [emitLlmChunkTableAux]
  | cons c rest ih =>
    simp only [emitLlmChunkTableAux, ih, baBytes_emitOneLlmChunkDesc, List.map_cons,
      List.flatMap_cons, List.append_assoc]

/-- Prefix-preserving predicate for an emitted step payload inside Segment 0 bytes. -/

private theorem baBytes_size_of_append {b1 b2 : ByteArray} {suf : List (BitVec 8)}
    (h : baBytes b2 = baBytes b1 ++ suf) : b2.size = b1.size + suf.length := by
  have := congrArg List.length h
  simpa [baBytes_length] using this

private theorem layoutLlmStepsRodataAux_inv (steps : List LlmStepPlan) (curOff : Nat)
    (acc : List LlmStepRodataLayout) :
    let res := layoutLlmStepsRodataAux steps curOff acc
    (∀ buf seg1Vaddr, buf.size = curOff →
      ∃ suf, baBytes (emitLlmStepPayloadsAux buf seg1Vaddr (res.1.drop acc.length)) = baBytes buf ++ suf ∧
        (emitLlmStepPayloadsAux buf seg1Vaddr (res.1.drop acc.length)).size = res.2 ∧
        ∀ s ∈ res.1.drop acc.length,
          LlmStepPayloadsAt (baBytes (emitLlmStepPayloadsAux buf seg1Vaddr (res.1.drop acc.length)))
            seg1Vaddr (toLlmStepInfo s)) ∧
    res.1.take acc.length = acc.reverse ∧
    res.1.length = acc.length + steps.length := by
  induction steps generalizing curOff acc with
  | nil =>
    have hdrop : acc.reverse.drop acc.length = [] := by
      rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.drop_length]
    have htake : acc.reverse.take acc.length = acc.reverse := by
      rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length]
    refine ⟨fun buf _ hsz => ⟨[], by simp [layoutLlmStepsRodataAux, hdrop, emitLlmStepPayloadsAux],
      by simp [layoutLlmStepsRodataAux, hdrop, emitLlmStepPayloadsAux, hsz],
      fun s hs => by simp [layoutLlmStepsRodataAux, hdrop] at hs⟩,
      by simp [layoutLlmStepsRodataAux, htake], by simp [layoutLlmStepsRodataAux]⟩
  | cons st rest ih =>
    unfold layoutLlmStepsRodataAux
    dsimp only
    let bufTableOff := alignUpNat curOff 8
    let afterBufs := bufTableOff + st.bufs.length * 24
    let copyPair := if st.copies.isEmpty then (0, afterBufs)
      else let co := alignUpNat afterBufs 8; (co, co + st.copies.length * 32)
    let copyTableOff := copyPair.1
    let nextOff := copyPair.2
    let lay : LlmStepRodataLayout := {
      progIdx := st.progIdx, bufTableOff := bufTableOff, bufCount := st.bufs.length,
      copyTableOff := copyTableOff, copyCount := st.copies.length, bufs := st.bufs, copies := st.copies
    }
    obtain ⟨hEmit, hTake, hLen⟩ := ih nextOff (lay :: acc)
    have hLen' : (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1.length = acc.length + 1 + rest.length := by
      simpa [List.length_cons] using hLen
    have hDropCons : (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1.drop acc.length =
        lay :: (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1.drop (acc.length + 1) := by
      have htk := hTake
      simp only [List.length_cons, List.reverse_cons] at htk
      have hget : (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1[acc.length]? = some lay := by
        have h1 : ((layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1.take (acc.length + 1))[acc.length]? = some lay := by
          rw [htk, List.getElem?_append_right (by simp)]; simp
        rwa [List.getElem?_take_of_lt (by omega)] at h1
      rw [List.drop_eq_getElem_cons (by omega)]
      have hEq : (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1[acc.length]'(by omega) = lay := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget; exact hget
      rw [hEq]
    refine ⟨fun buf seg1Vaddr hsz => ?_, ?_, ?_⟩
    · rw [hDropCons]
      unfold emitLlmStepPayloadsAux
      dsimp only
      let b1 := padToAlign buf 8
      have hb1Bytes : ∃ s1, baBytes b1 = baBytes buf ++ s1 := ⟨_, baBytes_padToAlign buf 8⟩
      have hb1Sz : b1.size = bufTableOff := by simp only [b1, bufTableOff, padToAlign_size, hsz]
      let b2 := emitLlmBufDescsAux b1 seg1Vaddr st.bufs
      have hb2Bytes : baBytes b2 = baBytes b1 ++ st.bufs.flatMap (llmBufDescBytes seg1Vaddr) :=
        baBytes_emitLlmBufDescsAux b1 seg1Vaddr st.bufs
      have hb2Sz : b2.size = afterBufs := by
        have := baBytes_size_of_append hb2Bytes
        rw [flatMap_fixed_length st.bufs (llmBufDescBytes seg1Vaddr) 24 (fun b _ => llmBufDescBytes_length seg1Vaddr b), hb1Sz] at this
        simpa [afterBufs, Nat.mul_comm] using this
      have hBufsAt : ∀ j (hj : j < st.bufs.length),
          BytesAt (baBytes b2) (bufTableOff + 24 * j) (llmBufDescBytes seg1Vaddr (st.bufs[j]'hj)) := by
        intro j hj
        rw [hb2Bytes, ← hb1Sz, ← baBytes_length b1]
        exact (flatMap_fixed_BytesAt st.bufs (llmBufDescBytes seg1Vaddr) 24
          (fun b _ => llmBufDescBytes_length seg1Vaddr b) j hj).append_right
      let b3 := if st.copies.isEmpty then b2 else emitLlmCopyOpsAux (padToAlign b2 8) seg1Vaddr st.copies
      have hb3Props : (∃ s3, baBytes b3 = baBytes b2 ++ s3) ∧ b3.size = nextOff ∧
          (∀ j (hj : j < st.copies.length),
            BytesAt (baBytes b3) (copyTableOff + 32 * j) (llmCopyOpBytes seg1Vaddr (st.copies[j]'hj))) := by
        cases hce : st.copies.isEmpty with
        | true =>
          have hnil : st.copies = [] := List.isEmpty_iff.mp hce
          refine ⟨⟨[], by simp [b3, hce]⟩, by simp [b3, nextOff, copyPair, hce, hb2Sz],
            fun j hj => by simp [hnil] at hj⟩
        | false =>
          have hb3e : b3 = emitLlmCopyOpsAux (padToAlign b2 8) seg1Vaddr st.copies := by simp [b3, hce]
          have hpadSz : (padToAlign b2 8).size = alignUpNat afterBufs 8 := by rw [padToAlign_size, hb2Sz]
          have hb3b : baBytes b3 = baBytes (padToAlign b2 8) ++ st.copies.flatMap (llmCopyOpBytes seg1Vaddr) := by
            rw [hb3e]; exact baBytes_emitLlmCopyOpsAux _ _ _
          have hb3b2 : ∃ s3, baBytes b3 = baBytes b2 ++ s3 := by
            rw [hb3b, baBytes_padToAlign]; exact ⟨_, List.append_assoc _ _ _⟩
          have hb3sz : b3.size = nextOff := by
            have := baBytes_size_of_append hb3b
            rw [flatMap_fixed_length st.copies (llmCopyOpBytes seg1Vaddr) 32 (fun cp _ => llmCopyOpBytes_length seg1Vaddr cp), hpadSz] at this
            simpa [nextOff, copyPair, hce, Nat.mul_comm] using this
          refine ⟨hb3b2, hb3sz, fun j hj => ?_⟩
          have hco : copyTableOff = alignUpNat afterBufs 8 := by simp [copyTableOff, copyPair, hce]
          rw [hco, ← hpadSz, ← baBytes_length (padToAlign b2 8), hb3b]
          exact (flatMap_fixed_BytesAt st.copies (llmCopyOpBytes seg1Vaddr) 32
            (fun cp _ => llmCopyOpBytes_length seg1Vaddr cp) j hj).append_right
      rcases hb1Bytes with ⟨s1, hs1⟩
      rcases hb3Props with ⟨⟨s3, hs3⟩, hb3sz, hCopiesAt⟩
      obtain ⟨sRest, hsRest, hFinSz, hRestAt⟩ := hEmit b3 seg1Vaddr hb3sz
      have hStepLayAt : LlmStepPayloadsAt (baBytes b3) seg1Vaddr (toLlmStepInfo lay) :=
        ⟨rfl, rfl, fun j hj => by rw [hs3]; exact (hBufsAt j hj).append_left, hCopiesAt⟩
      change ∃ suf,
        baBytes (emitLlmStepPayloadsAux b3 seg1Vaddr (List.drop (lay :: acc).length (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1)) =
          baBytes buf ++ suf ∧
        (emitLlmStepPayloadsAux b3 seg1Vaddr (List.drop (lay :: acc).length (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1)).size =
          (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).2 ∧
        ∀ s ∈ lay :: List.drop (lay :: acc).length (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1,
          LlmStepPayloadsAt (baBytes (emitLlmStepPayloadsAux b3 seg1Vaddr (List.drop (lay :: acc).length (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1)))
            seg1Vaddr (toLlmStepInfo s)
      refine ⟨s1 ++ st.bufs.flatMap (llmBufDescBytes seg1Vaddr) ++ s3 ++ sRest, ?_, hFinSz, fun s hs => ?_⟩
      · rw [hsRest, hs3, hb2Bytes, hs1]; simp [List.append_assoc]
      · simp only [List.mem_cons] at hs
        rcases hs with rfl | hmem
        · rw [hsRest]; exact hStepLayAt.mono
        · exact hRestAt s hmem
    · have htk := congrArg (List.take acc.length) hTake
      simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ acc.length),
        List.reverse_cons] at htk
      rw [List.take_append_of_le_length (by simp)] at htk
      have htr : acc.reverse.take acc.length = acc.reverse := by
        rw [show acc.length = acc.reverse.length from (List.length_reverse).symm, List.take_length]
      rwa [htr] at htk
    · change (layoutLlmStepsRodataAux rest nextOff (lay :: acc)).1.length = acc.length + (rest.length + 1)
      rw [hLen']; omega

private theorem layoutOneLlmChunkRodata_inv (plan : LlmChunkExecPlan) (curOff : Nat) :
    let res := layoutOneLlmChunkRodata plan curOff
    ∀ buf seg1Vaddr, buf.size = curOff →
      ∃ suf, baBytes (emitOneLlmChunkPayloads buf seg1Vaddr res.1) = baBytes buf ++ suf ∧
        (emitOneLlmChunkPayloads buf seg1Vaddr res.1).size = res.2 ∧
        LlmChunkPayloadsAt (baBytes (emitOneLlmChunkPayloads buf seg1Vaddr res.1))
          seg1Vaddr (toLlmChunkInfo res.1) := by
  dsimp only
  intro buf seg1Vaddr hsz
  unfold layoutOneLlmChunkRodata emitOneLlmChunkPayloads
  dsimp only
  obtain ⟨hStepsEmit, _, hStepsLen⟩ := layoutLlmStepsRodataAux_inv plan.steps curOff []
  have hSteps := hStepsEmit buf seg1Vaddr hsz
  simp only [List.length_nil, List.drop_zero] at hSteps
  rcases hSteps with ⟨s1, hs1, hsz1, hStAt⟩
  let stepLays := (layoutLlmStepsRodataAux plan.steps curOff []).1
  let b1 := emitLlmStepPayloadsAux buf seg1Vaddr stepLays
  let b2 := padToAlign b1 8
  have hb2Sz : b2.size = alignUpNat (layoutLlmStepsRodataAux plan.steps curOff []).2 8 := by
    rw [padToAlign_size, hsz1]
  let b3 := emitLlmStepTableAux b2 stepLays
  have hb3Bytes : baBytes b3 = baBytes b2 ++ (stepLays.map toLlmStepInfo).flatMap llmStepDescBytes :=
    baBytes_emitLlmStepTableAux b2 stepLays
  have hb3Sz : b3.size = alignUpNat (layoutLlmStepsRodataAux plan.steps curOff []).2 8 + stepLays.length * 48 := by
    have := baBytes_size_of_append hb3Bytes
    rw [flatMap_fixed_length (stepLays.map toLlmStepInfo) llmStepDescBytes 48 (fun x _ => llmStepDescBytes_length x),
        List.length_map, hb2Sz] at this
    simpa [Nat.mul_comm] using this
  have hStepTabAt : ∀ i (hi : i < (stepLays.map toLlmStepInfo).length),
      BytesAt (baBytes b3) (alignUpNat (layoutLlmStepsRodataAux plan.steps curOff []).2 8 + 48 * i)
        (llmStepDescBytes ((stepLays.map toLlmStepInfo)[i]'hi)) := by
    intro i hi
    rw [hb3Bytes, ← hb2Sz, ← baBytes_length b2]
    exact (flatMap_fixed_BytesAt (stepLays.map toLlmStepInfo) llmStepDescBytes 48
      (fun x _ => llmStepDescBytes_length x) i hi).append_right
  have hb3FromB1 : ∃ s23, baBytes b3 = baBytes b1 ++ s23 := by
    rw [hb3Bytes, baBytes_padToAlign]; exact ⟨_, List.append_assoc _ _ _⟩
  rcases hb3FromB1 with ⟨s23, hs23⟩
  cases hce : plan.outCopies.isEmpty with
  | true =>
    have hnil : plan.outCopies = [] := List.isEmpty_iff.mp hce
    simp only [↓reduceIte]
    refine ⟨s1 ++ s23, by rw [hs23, hs1, List.append_assoc], hb3Sz,
      by simp [toLlmChunkInfo], rfl, ?_, hStepTabAt, fun j hj => by simp [toLlmChunkInfo, hnil] at hj⟩
    intro i hi
    simp only [toLlmChunkInfo, List.getElem_map]
    rw [hs23]; exact (hStAt _ (List.getElem_mem (by simpa [toLlmChunkInfo] using hi))).mono
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let b4 := padToAlign b3 8
    have hb4Sz : b4.size = alignUpNat (alignUpNat (layoutLlmStepsRodataAux plan.steps curOff []).2 8 + stepLays.length * 48) 8 := by
      rw [padToAlign_size, hb3Sz]
    let b5 := emitLlmCopyOpsAux b4 seg1Vaddr plan.outCopies
    have hb5Bytes : baBytes b5 = baBytes b4 ++ plan.outCopies.flatMap (llmCopyOpBytes seg1Vaddr) :=
      baBytes_emitLlmCopyOpsAux b4 seg1Vaddr plan.outCopies
    have hb5FromB3 : ∃ s45, baBytes b5 = baBytes b3 ++ s45 := by
      rw [hb5Bytes, baBytes_padToAlign]; exact ⟨_, List.append_assoc _ _ _⟩
    rcases hb5FromB3 with ⟨s45, hs45⟩
    have hb5Sz : b5.size = alignUpNat (alignUpNat (layoutLlmStepsRodataAux plan.steps curOff []).2 8 + stepLays.length * 48) 8 +
        plan.outCopies.length * 32 := by
      have := baBytes_size_of_append hb5Bytes
      rw [flatMap_fixed_length plan.outCopies (llmCopyOpBytes seg1Vaddr) 32 (fun cp _ => llmCopyOpBytes_length seg1Vaddr cp), hb4Sz] at this
      simpa [Nat.mul_comm] using this
    refine ⟨s1 ++ s23 ++ s45, by rw [hs45, hs23, hs1]; simp [List.append_assoc], hb5Sz,
      by simp [toLlmChunkInfo], rfl, ?_, ?_, ?_⟩
    · intro i hi
      simp only [toLlmChunkInfo, List.getElem_map]
      rw [hs45, hs23]
      exact ((hStAt _ (List.getElem_mem (by simpa [toLlmChunkInfo] using hi))).mono).mono
    · intro i hi
      rw [hs45]; exact (hStepTabAt i hi).append_left
    · intro j hj
      dsimp only [toLlmChunkInfo]
      rw [hb5Bytes, ← hb4Sz, ← baBytes_length b4]
      exact (flatMap_fixed_BytesAt plan.outCopies (llmCopyOpBytes seg1Vaddr) 32
        (fun cp _ => llmCopyOpBytes_length seg1Vaddr cp) j hj).append_right

private theorem layoutLlmChunksRodataAux_inv (plans : List LlmChunkExecPlan) (curOff : Nat)
    (acc : List LlmChunkRodataLayout) :
    let res := layoutLlmChunksRodataAux plans curOff acc
    (∀ buf seg1Vaddr, buf.size = curOff →
      ∃ suf, baBytes (emitLlmChunkPayloadsAux buf seg1Vaddr (res.1.drop acc.length)) = baBytes buf ++ suf ∧
        (emitLlmChunkPayloadsAux buf seg1Vaddr (res.1.drop acc.length)).size = res.2 ∧
        ∀ c ∈ res.1.drop acc.length,
          LlmChunkPayloadsAt (baBytes (emitLlmChunkPayloadsAux buf seg1Vaddr (res.1.drop acc.length)))
            seg1Vaddr (toLlmChunkInfo c)) ∧
    res.1.take acc.length = acc.reverse ∧
    res.1.length = acc.length + plans.length := by
  induction plans generalizing curOff acc with
  | nil =>
    have hdrop : acc.reverse.drop acc.length = [] := by
      rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.drop_length]
    have htake : acc.reverse.take acc.length = acc.reverse := by
      rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length]
    refine ⟨fun buf _ hsz => ⟨[], by simp [layoutLlmChunksRodataAux, hdrop, emitLlmChunkPayloadsAux],
      by simp [layoutLlmChunksRodataAux, hdrop, emitLlmChunkPayloadsAux, hsz],
      fun c hc => by simp [layoutLlmChunksRodataAux, hdrop] at hc⟩,
      by simp [layoutLlmChunksRodataAux, htake], by simp [layoutLlmChunksRodataAux]⟩
  | cons p rest ih =>
    unfold layoutLlmChunksRodataAux
    dsimp only
    let one := layoutOneLlmChunkRodata p curOff
    obtain ⟨hEmit, hTake, hLen⟩ := ih one.2 (one.1 :: acc)
    have hLen' : (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1.length = acc.length + 1 + rest.length := by
      simpa [List.length_cons] using hLen
    have hDropCons : (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1.drop acc.length =
        one.1 :: (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1.drop (acc.length + 1) := by
      have htk := hTake
      simp only [List.length_cons, List.reverse_cons] at htk
      have hget : (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1[acc.length]? = some one.1 := by
        have h1 : ((layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1.take (acc.length + 1))[acc.length]? = some one.1 := by
          rw [htk, List.getElem?_append_right (by simp)]; simp
        rwa [List.getElem?_take_of_lt (by omega)] at h1
      rw [List.drop_eq_getElem_cons (by omega)]
      have hEq : (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1[acc.length]'(by omega) = one.1 := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget; exact hget
      rw [hEq]
    refine ⟨fun buf seg1Vaddr hsz => ?_, ?_, ?_⟩
    · rw [hDropCons]
      unfold emitLlmChunkPayloadsAux
      obtain ⟨s1, hs1, hsz1, hChAt⟩ := layoutOneLlmChunkRodata_inv p curOff buf seg1Vaddr hsz
      obtain ⟨sRest, hsRest, hFinSz, hRestAt⟩ := hEmit _ seg1Vaddr hsz1
      change ∃ suf,
        baBytes (emitLlmChunkPayloadsAux (emitOneLlmChunkPayloads buf seg1Vaddr one.1) seg1Vaddr
          (List.drop (one.1 :: acc).length (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1)) = baBytes buf ++ suf ∧
        (emitLlmChunkPayloadsAux (emitOneLlmChunkPayloads buf seg1Vaddr one.1) seg1Vaddr
          (List.drop (one.1 :: acc).length (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1)).size =
          (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).2 ∧
        ∀ c ∈ one.1 :: List.drop (one.1 :: acc).length (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1,
          LlmChunkPayloadsAt (baBytes (emitLlmChunkPayloadsAux (emitOneLlmChunkPayloads buf seg1Vaddr one.1) seg1Vaddr
            (List.drop (one.1 :: acc).length (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1)))
            seg1Vaddr (toLlmChunkInfo c)
      refine ⟨s1 ++ sRest, by rw [hsRest, hs1, List.append_assoc], hFinSz, fun c hc => ?_⟩
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · rw [hsRest]; exact hChAt.mono
      · exact hRestAt c hmem
    · have htk := congrArg (List.take acc.length) hTake
      simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ acc.length),
        List.reverse_cons] at htk
      rw [List.take_append_of_le_length (by simp)] at htk
      have htr : acc.reverse.take acc.length = acc.reverse := by
        rw [show acc.length = acc.reverse.length from (List.length_reverse).symm, List.take_length]
      rwa [htr] at htk
    · change (layoutLlmChunksRodataAux rest one.2 (one.1 :: acc)).1.length = acc.length + (rest.length + 1)
      rw [hLen']; omega

@[expose] def pushU64List (buf : ByteArray) : List Nat → ByteArray
  | [] => buf
  | v :: rest => pushU64List (pushU64LE buf v) rest

private theorem baBytes_pushU64List (buf : ByteArray) (vs : List Nat) :
    baBytes (pushU64List buf vs) = baBytes buf ++ vs.flatMap u64BytesLE := by
  induction vs generalizing buf with
  | nil => simp [pushU64List]
  | cons v rest ih => simp [pushU64List, ih, baBytes_pushU64LE, List.append_assoc]

private theorem pushU64List_size (buf : ByteArray) (vs : List Nat) :
    (pushU64List buf vs).size = buf.size + 8 * vs.length := by
  have h := baBytes_size_of_append (baBytes_pushU64List buf vs)
  rw [flatMap_fixed_length vs u64BytesLE 8 (fun _ _ => by simp [u64BytesLE])] at h
  exact h


private def llmSeg0Buf (bundle : AssembledLlmBundle) (startBytes : ByteArray) (cfgVals : List Nat)
    (preChunkLays decChunkLays lmChunkLays : List LlmChunkRodataLayout)
    (fnChunkLay? : Option LlmChunkRodataLayout) (seg0Len seg1Vaddr seg1MemSz : Nat) : ByteArray :=
  let b1 := emitElfHeader (ByteArray.emptyWithCapacity seg0Len)
  let b2 := emitPhdr b1 5 0 SEG0_VADDR seg0Len seg0Len
  let b3 := emitPhdr b2 6 0 seg1Vaddr 0 seg1MemSz
  let b4 := pushZeroBytes b3 (ENTRY_OFFSET - b3.size)
  let b5 := b4 ++ startBytes
  let b6 := pushZeroBytes b5 (LLM_CFG_OFFSET - b5.size)
  let b7 := pushU64List b6 cfgVals
  let b8 := pushCString b7 ABI_ANE_DEV_PATH
  let b9 := padToAlign b8 8
  let b10 := emitLlmProgTableAux b9 bundle.progs
  let b11 := emitLlmChunkPayloadsAux b10 seg1Vaddr preChunkLays
  let b12 := if preChunkLays.isEmpty then b11 else emitLlmChunkTableAux (padToAlign b11 8) seg1Vaddr preChunkLays
  let b13 := emitLlmChunkPayloadsAux b12 seg1Vaddr decChunkLays
  let b14 := emitLlmChunkTableAux (padToAlign b13 8) seg1Vaddr decChunkLays
  let b15 :=
    match fnChunkLay? with
    | none => b14
    | some fl => emitOneLlmChunkDesc (padToAlign (emitOneLlmChunkPayloads b14 seg1Vaddr fl) 8) seg1Vaddr fl
  let b16 := emitLlmChunkPayloadsAux b15 seg1Vaddr lmChunkLays
  emitLlmChunkTableAux (padToAlign b16 8) seg1Vaddr lmChunkLays

private structure LlmSeg0BytesOk (bundle : AssembledLlmBundle) (startBytes : ByteArray) (cfgVals : List Nat)
    (devPathOff progTableOff preTableOff decTableOff fnDescOff lmTableOff seg0Len seg1Vaddr seg1MemSz : Nat)
    (preChunkLays decChunkLays lmChunkLays : List LlmChunkRodataLayout)
    (fnChunkLay? : Option LlmChunkRodataLayout) (bs : List (BitVec 8)) : Prop where
  seg0Len_ge_hdr : LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8 ≤ seg0Len
  ehdr_at : BytesAt bs 0 elfHeaderBytes
  phdr0_at : BytesAt bs 64 (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len)
  phdr1_at : BytesAt bs 120 (phdrBytes 6 0 seg1Vaddr 0 seg1MemSz)
  text_at : BytesAt bs ENTRY_OFFSET (baBytes startBytes)
  cfg_at : ∀ k (hk : k < cfgVals.length), BytesAt bs (LLM_CFG_OFFSET + 8 * k) (u64BytesLE (cfgVals[k]'hk))
  devPath_at : BytesAt bs devPathOff (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8])
  progTable_at : ∀ i (hi : i < bundle.progs.length),
    BytesAt bs (progTableOff + 80 * i) (llmProgEntryBytes (bundle.progs[i]'hi))
  preChunks_payloads_at : ∀ i (hi : i < (preChunkLays.map toLlmChunkInfo).length),
    LlmChunkPayloadsAt bs seg1Vaddr ((preChunkLays.map toLlmChunkInfo)[i]'hi)
  preChunkTable_at : ∀ i (hi : i < (preChunkLays.map toLlmChunkInfo).length),
    BytesAt bs (preTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr ((preChunkLays.map toLlmChunkInfo)[i]'hi))
  decChunks_payloads_at : ∀ i (hi : i < (decChunkLays.map toLlmChunkInfo).length),
    LlmChunkPayloadsAt bs seg1Vaddr ((decChunkLays.map toLlmChunkInfo)[i]'hi)
  decChunkTable_at : ∀ i (hi : i < (decChunkLays.map toLlmChunkInfo).length),
    BytesAt bs (decTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr ((decChunkLays.map toLlmChunkInfo)[i]'hi))
  fnChunk_at : ∀ ch, fnChunkLay?.map toLlmChunkInfo = some ch →
    LlmChunkPayloadsAt bs seg1Vaddr ch ∧ BytesAt bs fnDescOff (llmChunkDescBytes seg1Vaddr ch)
  lmChunks_payloads_at : ∀ i (hi : i < (lmChunkLays.map toLlmChunkInfo).length),
    LlmChunkPayloadsAt bs seg1Vaddr ((lmChunkLays.map toLlmChunkInfo)[i]'hi)
  lmChunkTable_at : ∀ i (hi : i < (lmChunkLays.map toLlmChunkInfo).length),
    BytesAt bs (lmTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr ((lmChunkLays.map toLlmChunkInfo)[i]'hi))

private theorem llmSeg0Buf_bytesOk
    (bundle : AssembledLlmBundle) (startBytes : ByteArray) (cfgVals : List Nat)
    (seg1Vaddr seg1MemSz : Nat)
    (hStartSz : startBytes.size = 4412)
    (hCfgLen : cfgVals.length = LLM_CFG_U64_COUNT)
    (hProgsLen : bundle.progs.length = bundle.numProgs) :
    let hdrEnd := LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8
    let devPathOff := hdrEnd
    let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
    let progTableOff := alignUpNat afterDevPath 8
    let afterProgTable := progTableOff + bundle.numProgs * 80
    let prePair := layoutLlmChunksRodataAux bundle.prefillPlans afterProgTable []
    let preChunkLays := prePair.1
    let afterPrePayloads := prePair.2
    let preTabPair :=
      if preChunkLays.isEmpty then (0, afterPrePayloads)
      else let off := alignUpNat afterPrePayloads 8; (off, off + preChunkLays.length * 64)
    let preTableOff := preTabPair.1
    let afterPreTable := preTabPair.2
    let decPair := layoutLlmChunksRodataAux bundle.decodePlans afterPreTable []
    let decChunkLays := decPair.1
    let afterDecPayloads := decPair.2
    let decTableOff := alignUpNat afterDecPayloads 8
    let afterDecTable := decTableOff + decChunkLays.length * 64
    let fnTriple :=
      match bundle.finalNormPlan with
      | none => (none, 0, afterDecTable)
      | some fnp =>
        let p := layoutOneLlmChunkRodata fnp afterDecTable
        let fdo := alignUpNat p.2 8
        (some p.1, fdo, fdo + 64)
    let fnChunkLay? := fnTriple.1
    let fnDescOff := fnTriple.2.1
    let afterFnDesc := fnTriple.2.2
    let lmPair := layoutLlmChunksRodataAux bundle.lmHeadPlans afterFnDesc []
    let lmChunkLays := lmPair.1
    let afterLmPayloads := lmPair.2
    let lmTableOff := alignUpNat afterLmPayloads 8
    let seg0Len := lmTableOff + lmChunkLays.length * 64
    (llmSeg0Buf bundle startBytes cfgVals preChunkLays decChunkLays lmChunkLays fnChunkLay? seg0Len seg1Vaddr seg1MemSz).size = seg0Len →
    LlmSeg0BytesOk bundle startBytes cfgVals devPathOff progTableOff preTableOff decTableOff fnDescOff lmTableOff
      seg0Len seg1Vaddr seg1MemSz preChunkLays decChunkLays lmChunkLays fnChunkLay?
      (baBytes (llmSeg0Buf bundle startBytes cfgVals preChunkLays decChunkLays lmChunkLays fnChunkLay? seg0Len seg1Vaddr seg1MemSz)) := by
  intro hdrEnd devPathOff afterDevPath progTableOff afterProgTable
        prePair preChunkLays afterPrePayloads preTabPair preTableOff afterPreTable
        decPair decChunkLays afterDecPayloads decTableOff afterDecTable
        fnTriple fnChunkLay? fnDescOff afterFnDesc
        lmPair lmChunkLays afterLmPayloads lmTableOff seg0Len hB17Sz
  dsimp only [llmSeg0Buf] at hB17Sz ⊢
  let b1 := emitElfHeader (ByteArray.emptyWithCapacity seg0Len)
  let b2 := emitPhdr b1 5 0 SEG0_VADDR seg0Len seg0Len
  let b3 := emitPhdr b2 6 0 seg1Vaddr 0 seg1MemSz
  let b4 := pushZeroBytes b3 (ENTRY_OFFSET - b3.size)
  let b5 := b4 ++ startBytes
  let b6 := pushZeroBytes b5 (LLM_CFG_OFFSET - b5.size)
  let b7 := pushU64List b6 cfgVals
  let b8 := pushCString b7 ABI_ANE_DEV_PATH
  let b9 := padToAlign b8 8
  let b10 := emitLlmProgTableAux b9 bundle.progs
  let b11 := emitLlmChunkPayloadsAux b10 seg1Vaddr preChunkLays
  let b12 := if preChunkLays.isEmpty then b11 else emitLlmChunkTableAux (padToAlign b11 8) seg1Vaddr preChunkLays
  let b13 := emitLlmChunkPayloadsAux b12 seg1Vaddr decChunkLays
  let b14 := emitLlmChunkTableAux (padToAlign b13 8) seg1Vaddr decChunkLays
  let b15 :=
    match fnChunkLay? with
    | none => b14
    | some fl => emitOneLlmChunkDesc (padToAlign (emitOneLlmChunkPayloads b14 seg1Vaddr fl) 8) seg1Vaddr fl
  let b16 := emitLlmChunkPayloadsAux b15 seg1Vaddr lmChunkLays
  let b17 := emitLlmChunkTableAux (padToAlign b16 8) seg1Vaddr lmChunkLays
  change b17.size = seg0Len at hB17Sz
  change LlmSeg0BytesOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (baBytes b17)
  -- Byte lengths of prefix steps b1..b10
  have hb1 : baBytes b1 = elfHeaderBytes := by
    simp only [b1, baBytes_emitElfHeader]
    have h0 : baBytes (ByteArray.emptyWithCapacity seg0Len) = [] := by
      unfold baBytes ByteArray.emptyWithCapacity; rfl
    rw [h0, List.nil_append]
  have hb1Sz : b1.size = 64 := by
    have := congrArg List.length hb1
    rw [baBytes_length] at this
    exact this.trans (by decide)
  have hb2 : baBytes b2 = baBytes b1 ++ phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len := baBytes_emitPhdr _ _ _ _ _ _
  have hb2Sz : b2.size = 120 := by
    have := baBytes_size_of_append hb2; rw [hb1Sz] at this; exact this
  have hb3 : baBytes b3 = baBytes b2 ++ phdrBytes 6 0 seg1Vaddr 0 seg1MemSz := baBytes_emitPhdr _ _ _ _ _ _
  have hb3Sz : b3.size = 176 := by
    have := baBytes_size_of_append hb3; rw [hb2Sz] at this; exact this
  have hb4 : baBytes b4 = baBytes b3 ++ List.replicate (ENTRY_OFFSET - 176) 0#8 := by
    simp only [b4, hb3Sz, baBytes_pushZeroBytes]
  have hb4Sz : b4.size = ENTRY_OFFSET := by
    simp only [b4, Layout.pushZeroBytes_size, hb3Sz]; decide
  have hb5 : baBytes b5 = baBytes b4 ++ baBytes startBytes := baBytes_append _ _
  have hb5Sz : b5.size = ENTRY_OFFSET + 4412 := by
    simp only [b5, ByteArray.size_append, hb4Sz, hStartSz]
  have hb6 : baBytes b6 = baBytes b5 ++ List.replicate (LLM_CFG_OFFSET - b5.size) 0#8 := baBytes_pushZeroBytes _ _
  have hb6Sz : b6.size = LLM_CFG_OFFSET := by
    simp only [b6, Layout.pushZeroBytes_size, hb5Sz]
    exact Nat.add_sub_of_le (by decide)
  have hb7 : baBytes b7 = baBytes b6 ++ cfgVals.flatMap u64BytesLE := by
    dsimp only [b7]; exact baBytes_pushU64List b6 cfgVals
  have hb7Sz : b7.size = devPathOff := by
    dsimp only [b7, devPathOff, hdrEnd]
    rw [pushU64List_size, hb6Sz, hCfgLen, Nat.mul_comm]
  have hb8 : baBytes b8 = baBytes b7 ++ (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8]) := by
    dsimp only [b8]; rw [baBytes_pushCString, List.append_assoc]
  have hb8Sz : b8.size = afterDevPath := by
    have := baBytes_size_of_append hb8
    simp only [hb7Sz, List.length_append, baBytes_length, List.length_singleton] at this
    exact this
  have hb9 : ∃ s9, baBytes b9 = baBytes b8 ++ s9 := ⟨_, baBytes_padToAlign _ _⟩
  have hb9Sz : b9.size = progTableOff := by rw [padToAlign_size, hb8Sz]
  have hb10 : baBytes b10 = baBytes b9 ++ bundle.progs.flatMap llmProgEntryBytes :=
    baBytes_emitLlmProgTableAux _ _
  have hb10Sz : b10.size = afterProgTable := by
    have := baBytes_size_of_append hb10
    rw [flatMap_fixed_length bundle.progs llmProgEntryBytes 80 (fun p _ => llmProgEntryBytes_length p), hb9Sz, hProgsLen] at this
    simpa [afterProgTable, Nat.mul_comm] using this
  -- Chunk payloads & tables b11..b17
  obtain ⟨hPreEmit, _, _⟩ := layoutLlmChunksRodataAux_inv bundle.prefillPlans afterProgTable []
  have hPre := hPreEmit b10 seg1Vaddr hb10Sz
  simp only [List.length_nil, List.drop_zero] at hPre
  rcases hPre with ⟨s11, hs11, hb11Sz, hPrePayAt⟩
  have hb12Props : (∃ s12, baBytes b12 = baBytes b11 ++ s12) ∧ b12.size = afterPreTable ∧
      ∀ i (hi : i < (preChunkLays.map toLlmChunkInfo).length),
        BytesAt (baBytes b12) (preTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr ((preChunkLays.map toLlmChunkInfo)[i]'hi)) := by
    cases hpe : preChunkLays.isEmpty with
    | true =>
      have hnil : preChunkLays = [] := List.isEmpty_iff.mp hpe
      exact ⟨⟨[], by simp [b12, hpe]⟩, by simp only [b12, afterPreTable, preTabPair, hpe, ↓reduceIte]; exact hb11Sz,
        fun i hi => by simp [hnil] at hi⟩
    | false =>
      have hb12e : b12 = emitLlmChunkTableAux (padToAlign b11 8) seg1Vaddr preChunkLays := by simp [b12, hpe]
      have hpadSz : (padToAlign b11 8).size = alignUpNat afterPrePayloads 8 := by rw [padToAlign_size, hb11Sz]
      have hb12b : baBytes b12 = baBytes (padToAlign b11 8) ++ (preChunkLays.map toLlmChunkInfo).flatMap (llmChunkDescBytes seg1Vaddr) := by
        rw [hb12e]; exact baBytes_emitLlmChunkTableAux _ _ _
      refine ⟨by rw [hb12b, baBytes_padToAlign]; exact ⟨_, List.append_assoc _ _ _⟩, ?_, fun i hi => ?_⟩
      · have := baBytes_size_of_append hb12b
        rw [flatMap_fixed_length (preChunkLays.map toLlmChunkInfo) (llmChunkDescBytes seg1Vaddr) 64
          (fun c _ => llmChunkDescBytes_length seg1Vaddr c), List.length_map, hpadSz] at this
        simpa [afterPreTable, preTabPair, hpe, Nat.mul_comm] using this
      · have hpt : preTableOff = alignUpNat afterPrePayloads 8 := by simp [preTableOff, preTabPair, hpe]
        rw [hpt, ← hpadSz, ← baBytes_length (padToAlign b11 8), hb12b]
        exact (flatMap_fixed_BytesAt (preChunkLays.map toLlmChunkInfo) (llmChunkDescBytes seg1Vaddr) 64
          (fun c _ => llmChunkDescBytes_length seg1Vaddr c) i hi).append_right
  rcases hb12Props with ⟨⟨s12, hs12⟩, hb12Sz, hPreTabAt⟩
  obtain ⟨hDecEmit, _, _⟩ := layoutLlmChunksRodataAux_inv bundle.decodePlans afterPreTable []
  have hDec := hDecEmit b12 seg1Vaddr hb12Sz
  simp only [List.length_nil, List.drop_zero] at hDec
  rcases hDec with ⟨s13, hs13, hb13Sz, hDecPayAt⟩
  have hPad13Sz : (padToAlign b13 8).size = decTableOff := by rw [padToAlign_size, hb13Sz]
  have hb14b : baBytes b14 = baBytes (padToAlign b13 8) ++ (decChunkLays.map toLlmChunkInfo).flatMap (llmChunkDescBytes seg1Vaddr) :=
    baBytes_emitLlmChunkTableAux _ _ _
  have hb14From13 : ∃ s14, baBytes b14 = baBytes b13 ++ s14 := by
    rw [hb14b, baBytes_padToAlign]; exact ⟨_, List.append_assoc _ _ _⟩
  rcases hb14From13 with ⟨s14, hs14⟩
  have hb14Sz : b14.size = afterDecTable := by
    have := baBytes_size_of_append hb14b
    rw [flatMap_fixed_length (decChunkLays.map toLlmChunkInfo) (llmChunkDescBytes seg1Vaddr) 64
      (fun c _ => llmChunkDescBytes_length seg1Vaddr c), List.length_map, hPad13Sz] at this
    simpa [afterDecTable, Nat.mul_comm] using this
  have hDecTabAt : ∀ i (hi : i < (decChunkLays.map toLlmChunkInfo).length),
      BytesAt (baBytes b14) (decTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr ((decChunkLays.map toLlmChunkInfo)[i]'hi)) := by
    intro i hi
    rw [hb14b, ← hPad13Sz, ← baBytes_length (padToAlign b13 8)]
    exact (flatMap_fixed_BytesAt (decChunkLays.map toLlmChunkInfo) (llmChunkDescBytes seg1Vaddr) 64
      (fun c _ => llmChunkDescBytes_length seg1Vaddr c) i hi).append_right
  have hb15Props : (∃ s15, baBytes b15 = baBytes b14 ++ s15) ∧ b15.size = afterFnDesc ∧
      ∀ ch, fnChunkLay?.map toLlmChunkInfo = some ch →
        LlmChunkPayloadsAt (baBytes b15) seg1Vaddr ch ∧
        BytesAt (baBytes b15) fnDescOff (llmChunkDescBytes seg1Vaddr ch) := by
    cases hfp : bundle.finalNormPlan with
    | none =>
      have htr : fnChunkLay? = none ∧ afterFnDesc = afterDecTable := by
        simp [fnChunkLay?, afterFnDesc, fnTriple, hfp]
      refine ⟨⟨[], by simp [b15, htr.1]⟩, by simp [b15, htr.1, htr.2, hb14Sz],
        fun ch hch => by simp [htr.1] at hch⟩
    | some fnp =>
      have htr : fnChunkLay? = some (layoutOneLlmChunkRodata fnp afterDecTable).1 ∧
          fnDescOff = alignUpNat (layoutOneLlmChunkRodata fnp afterDecTable).2 8 ∧
          afterFnDesc = alignUpNat (layoutOneLlmChunkRodata fnp afterDecTable).2 8 + 64 := by
        simp [fnChunkLay?, fnDescOff, afterFnDesc, fnTriple, hfp]
      obtain ⟨sf1, hsf1, hszf1, hFnPayAt⟩ := layoutOneLlmChunkRodata_inv fnp afterDecTable b14 seg1Vaddr hb14Sz
      have hb15e : b15 = emitOneLlmChunkDesc (padToAlign (emitOneLlmChunkPayloads b14 seg1Vaddr (layoutOneLlmChunkRodata fnp afterDecTable).1) 8)
          seg1Vaddr (layoutOneLlmChunkRodata fnp afterDecTable).1 := by simp [b15, htr.1]
      have hPadFnSz : (padToAlign (emitOneLlmChunkPayloads b14 seg1Vaddr (layoutOneLlmChunkRodata fnp afterDecTable).1) 8).size = fnDescOff := by
        rw [padToAlign_size, hszf1, htr.2.1]
      have hb15b : baBytes b15 =
          baBytes (padToAlign (emitOneLlmChunkPayloads b14 seg1Vaddr (layoutOneLlmChunkRodata fnp afterDecTable).1) 8) ++
          llmChunkDescBytes seg1Vaddr (toLlmChunkInfo (layoutOneLlmChunkRodata fnp afterDecTable).1) := by
        rw [hb15e]; exact baBytes_emitOneLlmChunkDesc _ _ _
      have hb15FromPay : ∃ sf2, baBytes b15 = baBytes (emitOneLlmChunkPayloads b14 seg1Vaddr (layoutOneLlmChunkRodata fnp afterDecTable).1) ++ sf2 := by
        rw [hb15b, baBytes_padToAlign]; exact ⟨_, List.append_assoc _ _ _⟩
      rcases hb15FromPay with ⟨sf2, hsf2⟩
      have hb15Sz : b15.size = afterFnDesc := by
        have := baBytes_size_of_append hb15b
        rw [llmChunkDescBytes_length, hPadFnSz, htr.2.1, ← htr.2.2] at this; exact this
      refine ⟨⟨sf1 ++ sf2, by rw [hsf2, hsf1, List.append_assoc]⟩, hb15Sz, fun ch hch => ?_⟩
      rw [htr.1, Option.map_some, Option.some.injEq] at hch; subst hch
      refine ⟨by rw [hsf2]; exact hFnPayAt.mono, ?_⟩
      rw [hb15b, ← hPadFnSz, ← baBytes_length]
      exact BytesAt.self_right _ _
  rcases hb15Props with ⟨⟨s15, hs15⟩, hb15Sz, hFnAt⟩
  obtain ⟨hLmEmit, _, _⟩ := layoutLlmChunksRodataAux_inv bundle.lmHeadPlans afterFnDesc []
  have hLm := hLmEmit b15 seg1Vaddr hb15Sz
  simp only [List.length_nil, List.drop_zero] at hLm
  rcases hLm with ⟨s16, hs16, hb16Sz, hLmPayAt⟩
  have hPad16Sz : (padToAlign b16 8).size = lmTableOff := by rw [padToAlign_size, hb16Sz]
  have hb17b : baBytes b17 = baBytes (padToAlign b16 8) ++ (lmChunkLays.map toLlmChunkInfo).flatMap (llmChunkDescBytes seg1Vaddr) :=
    baBytes_emitLlmChunkTableAux _ _ _
  have hb17From16 : ∃ s17, baBytes b17 = baBytes b16 ++ s17 := by
    rw [hb17b, baBytes_padToAlign]; exact ⟨_, List.append_assoc _ _ _⟩
  rcases hb17From16 with ⟨s17, hs17⟩
  have hLmTabAt : ∀ i (hi : i < (lmChunkLays.map toLlmChunkInfo).length),
      BytesAt (baBytes b17) (lmTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr ((lmChunkLays.map toLlmChunkInfo)[i]'hi)) := by
    intro i hi
    rw [hb17b, ← hPad16Sz, ← baBytes_length (padToAlign b16 8)]
    exact (flatMap_fixed_BytesAt (lmChunkLays.map toLlmChunkInfo) (llmChunkDescBytes seg1Vaddr) 64
      (fun c _ => llmChunkDescBytes_length seg1Vaddr c) i hi).append_right
  have hStep : ∀ {x y z s1 : List (BitVec 8)}, (∃ s, x = y ++ s) → y = z ++ s1 → ∃ s, x = z ++ s := by
    rintro x y z s1 ⟨s, hs⟩ hy; exact ⟨s1 ++ s, by rw [hs, hy, List.append_assoc]⟩
  rcases hb9 with ⟨s9, hs9⟩
  have h15_17 : ∃ s, baBytes b17 = baBytes b15 ++ s := hStep ⟨s17, hs17⟩ hs16
  have h14_17 : ∃ s, baBytes b17 = baBytes b14 ++ s := hStep h15_17 hs15
  have h13_17 : ∃ s, baBytes b17 = baBytes b13 ++ s := hStep h14_17 hs14
  have h12_17 : ∃ s, baBytes b17 = baBytes b12 ++ s := hStep h13_17 hs13
  have h11_17 : ∃ s, baBytes b17 = baBytes b11 ++ s := hStep h12_17 hs12
  have h10_17 : ∃ s, baBytes b17 = baBytes b10 ++ s := hStep h11_17 hs11
  have h9_17  : ∃ s, baBytes b17 = baBytes b9 ++ s  := hStep h10_17 hb10
  have h8_17  : ∃ s, baBytes b17 = baBytes b8 ++ s  := hStep h9_17 hs9
  have h7_17  : ∃ s, baBytes b17 = baBytes b7 ++ s  := hStep h8_17 hb8
  have h6_17  : ∃ s, baBytes b17 = baBytes b6 ++ s  := hStep h7_17 hb7
  have h5_17  : ∃ s, baBytes b17 = baBytes b5 ++ s  := hStep h6_17 hb6
  have h4_17  : ∃ s, baBytes b17 = baBytes b4 ++ s  := hStep h5_17 hb5
  have h3_17  : ∃ s, baBytes b17 = baBytes b3 ++ s  := hStep h4_17 hb4
  have h2_17  : ∃ s, baBytes b17 = baBytes b2 ++ s  := hStep h3_17 hb3
  have h1_17  : ∃ s, baBytes b17 = baBytes b1 ++ s  := hStep h2_17 hb2
  have hBytesOfPref : ∀ {xs pre sub suf : List (BitVec 8)} {off : Nat},
      xs = (pre ++ sub) ++ suf → pre.length = off → BytesAt xs off sub := by
    intro xs pre sub suf off hxs hlen
    subst hlen; rw [hxs]; exact (BytesAt.self_right pre sub).append_left
  have hBytesOfPrefFlat : ∀ {α : Type} {xs pre suf : List (BitVec 8)} {ys : List α}
      {f : α → List (BitVec 8)} {w off i : Nat} (hi : i < ys.length),
      xs = (pre ++ ys.flatMap f) ++ suf → pre.length = off → (∀ y ∈ ys, (f y).length = w) →
      BytesAt xs (off + w * i) (f (ys[i]'hi)) := by
    intro α xs pre suf ys f w off i hi hxs hlen hfw
    subst hlen; rw [hxs]
    exact (flatMap_fixed_BytesAt ys f w hfw i hi).append_right.append_left
  refine {
    seg0Len_ge_hdr := by
      rcases h7_17 with ⟨s, hs⟩
      have hlen := baBytes_size_of_append hs
      rw [hb7Sz, hB17Sz] at hlen
      rw [hlen]; exact Nat.le_add_right _ _,
    ehdr_at := by
      rcases h1_17 with ⟨s, hs⟩
      exact hBytesOfPref (pre := []) (by rw [hs, hb1, List.nil_append]) rfl,
    phdr0_at := by
      rcases h2_17 with ⟨s, hs⟩
      exact hBytesOfPref (by rw [hs, hb2]) (by rw [baBytes_length, hb1Sz]),
    phdr1_at := by
      rcases h3_17 with ⟨s, hs⟩
      exact hBytesOfPref (by rw [hs, hb3]) (by rw [baBytes_length, hb2Sz]),
    text_at := by
      rcases h5_17 with ⟨s, hs⟩
      exact hBytesOfPref (by rw [hs, hb5]) (by rw [baBytes_length, hb4Sz]),
    cfg_at := fun k hk => by
      rcases h7_17 with ⟨s, hs⟩
      exact hBytesOfPrefFlat hk (by rw [hs, hb7]) (by rw [baBytes_length, hb6Sz]) (fun _ _ => rfl),
    devPath_at := by
      rcases h8_17 with ⟨s, hs⟩
      exact hBytesOfPref (by rw [hs, hb8]) (by rw [baBytes_length, hb7Sz]),
    progTable_at := fun i hi => by
      rcases h10_17 with ⟨s, hs⟩
      exact hBytesOfPrefFlat hi (by rw [hs, hb10]) (by rw [baBytes_length, hb9Sz]) (fun p _ => llmProgEntryBytes_length p),
    preChunks_payloads_at := fun i hi => by
      rcases h11_17 with ⟨s, hs⟩; rw [hs]; simp only [List.getElem_map]
      exact (hPrePayAt _ (List.getElem_mem (by simpa using hi))).mono,
    preChunkTable_at := fun i hi => by
      rcases h12_17 with ⟨s, hs⟩; rw [hs]; exact (hPreTabAt i hi).append_left,
    decChunks_payloads_at := fun i hi => by
      rcases h13_17 with ⟨s, hs⟩; rw [hs]; simp only [List.getElem_map]
      exact (hDecPayAt _ (List.getElem_mem (by simpa using hi))).mono,
    decChunkTable_at := fun i hi => by
      rcases h14_17 with ⟨s, hs⟩; rw [hs]; exact (hDecTabAt i hi).append_left,
    fnChunk_at := fun ch hch => by
      rcases h15_17 with ⟨s, hs⟩; rw [hs]
      obtain ⟨hp, hd⟩ := hFnAt ch hch
      exact ⟨hp.mono, hd.append_left⟩,
    lmChunks_payloads_at := fun i hi => by
      rw [hs17]; simp only [List.getElem_map]
      exact (hLmPayAt _ (List.getElem_mem (by simpa using hi))).mono,
    lmChunkTable_at := hLmTabAt
  }

/-- Extract the complete `CompiledLlmLayout` witness from `assembleLlmServerRaw`. -/
theorem assembleLlmServerRaw_layout {spec : LlmModelSpec}
    {prePlans decPlans lmPlans : Array CompiledChunkPlan} {fnPlan : Option CompiledChunkPlan}
    {bufOut : ByteArray} {srv : CompiledLlmServer}
    (hRaw : assembleLlmServerRaw spec prePlans decPlans fnPlan lmPlans = .ok (bufOut, srv)) :
    Nonempty (CompiledLlmLayout spec bufOut srv) := by
  unfold assembleLlmServerRaw at hRaw
  obtain ⟨bundle, hBun, hRaw1⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok hRaw
  obtain ⟨hBunBnd, hRaw1⟩ := Vane.Proofs.Elf.LlmLayout.ite_err_ok hRaw1
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hBunBnd
  obtain ⟨startInsns, hAsm, hRaw2⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok hRaw1
  have hInsnsEq : startInsns = llmServerStartInstrs := by
    rw [assemble_llmServerStartAsmItems] at hAsm; exact (Except.ok.inj hAsm).symm
  obtain ⟨hNotOvf, hRaw2⟩ := Vane.Proofs.Elf.LlmLayout.ite_prop_jp_ok hRaw2
  obtain ⟨hEndLe, hRaw2⟩ := Vane.Proofs.Elf.LlmLayout.ite_prop_jp_ok hRaw2
  obtain ⟨hSzEqBool, hRaw2⟩ := Vane.Proofs.Elf.LlmLayout.ite_err_ok hRaw2
  simp only [bne_eq_false_iff_eq] at hSzEqBool
  rcases Prod.mk.inj (Except.ok.inj hRaw2) with ⟨hBufEq, hSrvEq⟩
  obtain ⟨hBunPos, hBunMod, hNPPos, hNPLe, hProgsLen, ⟨hBssB⟩, hEmbAt, hCosAt, hSinAt⟩ :=
    assembleLlmBundle_layout hBun
  let startBytes := encodeInstrs startInsns
  have hStartSz : startBytes.size = 4412 := by
    dsimp only [startBytes]
    rw [hInsnsEq, Vane.Proofs.Elf.Decode.encodeInstrs_size, llmServerStartInstrs_length]; rfl
  let hdrEnd := LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8
  let devPathOff := hdrEnd
  let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
  let progTableOff := alignUpNat afterDevPath 8
  let afterProgTable := progTableOff + bundle.numProgs * 80
  let prePair := layoutLlmChunksRodataAux bundle.prefillPlans afterProgTable []
  let preChunkLays := prePair.1; let afterPrePayloads := prePair.2
  let preTabPair :=
    if preChunkLays.isEmpty then (0, afterPrePayloads)
    else let off := alignUpNat afterPrePayloads 8; (off, off + preChunkLays.length * 64)
  let preTableOff := preTabPair.1; let afterPreTable := preTabPair.2
  let decPair := layoutLlmChunksRodataAux bundle.decodePlans afterPreTable []
  let decChunkLays := decPair.1; let afterDecPayloads := decPair.2
  let decTableOff := alignUpNat afterDecPayloads 8
  let afterDecTable := decTableOff + decChunkLays.length * 64
  let fnTriple :=
    match bundle.finalNormPlan with
    | none => (none, 0, afterDecTable)
    | some fnp =>
      let p := layoutOneLlmChunkRodata fnp afterDecTable
      let fdo := alignUpNat p.2 8
      (some p.1, fdo, fdo + 64)
  let fnChunkLay? := fnTriple.1; let fnDescOff := fnTriple.2.1; let afterFnDesc := fnTriple.2.2
  let lmPair := layoutLlmChunksRodataAux bundle.lmHeadPlans afterFnDesc []
  let lmChunkLays := lmPair.1; let afterLmPayloads := lmPair.2
  let lmTableOff := alignUpNat afterLmPayloads 8
  let seg0Len := lmTableOff + lmChunkLays.length * 64
  let seg1Vaddr := alignUpNat (SEG0_VADDR + seg0Len) PAGE_ALIGN
  let seg1MemSz := alignUpNat (Nat.max 1 bundle.bss.totalBssUsed) PAGE_ALIGN
  let cfgVals : List Nat :=
    [ SEG0_VADDR + devPathOff,
      bundle.numProgs,
      SEG0_VADDR + progTableOff,
      bundle.bundleBytes.size,
      seg1Vaddr + bundle.bss.slotFdsOff,
      seg1Vaddr + bundle.bss.loadArgsOff,
      seg1Vaddr + bundle.bss.reqBufOff,
      seg1Vaddr + bundle.bss.respBufOff,
      seg1Vaddr + bundle.bss.seenSlotsOff,
      seg1Vaddr + bundle.bss.slotPosOff,
      seg1Vaddr + bundle.bss.topKBufOff,
      bundle.shmLayout.slotStride,
      bundle.shmLayout.outOffset,
      bundle.shmLayout.outBytes,
      bundle.shmLayout.totalSize,
      spec.maxSlots,
      spec.topK,
      spec.maxPrefillTokens,
      spec.ctxLen,
      spec.prefillLen,
      spec.vocabSize,
      spec.hiddenSize,
      spec.numLayers,
      spec.numKVHeads,
      spec.headDim / 2,
      spec.maskFP16.toNat,
      bundle.embedRelOff,
      bundle.cosRelOff,
      bundle.sinRelOff,
      seg1Vaddr + bundle.bss.xBufAOff,
      seg1Vaddr + bundle.bss.xBufBOff,
      seg1Vaddr + bundle.bss.cosScratchOff,
      seg1Vaddr + bundle.bss.sinScratchOff,
      seg1Vaddr + bundle.bss.maskScratchOff,
      seg1Vaddr + bundle.bss.kvNewScratchOff,
      seg1Vaddr + bundle.bss.prefillKvScratchOff,
      seg1Vaddr + bundle.bss.lmOutScratchOff,
      seg1Vaddr + bundle.bss.kvBaseOff,
      bundle.bss.kvSlotStride,
      bundle.bss.kvPersistBytes,
      bundle.bss.kvPrefillCacheBytes,
      bundle.bss.kvNewDecBytes,
      bundle.bss.kvNewPreBytes,
      bundle.bss.kvRowBytes,
      bundle.bss.xDecBytes,
      bundle.bss.xPreBytes,
      preChunkLays.length,
      if preChunkLays.isEmpty then 0 else SEG0_VADDR + preTableOff,
      decChunkLays.length,
      SEG0_VADDR + decTableOff,
      if fnChunkLay?.isSome then SEG0_VADDR + fnDescOff else 0,
      seg1Vaddr + bundle.finalNormOutBssOff,
      lmChunkLays.length,
      SEG0_VADDR + lmTableOff,
      bundle.bss.ropeDecBytes,
      bundle.bss.ropePreBytes,
      bundle.bss.maskDecBytes,
      bundle.bss.maskPreBytes,
      if !spec.prefillChunks.isEmpty then llmSurfRow spec.prefillLen else 0,
      llmSurfRow spec.ctxLen,
      (spec.ctxLen - 1) * bundle.bss.kvRowBytes,
      if !spec.prefillChunks.isEmpty then (spec.ctxLen - spec.prefillLen) * bundle.bss.kvRowBytes else 0,
      if !spec.prefillChunks.isEmpty then spec.prefillLen * bundle.bss.kvRowBytes else 0 ]
  have hBufOutSz : bufOut.size = seg0Len := by rw [← hBufEq]; exact hSzEqBool
  have hBuf17 : llmSeg0Buf bundle startBytes cfgVals preChunkLays decChunkLays lmChunkLays fnChunkLay? seg0Len seg1Vaddr seg1MemSz = bufOut := hBufEq
  have hSrvElfBuf : srv.elfBytes = baBytes bufOut := by
    have := congrArg CompiledLlmServer.elfBytes hSrvEq.symm
    rw [this, hBufEq]; rfl
  have hSrvBun : srv.bundleBytes = bundle.bundleBytes := congrArg CompiledLlmServer.bundleBytes hSrvEq.symm
  have hSrvShm : srv.shmSlotLayout = bundle.shmLayout := congrArg CompiledLlmServer.shmSlotLayout hSrvEq.symm
  have hSrvMaxSlots : srv.maxSlots = spec.maxSlots := congrArg CompiledLlmServer.maxSlots hSrvEq.symm
  have hSrvTopK : srv.topK = spec.topK := congrArg CompiledLlmServer.topK hSrvEq.symm
  have hSrvNumProgs : srv.numProgs = bundle.numProgs := congrArg CompiledLlmServer.numProgs hSrvEq.symm
  have hSrvExecCounts : srv.execCounts = bundle.execCounts := congrArg CompiledLlmServer.execCounts hSrvEq.symm
  have hBunSizeLe : bundle.bundleBytes.size ≤ MAX_LLM_BUNDLE_BYTES := by omega
  have hUserEndLe : seg1Vaddr + seg1MemSz ≤ MAX_USER_END := Nat.le_of_not_gt hEndLe
  have hOk := llmSeg0Buf_bytesOk bundle startBytes cfgVals seg1Vaddr seg1MemSz hStartSz rfl hProgsLen
    (by rw [hBuf17]; exact hBufOutSz)
  have hSrvElf : srv.elfBytes = baBytes (llmSeg0Buf bundle startBytes cfgVals preChunkLays decChunkLays lmChunkLays fnChunkLay? seg0Len seg1Vaddr seg1MemSz) := by
    rw [hSrvElfBuf, hBuf17]
  refine ⟨{
    bundle := bundle,
    bundleBytes_eq := hSrvBun,
    bundleSize_pos := by rw [hSrvBun]; exact hBunPos,
    bundleSize_le := by rw [hSrvBun]; exact hBunSizeLe,
    bundleSize_mod := by rw [hSrvBun]; exact hBunMod,
    shmLayout_eq := hSrvShm,
    maxSlots_eq := hSrvMaxSlots,
    topK_eq := hSrvTopK,
    numProgs_eq := hSrvNumProgs,
    numProgs_pos := by rw [hSrvNumProgs]; exact hNPPos,
    numProgs_le := by rw [hSrvNumProgs]; exact hNPLe,
    execCounts_eq := hSrvExecCounts,
    bssBounds := hBssB,
    embed_at := by rw [hSrvBun]; exact hEmbAt,
    cos_at := by rw [hSrvBun]; exact hCosAt,
    sin_at := by rw [hSrvBun]; exact hSinAt,
    devPathOff := devPathOff,
    devPathOff_eq := rfl,
    progTableOff := progTableOff,
    preChunks := preChunkLays.map toLlmChunkInfo,
    preTableOff := preTableOff,
    decChunks := decChunkLays.map toLlmChunkInfo,
    decTableOff := decTableOff,
    fnChunk := fnChunkLay?.map toLlmChunkInfo,
    fnDescOff := fnDescOff,
    lmChunks := lmChunkLays.map toLlmChunkInfo,
    lmTableOff := lmTableOff,
    seg0Len := seg0Len,
    seg1Vaddr := seg1Vaddr,
    seg1MemSz := seg1MemSz,
    buf_size := hBufOutSz,
    elfBytes_eq := hSrvElfBuf,
    seg0Len_ge_hdr := hOk.seg0Len_ge_hdr,
    seg1Vaddr_eq := rfl,
    seg1MemSz_eq := rfl,
    userEnd_le := hUserEndLe,
    ehdr_at := by rw [hSrvElf]; exact hOk.ehdr_at,
    phdr0_at := by rw [hSrvElf]; exact hOk.phdr0_at,
    phdr1_at := by rw [hSrvElf]; exact hOk.phdr1_at,
    text_at := by rw [hSrvElf, ← hInsnsEq]; exact hOk.text_at,
    cfg_fields := cfgVals,
    cfg_fields_len := rfl,
    cfg_fields_eq := by simp only [cfgVals, List.length_map, List.isEmpty_map, Option.isSome_map],
    cfg_at := fun k hk => by rw [hSrvElf]; exact hOk.cfg_at k hk,
    devPath_at := by rw [hSrvElf]; exact hOk.devPath_at,
    progTable_at := fun i hi => by rw [hSrvElf]; exact hOk.progTable_at i hi,
    preChunks_payloads_at := fun i hi => by rw [hSrvElf]; exact hOk.preChunks_payloads_at i hi,
    preChunkTable_at := fun i hi => by rw [hSrvElf]; exact hOk.preChunkTable_at i hi,
    decChunks_payloads_at := fun i hi => by rw [hSrvElf]; exact hOk.decChunks_payloads_at i hi,
    decChunkTable_at := fun i hi => by rw [hSrvElf]; exact hOk.decChunkTable_at i hi,
    fnChunk_at := fun ch hch => by rw [hSrvElf]; exact hOk.fnChunk_at ch hch,
    lmChunks_payloads_at := fun i hi => by rw [hSrvElf]; exact hOk.lmChunks_payloads_at i hi,
    lmChunkTable_at := fun i hi => by rw [hSrvElf]; exact hOk.lmChunkTable_at i hi
  }⟩

theorem compileLlmToServerElf_layout {spec : LlmModelSpec} {srv : CompiledLlmServer}
    (h : compileLlmToServerElf spec = .ok srv) :
    ∃ buf : ByteArray, Nonempty (CompiledLlmLayout spec buf srv) := by
  unfold compileLlmToServerElf at h
  obtain ⟨⟨⟩, _, h1⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok h
  obtain ⟨prePlans, _, h2⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok h1
  obtain ⟨decPlans, _, h3⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok h2
  have hFn : ∃ fnPlan,
      (do
        let lmHeadPlans ← compileLmHeadChunksAux spec spec.lmHeadChunks.toList []
        let (_, compiled) ← assembleLlmServerRaw spec prePlans decPlans fnPlan lmHeadPlans
        pure compiled) = .ok srv := by
    cases hsf : spec.finalNorm with
    | none => rw [hsf] at h3; dsimp only at h3; exact ⟨none, h3⟩
    | some fnOnnx =>
      rw [hsf] at h3; dsimp only at h3
      obtain ⟨p, _, hNext⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok h3; exact ⟨some p, hNext⟩
  obtain ⟨fnPlan, h4⟩ := hFn
  obtain ⟨lmPlans, _, h5⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok h4
  obtain ⟨⟨buf, srv'⟩, hRaw, h6⟩ := Vane.Proofs.Elf.LlmLayout.except_bind_ok h5
  have hEq : srv' = srv := Except.ok.inj h6
  subst hEq
  exact ⟨buf, assembleLlmServerRaw_layout hRaw⟩


end Vane.Proofs.Elf.LlmLayout
