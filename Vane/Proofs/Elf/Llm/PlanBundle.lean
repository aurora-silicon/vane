module

import all Vane.Proofs.Elf.Llm.Layout
import all Vane.Proofs.Elf.Core.Layout
import all Vane.Elf.LlmBundle
import all Vane.VerifiedHwx
import all Vane.Hwx

import Vane.Proofs.Elf.Llm.PlanChunk

import all Vane.UnifiedChain
public import Vane.Proofs.Elf.Llm.LayoutBss
public import Vane.Proofs.Elf.Core.Plan

public section

/-! Single-chunk / bundle / rodata / extraction sub-module of `Vane.Proofs.Elf.LlmPlan` (`LlmPlanBundle`). -/

namespace Vane.Proofs.Elf.LlmPlan

open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Sections
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.LlmLayout

-- ============================================================================
-- 3. Bundle Packing & Scratch Layout Extraction
-- ============================================================================

/-- Resident ANE program slot witness tying `L.bundle.progs[pid]` to its `VerifiedHwx`. -/
structure LlmProgBound (bundleBytes : ByteArray) (p : LlmProgBundleLayout) (vh : VerifiedHwx) : Prop where
  hSeal : sealHwxWithTarget .h17 vh.hwx vh.sections = .ok vh
  hTarget : vh.info.target = .h17
  hSurfLo : 2 ≤ vh.info.surfaces.size
  hSurfHi : vh.info.surfaces.size ≤ 4
  hHwxPos : 0 < vh.hwx.size
  hHwxMax : vh.hwx.size ≤ maxFileSize
  hGenV : SectionBytesValid vh.sections.generic
  hOpV : SectionBytesValid vh.sections.operation
  hProcV : SectionBytesValid vh.sections.procedure
  hTpropV : SectionBytesValid vh.sections.textProperties
  hOut1 : vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1
  hHwxSz : p.hwxSize = vh.hwx.size
  hGenSz : p.genSize = vh.sections.generic.size
  hOpSz : p.opSize = vh.sections.operation.size
  hProcSz : p.procSize = vh.sections.procedure.size
  hTpropSz : p.tpropSize = vh.sections.textProperties.size
  hHwxAt : BytesAt (baBytes bundleBytes) p.hwxRelOff (baBytes vh.hwx)
  hGenAt : BytesAt (baBytes bundleBytes) p.genRelOff (baBytes vh.sections.generic)
  hOpAt : BytesAt (baBytes bundleBytes) p.opRelOff (baBytes vh.sections.operation)
  hProcAt : BytesAt (baBytes bundleBytes) p.procRelOff (baBytes vh.sections.procedure)
  hTpropAt : BytesAt (baBytes bundleBytes) p.tpropRelOff (baBytes vh.sections.textProperties)

/-- Prefix-monotonicity of `LlmProgBound` under appending bytes to `bundleBytes`. -/
theorem LlmProgBound.of_prefix {b1 b2 : ByteArray} {suf : List (BitVec 8)}
    {p : LlmProgBundleLayout} {vh : VerifiedHwx} (hb : baBytes b2 = baBytes b1 ++ suf)
    (hp : LlmProgBound b1 p vh) : LlmProgBound b2 p vh where
  hSeal := hp.hSeal
  hTarget := hp.hTarget
  hSurfLo := hp.hSurfLo
  hSurfHi := hp.hSurfHi
  hHwxPos := hp.hHwxPos
  hHwxMax := hp.hHwxMax
  hGenV := hp.hGenV
  hOpV := hp.hOpV
  hProcV := hp.hProcV
  hTpropV := hp.hTpropV
  hOut1 := hp.hOut1
  hHwxSz := hp.hHwxSz
  hGenSz := hp.hGenSz
  hOpSz := hp.hOpSz
  hProcSz := hp.hProcSz
  hTpropSz := hp.hTpropSz
  hHwxAt := by rw [hb]; exact hp.hHwxAt.append_left
  hGenAt := by rw [hb]; exact hp.hGenAt.append_left
  hOpAt := by rw [hb]; exact hp.hOpAt.append_left
  hProcAt := by rw [hb]; exact hp.hProcAt.append_left
  hTpropAt := by rw [hb]; exact hp.hTpropAt.append_left

/-- Disjointness & bounds witness for a chunk's `stageScratch` local offsets (`stageOutLocs` and
    `stagePackLocs`) computed by `sizeChunkStagesAux`. -/
structure ChunkScratchBounds (stages : Array CompiledStagePlan)
    (outLocs : Array (Nat × Nat)) (packLocs : Array (Array Nat)) (scratchBytes : Nat) : Prop where
  outSz : outLocs.size = stages.size
  packSz : packLocs.size = stages.size
  outMatch : ∀ s (hs : s < stages.size),
    (outLocs[s]'(outSz.symm ▸ hs)).2 = (stages[s]'hs).outSpanBytes ∧
    (outLocs[s]'(outSz.symm ▸ hs)).1 + (outLocs[s]'(outSz.symm ▸ hs)).2 ≤ scratchBytes
  packMatch : ∀ s (hs : s < stages.size),
    ∃ (hPkSz : (packLocs[s]'(packSz.symm ▸ hs)).size = (stages[s]'hs).inputRefs.size),
      ∀ j (hj : j < (stages[s]'hs).inputRefs.size) pb sls,
        (stages[s]'hs).inputRefs[j]'hj = .packed pb sls →
        (packLocs[s]'(packSz.symm ▸ hs))[j]'(hPkSz.symm ▸ hj) + pb ≤ scratchBytes
  outDisjOut : ∀ s1 (h1 : s1 < stages.size) s2 (h2 : s2 < stages.size), s1 ≠ s2 →
    BssRangesDisjoint (outLocs[s1]'(outSz.symm ▸ h1)).1 (outLocs[s1]'(outSz.symm ▸ h1)).2
      (outLocs[s2]'(outSz.symm ▸ h2)).1 (outLocs[s2]'(outSz.symm ▸ h2)).2
  outDisjPack : ∀ s1 (h1 : s1 < stages.size) s2 (h2 : s2 < stages.size)
      j (hj : j < (stages[s2]'h2).inputRefs.size) pb sls,
    (stages[s2]'h2).inputRefs[j]'hj = .packed pb sls →
    BssRangesDisjoint (outLocs[s1]'(outSz.symm ▸ h1)).1 (outLocs[s1]'(outSz.symm ▸ h1)).2
      ((packLocs[s2]'(packSz.symm ▸ h2))[j]'(by have := (packMatch s2 h2).1; omega)) pb
  packDisjPack : ∀ s (hs : s < stages.size)
      j1 (h1 : j1 < (stages[s]'hs).inputRefs.size) pb1 sls1
      j2 (h2 : j2 < (stages[s]'hs).inputRefs.size) pb2 sls2,
    j1 ≠ j2 →
    (stages[s]'hs).inputRefs[j1]'h1 = .packed pb1 sls1 →
    (stages[s]'hs).inputRefs[j2]'h2 = .packed pb2 sls2 →
    BssRangesDisjoint
      ((packLocs[s]'(packSz.symm ▸ hs))[j1]'(by have := (packMatch s hs).1; omega)) pb1
      ((packLocs[s]'(packSz.symm ▸ hs))[j2]'(by have := (packMatch s hs).1; omega)) pb2

private theorem sizePackedInputsAux_props (inRefs : List StageInputRef) (curOff : Nat) (acc : List Nat) :
    let res := sizePackedInputsAux inRefs curOff acc
    curOff ≤ res.2 ∧
    ∃ (hSz : res.1.size = acc.length + inRefs.length),
      (∀ k (hk : k < acc.length), res.1[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
      (∀ j (hj : j < inRefs.length) pb sls, inRefs[j]'hj = .packed pb sls →
        curOff ≤ res.1[acc.length + j]'(by omega) ∧
        res.1[acc.length + j]'(by omega) + pb ≤ res.2) ∧
      (∀ j1 (h1 : j1 < inRefs.length) pb1 sls1 j2 (h2 : j2 < inRefs.length) pb2 sls2,
        j1 < j2 → inRefs[j1]'h1 = .packed pb1 sls1 → inRefs[j2]'h2 = .packed pb2 sls2 →
        res.1[acc.length + j1]'(by omega) + pb1 ≤ res.1[acc.length + j2]'(by omega)) := by
  induction inRefs generalizing curOff acc with
  | nil =>
    simp only [sizePackedInputsAux, List.length_nil, Nat.add_zero]
    exact ⟨Nat.le_refl _, by simp, (fun _ _ => rfl), (fun _ hj _ _ _ => by cases hj),
      (fun _ h1 _ _ _ _ _ _ _ _ _ => by cases h1)⟩
  | cons r rest ih =>
    cases r with
    | packed pb sls =>
      dsimp only; unfold sizePackedInputsAux; dsimp only
      suffices ∀ off (hoffGe : curOff ≤ off),
          curOff ≤ (sizePackedInputsAux rest (off + pb) (off :: acc)).2 ∧
          ∃ (hSz : (sizePackedInputsAux rest (off + pb) (off :: acc)).1.size = acc.length + (StageInputRef.packed pb sls :: rest).length),
            (∀ k (hk : k < acc.length), (sizePackedInputsAux rest (off + pb) (off :: acc)).1[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
            (∀ j (hj : j < (StageInputRef.packed pb sls :: rest).length) pb' sls',
              (StageInputRef.packed pb sls :: rest)[j]'hj = .packed pb' sls' →
              curOff ≤ (sizePackedInputsAux rest (off + pb) (off :: acc)).1[acc.length + j]'(by omega) ∧
              (sizePackedInputsAux rest (off + pb) (off :: acc)).1[acc.length + j]'(by omega) + pb' ≤ (sizePackedInputsAux rest (off + pb) (off :: acc)).2) ∧
            (∀ j1 (h1 : j1 < (StageInputRef.packed pb sls :: rest).length) pb1 sls1
                j2 (h2 : j2 < (StageInputRef.packed pb sls :: rest).length) pb2 sls2,
              j1 < j2 → (StageInputRef.packed pb sls :: rest)[j1]'h1 = .packed pb1 sls1 →
              (StageInputRef.packed pb sls :: rest)[j2]'h2 = .packed pb2 sls2 →
              (sizePackedInputsAux rest (off + pb) (off :: acc)).1[acc.length + j1]'(by omega) + pb1 ≤
                (sizePackedInputsAux rest (off + pb) (off :: acc)).1[acc.length + j2]'(by omega)) from
        this (alignUpNat curOff 64) (alignUp_ge curOff 64)
      intro off hoffGe
      have hrec := ih (off + pb) (off :: acc)
      dsimp only at hrec
      obtain ⟨hEnd, hSz, hAcc, hBnd, hOrd⟩ := hrec
      have hSz' : (sizePackedInputsAux rest (off + pb) (off :: acc)).1.size = acc.length + (rest.length + 1) := by
        simp only [List.length_cons] at hSz; omega
      have hAt0 : (sizePackedInputsAux rest (off + pb) (off :: acc)).1[acc.length]'(by omega) = off := by
        have h1 := hAcc acc.length (by simp)
        simp only [List.reverse_cons] at h1
        rw [List.getElem_append_right (by simp)] at h1
        simpa using h1
      refine ⟨by omega, hSz', fun k hk => ?_, fun j hj pb' sls' hEq => ?_, fun j1 h1 pb1 sls1 j2 h2 pb2 sls2 hlt he1 he2 => ?_⟩
      · have h1 := hAcc k (by simp; omega); simp only [List.reverse_cons] at h1
        rwa [List.getElem_append_left (by simp; exact hk)] at h1
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero, StageInputRef.packed.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          simp only [Nat.add_zero, hAt0]; exact ⟨hoffGe, by omega⟩
        | succ j' =>
          have h1 := hBnd j' (by simpa using hj) pb' sls' (by simpa using hEq)
          have hidx : acc.length + (j' + 1) = (off :: acc).length + j' := by simp; omega
          simp only [hidx]; exact ⟨by omega, h1.2⟩
      · cases j1 with
        | zero =>
          cases j2 with
          | zero => omega
          | succ j2' =>
            simp only [List.getElem_cons_zero, StageInputRef.packed.injEq] at he1
            rcases he1 with ⟨rfl, rfl⟩
            have h1 := hBnd j2' (by simpa using h2) pb2 sls2 (by simpa using he2)
            have hidx : acc.length + (j2' + 1) = (off :: acc).length + j2' := by simp; omega
            simp only [Nat.add_zero, hAt0, hidx]; exact h1.1
        | succ j1' =>
          cases j2 with
          | zero => omega
          | succ j2' =>
            have h1 := hOrd j1' (by simpa using h1) pb1 sls1 j2' (by simpa using h2) pb2 sls2
              (by omega) (by simpa using he1) (by simpa using he2)
            have hi1 : acc.length + (j1' + 1) = (off :: acc).length + j1' := by simp; omega
            have hi2 : acc.length + (j2' + 1) = (off :: acc).length + j2' := by simp; omega
            simpa [hi1, hi2] using h1
    | graphInput _ | stageOutput _ _ | staticConst _ _ =>
      simp only [sizePackedInputsAux]
      have hrec := ih curOff (0 :: acc)
      dsimp only at hrec
      obtain ⟨hEnd, hSz, hAcc, hBnd, hOrd⟩ := hrec
      have hSz' : (sizePackedInputsAux rest curOff (0 :: acc)).1.size = acc.length + (rest.length + 1) := by
        simp only [List.length_cons] at hSz; omega
      refine ⟨hEnd, hSz', fun k hk => ?_, fun j hj pb' sls' hEq => ?_, fun j1 h1 pb1 sls1 j2 h2 pb2 sls2 hlt he1 he2 => ?_⟩
      · have h1 := hAcc k (by simp; omega); simp only [List.reverse_cons] at h1
        rwa [List.getElem_append_left (by simp; exact hk)] at h1
      · cases j with
        | zero => simp at hEq
        | succ j' =>
          have h1 := hBnd j' (by simpa using hj) pb' sls' (by simpa using hEq)
          have hidx : acc.length + (j' + 1) = (0 :: acc).length + j' := by simp; omega
          simpa [hidx] using h1
      · cases j1 with
        | zero => simp at he1
        | succ j1' =>
          cases j2 with
          | zero => omega
          | succ j2' =>
            have h1 := hOrd j1' (by simpa using h1) pb1 sls1 j2' (by simpa using h2) pb2 sls2
              (by omega) (by simpa using he1) (by simpa using he2)
            have hi1 : acc.length + (j1' + 1) = (0 :: acc).length + j1' := by simp; omega
            have hi2 : acc.length + (j2' + 1) = (0 :: acc).length + j2' := by simp; omega
            simpa [hi1, hi2] using h1

private theorem sizeChunkStagesAux_props (stages : Array CompiledStagePlan) (idx curOff : Nat)
    (accOut : List (Nat × Nat)) (accPack : List (Array Nat)) :
    let res := sizeChunkStagesAux stages idx curOff accOut accPack
    curOff ≤ res.2.2 ∧
    ∃ (hSz1 : res.1.size = accOut.length + (stages.size - idx))
      (hSz2 : res.2.1.size = accPack.length + (stages.size - idx)),
      (∀ k (hk : k < accOut.length), res.1[k]'(by omega) = accOut.reverse[k]'(by simp; exact hk)) ∧
      (∀ k (hk : k < accPack.length), res.2.1[k]'(by omega) = accPack.reverse[k]'(by simp; exact hk)) ∧
      (∀ s (hs : s < stages.size) (hle : idx ≤ s),
        ∃ stEnd,
          let loc := res.1[accOut.length + (s - idx)]'(by omega)
          let pk := res.2.1[accPack.length + (s - idx)]'(by omega)
          curOff ≤ loc.1 ∧ loc.2 = (stages[s]'hs).outSpanBytes ∧ loc.1 + loc.2 ≤ stEnd ∧ stEnd ≤ res.2.2 ∧
          ∃ (hPkSz : pk.size = (stages[s]'hs).inputRefs.size),
            (∀ j (hj : j < (stages[s]'hs).inputRefs.size) pb sls,
              (stages[s]'hs).inputRefs[j]'hj = .packed pb sls →
              loc.1 + loc.2 ≤ pk[j]'(hPkSz.symm ▸ hj) ∧ pk[j]'(hPkSz.symm ▸ hj) + pb ≤ stEnd) ∧
            (∀ j1 (h1 : j1 < (stages[s]'hs).inputRefs.size) pb1 sls1
                j2 (h2 : j2 < (stages[s]'hs).inputRefs.size) pb2 sls2,
              j1 < j2 → (stages[s]'hs).inputRefs[j1]'h1 = .packed pb1 sls1 →
              (stages[s]'hs).inputRefs[j2]'h2 = .packed pb2 sls2 →
              pk[j1]'(hPkSz.symm ▸ h1) + pb1 ≤ pk[j2]'(hPkSz.symm ▸ h2)) ∧
            (∀ s2 (hs2 : s2 < stages.size) (hlt2 : s < s2),
              stEnd ≤ (res.1[accOut.length + (s2 - idx)]'(by omega)).1)) := by
  suffices ∀ r idx curOff accOut accPack (hrem : stages.size - idx = r),
      let res := sizeChunkStagesAux stages idx curOff accOut accPack
      curOff ≤ res.2.2 ∧
      ∃ (hSz1 : res.1.size = accOut.length + (stages.size - idx))
        (hSz2 : res.2.1.size = accPack.length + (stages.size - idx)),
        (∀ k (hk : k < accOut.length), res.1[k]'(by omega) = accOut.reverse[k]'(by simp; exact hk)) ∧
        (∀ k (hk : k < accPack.length), res.2.1[k]'(by omega) = accPack.reverse[k]'(by simp; exact hk)) ∧
        (∀ s (hs : s < stages.size) (hle : idx ≤ s),
          ∃ stEnd,
            let loc := res.1[accOut.length + (s - idx)]'(by omega)
            let pk := res.2.1[accPack.length + (s - idx)]'(by omega)
            curOff ≤ loc.1 ∧ loc.2 = (stages[s]'hs).outSpanBytes ∧ loc.1 + loc.2 ≤ stEnd ∧ stEnd ≤ res.2.2 ∧
            ∃ (hPkSz : pk.size = (stages[s]'hs).inputRefs.size),
              (∀ j (hj : j < (stages[s]'hs).inputRefs.size) pb sls,
                (stages[s]'hs).inputRefs[j]'hj = .packed pb sls →
                loc.1 + loc.2 ≤ pk[j]'(hPkSz.symm ▸ hj) ∧ pk[j]'(hPkSz.symm ▸ hj) + pb ≤ stEnd) ∧
              (∀ j1 (h1 : j1 < (stages[s]'hs).inputRefs.size) pb1 sls1
                  j2 (h2 : j2 < (stages[s]'hs).inputRefs.size) pb2 sls2,
                j1 < j2 → (stages[s]'hs).inputRefs[j1]'h1 = .packed pb1 sls1 →
                (stages[s]'hs).inputRefs[j2]'h2 = .packed pb2 sls2 →
                pk[j1]'(hPkSz.symm ▸ h1) + pb1 ≤ pk[j2]'(hPkSz.symm ▸ h2)) ∧
              (∀ s2 (hs2 : s2 < stages.size) (hlt2 : s < s2),
                stEnd ≤ (res.1[accOut.length + (s2 - idx)]'(by omega)).1)) from
    this (stages.size - idx) idx curOff accOut accPack rfl
  intro r
  induction r with
  | zero =>
    intro idx curOff accOut accPack hrem
    dsimp only; unfold sizeChunkStagesAux
    have hge : ¬ (idx < stages.size) := by omega
    simp only [hge, ↓reduceDIte]
    exact ⟨Nat.le_refl _, by simp; omega, by simp; omega, fun _ _ => rfl, fun _ _ => rfl, fun s hs hle => by omega⟩
  | succ r ih =>
    intro idx curOff accOut accPack hrem
    have hlt : idx < stages.size := by omega
    dsimp only; unfold sizeChunkStagesAux
    simp only [hlt, ↓reduceDIte]
    let sp := stages[idx]'hlt
    let outOff := alignUpNat curOff 64
    let afterOut := outOff + sp.outSpanBytes
    let pkRes := sizePackedInputsAux sp.inputRefs.toList afterOut []
    have houtGe : curOff ≤ outOff := alignUp_ge curOff 64
    obtain ⟨hPkEnd, hPkSz, _, hPkBnd, hPkOrd⟩ := sizePackedInputsAux_props sp.inputRefs.toList afterOut []
    simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hPkSz hPkBnd hPkOrd
    have hrec := ih (idx + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack) (by omega)
    dsimp only at hrec
    obtain ⟨hEnd, hSz1, hSz2, hAcc1, hAcc2, hRest⟩ := hrec
    have hSz1' : (sizeChunkStagesAux stages (idx + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).1.size =
        accOut.length + (stages.size - idx) := by simp only [List.length_cons] at hSz1; omega
    have hSz2' : (sizeChunkStagesAux stages (idx + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).2.1.size =
        accPack.length + (stages.size - idx) := by simp only [List.length_cons] at hSz2; omega
    have hPkEnd' : outOff + sp.outSpanBytes ≤ pkRes.2 := hPkEnd
    have hCurLe : curOff ≤ (sizeChunkStagesAux stages (idx + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).2.2 := by
      omega
    refine ⟨hCurLe, hSz1', hSz2', fun k hk => ?_, fun k hk => ?_, fun s hs hle => ?_⟩
    · have h1 := hAcc1 k (by simp; omega); simp only [List.reverse_cons] at h1
      rwa [List.getElem_append_left (by simp; exact hk)] at h1
    · have h1 := hAcc2 k (by simp; omega); simp only [List.reverse_cons] at h1
      rwa [List.getElem_append_left (by simp; exact hk)] at h1
    · by_cases heq : s = idx
      · subst heq
        have hL0 : (sizeChunkStagesAux stages (s + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).1[accOut.length]'(by omega) =
            (outOff, sp.outSpanBytes) := by
          have h1 := hAcc1 accOut.length (by simp); simp only [List.reverse_cons] at h1
          rw [List.getElem_append_right (by simp)] at h1; simpa using h1
        have hP0 : (sizeChunkStagesAux stages (s + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).2.1[accPack.length]'(by omega) =
            pkRes.1 := by
          have h1 := hAcc2 accPack.length (by simp); simp only [List.reverse_cons] at h1
          rw [List.getElem_append_right (by simp)] at h1; simpa using h1
        refine ⟨pkRes.2, ?_⟩
        change let loc := (sizeChunkStagesAux stages (s + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).1[accOut.length + (s - s)]'(by omega)
          let pk := (sizeChunkStagesAux stages (s + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).2.1[accPack.length + (s - s)]'(by omega)
          curOff ≤ loc.1 ∧ loc.2 = sp.outSpanBytes ∧ loc.1 + loc.2 ≤ pkRes.2 ∧ pkRes.2 ≤ (sizeChunkStagesAux stages (s + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).2.2 ∧
          ∃ (hPkSz : pk.size = sp.inputRefs.size),
            (∀ j (hj : j < sp.inputRefs.size) pb sls, sp.inputRefs[j]'hj = .packed pb sls →
              loc.1 + loc.2 ≤ pk[j]'(hPkSz.symm ▸ hj) ∧ pk[j]'(hPkSz.symm ▸ hj) + pb ≤ pkRes.2) ∧
            (∀ j1 (h1 : j1 < sp.inputRefs.size) pb1 sls1 j2 (h2 : j2 < sp.inputRefs.size) pb2 sls2,
              j1 < j2 → sp.inputRefs[j1]'h1 = .packed pb1 sls1 → sp.inputRefs[j2]'h2 = .packed pb2 sls2 →
              pk[j1]'(hPkSz.symm ▸ h1) + pb1 ≤ pk[j2]'(hPkSz.symm ▸ h2)) ∧
            (∀ s2 (hs2 : s2 < stages.size) (hlt2 : s < s2),
              pkRes.2 ≤ ((sizeChunkStagesAux stages (s + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).1[accOut.length + (s2 - s)]'(by omega)).1)
        dsimp only
        simp only [Nat.sub_self, Nat.add_zero, hL0, hP0]
        refine ⟨houtGe, trivial, hPkEnd, hEnd, hPkSz, fun j hj pb sls hEq => hPkBnd j hj pb sls (by simpa using hEq),
          fun j1 h1 pb1 sls1 j2 h2 pb2 sls2 hlt' he1 he2 => hPkOrd j1 h1 pb1 sls1 j2 h2 pb2 sls2 hlt' (by simpa using he1) (by simpa using he2),
          fun s2 hs2 hlt2 => ?_⟩
        obtain ⟨_, h2⟩ := hRest s2 hs2 (by omega)
        have hidx2 : accOut.length + (s2 - s) = ((outOff, sp.outSpanBytes) :: accOut).length + (s2 - (s + 1)) := by
          simp; omega
        simpa [hidx2] using h2.1
      · obtain ⟨stEnd, hR⟩ := hRest s hs (by omega)
        refine ⟨stEnd, ?_⟩
        have hidx1 : accOut.length + (s - idx) = ((outOff, sp.outSpanBytes) :: accOut).length + (s - (idx + 1)) := by
          simp; omega
        have hidx2 : accPack.length + (s - idx) = (pkRes.1 :: accPack).length + (s - (idx + 1)) := by
          simp; omega
        simp only [hidx1, hidx2]
        rcases hR with ⟨hR1, hR2, hR3, hR4, hPkSzR, hR5, hR6, hR7⟩
        have hCurLeR : curOff ≤ ((sizeChunkStagesAux stages (idx + 1) pkRes.2 ((outOff, sp.outSpanBytes) :: accOut) (pkRes.1 :: accPack)).1[((outOff, sp.outSpanBytes) :: accOut).length + (s - (idx + 1))]'(by omega)).1 := by
          omega
        refine ⟨hCurLeR, hR2, hR3, hR4, hPkSzR, hR5, hR6, fun s2 hs2 hlt2 => ?_⟩
        have hidx3 : accOut.length + (s2 - idx) = ((outOff, sp.outSpanBytes) :: accOut).length + (s2 - (idx + 1)) := by
          simp; omega
        simpa [hidx3] using hR7 s2 hs2 hlt2

private theorem sizeChunkStagesAux_bounds (stages : Array CompiledStagePlan) :
    let res := sizeChunkStagesAux stages 0 0 [] []
    ChunkScratchBounds stages res.1 res.2.1 res.2.2 := by
  dsimp only
  obtain ⟨_, hSz1, hSz2, _, _, hAll⟩ := sizeChunkStagesAux_props stages 0 0 [] []
  simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hSz1 hSz2 hAll
  refine ⟨hSz1, hSz2, fun s hs => ?_, fun s hs => ?_, fun s1 h1 s2 h2 hne => ?_,
    fun s1 h1 s2 h2 j hj pb sls hEq => ?_, fun s hs j1 h1 pb1 sls1 j2 h2 pb2 sls2 hne he1 he2 => ?_⟩
  · obtain ⟨stEnd, h⟩ := hAll s hs (Nat.zero_le _)
    exact ⟨h.2.1, by omega⟩
  · obtain ⟨stEnd, _, _, _, hEnd, hPkSz, hPkBnd, _, _⟩ := hAll s hs (Nat.zero_le _)
    exact ⟨hPkSz, fun j hj pb sls hEq => by have := hPkBnd j hj pb sls hEq; omega⟩
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨stEnd, _, _, hle1, _, _, _, _, hNext⟩ := hAll s1 h1 (Nat.zero_le _)
      have hN := hNext s2 h2 hlt
      exact Or.inl (by omega)
    · obtain ⟨stEnd, _, _, hle2, _, _, _, _, hNext⟩ := hAll s2 h2 (Nat.zero_le _)
      have hN := hNext s1 h1 hgt
      exact Or.inr (by omega)
  · rcases Nat.lt_trichotomy s1 s2 with hlt | rfl | hgt
    · obtain ⟨stEnd1, _, _, hle1, _, _, _, _, hNext⟩ := hAll s1 h1 (Nat.zero_le _)
      obtain ⟨stEnd2, _, _, _, _, _, hPkBnd, _, _⟩ := hAll s2 h2 (Nat.zero_le _)
      have hN := hNext s2 h2 hlt
      have hPk := hPkBnd j hj pb sls hEq
      exact Or.inl (by omega)
    · obtain ⟨stEnd1, _, _, _, _, _, hPkBnd, _, _⟩ := hAll s1 h1 (Nat.zero_le _)
      have hPk := hPkBnd j hj pb sls hEq
      exact Or.inl hPk.1
    · obtain ⟨stEnd2, _, _, _, _, _, hPkBnd, _, hNext⟩ := hAll s2 h2 (Nat.zero_le _)
      have hN := hNext s1 h1 hgt
      have hPk := hPkBnd j hj pb sls hEq
      exact Or.inr (by omega)
  · obtain ⟨stEnd, _, _, _, _, _, _, hPkOrd, _⟩ := hAll s hs (Nat.zero_le _)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (hPkOrd j1 h1 pb1 sls1 j2 h2 pb2 sls2 hlt he1 he2)
    · exact Or.inr (hPkOrd j2 h2 pb2 sls2 j1 h1 pb1 sls1 hgt he2 he1)

private theorem packStageBlobsAux_props
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts} {expIn expOut : Array (Nat × Nat × Nat)}
    {plan : CompiledChunkPlan} (C : LlmChunkCompiled rawOnnx opts expIn expOut plan)
    (idx : Nat) (buf : ByteArray) (accP : List LlmProgBundleLayout)
    (hAcc : ∀ p ∈ accP, ∃ vh, LlmProgBound buf p vh) :
    let res := packStageBlobsAux plan.stages idx buf accP
    (∃ suf, baBytes res.1 = baBytes buf ++ suf) ∧
    ∃ (hLen : res.2.length = accP.length + (plan.stages.size - idx)),
      (∀ p ∈ res.2, ∃ vh, LlmProgBound res.1 p vh) ∧
      (∀ k (hk : k < accP.length), res.2.reverse[k]'(by simp; omega) = accP.reverse[k]'(by simp; exact hk)) ∧
      (∀ s (hs : s < plan.stages.size) (hle : idx ≤ s),
        LlmProgBound res.1 (res.2.reverse[accP.length + (s - idx)]'(by simp; omega))
          (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs))) := by
  suffices ∀ r idx buf accP (hAcc : ∀ p ∈ accP, ∃ vh, LlmProgBound buf p vh)
      (hrem : plan.stages.size - idx = r),
      let res := packStageBlobsAux plan.stages idx buf accP
      (∃ suf, baBytes res.1 = baBytes buf ++ suf) ∧
      ∃ (hLen : res.2.length = accP.length + (plan.stages.size - idx)),
        (∀ p ∈ res.2, ∃ vh, LlmProgBound res.1 p vh) ∧
        (∀ k (hk : k < accP.length), res.2.reverse[k]'(by simp; omega) = accP.reverse[k]'(by simp; exact hk)) ∧
        (∀ s (hs : s < plan.stages.size) (hle : idx ≤ s),
          LlmProgBound res.1 (res.2.reverse[accP.length + (s - idx)]'(by simp; omega))
            (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs))) from
    this (plan.stages.size - idx) idx buf accP hAcc rfl
  intro r
  induction r with
  | zero =>
    intro idx buf accP hAcc hrem
    dsimp only; unfold packStageBlobsAux
    have hge : ¬ (idx < plan.stages.size) := by omega
    simp only [hge, ↓reduceDIte]
    exact ⟨⟨[], by simp⟩, (by simp; omega), hAcc, (fun _ _ => trivial), (fun s hs hle => by omega)⟩
  | succ r ih =>
    intro idx buf accP hAcc hrem
    have hlt : idx < plan.stages.size := by omega
    dsimp only; unfold packStageBlobsAux
    simp only [hlt, ↓reduceDIte]
    let sp := plan.stages[idx]'hlt
    let vh := C.chain.stageHwx[idx]'(C.hHwxSz.symm ▸ hlt)
    have hSt := C.hStageMatch idx hlt
    have hSeal := C.chain.stageHwxSealed idx (C.hHwxSz.symm ▸ hlt)
    have hKindTgt : C.chain.kind.target = .h17 := by rw [C.hKind]; exact C.hTarget.1
    rw [hKindTgt] at hSeal
    let b1 := padToAlign buf 64
    let b2 := b1 ++ sp.hwxBytes
    let b3 := padToAlign b2 8
    let b4 := b3 ++ sp.genBytes
    let b5 := padToAlign b4 8
    let b6 := b5 ++ sp.opBytes
    let b7 := padToAlign b6 8
    let b8 := b7 ++ sp.procBytes
    let b9 := padToAlign b8 8
    let b10 := b9 ++ sp.tpropBytes
    have hb1 : ∃ s, baBytes b1 = baBytes buf ++ s := ⟨_, baBytes_padToAlign buf 64⟩
    have hb2 : baBytes b2 = baBytes b1 ++ baBytes sp.hwxBytes := baBytes_append b1 sp.hwxBytes
    have hb3 : ∃ s, baBytes b3 = baBytes b2 ++ s := ⟨_, baBytes_padToAlign b2 8⟩
    have hb4 : baBytes b4 = baBytes b3 ++ baBytes sp.genBytes := baBytes_append b3 sp.genBytes
    have hb5 : ∃ s, baBytes b5 = baBytes b4 ++ s := ⟨_, baBytes_padToAlign b4 8⟩
    have hb6 : baBytes b6 = baBytes b5 ++ baBytes sp.opBytes := baBytes_append b5 sp.opBytes
    have hb7 : ∃ s, baBytes b7 = baBytes b6 ++ s := ⟨_, baBytes_padToAlign b6 8⟩
    have hb8 : baBytes b8 = baBytes b7 ++ baBytes sp.procBytes := baBytes_append b7 sp.procBytes
    have hb9 : ∃ s, baBytes b9 = baBytes b8 ++ s := ⟨_, baBytes_padToAlign b8 8⟩
    have hb10 : baBytes b10 = baBytes b9 ++ baBytes sp.tpropBytes := baBytes_append b9 sp.tpropBytes
    rcases hb1 with ⟨s1, hs1⟩; rcases hb3 with ⟨s3, hs3⟩; rcases hb5 with ⟨s5, hs5⟩
    rcases hb7 with ⟨s7, hs7⟩; rcases hb9 with ⟨s9, hs9⟩
    have hPre2 : ∃ suf, baBytes b10 = baBytes b2 ++ suf :=
      ⟨s3 ++ baBytes sp.genBytes ++ s5 ++ baBytes sp.opBytes ++ s7 ++ baBytes sp.procBytes ++ s9 ++ baBytes sp.tpropBytes,
       by rw [hb10, hs9, hb8, hs7, hb6, hs5, hb4, hs3]; simp [List.append_assoc]⟩
    have hPre4 : ∃ suf, baBytes b10 = baBytes b4 ++ suf :=
      ⟨s5 ++ baBytes sp.opBytes ++ s7 ++ baBytes sp.procBytes ++ s9 ++ baBytes sp.tpropBytes,
       by rw [hb10, hs9, hb8, hs7, hb6, hs5]; simp [List.append_assoc]⟩
    have hPre6 : ∃ suf, baBytes b10 = baBytes b6 ++ suf :=
      ⟨s7 ++ baBytes sp.procBytes ++ s9 ++ baBytes sp.tpropBytes,
       by rw [hb10, hs9, hb8, hs7]; simp [List.append_assoc]⟩
    have hPre8 : ∃ suf, baBytes b10 = baBytes b8 ++ suf :=
      ⟨s9 ++ baBytes sp.tpropBytes, by rw [hb10, hs9]; simp [List.append_assoc]⟩
    have hPre0 : ∃ suf, baBytes b10 = baBytes buf ++ suf := by
      rcases hPre2 with ⟨su, hsu⟩
      exact ⟨s1 ++ baBytes sp.hwxBytes ++ su, by rw [hsu, hb2, hs1]; simp [List.append_assoc]⟩
    let lay : LlmProgBundleLayout := {
      hwxRelOff := b1.size, hwxSize := sp.hwxBytes.size,
      genRelOff := b3.size, genSize := sp.genBytes.size,
      opRelOff := b5.size, opSize := sp.opBytes.size,
      procRelOff := b7.size, procSize := sp.procBytes.size,
      tpropRelOff := b9.size, tpropSize := sp.tpropBytes.size
    }
    have hLayBound : LlmProgBound b10 lay vh := {
      hSeal := hSeal, hTarget := hSt.1,
      hSurfLo := hSt.2.1, hSurfHi := hSt.2.2.1, hHwxPos := hSt.2.2.2.1, hHwxMax := hSt.2.2.2.2.1,
      hGenV := hSt.2.2.2.2.2.1, hOpV := hSt.2.2.2.2.2.2.1, hProcV := hSt.2.2.2.2.2.2.2.1,
      hTpropV := hSt.2.2.2.2.2.2.2.2.1, hOut1 := hSt.2.2.2.2.2.2.2.2.2.1,
      hHwxSz := congrArg ByteArray.size hSt.2.2.2.2.2.2.2.2.2.2.1,
      hGenSz := congrArg ByteArray.size hSt.2.2.2.2.2.2.2.2.2.2.2.1,
      hOpSz := congrArg ByteArray.size hSt.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hProcSz := congrArg ByteArray.size hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hTpropSz := congrArg ByteArray.size hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hHwxAt := by
        dsimp only [lay]
        rcases hPre2 with ⟨su, hsu⟩; rw [hsu, hb2, ← baBytes_length b1, ← hSt.2.2.2.2.2.2.2.2.2.2.1]
        exact (BytesAt.self_right (baBytes b1) (baBytes sp.hwxBytes)).append_left,
      hGenAt := by
        dsimp only [lay]
        rcases hPre4 with ⟨su, hsu⟩; rw [hsu, hb4, ← baBytes_length b3, ← hSt.2.2.2.2.2.2.2.2.2.2.2.1]
        exact (BytesAt.self_right (baBytes b3) (baBytes sp.genBytes)).append_left,
      hOpAt := by
        dsimp only [lay]
        rcases hPre6 with ⟨su, hsu⟩; rw [hsu, hb6, ← baBytes_length b5, ← hSt.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact (BytesAt.self_right (baBytes b5) (baBytes sp.opBytes)).append_left,
      hProcAt := by
        dsimp only [lay]
        rcases hPre8 with ⟨su, hsu⟩; rw [hsu, hb8, ← baBytes_length b7, ← hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact (BytesAt.self_right (baBytes b7) (baBytes sp.procBytes)).append_left,
      hTpropAt := by
        dsimp only [lay]
        rw [hb10, ← baBytes_length b9, ← hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact BytesAt.self_right (baBytes b9) (baBytes sp.tpropBytes)
    }
    have hAcc' : ∀ p ∈ lay :: accP, ∃ vh', LlmProgBound b10 p vh' := fun p hp => by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hm
      · exact ⟨vh, hLayBound⟩
      · rcases hPre0 with ⟨su, hsu⟩
        rcases hAcc p hm with ⟨vh', hvh'⟩
        exact ⟨vh', hvh'.of_prefix hsu⟩
    obtain ⟨⟨sRest, hsRest⟩, hLen, hAllB, hAccEq, hRest⟩ := ih (idx + 1) b10 (lay :: accP) hAcc' (by omega)
    have hLen' : (packStageBlobsAux plan.stages (idx + 1) b10 (lay :: accP)).2.length = accP.length + (plan.stages.size - idx) := by
      simp only [List.length_cons] at hLen; omega
    refine ⟨?_, hLen', hAllB, fun k hk => ?_, fun s hs hle => ?_⟩
    · rcases hPre0 with ⟨s0, hs0⟩
      exact ⟨s0 ++ sRest, by rw [hsRest, hs0, List.append_assoc]⟩
    · have h1 := hAccEq k (by simp; omega)
      simp only [List.reverse_cons] at h1
      rwa [List.getElem_append_left (by simp; exact hk)] at h1
    · by_cases heq : s = idx
      · subst heq
        have h1 := hAccEq accP.length (by simp)
        simp only [List.reverse_cons] at h1
        rw [List.getElem_append_right (by simp)] at h1
        simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero] at h1
        have hEqAt : (packStageBlobsAux plan.stages (s + 1) b10 (lay :: accP)).2.reverse[accP.length + (s - s)]'(by simp; omega) = lay := by
          simpa using h1
        rw [hEqAt]
        exact hLayBound.of_prefix hsRest
      · have hidx : accP.length + (s - idx) = (lay :: accP).length + (s - (idx + 1)) := by simp; omega
        simpa [hidx] using hRest s hs (by omega)

private theorem packOneChunkBundle_props
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts} {expIn expOut : Array (Nat × Nat × Nat)}
    {plan : CompiledChunkPlan} (C : LlmChunkCompiled rawOnnx opts expIn expOut plan)
    (progStart : Nat) (buf : ByteArray) (accP : List LlmProgBundleLayout)
    (hAccLen : accP.length = progStart)
    (hAcc : ∀ p ∈ accP, ∃ vh, LlmProgBound buf p vh) :
    let res := packOneChunkBundle plan progStart buf accP
    (∃ suf, baBytes res.1 = baBytes buf ++ suf) ∧
    ∃ (hLen : res.2.1.length = progStart + plan.stages.size),
      res.2.2.2 = progStart + plan.stages.size ∧
      res.2.2.1.progStartIdx = progStart ∧
      ChunkScratchBounds plan.stages res.2.2.1.stageOutLocs res.2.2.1.stagePackLocs res.2.2.1.scratchBytes ∧
      (plan.constantsBlob.size > 0 → BytesAt (baBytes res.1) res.2.2.1.constRelOff (baBytes plan.constantsBlob)) ∧
      (∀ p ∈ res.2.1, ∃ vh, LlmProgBound res.1 p vh) ∧
      (∀ k (hk : k < progStart), res.2.1.reverse[k]'(by simp; omega) = accP.reverse[k]'(by simp; omega)) ∧
      (∀ s (hs : s < plan.stages.size),
        LlmProgBound res.1 (res.2.1.reverse[progStart + s]'(by simp; omega))
          (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs))) := by
  unfold packOneChunkBundle
  obtain ⟨⟨s1, hs1⟩, hLen1, hAll1, hAccEq1, hSt1⟩ := packStageBlobsAux_props C 0 buf accP hAcc
  simp only [Nat.sub_zero, hAccLen] at hLen1 hAccEq1 hSt1
  let b1 := (packStageBlobsAux plan.stages 0 buf accP).1
  have hConstSplit : ∃ (suf2 : List (BitVec 8)),
      let pair := if plan.constantsBlob.isEmpty then (b1, 0)
        else let b := padToAlign b1 64; (b ++ plan.constantsBlob, b.size)
      baBytes pair.1 = baBytes b1 ++ suf2 ∧
      (plan.constantsBlob.size > 0 → BytesAt (baBytes pair.1) pair.2 (baBytes plan.constantsBlob)) := by
    cases hce : plan.constantsBlob.isEmpty with
    | true =>
      refine ⟨[], by simp, fun hpos => ?_⟩
      cases hz : plan.constantsBlob.size with
      | zero => omega
      | succ _ => simp [ByteArray.isEmpty, hz] at hce
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hPad : ∃ s, baBytes (padToAlign b1 64) = baBytes b1 ++ s := ⟨_, baBytes_padToAlign b1 64⟩
      rcases hPad with ⟨sp, hsp⟩
      refine ⟨sp ++ baBytes plan.constantsBlob, ?_, fun _ => ?_⟩
      · rw [baBytes_append, hsp, List.append_assoc]
      · rw [baBytes_append, ← baBytes_length (padToAlign b1 64)]
        exact BytesAt.self_right _ _
  rcases hConstSplit with ⟨s2, hs2, hConstAt⟩
  refine ⟨⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩, hLen1, rfl, rfl,
    sizeChunkStagesAux_bounds plan.stages, hConstAt,
    fun p hp => by rcases hAll1 p hp with ⟨vh, hvh⟩; exact ⟨vh, hvh.of_prefix hs2⟩,
    hAccEq1, fun s hs => (hSt1 s hs (Nat.zero_le _)).of_prefix hs2⟩

end Vane.Proofs.Elf.LlmPlan
