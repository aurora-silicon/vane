module


import all Vane.Proofs.Elf.Llm.PlanBundle
import all Vane.Proofs.Elf.Llm.PlanRodata
import all Vane.Elf.LlmBundle
import all Vane.VerifiedHwx

import Vane.Proofs.Elf.Llm.PlanBundle

public section

/-! Single-chunk / bundle / rodata / extraction sub-module of `Vane.Proofs.Elf.LlmPlan` (`LlmPlanExtract`). -/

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
-- 5. Extraction of `CompiledLlmPlan` from `compileLlmToServerElf`
-- ============================================================================

private theorem maxNatList_ge_cur (xs : List Nat) (cur : Nat) : cur ≤ maxNatList xs cur := by
  induction xs generalizing cur with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (Nat.le_max_left cur x) (ih (Nat.max cur x))

private theorem maxNatList_ge_mem {xs : List Nat} {cur x : Nat} (hx : x ∈ xs) :
    x ≤ maxNatList xs cur := by
  induction xs generalizing cur with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right cur x) (maxNatList_ge_cur rest (Nat.max cur x))
    · exact ih hmem

private theorem compileLayerChunksAux_compiled {spec : LlmModelSpec} {wLen : Nat}
    {chunks : List LlmLayerChunkSpec} {acc : List CompiledChunkPlan} {out : Array CompiledChunkPlan}
    (h : compileLayerChunksAux spec wLen chunks acc = .ok out) :
    ∃ (hOutSz : out.size = acc.length + chunks.length),
      (∀ k (hk : k < acc.length), out[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
      ∀ i (hi : i < chunks.length),
        let c := chunks[i]'hi
        Nonempty (LlmChunkCompiled c.rawOnnx spec.compileOpts
          (llmLayerChunkExpectedInDims spec wLen c.layerCount)
          (llmLayerChunkExpectedOutDims spec wLen c.layerCount)
          (out[acc.length + i]'(by omega))) := by
  induction chunks generalizing acc with
  | nil =>
    simp only [compileLayerChunksAux, Except.ok.injEq] at h
    subst h; exact ⟨by simp, fun _ _ => rfl, fun _ hi => by cases hi⟩
  | cons c rest ih =>
    unfold compileLayerChunksAux at h
    obtain ⟨plan, hOne, hRest⟩ := eb_ok h
    obtain ⟨hSz, hAcc, hAll⟩ := ih hRest
    have hSz' : out.size = acc.length + (rest.length + 1) := by simp only [List.length_cons] at hSz; omega
    refine ⟨hSz', fun k hk => ?_, fun i hi => ?_⟩
    · have h1 := hAcc k (by simp; omega); simp only [List.reverse_cons] at h1
      rwa [List.getElem_append_left (by simp; exact hk)] at h1
    · cases i with
      | zero =>
        have h1 := hAcc acc.length (by simp); simp only [List.reverse_cons] at h1
        rw [List.getElem_append_right (by simp)] at h1
        simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero] at h1
        have hEq : out[acc.length + 0]'(by omega) = plan := by simpa using h1
        rw [hEq]; exact compileOneLlmChunk_compiled hOne
      | succ i' =>
        have hidx : acc.length + (i' + 1) = (plan :: acc).length + i' := by simp; omega
        simpa [hidx] using hAll i' (by simpa using hi)

private theorem compileLmHeadChunksAux_compiled {spec : LlmModelSpec}
    {chunks : List LlmLmHeadChunkSpec} {acc : List CompiledChunkPlan} {out : Array CompiledChunkPlan}
    (h : compileLmHeadChunksAux spec chunks acc = .ok out) :
    ∃ (hOutSz : out.size = acc.length + chunks.length),
      (∀ k (hk : k < acc.length), out[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
      ∀ i (hi : i < chunks.length),
        let c := chunks[i]'hi
        Nonempty (LlmChunkCompiled c.rawOnnx spec.compileOpts
          (llmLmHeadChunkExpectedInDims spec)
          (llmLmHeadChunkExpectedOutDims c.vocabCount)
          (out[acc.length + i]'(by omega))) := by
  induction chunks generalizing acc with
  | nil =>
    simp only [compileLmHeadChunksAux, Except.ok.injEq] at h
    subst h; exact ⟨by simp, fun _ _ => rfl, fun _ hi => by cases hi⟩
  | cons c rest ih =>
    unfold compileLmHeadChunksAux at h
    obtain ⟨plan, hOne, hRest⟩ := eb_ok h
    obtain ⟨hSz, hAcc, hAll⟩ := ih hRest
    have hSz' : out.size = acc.length + (rest.length + 1) := by simp only [List.length_cons] at hSz; omega
    refine ⟨hSz', fun k hk => ?_, fun i hi => ?_⟩
    · have h1 := hAcc k (by simp; omega); simp only [List.reverse_cons] at h1
      rwa [List.getElem_append_left (by simp; exact hk)] at h1
    · cases i with
      | zero =>
        have h1 := hAcc acc.length (by simp); simp only [List.reverse_cons] at h1
        rw [List.getElem_append_right (by simp)] at h1
        simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero] at h1
        have hEq : out[acc.length + 0]'(by omega) = plan := by simpa using h1
        rw [hEq]; exact compileOneLlmChunk_compiled hOne
      | succ i' =>
        have hidx : acc.length + (i' + 1) = (plan :: acc).length + i' := by simp; omega
        simpa [hidx] using hAll i' (by simpa using hi)

private theorem packChunkListAux_props
    {opts : CompileOnnxOpts}
    (plans : List CompiledChunkPlan)
    (hCompiled : ∀ i (hi : i < plans.length),
      ∃ rawOnnx expIn expOut, Nonempty (LlmChunkCompiled rawOnnx opts expIn expOut (plans[i]'hi)))
    (progStart : Nat) (buf : ByteArray)
    (accP : List LlmProgBundleLayout) (accL : List ChunkStageLocalLayout)
    (hAccLen : accP.length = progStart)
    (hAcc : ∀ p ∈ accP, ∃ vh, LlmProgBound buf p vh) :
    let res := packChunkListAux plans progStart buf accP accL
    (∃ suf, baBytes res.1 = baBytes buf ++ suf) ∧
    ∃ (hPLen : res.2.1.length = res.2.2.2)
      (hPGe : progStart ≤ res.2.2.2)
      (hLLen : res.2.2.1.length = accL.length + plans.length),
      res.2.2.1.take accL.length = accL.reverse ∧
      (∀ p ∈ res.2.1, ∃ vh, LlmProgBound res.1 p vh) ∧
      (∀ k (hk : k < progStart), res.2.1.reverse[k]'(by simp; omega) = accP.reverse[k]'(by simp; omega)) ∧
      (∀ i (hi : i < plans.length),
        let lay := res.2.2.1[accL.length + i]'(by omega)
        let p := plans[i]'hi
        progStart ≤ lay.progStartIdx ∧
        ∃ (hLayEnd : lay.progStartIdx + p.stages.size ≤ res.2.2.2),
          ChunkScratchBounds p.stages lay.stageOutLocs lay.stagePackLocs lay.scratchBytes ∧
          (p.constantsBlob.size > 0 → BytesAt (baBytes res.1) lay.constRelOff (baBytes p.constantsBlob)) ∧
          (∀ rawOnnx expIn expOut (C : LlmChunkCompiled rawOnnx opts expIn expOut p) s (hs : s < p.stages.size),
            ∃ vh, LlmProgBound res.1 (res.2.1.reverse[lay.progStartIdx + s]'(by simp; omega)) vh ∧
              vh.hwx = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).hwx ∧
              vh.sections = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).sections)) := by
  induction plans generalizing progStart buf accP accL with
  | nil =>
    dsimp only; unfold packChunkListAux; dsimp only
    refine ⟨⟨[], by simp⟩, hAccLen, Nat.le_refl _, by simp, ?_, hAcc, fun _ _ => rfl, fun _ hi => by cases hi⟩
    rw [show accL.length = accL.reverse.length from List.length_reverse.symm, List.take_length]
  | cons p rest ih =>
    dsimp only; unfold packChunkListAux; dsimp only
    rcases hCompiled 0 (by simp) with ⟨raw0, eI0, eO0, ⟨C0⟩⟩
    simp only [List.getElem_cons_zero] at C0
    have hr1 := packOneChunkBundle_props C0 progStart buf accP hAccLen hAcc
    dsimp only at hr1
    suffices ∀ (b1 : ByteArray) (ps1 : List LlmProgBundleLayout) (lay1 : ChunkStageLocalLayout) (np1 : Nat),
        packOneChunkBundle p progStart buf accP = (b1, ps1, lay1, np1) →
        let res := packChunkListAux rest np1 b1 ps1 (lay1 :: accL)
        (∃ suf, baBytes res.1 = baBytes buf ++ suf) ∧
        ∃ (hPLen : res.2.1.length = res.2.2.2)
          (hPGe : progStart ≤ res.2.2.2)
          (hLLen : res.2.2.1.length = accL.length + (p :: rest).length),
          res.2.2.1.take accL.length = accL.reverse ∧
          (∀ q ∈ res.2.1, ∃ vh, LlmProgBound res.1 q vh) ∧
          (∀ k (hk : k < progStart), res.2.1.reverse[k]'(by simp; omega) = accP.reverse[k]'(by simp; omega)) ∧
          (∀ i (hi : i < (p :: rest).length),
            let lay := res.2.2.1[accL.length + i]'(by omega)
            let q := (p :: rest)[i]'hi
            progStart ≤ lay.progStartIdx ∧
            ∃ (hLayEnd : lay.progStartIdx + q.stages.size ≤ res.2.2.2),
              ChunkScratchBounds q.stages lay.stageOutLocs lay.stagePackLocs lay.scratchBytes ∧
              (q.constantsBlob.size > 0 → BytesAt (baBytes res.1) lay.constRelOff (baBytes q.constantsBlob)) ∧
              (∀ rawOnnx expIn expOut (C : LlmChunkCompiled rawOnnx opts expIn expOut q) s (hs : s < q.stages.size),
                ∃ vh, LlmProgBound res.1 (res.2.1.reverse[lay.progStartIdx + s]'(by simp; omega)) vh ∧
                  vh.hwx = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).hwx ∧
                  vh.sections = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).sections)) from
      this (packOneChunkBundle p progStart buf accP).1 (packOneChunkBundle p progStart buf accP).2.1
        (packOneChunkBundle p progStart buf accP).2.2.1 (packOneChunkBundle p progStart buf accP).2.2.2 rfl
    intro b1 ps1 lay1 np1 hr1Eq
    simp only [hr1Eq] at hr1
    dsimp only at hr1 ⊢
    obtain ⟨⟨s1, hs1⟩, hLen1, hNext1, hStIdx1, hScr1, hConst1, hAll1, hAccEq1, hVh1⟩ := hr1
    have hCompRest : ∀ i (hi : i < rest.length),
        ∃ rawOnnx expIn expOut, Nonempty (LlmChunkCompiled rawOnnx opts expIn expOut (rest[i]'hi)) :=
      fun i hi => hCompiled (i + 1) (by simp; omega)
    obtain ⟨⟨s2, hs2⟩, hLen2, hGe2, hLayLen2, hLayTk2, hAll2, hAccEq2, hRest2⟩ :=
      ih hCompRest np1 b1 ps1 (lay1 :: accL) (by omega) hAll1
    have hLayLen' : (packChunkListAux rest np1 b1 ps1 (lay1 :: accL)).2.2.1.length =
        accL.length + (rest.length + 1) := by simp only [List.length_cons] at hLayLen2; omega
    have hLayTk' : (packChunkListAux rest np1 b1 ps1 (lay1 :: accL)).2.2.1.take accL.length = accL.reverse := by
      have h := congrArg (List.take accL.length) hLayTk2
      simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons] at h
      rw [List.take_append_of_le_length (by simp)] at h
      exact h.trans (by rw [show accL.length = accL.reverse.length from List.length_reverse.symm, List.take_length])
    refine ⟨⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩, hLen2, by omega, hLayLen', hLayTk', hAll2,
      fun k hk => (hAccEq2 k (by omega)).trans (hAccEq1 k hk), fun i hi => ?_⟩
    cases i with
    | zero =>
      have hTakeLen : accL.length < ((packChunkListAux rest np1 b1 ps1 (lay1 :: accL)).2.2.1.take (accL.length + 1)).length := by
        have h1 : (lay1 :: accL).length = accL.length + 1 := rfl
        rw [← h1, hLayTk2]; simp
      have hAt0 : (packChunkListAux rest np1 b1 ps1 (lay1 :: accL)).2.2.1[accL.length]'(by omega) = lay1 := by
        have h1 : ((packChunkListAux rest np1 b1 ps1 (lay1 :: accL)).2.2.1.take (accL.length + 1))[accL.length]'hTakeLen = lay1 := by
          have hEq1 : (lay1 :: accL).length = accL.length + 1 := rfl
          simp only [← hEq1, hLayTk2, List.reverse_cons]
          rw [List.getElem_append_right (by simp)]; simp
        rwa [List.getElem_take] at h1
      simp only [Nat.add_zero, List.getElem_cons_zero, hAt0]
      refine ⟨by omega, by omega, hScr1, fun hpos => by rw [hs2]; exact (hConst1 hpos).append_left,
        fun raw' eI' eO' C' s hs => ?_⟩
      have hPrev := hAccEq2 (lay1.progStartIdx + s) (by omega)
      rw [hPrev]
      have hp1 := hVh1 s hs
      have hSt0 := C0.hStageMatch s hs
      have hSt' := C'.hStageMatch s hs
      refine ⟨C0.chain.stageHwx[s]'(C0.hHwxSz.symm ▸ hs), by simp only [hStIdx1]; exact hp1.of_prefix hs2, ?_, ?_⟩
      · rw [← hSt0.2.2.2.2.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2.2.2.2.1]
      · cases h1 : (C0.chain.stageHwx[s]'(C0.hHwxSz.symm ▸ hs)).sections
        cases h2 : (C'.chain.stageHwx[s]'(C'.hHwxSz.symm ▸ hs)).sections
        have hg := hSt0.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.1
        have ho := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hp := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have ht := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [h1, h2] at hg ho hp ht
        simp only at hg ho hp ht
        rw [hg, ho, hp, ht]
    | succ i' =>
      have h1 := hRest2 i' (by simpa using hi)
      have hidx : accL.length + (i' + 1) = (lay1 :: accL).length + i' := by simp; omega
      simp only [hidx, List.getElem_cons_succ]
      rcases h1 with ⟨h1a, h1b, h1c, h1d, h1e⟩
      exact ⟨by omega, h1b, h1c, h1d, h1e⟩

private theorem verifiedHwx_eq_of_hwx_sections {v1 v2 : VerifiedHwx}
    (h1 : sealHwxWithTarget .h17 v1.hwx v1.sections = .ok v1)
    (h2 : sealHwxWithTarget .h17 v2.hwx v2.sections = .ok v2)
    (hh : v1.hwx = v2.hwx) (hs : v1.sections = v2.sections) : v1 = v2 := by
  rw [hh, hs] at h1
  rw [h1] at h2
  exact Except.ok.inj h2

private theorem buildDecodeChunkExecPlansAux_props (bss : LlmBssLayout)
    (specs : List LlmLayerChunkSpec) (plans : List CompiledChunkPlan)
    (locals : List ChunkStageLocalLayout) (ci : Nat) (acc : List LlmChunkExecPlan)
    {res : List LlmChunkExecPlan}
    (h : buildDecodeChunkExecPlansAux bss specs plans locals ci acc = .ok res) :
    ∃ (hLenP : specs.length = plans.length)
      (hLenL : specs.length = locals.length)
      (hResLen : res.length = acc.length + specs.length),
      res.take acc.length = acc.reverse ∧
      ∀ i (hi : i < specs.length),
        let c := specs[i]'hi
        let p := plans[i]'(by omega)
        let l := locals[i]'(by omega)
        let ep := res[acc.length + i]'(by omega)
        buildChunkStepsAux p l (llmDecodeGraphInLocs bss (ci + i) c.layerStart c.layerCount) bss.stageScratchOff 0 [] = .ok ep.steps ∧
        buildChunkOutCopiesAux p.outputRefs.toList (llmDecodeDstOffs bss (ci + i) c.layerCount) l.stageOutLocs bss.stageScratchOff [] = .ok ep.outCopies ∧
        ep.xOutBssOff = (if (ci + i) % 2 == 0 then bss.xBufBOff else bss.xBufAOff) ∧
        ep.startIdx = c.layerStart ∧ ep.count = c.layerCount := by
  induction specs generalizing plans locals ci acc with
  | nil =>
    cases plans <;> cases locals <;> simp [buildDecodeChunkExecPlansAux] at h
    subst h
    exact ⟨rfl, rfl, by simp, by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length],
      fun _ hi => by cases hi⟩
  | cons c cs ih =>
    cases plans with
    | nil => simp [buildDecodeChunkExecPlansAux] at h
    | cons p ps =>
      cases locals with
      | nil => simp [buildDecodeChunkExecPlansAux] at h
      | cons l ls =>
        unfold buildDecodeChunkExecPlansAux at h; dsimp only at h
        obtain ⟨steps, hSteps, h1⟩ := eb_ok h
        obtain ⟨outCopies, hOut, hRest⟩ := eb_ok h1
        let ep0 : LlmChunkExecPlan := {
          steps := steps, outCopies := outCopies,
          xOutBssOff := if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff,
          startIdx := c.layerStart, count := c.layerCount
        }
        obtain ⟨hLen1, hLen2, hResLen, hResTk, hAll⟩ := ih ps ls (ci + 1) (ep0 :: acc) hRest
        have hResLen' : res.length = acc.length + (cs.length + 1) := by simp only [List.length_cons] at hResLen; omega
        have hResTk' : res.take acc.length = acc.reverse := by
          have h := congrArg (List.take acc.length) hResTk
          simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons] at h
          rw [List.take_append_of_le_length (by simp)] at h
          exact h.trans (by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length])
        refine ⟨by simp [hLen1], by simp [hLen2], hResLen', hResTk', fun i hi => ?_⟩
        cases i with
        | zero =>
          have hTakeLen : acc.length < (res.take (acc.length + 1)).length := by
            have h1 : (ep0 :: acc).length = acc.length + 1 := rfl
            rw [← h1, hResTk]; simp
          have hAt0 : res[acc.length]'(by omega) = ep0 := by
            have h1 : (res.take (acc.length + 1))[acc.length]'hTakeLen = ep0 := by
              have hEq1 : (ep0 :: acc).length = acc.length + 1 := rfl
              simp only [← hEq1, hResTk, List.reverse_cons]; rw [List.getElem_append_right (by simp)]; simp
            rwa [List.getElem_take] at h1
          have hInEq : ([(LLM_BASE_BSS, if ci % 2 == 0 then bss.xBufAOff else bss.xBufBOff, bss.xDecBytes),
              (LLM_BASE_BSS, bss.cosScratchOff, bss.ropeDecBytes),
              (LLM_BASE_BSS, bss.sinScratchOff, bss.ropeDecBytes),
              (LLM_BASE_BSS, bss.maskScratchOff, bss.maskDecBytes)] ++
              buildDecodeKvInsAux bss.kvPersistBytes c.layerStart 0 c.layerCount []).toArray =
              llmDecodeGraphInLocs bss ci c.layerStart c.layerCount := by
            unfold llmDecodeGraphInLocs llmDecodeKvIns
            rw [buildDecodeKvInsAux_eq]; simp
          have hOutEq : ((if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff, bss.xDecBytes) ::
              buildLayerKvDstsAux bss.kvNewScratchOff bss.kvNewDecBytes 0 c.layerCount []) =
              llmDecodeDstOffs bss ci c.layerCount := by
            unfold llmDecodeDstOffs llmLayerKvDsts
            rw [buildLayerKvDstsAux_eq]; simp
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hAt0]
          exact ⟨hInEq ▸ hSteps, hOutEq ▸ hOut, rfl, rfl, rfl⟩
        | succ i' =>
          have h1 := hAll i' (by simpa using hi)
          have hidx : acc.length + (i' + 1) = (ep0 :: acc).length + i' := by simp; omega
          have hci : ci + (i' + 1) = ci + 1 + i' := by omega
          simpa [hidx, hci] using h1

private theorem buildPrefillChunkExecPlansAux_props (bss : LlmBssLayout)
    (specs : List LlmLayerChunkSpec) (plans : List CompiledChunkPlan)
    (locals : List ChunkStageLocalLayout) (ci : Nat) (acc : List LlmChunkExecPlan)
    {res : List LlmChunkExecPlan}
    (h : buildPrefillChunkExecPlansAux bss specs plans locals ci acc = .ok res) :
    ∃ (hLenP : specs.length = plans.length)
      (hLenL : specs.length = locals.length)
      (hResLen : res.length = acc.length + specs.length),
      res.take acc.length = acc.reverse ∧
      ∀ i (hi : i < specs.length),
        let c := specs[i]'hi
        let p := plans[i]'(by omega)
        let l := locals[i]'(by omega)
        let ep := res[acc.length + i]'(by omega)
        buildChunkStepsAux p l (llmPrefillGraphInLocs bss (ci + i) c.layerCount) bss.stageScratchOff 0 [] = .ok ep.steps ∧
        buildChunkOutCopiesAux p.outputRefs.toList (llmPrefillDstOffs bss (ci + i) c.layerCount) l.stageOutLocs bss.stageScratchOff [] = .ok ep.outCopies ∧
        ep.xOutBssOff = (if (ci + i) % 2 == 0 then bss.xBufBOff else bss.xBufAOff) ∧
        ep.startIdx = c.layerStart ∧ ep.count = c.layerCount := by
  induction specs generalizing plans locals ci acc with
  | nil =>
    cases plans <;> cases locals <;> simp [buildPrefillChunkExecPlansAux] at h
    subst h
    exact ⟨rfl, rfl, by simp, by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length],
      fun _ hi => by cases hi⟩
  | cons c cs ih =>
    cases plans with
    | nil => simp [buildPrefillChunkExecPlansAux] at h
    | cons p ps =>
      cases locals with
      | nil => simp [buildPrefillChunkExecPlansAux] at h
      | cons l ls =>
        unfold buildPrefillChunkExecPlansAux at h; dsimp only at h
        obtain ⟨steps, hSteps, h1⟩ := eb_ok h
        obtain ⟨outCopies, hOut, hRest⟩ := eb_ok h1
        let ep0 : LlmChunkExecPlan := {
          steps := steps, outCopies := outCopies,
          xOutBssOff := if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff,
          startIdx := c.layerStart, count := c.layerCount
        }
        obtain ⟨hLen1, hLen2, hResLen, hResTk, hAll⟩ := ih ps ls (ci + 1) (ep0 :: acc) hRest
        have hResLen' : res.length = acc.length + (cs.length + 1) := by simp only [List.length_cons] at hResLen; omega
        have hResTk' : res.take acc.length = acc.reverse := by
          have h := congrArg (List.take acc.length) hResTk
          simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons] at h
          rw [List.take_append_of_le_length (by simp)] at h
          exact h.trans (by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length])
        refine ⟨by simp [hLen1], by simp [hLen2], hResLen', hResTk', fun i hi => ?_⟩
        cases i with
        | zero =>
          have hTakeLen : acc.length < (res.take (acc.length + 1)).length := by
            have h1 : (ep0 :: acc).length = acc.length + 1 := rfl
            rw [← h1, hResTk]; simp
          have hAt0 : res[acc.length]'(by omega) = ep0 := by
            have h1 : (res.take (acc.length + 1))[acc.length]'hTakeLen = ep0 := by
              have hEq1 : (ep0 :: acc).length = acc.length + 1 := rfl
              simp only [← hEq1, hResTk, List.reverse_cons]; rw [List.getElem_append_right (by simp)]; simp
            rwa [List.getElem_take] at h1
          have hInEq : ([(LLM_BASE_BSS, if ci % 2 == 0 then bss.xBufAOff else bss.xBufBOff, bss.xPreBytes),
              (LLM_BASE_BSS, bss.cosScratchOff, bss.ropePreBytes),
              (LLM_BASE_BSS, bss.sinScratchOff, bss.ropePreBytes),
              (LLM_BASE_BSS, bss.maskScratchOff, bss.maskPreBytes)] ++
              buildPrefillKvInsAux bss.prefillKvScratchOff bss.kvPrefillCacheBytes 0 c.layerCount []).toArray =
              llmPrefillGraphInLocs bss ci c.layerCount := by
            unfold llmPrefillGraphInLocs llmPrefillKvIns
            rw [buildPrefillKvInsAux_eq]; simp
          have hOutEq : ((if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff, bss.xPreBytes) ::
              buildLayerKvDstsAux bss.kvNewScratchOff bss.kvNewPreBytes 0 c.layerCount []) =
              llmPrefillDstOffs bss ci c.layerCount := by
            unfold llmPrefillDstOffs llmLayerKvDsts
            rw [buildLayerKvDstsAux_eq]; simp
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hAt0]
          exact ⟨hInEq ▸ hSteps, hOutEq ▸ hOut, rfl, rfl, rfl⟩
        | succ i' =>
          have h1 := hAll i' (by simpa using hi)
          have hidx : acc.length + (i' + 1) = (ep0 :: acc).length + i' := by simp; omega
          have hci : ci + (i' + 1) = ci + 1 + i' := by omega
          simpa [hidx, hci] using h1

private theorem buildLmHeadChunkExecPlansAux_props (bss : LlmBssLayout) (xNormBssOff : Nat)
    (specs : List LlmLmHeadChunkSpec) (plans : List CompiledChunkPlan)
    (locals : List ChunkStageLocalLayout) (acc : List LlmChunkExecPlan)
    {res : List LlmChunkExecPlan}
    (h : buildLmHeadChunkExecPlansAux bss xNormBssOff specs plans locals acc = .ok res) :
    ∃ (hLenP : specs.length = plans.length)
      (hLenL : specs.length = locals.length)
      (hResLen : res.length = acc.length + specs.length),
      res.take acc.length = acc.reverse ∧
      ∀ i (hi : i < specs.length),
        let c := specs[i]'hi
        let p := plans[i]'(by omega)
        let l := locals[i]'(by omega)
        let ep := res[acc.length + i]'(by omega)
        buildChunkStepsAux p l #[(LLM_BASE_BSS, xNormBssOff, bss.xDecBytes)] bss.stageScratchOff 0 [] = .ok ep.steps ∧
        buildChunkOutCopiesAux p.outputRefs.toList [(bss.lmOutScratchOff, llmSurfSpan c.vocabCount 1 1)] l.stageOutLocs bss.stageScratchOff [] = .ok ep.outCopies ∧
        ep.xOutBssOff = bss.lmOutScratchOff ∧ ep.startIdx = c.vocabStart ∧ ep.count = c.vocabCount := by
  induction specs generalizing plans locals acc with
  | nil =>
    cases plans <;> cases locals <;> simp [buildLmHeadChunkExecPlansAux] at h
    subst h
    exact ⟨rfl, rfl, by simp, by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length],
      fun _ hi => by cases hi⟩
  | cons c cs ih =>
    cases plans with
    | nil => simp [buildLmHeadChunkExecPlansAux] at h
    | cons p ps =>
      cases locals with
      | nil => simp [buildLmHeadChunkExecPlansAux] at h
      | cons l ls =>
        unfold buildLmHeadChunkExecPlansAux at h; dsimp only at h
        obtain ⟨steps, hSteps, h1⟩ := eb_ok h
        obtain ⟨outCopies, hOut, hRest⟩ := eb_ok h1
        let ep0 : LlmChunkExecPlan := {
          steps := steps, outCopies := outCopies,
          xOutBssOff := bss.lmOutScratchOff, startIdx := c.vocabStart, count := c.vocabCount
        }
        obtain ⟨hLen1, hLen2, hResLen, hResTk, hAll⟩ := ih ps ls (ep0 :: acc) hRest
        have hResLen' : res.length = acc.length + (cs.length + 1) := by simp only [List.length_cons] at hResLen; omega
        have hResTk' : res.take acc.length = acc.reverse := by
          have h := congrArg (List.take acc.length) hResTk
          simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons] at h
          rw [List.take_append_of_le_length (by simp)] at h
          exact h.trans (by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length])
        refine ⟨by simp [hLen1], by simp [hLen2], hResLen', hResTk', fun i hi => ?_⟩
        cases i with
        | zero =>
          have hTakeLen : acc.length < (res.take (acc.length + 1)).length := by
            have h1 : (ep0 :: acc).length = acc.length + 1 := rfl
            rw [← h1, hResTk]; simp
          have hAt0 : res[acc.length]'(by omega) = ep0 := by
            have h1 : (res.take (acc.length + 1))[acc.length]'hTakeLen = ep0 := by
              have hEq1 : (ep0 :: acc).length = acc.length + 1 := rfl
              simp only [← hEq1, hResTk, List.reverse_cons]; rw [List.getElem_append_right (by simp)]; simp
            rwa [List.getElem_take] at h1
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hAt0]
          exact ⟨hSteps, hOut, rfl, rfl, rfl⟩
        | succ i' =>
          have h1 := hAll i' (by simpa using hi)
          have hidx : acc.length + (i' + 1) = (ep0 :: acc).length + i' := by simp; omega
          simpa [hidx] using h1

private theorem pushZeroBytes_prefix (buf : ByteArray) (n : Nat) :
    ∃ suf, baBytes (pushZeroBytes buf n) = baBytes buf ++ suf := by
  induction n generalizing buf with
  | zero => exact ⟨[], by simp [pushZeroBytes]⟩
  | succ k ih =>
    unfold pushZeroBytes
    obtain ⟨suf, hs⟩ := ih (buf.push 0)
    rw [hs, baBytes_push]; exact ⟨0#8 :: suf, by simp [List.append_assoc]⟩

private theorem llmSurfSpan_mono_c {c1 c2 h w : Nat} (hle : c1 ≤ c2) :
    llmSurfSpan c1 h w ≤ llmSurfSpan c2 h w :=
  Nat.mul_le_mul_right _ hle

/-- Intermediate witness linking `assembleLlmServerRaw` to a `CompiledLlmLayout` with
    explicit `L.bundle = bundle`, `L.bssBounds = hBssB`, and `ChunkRodataMatches` for all 4 lists. -/
private structure RawRodataLayout (spec : LlmModelSpec) (bufOut : ByteArray) (srv : CompiledLlmServer)
    (bundle : AssembledLlmBundle) (hBssB : LlmBssBounds spec bundle.numProgs bundle.bss) where
  L : CompiledLlmLayout spec bufOut srv
  hBundle : L.bundle = bundle
  hStageScrEq : L.bssBounds.stageScratchBytes = hBssB.stageScratchBytes
  hKvNewScrEq : L.bssBounds.kvNewScratchBytes = hBssB.kvNewScratchBytes
  hPreKvScrEq : L.bssBounds.prefillKvScratchBytes = hBssB.prefillKvScratchBytes
  hLmOutScrEq : L.bssBounds.lmOutScratchBytes = hBssB.lmOutScratchBytes
  hPreLen : L.preChunks.length = bundle.prefillPlans.length
  hPreRd : ∀ ci (hci : ci < bundle.prefillPlans.length),
    ChunkRodataMatches (bundle.prefillPlans[ci]'hci) (L.preChunks[ci]'(hPreLen.symm ▸ hci))
  hDecLen : L.decChunks.length = bundle.decodePlans.length
  hDecRd : ∀ ci (hci : ci < bundle.decodePlans.length),
    ChunkRodataMatches (bundle.decodePlans[ci]'hci) (L.decChunks[ci]'(hDecLen.symm ▸ hci))
  hFnRd : match bundle.finalNormPlan, L.fnChunk with
    | none, none => True
    | some ep, some rd => ChunkRodataMatches ep rd
    | _, _ => False
  hLmLen : L.lmChunks.length = bundle.lmHeadPlans.length
  hLmRd : ∀ ci (hci : ci < bundle.lmHeadPlans.length),
    ChunkRodataMatches (bundle.lmHeadPlans[ci]'hci) (L.lmChunks[ci]'(hLmLen.symm ▸ hci))

private theorem assembleLlmServerRaw_rodata_layout {spec : LlmModelSpec}
    {prePlans decPlans lmPlans : Array CompiledChunkPlan} {fnPlan : Option CompiledChunkPlan}
    {bufOut : ByteArray} {srv : CompiledLlmServer} {bundle : AssembledLlmBundle}
    (hRaw : assembleLlmServerRaw spec prePlans decPlans fnPlan lmPlans = .ok (bufOut, srv))
    (hBunGiven : assembleLlmBundle spec prePlans decPlans fnPlan lmPlans = .ok bundle)
    (hBssB : LlmBssBounds spec bundle.numProgs bundle.bss) :
    Nonempty (RawRodataLayout spec bufOut srv bundle hBssB) := by
  unfold assembleLlmServerRaw at hRaw
  obtain ⟨bundle', hBun', hRaw1⟩ := eb_ok hRaw
  have hBunEq : bundle' = bundle := Except.ok.inj (hBun'.symm.trans hBunGiven)
  subst bundle'
  obtain ⟨hBunBnd, hRaw1⟩ := LlmLayout.ite_err_ok hRaw1
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hBunBnd
  obtain ⟨startInsns, hAsm, hRaw2⟩ := eb_ok hRaw1
  have hInsnsEq : startInsns = LlmStepRules.llmServerStartInstrs := by
    rw [LlmStepRules.assemble_llmServerStartAsmItems] at hAsm; exact (Except.ok.inj hAsm).symm
  obtain ⟨_, hRaw2⟩ := LlmLayout.ite_prop_jp_ok hRaw2
  obtain ⟨hEndLe, hRaw2⟩ := LlmLayout.ite_prop_jp_ok hRaw2
  obtain ⟨hSzEqBool, hRaw2⟩ := LlmLayout.ite_err_ok hRaw2
  simp only [bne_eq_false_iff_eq] at hSzEqBool
  rcases Prod.mk.inj (Except.ok.inj hRaw2) with ⟨hBufEq, hSrvEq⟩
  obtain ⟨hBunPos, hBunMod, hNPPos, hNPLe, hProgsLen, _, hEmbAt, hCosAt, hSinAt⟩ :=
    assembleLlmBundle_layout hBunGiven
  let startBytes := AArch64.encodeInstrs startInsns
  have hStartSz : startBytes.size = 4412 := by
    dsimp only [startBytes]
    rw [hInsnsEq, Vane.Proofs.Elf.Decode.encodeInstrs_size, LlmStepRules.llmServerStartInstrs_length]; rfl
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
    [ SEG0_VADDR + devPathOff, bundle.numProgs, SEG0_VADDR + progTableOff, bundle.bundleBytes.size,
      seg1Vaddr + bundle.bss.slotFdsOff, seg1Vaddr + bundle.bss.loadArgsOff,
      seg1Vaddr + bundle.bss.reqBufOff, seg1Vaddr + bundle.bss.respBufOff,
      seg1Vaddr + bundle.bss.seenSlotsOff, seg1Vaddr + bundle.bss.slotPosOff,
      seg1Vaddr + bundle.bss.topKBufOff, bundle.shmLayout.slotStride, bundle.shmLayout.outOffset,
      bundle.shmLayout.outBytes, bundle.shmLayout.totalSize, spec.maxSlots, spec.topK,
      spec.maxPrefillTokens, spec.ctxLen, spec.prefillLen, spec.vocabSize, spec.hiddenSize,
      spec.numLayers, spec.numKVHeads, spec.headDim / 2, spec.maskFP16.toNat,
      bundle.embedRelOff, bundle.cosRelOff, bundle.sinRelOff,
      seg1Vaddr + bundle.bss.xBufAOff, seg1Vaddr + bundle.bss.xBufBOff,
      seg1Vaddr + bundle.bss.cosScratchOff, seg1Vaddr + bundle.bss.sinScratchOff,
      seg1Vaddr + bundle.bss.maskScratchOff, seg1Vaddr + bundle.bss.kvNewScratchOff,
      seg1Vaddr + bundle.bss.prefillKvScratchOff, seg1Vaddr + bundle.bss.lmOutScratchOff,
      seg1Vaddr + bundle.bss.kvBaseOff, bundle.bss.kvSlotStride, bundle.bss.kvPersistBytes,
      bundle.bss.kvPrefillCacheBytes, bundle.bss.kvNewDecBytes, bundle.bss.kvNewPreBytes,
      bundle.bss.kvRowBytes, bundle.bss.xDecBytes, bundle.bss.xPreBytes,
      preChunkLays.length, if preChunkLays.isEmpty then 0 else SEG0_VADDR + preTableOff,
      decChunkLays.length, SEG0_VADDR + decTableOff,
      if fnChunkLay?.isSome then SEG0_VADDR + fnDescOff else 0,
      seg1Vaddr + bundle.finalNormOutBssOff, lmChunkLays.length, SEG0_VADDR + lmTableOff,
      bundle.bss.ropeDecBytes, bundle.bss.ropePreBytes, bundle.bss.maskDecBytes, bundle.bss.maskPreBytes,
      if !spec.prefillChunks.isEmpty then llmSurfRow spec.prefillLen else 0,
      llmSurfRow spec.ctxLen, (spec.ctxLen - 1) * bundle.bss.kvRowBytes,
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
  have hOk := llmSeg0Buf_bytesOk bundle startBytes cfgVals seg1Vaddr seg1MemSz hStartSz rfl hProgsLen hSzEqBool
  have hSrvElf : srv.elfBytes = baBytes (llmSeg0Buf bundle startBytes cfgVals preChunkLays decChunkLays lmChunkLays fnChunkLay? seg0Len seg1Vaddr seg1MemSz) := by
    rw [hSrvElfBuf, hBuf17]
  obtain ⟨hPreRdLen, _, hPreRdAt⟩ := layoutLlmChunksRodataAux_matches bundle.prefillPlans afterProgTable []
  simp only [List.length_nil, Nat.zero_add] at hPreRdLen hPreRdAt
  obtain ⟨hDecRdLen, _, hDecRdAt⟩ := layoutLlmChunksRodataAux_matches bundle.decodePlans afterPreTable []
  simp only [List.length_nil, Nat.zero_add] at hDecRdLen hDecRdAt
  obtain ⟨hLmRdLen, _, hLmRdAt⟩ := layoutLlmChunksRodataAux_matches bundle.lmHeadPlans afterFnDesc []
  simp only [List.length_nil, Nat.zero_add] at hLmRdLen hLmRdAt
  let L : CompiledLlmLayout spec bufOut srv := {
    bundle := bundle, bundleBytes_eq := hSrvBun,
    bundleSize_pos := by rw [hSrvBun]; exact hBunPos,
    bundleSize_le := by rw [hSrvBun]; omega,
    bundleSize_mod := by rw [hSrvBun]; exact hBunMod,
    shmLayout_eq := hSrvShm, maxSlots_eq := hSrvMaxSlots, topK_eq := hSrvTopK,
    numProgs_eq := hSrvNumProgs,
    numProgs_pos := by rw [hSrvNumProgs]; exact hNPPos,
    numProgs_le := by rw [hSrvNumProgs]; exact hNPLe,
    execCounts_eq := hSrvExecCounts, bssBounds := hBssB,
    embed_at := by rw [hSrvBun]; exact hEmbAt,
    cos_at := by rw [hSrvBun]; exact hCosAt,
    sin_at := by rw [hSrvBun]; exact hSinAt,
    devPathOff := devPathOff, devPathOff_eq := rfl, progTableOff := progTableOff,
    preChunks := preChunkLays.map toLlmChunkInfo, preTableOff := preTableOff,
    decChunks := decChunkLays.map toLlmChunkInfo, decTableOff := decTableOff,
    fnChunk := fnChunkLay?.map toLlmChunkInfo, fnDescOff := fnDescOff,
    lmChunks := lmChunkLays.map toLlmChunkInfo, lmTableOff := lmTableOff,
    seg0Len := seg0Len, seg1Vaddr := seg1Vaddr, seg1MemSz := seg1MemSz,
    buf_size := hBufOutSz, elfBytes_eq := hSrvElfBuf,
    seg0Len_ge_hdr := hOk.seg0Len_ge_hdr, seg1Vaddr_eq := rfl, seg1MemSz_eq := rfl,
    userEnd_le := Nat.le_of_not_gt hEndLe,
    ehdr_at := by rw [hSrvElf]; exact hOk.ehdr_at,
    phdr0_at := by rw [hSrvElf]; exact hOk.phdr0_at,
    phdr1_at := by rw [hSrvElf]; exact hOk.phdr1_at,
    text_at := by rw [hSrvElf, ← hInsnsEq]; exact hOk.text_at,
    cfg_fields := cfgVals, cfg_fields_len := rfl,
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
  }
  refine ⟨{
    L := L, hBundle := rfl,
    hStageScrEq := rfl, hKvNewScrEq := rfl, hPreKvScrEq := rfl, hLmOutScrEq := rfl,
    hPreLen := by change (preChunkLays.map toLlmChunkInfo).length = _; rw [List.length_map, hPreRdLen],
    hPreRd := fun ci hci => by simpa [L, List.getElem_map] using hPreRdAt ci hci,
    hDecLen := by change (decChunkLays.map toLlmChunkInfo).length = _; rw [List.length_map, hDecRdLen],
    hDecRd := fun ci hci => by simpa [L, List.getElem_map] using hDecRdAt ci hci,
    hFnRd := by
      dsimp only [L, fnChunkLay?, fnTriple]
      cases bundle.finalNormPlan with
      | none => trivial
      | some fnp => exact layoutOneLlmChunkRodata_matches fnp afterDecTable,
    hLmLen := by change (lmChunkLays.map toLlmChunkInfo).length = _; rw [List.length_map, hLmRdLen],
    hLmRd := fun ci hci => by simpa [L, List.getElem_map] using hLmRdAt ci hci
  }⟩

private def packFnOpt
    (r2 : ByteArray × List LlmProgBundleLayout × List ChunkStageLocalLayout × Nat)
    (fnPlan : Option CompiledChunkPlan) :
    ByteArray × List LlmProgBundleLayout × Option ChunkStageLocalLayout × Nat :=
  match fnPlan with
  | none => (r2.1, r2.2.1, none, r2.2.2.2)
  | some fp =>
    let r := packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1
    (r.1, r.2.1, some r.2.2.1, r.2.2.2)

private structure UnpackedLlmBundle (spec : LlmModelSpec)
    (prePlans decPlans lmPlans : Array CompiledChunkPlan) (fnPlan : Option CompiledChunkPlan)
    (bundle : AssembledLlmBundle) where
  ec : LlmExecPlanCounts
  r1 : ByteArray × List LlmProgBundleLayout × List ChunkStageLocalLayout × Nat
  r2 : ByteArray × List LlmProgBundleLayout × List ChunkStageLocalLayout × Nat
  r3 : ByteArray × List LlmProgBundleLayout × Option ChunkStageLocalLayout × Nat
  r4 : ByteArray × List LlmProgBundleLayout × List ChunkStageLocalLayout × Nat
  hEc : ec = {
    prefillSteps := prePlans.map (fun p => p.stages.size)
    decodeSteps := decPlans.map (fun p => p.stages.size)
    finalNormSteps := match fnPlan with | some p => p.stages.size | none => 0
    lmHeadSteps := lmPlans.map (fun p => p.stages.size)
  }
  hR1 : r1 = packChunkListAux prePlans.toList 0
    (padToAlign (padToAlign (padToAlign (ByteArray.empty ++ spec.embedTable) 64 ++ spec.cosTable) 64 ++ spec.sinTable) 64) [] []
  hR2 : r2 = packChunkListAux decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
  hR3 : r3 = packFnOpt r2 fnPlan
  hR4 : r4 = packChunkListAux lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
  hNext4Eq : r4.2.2.2 = ec.totalProgs
  hNumProgs : bundle.numProgs = ec.totalProgs
  hExecCounts : bundle.execCounts = ec
  hProgs : bundle.progs = r4.2.1.reverse
  hBundleBytes : bundle.bundleBytes = pushZeroBytes r4.1 (alignUp16K (Nat.max 1 r4.1.size) - r4.1.size)
  hShm : bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK
  hShmNeZero : bundle.shmLayout.totalSize ≠ 0
  hShmLeMax : bundle.shmLayout.totalSize ≤ 256 * 1024 * 1024
  bssB : LlmBssBounds spec bundle.numProgs bundle.bss
  hStageScr : bssB.stageScratchBytes = alignUpNat (Nat.max 64 (maxNatList
    ((r1.2.2.1.map (·.scratchBytes)) ++ (r2.2.2.1.map (·.scratchBytes)) ++
     (match r3.2.2.1 with | some l => [l.scratchBytes] | none => []) ++ (r4.2.2.1.map (·.scratchBytes))) 0)) 64
  hKvNewScr : bssB.kvNewScratchBytes = Nat.max
    (2 * maxNatList (spec.decodeChunks.toList.map (·.layerCount)) 0 * llmSurfSpan spec.numKVHeads 1 spec.headDim)
    (2 * maxNatList (spec.prefillChunks.toList.map (·.layerCount)) 0 *
      (if !spec.prefillChunks.isEmpty then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim else 0))
  hPreKvScr : bssB.prefillKvScratchBytes =
    if !spec.prefillChunks.isEmpty then
      2 * maxNatList (spec.prefillChunks.toList.map (·.layerCount)) 0 *
        llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim
    else 0
  hLmOutScr : bssB.lmOutScratchBytes = llmSurfSpan (maxNatList (spec.lmHeadChunks.toList.map (·.vocabCount)) 0) 1 1
  hBssFields :
    bundle.bss.kvRowBytes = llmSurfRow spec.headDim ∧
    bundle.bss.kvPersistBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim ∧
    bundle.bss.kvPrefillCacheBytes =
      (if !spec.prefillChunks.isEmpty then llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim else 0) ∧
    bundle.bss.kvNewDecBytes = llmSurfSpan spec.numKVHeads 1 spec.headDim ∧
    bundle.bss.kvNewPreBytes =
      (if !spec.prefillChunks.isEmpty then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim else 0) ∧
    bundle.bss.xDecBytes = llmSurfSpan spec.hiddenSize 1 1 ∧
    bundle.bss.xPreBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan spec.hiddenSize 1 spec.prefillLen else 0) ∧
    bundle.bss.ropeDecBytes = llmSurfSpan 1 (spec.headDim / 2) 1 ∧
    bundle.bss.ropePreBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen else 0) ∧
    bundle.bss.maskDecBytes = llmSurfSpan 1 1 spec.ctxLen ∧
    bundle.bss.maskPreBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan 1 spec.prefillLen spec.ctxLen else 0)
  hPreEp : buildPrefillChunkExecPlansAux bundle.bss spec.prefillChunks.toList prePlans.toList r1.2.2.1 0 [] = .ok bundle.prefillPlans
  hDecEp : buildDecodeChunkExecPlansAux bundle.bss spec.decodeChunks.toList decPlans.toList r2.2.2.1 0 [] = .ok bundle.decodePlans
  hFnEp :
    let xAfterDec := if spec.decodeChunks.size % 2 == 0 then bundle.bss.xBufAOff else bundle.bss.xBufBOff
    match (generalizing := false) fnPlan, r3.2.2.1 with
    | none, none => bundle.finalNormPlan = none ∧ bundle.finalNormOutBssOff = xAfterDec
    | some fp, some fl =>
      let xOutOff := if xAfterDec == bundle.bss.xBufAOff then bundle.bss.xBufBOff else bundle.bss.xBufAOff
      ∃ ep, bundle.finalNormPlan = some ep ∧ bundle.finalNormOutBssOff = xOutOff ∧
        buildChunkStepsAux fp fl #[(LLM_BASE_BSS, xAfterDec, bundle.bss.xDecBytes)] bundle.bss.stageScratchOff 0 [] = .ok ep.steps ∧
        buildChunkOutCopiesAux fp.outputRefs.toList [(xOutOff, bundle.bss.xDecBytes)] fl.stageOutLocs bundle.bss.stageScratchOff [] = .ok ep.outCopies ∧
        ep.xOutBssOff = xOutOff ∧ ep.startIdx = 0 ∧ ep.count = 0
    | _, _ => False
  hLmEp : buildLmHeadChunkExecPlansAux bundle.bss bundle.finalNormOutBssOff spec.lmHeadChunks.toList lmPlans.toList r4.2.2.1 [] = .ok bundle.lmHeadPlans

end Vane.Proofs.Elf.LlmPlan
