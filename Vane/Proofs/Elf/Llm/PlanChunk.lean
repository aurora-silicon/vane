module

public import Vane.Frontend.Lower

import Vane.Proofs.Elf.Server.Target
import all Vane.Proofs.Elf.Llm.Layout
import all Vane.Elf.LlmBundle
import all Vane.VerifiedHwx
import all Vane.Hwx
import all Vane.UnifiedChain
public import Vane.Elf.LlmBundle
public import Vane.Proofs.Elf.Core.Plan

public section

/-!
# Persistent LLM `VaneServer` Semantic Compilation Plan (`Vane.Proofs.Elf.LlmPlanChunk`)

Bridges `Vane.Elf.compileLlmToServerElf spec = .ok srv` into a single semantic witness
`CompiledLlmPlan spec buf srv` combining:
1. `L : CompiledLlmLayout spec buf srv` (exact ELF64 Segment 0 `.rodata` + Segment 1 `.bss` +
   `fd 4` bundle tables and 16 KiB page safety).
2. `LlmProgBound`: for every resident program slot `0 ≤ pid < numProgs`, its owning `VerifiedHwx`,
   `.h17` target seal, section validity, single-output surface count, and exact `BytesAt`
   placements of `hwx`, `generic`, `operation`, `procedure`, and `textProperties` inside
   `srv.bundleBytes`.
3. `LlmChunkBound`: for every prefill, decode, optional `finalNorm`, and `lmHead` chunk, its
   underlying `VerifiedUnifiedChain` / `VerifiedChain`, `compileOnnxBytes` proof, `constantsBlob`
   placement in `srv.bundleBytes`, pairwise-disjoint `stageScratch` layout (`stageOutLocs` /
   `stagePackLocs`), semantic stage/copy matching predicates (`LlmStepMatched`, `LlmOutCopiesMatched`),
   and exact correspondence with `LlmChunkRodataInfo` in `.rodata`.
-/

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
open Vane.Proofs.Elf.ServerTarget
open Vane.Proofs.Elf.LlmLayout

theorem eb_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp only [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

-- ============================================================================
-- 1. Single-Chunk Semantic Projection (`LlmChunkCompiled`)
-- ============================================================================

/-- Complete semantic & structural witness extracted from `compileOneLlmChunk = .ok plan`. -/
structure LlmChunkCompiled (rawOnnx : ByteArray) (opts : CompileOnnxOpts)
    (expectedInDims expectedOutDims : Array (Nat × Nat × Nat)) (plan : CompiledChunkPlan) where
  chain : VerifiedUnifiedChain
  vc : VerifiedChain
  hComp : compileOnnxBytes rawOnnx opts = .ok chain
  hKind : chain.kind = .dag vc
  hOptsTarget : opts.target = .h17
  hTarget : vc.prog.graph.target = .h17 ∧ vc.part.target = .h17
  hStagesPos : 0 < plan.stages.size
  hStagesEq : vc.part.stages.size = plan.stages.size
  hHwxSz : chain.stageHwx.size = plan.stages.size
  hConstEq : plan.constantsBlob = vc.part.constantsBlob
  hInDimsEq : plan.inputDims = expectedInDims
  hOutDimsEq : plan.outputDims = expectedOutDims
  hPartInSz : vc.part.inputs.size = expectedInDims.size
  hInBytesSz : plan.inputBytes.size = expectedInDims.size
  hPartInMeta : ∀ gi (hgi : gi < vc.part.inputs.size),
    let inp := vc.part.inputs[gi]'hgi
    inp.shape.n = 1 ∧ 0 < inp.bytes ∧ inp.bytes % 64 = 0 ∧
    inp.bytes = llmSurfSpan inp.shape.c inp.shape.h inp.shape.w ∧
    (inp.shape.c, inp.shape.h, inp.shape.w) = expectedInDims[gi]'(hPartInSz ▸ hgi) ∧
    plan.inputBytes[gi]'(hInBytesSz.symm ▸ hPartInSz ▸ hgi) = inp.bytes
  hStageMatch : ∀ s (hs : s < plan.stages.size),
    let sp := plan.stages[s]'hs
    let st := vc.part.stages[s]'(hStagesEq.symm ▸ hs)
    let vh := chain.stageHwx[s]'(hHwxSz.symm ▸ hs)
    vh.info.target = .h17 ∧
    2 ≤ vh.info.surfaces.size ∧ vh.info.surfaces.size ≤ 4 ∧
    0 < vh.hwx.size ∧ vh.hwx.size ≤ maxFileSize ∧
    SectionBytesValid vh.sections.generic ∧
    SectionBytesValid vh.sections.operation ∧
    SectionBytesValid vh.sections.procedure ∧
    SectionBytesValid vh.sections.textProperties ∧
    vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 ∧
    sp.hwxBytes = vh.hwx ∧
    sp.genBytes = vh.sections.generic ∧
    sp.opBytes = vh.sections.operation ∧
    sp.procBytes = vh.sections.procedure ∧
    sp.tpropBytes = vh.sections.textProperties ∧
    sp.surfaces = vh.info.surfaces.map (fun sf => (sf.direction == .output, sf.span.toNat)) ∧
    sp.inputRefs = st.inputRefs ∧
    0 < sp.outSpanBytes ∧ sp.outSpanBytes % 64 = 0 ∧
    (∀ sf ∈ vh.info.surfaces.toList, sf.direction = .output → sf.span.toNat = sp.outSpanBytes) ∧
    ∃ (hSlSz : sp.outputSlices.size = st.outputs.size),
      ∀ oi (hoi : oi < st.outputs.size),
        let relOff := stagePackedOutOffset st.outputs oi
        let sz := alignedSurfaceBytes4D (st.outputs[oi]'hoi).shape
        sp.outputSlices[oi]'(hSlSz.symm ▸ hoi) = (relOff, sz) ∧
        relOff % 64 = 0 ∧ 0 < sz ∧ sz % 64 = 0 ∧ relOff + sz ≤ sp.outSpanBytes
  hOutRefsSz : plan.outputRefs.size = vc.part.outputs.size
  hPartOutSz : vc.part.outputs.size = expectedOutDims.size
  hOutRefsMatch : ∀ oi (hoi : oi < vc.part.outputs.size),
    let o := vc.part.outputs[oi]'hoi
    ∃ (hs : o.stageIdx < plan.stages.size)
      (ho : o.outputIdx < (vc.part.stages[o.stageIdx]'(hStagesEq.symm ▸ hs)).outputs.size),
      let st := vc.part.stages[o.stageIdx]'(hStagesEq.symm ▸ hs)
      let outInfo := st.outputs[o.outputIdx]'ho
      let relOff := stagePackedOutOffset st.outputs o.outputIdx
      let sz := alignedSurfaceBytes4D outInfo.shape
      plan.outputRefs[oi]'(hOutRefsSz.symm ▸ hoi) = (o.stageIdx, o.outputIdx, relOff, sz) ∧
      outInfo.shape.n = 1 ∧
      sz = llmSurfSpan outInfo.shape.c outInfo.shape.h outInfo.shape.w ∧
      (outInfo.shape.c, outInfo.shape.h, outInfo.shape.w) = expectedOutDims[oi]'(hPartOutSz ▸ hoi)

private theorem sealHwxWithTarget_target_local {t : TaskStream.Target} {vh : VerifiedHwx}
    (h : sealHwxWithTarget t vh.hwx vh.sections = .ok vh) :
    vh.info.target = t := by
  unfold sealHwxWithTarget at h
  cases hs : sealHwx vh.hwx vh.sections with
  | error _ => simp [hs, bind, Except.bind] at h
  | ok v =>
    simp only [hs, bind, Except.bind] at h
    by_cases hne : (v.info.target != t) = true
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      cases h1 : v.info.target <;> cases h2 : t
      · rfl
      · rw [h1, h2] at hne; exact absurd hne (by decide)
      · rw [h1, h2] at hne; exact absurd hne (by decide)
      · rfl

private theorem findSingleOutSpan_props {surfs : List ValidatedSurface} {found : Option Nat} {outSpan : Nat}
    (h : findSingleOutSpan surfs found = .ok outSpan) :
    (match found with
     | none =>
       surfs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 ∧
       (∀ sf ∈ surfs, sf.direction = .output → sf.span.toNat = outSpan)
     | some v =>
       v = outSpan ∧
       surfs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 0 ∧
       (∀ sf ∈ surfs, sf.direction ≠ .output)) := by
  induction surfs generalizing found with
  | nil =>
    cases found with
    | none => simp [findSingleOutSpan] at h
    | some v =>
      simp only [findSingleOutSpan, Except.ok.injEq] at h
      exact ⟨h, rfl, fun _ hm => by cases hm⟩
  | cons sf rest ih =>
    unfold findSingleOutSpan at h
    cases hd : sf.direction with
    | input =>
      rw [hd] at h
      have hrec := ih h
      cases found with
      | none =>
        refine ⟨by
          simp only [List.foldl_cons, hd, show (SurfaceDirection.input == SurfaceDirection.output) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          exact hrec.1, fun x hx hxd => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · rw [hd] at hxd; cases hxd
        · exact hrec.2 x hxr hxd
      | some v =>
        refine ⟨hrec.1, by
          simp only [List.foldl_cons, hd, show (SurfaceDirection.input == SurfaceDirection.output) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          exact hrec.2.1, fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · rw [hd]; decide
        · exact hrec.2.2 x hxr
    | output =>
      rw [hd] at h
      cases found with
      | some v => cases h
      | none =>
        have hrec := ih h
        have hfold : ∀ (l : List ValidatedSurface) (acc : Nat),
            l.foldl (fun n s => if s.direction == .output then n + 1 else n) acc =
              acc + l.foldl (fun n s => if s.direction == .output then n + 1 else n) 0 := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons y ys ihy =>
            intro acc; simp only [List.foldl_cons]
            by_cases hy : (y.direction == .output) = true
            · simp only [hy, ↓reduceIte, ihy (acc + 1), ihy 1]; omega
            · simp only [hy, Bool.false_eq_true, ↓reduceIte]; exact ihy acc
        refine ⟨?_, fun x hx hxd => ?_⟩
        · simp only [List.foldl_cons, hd, show (SurfaceDirection.output == SurfaceDirection.output) = true from rfl,
            ↓reduceIte, Nat.zero_add]
          rw [hfold rest 1, hrec.2.1]
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hxr
          · exact hrec.1
          · exact absurd hxd (hrec.2.2 x hxr)

private theorem checkSectionValid_ok_local {lbl : String} {bs : ByteArray}
    (h : checkSectionValid lbl bs = .ok ()) : SectionBytesValid bs := by
  unfold checkSectionValid at h
  split at h
  · cases h
  · rename_i hneg
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hneg
    exact ⟨by omega, by omega, by omega⟩

private theorem collectInputMetaAux_full (inputs : List ChainInputInfo) (idx : Nat)
    (accD : List (Nat × Nat × Nat)) (accB : List Nat)
    {outD : Array (Nat × Nat × Nat)} {outB : Array Nat}
    (h : collectInputMetaAux inputs idx accD accB = .ok (outD, outB)) :
    outD.toList = accD.reverse ++ inputs.map (fun i => (i.shape.c, i.shape.h, i.shape.w)) ∧
    outB.toList = accB.reverse ++ inputs.map (fun i => i.bytes) ∧
    ∀ inp ∈ inputs,
      inp.shape.n = 1 ∧ 0 < inp.bytes ∧ inp.bytes % 64 = 0 ∧
      inp.bytes = llmSurfSpan inp.shape.c inp.shape.h inp.shape.w := by
  induction inputs generalizing idx accD accB with
  | nil =>
    simp only [collectInputMetaAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, fun _ hm => by cases hm⟩
  | cons inp rest ih =>
    unfold collectInputMetaAux at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hn1 hok
        simp only [bne_iff_ne] at hn1
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hok
        obtain ⟨hd, hb, hrest⟩ := ih (idx + 1) ((inp.shape.c, inp.shape.h, inp.shape.w) :: accD) (inp.bytes :: accB) h
        refine ⟨by simpa [List.reverse_cons, List.append_assoc] using hd,
          by simpa [List.reverse_cons, List.append_assoc] using hb, fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact ⟨by omega, by omega, by omega, by omega⟩
        · exact hrest x hxr

private theorem collectStageOutputSlicesAux_full (outs : Array StageOutputInfo) (idx outSpan : Nat)
    (acc : List (Nat × Nat)) {res : Array (Nat × Nat)}
    (h : collectStageOutputSlicesAux outs idx outSpan acc = .ok res) :
    ∃ (hResSz : res.size = acc.length + (outs.size - idx)),
      (∀ k (hk : k < acc.length), res[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
      ∀ oi (hoi : oi < outs.size) (hle : idx ≤ oi),
        let relOff := stagePackedOutOffset outs oi
        let sz := alignedSurfaceBytes4D (outs[oi]'hoi).shape
        res[acc.length + (oi - idx)]'(by omega) = (relOff, sz) ∧
        relOff % 64 = 0 ∧ 0 < sz ∧ sz % 64 = 0 ∧ relOff + sz ≤ outSpan := by
  suffices ∀ r idx acc (h : collectStageOutputSlicesAux outs idx outSpan acc = .ok res)
      (hrem : outs.size - idx = r),
      ∃ (hResSz : res.size = acc.length + (outs.size - idx)),
        (∀ k (hk : k < acc.length), res[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
        ∀ oi (hoi : oi < outs.size) (hle : idx ≤ oi),
          let relOff := stagePackedOutOffset outs oi
          let sz := alignedSurfaceBytes4D (outs[oi]'hoi).shape
          res[acc.length + (oi - idx)]'(by omega) = (relOff, sz) ∧
          relOff % 64 = 0 ∧ 0 < sz ∧ sz % 64 = 0 ∧ relOff + sz ≤ outSpan from
    this (outs.size - idx) idx acc h rfl
  intro r
  induction r with
  | zero =>
    intro idx acc h hrem
    unfold collectStageOutputSlicesAux at h
    have hge : ¬ (idx < outs.size) := by omega
    simp only [hge, ↓reduceDIte, Except.ok.injEq] at h
    subst h
    exact ⟨by simp; omega, fun _ _ => rfl, fun oi hoi hle => by omega⟩
  | succ r ih =>
    intro idx acc h hrem
    have hlt : idx < outs.size := by omega
    unfold collectStageOutputSlicesAux at h
    simp only [hlt, ↓reduceDIte] at h
    split at h
    · cases h
    · rename_i hbad
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hbad
      obtain ⟨hsz, hacc, hrest⟩ := ih (idx + 1) ((stagePackedOutOffset outs idx, alignedSurfaceBytes4D (outs[idx]'hlt).shape) :: acc) h (by omega)
      have hsz' : res.size = acc.length + (outs.size - idx) := by simp only [List.length_cons] at hsz; omega
      refine ⟨hsz', fun k hk => ?_, fun oi hoi hle => ?_⟩
      · have h1 := hacc k (by simp; omega)
        simp only [List.reverse_cons] at h1
        rwa [List.getElem_append_left (by simp; exact hk)] at h1
      · by_cases heq : oi = idx
        · subst heq
          have h1 := hacc acc.length (by simp)
          simp only [List.reverse_cons] at h1
          rw [List.getElem_append_right (by simp)] at h1
          simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero] at h1
          exact ⟨by simpa using h1, by omega, by omega, by omega, by omega⟩
        · have h1 := hrest oi hoi (by omega)
          have hidxEq : acc.length + (oi - idx) = (acc.length + 1) + (oi - (idx + 1)) := by omega
          simpa [List.length_cons, hidxEq] using h1

private theorem projectStagesAux_full (stages : Array CompiledStage) (stageHwx : Array VerifiedHwx)
    (idx : Nat) (acc : List CompiledStagePlan) {res : Array CompiledStagePlan}
    (h : projectStagesAux stages stageHwx idx acc = .ok res) :
    ∃ (hResSz : res.size = acc.length + (stageHwx.size - idx)),
      (∀ k (hk : k < acc.length), res[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
      ∀ s (hs : s < stageHwx.size) (hle : idx ≤ s),
        ∃ (hsSt : s < stages.size),
          let sp := res[acc.length + (s - idx)]'(by omega)
          let st := stages[s]'hsSt
          let vh := stageHwx[s]'hs
          2 ≤ vh.info.surfaces.size ∧ vh.info.surfaces.size ≤ 4 ∧
          0 < vh.hwx.size ∧ vh.hwx.size ≤ maxFileSize ∧
          SectionBytesValid vh.sections.generic ∧
          SectionBytesValid vh.sections.operation ∧
          SectionBytesValid vh.sections.procedure ∧
          SectionBytesValid vh.sections.textProperties ∧
          vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 ∧
          sp.hwxBytes = vh.hwx ∧
          sp.genBytes = vh.sections.generic ∧
          sp.opBytes = vh.sections.operation ∧
          sp.procBytes = vh.sections.procedure ∧
          sp.tpropBytes = vh.sections.textProperties ∧
          sp.surfaces = vh.info.surfaces.map (fun sf => (sf.direction == .output, sf.span.toNat)) ∧
          sp.inputRefs = st.inputRefs ∧
          0 < sp.outSpanBytes ∧ sp.outSpanBytes % 64 = 0 ∧
          (∀ sf ∈ vh.info.surfaces.toList, sf.direction = .output → sf.span.toNat = sp.outSpanBytes) ∧
          ∃ (hSlSz : sp.outputSlices.size = st.outputs.size),
            ∀ oi (hoi : oi < st.outputs.size),
              let relOff := stagePackedOutOffset st.outputs oi
              let sz := alignedSurfaceBytes4D (st.outputs[oi]'hoi).shape
              sp.outputSlices[oi]'(hSlSz.symm ▸ hoi) = (relOff, sz) ∧
              relOff % 64 = 0 ∧ 0 < sz ∧ sz % 64 = 0 ∧ relOff + sz ≤ sp.outSpanBytes := by
  suffices ∀ r idx acc (h : projectStagesAux stages stageHwx idx acc = .ok res)
      (hrem : stageHwx.size - idx = r),
      ∃ (hResSz : res.size = acc.length + (stageHwx.size - idx)),
        (∀ k (hk : k < acc.length), res[k]'(by omega) = acc.reverse[k]'(by simp; exact hk)) ∧
        ∀ s (hs : s < stageHwx.size) (hle : idx ≤ s),
          ∃ (hsSt : s < stages.size),
            let sp := res[acc.length + (s - idx)]'(by omega)
            let st := stages[s]'hsSt
            let vh := stageHwx[s]'hs
            2 ≤ vh.info.surfaces.size ∧ vh.info.surfaces.size ≤ 4 ∧
            0 < vh.hwx.size ∧ vh.hwx.size ≤ maxFileSize ∧
            SectionBytesValid vh.sections.generic ∧
            SectionBytesValid vh.sections.operation ∧
            SectionBytesValid vh.sections.procedure ∧
            SectionBytesValid vh.sections.textProperties ∧
            vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 ∧
            sp.hwxBytes = vh.hwx ∧
            sp.genBytes = vh.sections.generic ∧
            sp.opBytes = vh.sections.operation ∧
            sp.procBytes = vh.sections.procedure ∧
            sp.tpropBytes = vh.sections.textProperties ∧
            sp.surfaces = vh.info.surfaces.map (fun sf => (sf.direction == .output, sf.span.toNat)) ∧
            sp.inputRefs = st.inputRefs ∧
            0 < sp.outSpanBytes ∧ sp.outSpanBytes % 64 = 0 ∧
            (∀ sf ∈ vh.info.surfaces.toList, sf.direction = .output → sf.span.toNat = sp.outSpanBytes) ∧
            ∃ (hSlSz : sp.outputSlices.size = st.outputs.size),
              ∀ oi (hoi : oi < st.outputs.size),
                let relOff := stagePackedOutOffset st.outputs oi
                let sz := alignedSurfaceBytes4D (st.outputs[oi]'hoi).shape
                sp.outputSlices[oi]'(hSlSz.symm ▸ hoi) = (relOff, sz) ∧
                relOff % 64 = 0 ∧ 0 < sz ∧ sz % 64 = 0 ∧ relOff + sz ≤ sp.outSpanBytes from
    this (stageHwx.size - idx) idx acc h rfl
  intro r
  induction r with
  | zero =>
    intro idx acc h hrem
    unfold projectStagesAux at h
    have hge : ¬ (idx < stageHwx.size) := by omega
    simp only [hge, ↓reduceDIte, Except.ok.injEq] at h
    subst h
    exact ⟨by simp; omega, fun _ _ => rfl, fun s hs hle => by omega⟩
  | succ r ih =>
    intro idx acc h hrem
    have hlt : idx < stageHwx.size := by omega
    unfold projectStagesAux at h
    simp only [hlt, ↓reduceDIte] at h
    cases hst : stages[idx]? with
    | none => simp [hst] at h
    | some st =>
      simp only [hst] at h
      rcases Array.getElem?_eq_some_iff.mp hst with ⟨hsSt, hStEq⟩
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hsurfBnd hhwxBnd
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hsurfBnd hhwxBnd
          obtain ⟨⟨⟩, hg, h1⟩ := eb_ok h
          obtain ⟨⟨⟩, ho, h2⟩ := eb_ok h1
          obtain ⟨⟨⟩, hp, h3⟩ := eb_ok h2
          obtain ⟨⟨⟩, ht, h4⟩ := eb_ok h3
          obtain ⟨outSpan, hOutSp, h5⟩ := eb_ok h4
          split at h5
          · cases h5
          · rename_i hOutBad
            simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hOutBad
            obtain ⟨outSlices, hSlices, hNext⟩ := eb_ok h5
            obtain ⟨hsz, hacc, hrest⟩ := ih (idx + 1) _ hNext (by omega)
            have hsz' : res.size = acc.length + (stageHwx.size - idx) := by simp only [List.length_cons] at hsz; omega
            obtain ⟨hOut1, hOutSpanAll⟩ := findSingleOutSpan_props hOutSp
            obtain ⟨hSlSz, _, hSlAt⟩ := collectStageOutputSlicesAux_full st.outputs 0 outSpan [] hSlices
            simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hSlSz hSlAt
            have hHwxPos : 0 < (stageHwx[idx]'hlt).hwx.size := by
              cases hz : (stageHwx[idx]'hlt).hwx.size with
              | zero => simp [ByteArray.isEmpty, hz] at hhwxBnd
              | succ _ => exact Nat.succ_pos _
            refine ⟨hsz', fun k hk => ?_, fun s hs hle => ?_⟩
            · have h1 := hacc k (by simp; omega)
              simp only [List.reverse_cons] at h1
              rwa [List.getElem_append_left (by simp; exact hk)] at h1
            · by_cases heq : s = idx
              · subst heq
                have h1 := hacc acc.length (by simp)
                simp only [List.reverse_cons] at h1
                rw [List.getElem_append_right (by simp)] at h1
                simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero] at h1
                refine ⟨hsSt, ?_⟩
                have hspEq : res[acc.length + (s - s)]'(by omega) =
                    { hwxBytes := (stageHwx[s]'hs).hwx, genBytes := (stageHwx[s]'hs).sections.generic,
                      opBytes := (stageHwx[s]'hs).sections.operation, procBytes := (stageHwx[s]'hs).sections.procedure,
                      tpropBytes := (stageHwx[s]'hs).sections.textProperties,
                      surfaces := (stageHwx[s]'hs).info.surfaces.map (fun sf => (sf.direction == .output, sf.span.toNat)),
                      inputRefs := st.inputRefs, outputSlices := outSlices, outSpanBytes := outSpan } := by
                  simpa using h1
                rw [hspEq, hStEq]
                exact ⟨by omega, by omega, hHwxPos, by omega,
                  checkSectionValid_ok_local hg, checkSectionValid_ok_local ho,
                  checkSectionValid_ok_local hp, checkSectionValid_ok_local ht,
                  hOut1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, hOutSpanAll,
                  hSlSz, fun oi hoi => hSlAt oi hoi (Nat.zero_le _)⟩
              · have h1 := hrest s hs (by omega)
                have hidxEq : acc.length + (s - idx) = (acc.length + 1) + (s - (idx + 1)) := by omega
                simpa [List.length_cons, hidxEq] using h1

private theorem collectOutputRefsAux_full (stages : Array CompiledStage) (stagePlans : Array CompiledStagePlan)
    (outs : List ChainOutputRef) (idx : Nat)
    (accD : List (Nat × Nat × Nat)) (accR : List (Nat × Nat × Nat × Nat))
    {outD : Array (Nat × Nat × Nat)} {outR : Array (Nat × Nat × Nat × Nat)}
    (h : collectOutputRefsAux stages stagePlans outs idx accD accR = .ok (outD, outR)) :
    ∃ (hDSz : outD.size = accD.length + outs.length)
      (hRSz : outR.size = accR.length + outs.length),
      (∀ k (hk : k < accD.length), outD[k]'(by omega) = accD.reverse[k]'(by simp; exact hk)) ∧
      (∀ k (hk : k < accR.length), outR[k]'(by omega) = accR.reverse[k]'(by simp; exact hk)) ∧
      ∀ j (hj : j < outs.length),
        let o := outs[j]'hj
        ∃ (hs : o.stageIdx < stages.size) (hsp : o.stageIdx < stagePlans.size)
          (ho : o.outputIdx < (stages[o.stageIdx]'hs).outputs.size)
          (hsl : o.outputIdx < (stagePlans[o.stageIdx]'hsp).outputSlices.size),
          let outInfo := (stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho
          let (relOff, sz) := (stagePlans[o.stageIdx]'hsp).outputSlices[o.outputIdx]'hsl
          outD[accD.length + j]'(by omega) = (outInfo.shape.c, outInfo.shape.h, outInfo.shape.w) ∧
          outR[accR.length + j]'(by omega) = (o.stageIdx, o.outputIdx, relOff, sz) ∧
          outInfo.shape.n = 1 ∧ sz = llmSurfSpan outInfo.shape.c outInfo.shape.h outInfo.shape.w := by
  induction outs generalizing idx accD accR with
  | nil =>
    simp only [collectOutputRefsAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ hj => by simp at hj⟩
  | cons o rest ih =>
    unfold collectOutputRefsAux at h
    cases hst : stages[o.stageIdx]? with
    | none => simp [hst] at h
    | some st =>
      cases hsp : stagePlans[o.stageIdx]? with
      | none => simp [hst, hsp] at h
      | some sp =>
        simp only [hst, hsp] at h
        cases ho : st.outputs[o.outputIdx]? with
        | none => simp [ho] at h
        | some outInfo =>
          cases hsl : sp.outputSlices[o.outputIdx]? with
          | none => simp [ho, hsl] at h
          | some sl =>
            rcases sl with ⟨relOff, sz⟩
            simp only [ho, hsl] at h
            split at h
            · cases h
            · split at h
              · cases h
              · rename_i hn1 hszEq
                simp only [bne_iff_ne] at hn1 hszEq
                rcases Array.getElem?_eq_some_iff.mp hst with ⟨hsLt, hStEq⟩
                rcases Array.getElem?_eq_some_iff.mp hsp with ⟨hspLt, hSpEq⟩
                rcases Array.getElem?_eq_some_iff.mp ho with ⟨hoLt, hOEq⟩
                rcases Array.getElem?_eq_some_iff.mp hsl with ⟨hslLt, hSlEq⟩
                obtain ⟨hszD, hszR, haccD, haccR, hrest⟩ :=
                  ih (idx + 1) ((outInfo.shape.c, outInfo.shape.h, outInfo.shape.w) :: accD)
                    ((o.stageIdx, o.outputIdx, relOff, sz) :: accR) h
                refine ⟨by simp only [List.length_cons] at hszD ⊢; omega,
                  by simp only [List.length_cons] at hszR ⊢; omega,
                  fun k hk => by
                    have h1 := haccD k (by simp; omega); simp only [List.reverse_cons] at h1
                    rwa [List.getElem_append_left (by simp; exact hk)] at h1,
                  fun k hk => by
                    have h1 := haccR k (by simp; omega); simp only [List.reverse_cons] at h1
                    rwa [List.getElem_append_left (by simp; exact hk)] at h1,
                  fun j hj => ?_⟩
                cases j with
                | zero =>
                  have h1 := haccD accD.length (by simp); simp only [List.reverse_cons] at h1
                  rw [List.getElem_append_right (by simp)] at h1
                  simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero] at h1
                  have h2 := haccR accR.length (by simp); simp only [List.reverse_cons] at h2
                  rw [List.getElem_append_right (by simp)] at h2
                  simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero] at h2
                  have hoLt' : o.outputIdx < (stages[o.stageIdx]'hsLt).outputs.size := by rw [hStEq]; exact hoLt
                  have hslLt' : o.outputIdx < (stagePlans[o.stageIdx]'hspLt).outputSlices.size := by rw [hSpEq]; exact hslLt
                  refine ⟨hsLt, hspLt, hoLt', hslLt', ?_⟩
                  have hOutEq' : (stages[o.stageIdx]'hsLt).outputs[o.outputIdx]'hoLt' = outInfo := by
                    subst hStEq; exact hOEq
                  have hSlEq' : (stagePlans[o.stageIdx]'hspLt).outputSlices[o.outputIdx]'hslLt' = (relOff, sz) := by
                    subst hSpEq; exact hSlEq
                  simp only [List.getElem_cons_zero, hOutEq', hSlEq', Nat.add_zero]
                  exact ⟨h1, h2, by omega, by omega⟩
                | succ j' =>
                  have h1 := hrest j' (by simp at hj; omega)
                  simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 j'] using h1

private theorem checkExpectedDimsAux_eq_local {kind : String}
    {a b : List (Nat × Nat × Nat)} {idx : Nat}
    (h : checkExpectedDimsAux kind a b idx = .ok ()) : a = b := by
  induction a generalizing b idx with
  | nil => cases b with | nil => rfl | cons _ _ => simp [checkExpectedDimsAux] at h
  | cons x xr ih =>
    cases b with
    | nil => simp [checkExpectedDimsAux] at h
    | cons y yr =>
      unfold checkExpectedDimsAux at h
      split at h
      · cases h
      · rename_i hne; simp only [bne_iff_ne, Decidable.not_not] at hne
        rw [hne, ih h]

/-- Extract `LlmChunkCompiled` from `compileOneLlmChunk = .ok plan`. -/
theorem compileOneLlmChunk_compiled {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {expIn expOut : Array (Nat × Nat × Nat)} {plan : CompiledChunkPlan}
    (h : compileOneLlmChunk rawOnnx opts expIn expOut = .ok plan) :
    Nonempty (LlmChunkCompiled rawOnnx opts expIn expOut plan) := by
  have ⟨d, hRaw, hInChk, hOutChk, hPlanFields⟩ :
      ∃ d, compileOneLlmChunkRaw rawOnnx opts = .ok d ∧
        checkExpectedDimsAux "input" d.inputDims.toList expIn.toList 0 = .ok () ∧
        checkExpectedDimsAux "output" d.outputDims.toList expOut.toList 0 = .ok () ∧
        plan.stages = d.stages ∧ plan.constantsBlob = d.constantsBlob ∧
        plan.inputDims = d.inputDims ∧ plan.inputBytes = d.inputBytes ∧
        plan.outputDims = d.outputDims ∧ plan.outputRefs = d.outputRefs := by
    unfold compileOneLlmChunk at h
    split at h
    · cases h
    · rename_i d hR
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hIC
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i hOC
              have hEq := (Except.ok.inj h).symm
              subst hEq
              exact ⟨d, hR, hIC, hOC, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hPlanFields with ⟨hPSt, hPConst, hPInD, hPInB, hPOutD, hPOutR⟩
  unfold compileOneLlmChunkRaw at hRaw
  split at hRaw
  · cases hRaw
  · split at hRaw
    · cases hRaw
    · rename_i hTgtNe _
      have hOptsH17 : opts.target = .h17 := by
        cases ht : opts.target with
        | h17 => rfl
        | h16 => rw [ht] at hTgtNe; exact absurd hTgtNe (by decide)
      obtain ⟨chain, hComp, h1⟩ := eb_ok hRaw
      cases hKind : chain.kind with
      | spatialTile _ => rw [hKind] at h1; cases h1
      | dag vc =>
        rw [hKind] at h1; dsimp only at h1
        split at h1
        · cases h1
        · split at h1
          · cases h1
          · rename_i hNotEmpty hSzEqB
            simp only [bne_iff_ne, Decidable.not_not] at hSzEqB
            obtain ⟨⟨inDims, inBytes⟩, hInMeta, h2⟩ := eb_ok h1
            obtain ⟨stagePlans, hProj, h4⟩ := eb_ok h2
            obtain ⟨⟨outDims, outRefs⟩, hOutMeta, h5⟩ := eb_ok h4
            have hdEq := (Except.ok.inj h5).symm
            subst hdEq
            dsimp only at hPSt hPConst hPInD hPInB hPOutD hPOutR
            have hTarget : vc.prog.graph.target = .h17 ∧ vc.part.target = .h17 := by
              have ht := compileOnnxBytes_dag_target hComp hKind
              rw [hOptsH17] at ht; exact ht
            have hInEqList : inDims.toList = expIn.toList := checkExpectedDimsAux_eq_local hInChk
            have hOutEqList : outDims.toList = expOut.toList := checkExpectedDimsAux_eq_local hOutChk
            have hInDimsEq : inDims = expIn := Array.ext' hInEqList
            have hOutDimsEq : outDims = expOut := Array.ext' hOutEqList
            obtain ⟨hInList, hInBList, hInProps⟩ := collectInputMetaAux_full vc.part.inputs.toList 0 [] [] hInMeta
            simp only [List.reverse_nil, List.nil_append] at hInList hInBList
            obtain ⟨hProjSz, _, hProjAt⟩ := projectStagesAux_full vc.part.stages chain.stageHwx 0 [] hProj
            simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hProjSz hProjAt
            obtain ⟨hOutDSz, hOutRSz, _, _, hOutAt⟩ :=
              collectOutputRefsAux_full vc.part.stages stagePlans vc.part.outputs.toList 0 [] [] hOutMeta
            simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hOutDSz hOutRSz hOutAt
            have hStagesPos : 0 < stagePlans.size := by
              cases hz : chain.stageHwx.size with
              | zero => simp [Array.isEmpty, hz] at hNotEmpty
              | succ _ => omega
            have hPartInSz : vc.part.inputs.size = expIn.size := by
              have hl := congrArg List.length hInList
              rw [hInEqList] at hl; simpa using hl.symm
            have hInBytesSz : inBytes.size = expIn.size := by
              have hl := congrArg List.length hInBList
              simpa [hPartInSz] using hl
            have hPartOutSz : vc.part.outputs.size = expOut.size := by
              have hl := congrArg Array.size hOutDimsEq; omega
            refine ⟨{
              chain := chain, vc := vc, hComp := hComp, hKind := hKind,
              hOptsTarget := hOptsH17, hTarget := hTarget,
              hStagesPos := hPSt ▸ hStagesPos, hStagesEq := by rw [hPSt]; omega, hHwxSz := by rw [hPSt]; exact hProjSz.symm,
              hConstEq := hPConst, hInDimsEq := hPInD.trans hInDimsEq, hOutDimsEq := hPOutD.trans hOutDimsEq,
              hPartInSz := hPartInSz, hInBytesSz := hPInB.symm ▸ hInBytesSz,
              hPartInMeta := fun gi hgi => ?_,
              hStageMatch := fun s hs => ?_,
              hOutRefsSz := hPOutR.symm ▸ hOutRSz, hPartOutSz := hPartOutSz,
              hOutRefsMatch := fun oi hoi => ?_
            }⟩
            · have hMem := hInProps (vc.part.inputs[gi]'hgi) (Array.getElem_mem_toList hgi)
              have hcongr : ∀ {α : Type} {l1 l2 : List α} (he : l1 = l2) (j : Nat) (h1 : j < l1.length) (h2 : j < l2.length),
                  l1[j]'h1 = l2[j]'h2 := by intro _ _ _ he; subst he; intros; rfl
              have hD := hcongr (hInList.symm.trans hInEqList) gi (by simp [hgi]) (by simp [hPartInSz ▸ hgi])
              have hB := hcongr hInBList gi (by simp [hInBytesSz, hPartInSz ▸ hgi]) (by simp [hgi])
              have hB' : plan.inputBytes[gi]'(by rw [hPInB]; exact hInBytesSz.symm ▸ hPartInSz ▸ hgi) = inBytes[gi]'(hInBytesSz.symm ▸ hPartInSz ▸ hgi) := by
                cases hPInB; rfl
              exact ⟨hMem.1, hMem.2.1, hMem.2.2.1, hMem.2.2.2, by simpa using hD, by rw [hB']; simpa using hB⟩
            · have hsP : s < stagePlans.size := hPSt ▸ hs
              have hsH : s < chain.stageHwx.size := hProjSz ▸ hsP
              have hSeal := chain.stageHwxSealed s hsH
              have hVhTgt : (chain.stageHwx[s]'hsH).info.target = .h17 := by
                have h1 := sealHwxWithTarget_target_local hSeal
                have h2 : chain.kind.target = vc.prog.graph.target := by rw [hKind]; rfl
                exact h1.trans (h2.trans hTarget.1)
              obtain ⟨hsSt, hp⟩ := hProjAt s hsH (Nat.zero_le _)
              have hPlEq : plan.stages[s]'hs = stagePlans[s]'hsP := by cases hPSt; rfl
              rw [hPlEq]
              exact ⟨hVhTgt, hp⟩
            · obtain ⟨hs, hsp, ho, hsl, hD, hR, hn1, hsz⟩ := hOutAt oi (by simpa using hoi)
              simp only [Array.getElem_toList] at hD hR hn1 hsz
              have hDEq : outDims[oi]'(by omega) = expOut[oi]'(hPartOutSz ▸ hoi) := by
                cases hOutDimsEq; rfl
              have hProjS := (hProjAt (vc.part.outputs[oi]'hoi).stageIdx (hProjSz ▸ hsp) (Nat.zero_le _)).2
              obtain ⟨hSlSz', hSlAll'⟩ := hProjS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hSlMatch := hSlAll' (vc.part.outputs[oi]'hoi).outputIdx ho
              have hSlEq : (stagePlans[(vc.part.outputs[oi]'hoi).stageIdx]'hsp).outputSlices[(vc.part.outputs[oi]'hoi).outputIdx]'hsl =
                  (stagePackedOutOffset (vc.part.stages[(vc.part.outputs[oi]'hoi).stageIdx]'hs).outputs (vc.part.outputs[oi]'hoi).outputIdx,
                   alignedSurfaceBytes4D ((vc.part.stages[(vc.part.outputs[oi]'hoi).stageIdx]'hs).outputs[(vc.part.outputs[oi]'hoi).outputIdx]'ho).shape) :=
                hSlMatch.1
              rw [hSlEq] at hR hsz
              have hREq : plan.outputRefs[oi]'(by rw [hPOutR]; omega) = outRefs[oi]'(by omega) := by cases hPOutR; rfl
              rw [hREq]
              refine ⟨hPSt.symm ▸ hsp, ho, hR, hn1, hsz, by rw [← hD, hDEq]⟩

end Vane.Proofs.Elf.LlmPlan
