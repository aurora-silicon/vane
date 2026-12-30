module

public import Vane.Spec.FrozenVerifyChain
public import Vane.Spec.VaneMachine
import all Vane.Backend.ValidateDag
import all Vane.VerifyChain
import Vane.Proofs.Elf.Core.Padding
import Vane.Proofs.Elf.OutputPadding.Pres
import Vane.Proofs.Elf.OutputPadding.Ops
import Vane.Proofs.Elf.OutputPadding.Tasks
import Vane.Proofs.Elf.OutputPadding.Dag
import Vane.Proofs.Elf.OutputPadding.MultiDag
import Vane.Proofs.ProofHelpers
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag

public section

/-!
# HWX Output Row-Padding Cleanliness — Top-Level & Byte-Slice Corollary (`Vane.Proofs.Elf.OutputPadding`)

Completes row-padding cleanliness for the three strip validators (`validateMultiStripDagHwx`,
`validate2DStripDagHwx`, `validateWStripDagHwx`), composes all four validators under
`validateStageHwx` into `stage_output_clean_padding`, and proves the byte-slice equality
`surfaceToBytes_slice_eq_unpackOutputSurface` connecting `.bss` output slices to
`unpackOutputSurface`.
-/

namespace Vane.Proofs.Elf.OutputPadding

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.TaskStream
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.Validate2DStripDag
open Vane.Backend.ValidateWStripDag
open Vane.VerifyChain
open Vane.Proofs.ProofHelpers
open Vane.Proofs.Elf.Padding


private theorem runTasksFrom_append {hwx : ByteArray} {info : HwxInfo} {tot : Nat} :
    ∀ {tid : Nat} {ts1 ts2 : List DecodedTask} {st stEnd : ProgState},
      runTasksFrom hwx info tot tid (ts1 ++ ts2) st = .ok stEnd →
      ∃ stMid, runTasksFrom hwx info tot tid ts1 st = .ok stMid ∧
        runTasksFrom hwx info tot (tid + ts1.length) ts2 stMid = .ok stEnd
  | tid, [], ts2, st, stEnd, hRun => ⟨st, rfl, by simpa using hRun⟩
  | tid, t :: ts1, ts2, st, stEnd, hRun => by
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    rcases runTasksFrom_append hRun1 with ⟨stMid, h1, h2⟩
    refine ⟨stMid, ?_, ?_⟩
    · unfold runTasksFrom; rw [hSt1]; exact h1
    · simpa [Nat.add_assoc, Nat.add_comm 1] using h2

-- ============================================================================
-- 1. H-Strip Validator (`validateMultiStripDagHwx`, `stripWidth == 0`)
-- ============================================================================

private theorem validateMultiStripSteps_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {outputs : Array DagAneOutput} {inMap : StripInputMap}
    {lastUse : ValueId → Nat} {hFull wFull y0 y1 tot : Nat}
    (hy0 : y0 < y1) (hy1 : y1 ≤ hFull)
    (hOutH : ∀ oi (hoi : oi < outputs.size), (outputs[oi]'hoi).dims.h = hFull) :
    ∀ {tid localIdx tid' : Nat} {nds : List DagAneNode} {tasks rem : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))} {stripLoc : StripLiveLocMap} {st stEnd : ProgState},
      validateMultiStripSteps hwx info out0 outputs inMap lastUse hFull wFull y0 y1 tot
        tid localIdx nds tasks ivs stripLoc = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      AllSlotsCleanPad out0 outputs st →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ AllSlotsCleanPad out0 outputs st'
  | tid, _, tid', [], tasks, rem, [], _, st, stEnd, hVal, hRun, hAll => by
    simp only [validateMultiStripSteps, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, hAll⟩
  | tid, localIdx, tid', nd :: nds, task :: restTasks, rem, ((outLo, outHi), (inLo, inHi)) :: ivs, stripLoc,
      st, stEnd, hVal, hRun, hAll => by
    unfold validateMultiStripSteps at hVal
    (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    have hStep := stepTask_validateStripNodeTask hSt1 hp
    cases hFind : outputs.findIdx? (fun o => o.id == nd.outId) with
    | none =>
      rw [hFind] at hVal; dsimp only at hVal
      (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal
      have hAll1 := allSlotsCleanPad_of_nonOutputWrite hAll hStep (noOut_of_guard hNoOut)
      exact validateMultiStripSteps_cleanPad hy0 hy1 hOutH hVal hRun1 hAll1
    | some oi =>
      rw [hFind] at hVal; dsimp only at hVal
      (try dsimp only [] at hVal); have ⟨outSpec, hSpec, hVal⟩ := ex_reqSome_ok hVal
      have hoi : oi < outputs.size := (Array.getElem?_eq_some_iff.mp hSpec).1
      have hSpecEq : outputs[oi]'hoi = outSpec := by
        rw [Array.getElem?_eq_getElem hoi] at hSpec; cases hSpec; rfl
      (try dsimp only [] at hVal); have ⟨hBand, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hDims, hVal⟩ := ex_guard_ok hVal
      simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      have hDimsEq : ({ nd.outDims with h := outHi - outLo } : TensorDims) = { outSpec.dims with h := y1 - y0 } :=
        of_decide_eq_true hDims
      rw [hDimsEq, ← hSpecEq] at hStep
      by_cases hDir : memRegionEquiv { nd.outDims with h := outHi - outLo } dst
          (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0) = true
      · simp only [hDir, ↓reduceIte] at hVal
        rw [hDimsEq, ← hSpecEq] at hDir
        have hAll1 := allSlotsCleanPad_of_hStripWrite hoi hy0 (by rw [hOutH oi hoi]; exact hy1) hAll hStep hDir
        exact validateMultiStripSteps_cleanPad hy0 hy1 hOutH hVal hRun1 hAll1
      · simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hVal
        (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal
        have hAll1 := allSlotsCleanPad_of_nonOutputWrite hAll hStep (noOut_of_guard hNoOut)
        cases restTasks with
        | nil => cases hVal
        | cons packTask restAfterPack =>
          dsimp only at hVal
          (try dsimp only [] at hVal); have ⟨pp, hPack, hVal⟩ := except_bind_ok hVal; rcases pp with ⟨packDst, packStages⟩
          (try dsimp only [] at hVal); have ⟨hPackEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun1 with ⟨st2, hSt2, hRun2⟩
          have hPackStep := stepTask_validateDagViewCopy hSt2 hPack
          rw [hDimsEq, ← hSpecEq] at hPackStep hPackEq
          have hAll2 := allSlotsCleanPad_of_hStripWrite hoi hy0 (by rw [hOutH oi hoi]; exact hy1) hAll1 hPackStep hPackEq
          exact validateMultiStripSteps_cleanPad hy0 hy1 hOutH hVal hRun2 hAll2
  | _, _, _, _ :: _, [], _, _, _, _, _, hVal, _, _ => by cases hVal
  | _, _, _, [], _, _, _ :: _, _, _, _, hVal, _, _ => by cases hVal
  | _, _, _, _ :: _, _ :: _, _, [], _, _, _, hVal, _, _ => by cases hVal

private theorem validateMultiStripLoop_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {desc : MultiDagAneDesc} {radii : Array Nat}
    {inMap : StripInputMap} {lastUse : ValueId → Nat} {hFull wFull hOut sCount tot : Nat}
    (hOutH : ∀ oi (hoi : oi < desc.outputs.size), (desc.outputs[oi]'hoi).dims.h = hFull)
    (s tid : Nat) (tasks : List DecodedTask) (st stEnd : ProgState)
    (hVal : validateMultiStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount tot
      s tid tasks = .ok ())
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hAll : AllSlotsCleanPad out0 desc.outputs st) :
    AllSlotsCleanPad out0 desc.outputs stEnd := by
  rw [validateMultiStripLoop.eq_def] at hVal
  split at hVal
  · have hEmpty : tasks.isEmpty = true := by unfold guardOk at hVal; cases ht : tasks.isEmpty <;> simp [ht] at hVal; rfl
    cases tasks with
    | cons _ _ => simp at hEmpty
    | nil => cases hRun; exact hAll
  · rename_i hge
    (try dsimp only [] at hVal); have ⟨hBand, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨ivs, _hIvs, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hIvSz, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨pr, hSteps, hVal⟩ := except_bind_ok hVal; rcases pr with ⟨nextTid, remTasks⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBand
    rcases validateMultiStripSteps_cleanPad hBand.1 hBand.2 hOutH hSteps hRun hAll with ⟨st1, hRun1, hAll1⟩
    exact validateMultiStripLoop_cleanPad hOutH (s + 1) nextTid remTasks st1 stEnd hVal hRun1 hAll1
termination_by sCount - s

private theorem forIn_guard_array_all {α : Type} {arr : Array α} {p : α → Bool} {msg : α → String} {u : PUnit}
    (h : (forIn arr PUnit.unit fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield PUnit.unit)) = .ok u) :
    ∀ i (hi : i < arr.size), p (arr[i]'hi) = true := by
  have hList : (forIn arr.toList PUnit.unit fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield PUnit.unit)) = .ok u := by
    simpa [Array.forIn_toList] using h
  have hGo : ∀ (l : List α) (u0 : PUnit),
      (forIn l PUnit.unit fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield PUnit.unit)) = .ok u0 →
      ∀ x ∈ l, p x = true := by
    intro l
    induction l with
    | nil => intro _ _ _ hm; cases hm
    | cons x xs ih =>
      intro u0 hF y hy
      rw [List.forIn_cons] at hF
      (try dsimp only [] at hF); have ⟨stp, hStepF, hF⟩ := except_bind_ok hF; (try dsimp only [] at hStepF); have ⟨hPx, hStepF⟩ := ex_guard_ok hStepF; cases hStepF
      rcases List.mem_cons.mp hy with rfl | hIn
      · exact hPx
      · exact ih u0 hF y hIn
  intro i hi
  exact hGo arr.toList u hList (arr[i]'hi) (Array.getElem_mem_toList hi)

private theorem validateMultiStripDagHwx_cleanPad {aneIn aneOut : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {inputs : Array (Surface UInt16)} {yHwx : Surface UInt16}
    (hW0 : ¬ aneOut.stripWidth > 0)
    (hExt : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info true = .ok ())
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx]) :
    let outs := info.surfaces.filter (·.direction == .output)
    ∃ out0, outs = #[out0] ∧
      AllSlotsCleanPad out0 desc.outputs { inputs := #[], outputs := #[(out0, yHwx)], l2 := #[], scratch := #[] } := by
  unfold validateMultiStripDagHwx at hVal
  simp only [hW0, ↓reduceIte, hExt] at hVal
  rcases runProgram_extract hRun with ⟨text, tasks, stFinal, hText, hTasks, hRunTasks, hOutMap⟩
  (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h4, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h5, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h6, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨out0Spec, _hOut0Spec, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hHw, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_uFor, hForOut, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSc, hVal⟩ := ex_guard_ok hVal
  have hOutH : ∀ oi (hoi : oi < desc.outputs.size), (desc.outputs[oi]'hoi).dims.h = out0Spec.dims.h := by
    intro oi hoi
    have hAll := forIn_guard_array_all hForOut oi hoi
    simp only [Bool.and_eq_true, beq_iff_eq] at hAll
    exact hAll.1
  (try dsimp only [] at hVal); have ⟨text', hText', hVal⟩ := except_bind_ok hVal; rw [hText] at hText'; cases hText'
  (try dsimp only [] at hVal); have ⟨tasks', hTasks', hVal⟩ := except_bind_ok hVal; rw [hTasks] at hTasks'; cases hTasks'
  (try dsimp only [] at hVal); have ⟨_hTsz, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hInSz, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOutSz, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_hInNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hOutNd, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨out0, hOut0, hVal⟩ := ex_reqSome_ok hVal
  have hOutsArr : info.surfaces.filter (·.direction == .output) = #[out0] := by
    have hSz1 : (info.surfaces.filter (·.direction == .output)).size = 1 := beq_iff_eq.mp hOutSz
    have h0 : (info.surfaces.filter (·.direction == .output))[0]'(by omega) = out0 := by
      rw [Array.getElem?_eq_getElem (by omega)] at hOut0; cases hOut0; rfl
    apply Array.ext
    · simp [hSz1]
    · intro i hi1 hi2; have hi0 : i = 0 := by simp at hi2; omega
      subst hi0; simpa using h0
  have hSt0Out : (info.surfaces.filter (·.direction == .output)).map
      (fun s => (s, Array.replicate (s.span.toNat / 2) (none : Option UInt16))) =
      #[(out0, Array.replicate (out0.span.toNat / 2) none)] := by rw [hOutsArr]; simp
  have hVal' : (do
      let inMap ← initStripInputMap out0Spec.dims.h out0Spec.dims.w (info.surfaces.filter (fun (s : ValidatedSurface) => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
      let radii ← collectStripRadii out0Spec.dims.h out0Spec.dims.w desc.nodes
      let lastUse := lastInStripUseOf desc.nodes.toList
      validateMultiStripLoop hwx info out0 desc radii inMap lastUse out0Spec.dims.h out0Spec.dims.w
        aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList) = .ok () := by
    split at hVal
    · (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; exact hVal
    · (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; exact hVal
  (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'; (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  have hAll0 := allSlotsCleanPad_init out0 desc.outputs st0 hSt0Out
  have hAllFinal := validateMultiStripLoop_cleanPad hOutH 0 0 tasks.toList _ stFinal hVal' hRunTasks hAll0
  rcases hAllFinal.1 with ⟨yEnd, hyEnd⟩
  have hyEq : yEnd = yHwx := by
    have hMap : (stFinal.outputs.map Prod.snd) = #[yEnd] := by rw [hyEnd]; simp
    have h0 := congrArg (·[0]?) (hMap.symm.trans hOutMap)
    simpa using h0
  subst hyEq
  exact ⟨out0, hOutsArr, ⟨⟨yEnd, rfl⟩, fun oi hoi sp ht hlay y' hy' => by
    have hY := singleton_out_snd_eq hy'; subst hY
    exact hAllFinal.2 oi hoi sp ht hlay yEnd hyEnd⟩⟩

-- ============================================================================
-- 2. 2D-Strip Validator (`validate2DStripDagHwx`, `stripWidth > 0`)
-- ============================================================================

private theorem validate2DStripSteps_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {descOutId : ValueId} {fullOutDims : TensorDims}
    {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull inX0 inX1 x0 x1 y0 y1 tot : Nat}
    (hx0 : x0 ≤ x1) (hx1 : x1 ≤ fullOutDims.w) :
    ∀ {tid localIdx : Nat} {nds : List DagAneNode} {tasks : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))} {loc loc' : Strip2DLiveLocMap} {st stEnd : ProgState},
      validate2DStripSteps hwx info out0 descOutId fullOutDims inMap lastUse
        hFull wFull inX0 inX1 x0 x1 y0 y1 tot tid localIdx nds tasks ivs loc = .ok loc' →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      OutSingle out0 st →
      CleanRowPadding out0 (outputSurfRegionAt out0 fullOutDims 0) fullOutDims st →
      OutSingle out0 stEnd ∧ CleanRowPadding out0 (outputSurfRegionAt out0 fullOutDims 0) fullOutDims stEnd
  | _, _, [], [], [], _, _, st, stEnd, _, hRun, hSing, hCl => by cases hRun; exact ⟨hSing, hCl⟩
  | tid, localIdx, nd :: nds, task :: tasks, ((outLo, outHi), (inLo, inHi)) :: ivs, loc, loc',
      st, stEnd, hVal, hRun, hSing, hCl => by
    unfold validate2DStripSteps at hVal
    (try dsimp only [] at hVal); have ⟨loc1, hStepVal, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    unfold validate2DStripStep at hStepVal
    (try dsimp only [] at hStepVal); have ⟨_hNd, hStepVal⟩ := ex_guard_ok hStepVal
    (try dsimp only [] at hStepVal); have ⟨q, hNt, hStepVal⟩ := except_bind_ok hStepVal; rcases q with ⟨dst, stages, cLo, cHi⟩
    have hStep := stepTask_validate2DStripNodeTask hSt1 hNt
    have hSing1 := outSingle_of_outWriteStep hStep hSing
    have hCl1 : CleanRowPadding out0 (outputSurfRegionAt out0 fullOutDims 0) fullOutDims st1 := by
      by_cases hIsOut : (nd.outId == descOutId) = true
      · simp only [hIsOut, ↓reduceIte] at hStepVal hStep
        (try dsimp only [] at hStepVal); have ⟨_hBnd, hStepVal⟩ := ex_guard_ok hStepVal; (try dsimp only [] at hStepVal); have ⟨hTDims, hStepVal⟩ := ex_guard_ok hStepVal; (try dsimp only [] at hStepVal); have ⟨hDstEq, hStepVal⟩ := ex_guard_ok hStepVal
        have hTD : ({ nd.outDims with h := outHi - outLo, w := x1 - x0 } : TensorDims) =
            { fullOutDims with h := y1 - y0, w := x1 - x0 } := of_decide_eq_true hTDims
        have hDE : dst = output2DSurfRegion out0 fullOutDims y0 x0 := of_decide_eq_true hDstEq
        rw [hTD] at hStep
        exact cleanRowPadding_of_2dStripWrite hx0 hx1 hSing hCl hStep hDE
      · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hStepVal
        (try dsimp only [] at hStepVal); have ⟨hNoOut, hStepVal⟩ := ex_guard_ok hStepVal
        have hEq : st1.outputs = st.outputs := hStep.2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
        intro sp ht hlay y' hy'; rw [hEq] at hy'; exact hCl sp ht hlay y' hy'
    exact validate2DStripSteps_cleanPad hx0 hx1 hVal hRun1 hSing1 hCl1
  | _, _, [], _ :: _, _, _, _, _, _, hVal, _, _, _ => by cases hVal
  | _, _, _ :: _, [], _, _, _, _, _, hVal, _, _, _ => by cases hVal
  | _, _, _ :: _, _ :: _, [], _, _, _, _, hVal, _, _, _ => by cases hVal
  | _, _, [], [], _ :: _, _, _, _, _, hVal, _, _, _ => by cases hVal

private theorem validate2DStripRowLoop_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {desc : MultiDagAneDesc} {outId : ValueId} {fullOutDims : TensorDims}
    {radii : Array Nat} {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull hOut hStrips inX0 inX1 x0 x1 tot : Nat}
    (hx0 : x0 ≤ x1) (hx1 : x1 ≤ fullOutDims.w)
    (s tid tid' : Nat) (tasks rem : List DecodedTask) (st stEnd : ProgState)
    (hVal : validate2DStripRowLoop hwx info out0 desc outId fullOutDims radii inMap lastUse
      hFull wFull hOut hStrips inX0 inX1 x0 x1 tot s tid tasks = .ok (tid', rem))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hSing : OutSingle out0 st)
    (hCl : CleanRowPadding out0 (outputSurfRegionAt out0 fullOutDims 0) fullOutDims st) :
    ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
      OutSingle out0 st' ∧ CleanRowPadding out0 (outputSurfRegionAt out0 fullOutDims 0) fullOutDims st' := by
  rw [validate2DStripRowLoop.eq_def] at hVal
  split at hVal
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, hSing, hCl⟩
  · rename_i hge
    (try dsimp only [] at hVal); have ⟨hTakeLen, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hBand, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_ivs, _hIvs, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hIvSz, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨locF, hSteps, hVal⟩ := except_bind_ok hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal
    have hSplit : tasks = tasks.take desc.nodes.size ++ tasks.drop desc.nodes.size := (List.take_append_drop _ _).symm
    rw [hSplit] at hRun
    rcases runTasksFrom_append hRun with ⟨stMid, hRunTake, hRunDrop⟩
    have hLenEq : (tasks.take desc.nodes.size).length = desc.nodes.size := beq_iff_eq.mp hTakeLen
    rw [hLenEq] at hRunDrop
    rcases validate2DStripSteps_cleanPad hx0 hx1 hSteps hRunTake hSing hCl with ⟨hSing1, hCl1⟩
    exact validate2DStripRowLoop_cleanPad hx0 hx1 (s + 1) (tid + desc.nodes.size) tid' (tasks.drop desc.nodes.size) rem stMid stEnd hVal hRunDrop hSing1 hCl1
termination_by hStrips - s

private theorem validate2DStripColLoop_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {desc : MultiDagAneDesc} {outId : ValueId} {fullOutDims : TensorDims}
    {radii : Array Nat} {totalRad : Nat} {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull hOut wStep hStrips wCols tot : Nat} (hwFull : wFull = fullOutDims.w)
    (c tid : Nat) (tasks : List DecodedTask) (st stEnd : ProgState)
    (hVal : validate2DStripColLoop hwx info out0 desc outId fullOutDims radii totalRad inMap lastUse
      hFull wFull hOut wStep hStrips wCols tot c tid tasks = .ok ())
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hSing : OutSingle out0 st)
    (hCl : CleanRowPadding out0 (outputSurfRegionAt out0 fullOutDims 0) fullOutDims st) :
    OutSingle out0 stEnd ∧ CleanRowPadding out0 (outputSurfRegionAt out0 fullOutDims 0) fullOutDims stEnd := by
  rw [validate2DStripColLoop.eq_def] at hVal
  split at hVal
  · have hEmpty : tasks.isEmpty = true := by unfold guardOk at hVal; cases ht : tasks.isEmpty <;> simp [ht] at hVal; rfl
    cases tasks with
    | cons _ _ => simp at hEmpty
    | nil => cases hRun; exact ⟨hSing, hCl⟩
  · rename_i hge
    (try dsimp only [] at hVal); have ⟨hHalo, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨pr, hRow, hVal⟩ := except_bind_ok hVal; rcases pr with ⟨nextTid, remTasks⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hHalo
    rcases validate2DStripRowLoop_cleanPad (by omega) (by rw [← hwFull]; omega) 0 tid nextTid tasks remTasks st stEnd hRow hRun hSing hCl with
      ⟨st1, hRun1, hSing1, hCl1⟩
    exact validate2DStripColLoop_cleanPad hwFull (c + 1) nextTid remTasks st1 stEnd hVal hRun1 hSing1 hCl1
termination_by wCols - c

private theorem validate2DStripDagHwx_cleanPad {aneIn aneOut : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {inputs : Array (Surface UInt16)} {yHwx : Surface UInt16}
    (hExt : extractMultiDagAne? aneIn = some desc)
    (hVal : validate2DStripDagHwx aneIn aneOut hwx info true = .ok ())
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx]) :
    let outs := info.surfaces.filter (·.direction == .output)
    ∃ out0, outs = #[out0] ∧
      AllSlotsCleanPad out0 desc.outputs { inputs := #[], outputs := #[(out0, yHwx)], l2 := #[], scratch := #[] } := by
  unfold validate2DStripDagHwx at hVal
  rw [hExt] at hVal; dsimp only at hVal
  rcases runProgram_extract hRun with ⟨text, tasks, stFinal, hText, hTasks, hRunTasks, hOutMap⟩
  (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOuts1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h4, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_h5, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h6, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h7, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨out0Spec, hOut0Spec, hVal⟩ := ex_reqSome_ok hVal; (try dsimp only [] at hVal); have ⟨_hHw, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSc, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨text', hText', hVal⟩ := except_bind_ok hVal; rw [hText] at hText'; cases hText'
  (try dsimp only [] at hVal); have ⟨tasks', hTasks', hVal⟩ := except_bind_ok hVal; rw [hTasks] at hTasks'; cases hTasks'
  (try dsimp only [] at hVal); have ⟨_hT1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hT2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hInSz, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOutSz, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_hInNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hOutNd, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨out0, hOut0, hVal⟩ := ex_reqSome_ok hVal; (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
  have hOutsArr : info.surfaces.filter (·.direction == .output) = #[out0] := by
    have hSz1 : (info.surfaces.filter (·.direction == .output)).size = 1 := beq_iff_eq.mp hOutSz
    have h0 : (info.surfaces.filter (·.direction == .output))[0]'(by omega) = out0 := by
      rw [Array.getElem?_eq_getElem (by omega)] at hOut0; cases hOut0; rfl
    apply Array.ext
    · simp [hSz1]
    · intro i hi1 hi2; have hi0 : i = 0 := by simp at hi2; omega
      subst hi0; simpa using h0
  have hSt0Out : (info.surfaces.filter (·.direction == .output)).map
      (fun s => (s, Array.replicate (s.span.toNat / 2) (none : Option UInt16))) =
      #[(out0, Array.replicate (out0.span.toNat / 2) none)] := by rw [hOutsArr]; simp
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  have hAll0 := allSlotsCleanPad_init out0 desc.outputs st0 hSt0Out
  have hSz1 : desc.outputs.size = 1 := beq_iff_eq.mp hOuts1
  have hSpec0 : desc.outputs[0]'(by omega) = out0Spec := by
    rw [Array.getElem?_eq_getElem (by omega)] at hOut0Spec; cases hOut0Spec; rfl
  have hCl0 : CleanRowPadding out0 (outputSurfRegionAt out0 out0Spec.dims 0) out0Spec.dims st0 := by
    have h := hAll0.2 0 (by omega)
    simpa [hSpec0, packedOutOffset, packedOutOffset.go] using h
  rcases validate2DStripColLoop_cleanPad rfl 0 0 tasks.toList st0 stFinal hVal hRunTasks ⟨_, hSt0Out⟩ hCl0 with ⟨⟨yEnd, hyEnd⟩, hClEnd⟩
  have hyEq : yEnd = yHwx := by
    have hMap : (stFinal.outputs.map Prod.snd) = #[yEnd] := by rw [hyEnd]; simp
    have h0 := congrArg (·[0]?) (hMap.symm.trans hOutMap)
    simpa using h0
  subst hyEq
  refine ⟨out0, hOutsArr, ⟨⟨yEnd, rfl⟩, fun oi hoi sp ht hlay y' hy' => ?_⟩⟩
  have hoi0 : oi = 0 := by omega
  subst hoi0
  have hY := singleton_out_snd_eq hy'; subst hY
  have hOff0 : packedOutOffset desc.outputs 0 = 0 := by simp [packedOutOffset, packedOutOffset.go]
  rw [hSpec0, hOff0] at ht hlay ⊢
  exact hClEnd sp ht hlay yEnd hyEnd

-- ============================================================================
-- 3. W-Strip Validator (`validateWStripDagHwx`, `stripAxis == 3`)
-- ============================================================================

private theorem validateWSliceTasks_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {allOuts : Array DagAneOutput} {tot w0 curW : Nat} :
    ∀ {ins : LiveLocMap} {tid tid' : Nat} {tasks rem : List DecodedTask} {loc loc' : LiveLocMap}
      {st stEnd : ProgState},
      validateWSliceTasks info out0 w0 curW ins tid tasks loc = .ok (loc', tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      AllSlotsCleanPad out0 allOuts st →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ AllSlotsCleanPad out0 allOuts st'
  | [], tid, tid', tasks, rem, loc, loc', st, stEnd, hVal, hRun, hAll => by
    simp only [validateWSliceTasks, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl, rfl⟩; exact ⟨st, hRun, hAll⟩
  | (v, baseReg, fullDims, _) :: restIns, tid, tid', task :: restTasks, rem, loc, loc', st, stEnd,
      hVal, hRun, hAll => by
    unfold validateWSliceTasks at hVal
    (try dsimp only [] at hVal); have ⟨_hLay, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    have hAll1 := allSlotsCleanPad_of_nonOutputWrite hAll (stepTask_validateDagViewCopy hSt1 hp) (noOut_of_guard hNoOut)
    exact validateWSliceTasks_cleanPad hVal hRun1 hAll1
  | _ :: _, _, _, [], _, _, _, _, _, hVal, _, _ => by cases hVal

private theorem validateWStitchTasks_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {allOuts : Array DagAneOutput} {tot w0 curW wFull : Nat}
    (hwEnd : w0 + curW ≤ wFull)
    (hOutHW : ∀ oi (hoi : oi < allOuts.size), (allOuts[oi]'hoi).dims.h = 1 ∧ (allOuts[oi]'hoi).dims.w = wFull) :
    ∀ {oi tid tid' : Nat} {remOuts : List DagAneOutput} {tasks rem : List DecodedTask}
      {loc : LiveLocMap} {st stEnd : ProgState},
      remOuts = allOuts.toList.drop oi →
      validateWStitchTasks info out0 allOuts w0 curW oi remOuts tid tasks loc = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      AllSlotsCleanPad out0 allOuts st →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ AllSlotsCleanPad out0 allOuts st'
  | _, tid, tid', [], tasks, rem, _, st, stEnd, _, hVal, hRun, hAll => by
    simp only [validateWStitchTasks, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, hAll⟩
  | oi, tid, tid', outSpec :: restOuts, task :: restTasks, rem, loc, st, stEnd, hDrop, hVal, hRun, hAll => by
    have hOiLt : oi < allOuts.size := by
      have hlen := congrArg List.length hDrop
      simp only [List.length_cons, List.length_drop, Array.length_toList] at hlen; omega
    have hSpecEq : outSpec = allOuts[oi]'hOiLt := by
      have h0 := congrArg (·[0]?) hDrop
      simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, Array.getElem?_toList,
        Array.getElem?_eq_getElem hOiLt, Option.some.injEq] at h0
      exact h0
    have hRestDrop : restOuts = allOuts.toList.drop (oi + 1) := by
      have htl := congrArg List.tail hDrop
      simpa [List.tail_drop] using htl
    unfold validateWStitchTasks at hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    have hStep := stepTask_validateDagViewCopy hSt1 hp
    rw [hSpecEq] at hStep hEq
    rcases hOutHW oi hOiLt with ⟨hH1, hWEq⟩
    have hAll1 := allSlotsCleanPad_of_wStripWrite hOiLt hH1 (by rw [hWEq]; exact hwEnd) hAll hStep hEq
    exact validateWStitchTasks_cleanPad hwEnd hOutHW hRestDrop hVal hRun1 hAll1
  | _, _, _, _ :: _, [], _, _, _, _, _, hVal, _, _ => by cases hVal

private theorem validateWStripLoop_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {desc : MultiDagAneDesc} {slicedBase bcastBase : LiveLocMap}
    {lastUse : ValueId → Nat} {wFull stripW sCount tot : Nat}
    (hOutHW : ∀ oi (hoi : oi < desc.outputs.size), (desc.outputs[oi]'hoi).dims.h = 1 ∧ (desc.outputs[oi]'hoi).dims.w = wFull)
    (s tid : Nat) (tasks : List DecodedTask) (st stEnd : ProgState)
    (hVal : validateWStripLoop hwx info out0 desc slicedBase bcastBase lastUse wFull stripW sCount tot
      s tid tasks = .ok ())
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hAll : AllSlotsCleanPad out0 desc.outputs st) :
    AllSlotsCleanPad out0 desc.outputs stEnd := by
  rw [validateWStripLoop.eq_def] at hVal
  split at hVal
  · have hEmpty : tasks.isEmpty = true := by unfold guardOk at hVal; cases ht : tasks.isEmpty <;> simp [ht] at hVal; rfl
    cases tasks with
    | cons _ _ => simp at hEmpty
    | nil => cases hRun; exact hAll
  · rename_i hge
    (try dsimp only [] at hVal); have ⟨hBand, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨slRes, hSlice, hVal⟩ := except_bind_ok hVal; rcases slRes with ⟨locAfterSlice, afterSliceId, afterSliceTasks⟩
    (try dsimp only [] at hVal); have ⟨stRes, hSteps, hVal⟩ := except_bind_ok hVal; rcases stRes with ⟨afterStitchId, remTasks⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBand
    rcases validateWSliceTasks_cleanPad hSlice hRun hAll with ⟨st1, hRun1, hAll1⟩
    exact validateDagStepsWithCont_forbidOutputSurf hSteps hRun1 fun tid' rem' loc' st2 hFin hRun2 hOutEq => by
      have hAll2 : AllSlotsCleanPad out0 desc.outputs st2 :=
        ⟨by rcases hAll1.1 with ⟨y, hy⟩; exact ⟨y, hOutEq.trans hy⟩,
         fun oi hoi sp ht hlay y' hy' => hAll1.2 oi hoi sp ht hlay y' (hOutEq.symm.trans hy')⟩
      (try dsimp only [] at hFin); have ⟨_, _, hFin⟩ := except_bind_ok hFin
      rcases validateWStitchTasks_cleanPad (by omega) hOutHW (by simp) hFin hRun2 hAll2 with ⟨st3, hRun3, hAll3⟩
      exact validateWStripLoop_cleanPad hOutHW (s + 1) afterStitchId remTasks st3 stEnd hVal hRun3 hAll3
termination_by sCount - s

private theorem validateWStripDagHwx_cleanPad {aneIn aneOut : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {inputs : Array (Surface UInt16)} {yHwx : Surface UInt16}
    (hExt : extractMultiDagAne? aneIn = some desc)
    (hVal : validateWStripDagHwx aneIn aneOut hwx info true = .ok ())
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx]) :
    let outs := info.surfaces.filter (·.direction == .output)
    ∃ out0, outs = #[out0] ∧
      AllSlotsCleanPad out0 desc.outputs { inputs := #[], outputs := #[(out0, yHwx)], l2 := #[], scratch := #[] } := by
  unfold validateWStripDagHwx at hVal
  rw [hExt] at hVal; dsimp only at hVal
  rcases runProgram_extract hRun with ⟨text, tasks, stFinal, hText, hTasks, hRunTasks, hOutMap⟩
  (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h4, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h5, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨out0Spec, _hOut0Spec, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hHw, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSc, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_uFor, hForOut, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
  have hOutHW : ∀ oi (hoi : oi < desc.outputs.size),
      (desc.outputs[oi]'hoi).dims.h = 1 ∧ (desc.outputs[oi]'hoi).dims.w = out0Spec.dims.w := by
    intro oi hoi
    have hAll := forIn_guard_array_all hForOut oi hoi
    simp only [Bool.and_eq_true, beq_iff_eq] at hAll
    exact hAll
  (try dsimp only [] at hVal); have ⟨text', hText', hVal⟩ := except_bind_ok hVal; rw [hText] at hText'; cases hText'
  (try dsimp only [] at hVal); have ⟨tasks', hTasks', hVal⟩ := except_bind_ok hVal; rw [hTasks] at hTasks'; cases hTasks'
  (try dsimp only [] at hVal); have ⟨_hTsz, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hInSz, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOutSz, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_hInNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hOutNd, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨out0, hOut0, hVal⟩ := ex_reqSome_ok hVal
  have hOutsArr : info.surfaces.filter (·.direction == .output) = #[out0] := by
    have hSz1 : (info.surfaces.filter (·.direction == .output)).size = 1 := beq_iff_eq.mp hOutSz
    have h0 : (info.surfaces.filter (·.direction == .output))[0]'(by omega) = out0 := by
      rw [Array.getElem?_eq_getElem (by omega)] at hOut0; cases hOut0; rfl
    apply Array.ext
    · simp [hSz1]
    · intro i hi1 hi2; have hi0 : i = 0 := by simp at hi2; omega
      subst hi0; simpa using h0
  have hSt0Out : (info.surfaces.filter (·.direction == .output)).map
      (fun s => (s, Array.replicate (s.span.toNat / 2) (none : Option UInt16))) =
      #[(out0, Array.replicate (out0.span.toNat / 2) none)] := by rw [hOutsArr]; simp
  have hVal' : (do
      let loc0 ← initDagLoc false (info.surfaces.filter (fun (s : ValidatedSurface) => s.direction == SurfaceDirection.input)).toList desc.inputs.toList desc.nodes.toList
      let slicedBase := loc0.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => e.2.2.1.w == out0Spec.dims.w
      let bcastBase := loc0.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => e.2.2.1.w == 1
      let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
      validateWStripLoop hwx info out0 desc slicedBase bcastBase lastUse out0Spec.dims.w
        aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList) = .ok () := by
    split at hVal
    · (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; exact hVal
    · (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; exact hVal
  (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  have hAll0 := allSlotsCleanPad_init out0 desc.outputs st0 hSt0Out
  have hAllFinal := validateWStripLoop_cleanPad hOutHW 0 0 tasks.toList _ stFinal hVal' hRunTasks hAll0
  rcases hAllFinal.1 with ⟨yEnd, hyEnd⟩
  have hyEq : yEnd = yHwx := by
    have hMap : (stFinal.outputs.map Prod.snd) = #[yEnd] := by rw [hyEnd]; simp
    have h0 := congrArg (·[0]?) (hMap.symm.trans hOutMap)
    simpa using h0
  subst hyEq
  exact ⟨out0, hOutsArr, ⟨⟨yEnd, rfl⟩, fun oi hoi sp ht hlay y' hy' => by
    have hY := singleton_out_snd_eq hy'; subst hY
    exact hAllFinal.2 oi hoi sp ht hlay yEnd hyEnd⟩⟩

-- ============================================================================
-- 4. Unified Stage Clean-Padding Theorem & Byte-Slice Unpacking Corollary
-- ============================================================================

/-- Any stage passing `validateStageHwx` produces clean (`none`) row-padding cells on every
    logical output slot `oi < desc.outputs.size` of its packed HWX output surface `yHwx`. -/
theorem stage_output_clean_padding {st : Vane.Backend.Partition.CompiledStage} {desc : MultiDagAneDesc}
    {stageInSurfs : Array (Surface UInt16)} {yHwx : Surface UInt16}
    (hValHwx : validateHwx st.compiled.hwx = .ok st.compiled.info)
    (hStageVal : validateStageHwx st = .ok ())
    (hExt : extractMultiDagAne? st.slicedProgram = some desc)
    (hRun : Machine.runProgram st.compiled.hwx st.compiled.info stageInSurfs = .ok #[yHwx]) :
    ∀ oi (hoi : oi < desc.outputs.size),
      let d := (desc.outputs[oi]'hoi).dims
      let off := packedOutOffset desc.outputs oi
      ∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < alignUp (2 * d.w) 64 → xb % 2 = 0 →
        yHwx.getD ((off + ch * surfPlane d + r * surfRow d + xb) / 2) none = none := by
  unfold validateStageHwx at hStageVal
  (try dsimp only [] at hStageVal); have ⟨parsedInfo, hParsed, hStageVal⟩ := except_bind_ok hStageVal
  rw [hValHwx] at hParsed; cases hParsed
  (try dsimp only [] at hStageVal); have ⟨_, _, hStageVal⟩ := except_bind_ok hStageVal
  (try dsimp only [] at hStageVal); have ⟨_, _, hStageVal⟩ := except_bind_ok hStageVal; (try dsimp only [] at hStageVal); have ⟨_, _, hStageVal⟩ := except_bind_ok hStageVal; (try dsimp only [] at hStageVal); have ⟨_, _, hStageVal⟩ := except_bind_ok hStageVal; (try dsimp only [] at hStageVal); have ⟨_, _, hStageVal⟩ := except_bind_ok hStageVal
  have hAll : ∃ out0, AllSlotsCleanPad out0 desc.outputs
      { inputs := #[], outputs := #[(out0, yHwx)], l2 := #[], scratch := #[] } := by
    split at hStageVal
    · rcases validateMultiDagHwx_cleanPad hExt hStageVal hRun with ⟨out0, _, hA⟩; exact ⟨out0, hA⟩
    · split at hStageVal
      · by_cases hW : st.aneProgram.stripWidth > 0
        · unfold validateMultiStripDagHwx at hStageVal
          simp only [hW, ↓reduceIte] at hStageVal
          rcases validate2DStripDagHwx_cleanPad hExt hStageVal hRun with ⟨out0, _, hA⟩; exact ⟨out0, hA⟩
        · rcases validateMultiStripDagHwx_cleanPad hW hExt hStageVal hRun with ⟨out0, _, hA⟩; exact ⟨out0, hA⟩
      · split at hStageVal
        · rcases validateWStripDagHwx_cleanPad hExt hStageVal hRun with ⟨out0, _, hA⟩; exact ⟨out0, hA⟩
        · cases hStageVal
  rcases hAll with ⟨out0, hA⟩
  intro oi hoi d off ch r xb hch hr hxbLo hxbHi hxbEv
  exact hA.2 oi hoi out0.span.toNat rfl rfl yHwx rfl ch r xb hch hr hxbLo hxbHi hxbEv

/-- When a logical output slice `[byteOff, byteOff + surfSpan d)` of a packed HWX output surface
    `yHwx` has clean (`none`) row padding, taking that raw byte slice of `surfaceToBytes yHwx`
    equals `surfaceToBytes (unpackOutputSurface d byteOff yHwx)` byte-for-byte. -/
theorem surfaceToBytes_slice_eq_unpackOutputSurface
    {d : TensorDims} {byteOff : Nat} {yHwx : Surface UInt16}
    (hOff64 : byteOff % 64 = 0)
    (hBound : byteOff + surfSpan d ≤ 2 * yHwx.size)
    (hClean : ∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < alignUp (2 * d.w) 64 → xb % 2 = 0 →
      yHwx.getD ((byteOff + ch * surfPlane d + r * surfRow d + xb) / 2) none = none) :
    ((surfaceToBytes yHwx).drop byteOff).take (surfSpan d) =
    surfaceToBytes (unpackOutputSurface d byteOff yHwx) := by
  have hSpanEv : surfSpan d % 2 = 0 := by have := surfSpan_dvd64 d; omega
  have hLhsLen : (((surfaceToBytes yHwx).drop byteOff).take (surfSpan d)).length = surfSpan d := by
    rw [List.length_take, List.length_drop, surfaceToBytes_length]
    omega
  have hUnpSz : (unpackOutputSurface d byteOff yHwx).size = surfSpan d / 2 := by
    unfold unpackOutputSurface; simp
  have hRhsLen : (surfaceToBytes (unpackOutputSurface d byteOff yHwx)).length = surfSpan d := by
    rw [surfaceToBytes_length, hUnpSz]
    omega
  apply List.ext_getElem (hLhsLen.trans hRhsLen.symm)
  intro k hk1 hk2
  have hk : k < surfSpan d := hLhsLen ▸ hk1
  have hByteAt : ∀ (s : Surface UInt16) (j : Nat) (hj : j < (surfaceToBytes s).length),
      (surfaceToBytes s)[j]'hj =
        BitVec.ofNat 8 (let w := (s.getD (j / 2) none).getD 0x0000
          if j % 2 == 0 then w.toUInt8 else (w >>> 8).toUInt8).toNat := by
    intro s j hj
    have hj' : j < 2 * s.size := by rw [surfaceToBytes_length] at hj; exact hj
    have hSzData : (bytesOfSurface s).data.size = 2 * s.size := bytesOfSurface_size s
    have hMap : (surfaceToBytes s)[j]'hj = BitVec.ofNat 8 ((bytesOfSurface s).data[j]'(hSzData.symm ▸ hj')).toNat := by
      simp only [surfaceToBytes, byteArrayToBytes, List.getElem_map, Array.getElem_toList]
    rw [hMap]
    congr 1; congr 1
    have hDataEq : (bytesOfSurface s).data[j]'(hSzData.symm ▸ hj') =
        (let w := (s.getD (j / 2) none).getD 0x0000
         if j % 2 == 0 then w.toUInt8 else (w >>> 8).toUInt8) := by
      unfold bytesOfSurface
      rw [Array.getElem_ofFn]
      cases s.getD (j / 2) none <;> rfl
    exact hDataEq
  rw [List.getElem_take, List.getElem_drop, hByteAt yHwx (byteOff + k),
    hByteAt (unpackOutputSurface d byteOff yHwx) k]
  have hMod2 : (byteOff + k) % 2 = k % 2 := by omega
  have hDiv2 : (byteOff + k) / 2 = (byteOff + 2 * (k / 2)) / 2 := by omega
  have hCellEq : (yHwx.getD ((byteOff + k) / 2) none).getD 0x0000 =
      ((unpackOutputSurface d byteOff yHwx).getD (k / 2) none).getD 0x0000 := by
    rw [hDiv2]
    have hk2Lt : k / 2 < surfSpan d / 2 := by omega
    have hRhs : (unpackOutputSurface d byteOff yHwx).getD (k / 2) none =
        let b := 2 * (k / 2)
        let ch := b / surfPlane d
        let rem := b % surfPlane d
        let r := rem / surfRow d
        let col := (rem % surfRow d) / 2
        if ch < d.c ∧ r < d.h ∧ col < d.w then yHwx.getD ((byteOff + b) / 2) none else none := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hUnpSz]; exact hk2Lt),
        Option.getD_some]
      unfold unpackOutputSurface
      rw [Array.getElem_ofFn]
    rw [hRhs]
    dsimp only []
    let b := 2 * (k / 2)
    have hbLt : b < surfSpan d := by dsimp only [b]; omega
    have hsrPos : 0 < surfRow d := by
      cases hsr : surfRow d with
      | zero => unfold surfSpan surfPlane at hbLt; rw [hsr, Nat.mul_zero, Nat.mul_zero] at hbLt; omega
      | succ _ => omega
    have hchPos : 0 < d.c := by
      cases hc0 : d.c with
      | zero => unfold surfSpan at hbLt; rw [hc0, Nat.zero_mul] at hbLt; omega
      | succ _ => omega
    have hhPos : 0 < d.h := by
      cases hh0 : d.h with
      | zero => unfold surfSpan surfPlane at hbLt; rw [hh0, Nat.zero_mul, Nat.mul_zero] at hbLt; omega
      | succ _ => omega
    have hspPos : 0 < surfPlane d := Nat.mul_pos hhPos hsrPos
    have hchLt : b / surfPlane d < d.c := by
      unfold surfSpan at hbLt
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm d.c (surfPlane d) ▸ hbLt)
    have hrLt : b % surfPlane d / surfRow d < d.h := by
      have hModLt : b % surfPlane d < d.h * surfRow d := Nat.mod_lt b hspPos
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm d.h (surfRow d) ▸ hModLt)
    have hxbLt : b % surfPlane d % surfRow d < surfRow d := Nat.mod_lt _ hsrPos
    have hxbEv : (b % surfPlane d % surfRow d) % 2 = 0 := by
      have h1 : 2 ∣ surfPlane d := ⟨surfPlane d / 2, by have := surfPlane_dvd64 d; omega⟩
      have h2 : 2 ∣ surfRow d := ⟨surfRow d / 2, by have := surfRow_dvd64 d; omega⟩
      rw [Nat.mod_mod_of_dvd _ h2, Nat.mod_mod_of_dvd _ h1]
      dsimp only [b]; omega
    have hbDecomp : b = b / surfPlane d * surfPlane d + b % surfPlane d / surfRow d * surfRow d +
        b % surfPlane d % surfRow d := by
      have h1 : b / surfPlane d * surfPlane d + b % surfPlane d = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b (surfPlane d)
      have h2 : b % surfPlane d / surfRow d * surfRow d + b % surfPlane d % surfRow d = b % surfPlane d := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (b % surfPlane d) (surfRow d)
      omega
    change (yHwx.getD ((byteOff + b) / 2) none).getD 0x0000 =
      (if b / surfPlane d < d.c ∧ b % surfPlane d / surfRow d < d.h ∧ b % surfPlane d % surfRow d / 2 < d.w
       then yHwx.getD ((byteOff + b) / 2) none else none).getD 0x0000
    by_cases hxw : b % surfPlane d % surfRow d / 2 < d.w
    · simp only [hchLt, hrLt, hxw, and_self, ↓reduceIte]
    · simp only [hchLt, hrLt, hxw, and_false, ↓reduceIte]
      have hxbLo : 2 * d.w ≤ b % surfPlane d % surfRow d := by omega
      have hNone := hClean (b / surfPlane d) (b % surfPlane d / surfRow d) (b % surfPlane d % surfRow d)
        hchLt hrLt hxbLo hxbLt hxbEv
      have hOffEq : byteOff + b = byteOff + b / surfPlane d * surfPlane d +
          b % surfPlane d / surfRow d * surfRow d + b % surfPlane d % surfRow d := by omega
      rw [hOffEq, hNone]
  dsimp only []
  rw [hMod2, hCellEq]

end Vane.Proofs.Elf.OutputPadding
