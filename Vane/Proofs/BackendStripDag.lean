module
public import Vane.Spec.FrozenStripE2E
import all Vane.Backend.ValidateDag
import Vane.Proofs.CompileGate
import Vane.Proofs.CoreIR
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.Backend2DStripDag
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.CoreToHwx
import Vane.Proofs.DonatedConcurrent
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag
public import Vane.Proofs.BackendStripDag.StripConv
public import Vane.Proofs.BackendStripDag.MultiStrip


public section


/-!
# Verified End-to-End Spatial H-Strip Splitting Soundness Proof

Proves:
1. Row-band coverage (`ceilDiv_mul_ge`, `stripOutBand_lt_full`) and multi-channel strip write
   preservation (`write_outputStripSurfRegionAt_preserves_other_rows`) via `MemPort.inWrittenRow`.
2. Exact 1x1 and 3x3 strip-slice convolution equivalence (`strip_neConv_eval_eq`).
3. Single-strip soundness (`validateMultiStripSteps_sound`) and outer strip induction
   (`validateMultiStripLoop_sound` → `validateMultiStripDagHwx_sound`).
4. Top-level fail-closed end-to-end theorems:
   - `e2e_strict_verified_concurrent_sound : Vane.Spec.S_e2e_strict_verified_concurrent`
   - `e2e_strict_verified_ane_concurrent_sound : Vane.Spec.S_e2e_strict_verified_ane_concurrent`
   - `e2e_strict_verified_core_direct_concurrent_sound : Vane.Spec.S_e2e_strict_verified_core_direct_concurrent`
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.LayoutSelect Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag Vane.Backend.SyncAndEmit
open Vane.Spec Vane.Spec.Machine Vane.Spec.ConcurrentMachine Vane.Spec.MachineMicroOp
open Vane.Proofs 


/-- Reusable Translation Validator soundness theorem for multi-output packed spatially H-stripped
    (`stripAxis = 2`, `stripCount > 1`, `outputs.size ≥ 1`) DAGs (`validateMultiStripDagHwx`). -/
theorem validateMultiStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  by_cases h2d : aneOut.stripWidth > 0
  · unfold validateMultiStripDagHwx at hVal; simp only [h2d, ↓reduceIte] at hVal
    exact validate2DStripDagHwx_sound aneIn aneOut hwx info strict desc hDesc hVal xs
  · rcases stripDag_multiStrip_unpack_header h2d hDesc hVal with
      ⟨out0Spec, text, tasks, out0, inMap, radii, hNoSt, hInLe3, hOutGe1, hFullGt1, hSCountEq, hOutNd,
       hAllOutsHW, hSlice, hDecode, hTGe, hInSz, hOutsEq, hInNdB, hOutNdSB, hInMap, hLoop⟩
    rw [hwxInputSurfaces_eq_inputSurfaces_of_static_empty desc hNoSt
      (Nat.le_trans (Array.size_filter_le ..) hInLe3) xs]
    have hAllNone : ∀ inp ∈ desc.inputs.toList, inp.staticData? = none := fun inp hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      exact stripDag_all_not_static_of_static_empty_sd hNoSt ⟨i, by simpa using hi⟩
    rcases stripDag_initStripInputMap_props out0Spec.dims.h out0Spec.dims.w hAllNone hInMap with ⟨hSpans, hInMapMem⟩
    obtain ⟨xs', _, hSurfEq, hInitEq⟩ := stripDag_castInps_of_static_empty_sd hNoSt xs
    have hDescSurfEq : desc.inputSurfaces xs =
        Array.ofFn (fun i : Fin desc.inputs.size => surfaceOf (desc.inputs[i]'i.isLt).dims (xs' i)) := hSurfEq
    have hDescInitEq : initMultiDagEnv desc xs =
        List.ofFn (fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, (⟨(desc.inputs[i]'i.isLt).dims, xs' i⟩ : DagVal))) := hInitEq
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    rcases extractMultiDagAne_valid hDesc with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
    rcases evalDagNodes_valid (initMultiDagEnv_shapesMatch desc xs) hNodesV with ⟨vEnvOut, hEvOut, hShapesOut⟩
    rcases stripDag_validateMultiStripLoop_sound hFullGt1 hOutGe1 hSCountEq hOutNd
        (fun j => (hAllOutsHW j).1) (fun j => (hOutsSpec (desc.outputs[j]'j.isLt) (Array.getElem_mem_toList j.isLt)).1)
        hNodesV hEvOut aneOut.stripCount 0 0 tasks.toList st0 (Nat.sub_zero _).symm
        (by
          dsimp only [st0]; rw [hDescSurfEq, hDescInitEq]
          exact stripDag_strip_init_inputs_match hInSz (by simpa only [Array.toList_map] using of_decide_eq_true hInNdB) hIdNd hInPos hInMapMem)
        ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutsEq, Array.map_singleton],
          fun _ _ _ _ _ _ hCond => by have h0 := hCond.elim id And.right; rw [Nat.zero_mul, Nat.min_zero] at h0; exact absurd h0 (Nat.not_lt_zero _)⟩ hLoop with
      ⟨stFinal, hRunAll, ⟨y, hyEq, hAllRows⟩⟩
    rw [Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)] at hAllRows
    refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdSB
        (by rw [hDescSurfEq, Array.size_ofFn, hInSz])
        (by rw [hDescSurfEq]; exact all_inputSurf_size_eq (xs := xs') hInSz hSpans) hRunAll hyEq, fun oi ch r col => ?_⟩
    rcases hShapesOut (desc.outputs[oi]'oi.isLt).id (desc.outputs[oi]'oi.isLt).dims
      (hOutsSpec (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt)).2 with ⟨tOut, htOutLu⟩
    have hEvalEq : desc.evalTensor xs oi = some tOut := by
      unfold MultiDagAneDesc.evalTensor; rw [hEvOut]; dsimp only; rw [htOutLu]; simp only [↓reduceDIte]
    rw [show desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut by unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]]
    exact hAllRows oi tOut htOutLu ch r col (Or.inl ((hAllOutsHW oi).1 ▸ r.isLt))

/-- When `validateMultiStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateMultiStripDagHwx at hVal
  by_cases h2d : aneOut.stripWidth > 0
  · simp only [h2d, ↓reduceIte] at hVal; exact validate2DStripDagHwx_strict_extract hVal
  · simp only [h2d, ↓reduceIte] at hVal
    cases hExt : extractMultiDagAne? aneIn with
    | none => rw [hExt] at hVal; cases hVal
    | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

-- ============================================================================
-- 5. `compileAneProgram` Strip Gate & End-to-End Theorems
-- ============================================================================

/-- Soundness of `validateScratchDepDistFresh`: whenever `validateScratchDepDistFresh hwx info`
    succeeds and `verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)`,
    `ScratchDepDistFresh fps` holds. -/
theorem validateScratchDepDistFresh_sound
    {hwx : ByteArray} {info : HwxInfo}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hVal : validateScratchDepDistFresh hwx info = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    ScratchDepDistFresh fps := by
  unfold validateScratchDepDistFresh at hVal; rw [hFp] at hVal; simp only [bind, Except.bind] at hVal
  have hCheck : checkAllScratchDepDistFresh fps = true := by
    cases hC : checkAllScratchDepDistFresh fps with
    | true => rfl
    | false => rw [hC] at hVal; cases hVal
  intro i hi b hb hbRes hbWr p hp a ha haRes haPort haWr hOv
  have hbAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck i (List.mem_range.mpr hi)) b hb
  unfold checkScratchReadDepDistFresh at hbAll
  simp only [show (b.resource != .scratch || b.isWrite) = false by rw [hbRes, hbWr]; rfl,
    Bool.false_eq_true, ↓reduceIte] at hbAll
  have haAll := List.all_eq_true.mp (List.all_eq_true.mp hbAll p (List.mem_range.mpr hp)) a ha
  simp only [show (a.resource == .scratch && a.port == .resDma && a.isWrite &&
      vIntervalsOverlap a.lo a.hi b.lo b.hi) = true by rw [haRes, haPort, haWr, hOv]; rfl,
    ↓reduceIte, Bool.and_eq_true] at haAll
  exact ⟨fun hbPort => by
           have h1 := haAll.1; rw [hbPort] at h1
           simp only [show (DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
             ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2,
         fun hbPort => by
           have h2 := haAll.2; rw [hbPort] at h2
           simp only [show (DramAccessPort.src2Dma == DramAccessPort.src2Dma) = true from rfl,
             ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2⟩

/-- Fail-closed gate: every `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    has passed `validateDonationsHwx`, `validateScratchDepDistFresh`, `validateNeMatmulKeepLive`,
    AND one of the three strict multi-output validators (`validateMultiDagHwx`,
    `validateMultiStripDagHwx`, or `validateWStripDagHwx`). -/
theorem compileAneProgram_strict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  obtain ⟨_, _, _, _, hFin⟩ := CompileGate.compileAneProgram_elim h
  obtain ⟨_, _, hDon, hDepFresh, hKeepLive, hBranch⟩ := CompileGate.finalizeAneCompile_elim hFin
  refine ⟨hDon, hDepFresh, hKeepLive, ?_⟩
  rcases hBranch with h1 | ⟨hA, hS, _, hV⟩ | ⟨hA, hS, _, hV⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨hA, hS, hV⟩)
  · exact Or.inr (Or.inr ⟨hA, hS, hV⟩)

private theorem e2e_strict_core_pipeline
    {g0 : SSAGraph CoreOp} {fuel : Nat} {env : Env UInt16} {ysCore : List (TensorVal UInt16)}
    (hwf0 : WellFormed g0)
    (hEval0 : evalCoreFp16Outputs g0 env = some ysCore) :
    evalCoreFp16Outputs (viewSimplify (dce g0) fuel) env = some ysCore :=
  evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
    (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hEval0)

private theorem e2e_strict_run_dispatch
    {aneProg aneOut : AneProgram} {cm : CompiledMachineProgram}
    {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hExt : extractMultiDagAne? aneProg = some desc)
    (hBranch :
      (aneOut.stripCount = 1 ∧ validateMultiDagHwx aneProg cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()))
    (hNonNaN : aneOut.stripAxis = 3 →
      ∀ (ii : Fin desc.runtimeInputs.size) (ch : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (xs ii ch r col) = false)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.runtimeInputs.size) (ch : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col) :
    ∃ yHwx,
      Machine.runProgram cm.hwx cm.info (desc.hwxInputSurfaces xs) = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size) (ch : Fin (desc.outputs[oi]'oi.isLt).dims.c)
        (r : Fin (desc.outputs[oi]'oi.isLt).dims.h) (col : Fin (desc.outputs[oi]'oi.isLt).dims.w),
        elemAt (desc.outputs[oi]'oi.isLt).dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hExt) xs oi ch r col) := by
  rcases hBranch with ⟨_, hMultiVal⟩ | ⟨_, _, hStripVal⟩ | ⟨hAxis3, _, hWStripVal⟩
  · exact validateMultiDagHwx_sound aneProg cm.hwx cm.info true desc hExt hMultiVal xs hInputsNorm
  · exact validateMultiStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hStripVal xs
  · exact validateWStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hWStripVal xs (hNonNaN hAxis3)

private theorem packedOutOffset_congr_dims
    {outs1 outs2 : Array DagAneOutput}
    (hSz : outs1.size = outs2.size)
    (hDims : ∀ i : Fin outs2.size, (outs1[i.val]'(hSz.symm ▸ i.isLt)).dims = (outs2[i]'i.isLt).dims) :
    ∀ k, k ≤ outs2.size → packedOutOffset outs1 k = packedOutOffset outs2 k := by
  intro k hk
  induction k with
  | zero => rw [packedOutOffset_zero, packedOutOffset_zero]
  | succ m ih =>
    have hm : m < outs2.size := hk
    rw [packedOutOffset_succ (hSz.symm ▸ hm), packedOutOffset_succ hm, ih (Nat.le_of_lt hm), hDims ⟨m, hm⟩]
    simp only [Fin.getElem_fin]

private theorem packPhysicalInputSurfaces_unpacked_getElem!
    (plan : RuntimeInputPackPlan) (staticInps : List DagAneInput)
    (rtSurfs : Array (Machine.Surface UInt16)) (i : Nat)
    (hNotPack : plan.isPacked = false) (hi : i < rtSurfs.size) :
    (packPhysicalInputSurfaces plan staticInps rtSurfs)[i]! = rtSurfs[i]'hi := by
  unfold packPhysicalInputSurfaces
  simp only [hNotPack, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact getElem!_pos rtSurfs i hi
  · rw [getElem!_pos _ i (by simp only [Array.size_push]; omega), Array.getElem_push_lt hi]

private theorem strict_donated_cellNone
    {aneProg : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {xs : desc.Inputs} {yHwx : Machine.Surface UInt16}
    (hDesc : extractMultiDagAne? aneProg = some desc)
    (hDon : validateDonationsHwxRaw aneProg hwx info machineDonations = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hElems : ∀ (oi : Fin desc.outputs.size)
      (ch : Fin (desc.outputs[oi]'oi.isLt).dims.c) (r : Fin (desc.outputs[oi]'oi.isLt).dims.h) (col : Fin (desc.outputs[oi]'oi.isLt).dims.w),
      elemAt (desc.outputs[oi]'oi.isLt).dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
        some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col)) :
    ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneProg.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.hwxInputSurfaces xs)[inIdx]!.getD idx none = none := by
  intro inIdx outIdx hMem idx hNone
  rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hEmpty, _⟩ | hSingle
  · rw [hEmpty] at hMem; cases hMem
  · rcases hSingle with ⟨_, _, hDesc', _, hDonList, ⟨_, hNotPack⟩, _, _, _, hinD', _, houtD', _, hDimsEq, _⟩
    rw [hDesc] at hDesc'; cases hDesc'
    rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
    have hSurfIdx : (desc.hwxInputSurfaces xs)[inIdx]! =
        surfaceOf (desc.runtimeInputs[inIdx]'hinD').dims (xs ⟨inIdx, hinD'⟩) := by
      unfold MultiDagAneDesc.hwxInputSurfaces
      rw [packPhysicalInputSurfaces_unpacked_getElem! _ _ _ _ hNotPack
        (by unfold MultiDagAneDesc.inputSurfaces; rw [Array.size_ofFn]; exact hinD')]
      unfold MultiDagAneDesc.inputSurfaces
      rw [Array.getElem_ofFn]; rfl
    rw [hSurfIdx]
    have hDefIn : ∀ (ch : Fin (desc.runtimeInputs[inIdx]'hinD').dims.c) (r : Fin (desc.runtimeInputs[inIdx]'hinD').dims.h)
        (col : Fin (desc.runtimeInputs[inIdx]'hinD').dims.w), (elem (desc.runtimeInputs[inIdx]'hinD').dims yHwx ch r col).isSome = true := by
      rw [hDimsEq]; intro ch r col
      have hE := hElems ⟨0, houtD'⟩ ch r col; rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
      exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
    exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone

private theorem e2e_strict_map_outputs
    {g2 : SSAGraph CoreOp} {aneProg : AneProgram} {hCore : MultiCoreDagGraph g2} {hDag : MultiDagAneProgram aneProg}
    {ysCore : List (TensorVal UInt16)} {xs : (multiDagAneDesc aneProg hDag).Inputs} {yHwx : Machine.Surface UInt16}
    (hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag))
    (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g2 hCore).size)
    (hDims : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims)
    (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size)
    (hHwxEq : ∀ (oi : Fin (multiDagAneDesc aneProg hDag).outputs.size)
      (ch : Fin ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims.c) (r : Fin ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims.h)
      (col : Fin ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims.w),
      elemAt ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims (packedOutOffset (multiDagAneDesc aneProg hDag).outputs oi.val) yHwx ch r col =
        some ((multiDagAneDesc aneProg hDag).eval (extractMultiDagAne_valid hExtA) xs oi ch r col))
    (hOutAll : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]'oi.isLt; let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
            ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩ ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩ ⟨r.val, (hDims oi).symm ▸ r.isLt⟩ ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
          yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :
    ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]'oi.isLt; let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
      ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          elemAt outSpec.dims byteOff yHwx ch r col =
            some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  intro oi; obtain ⟨hsh, hCoreElem⟩ := hOutAll oi; refine ⟨hsh, fun ch r col => ?_⟩
  let aDesc := multiDagAneDesc aneProg hDag
  let oiA : Fin aDesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
  have hDimOi : (aDesc.outputs[oiA]'oiA.isLt).dims = ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims := hDims oi
  have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
  rw [hCoreElem ch r col] at h1
  have hElemEq : elemAt ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims (packedOutOffset (multiCoreDagOuts g2 hCore) oi.val) yHwx ch r col =
      elemAt (aDesc.outputs[oiA]'oiA.isLt).dims (packedOutOffset aDesc.outputs oiA.val) yHwx
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
    unfold elemAt; dsimp only [oiA]
    change yHwx.getD ((packedOutOffset (multiCoreDagOuts g2 hCore) oi.val + surfOffset ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims ch.val r.val col.val) / 2) none =
      yHwx.getD ((packedOutOffset aDesc.outputs oi.val + surfOffset (aDesc.outputs[oiA]'oiA.isLt).dims ch.val r.val col.val) / 2) none
    rw [hDimOi, packedOutOffset_congr_dims hOutSz hDims oi.val (Nat.le_of_lt oi.isLt)]
  rw [hElemEq, h1]

private theorem compileAneProgram_strict_bundle
    {aneIn aneOut : AneProgram} {stripMode : StripMode} {allowW : Bool} {cm : CompiledMachineProgram}
    (hComp : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    ∃ summary fps,
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      validateDonationsHwxRaw aneIn cm.hwx cm.info
        (cm.machine.donations.map fun d => (d.inputSurfIdx, d.outputSurfIdx)) = .ok () ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
      ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
       (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
          validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
       (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
          validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ := compileAneProgram_verifyFootprints aneIn stripMode allowW aneOut cm hComp
  obtain ⟨hDon, hDepFresh, _, hBranch⟩ := compileAneProgram_strict_validated aneIn stripMode allowW aneOut cm hComp
  rw [CompileGate.validateDonationsHwx_def] at hDon
  have hDonEq : cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations := by
    rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hE1, hE2⟩ | ⟨_, _, _, hEq, _⟩
    · rw [hE1, hE2]
    · exact hEq
  exact ⟨summary, fps, hFp, hSz, hDon, validateScratchDepDistFresh_sound hDepFresh hFp, hDonEq, hBranch⟩

private theorem e2e_strict_core_direct_aux
    (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (hLower : lowerCoreToAne g opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (aneOut.stripAxis = 3 → EnvNonNaN env) →
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          multiCoreHwxInputSurfaces g hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
              let outSpec := (multiCoreDagOuts g hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elemAt outSpec.dims byteOff yHwx ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  have hCore := lowerCoreToAne_strict_multiCoreDag g opts aneProg hLower
  obtain ⟨summary, fps, hFp, hSz, hDon, hScratchFresh, hDonEq, hBranch⟩ := compileAneProgram_strict_bundle hComp
  refine ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun env ysCore hNonNaN hNeNorm hEval => ?_⟩
  obtain ⟨hDag, hOutSz, hDims, hNormImpl, hLow⟩ := lowerCoreToAne_multi_sound g opts aneProg hCore hLower
  obtain ⟨xs, hLen, hSurfs, hNonNaNxs, hNeNormXs, hOutAll⟩ := hLow env ysCore hNeNorm hEval
  have hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) := (Option.some_get hDag).symm
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    e2e_strict_run_dispatch hExtA hBranch (fun h3 => hNonNaNxs (hNonNaN h3))
      (fun hA => hNeNormXs (hNeNorm (hNormImpl hA)))
  have hHwxSurfs := hwxInputSurfaces_eq_of_runtime_and_static (lowerCoreToAne_validated g opts aneProg hLower) hSurfs
  exact ⟨(multiDagAneDesc aneProg hDag).hwxInputSurfaces xs, yHwx, hHwxSurfs,
    fun _ _ hTr hDone => runProgramConcurrentDonated_eq_runProgram hDon hFp hRun
      (strict_donated_cellNone hExtA hDon hFp hHwxEq) hTr hDone,
    hLen, e2e_strict_map_outputs hExtA hOutSz hDims hLen hHwxEq hOutAll⟩

/-- Fail-closed end-to-end soundness:
    covers multi-output packed surfaces (`outputs.size ≥ 1`), native 2D `[1, C]`, 3D `[H, M, K]`,
    and 4D `[1, C, H, W]` logical shapes, SOK channel-split (`Cout > 512`),
    unstripped (`stripCount = 1`), spatial H-strips (`stripAxis = 2`), sequence W-strips
    (`stripAxis = 3` under `EnvNonNaN`), raw-input views/slices/concats (under `EnvNeNorm`),
    and aliased-BO buffer donations (`runProgramConcurrentDonated`), requiring NO `MultiCoreDagGraph`,
    NO `MultiDagAneProgram`, NO `stripAxis` hypothesis, and NO task-count hypothesis. -/
theorem e2e_strict_verified_concurrent_sound : Vane.Spec.S_e2e_strict_verified_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hLower hComp
  obtain ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, hRun⟩ :=
    e2e_strict_core_direct_aux g2 opts stripMode allowW aneProg aneOut cm hLower hComp
  exact ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun env ysCore hN hE hEv0 =>
    hRun env ysCore hN hE (e2e_strict_core_pipeline hwf0 hEv0)⟩

/-- Unfolded monomorphic form of `e2e_strict_verified_concurrent_sound`. -/
theorem s_e2e_strict_verified_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g2) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
          evalCoreFp16Outputs g0 env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreHwxInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
                let outSpec := (multiCoreDagOuts g2 hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
                ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :=
  e2e_strict_verified_concurrent_sound

/-- Fail-closed end-to-end AneIR → `compileAneProgram` → concrete 4-micro-op concurrent HWX
    execution soundness, covering `compile-graph` and all single-op CLI commands directly from
    `AneProgram`. -/
theorem e2e_strict_verified_ane_concurrent_sound : Vane.Spec.S_e2e_strict_verified_ane_concurrent := by
  intro aneIn stripMode allowW aneOut cm hComp
  obtain ⟨summary, fps, hFp, hSz, hDon, hScratchFresh, hDonEq, hBranch⟩ := compileAneProgram_strict_bundle hComp
  have hAne : MultiDagAneProgram aneIn := by
    rcases hBranch with ⟨_, hV⟩ | ⟨_, _, hV⟩ | ⟨_, _, hV⟩
    · exact validateMultiDagHwx_strict_extract hV
    · exact validateMultiStripDagHwx_strict_extract hV
    · exact validateWStripDagHwx_strict_extract hV
  have hExtA : extractMultiDagAne? aneIn = some (multiDagAneDesc aneIn hAne) := (Option.some_get hAne).symm
  refine ⟨hAne, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun xs hNonNaN hInputsNorm => ?_⟩
  obtain ⟨yHwx, hRun, hHwxEq⟩ := e2e_strict_run_dispatch hExtA hBranch hNonNaN hInputsNorm
  exact ⟨yHwx, fun _ _ hTr hDone => runProgramConcurrentDonated_eq_runProgram hDon hFp hRun
    (strict_donated_cellNone hExtA hDon hFp hHwxEq) hTr hDone, hHwxEq⟩

/-- Unfolded monomorphic form of `e2e_strict_verified_ane_concurrent_sound`. -/
theorem s_e2e_strict_verified_ane_concurrent_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      ∃ (hAne : MultiDagAneProgram aneIn) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
        ∀ (xs : MultiDagAneInputs aneIn hAne),
          (aneOut.stripAxis = 3 → MultiDagInputsNonNaN aneIn hAne xs) →
          ((multiDagAneDesc aneIn hAne).needsInputNeNorm = true → MultiDagInputsNeNorm aneIn hAne xs) →
          ∃ (yHwx : Machine.Surface UInt16),
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info (multiDagAneHwxInputSurfaces aneIn hAne xs) tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneIn.donations.toList
                (multiDagAneHwxInputSurfaces aneIn hAne xs) tr = .ok #[yHwx]) ∧
            ∀ (oi : Fin (multiDagAneOuts aneIn hAne).size)
              (ch : Fin (multiDagAneOuts aneIn hAne)[oi].dims.c)
              (r : Fin (multiDagAneOuts aneIn hAne)[oi].dims.h)
              (col : Fin (multiDagAneOuts aneIn hAne)[oi].dims.w),
              elemAt (multiDagAneOuts aneIn hAne)[oi].dims
                (packedOutOffset (multiDagAneOuts aneIn hAne) oi.val) yHwx ch r col =
                some (multiDagAneSem aneIn hAne xs oi ch r col) :=
  e2e_strict_verified_ane_concurrent_sound

/-- Fail-closed end-to-end CoreIR → LayoutSelect → `compileAneProgram` → concrete 4-micro-op
    concurrent HWX execution soundness for ANY `WellFormed g` passed directly to
    `lowerCoreToAne g opts` (covering `coreGraph` from `runStandardPipeline` in `compile-onnx`). -/
theorem e2e_strict_verified_core_direct_concurrent_sound :
    Vane.Spec.S_e2e_strict_verified_core_direct_concurrent :=
  fun g opts stripMode allowW aneProg aneOut cm _ hLower hComp =>
    e2e_strict_core_direct_aux g opts stripMode allowW aneProg aneOut cm hLower hComp

/-- Unfolded monomorphic form of `e2e_strict_verified_core_direct_concurrent_sound`. -/
theorem s_e2e_strict_verified_core_direct_concurrent_unfolded :
    ∀ (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g →
      lowerCoreToAne g opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
          evalCoreFp16Outputs g env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreHwxInputSurfaces g hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
                let outSpec := (multiCoreDagOuts g hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
                ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :=
  e2e_strict_verified_core_direct_concurrent_sound

end Vane.Proofs
