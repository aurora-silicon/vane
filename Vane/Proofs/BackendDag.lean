module

public import Vane.Proofs.BackendDag.Core
public import Vane.Proofs.BackendDag.Conv
public import Vane.Proofs.BackendDag.Pool
public import Vane.Proofs.BackendDag.Reduce
public import Vane.Proofs.BackendDag.View
public import Vane.Proofs.BackendDag.Matmul
public import Vane.Proofs.BackendDag.Shared
public import Vane.Proofs.BackendDag.SingleOp
public import Vane.Proofs.BackendDag.Concat
public import Vane.Proofs.BackendDag.Sok
public import Vane.Proofs.BackendDag.DagCont
public import Vane.Proofs.BackendDag.InitState
public import Vane.Proofs.BackendDag.PackedInput
import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers

public section

/-!
# Verified Translation Validation soundness for multi-task PE + NE Act + NE View + NE MatMul DAG compilation

Final `init_dag_progState` / packed-output / `validateMultiDagHwx_sound` assembly; earlier helpers live in
`Vane.Proofs.BackendDag.Shared`, `.SingleOp`, `.Concat`, `.Sok`, `.DagCont`, `.InitState`, and `.PackedInput`,
re-exported here so downstream importers of `Vane.Proofs.BackendDag` need no changes.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

private theorem init_dag_progState_withStatic
    {info : HwxInfo} {out0 constSurf : ValidatedSurface} {inputs : Array DagAneInput}
    {inputsNormed : Bool} {rtLoc stLoc : LiveLocMap}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = physicalInputCount inputs)
    (hOutEq : info.surfaces.filter (·.direction == .output) = #[out0])
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (_hStArrE : (staticDagInputs inputs).isEmpty = false)
    (hInsLen : (info.surfaces.filter (·.direction == .input)).toList.length =
      (inputs.toList.filter (!·.isStatic)).length + 1)
    (hConstSurf : (info.surfaces.filter (·.direction == .input)).toList[(inputs.toList.filter (!·.isStatic)).length]? =
      some constSurf)
    (hConstSpan : constSurf.span.toNat =
      surfSpan (packedConstSurfDims (layoutStaticSlots (inputs.toList.filter (·.isStatic))).2))
    (hRtLoc : initRuntimeDagLoc inputsNormed
      ((info.surfaces.filter (·.direction == .input)).toList.take (inputs.toList.filter (!·.isStatic)).length)
      (inputs.toList.filter (!·.isStatic)) = .ok rtLoc)
    (hStLoc : initStaticDagLoc constSurf
      (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1
      (inputs.toList.filter (·.isStatic)) = .ok stLoc)
    (hNorm : inputsNormed = true →
      ∀ (i : Fin (runtimeDagInputs inputs).size), TensorNormed (runtimeDagInputs inputs)[i].dims (xs i)) :
    let rtSurfs := Array.ofFn fun i : Fin (runtimeDagInputs inputs).size =>
      surfaceOf (runtimeDagInputs inputs)[i].dims (xs i)
    let surfs := rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList)
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    surfs.size = (info.surfaces.filter (·.direction == .input)).size ∧
    ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true ∧
    LiveStateMatch out0
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
      (rtLoc ++ stLoc) st0 := by
  intro rtSurfs surfs st0
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hRtSz : (runtimeDagInputs inputs).size = (inputs.toList.filter (!·.isStatic)).length := by
    rw [← Array.length_toList, hRtList]
  have hInSurfsSz : (info.surfaces.filter (·.direction == .input)).size = (runtimeDagInputs inputs).size + 1 := by
    simpa only [Array.length_toList, hRtSz] using hInsLen
  have hSurfsSz : surfs.size = (info.surfaces.filter (·.direction == .input)).size := by
    rw [hInSurfsSz]; dsimp only [surfs, rtSurfs]
    simp only [Array.size_push, Array.size_ofFn]
  have hOutMatch : ∃ y, st0.outputs = #[(out0, y)] :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutEq, Array.map_singleton]⟩
  rcases initRuntimeDagLoc_props hRtLoc with ⟨hLenRt, hSpansRt, hLocRt⟩
  have hSurfsEq : surfs = rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList) := rfl
  let inSurfs := info.surfaces.filter (·.direction == .input)
  have hSurfsSz' : surfs.size = inSurfs.size := hSurfsSz
  have hTakeLen : (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).length =
      (runtimeDagInputs inputs).size := by
    have hL : inSurfs.toList.length = (runtimeDagInputs inputs).size + 1 := hInSurfsSz
    rw [List.length_take, hL, ← hRtSz]; omega
  have hConstAt : inSurfs[(runtimeDagInputs inputs).size]'(by omega) = constSurf :=
    array_getElem_of_toList_getElem? (by omega) (by simpa only [← hRtSz] using hConstSurf)
  have hRtSurfsSz : rtSurfs.size = (runtimeDagInputs inputs).size := Array.size_ofFn
  have hPushEnd : surfs[(runtimeDagInputs inputs).size]'(by rw [hSurfsSz', hInSurfsSz]; omega) =
      packStaticConstSurface (staticDagInputs inputs).toList :=
    array_eq_push_getElem_end hSurfsEq hRtSurfsSz.symm _
  have hAllSize : (inSurfs.zip surfs).all (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hIdxLt : idx < (runtimeDagInputs inputs).size + 1 := by
      rw [Array.size_zip, hSurfsSz', Nat.min_self, hInSurfsSz] at hidx; exact hidx
    simp only [Array.getElem_zip, beq_iff_eq]
    by_cases hLt : idx < (runtimeDagInputs inputs).size
    · have hSurfIdx : surfs[idx]'(by rw [hSurfsSz', hInSurfsSz]; omega) =
          surfaceOf (runtimeDagInputs inputs)[idx].dims (xs ⟨idx, hLt⟩) := by
        rw [array_eq_push_getElem_lt hSurfsEq (by rw [hRtSurfsSz]; exact hLt) _]
        exact Array.getElem_ofFn _
      rw [hSurfIdx, surfaceOf, Array.size_ofFn]
      have hZipLt : idx < ((inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (inputs.toList.filter (!·.isStatic))).length := by
        rw [List.length_zip, hTakeLen, ← hRtSz, Nat.min_self]; exact hLt
      have hMemPair : (inSurfs[idx]'(by omega), (runtimeDagInputs inputs)[idx]'hLt) ∈
          (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
            (inputs.toList.filter (!·.isStatic)) := by
        have hG := List.getElem_mem hZipLt
        simp only [List.getElem_zip, List.getElem_take, Array.getElem_toList] at hG
        simpa only [← hRtList, Array.getElem_toList] using hG
      rw [(hSpansRt _ _ hMemPair).1]
    · have hEq : idx = (runtimeDagInputs inputs).size := by omega
      subst hEq
      rw [hPushEnd, hConstAt, packStaticConstSurface_size, hStList, hConstSpan]
  refine ⟨hSurfsSz, hAllSize, hOutMatch, ?_⟩
  intro v reg d normed hm
  rcases List.mem_append.mp hm with hmRt | hmSt
  · obtain ⟨s, hsMem, rfl, rfl⟩ := hLocRt v reg d normed hmRt
    have hsMem' : (s, { id := v, dims := d }) ∈
        (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (List.ofFn fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) := by
      have hEqZ : (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (inputs.toList.filter (!·.isStatic)) =
        (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (List.ofFn fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) :=
        congrArg _ (hRtList.symm.trans (bd_array_toList_eq_ofFn (runtimeDagInputs inputs)))
      exact hEqZ ▸ hsMem
    obtain ⟨j, hd, hid, hSurfMem, _⟩ :=
      mem_zip_ofFn_find (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length)
        (fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) xs
        hTakeLen hsMem'
    obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
    have hPosJ : 0 < (runtimeDagInputs inputs)[j].dims.c ∧
        0 < (runtimeDagInputs inputs)[j].dims.h ∧
        0 < (runtimeDagInputs inputs)[j].dims.w :=
      hInPos _ (hInEq ▸ Array.getElem_mem_toList hjLt)
    have hValLu := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
    have hPairMem : (s, surfaceOf (runtimeDagInputs inputs)[j].dims (xs j)) ∈
        inSurfs.toList.zip surfs.toList := by
      have hSub : ∀ p ∈ (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip rtSurfs.toList,
          p ∈ inSurfs.toList.zip surfs.toList := by
        intro p hp
        obtain ⟨k, hkLt, hpEq⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_zip] at hkLt
        have hkRt : k < (runtimeDagInputs inputs).size := by
          have h2 : k < rtSurfs.toList.length := (Nat.lt_min.mp hkLt).2
          rwa [Array.length_toList, hRtSurfsSz] at h2
        have hkZip : k < (inSurfs.toList.zip surfs.toList).length := by
          rw [List.length_zip, Array.length_toList, Array.length_toList, hSurfsSz, Nat.min_self, hInSurfsSz]; omega
        rw [← hpEq]
        have hG := List.getElem_mem hkZip
        simp only [List.getElem_zip, List.getElem_take, Array.getElem_toList] at hG ⊢
        have hPush : surfs[k]'(by rw [hSurfsSz, hInSurfsSz]; omega) = rtSurfs[k]'(by rw [hRtSurfsSz]; exact hkRt) :=
          array_eq_push_getElem_lt hSurfsEq (by rw [hRtSurfsSz]; exact hkRt) _
        rw [hPush] at hG; exact hG
      exact hSub _ (by simpa only [rtSurfs, Array.toList_ofFn] using hSurfMem)
    have hReadBuf := readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hPairMem
    rw [← hd, ← hid]
    refine ⟨⟨hPosJ.1, hPosJ.2.1, hPosJ.2.2, inputSurfRegion_stridesOk s _⟩,
      xs j, hValLu,
      ⟨surfaceOf _ (xs j), hReadBuf, fun ch r col => surfaceOf_getD_inputPort _ (xs j) ch r col⟩,
      fun hc => hNorm hc j⟩
  · have hConstPairMem : (constSurf, packStaticConstSurface (staticDagInputs inputs).toList) ∈
        inSurfs.toList.zip surfs.toList := by
      have hIdxZ : (runtimeDagInputs inputs).size < (inSurfs.toList.zip surfs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList, hSurfsSz, Nat.min_self, hInSurfsSz]; omega
      have hG := List.getElem_mem hIdxZ
      simp only [List.getElem_zip, Array.getElem_toList, hConstAt, hPushEnd] at hG
      exact hG
    exact liveStateMatch_staticSlots xs hIdNd hInPos hConstSpan hStLoc
      (readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hConstPairMem) v reg d normed hmSt

private theorem init_dag_progState_packed
    {info : HwxInfo} {out0 packedSurf : ValidatedSurface} {inputs : Array DagAneInput}
    {nodes : List DagAneNode} {inputsNormed : Bool} {loc0 : LiveLocMap}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = physicalInputCount inputs)
    (hOutEq : info.surfaces.filter (·.direction == .output) = #[out0])
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (hPlanPacked : (packRuntimeInputPlan inputs.toList nodes).isPacked = true)
    (hPackedSurf : (info.surfaces.filter (·.direction == .input)).toList[(packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs.length]? =
      some packedSurf)
    (hPackedSpan : packedSurf.span.toNat = surfSpan (packRuntimeInputPlan inputs.toList nodes).packedSurfDims)
    (hDedLoc : ∃ dedLoc packLoc,
      initDedicatedRuntimeDagLoc inputsNormed (inputs.toList.filter (!·.isStatic)).toArray
        ((info.surfaces.filter (·.direction == .input)).toList.take (packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs.length)
        (packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs = .ok dedLoc ∧
      initPackedRuntimeDagLoc inputsNormed packedSurf (packRuntimeInputPlan inputs.toList nodes).packedSlots = .ok packLoc ∧
      (((staticDagInputs inputs).isEmpty = true ∧ loc0 = dedLoc ++ packLoc) ∨
       ((staticDagInputs inputs).isEmpty = false ∧
        ∃ constSurf stLoc,
          (info.surfaces.filter (·.direction == .input)).toList[(packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs.length + 1]? =
            some constSurf ∧
          constSurf.span.toNat =
            surfSpan (packedConstSurfDims (layoutStaticSlots (inputs.toList.filter (·.isStatic))).2) ∧
          initStaticDagLoc constSurf (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1
            (inputs.toList.filter (·.isStatic)) = .ok stLoc ∧
          loc0 = dedLoc ++ packLoc ++ stLoc)))
    (hNorm : inputsNormed = true →
      ∀ (i : Fin (runtimeDagInputs inputs).size), TensorNormed (runtimeDagInputs inputs)[i].dims (xs i)) :
    let rtSurfs := Array.ofFn fun i : Fin (runtimeDagInputs inputs).size =>
      surfaceOf (runtimeDagInputs inputs)[i].dims (xs i)
    let surfs := packPhysicalInputSurfaces (packRuntimeInputPlan inputs.toList nodes) (staticDagInputs inputs).toList rtSurfs
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    surfs.size = (info.surfaces.filter (·.direction == .input)).size ∧
    ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true ∧
    LiveStateMatch out0
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
      loc0 st0 := by
  intro rtSurfs surfs st0
  let plan := packRuntimeInputPlan inputs.toList nodes
  let inSurfs := info.surfaces.filter (·.direction == .input)
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hRtArrEq : (inputs.toList.filter (!·.isStatic)).toArray = runtimeDagInputs inputs := by
    rw [← hRtList, Array.toArray_toList]
  have hPhysCnt := (packRuntimeInputPlan_physCount inputs nodes).2 hPlanPacked
  have hInSurfsSz : inSurfs.size = plan.dedicatedRtIdxs.length + 1 + (if (staticDagInputs inputs).isEmpty then 0 else 1) := by
    simpa only [inSurfs, plan] using hInSz.trans hPhysCnt
  let dedSurfsArr : Array (Machine.Surface UInt16) :=
    (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
  let packedSurfVal : Machine.Surface UInt16 := packRuntimeInputSurface plan rtSurfs
  have hDedArrSz : dedSurfsArr.size = plan.dedicatedRtIdxs.length := by
    simp [dedSurfsArr]
  have hPackValSz : packedSurfVal.size = surfSpan plan.packedSurfDims / 2 := by
    unfold packedSurfVal packRuntimeInputSurface
    rw [blitSurfaceSlots_size, zeroSurface, Array.size_replicate]
  have hStEmptyList : (staticDagInputs inputs).toList.isEmpty = (staticDagInputs inputs).isEmpty :=
    array_toList_isEmpty (staticDagInputs inputs)
  have hSurfsDef : surfs =
      if (staticDagInputs inputs).isEmpty then dedSurfsArr.push packedSurfVal
      else (dedSurfsArr.push packedSurfVal).push (packStaticConstSurface (staticDagInputs inputs).toList) := by
    dsimp only [surfs]
    unfold packPhysicalInputSurfaces
    simp only [hPlanPacked, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStEmptyList]
    rfl
  have hSurfsSz : surfs.size = inSurfs.size := by
    rw [hSurfsDef, hInSurfsSz]
    cases (staticDagInputs inputs).isEmpty <;> simp [hDedArrSz]
  have hDedLtIn : plan.dedicatedRtIdxs.length < inSurfs.size := by
    rw [hInSurfsSz]; cases (staticDagInputs inputs).isEmpty <;> simp <;> omega
  have hTakeLen : (inSurfs.toList.take plan.dedicatedRtIdxs.length).length = plan.dedicatedRtIdxs.length := by
    rw [List.length_take, Array.length_toList]; omega
  have hArrGetEq : ∀ {α : Type} {a b : Array α} (h : a = b) {k : Nat} (ha : k < a.size) (hb : k < b.size),
      a[k]'ha = b[k]'hb := by intro _ _ _ h _ _ _; subst h; rfl
  have hOutMatch : ∃ y, st0.outputs = #[(out0, y)] :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutEq, Array.map_singleton]⟩
  rcases hDedLoc with ⟨dedLoc, packLoc, hDedOk, hPackOk, hStBranch⟩
  rw [hRtArrEq] at hDedOk
  rcases initDedicatedRuntimeDagLoc_props hDedOk with ⟨hDedLen, hDedSpans, hDedMem⟩
  have hPackMem := initPackedRuntimeDagLoc_props hPackOk
  have hPackedAt : inSurfs[plan.dedicatedRtIdxs.length]'hDedLtIn = packedSurf :=
    array_getElem_of_toList_getElem? hDedLtIn hPackedSurf
  have hDedAt : ∀ (k : Nat) (hk : k < plan.dedicatedRtIdxs.length),
      surfs[k]'(by omega) = rtSurfs.getD plan.dedicatedRtIdxs[k] #[] := by
    intro k hk
    have h1 : (dedSurfsArr.push packedSurfVal)[k]'(by simp [hDedArrSz]; omega) =
        rtSurfs.getD plan.dedicatedRtIdxs[k] #[] := by
      rw [Array.getElem_push_lt (by rw [hDedArrSz]; exact hk)]
      simp only [dedSurfsArr, List.getElem_toArray, List.getElem_map]
    cases hStE : (staticDagInputs inputs).isEmpty with
    | true =>
      have hDef' : surfs = dedSurfsArr.push packedSurfVal := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz]; omega)]
      exact h1
    | false =>
      have hDef' : surfs = (dedSurfsArr.push packedSurfVal).push (packStaticConstSurface (staticDagInputs inputs).toList) := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz]; omega)]
      rw [Array.getElem_push_lt (by simp [hDedArrSz]; omega)]
      exact h1
  have hPackedSurfAt : surfs[plan.dedicatedRtIdxs.length]'(by omega) = packedSurfVal := by
    have h1 : (dedSurfsArr.push packedSurfVal)[plan.dedicatedRtIdxs.length]'(by simp [hDedArrSz]) =
        packedSurfVal := by
      simpa [hDedArrSz] using Array.getElem_push_eq (xs := dedSurfsArr) (x := packedSurfVal)
    cases hStE : (staticDagInputs inputs).isEmpty with
    | true =>
      have hDef' : surfs = dedSurfsArr.push packedSurfVal := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz])]
      exact h1
    | false =>
      have hDef' : surfs = (dedSurfsArr.push packedSurfVal).push (packStaticConstSurface (staticDagInputs inputs).toList) := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz]; omega)]
      rw [Array.getElem_push_lt (by simp [hDedArrSz])]
      exact h1
  have hAllSize : (inSurfs.zip surfs).all (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hIdxLt : idx < inSurfs.size := by rw [Array.size_zip, hSurfsSz, Nat.min_self] at hidx; exact hidx
    simp only [Array.getElem_zip, beq_iff_eq]
    by_cases hK : idx < plan.dedicatedRtIdxs.length
    · obtain ⟨hrt, hSpK⟩ := hDedSpans idx hK
      have hTakeAt : (inSurfs.toList.take plan.dedicatedRtIdxs.length)[idx]'(hDedLen.symm ▸ hK) = inSurfs[idx]'hIdxLt := by
        simp [List.getElem_take]
      rw [hTakeAt] at hSpK
      rw [hDedAt idx hK, Array.getD_eq_getD_getElem?]
      have hRtLt : plan.dedicatedRtIdxs[idx] < rtSurfs.size := by rw [Array.size_ofFn]; exact hrt
      rw [Array.getElem?_eq_getElem hRtLt, Option.getD_some]
      simp only [rtSurfs, Array.getElem_ofFn, surfaceOf, Array.size_ofFn, hSpK]
      rfl
    · by_cases hEqP : idx = plan.dedicatedRtIdxs.length
      · subst hEqP
        rw [hPackedSurfAt, hPackedAt, hPackValSz, hPackedSpan]
      · rcases hStBranch with ⟨hStE, _⟩ | ⟨hStNE, constSurf, stLoc, hConstAt?, hConstSpan, _, _⟩
        · rw [hStE] at hInSurfsSz; simp at hInSurfsSz; omega
        · rw [hStNE] at hInSurfsSz; simp at hInSurfsSz
          have hIdxC : idx = plan.dedicatedRtIdxs.length + 1 := by omega
          subst hIdxC
          have hSurfConst : surfs[plan.dedicatedRtIdxs.length + 1]'(by omega) =
              packStaticConstSurface (staticDagInputs inputs).toList :=
            array_eq_push_getElem_end (by rw [hSurfsDef, hStNE]; rfl) (by simp [hDedArrSz]) _
          rw [hSurfConst, array_getElem_of_toList_getElem? hIdxLt hConstAt?,
            packStaticConstSurface_size, hStList, hConstSpan]
  refine ⟨hSurfsSz, hAllSize, hOutMatch, ?_⟩
  have hZipMemAt : ∀ (idx : Nat) (hIdx : idx < inSurfs.size),
      (inSurfs[idx]'hIdx, surfs[idx]'(hSurfsSz.symm ▸ hIdx)) ∈ inSurfs.toList.zip surfs.toList := fun idx hIdx => by
    have hZ : idx < (inSurfs.toList.zip surfs.toList).length := by
      rw [List.length_zip, Array.length_toList, Array.length_toList, hSurfsSz, Nat.min_self]; exact hIdx
    simpa only [List.getElem_zip, Array.getElem_toList] using List.getElem_mem hZ
  have hDedCase : ∀ v reg d normed, (v, reg, d, normed) ∈ dedLoc →
      RegionValid reg d ∧ ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal))) v = some ⟨d, t⟩ ∧
        RegionMatches st0 reg d t ∧ (normed = true → TensorNormed d t) := by
    intro v reg d normed hm
    obtain ⟨k, hk, hrt, hid, hd, hreg, hnorm⟩ := hDedMem v reg d normed hm
    let j : Fin (runtimeDagInputs inputs).size := ⟨plan.dedicatedRtIdxs[k], hrt⟩
    obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
    have hPosJ : 0 < (runtimeDagInputs inputs)[j].dims.c ∧
        0 < (runtimeDagInputs inputs)[j].dims.h ∧
        0 < (runtimeDagInputs inputs)[j].dims.w :=
      hInPos _ (hInEq ▸ Array.getElem_mem_toList hjLt)
    have hValLu := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
    have hKLtIn : k < inSurfs.size := Nat.lt_trans hk hDedLtIn
    have hTakeK : (inSurfs.toList.take plan.dedicatedRtIdxs.length)[k]'(hDedLen.symm ▸ hk) = inSurfs[k]'hKLtIn := by
      simp [List.getElem_take]
    have hSurfK : surfs[k]'(by omega) = surfaceOf (runtimeDagInputs inputs)[j].dims (xs j) := by
      rw [hDedAt k hk, Array.getD_eq_getD_getElem?]
      have hRtLt : plan.dedicatedRtIdxs[k] < rtSurfs.size := by rw [Array.size_ofFn]; exact hrt
      rw [Array.getElem?_eq_getElem hRtLt, Option.getD_some]
      exact Array.getElem_ofFn _
    have hPairMem : (inSurfs[k]'hKLtIn, surfaceOf (runtimeDagInputs inputs)[j].dims (xs j)) ∈
        inSurfs.toList.zip surfs.toList := by
      rw [← hSurfK]; exact hZipMemAt k hKLtIn
    subst hid; subst hd; rw [hreg, hTakeK, hnorm]
    refine ⟨⟨hPosJ.1, hPosJ.2.1, hPosJ.2.2, inputSurfRegion_stridesOk _ _⟩,
      xs j, hValLu, ⟨surfaceOf _ (xs j), readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hPairMem,
        fun ch r col => surfaceOf_getD_inputPort _ (xs j) ch r col⟩,
      fun hc => hNorm hc j⟩
  have hPackCase : ∀ v reg d normed, (v, reg, d, normed) ∈ packLoc →
      RegionValid reg d ∧ ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal))) v = some ⟨d, t⟩ ∧
        RegionMatches st0 reg d t ∧ (normed = true → TensorNormed d t) := by
    intro v reg d normed hm
    obtain ⟨sl, hslMem, hid, hd, hOff64, hBound, hreg, hnorm⟩ := hPackMem v reg d normed hm
    obtain ⟨hrtList, hRtGet⟩ := packRuntimeInputPlan_slot_rtIdx hslMem
    have hrt : sl.rtIdx < (runtimeDagInputs inputs).size := by
      rw [← Array.length_toList, hRtList]; exact hrtList
    let j : Fin (runtimeDagInputs inputs).size := ⟨sl.rtIdx, hrt⟩
    have hSlInpEq : (runtimeDagInputs inputs)[j] = sl.inp := by
      have : (runtimeDagInputs inputs)[j] = (runtimeDagInputs inputs).toList[sl.rtIdx]'hrt := rfl
      rw [this]; simpa only [hRtList] using hRtGet
    have hDimEq : (runtimeDagInputs inputs)[j].dims = sl.inp.dims := congrArg DagAneInput.dims hSlInpEq
    have hIdEq : (runtimeDagInputs inputs)[j].id = sl.inp.id := congrArg DagAneInput.id hSlInpEq
    obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
    have hPosJ : 0 < sl.inp.dims.c ∧ 0 < sl.inp.dims.h ∧ 0 < sl.inp.dims.w :=
      hInPos _ (hSlInpEq ▸ hInEq ▸ Array.getElem_mem_toList hjLt)
    have hValLu : lookupDagVal (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
        sl.inp.id = some ⟨sl.inp.dims, hDimEq ▸ xs j⟩ := by
      have hL := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
      rw [hIdEq] at hL
      have hSig : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
          (⟨d1, t⟩ : DagVal) = ⟨d2, hd ▸ t⟩ := fun hd _ => by subst hd; rfl
      rw [hSig hDimEq (xs j)] at hL; exact hL
    have hPairMem : (packedSurf, packedSurfVal) ∈ inSurfs.toList.zip surfs.toList := by
      rw [← hPackedAt, ← hPackedSurfAt]; exact hZipMemAt plan.dedicatedRtIdxs.length hDedLtIn
    have hReadBuf := readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hPairMem
    have hRtSurfAt : rtSurfs.getD sl.rtIdx #[] = surfaceOf sl.inp.dims (hDimEq ▸ xs j) := by
      rw [Array.getD_eq_getD_getElem?]
      have hRtLt : sl.rtIdx < rtSurfs.size := by rw [Array.size_ofFn]; exact hrt
      rw [Array.getElem?_eq_getElem hRtLt, Option.getD_some]
      simp only [rtSurfs, Array.getElem_ofFn]
      have hSurfEqCast : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
          surfaceOf d1 t = surfaceOf d2 (hd ▸ t) := fun hd _ => by subst hd; rfl
      exact hSurfEqCast hDimEq (xs j)
    have hNormCast : inputsNormed = true → TensorNormed sl.inp.dims (hDimEq ▸ xs j) := fun hc => by
      have hN := hNorm hc j
      have hCast : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
          TensorNormed d1 t → TensorNormed d2 (hd ▸ t) := fun hd _ h => by subst hd; exact h
      exact hCast hDimEq (xs j) hN
    subst hid; subst hd; rw [hreg, hnorm]
    refine ⟨regionValid_canonChw hPosJ hOff64, hDimEq ▸ xs j, hValLu,
      ⟨packedSurfVal, hReadBuf, fun ch r col => ?_⟩, hNormCast⟩
    exact packRuntimeInputSurface_getD_slot hslMem hOff64 (hPackedSpan ▸ hBound) hRtSurfAt ch r col
  rcases hStBranch with ⟨_, rfl⟩ | ⟨hStNE, constSurf, stLoc, hConstAt?, hConstSpan, hStLoc, rfl⟩
  · intro v reg d normed hm
    rcases List.mem_append.mp hm with hmD | hmP
    · exact hDedCase v reg d normed hmD
    · exact hPackCase v reg d normed hmP
  · have hConstPairMem : (constSurf, packStaticConstSurface (staticDagInputs inputs).toList) ∈
        inSurfs.toList.zip surfs.toList := by
      have hInC : plan.dedicatedRtIdxs.length + 1 < inSurfs.size := by rw [hInSurfsSz, hStNE]; simp
      have hConstAt := array_getElem_of_toList_getElem? hInC hConstAt?
      have hSurfConst : surfs[plan.dedicatedRtIdxs.length + 1]'(hSurfsSz.symm ▸ hInC) =
          packStaticConstSurface (staticDagInputs inputs).toList :=
        array_eq_push_getElem_end (by rw [hSurfsDef, hStNE]; rfl) (by simp [hDedArrSz]) _
      rw [← hConstAt, ← hSurfConst]
      exact hZipMemAt (plan.dedicatedRtIdxs.length + 1) hInC
    intro v reg d normed hm
    rcases List.mem_append.mp hm with hmDP | hmSt
    · rcases List.mem_append.mp hmDP with hmD | hmP
      · exact hDedCase v reg d normed hmD
      · exact hPackCase v reg d normed hmP
    · exact liveStateMatch_staticSlots xs hIdNd hInPos hConstSpan hStLoc
        (readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hConstPairMem) v reg d normed hmSt

theorem initDagLoc_inputSurf {inputsNormed : Bool}
    {ins : List ValidatedSurface} {inps : List DagAneInput} {nodes : List DagAneNode}
    {loc : LiveLocMap} (h : initDagLoc inputsNormed ins inps nodes = .ok loc) :
    ∀ v reg d n, (v, reg, d, n) ∈ loc → ∃ addr span, reg.target = .inputSurf addr span := by
  unfold initDagLoc at h
  refine eguard h fun _ h1 => ?_
  cases hP : (packRuntimeInputPlan inps nodes).isPacked with
  | false =>
    simp only [hP, Bool.not_false, ↓reduceIte] at h1
    cases hSt : (inps.filter (·.isStatic)).isEmpty with
    | true =>
      simp only [hSt, ↓reduceIte] at h1
      intro v reg d n hm
      obtain ⟨s, _, rfl, _⟩ := (initRuntimeDagLoc_props h1).2.2 v reg d n hm
      exact ⟨s.sect.addr, s.span.toNat, rfl⟩
    | false =>
      simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h1
      refine eguardBeq h1 fun _ h2 => ereqSome h2 fun constSurf _ h3 =>
        eguardBeq h3 fun _ h4 => bd_ebind2 h4 fun rtLoc stLoc hRt hStL hPure => ?_
      cases hPure
      intro v reg d n hm
      rcases List.mem_append.mp hm with hmR | hmS
      · obtain ⟨s, _, rfl, _⟩ := (initRuntimeDagLoc_props hRt).2.2 v reg d n hmR
        exact ⟨s.sect.addr, s.span.toNat, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := initStaticDagLoc_props hStL v reg d n hmS
        exact ⟨constSurf.sect.addr, constSurf.span.toNat, rfl⟩
  | true =>
    simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    refine eguardBeq h1 fun _ h2 => ereqSome h2 fun packedSurf _ h3 =>
      eguardBeq h3 fun _ h4 => bd_ebind2 h4 fun dedLoc packLoc hDed hPack h5 => ?_
    cases hSt : (inps.filter (·.isStatic)).isEmpty with
    | true =>
      simp only [hSt, ↓reduceIte] at h5; cases h5
      intro v reg d n hm
      rcases List.mem_append.mp hm with hmD | hmP
      · obtain ⟨_, _, hProp⟩ := initDedicatedRuntimeDagLoc_props hDed
        obtain ⟨_, _, _, _, _, rfl, _⟩ := hProp v reg d n hmD
        exact ⟨_, _, rfl⟩
      · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := initPackedRuntimeDagLoc_props hPack v reg d n hmP
        exact ⟨packedSurf.sect.addr, packedSurf.span.toNat, rfl⟩
    | false =>
      simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h5
      refine ereqSome h5 fun constSurf _ h6 => eguardBeq h6 fun _ h7 => bd_ebind h7 fun stLoc hStL hPure => ?_
      cases hPure
      intro v reg d n hm
      rcases List.mem_append.mp hm with hmDP | hmS
      · rcases List.mem_append.mp hmDP with hmD | hmP
        · obtain ⟨_, _, hProp⟩ := initDedicatedRuntimeDagLoc_props hDed
          obtain ⟨_, _, _, _, _, rfl, _⟩ := hProp v reg d n hmD
          exact ⟨_, _, rfl⟩
        · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := initPackedRuntimeDagLoc_props hPack v reg d n hmP
          exact ⟨packedSurf.sect.addr, packedSurf.span.toNat, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := initStaticDagLoc_props hStL v reg d n hmS
        exact ⟨constSurf.sect.addr, constSurf.span.toNat, rfl⟩

theorem init_dag_progState
    {info : HwxInfo} {out0 : ValidatedSurface} {inputs : Array DagAneInput}
    {nodes : List DagAneNode} {inputsNormed : Bool} {loc0 : LiveLocMap}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = physicalInputCount inputs)
    (hOutEq : info.surfaces.filter (·.direction == .output) = #[out0])
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hLoc0 : initDagLoc inputsNormed (info.surfaces.filter (·.direction == .input)).toList inputs.toList nodes = .ok loc0)
    (hNorm : inputsNormed = true →
      ∀ (i : Fin (runtimeDagInputs inputs).size), TensorNormed (runtimeDagInputs inputs)[i].dims (xs i)) :
    let rtSurfs := Array.ofFn fun i : Fin (runtimeDagInputs inputs).size =>
      surfaceOf (runtimeDagInputs inputs)[i].dims (xs i)
    let surfs := packPhysicalInputSurfaces (packRuntimeInputPlan inputs.toList nodes) (staticDagInputs inputs).toList rtSurfs
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    surfs.size = (info.surfaces.filter (·.direction == .input)).size ∧
    ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true ∧
    LiveStateMatch out0
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
      loc0 st0 := by
  intro rtSurfs surfs st0
  unfold initDagLoc at hLoc0
  refine eguard hLoc0 fun hOrd h1 => ?_; clear hLoc0
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa only [Array.toList_map] using of_decide_eq_true hInNdB
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hStEmptyEq : (inputs.toList.filter (·.isStatic)).isEmpty = (staticDagInputs inputs).isEmpty :=
    hStList ▸ array_toList_isEmpty (staticDagInputs inputs)
  cases hPacked : (packRuntimeInputPlan inputs.toList nodes).isPacked with
  | false =>
    simp only [hPacked, Bool.not_false, ↓reduceIte] at h1
    have hPhysCnt := (packRuntimeInputPlan_physCount inputs nodes).1 hPacked
    have hSurfsUnpack : surfs =
        if (staticDagInputs inputs).isEmpty then rtSurfs
        else rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList) := by
      dsimp only [surfs]
      unfold packPhysicalInputSurfaces
      simp only [hPacked, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hStList, hStEmptyEq]
    have hSurfsSz : surfs.size = (info.surfaces.filter (·.direction == .input)).size := by
      rw [hSurfsUnpack, hInSz, hPhysCnt]; dsimp only [rtSurfs]
      cases (staticDagInputs inputs).isEmpty <;> simp [Array.size_ofFn]
    have hOutMatch : ∃ y, st0.outputs = #[(out0, y)] :=
      ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutEq, Array.map_singleton]⟩
    cases hStE : (inputs.toList.filter (·.isStatic)).isEmpty with
    | true =>
      have hStArrE : (staticDagInputs inputs).isEmpty = true := hStEmptyEq ▸ hStE
      simp only [hStE, ↓reduceIte] at h1
      rcases initRuntimeDagLoc_props h1 with ⟨hLenRt, hSpansRt, hLocRt⟩
      have hSurfsEq : surfs = rtSurfs := by rw [hSurfsUnpack, hStArrE]; rfl
      have hRtSzEq : (info.surfaces.filter (·.direction == .input)).size = (runtimeDagInputs inputs).size := by
        rw [hInSz, hPhysCnt, hStArrE]; simp
      have hAllSize : ((info.surfaces.filter (·.direction == .input)).zip surfs).all
          (fun p => p.2.size == p.1.span.toNat / 2) = true := by
        rw [hSurfsEq]
        exact all_inputSurf_size_eq hRtSzEq (fun s inp hm => (hSpansRt s inp (hRtList ▸ hm)).1)
      refine ⟨hSurfsSz, hAllSize, hOutMatch, ?_⟩
      intro v reg d normed hm
      obtain ⟨s, hsMem, rfl, rfl⟩ := hLocRt v reg d normed hm
      rw [← hRtList, bd_array_toList_eq_ofFn (runtimeDagInputs inputs)] at hsMem
      obtain ⟨j, hd, hid, hSurfMem, _⟩ :=
        mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
          (fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) xs
          (by rw [Array.length_toList]; exact hRtSzEq) hsMem
      obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
      have hPosJ : 0 < (runtimeDagInputs inputs)[j].dims.c ∧
          0 < (runtimeDagInputs inputs)[j].dims.h ∧
          0 < (runtimeDagInputs inputs)[j].dims.w :=
        hInPos _ (hInEq ▸ Array.getElem_mem_toList hjLt)
      have hValLu := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
      have hReadBuf : ProgState.readBuf st0 (.inputSurf s.sect.addr s.span.toNat) =
          .ok (surfaceOf (runtimeDagInputs inputs)[j].dims (xs j)) :=
        readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList (by simpa only [hSurfsEq, rtSurfs, Array.toList_ofFn] using hSurfMem)
      subst hd; subst hid
      refine ⟨⟨hPosJ.1, hPosJ.2.1, hPosJ.2.2, inputSurfRegion_stridesOk s _⟩,
        xs j, hValLu,
        ⟨surfaceOf _ (xs j), hReadBuf, fun ch r col => surfaceOf_getD_inputPort _ (xs j) ch r col⟩,
        fun hc => hNorm hc j⟩
    | false =>
      have hStArrE : (staticDagInputs inputs).isEmpty = false := hStEmptyEq ▸ hStE
      simp only [hStE, Bool.false_eq_true, ↓reduceIte] at h1
      refine eguardBeq h1 fun hInsLen h2 => ereqSome h2 fun constSurf hConstSurf h3 =>
        eguardBeq h3 fun hConstSpan h4 => bd_ebind2 h4 fun rtLoc stLoc hRtLoc hStLoc hPure => ?_
      cases hPure
      have hRes := init_dag_progState_withStatic xs hInSz hOutEq hInNdList hIdNd hInPos hOrd hStArrE
        hInsLen hConstSurf hConstSpan hRtLoc hStLoc hNorm
      have hSurfsEq : surfs = rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList) := by
        rw [hSurfsUnpack, hStArrE]; rfl
      simpa only [surfs, st0, hSurfsEq] using hRes
  | true =>
    simp only [hPacked, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    refine eguardBeq h1 fun _ h2 => ereqSome h2 fun packedSurf hPackedSurf h3 =>
      eguardBeq h3 fun hPackedSpan h4 => bd_ebind2 h4 fun dedLoc packLoc hDedLoc hPackLoc h5 => ?_
    cases hStE : (inputs.toList.filter (·.isStatic)).isEmpty with
    | true =>
      have hStArrE : (staticDagInputs inputs).isEmpty = true := hStEmptyEq ▸ hStE
      simp only [hStE, ↓reduceIte] at h5
      cases h5
      exact init_dag_progState_packed xs hInSz hOutEq hInNdList hIdNd hInPos hOrd hPacked
        hPackedSurf hPackedSpan ⟨dedLoc, packLoc, hDedLoc, hPackLoc, Or.inl ⟨hStArrE, rfl⟩⟩ hNorm
    | false =>
      have hStArrE : (staticDagInputs inputs).isEmpty = false := hStEmptyEq ▸ hStE
      simp only [hStE, Bool.false_eq_true, ↓reduceIte] at h5
      refine ereqSome h5 fun constSurf hConstSurf h6 =>
        eguardBeq h6 fun hConstSpan h7 => bd_ebind h7 fun stLoc hStLoc hPure => ?_
      cases hPure
      exact init_dag_progState_packed xs hInSz hOutEq hInNdList hIdNd hInPos hOrd hPacked
        hPackedSurf hPackedSpan
        ⟨dedLoc, packLoc, hDedLoc, hPackLoc, Or.inr ⟨hStArrE, constSurf, stLoc, hConstSurf, hConstSpan, hStLoc, rfl⟩⟩
        hNorm

theorem runProgram_of_tasks
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {tasks : Array DecodedTask}
    {surfs : Array (Surface UInt16)} {out0 : ValidatedSurface} {stFinal : ProgState} {y : Surface UInt16}
    (hSlice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDecode : decodeTaskStream info.target text = .ok tasks)
    (hTGe : 1 ≤ tasks.size)
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hOutNdB : decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true)
    (hInSurfSz : surfs.size = (info.surfaces.filter (·.direction == .input)).size)
    (hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hRunTasks : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal)
    (hyEq : stFinal.outputs = #[(out0, y)]) :
    Machine.runProgram hwx info surfs = .ok #[y] := by
  unfold Machine.runProgram; dsimp only
  apply except_bind_eq_ok hSlice; apply except_bind_eq_ok hDecode
  simp only [Nat.not_lt.mpr hTGe, ↓reduceIte]
  apply except_not_eq_ok hInNdB; apply except_not_eq_ok hOutNdB
  apply except_bne_eq_ok hInSurfSz; apply except_not_eq_ok hAllSurfSize
  apply except_bind_eq_ok hRunTasks
  simp only [hyEq, Array.map_singleton, pure, Except.pure]

-- ============================================================================
-- 4b. Multi-Output Packed Surface Soundness (`validatePackedOutputs_sound`, `validateMultiDagHwx_sound`)
-- ============================================================================

theorem surfSpan_dvd_64 (d : TensorDims) : surfSpan d % 64 = 0 :=
  mul_mod_zero_of_right (surfPlane_dvd_64 d)

theorem packedOutOffset_dvd_64 (outs : Array DagAneOutput) (oi : Nat) :
    packedOutOffset outs oi % 64 = 0 := by
  have hGo : ∀ (rem j acc : Nat), rem = min oi outs.size - j → acc % 64 = 0 →
      packedOutOffset.go outs oi j acc % 64 = 0 := by
    intro rem; induction rem with
    | zero =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      simp only [Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hrem.symm), ↓reduceDIte]; exact hacc
    | succ r ih =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      have hj : j < min oi outs.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hj, ↓reduceDIte]
      have hrem' : r = min oi outs.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      exact ih (j + 1) (acc + surfSpan outs[j].dims) hrem'
        (add_mod_zero_of_both hacc (surfSpan_dvd_64 outs[j].dims))
  exact hGo (min oi outs.size) 0 0 (Nat.sub_zero _).symm rfl

theorem packedOutOffset_zero (outs : Array DagAneOutput) :
    packedOutOffset outs 0 = 0 := by
  unfold packedOutOffset packedOutOffset.go
  simp only [Nat.zero_min, Nat.not_lt_zero, ↓reduceDIte]

theorem elemAt_zero_eq_elem (d : TensorDims) (y : Surface UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elemAt d 0 y ch r col = elem d y ch r col := by
  unfold elemAt elem; rw [Nat.zero_add]

/-- Every already-packed logical output `j < oi` lives at `outputSurfRegionAt out0 d slotOff`
    in `st` and is recorded in `packedSlots`. -/
def PackedSlotsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnv : DagEnv) (st : ProgState) (oi : Nat)
    (packedSlots : List (MemRegion × TensorDims)) : Prop :=
  ∀ j (hj : j < oi) (hjSz : j < allOuts.size),
    let spec := allOuts[j]
    let expReg := outputSurfRegionAt out0 spec.dims (packedOutOffset allOuts j)
    (expReg, spec.dims) ∈ packedSlots ∧
    RegionValid expReg spec.dims ∧
    ∃ t : Tensor UInt16 spec.dims,
      lookupDagVal vEnv spec.id = some ⟨spec.dims, t⟩ ∧
      RegionMatches st expReg spec.dims t

/-- Soundness of trailing packed multi-output stores (`validatePackedOutputs`). -/
theorem validatePackedOutputs_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {allOuts : Array DagAneOutput} {vEnv : DagEnv} :
    ∀ {oi taskId : Nat} {remOuts : List DagAneOutput} {tasks : List DecodedTask}
      {loc : LiveLocMap} {packedSlots : List (MemRegion × TensorDims)} {st : ProgState}
      (_hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k] = allOuts[oi + k]'(by omega)) →
      LiveStateMatch out0 vEnv loc st →
      PackedSlotsMatch out0 allOuts vEnv st oi packedSlots →
      validatePackedOutputs info out0 allOuts oi remOuts taskId tasks loc packedSlots = .ok () →
      ∃ stFinal y,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        stFinal.outputs = #[(out0, y)] ∧
        ∀ (idx : Fin allOuts.size),
          ∃ t : Tensor UInt16 allOuts[idx].dims,
            lookupDagVal vEnv allOuts[idx].id = some ⟨allOuts[idx].dims, t⟩ ∧
            RegionMatches stFinal
              (outputSurfRegionAt out0 allOuts[idx].dims (packedOutOffset allOuts idx.val))
              allOuts[idx].dims t := by
  intro oi taskId remOuts
  induction remOuts generalizing oi taskId with
  | nil =>
    intro tasks loc packedSlots st hLen _ hInv hPacked hVal
    unfold validatePackedOutputs at hVal
    have hEmpty := guardOk_ok_dag hVal
    cases tasks with
    | cons _ _ => cases hEmpty
    | nil =>
      rcases hInv.1 with ⟨y, hy⟩
      have hOiEq : oi = allOuts.size := Nat.add_zero oi ▸ hLen
      exact ⟨st, y, rfl, hy, fun idx => by
        rcases hPacked idx.val (hOiEq ▸ idx.isLt) idx.isLt with ⟨_, _, t, hLu, hM⟩
        exact ⟨t, hLu, hM⟩⟩
  | cons outSpec restOuts ih =>
    intro tasks loc packedSlots st hLen hIdxEq hInv hPacked hVal
    unfold validatePackedOutputs at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun curReg _ _ hCurV tOut htOutLu hCurM hCurN hV2 => ?_
    clear hVal
    have hLenRest : oi + 1 + restOuts.length = allOuts.size := add_len_cons oi outSpec restOuts ▸ hLen
    have hOiLt : oi < allOuts.size := hLenRest ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self oi) (Nat.le_add_right _ _)
    have hSpecEq : outSpec = allOuts[oi] := by
      have h := hIdxEq 0 (Nat.zero_lt_succ _); simp only [Nat.add_zero] at h; exact h
    let slotOff := packedOutOffset allOuts oi
    let expReg := outputSurfRegionAt out0 outSpec.dims slotOff
    have hExpV : RegionValid expReg outSpec.dims :=
      regionValid_canonChw ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (packedOutOffset_dvd_64 allOuts oi)
    have hIdxRest : ∀ k (hk : k < restOuts.length),
        restOuts[k] = allOuts[oi + 1 + k]'(add_lt_of_lt_bound hk (Nat.le_of_eq hLenRest)) := fun k hk => by
      have h := hIdxEq (k + 1) (Nat.succ_lt_succ hk)
      simp only [add_succ_comm oi k] at h; exact h
    let loc' := if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id
    have hLoc'Sub : ∀ e ∈ loc', e ∈ loc := fun e he => by
      dsimp only [loc'] at he
      cases hAny : restOuts.any (·.id == outSpec.id) with
      | true => rw [hAny] at he; exact he
      | false => simp only [hAny, Bool.false_eq_true, ↓reduceIte] at he; exact (List.mem_filter.mp he).1
    by_cases hDirect : memRegionEquiv outSpec.dims curReg expReg = true
    · simp only [expReg, slotOff] at hDirect; simp only [hDirect, ↓reduceIte] at hV2
      refine bd_ebind hV2 fun _ _ hRestVal => ?_; clear hV2
      have hInv' : LiveStateMatch out0 vEnv loc' st := ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (hLoc'Sub _ hm)⟩
      have hPacked' : PackedSlotsMatch out0 allOuts vEnv st (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
        intro j hj hjSz
        by_cases hjeq : j = oi
        · subst hjeq; rw [← hSpecEq]
          exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
            memRegionEquiv_regionMatches (memRegionEquiv_symm hDirect) hCurM⟩
        · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq) hjSz
          exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu, hM⟩
      exact ih hLenRest hIdxRest hInv' hPacked' hRestVal
    · simp only [expReg, slotOff] at hDirect; simp only [hDirect, Bool.false_eq_true, ↓reduceIte] at hV2
      refine eguard hV2 fun hNormOk hV3 => ?_; clear hV2
      cases tasks with
      | nil => cases hV3
      | cons task restTasks =>
        refine ebindPair hV3 fun dst stages hViewCopy hV4 =>
          eguard hV4 fun hDstEq hV5 => ebindDisj hV5 fun hDisjAll hStageAll hRestVal => ?_
        clear hV3 hV4 hV5
        obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, _, hFrame1⟩ :=
          validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
            ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (hCurN hNormOk) hInv.1 hCurM hViewCopy
        let packedLoc : LiveLocMap := packedSlots.map fun (r, pd) => (0, r, pd, true)
        have hInv1 : LiveStateMatch out0 vEnv loc' st1 :=
          ⟨hOuts1, fun v r d n hm =>
            let hmLoc := hLoc'Sub _ hm
            elimLive hInv hmLoc fun hrv tv htvLu hrm hrn =>
              ⟨hrv, tv, htvLu,
                hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n (List.mem_append_right _ hmLoc))
                  (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩⟩
        have hPacked1 : PackedSlotsMatch out0 allOuts vEnv st1 (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
          intro j hj hjSz
          by_cases hjeq : j = oi
          · subst hjeq; rw [← hSpecEq]
            exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
              memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1⟩
          · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq) hjSz
            have hInAll : (0, outputSurfRegionAt out0 allOuts[j].dims (packedOutOffset allOuts j),
                allOuts[j].dims, true) ∈ packedLoc ++ loc :=
              List.mem_append_left loc (List.mem_map.mpr ⟨_, hMem, rfl⟩)
            exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu,
              hFrame1 _ _ tj hV hM (checkDisjointAll_elim hDisjAll _ _ _ _ hInAll)
                (fun hL2 => by cases hL2)⟩
        obtain ⟨stFinal, y, hRunRest, hyEq, hOutAll⟩ :=
          ih hLenRest hIdxRest hInv1 hPacked1 hRestVal
        exact ⟨stFinal, y, by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest, hyEq, hOutAll⟩

/-- Soundness of leading `unpack_in` `dmaView` identity copy tasks (`validateUnpackInputs`). -/
theorem validateUnpackInputs_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {vEnv : DagEnv} :
    ∀ {unpackedIds : List ValueId} {tid : Nat} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState}
      {endTid : Nat} {remTasks : List DecodedTask} {locOut : LiveLocMap},
      LiveStateMatch out0 vEnv loc st →
      validateUnpackInputs info out0 unpackedIds tid tasks loc = .ok (endTid, remTasks, locOut) →
      ∃ tsUnpack st1,
        tasks = tsUnpack ++ remTasks ∧
        endTid = tid + tsUnpack.length ∧
        Machine.runTasksFrom hwx info totalTasks tid tsUnpack st = .ok st1 ∧
        LiveStateMatch out0 vEnv locOut st1 := by
  intro unpackedIds
  induction unpackedIds with
  | nil =>
    intro tid tasks loc st endTid remTasks locOut hInv hVal
    unfold validateUnpackInputs at hVal; cases hVal
    exact ⟨[], st, rfl, (Nat.add_zero _).symm, rfl, hInv⟩
  | cons vid restVids ih =>
    intro tid tasks loc st endTid remTasks locOut hInv hVal
    unfold validateUnpackInputs at hVal; dsimp only at hVal
    refine ereqSome hVal fun p hp hV2 => ?_
    rcases p with ⟨curReg, d, curNorm⟩
    clear hVal
    refine elimLive hInv (lookupLoc_mem hp) fun hCurV t htLu hCurM hCurN => ?_
    refine eguard hV2 fun hNormOk hV3 => ?_; clear hV2
    cases tasks with
    | nil => cases hV3
    | cons task restTasks =>
      refine ebindPair hV3 fun dst stages hViewCopy hV4 =>
        ebindDisj hV4 fun hDisjAll hStageAll hRestVal => ?_
      clear hV3 hV4
      obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, _, hFrame1⟩ :=
        validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
          ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (hCurN hNormOk) hInv.1 hCurM hViewCopy
      let loc' : LiveLocMap := (vid, dst, d, true) :: loc.filter (fun e => e.1 != vid)
      have hInv1 : LiveStateMatch out0 vEnv loc' st1 := by
        refine ⟨hOuts1, fun v r dr n hm => ?_⟩
        rcases List.mem_cons.mp hm with heq | hmRest
        · cases heq
          exact ⟨hDstV, t, htLu, hDstM1, fun _ => hCurN hNormOk⟩
        · have hmLoc := (List.mem_filter.mp hmRest).1
          exact elimLive hInv hmLoc fun hrv tv htvLu hrm hrn =>
            ⟨hrv, tv, htvLu,
              hFrame1 r dr tv hrv hrm (checkDisjointAll_elim hDisjAll v r dr n hmLoc)
                (checkStageDisjointAll_elim hStageAll v r dr n hmLoc), hrn⟩
      obtain ⟨tsRest, st2, hRestSplit, hEndEq, hRunRest, hInv2⟩ := ih hInv1 hRestVal
      refine ⟨task :: tsRest, st2, by rw [hRestSplit]; rfl, by rw [hEndEq, List.length_cons]; omega, ?_, hInv2⟩
      simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]
      exact hRunRest

/-- Reusable Translation Validator soundness theorem for multi-output (`K ≥ 1`) unstripped DAGs
    (`validateMultiDagHwx`), supporting SOK channel-split dense convs, `cSlice`/`cConcat`,
    packed runtime inputs with leading `unpack_in` copies, and ABI v3 packed multi-output surfaces. -/
theorem validateMultiDagHwx_sound
    (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? prog = some desc)
    (hVal : validateMultiDagHwx prog hwx info strict = .ok ())
    (xs : desc.Inputs)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.runtimeInputs.size)
        (ch : Fin desc.runtimeInputs[ii].dims.c) (r : Fin desc.runtimeInputs[ii].dims.h)
        (col : Fin desc.runtimeInputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col) :
    ∃ y, Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  unfold validateMultiDagHwx at hVal; rw [hDesc] at hVal
  refine bd_ebind2 hVal fun text tasks hSlice hDecode hv2 => eguard hv2 fun hTGeB hv3 =>
    eguardBeq hv3 fun hInSz hv4 => eguardBeq hv4 fun hOutSz hv5 =>
    eguard hv5 fun hInNdB hv6 => eguard hv6 fun hOutNdB hv7 =>
    ereqSome hv7 fun out0 hOut0 hv8 => ?_
  clear hVal hv2 hv3 hv4 hv5 hv6 hv7
  have hTGe : 1 ≤ tasks.size := of_decide_eq_true hTGeB
  have hAfterSpan := except_ite_either_bind_ok hv8; clear hv8
  refine bd_ebind hAfterSpan fun loc0 hLoc0 hv9 => ?_; clear hAfterSpan
  refine bd_ebind hv9 fun unpackRes hUnpack hSteps => ?_; clear hv9
  rcases unpackRes with ⟨startTid, remTasks0, loc1⟩
  have hOutsEq := array_eq_singleton_of_size_one hOutSz hOut0
  rcases hValid with ⟨_, _, _, _, hIdNd, hInPos, _, hNodesV, _⟩
  obtain ⟨hSurfsSz, hAllSurfSize, hInv0⟩ :=
    init_dag_progState (nodes := desc.nodes.toList) xs hInSz hOutsEq hInNdB hIdNd hInPos hLoc0
      (fun hc i ch r col => hInputsNorm hc i ch r col)
  obtain ⟨tsUnpack, st1, hUnpackSplit, hStartTidEq, hRunUnpack, hInv1⟩ :=
    validateUnpackInputs_sound (hwx := hwx) (totalTasks := tasks.size) hInv0 hUnpack
  rcases validateDagStepsWithCont_sound_fuel _ (Nat.le_refl _) hNodesV (initMultiDagEnv_dom desc xs) hInv1 hSteps with
    ⟨vEnvMid, stMid, tsCompute, remTasks, afterComputeId, locMid,
      hTasksSplit, hAfterComputeId, hEvNodes, hRunCompute, hInvMid, hPackVal, _, _⟩
  obtain ⟨stFinal, y, hRunPack, hyEq, hOutAll⟩ :=
    validatePackedOutputs_sound (hwx := hwx) (totalTasks := tasks.size)
      (by simp only [Nat.zero_add, Array.length_toList])
      (fun _ _ => by simp only [Nat.zero_add, Array.getElem_toList])
      hInvMid (fun _ hj _ => absurd hj (Nat.not_lt_zero _)) hPackVal
  have hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.hwxInputSurfaces xs)
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal := by
    rw [hUnpackSplit, runTasksFrom_append_dag]
    refine except_bind_eq_ok hRunUnpack ?_
    rw [Nat.zero_add] at hStartTidEq ⊢
    rw [← hStartTidEq, hTasksSplit, runTasksFrom_append_dag]
    exact except_bind_eq_ok hRunCompute (by rw [← hAfterComputeId]; exact hRunPack)
  refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdB hSurfsSz hAllSurfSize hRunAll hyEq, fun oi ch r col => ?_⟩
  clear hSteps hInv0 hInv1 hInvMid hPackVal hRunUnpack hRunCompute hRunPack hRunAll
  obtain ⟨tOut, htOutLu, ⟨bufOut, hReadOut, hElemOut⟩⟩ := hOutAll oi
  simp only [outputSurfRegionAt, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
    ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
  have hEvalEq : desc.evalTensor xs oi = some tOut := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvNodes]; dsimp only; rw [htOutLu]; simp only [↓reduceDIte]
  have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut := by
    unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]
  rw [hEvalGet]
  have hElemOut' := hElemOut ch r col
  simp only [outputSurfRegionAt, MemPort.offset, Nat.add_assoc] at hElemOut'
  simpa only [elemAt, surfOffset, Nat.add_assoc] using hElemOut'

/-- When `validateMultiDagHwx` succeeds with `strict = true`, `prog` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiDagHwx_strict_extract
    {prog : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiDagHwx prog hwx info true = .ok ()) :
    MultiDagAneProgram prog := by
  unfold validateMultiDagHwx at hVal
  cases hExt : extractMultiDagAne? prog with
  | none => rw [hExt] at hVal; cases hVal
  | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

/-- When no static inputs are present, `runtimeDagInputs` is the entire input array. -/
theorem runtimeDagInputs_eq_of_static_empty {inps : Array DagAneInput}
    (h : (staticDagInputs inps).isEmpty = true) :
    runtimeDagInputs inps = inps := by
  have hStNil : inps.toList.filter (·.isStatic) = [] := by
    have hSz : (staticDagInputs inps).size = 0 := by
      simpa [Array.isEmpty] using h
    have hL : (staticDagInputs inps).toList.length = 0 := by rwa [Array.length_toList]
    have hF := List.eq_nil_of_length_eq_zero hL
    simpa only [staticDagInputs, Array.toList_filter] using hF
  have hAllRt : ∀ x ∈ inps.toList, (!x.isStatic) = true := by
    intro x hx
    cases hS : x.isStatic
    · rfl
    · have : x ∈ inps.toList.filter (·.isStatic) := List.mem_filter.mpr ⟨hx, hS⟩
      rw [hStNil] at this; cases this
  apply Array.ext'
  rw [runtimeDagInputs, Array.toList_filter, List.filter_eq_self.mpr hAllRt]

/-- When a `MultiDagAneDesc` has no static inputs and at most 3 runtime inputs, its HWX input
    surfaces equal its logical runtime input surfaces. -/
theorem hwxInputSurfaces_eq_inputSurfaces_of_static_empty (desc : MultiDagAneDesc)
    (h : desc.staticInputs.isEmpty = true) (hLe : desc.runtimeInputs.size ≤ 3) (xs : desc.Inputs) :
    desc.hwxInputSurfaces xs = desc.inputSurfaces xs := by
  have hRaw : rawPhysicalInputCount desc.inputs ≤ 3 := by
    unfold rawPhysicalInputCount
    have hE : (staticDagInputs desc.inputs).isEmpty = true := h
    simp only [hE, ↓reduceIte, Nat.add_zero]
    exact hLe
  have hNotPack := (packRuntimeInputPlan_not_packed_of_raw_le_3 desc.inputs.toList desc.nodes.toList
    (by simpa only [Array.toArray_toList] using hRaw)).1
  have hStEmptyList : desc.staticInputs.toList.isEmpty = true := by
    have hSz0 : desc.staticInputs.size = 0 := by simpa [Array.isEmpty] using h
    cases hL : desc.staticInputs.toList with
    | nil => rfl
    | cons _ _ =>
      have : desc.staticInputs.size = desc.staticInputs.toList.length := rfl
      rw [hL] at this; simp at this; omega
  unfold MultiDagAneDesc.hwxInputSurfaces packPhysicalInputSurfaces
  simp only [hNotPack, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hStEmptyList]

end Vane.Proofs
