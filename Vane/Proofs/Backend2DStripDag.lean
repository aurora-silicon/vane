module
public import Vane.Backend.Validate2DStripDag
import Vane.Proofs.BackendDag
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.Backend2DStripDag.Strip2DConv
public import Vane.Proofs.Backend2DStripDag.Strip2DStep


public section


/-!
# Verified End-to-End 2D (`W × H`) Spatial Strip Splitting Soundness Proof

Proves:
1. 2D sub-rectangle output write preservation (`writeRegion_preserves_other_2d_cells`) via
   `MemPort.coordOf` and `MemPort.inWrittenRow` for any `x0 % 32 = 0` and `(x1 - x0) % 32 = 0 ∨ x1 = fullW`.
2. Horizontal column-crop `RegionMatches` transport (`cropColRegion_matches`).
3. Exact 2D halo-padded `1x1` and `3x3` (`neConv` and `neConvQuant`) convolution equivalence
   on valid column sub-intervals `[nextCLo, nextCHi)` (`strip2d_neConv_eval_eq`,
   `strip2d_neConvQuantInt_eval_eq`).
4. Single-tile soundness (`validate2DStripSteps_sound`), inner row-loop induction
   (`validate2DStripRowLoop_sound`), outer column-loop induction (`validate2DStripColLoop_sound`),
   and top-level `validate2DStripDagHwx_sound` & `validate2DStripDagHwx_strict_extract`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.Validate2DStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers


private theorem evalDagNodes_preserves_lookup_2d
    {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode}
    (hV : DagNodesValid sE nds sEO)
    (hD : ∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome)
    (hEv : evalDagNodes vE nds = some vEO) :
    ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val := by
  induction nds generalizing sE vE with
  | nil => intro k val hl; cases hEv; exact hl
  | cons nd rest ih =>
    intro k val hl; rcases hV with ⟨hnd, hrest⟩; unfold evalDagNodes at hEv
    cases h1 : evalDagNode vE nd with
    | none => rw [h1] at hEv; cases hEv
    | some vE' =>
      rw [h1] at hEv; have hFreshV := lookupDagVal_none_of_shape_none hD hnd.fresh
      rcases evalDagNode_eq_cons h1 with ⟨val', rfl⟩
      have hD' : ∀ k', (lookupDagVal ((nd.outId, val') :: vE) k').isSome =
          (lookupShape ((nd.outId, nd.outDims) :: sE) k').isSome := fun k' => by
        unfold lookupDagVal lookupShape; cases hk : (nd.outId == k') <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, hD k']
      have hNe : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hl; cases hl
      exact ih hrest hD' hEv k val (by unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hl])

private theorem init2DStripInputMap_props (hFull wFull : Nat)
    {ss : List ValidatedSurface} {inps : List DagAneInput} {inMap : Strip2DInputMap}
    (hNoSt : ∀ inp ∈ inps, inp.staticData? = none)
    (h : init2DStripInputMap hFull wFull ss inps = .ok inMap) :
    (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
    (∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ d.h = hFull ∧ d.w = wFull) := by
  induction ss generalizing inps inMap with
  | nil => cases inps with | cons _ _ => cases h | nil => cases h; exact ⟨(fun _ _ hm => by cases hm), fun _ _ _ hm => by cases hm⟩
  | cons s ss ih =>
    cases inps with | nil => cases h | cons inp inps =>
    have hInpNone : inp.staticData? = none := hNoSt inp (List.mem_cons_self ..)
    have hRestNone : ∀ x ∈ inps, x.staticData? = none := fun x hx => hNoSt x (List.mem_cons_of_mem _ hx)
    apply strip2d_ebind_eq h; clear h; intro hSpan h; apply strip2d_ebind_g h; clear h; intro hDims h
    simp only [Bool.and_eq_true, beq_iff_eq] at hDims
    apply strip2d_ebind h; clear h; intro rest hRest hPure; cases hPure
    rcases ih hRestNone hRest with ⟨hSpRest, hMapRest⟩
    refine ⟨fun s' inp' hm => ?_, fun v s' d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq
        have hInpEq : ({ id := inp.id, dims := inp.dims : DagAneInput }) = inp := by
          cases inp; simp only [DagAneInput.mk.injEq, true_and]; exact hInpNone.symm
        rw [hInpEq]; exact ⟨List.mem_cons_self .., hDims.1, hDims.2⟩
      · rcases hMapRest v s' d hm' with ⟨hm', hh', hw'⟩; exact ⟨List.mem_cons_of_mem _ hm', hh', hw'⟩

private theorem strip2D_init_inputs_match
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 (inputs[i]'i.isLt).dims}
    {hFull wFull : Nat} {inMap : Strip2DInputMap}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hInMapMem : ∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList ∧
      d.h = hFull ∧ d.w = wFull) :
    Strip2DInputMatch hFull wFull
      (List.ofFn fun i : Fin inputs.size => ((inputs[i]'i.isLt).id, (⟨(inputs[i]'i.isLt).dims, xs i⟩ : DagVal))) inMap
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun i : Fin inputs.size => surfaceOf (inputs[i]'i.isLt).dims (xs i))
        outputs := outs0, l2 := #[], scratch := #[] } := by
  intro v s d hm; rcases hInMapMem v s d hm with ⟨hsMem, hdH, hdW⟩
  rcases init_inputSurf_lookup (xs := xs) hInSz hInNdList hIdNd hsMem with ⟨i, hd, hid, hValLu, hReadBuf⟩
  have hPosI := hInPos (inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
  rw [← hd, ← hid]; exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, hValLu, hReadBuf⟩

private theorem validate2DStripRowLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {outId : ValueId} {fullOutDims : TensorDims}
    {radii : Array Nat} {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull hOut hStrips inX0 inX1 x0 x1 totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    {tOut : Tensor UInt16 fullOutDims}
    (hOutH : fullOutDims.h = hFull) (hOutW : fullOutDims.w = wFull)
    (hOutGe1 : 1 ≤ hOut) (hHStripsEq : hStrips = ceilDiv hFull hOut)
    (hTileBounds : inX0 ≤ x0 ∧ x0 < x1 ∧ x1 ≤ inX1 ∧ inX1 ≤ wFull)
    (hX0Mod : x0 % 32 = 0) (hXEdge : (x1 - x0) % 32 = 0 ∨ x1 = fullOutDims.w)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList = some vEnvOut)
    (hLookupOut : lookupDagVal vEnvOut outId = some ⟨fullOutDims, tOut⟩) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState)
      (nextTaskId : Nat) (remTasks : List DecodedTask),
      rem = hStrips - s →
      Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      Output2DMatch out0 fullOutDims tOut x0 x1 (min hFull (s * hOut)) st →
      validate2DStripRowLoop hwx info out0 desc outId fullOutDims radii inMap lastUse
        hFull wFull hOut hStrips inX0 inX1 x0 x1 totalTasks s taskId tasks = .ok (nextTaskId, remTasks) →
      ∃ stFinal pref, tasks = pref ++ remTasks ∧ nextTaskId = taskId + pref.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId pref st = .ok stFinal ∧
        Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stFinal ∧
        Output2DMatch out0 fullOutDims tOut x0 x1 (min hFull (hStrips * hOut)) stFinal := by
  intro rem; induction rem with
  | zero =>
    intro s taskId tasks st nextTaskId remTasks hRem hInM hOutM hLoop
    have hsGe : hStrips ≤ s := Nat.le_of_sub_eq_zero hRem.symm
    unfold validate2DStripRowLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    cases hLoop
    rw [StripHelpers.min_eq_of_ge_left (hHStripsEq ▸ StripHelpers.ceilDiv_mul_ge hOutGe1) (Nat.mul_le_mul_right hOut hsGe)] at hOutM
    exact ⟨st, [], rfl, (Nat.add_zero _).symm, rfl, hInM, hOutM⟩
  | succ rem ih =>
    intro s taskId tasks st nextTaskId remTasks hRem hInM hOutM hLoop
    rcases StripHelpers.sub_eq_succ_lt hRem with ⟨hsLt, hRemNext⟩
    unfold validate2DStripRowLoop at hLoop; simp only [Nat.not_le.mpr hsLt, ↓reduceIte] at hLoop
    apply strip2d_ebind_g2 hLoop; clear hLoop; intro hTakeLenB hBandOk hLoop
    have hTakeLen := beq_iff_eq.mp hTakeLenB
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    apply strip2d_ebind_d hLoop; clear hLoop; intro _ hLoop
    apply strip2d_ebind_g hLoop; clear hLoop; intro _ hLoop
    apply strip2d_ebind hLoop; clear hLoop; intro locFinal hStripSteps hLoop
    apply strip2d_ebind_some hLoop; clear hLoop; rintro ⟨outReg, outDims, outLo, outHi, cLo, cHi⟩ hOutLoc hLoop
    dsimp only at hLoop
    apply strip2d_ebind_g3 hLoop; clear hLoop; intro hOutBandEq hOutDimsB hOutRegB hRestLoop
    simp only [Bool.and_eq_true, beq_iff_eq] at hOutBandEq
    rcases hOutBandEq with ⟨⟨⟨hOLoEq, hOHiEq⟩, hCLoEq⟩, hCHiEq⟩
    subst outLo; subst outHi; subst cLo; subst cHi
    have hy0Eq : (stripOutBand hFull hOut s).1 = s * hOut := rfl
    have hy1Eq : (stripOutBand hFull hOut s).2 = min hFull (s * hOut + hOut) := rfl
    rw [Nat.min_eq_right (Nat.le_of_lt (StripHelpers.stripOutBand_lt_full hOutGe1 (hHStripsEq ▸ hsLt)))] at hOutM
    rcases hOutM with ⟨y0Buf, hy0Buf, hRows0⟩
    rcases strip2d_validate2DStripSteps_sound hTileBounds hBandOk.1 (hOutH.symm ▸ hBandOk.2) (by omega)
        hX0Mod hXEdge hNodesV (initMultiDagEnv_dom desc xs)
        (⟨⟨y0Buf, hy0Buf⟩, hInM, fun _ _ _ _ _ _ _ hm => by cases hm⟩ :
          Strip2DLiveStateMatch out0 hFull wFull inX0 inX1 x0 x1 (initMultiDagEnv desc xs) inMap [] st)
        ⟨y0Buf, hy0Buf, by simpa only [hy0Eq] using hRows0⟩ hStripSteps with
      ⟨vEnvS, stAfter, hEvS, hRunStrip, hInvAfter, hOutAfter⟩
    have hvEq : vEnvS = vEnvOut := Option.some.inj (hEvS.symm.trans hEvOut); subst hvEq
    have hOD := of_decide_eq_true hOutDimsB; subst outDims
    have hOR := of_decide_eq_true hOutRegB; subst outReg
    rcases hInvAfter.2.2 outId _ _ _ _ _ _ (strip2d_lookup2DStripLoc_mem hOutLoc) with
      ⟨_, _, _, _, _, _, fullD', t', localOut', baseX', _, _, _, _, _, hBaseCase, ht'Lookup, hRegOutM, hLocalOutEq⟩
    have hSigEq : (⟨fullD', t'⟩ : DagVal) = ⟨fullOutDims, tOut⟩ := Option.some.inj (ht'Lookup.symm.trans hLookupOut)
    have hfdEq : fullD' = fullOutDims := congrArg Sigma.fst hSigEq; subst fullD'
    have ht'Eq : t' = tOut := eq_of_heq (Sigma.mk.inj hSigEq).2; subst t'
    have hBaseXEq : baseX' = x0 := by
      rcases hBaseCase with ⟨hb, hdw⟩ | ⟨hb, _, _, _⟩
      · dsimp only at hdw; omega
      · exact hb
    subst baseX'
    rcases hOutAfter with ⟨yAfter, hyAfter, hRowsPrev⟩
    rcases hRegOutM with ⟨bufOut, hReadOut, hStripElems⟩
    simp only [output2DSurfRegion, ProgState.readBuf, hyAfter, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
    subst hReadOut
    have hOutNext : Output2DMatch out0 fullOutDims tOut x0 x1 (min hFull ((s + 1) * hOut)) stAfter := by
      refine ⟨yAfter, hyAfter, fun ch r col hCond => ?_⟩
      rcases hCond with hLtX0 | ⟨hGeX0, hLtX1, hrLt⟩
      · exact hRowsPrev ch r col (Or.inl hLtX0)
      · by_cases hlt0 : r.val < s * hOut
        · exact hRowsPrev ch r col (Or.inr ⟨hGeX0, hLtX1, by simpa only [hy0Eq] using hlt0⟩)
        · have hGe0 : s * hOut ≤ r.val := Nat.le_of_not_lt hlt0
          have hoyLt : r.val - s * hOut < (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 := by
            rw [hy0Eq, hy1Eq]; exact StripHelpers.sub_lt_of_le_of_lt hGe0 ((by rw [Nat.add_mul, Nat.one_mul] : (s + 1) * hOut = s * hOut + hOut) ▸ hrLt)
          have hoxLt : col.val - x0 < x1 - x0 := StripHelpers.sub_lt_of_le_of_lt hGeX0 hLtX1
          have hOffEq : (output2DSurfRegion out0 fullOutDims (stripOutBand hFull hOut s).1 x0).port.offset
              ch.val (r.val - s * hOut) (col.val - x0) = surfOffset fullOutDims ch.val r.val col.val := by
            simp only [output2DSurfRegion, MemPort.offset, surfOffset, hy0Eq]
            have h1 : (r.val - s * hOut) * surfRow fullOutDims = r.val * surfRow fullOutDims - s * hOut * surfRow fullOutDims :=
              Nat.sub_mul _ _ _
            have h2 : s * hOut * surfRow fullOutDims ≤ r.val * surfRow fullOutDims := Nat.mul_le_mul_right _ hGe0
            omega
          unfold elem
          rw [← hOffEq, hStripElems ch ⟨r.val - s * hOut, hoyLt⟩ ⟨col.val - x0, hoxLt⟩]
          rw [hLocalOutEq ch ⟨r.val - s * hOut, hoyLt⟩ ⟨col.val - x0, hoxLt⟩ (by dsimp only; omega) (by dsimp only; omega)]
          have hFy : (⟨(stripOutBand hFull hOut s).1 + (r.val - s * hOut), by omega⟩ : Fin fullOutDims.h) = r :=
            Fin.ext (Nat.add_sub_of_le hGe0)
          have hFx : (⟨x0 + (col.val - x0), by omega⟩ : Fin fullOutDims.w) = col :=
            Fin.ext (Nat.add_sub_of_le hGeX0)
          rw [hFy, hFx]
    have hInNext : Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stAfter := fun v surf inD hm => by
      rcases hInM v surf inD hm with ⟨hc, hh, hw, t, htLookup, _⟩
      rcases hInvAfter.2.1 v surf inD hm with ⟨_, _, _, t2, ht2Lookup, hRead2⟩
      have htEq : t = t2 := eq_of_heq (Sigma.mk.inj (Option.some.inj
        ((evalDagNodes_preserves_lookup_2d hNodesV (initMultiDagEnv_dom desc xs) hEvOut v ⟨inD, t⟩ htLookup).symm.trans ht2Lookup))).2
      subst htEq; exact ⟨hc, hh, hw, t, htLookup, hRead2⟩
    rcases ih (s + 1) (taskId + desc.nodes.size) (tasks.drop desc.nodes.size) stAfter nextTaskId remTasks
        hRemNext hInNext hOutNext hRestLoop with
      ⟨stFinal, prefRest, hDropEq, hNextIdEq, hRunRest, hInFinal, hOutFinal⟩
    refine ⟨stFinal, tasks.take desc.nodes.size ++ prefRest, ?_, ?_, ?_, hInFinal, hOutFinal⟩
    · rw [List.append_assoc, ← hDropEq, List.take_append_drop]
    · rw [List.length_append, hTakeLen, hNextIdEq, Nat.add_assoc]
    · rw [runTasksFrom_append_dag, hRunStrip]; simp only [bind, Except.bind, hTakeLen]; exact hRunRest

private theorem validate2DStripColLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {outId : ValueId} {fullOutDims : TensorDims}
    {radii : Array Nat} {totalRad : Nat} {inMap : Strip2DInputMap} {lastUse : ValueId → Nat}
    {hFull wFull hOut wStep hStrips wCols totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    {tOut : Tensor UInt16 fullOutDims}
    (hOutH : fullOutDims.h = hFull) (hOutW : fullOutDims.w = wFull)
    (hOutGe1 : 1 ≤ hOut) (hWStepPos : 0 < wStep) (hWStepMod : wStep % 32 = 0)
    (hHStripsEq : hStrips = ceilDiv hFull hOut) (hWColsEq : wCols = ceilDiv wFull wStep)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList = some vEnvOut)
    (hLookupOut : lookupDagVal vEnvOut outId = some ⟨fullOutDims, tOut⟩) :
    ∀ (rem c taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = wCols - c →
      Strip2DInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      Output2DMatch out0 fullOutDims tOut (min wFull (c * wStep)) (min wFull (c * wStep)) 0 st →
      validate2DStripColLoop hwx info out0 desc outId fullOutDims radii totalRad inMap lastUse
        hFull wFull hOut wStep hStrips wCols totalTasks c taskId tasks = .ok () →
      ∃ stFinal, Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        Output2DMatch out0 fullOutDims tOut (min wFull (wCols * wStep)) (min wFull (wCols * wStep)) 0 stFinal := by
  intro rem; induction rem with
  | zero =>
    intro c taskId tasks st hRem _ hOutM hLoop
    have hcGe : wCols ≤ c := Nat.le_of_sub_eq_zero hRem.symm
    unfold validate2DStripColLoop at hLoop; simp only [hcGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => cases hEmpty
    subst hNil
    rw [StripHelpers.min_eq_of_ge_left (hWColsEq ▸ StripHelpers.ceilDiv_mul_ge hWStepPos) (Nat.mul_le_mul_right wStep hcGe)] at hOutM
    exact ⟨st, rfl, hOutM⟩
  | succ rem ih =>
    intro c taskId tasks st hRem hInM hOutM hLoop
    rcases StripHelpers.sub_eq_succ_lt hRem with ⟨hcLt, hRemNext⟩
    unfold validate2DStripColLoop at hLoop; simp only [Nat.not_le.mpr hcLt, ↓reduceIte] at hLoop
    apply strip2d_ebind_g hLoop; clear hLoop; intro hTileOk hLoop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hTileOk
    rcases hTileOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    apply strip2d_ebind hLoop; clear hLoop; rintro ⟨nextTaskId, remTasks⟩ hRowLoop hRestLoop
    have hx0Eq : (stripOutBand wFull wStep c).1 = c * wStep := rfl
    have hx1Eq : (stripOutBand wFull wStep c).2 = min wFull (c * wStep + wStep) := rfl
    have hx0Lt : c * wStep < wFull := StripHelpers.stripOutBand_lt_full hWStepPos (hWColsEq ▸ hcLt)
    rw [Nat.min_eq_right (Nat.le_of_lt hx0Lt)] at hOutM
    have hX0Mod : (stripOutBand wFull wStep c).1 % 32 = 0 := by
      rw [hx0Eq]; exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_left_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hWStepMod) c)
    have hXEdge : ((stripOutBand wFull wStep c).2 - (stripOutBand wFull wStep c).1) % 32 = 0 ∨
        (stripOutBand wFull wStep c).2 = fullOutDims.w := by
      rw [hx0Eq, hx1Eq]
      by_cases hle : c * wStep + wStep ≤ wFull
      · rw [Nat.min_eq_right hle, Nat.add_sub_cancel_left]; exact Or.inl hWStepMod
      · rw [Nat.min_eq_left (Nat.le_of_not_le hle)]; exact Or.inr hOutW.symm
    have hOutStart : Output2DMatch out0 fullOutDims tOut (stripOutBand wFull wStep c).1
        (stripOutBand wFull wStep c).2 (min hFull (0 * hOut)) st := by
      rcases hOutM with ⟨y, hyEq, hM⟩
      exact ⟨y, hyEq, fun ch r col hCond => hM ch r col (by
        rcases hCond with hlt | ⟨_, _, hrLt⟩
        · exact Or.inl (by simpa only [hx0Eq] using hlt)
        · rw [Nat.zero_mul, Nat.min_zero] at hrLt; exact absurd hrLt (Nat.not_lt_zero _))⟩
    rcases validate2DStripRowLoop_sound hOutH hOutW hOutGe1 hHStripsEq ⟨h1, h2, h3, h4⟩ hX0Mod hXEdge
        hNodesV hEvOut hLookupOut hStrips 0 taskId tasks st nextTaskId remTasks (Nat.sub_zero _).symm
        hInM hOutStart hRowLoop with
      ⟨stAfter, pref, hTasksEq, hNextEq, hRunPref, hInAfter, hOutAfter⟩
    rw [Nat.min_eq_left (hHStripsEq ▸ StripHelpers.ceilDiv_mul_ge hOutGe1)] at hOutAfter
    have hOutNext : Output2DMatch out0 fullOutDims tOut
        (min wFull ((c + 1) * wStep)) (min wFull ((c + 1) * wStep)) 0 stAfter := by
      rcases hOutAfter with ⟨y, hyEq, hM⟩
      refine ⟨y, hyEq, fun ch r col hCond => hM ch r col ?_⟩
      rcases hCond with hLt | ⟨_, _, hrLt⟩
      · by_cases hLt0 : col.val < c * wStep
        · exact Or.inl (by simpa only [hx0Eq] using hLt0)
        · exact Or.inr ⟨by simpa only [hx0Eq] using Nat.le_of_not_lt hLt0,
            by rw [hx1Eq, ← Nat.succ_mul]; exact hLt, hOutH ▸ r.isLt⟩
      · exact absurd hrLt (Nat.not_lt_zero _)
    rcases ih (c + 1) nextTaskId remTasks stAfter hRemNext hInAfter hOutNext hRestLoop with
      ⟨stFinal, hRunRest, hOutFinal⟩
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [hTasksEq, runTasksFrom_append_dag, hRunPref]; simp only [bind, Except.bind, ← hNextEq]; exact hRunRest

private theorem all_not_static_of_static_empty_2d {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true) (i : Fin inps.size) :
    (inps[i]'i.isLt).staticData? = none := by
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hMem : inps[i]'i.isLt ∈ (runtimeDagInputs inps).toList := by
    rw [hRtEq]; exact Array.getElem_mem_toList i.isLt
  have hF : (!(inps[i]'i.isLt).isStatic) = true := by
    rw [runtimeDagInputs, Array.toList_filter] at hMem
    exact (List.mem_filter.mp hMem).2
  cases hsd : (inps[i]'i.isLt).staticData? with
  | none => rfl
  | some _ => simp only [DagAneInput.isStatic, hsd] at hF; cases hF

private theorem castInps_of_static_empty_2d {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims) :
    ∃ (xs' : (i : Fin inps.size) → Tensor UInt16 (inps[i]'i.isLt).dims),
      (Array.ofFn fun i : Fin (runtimeDagInputs inps).size => surfaceOf ((runtimeDagInputs inps)[i]'i.isLt).dims (xs i)) =
        Array.ofFn (fun i : Fin inps.size => surfaceOf (inps[i]'i.isLt).dims (xs' i)) ∧
      (List.ofFn fun i : Fin inps.size => ((inps[i]'i.isLt).id, (⟨(inps[i]'i.isLt).dims, dagInputTensor inps xs i⟩ : DagVal))) =
        List.ofFn (fun i : Fin inps.size => ((inps[i]'i.isLt).id, (⟨(inps[i]'i.isLt).dims, xs' i⟩ : DagVal))) := by
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hRtSz : (runtimeDagInputs inps).size = inps.size := congrArg Array.size hRtEq
  have hElemEq : ∀ (i : Fin inps.size),
      (runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt) = inps[i]'i.isLt := fun i => by
    have hG := congrArg (fun a : Array DagAneInput => a[i.val]?) hRtEq
    rw [Array.getElem?_eq_getElem (hRtSz.symm ▸ i.isLt), Array.getElem?_eq_getElem i.isLt] at hG
    exact Option.some.inj hG
  let xs' : (i : Fin inps.size) → Tensor UInt16 (inps[i]'i.isLt).dims := fun i =>
    congrArg DagAneInput.dims (hElemEq i) ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩
  have hAllRt : ∀ x ∈ inps.toList, (!x.isStatic) = true := fun x hx => by
    have hMem : x ∈ (runtimeDagInputs inps).toList := (congrArg Array.toList hRtEq).symm ▸ hx
    rw [runtimeDagInputs, Array.toList_filter] at hMem
    exact (List.mem_filter.mp hMem).2
  have hDagEq : ∀ i : Fin inps.size, dagInputTensor inps xs i = xs' i := fun i => by
    have hNone := all_not_static_of_static_empty_2d hNoSt i
    have hTakeFilter : ((inps.toList.take i.val).filter (!·.isStatic)).length = i.val := by
      rw [List.filter_eq_self.mpr (fun x hx => hAllRt x (List.mem_of_mem_take hx)),
        List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
    unfold dagInputTensor
    split
    · rename_i ws hWs; rw [hNone] at hWs; cases hWs
    · rename_i hN; dsimp only
      have hAux : ∀ (k : Nat) (hk : k < (runtimeDagInputs inps).size)
          (he1 : (runtimeDagInputs inps)[k]'hk = inps[i]'i.isLt)
          (hd2 : ((runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt)).dims = (inps[i]'i.isLt).dims),
          k = i.val → he1 ▸ xs ⟨k, hk⟩ = hd2 ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩ := by
        intro k hk he1 hd2 hkEq; subst hkEq
        have h : ∀ (x y : DagAneInput) (he : x = y) (hd : x.dims = y.dims) (t : Tensor UInt16 x.dims),
            he ▸ t = hd ▸ t := fun x y he _ _ => by cases he; rfl
        exact h _ _ he1 hd2 (xs ⟨i.val, hk⟩)
      exact hAux _ _ _ _ hTakeFilter
  have hSurfEq : (Array.ofFn fun i : Fin (runtimeDagInputs inps).size => surfaceOf ((runtimeDagInputs inps)[i]'i.isLt).dims (xs i)) =
      Array.ofFn (fun i : Fin inps.size => surfaceOf (inps[i]'i.isLt).dims (xs' i)) := by
    apply Array.ext (by simp only [Array.size_ofFn, hRtSz])
    intro j hj1 hj2
    rw [Array.size_ofFn] at hj2; simp only [Array.getElem_ofFn, xs']
    have hCastS : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
        surfaceOf d1 t = surfaceOf d2 (hd ▸ t) := fun hd _ => by subst hd; rfl
    exact hCastS (congrArg DagAneInput.dims (hElemEq ⟨j, hj2⟩)) (xs ⟨j, hRtSz.symm ▸ hj2⟩)
  exact ⟨xs', hSurfEq, congrArg List.ofFn (funext fun i => by rw [hDagEq i])⟩

/-- End-to-end soundness of `validate2DStripDagHwx` for single-output 2D (`W × H`) stripped
    DAG HWX programs (`stripAxis = 2`, `stripWidth > 0`, `stripCount = wCols * hStrips > 1`). -/
theorem validate2DStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool) (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validate2DStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  unfold validate2DStripDagHwx at hVal; rw [hDesc] at hVal; dsimp only at hVal
  apply strip2d_ebind_g3 hVal; clear hVal; intro hNoSt hInLe3B hOutSz1B hVal
  apply strip2d_ebind_g3 hVal; clear hVal; intro _ _ hOutGe1B hVal
  apply strip2d_ebind_g hVal; clear hVal; intro hWStepOk hVal
  apply strip2d_ebind_some hVal; clear hVal; intro out0Spec hOut0Spec hVal
  apply strip2d_ebind_g2 hVal; clear hVal; intro _ _ hVal
  apply strip2d_ebind2 hVal; clear hVal; intro text tasks hSlice hDecode hVal
  apply strip2d_ebind_g3 hVal; clear hVal; intro hTGeB _ hInSzB hVal
  apply strip2d_ebind_g3 hVal; clear hVal; intro hOutSzB hInNdB hOutNdSB hVal
  apply strip2d_ebind_some hVal; clear hVal; intro out0 hOut0 hVal
  apply strip2d_ebind_g hVal; clear hVal; intro _ hVal
  apply strip2d_ebind hVal; clear hVal; intro inMap hInMap hVal
  apply strip2d_ebind_d hVal; clear hVal; intro radii hLoop
  have hInLe3 : desc.inputs.size ≤ 3 := of_decide_eq_true hInLe3B
  have hOutSz1 : desc.outputs.size = 1 := beq_iff_eq.mp hOutSz1B
  have hOutGe1 : 1 ≤ aneOut.stripHeight := of_decide_eq_true hOutGe1B
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hWStepOk
  have hTGe : 1 ≤ tasks.size := of_decide_eq_true hTGeB
  have hInSz : (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size := beq_iff_eq.mp hInSzB
  have hOutSz : (info.surfaces.filter (·.direction == .output)).size = 1 := beq_iff_eq.mp hOutSzB
  rw [hwxInputSurfaces_eq_inputSurfaces_of_static_empty desc hNoSt
    (Nat.le_trans (Array.size_filter_le ..) hInLe3) xs]
  have hAllNone : ∀ inp ∈ desc.inputs.toList, inp.staticData? = none := fun inp hm => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact all_not_static_of_static_empty_2d hNoSt ⟨i, by simpa using hi⟩
  rcases init2DStripInputMap_props out0Spec.dims.h out0Spec.dims.w hAllNone hInMap with ⟨hSpans, hInMapMem⟩
  obtain ⟨xs', hSurfEq, hInitEq⟩ := castInps_of_static_empty_2d hNoSt xs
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
  have hOut0Mem : out0Spec ∈ desc.outputs.toList := by
    have h0Lt : 0 < desc.outputs.size := by omega
    rw [Array.getElem?_eq_getElem h0Lt] at hOut0Spec
    cases hOut0Spec; exact Array.getElem_mem_toList h0Lt
  rcases hShapesOut out0Spec.id out0Spec.dims (hOutsSpec out0Spec hOut0Mem).2 with ⟨tOut, hLookupOut⟩
  rcases validate2DStripColLoop_sound rfl rfl hOutGe1 hWStepOk.1 hWStepOk.2 rfl rfl
      hNodesV hEvOut hLookupOut (ceilDiv out0Spec.dims.w aneOut.stripWidth) 0 0 tasks.toList st0
      (Nat.sub_zero _).symm
      (by
        dsimp only [st0]; rw [hDescSurfEq, hDescInitEq]
        exact strip2D_init_inputs_match hInSz (by simpa only [Array.toList_map] using of_decide_eq_true hInNdB) hIdNd hInPos hInMapMem)
      ⟨Array.replicate (out0.span.toNat / 2) none,
        by simp only [st0, array_eq_singleton_of_size_one hOutSz hOut0, Array.map_singleton],
        fun _ _ _ hCond => by
          rcases hCond with hlt | ⟨_, _, hrLt⟩
          · rw [Nat.zero_mul, Nat.min_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
          · exact absurd hrLt (Nat.not_lt_zero _)⟩ hLoop with
    ⟨stFinal, hRunAll, ⟨y, hyEq, hAllCols⟩⟩
  rw [Nat.min_eq_left (StripHelpers.ceilDiv_mul_ge hWStepOk.1)] at hAllCols
  refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdSB
    (by rw [hDescSurfEq, Array.size_ofFn, hInSz])
    (by rw [hDescSurfEq]; exact all_inputSurf_size_eq (xs := xs') hInSz hSpans) hRunAll hyEq, fun oi ch r col => ?_⟩
  have hoi0 : oi.val = 0 := by omega
  have hSpecEq : desc.outputs[oi] = out0Spec := by
    have h0Lt : 0 < desc.outputs.size := by omega
    rw [Array.getElem?_eq_getElem h0Lt] at hOut0Spec
    have h1 := Option.some.inj hOut0Spec
    simpa only [Fin.getElem_fin, hoi0] using h1
  rw [hoi0, packedOutOffset_zero, elemAt_zero_eq_elem]
  have hEvalEq : desc.evalTensor xs oi = some (congrArg DagAneOutput.dims hSpecEq.symm ▸ tOut) := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvOut]; dsimp only
    have hLu : lookupDagVal vEnvOut (desc.outputs[oi]'oi.isLt).id =
        some ⟨(desc.outputs[oi]'oi.isLt).dims, congrArg DagAneOutput.dims hSpecEq.symm ▸ tOut⟩ := by
      have hCast : ∀ (o1 o2 : DagAneOutput) (hEq : o1 = o2) (t' : Tensor UInt16 o2.dims),
          lookupDagVal vEnvOut o2.id = some ⟨o2.dims, t'⟩ →
          lookupDagVal vEnvOut o1.id = some ⟨o1.dims, congrArg DagAneOutput.dims hEq.symm ▸ t'⟩ := by
        intro o1 o2 hEq t' hL; subst hEq; exact hL
      exact hCast _ _ hSpecEq tOut hLookupOut
    rw [hLu]; simp only [↓reduceDIte]
  rw [show desc.eval (extractMultiDagAne_valid hDesc) xs oi = congrArg DagAneOutput.dims hSpecEq.symm ▸ tOut by
    unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]]
  have hCastFinal : ∀ (o1 o2 : DagAneOutput) (hEq : o1 = o2) (t' : Tensor UInt16 o2.dims)
      (ch' : Fin o1.dims.c) (r' : Fin o1.dims.h) (col' : Fin o1.dims.w),
      (∀ (c : Fin o2.dims.c) (y' : Fin o2.dims.h) (x' : Fin o2.dims.w),
        elem o2.dims y c y' x' = some (t' c y' x')) →
      elem o1.dims y ch' r' col' = some ((congrArg DagAneOutput.dims hEq.symm ▸ t') ch' r' col') := by
    intro o1 o2 hEq t' ch' r' col' hAll; subst hEq; exact hAll ch' r' col'
  exact hCastFinal _ _ hSpecEq tOut ch r col fun c' r' col' => hAllCols c' r' col' (Or.inl col'.isLt)

/-- When `validate2DStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validate2DStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validate2DStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validate2DStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => rw [hExt] at hVal; cases hVal
  | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

end Vane.Proofs
