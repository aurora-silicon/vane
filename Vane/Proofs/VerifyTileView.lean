module

public import Vane.Spec.FrozenVerifyTileView
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreToHwx
import Vane.Proofs.BackendDag
import Vane.Proofs.VerifyTileView.MacrosH
import Vane.Proofs.VerifyTileView.MacrosW
import Vane.Proofs.VerifyTile

public section

/-!
# Formal End-to-End 2D Spatial Tiling with Spatial View Macros Soundness Proof (`Vane.Proofs.VerifyTileView`)

Proves bit-exact end-to-end concurrent HWX soundness of `Vane.VerifyTileView.validateSpatialTiledWithViews`
and the sealed `VerifiedTiledWithViews` wrapper across:
- All single-node ops from `Vane.VerifyTile` (reusing `Vane.Proofs.validateTileNodes_sound` directly on
  1-element lists with zero duplication), AND
- All 6 multi-node spatial view macro blocks (`d2sH`, `d2sW`, `s2dH`, `s2dW`, `upsampleH`, `upsampleW`).

Key theorems:
- `validateTileNodesWithViews_sound`: 2D spatial locality & translation equivariance of `evalDagNodes`
  across single-node ops and all 6 spatial view macros.
- `validateSpatialTiledWithViews_e2e_concurrent_sound` & `verifyTiledWithViews_e2e_concurrent_sound`:
  proves `Vane.Spec.S_verifyTiledWithViews_e2e_concurrent`.
- `compileVerifiedSpatialTiledWithViews_sound`: direct soundness for `compileVerifiedSpatialTiledWithViews`.
- `e2e_core_to_tiledWithViews_concurrent_sound`: proves `Vane.Spec.S_e2e_core_to_tiledWithViews_concurrent`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SpatialTile
open Vane.VerifyTile
open Vane.VerifyTileView
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs.ProofHelpers
private local instance : LawfulBEq TensorDims where
  eq_of_beq {a b} h := by
    rcases a with ⟨c1, h1, w1⟩
    rcases b with ⟨c2, h2, w2⟩
    have h' : (c1 == c2 && (h1 == h2 && w1 == w2)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩; rfl
  rfl {a} := by
    rcases a with ⟨c1, h1, w1⟩
    change (c1 == c1 && (h1 == h1 && w1 == w1)) = true
    simp

-- ============================================================================
-- 4. End-to-End 2D Spatial Tiling with Views Concurrent Soundness Theorems
-- ============================================================================

private theorem validateOneTileWithViews_extract
    {fullDesc tileDesc : MultiDagAneDesc}
    {programs : Array CompiledTileProgram} {tileDescs : Array MultiDagAneDesc}
    {fullOutH fullOutW : Nat} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullInSz : fullDesc.inputs.size = 1)
    (hProgAt : programs[t.programIdx]? = some p)
    (hDescAt : tileDescs[t.programIdx]? = some tileDesc)
    (hTileOk : validateOneTileWithViews fullDesc programs tileDescs fullOutH fullOutW t = .ok ()) :
    let fullIn := fullDesc.inputs[0]'(by omega)
    let initY : AxisValidState := { fullDim := fullIn.dims.h, tileDim := p.inH, origin := t.inY0, validLo := t.inY0, validHi := t.inY0 + p.inH }
    let initX : AxisValidState := { fullDim := fullIn.dims.w, tileDim := p.inW, origin := t.inX0, validLo := t.inX0, validHi := t.inX0 + p.inW }
    t.inY0 + p.inH ≤ fullIn.dims.h ∧ t.inX0 + p.inW ≤ fullIn.dims.w ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    ∃ envFinalSt,
      validateTileNodesWithViews [(fullIn.id, .spatial initY initX)] fullDesc.nodes.toList tileDesc.nodes.toList = .ok envFinalSt ∧
      validateTileOutputsCovered envFinalSt p t fullOutH fullOutW fullDesc.outputs.toList = .ok () := by
  unfold validateOneTileWithViews at hTileOk
  rw [hProgAt] at hTileOk; have hTileOk := except_bind_pure_ok hTileOk
  rw [hDescAt] at hTileOk; have hTileOk := except_bind_pure_ok hTileOk
  have h1 := except_ite_throw_ok hTileOk
  have hFullIn0 : fullDesc.inputs[0]? = some (fullDesc.inputs[0]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  have h1b := h1.2
  rw [hFullIn0] at h1b; have h1b := except_bind_pure_ok h1b
  have h2 := except_ite_throw_ok h1b
  have h3 := except_ite_throw_ok h2.2
  obtain ⟨envFinalSt, hNodesOk, hOutsCov⟩ := except_bind_ok h3.2
  have hInBnd : t.inY0 + p.inH ≤ (fullDesc.inputs[0]'(by omega)).dims.h ∧
      t.inX0 + p.inW ≤ (fullDesc.inputs[0]'(by omega)).dims.w := by
    have := h2.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at this; exact this
  have hCropBnd : t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW := by
    have := h3.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at this; exact this
  exact ⟨hInBnd.1, hInBnd.2, hCropBnd.1, hCropBnd.2, envFinalSt, hNodesOk, hOutsCov⟩

private theorem validateOneTileWithViews_eval_sound
    {fullDesc tileDesc : MultiDagAneDesc}
    {programs : Array CompiledTileProgram} {tileDescs : Array MultiDagAneDesc}
    {fullOutH fullOutW : Nat} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullValid : fullDesc.Valid) (hTileValid : tileDesc.Valid)
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true) (hTileNoSt : tileDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1) (hTileInSz : tileDesc.runtimeInputs.size = 1)
    (hProgAt : programs[t.programIdx]? = some p)
    (hDescAt : tileDescs[t.programIdx]? = some tileDesc)
    (hInId : (tileDesc.runtimeInputs[0]'(by omega)).id = (fullDesc.runtimeInputs[0]'(by omega)).id)
    (hInDims : (tileDesc.runtimeInputs[0]'(by omega)).dims =
      { c := (fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW })
    (hTileOutsEq : tileDesc.outputs =
      fullDesc.outputs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hTileOk : validateOneTileWithViews fullDesc programs tileDescs fullOutH fullOutW t = .ok ())
    (fullXs : fullDesc.Inputs)
    (tileXs : tileDesc.Inputs)
    (hTileXsEq : tileXs ⟨0, by omega⟩ = hInDims.symm ▸
      extractTileInputTensor (fullDesc.runtimeInputs[0]'(by omega)).dims (fullXs ⟨0, by omega⟩)
        t.inY0 t.inX0 p.inH p.inW) :
    t.inY0 + p.inH ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.h ∧
    t.inX0 + p.inW ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.w ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    ∀ (oi : Fin fullDesc.outputs.size) (oiT : Fin tileDesc.outputs.size), oiT.val = oi.val →
      ∀ (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c)
      (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
      (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w),
      t.outY0 ≤ r.val → r.val < t.outY0 + t.outH →
      t.outX0 ≤ col.val → col.val < t.outX0 + t.outW →
      ∀ (hChT : ch.val < (tileDesc.outputs[oiT]'oiT.isLt).dims.c)
        (hYT : t.cropY + (r.val - t.outY0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.h)
        (hXT : t.cropX + (col.val - t.outX0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.w),
      tileDesc.eval hTileValid tileXs oiT ⟨ch.val, hChT⟩
        ⟨t.cropY + (r.val - t.outY0), hYT⟩ ⟨t.cropX + (col.val - t.outX0), hXT⟩ =
      fullDesc.eval hFullValid fullXs oi ch r col := by
  have hFullRt : fullDesc.runtimeInputs = fullDesc.inputs := runtimeDagInputs_eq_of_static_empty hFullNoSt
  have hFullInSz' : fullDesc.inputs.size = 1 := by rw [← hFullRt]; exact hFullInSz
  obtain ⟨hInBndY, hInBndX, hCropY, hCropX, envFinalSt, hNodesOk, hOutsCov⟩ :=
    validateOneTileWithViews_extract hFullInSz' hProgAt hDescAt hTileOk
  have hFull0 : fullDesc.inputs[0]'(by omega) = fullDesc.runtimeInputs[0]'(by omega) :=
    array_getElem_congr_vt hFullRt.symm _ _
  rw [hFull0] at hInBndY hInBndX hNodesOk
  refine ⟨hInBndY, hInBndX, hCropY, hCropX, ?_⟩
  have hFV := hFullValid; have hTV := hTileValid
  rcases hFV with ⟨_, _, _, _, _, _, _, hFNodesV, _⟩
  rcases hTV with ⟨_, _, _, _, _, _, _, hTNodesV, _⟩
  obtain ⟨fEnvFinal, hFEval, _⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc fullXs) hFNodesV
  obtain ⟨tEnvFinal, hTEval, _⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch tileDesc tileXs) hTNodesV
  have hInitMatch := validateOneTile_initMatch hFullNoSt hTileNoSt hFullInSz hTileInSz hInId hInDims hInBndY hInBndX fullXs tileXs hTileXsEq
  have hFinalMatch : TileEnvMatches envFinalSt fEnvFinal tEnvFinal :=
    validateTileNodesWithViews_sound hInitMatch hNodesOk hFEval hTEval
  exact fun oi oiT hOiEq ch r col hyLo hyHi hxLo hxHi hChT hYT hXT =>
    eval_eq_of_tileEnvMatches hFullValid hTileValid hTileOutsEq hFullOutsHW
      fullXs tileXs hFEval hTEval hFinalMatch hOutsCov
      oi oiT hOiEq ch r col hyLo hyHi hxLo hxHi hChT hYT hXT

private theorem validateAllTilesWithViews_getElem
    {fullDesc : MultiDagAneDesc} {programs : Array CompiledTileProgram}
    {tileDescs : Array MultiDagAneDesc} {fullOutH fullOutW : Nat} :
    ∀ {tiles : List TilePlacement},
      validateAllTilesWithViews fullDesc programs tileDescs fullOutH fullOutW tiles = .ok () →
      ∀ k (hk : k < tiles.length),
        validateOneTileWithViews fullDesc programs tileDescs fullOutH fullOutW tiles[k] = .ok ()
  | [], _, _, hk => by cases hk
  | t :: rest, hVal, k, hk => by
    unfold validateAllTilesWithViews at hVal
    obtain ⟨⟨⟩, hOne, hRest⟩ := except_bind_ok hVal
    cases k with
    | zero => exact hOne
    | succ k' => exact validateAllTilesWithViews_getElem hRest k' (Nat.lt_of_succ_lt_succ hk)

private theorem validateTiledWithViews_oneStep_concurrent
    {prog : AneProgram} {fullDesc : MultiDagAneDesc} {tiled : SpatialTiledProgram}
    {tileDescsList : List MultiDagAneDesc}
    (hFullValid : fullDesc.Valid)
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1)
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w)
    (hDescsLen : tileDescsList.length = tiled.programs.size)
    (hEachProg : ∀ k (hk : k < tiled.programs.size),
      validateCompiledTileProgram prog fullDesc k (tiled.programs[k]'hk) = .ok (tileDescsList[k]'(hDescsLen.symm ▸ hk)))
    (hEachTile : ∀ k (hk : k < tiled.tiles.size),
      validateOneTileWithViews fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w (tiled.tiles[k]'hk) = .ok ())
    (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint)
    (hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi))
    (fullXs : fullDesc.Inputs)
    (hNorm : fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size)
        (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (fullXs ii ch r col) = fullXs ii ch r col)
    (hNonNaN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin fullDesc.runtimeInputs.size)
        (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (fullXs ii ch r col) = false)
    (ti : Fin tiled.tiles.size)
    (tr : List MicroOp) (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState)
    (hTr : ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState tr stEnd)
    (hDone : allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) :
    TileStepSound (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims fullDesc.outputs tiled
      (surfaceOf (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩))
      (fun oi => fullDesc.eval hFullValid fullXs oi) (tiled.tiles[ti]'ti.isLt) tr := by
  let fullInD := (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims
  let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩)
  let pi : Fin tiled.programs.size := ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩
  let p := tiled.programs[pi]'pi.isLt
  let t := tiled.tiles[ti]'ti.isLt
  let td := tileDescsList[pi.val]'(hDescsLen.symm ▸ pi.isLt)
  have hPiVal : validateCompiledTileProgram prog fullDesc pi.val p = .ok td := hEachProg pi.val pi.isLt
  obtain ⟨_, _, _, _, _, _, hTdExt, hTdNoSt, hTdInSz, hTdInId, hTdInDims, hTdOuts, hTdNorm,
          parsedInfo, summary, fps, hParsed, hInfoEq, _, hVer, hExec⟩ :=
    validateCompiledTileProgram_sound hFullNoSt hFullInSz hPiVal
  subst hInfoEq
  have hFpsEq : fps = tileFps pi := by
    obtain ⟨_, hV2⟩ := hTileFps pi
    exact congrArg Prod.snd (ok_eq_of_eq_ok hVer hV2)
  subst hFpsEq
  have hTileValid : td.Valid := extractMultiDagAne_valid hTdExt
  let tileInTen : Tensor UInt16 (td.runtimeInputs[0]'(hTdInSz.symm ▸ Nat.zero_lt_one)).dims :=
    hTdInDims.symm ▸ extractTileInputTensor fullInD (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩) t.inY0 t.inX0 p.inH p.inW
  let tileXs : td.Inputs := fun ii =>
    have h0 : ii = ⟨0, hTdInSz.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (hTdInSz ▸ ii.isLt))
    h0 ▸ tileInTen
  obtain ⟨hTileXs0, hSurfEq, hLiftP⟩ := tileInput_cast_props hFullInSz hTdInSz hTdInDims fullXs
  have hTileNorm : td.needsInputNeNorm = true →
      ∀ (ii : Fin td.runtimeInputs.size)
        (ch : Fin (td.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (td.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (td.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (tileXs ii ch r col) = tileXs ii ch r col :=
    fun hTN => hLiftP (fun x => neNorm x = x) rfl (hNorm (hTdNorm ▸ hTN))
  have hTileNonNaN : p.aneProgram.stripAxis = 3 → p.aneProgram.stripCount > 1 →
      ∀ (ii : Fin td.runtimeInputs.size)
        (ch : Fin (td.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (td.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (td.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (tileXs ii ch r col) = false :=
    fun hAx hCnt => hLiftP (fun x => isF16NaN x = false) rfl
      (hNonNaN ⟨p, Array.getElem_mem_toList pi.isLt, hAx, hCnt⟩)
  obtain ⟨yTile, _, hRunConc, hOutElem⟩ := hExec tileXs hTileNorm hTileNonNaN
  have hTileOk := hEachTile ti.val ti.isLt
  have hProgAt : tiled.programs[t.programIdx]? = some p := Array.getElem?_eq_getElem hIdx
  have hDescAt : tileDescsList.toArray[t.programIdx]? = some td := by
    rw [Array.getElem?_eq_getElem (by rw [List.size_toArray, hDescsLen]; exact hIdx)]
    rfl
  obtain ⟨_, _, hCropY, hCropX, hEvalEq⟩ := validateOneTileWithViews_eval_sound
    hFullValid hTileValid hFullNoSt hTdNoSt hFullInSz hTdInSz hProgAt hDescAt hTdInId hTdInDims hTdOuts hFullOutsHW
    hTileOk fullXs tileXs hTileXs0
  have hRunTile : runProgramConcurrent p.compiled.hwx p.compiled.info
      #[extractTileInputSurface fullInD fullInSurf t.inY0 t.inX0 p.inH p.inW] tr = .ok #[yTile] := by
    rw [← hSurfEq]; exact hRunConc tr stEnd hTr hDone
  exact ⟨p, p.compiled.info, yTile, hProgAt, hParsed, hRunTile, hCropY, hCropX,
    fun oi ch r col hCont hOi hChT hYT hXT =>
      validateTiled_oneStep_pixel hFullValid hTileValid hTdOuts hCropY hCropX fullXs tileXs
        hOutElem hEvalEq oi ch r col hCont hOi hChT hYT hXT⟩

private theorem validateSpatialTiledWithViews_extract
    {prog : AneProgram} {tiled : SpatialTiledProgram}
    (hVal : validateSpatialTiledWithViews prog tiled = .ok ()) :
    ∃ (fullDesc : MultiDagAneDesc) (tileDescsList : List MultiDagAneDesc),
      extractMultiDagAne? prog = some fullDesc ∧
      fullDesc.staticInputs.isEmpty = true ∧
      fullDesc.runtimeInputs.size = 1 ∧
      (∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w) ∧
      (∀ (i j : Fin tiled.tiles.size), i.val ≠ j.val →
        ∀ y x, !(rectContains tiled.tiles[i] y x && rectContains tiled.tiles[j] y x) = true) ∧
      (∀ (y : Fin tiled.output.h) (x : Fin tiled.output.w),
        ∃ ti : Fin tiled.tiles.size, rectContains tiled.tiles[ti] y.val x.val = true) ∧
      ∃ (hLen : tileDescsList.length = tiled.programs.size),
        (∀ k (hk : k < tiled.programs.size),
          validateCompiledTileProgram prog fullDesc k tiled.programs[k] = .ok (tileDescsList[k]'(hLen.symm ▸ hk))) ∧
        (∀ k (hk : k < tiled.tiles.size),
          validateOneTileWithViews fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w tiled.tiles[k] = .ok ()) := by
  unfold validateSpatialTiledWithViews at hVal
  have h1 := except_ite_throw_ok hVal
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  obtain ⟨⟨⟩, _, h3a⟩ := except_bind_ok h3.2
  obtain ⟨⟨⟩, _, h3b⟩ := except_bind_ok h3a
  cases hExt : extractMultiDagAne? prog with
  | none => rw [hExt] at h3b; cases h3b
  | some fullDesc =>
    rw [hExt] at h3b; have h3c := except_bind_pure_ok h3b
    have h4 := except_ite_throw_ok h3c
    have h4s := except_ite_throw_ok h4.2
    have h5 := except_ite_throw_ok h4s.2
    have hFullInSz' : fullDesc.inputs.size = 1 := by
      have := h4.1; simp only [bne_eq_false_iff_eq] at this; exact this
    have hFullNoSt : fullDesc.staticInputs.isEmpty = true := by
      have := h4s.1; simp only [Bool.not_eq_false'] at this; exact this
    have hFullRt : fullDesc.runtimeInputs = fullDesc.inputs := runtimeDagInputs_eq_of_static_empty hFullNoSt
    have hFullInSz : fullDesc.runtimeInputs.size = 1 := by rw [hFullRt]; exact hFullInSz'
    have hFullIn0 : fullDesc.inputs[0]? = some (fullDesc.inputs[0]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    have h5b := h5.2
    rw [hFullIn0] at h5b; have h5b := except_bind_pure_ok h5b
    have h6 := except_ite_throw_ok h5b
    obtain ⟨totalOutC, hFullOutsSp, hAfterSp⟩ := except_bind_ok h6.2
    have h7 := except_ite_throw_ok hAfterSp
    obtain ⟨⟨⟩, hPart, hAfterPart⟩ := except_bind_ok h7.2
    obtain ⟨tileDescsList, hProgsOk, hAfterProgs⟩ := except_bind_ok hAfterPart
    obtain ⟨⟨⟩, _, hTilesOk⟩ := except_bind_ok hAfterProgs
    have hFullOutsHW := validateFullOutputsSpatial_sound hFullOutsSp
    obtain ⟨_, hDisj, hCover⟩ := validateOutputPartition_sound hPart
    obtain ⟨hDescsLen, hEachProg0⟩ := validateAllTilePrograms_sound hProgsOk
    have hDescsLen' : tileDescsList.length = tiled.programs.size := by simpa using hDescsLen
    have hEachTile0 := validateAllTilesWithViews_getElem hTilesOk
    refine ⟨fullDesc, tileDescsList, rfl, hFullNoSt, hFullInSz, hFullOutsHW, hDisj, hCover, hDescsLen', ?_, ?_⟩
    · intro k hk
      have hAt : tiled.programs.toList[k]'(by simpa using hk) = tiled.programs[k] := rfl
      rw [← hAt]
      simpa only [Nat.zero_add] using hEachProg0 k (by simpa using hk)
    · intro k hk
      have hAt : tiled.tiles.toList[k]'(by simpa using hk) = tiled.tiles[k] := rfl
      rw [← hAt]
      exact hEachTile0 k (by simpa using hk)

private theorem validateSpatialTiledWithViews_runCore
    {prog : AneProgram} {tiled : SpatialTiledProgram} {fullDesc : MultiDagAneDesc}
    {tileDescsList : List MultiDagAneDesc}
    (hFullValid : fullDesc.Valid) (hFullNoSt : fullDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1)
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w)
    (hDisj : ∀ (i j : Fin tiled.tiles.size), i.val ≠ j.val →
      ∀ y x, !(rectContains (tiled.tiles[i]'i.isLt) y x && rectContains (tiled.tiles[j]'j.isLt) y x) = true)
    (hCover : ∀ (y : Fin tiled.output.h) (x : Fin tiled.output.w),
      ∃ ti : Fin tiled.tiles.size, rectContains (tiled.tiles[ti]'ti.isLt) y.val x.val = true)
    (hDescsLen' : tileDescsList.length = tiled.programs.size)
    (hEachProg : ∀ k (hk : k < tiled.programs.size),
      validateCompiledTileProgram prog fullDesc k (tiled.programs[k]'hk) = .ok (tileDescsList[k]'(hDescsLen'.symm ▸ hk)))
    (hEachTile : ∀ k (hk : k < tiled.tiles.size),
      validateOneTileWithViews fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w (tiled.tiles[k]'hk) = .ok ())
    (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint)
    (hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi))
    (fXs : fullDesc.Inputs)
    (hN : fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (fXs ii ch r col) = fXs ii ch r col)
    (hNN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (fXs ii ch r col) = false)
    (tileTraces : Fin tiled.tiles.size → List MicroOp)
    (hTraces : ∀ ti : Fin tiled.tiles.size,
      ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
        ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
        allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) :
    let fullInD := (fullDesc.runtimeInputs[0]'(by omega)).dims
    let fullInSurf := surfaceOf fullInD (fXs ⟨0, by omega⟩)
    ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = fullDesc.outputs.size),
      runTiledConcurrent fullInD fullDesc.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
      ∀ (oi : Fin fullDesc.outputs.size)
        (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c) (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
        (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w),
        elem (fullDesc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
          some (fullDesc.eval hFullValid fXs oi ch r col) := by
  have hStepOk : ∀ (ti : Fin tiled.tiles.size),
      TileStepSound (fullDesc.runtimeInputs[0]'(by omega)).dims fullDesc.outputs tiled
        (surfaceOf (fullDesc.runtimeInputs[0]'(by omega)).dims (fXs ⟨0, by omega⟩))
        (fun oi => fullDesc.eval hFullValid fXs oi) (tiled.tiles[ti]'ti.isLt) (tileTraces ti) := fun ti => by
    rcases hTraces ti with ⟨hIdx, stEnd, hTr, hDone⟩
    exact validateTiledWithViews_oneStep_concurrent hFullValid hFullNoSt hFullInSz hFullOutsHW hDescsLen'
      hEachProg hEachTile tileFps hTileFps fXs hN hNN ti (tileTraces ti) hIdx stEnd hTr hDone
  unfold runTiledConcurrent
  obtain ⟨outSurfs, hOutSz, hLoopRun, hOutCov⟩ :=
    runTiledConcurrentStep_sound (fun oi => fullDesc.eval hFullValid fXs oi) hDisj hStepOk 0
      (Array.ofFn fun oi : Fin fullDesc.outputs.size => Array.replicate (surfSpan (fullDesc.outputs[oi]'oi.isLt).dims / 2) none)
      Array.size_ofFn (fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _))
  refine ⟨outSurfs, hOutSz, hLoopRun, fun oi ch r col => ?_⟩
  have hHW := hFullOutsHW (fullDesc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt)
  obtain ⟨tj, hCont⟩ := hCover ⟨r.val, hHW.1 ▸ r.isLt⟩ ⟨col.val, hHW.2 ▸ col.isLt⟩
  exact hOutCov oi ch r col tj hCont

/-- End-to-End 2D Spatial Tiling (with Spatial View Macros) Concurrent Soundness for
    `validateSpatialTiledWithViews`. -/
theorem validateSpatialTiledWithViews_e2e_concurrent_sound
    {prog : AneProgram} {tiled : SpatialTiledProgram}
    (hVal : validateSpatialTiledWithViews prog tiled = .ok ()) :
    ∃ (hDag : MultiDagAneProgram prog)
      (hInSz : (multiDagAneDesc prog hDag).runtimeInputs.size = 1)
      (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin tiled.programs.size,
        ∃ summary,
          validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx = .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
          (tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
          verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
            (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (fullXs : (multiDagAneDesc prog hDag).Inputs),
        ((multiDagAneDesc prog hDag).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (fullXs ii ch r col) = fullXs ii ch r col) →
        ((∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (fullXs ii ch r col) = false) →
        ∀ (tileTraces : Fin tiled.tiles.size → List MicroOp),
          (∀ ti : Fin tiled.tiles.size,
            ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let desc := multiDagAneDesc prog hDag
          let fullInD := (desc.runtimeInputs[0]'(by simpa [desc] using hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = desc.outputs.size),
            runTiledConcurrent fullInD desc.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin desc.outputs.size)
              (ch : Fin (desc.outputs[oi]'oi.isLt).dims.c) (r : Fin (desc.outputs[oi]'oi.isLt).dims.h)
              (col : Fin (desc.outputs[oi]'oi.isLt).dims.w),
              elem (desc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (desc.eval (multiDagAneDesc_valid prog hDag) fullXs oi ch r col) := by
  obtain ⟨fullDesc, tileDescsList, hExt, hFullNoSt, hFullInSz, hFullOutsHW, hDisj, hCover, hDescsLen', hEachProg, hEachTile⟩ :=
    validateSpatialTiledWithViews_extract hVal
  have hDag : MultiDagAneProgram prog := by simp [MultiDagAneProgram, hExt]
  have hDescEq : multiDagAneDesc prog hDag = fullDesc := by simp [multiDagAneDesc, hExt]
  have hProgFacts : ∀ pi : Fin tiled.programs.size,
      ∃ sf : TaskVerifySummary × Array VerifiedTaskFootprint,
        validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx = .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
        (tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
        verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
          (tiled.programs[pi]'pi.isLt).compiled.info true = .ok sf := by
    intro pi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, parsedInfo, summary, fps, hParsed, hInfoEq, hHwxTgt, hVer, _⟩ :=
      validateCompiledTileProgram_sound hFullNoSt hFullInSz (hEachProg pi.val pi.isLt)
    subst hInfoEq
    exact ⟨(summary, fps), hParsed, hHwxTgt, hVer⟩
  let tileSum : Fin tiled.programs.size → TaskVerifySummary := fun pi => (hProgFacts pi).choose.1
  let tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint := fun pi => (hProgFacts pi).choose.2
  have hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi) :=
    fun pi => ⟨tileSum pi, (hProgFacts pi).choose_spec.2.2⟩
  refine ⟨hDag, by simpa [hDescEq] using hFullInSz, tileFps, ?_, ?_⟩
  · intro pi
    rcases (hProgFacts pi).choose_spec with ⟨hP, hTgt, hV⟩
    exact ⟨tileSum pi, hP, hTgt, hV⟩
  · intro fullXs hNorm hNonNaN tileTraces hTraces
    have hTransport : ∀ (d : MultiDagAneDesc) (hD : d = fullDesc) (hVd : d.Valid) (hISz : d.runtimeInputs.size = 1)
        (dXs : d.Inputs)
        (hN : d.needsInputNeNorm = true →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (dXs ii ch r col) = dXs ii ch r col)
        (hNN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (dXs ii ch r col) = false),
        let fullInD := (d.runtimeInputs[0]'(by omega)).dims
        let fullInSurf := surfaceOf fullInD (dXs ⟨0, by omega⟩)
        ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = d.outputs.size),
          runTiledConcurrent fullInD d.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
          ∀ (oi : Fin d.outputs.size)
            (ch : Fin (d.outputs[oi]'oi.isLt).dims.c) (r : Fin (d.outputs[oi]'oi.isLt).dims.h)
            (col : Fin (d.outputs[oi]'oi.isLt).dims.w),
            elem (d.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
              some (d.eval hVd dXs oi ch r col) := by
      rintro _ rfl hVd _ dXs hN hNN
      exact validateSpatialTiledWithViews_runCore hVd hFullNoSt hFullInSz hFullOutsHW hDisj hCover hDescsLen'
        hEachProg hEachTile tileFps hTileFps dXs hN hNN tileTraces hTraces
    exact hTransport (multiDagAneDesc prog hDag) hDescEq (multiDagAneDesc_valid prog hDag)
      (by simpa [hDescEq] using hFullInSz) fullXs hNorm hNonNaN

/-- Direct end-to-end concurrent soundness theorem for the sealed `VerifiedTiledWithViews` certificate
    (proving the frozen specification `Vane.Spec.S_verifyTiledWithViews_e2e_concurrent`). -/
theorem verifyTiledWithViews_e2e_concurrent_sound : Vane.Spec.S_verifyTiledWithViews_e2e_concurrent := by
  intro vt hProg
  obtain ⟨hDag, hInSz, tileFps, hProgFps, hSem⟩ :=
    validateSpatialTiledWithViews_e2e_concurrent_sound vt.valid
  have hEq : hDag = hProg := Subsingleton.elim _ _
  subst hEq
  exact ⟨hInSz, tileFps, hProgFps, hSem⟩

/-- End-to-end concurrent soundness for `compileVerifiedSpatialTiledWithViews`. -/
theorem compileVerifiedSpatialTiledWithViews_sound
    {prog : AneProgram} {mode : SpatialTileMode} {stripMode : StripMode} {allowW : Bool}
    {vt : VerifiedTiledWithViews}
    (hComp : compileVerifiedSpatialTiledWithViews prog mode stripMode allowW = .ok vt) :
    vt.prog = prog ∧
    ∃ (hDag : MultiDagAneProgram prog)
      (hInSz : (multiDagAneDesc prog hDag).runtimeInputs.size = 1)
      (tileFps : Fin vt.tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin vt.tiled.programs.size,
        ∃ summary,
          validateHwx (vt.tiled.programs[pi]'pi.isLt).compiled.hwx =
            .ok (vt.tiled.programs[pi]'pi.isLt).compiled.info ∧
          (vt.tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
          verifyHwxTasksWithFootprints (vt.tiled.programs[pi]'pi.isLt).compiled.hwx
            (vt.tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (fullXs : MultiDagAneInputs prog hDag),
        ((multiDagAneDesc prog hDag).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (fullXs ii ch r col) = fullXs ii ch r col) →
        ((∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (fullXs ii ch r col) = false) →
        ∀ (tileTraces : Fin vt.tiled.tiles.size → List MicroOp),
          (∀ ti : Fin vt.tiled.tiles.size,
            ∃ (hIdx : (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let fullInD := ((multiDagAneDesc prog hDag).runtimeInputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16))
            (hOutSz : outSurfs.size = (multiDagAneOuts prog hDag).size),
            runTiledConcurrent fullInD (multiDagAneOuts prog hDag) vt.tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiDagAneOuts prog hDag).size)
              (ch : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.c)
              (r : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.h)
              (col : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.w),
              elem ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims
                (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (multiDagAneSem prog hDag fullXs oi ch r col) := by
  have hProgEq : vt.prog = prog := compileVerifiedSpatialTiledWithViews_ok hComp
  refine ⟨hProgEq, ?_⟩
  clear hComp
  subst hProgEq
  exact validateSpatialTiledWithViews_e2e_concurrent_sound vt.valid

/-- Unbroken CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` → `verifyAndSealTiledWithViews` →
    2D Spatially Tiled Concurrent HWX Soundness (proving `Vane.Spec.S_e2e_core_to_tiledWithViews_concurrent`). -/
theorem e2e_core_to_tiledWithViews_concurrent_sound :
    Vane.Spec.S_e2e_core_to_tiledWithViews_concurrent := by
  intro g0 fuel opts aneProg tiled vt hwf0 g2 hLower hSeal
  have hVt := verifyAndSealTiledWithViews_ok hSeal
  have hValidTiled : validateSpatialTiledWithViews aneProg tiled = .ok () := by
    rw [← hVt.1, ← hVt.2]; exact vt.valid
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 opts aneProg hLower
  obtain ⟨hDag, hOutSz, hDims, hNormImpl, hLowerSem⟩ :=
    lowerCoreToAne_multi_sound g2 opts aneProg hCore hLower
  obtain ⟨fullDesc, _, hFullExt, hFullNoSt, _, _, _, _, _, _, _⟩ :=
    validateSpatialTiledWithViews_extract hValidTiled
  have hFullDescEq : multiDagAneDesc aneProg hDag = fullDesc := by simp [multiDagAneDesc, hFullExt]
  have hNoSt : (multiDagAneDesc aneProg hDag).staticInputs.isEmpty = true := hFullDescEq ▸ hFullNoSt
  have hRtEq : (multiDagAneDesc aneProg hDag).runtimeInputs = (multiDagAneDesc aneProg hDag).inputs :=
    runtimeDagInputs_eq_of_static_empty hNoSt
  obtain ⟨hDag', hInSz', tileFps, hProgFps, hTiledSem⟩ :=
    validateSpatialTiledWithViews_e2e_concurrent_sound hValidTiled
  have hDagEq : hDag' = hDag := Subsingleton.elim _ _
  rw [hDagEq] at hInSz' hTiledSem
  have hInSzFull : (multiDagAneDesc aneProg hDag).inputs.size = 1 := by rw [← hRtEq]; exact hInSz'
  refine ⟨hCore, hDag, hInSzFull, hOutSz, hDims, tileFps, hProgFps, ?_⟩
  intro env ysCore hEnvNorm hEnvNonNaN hCoreEval0 tileTraces hTraces
  have hCoreEval : evalCoreFp16Outputs g2 env = some ysCore :=
    evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
      (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hCoreEval0)
  obtain ⟨xs, hLen, hInSurfs, hXsNonNaN, hXsNorm, hCoreOutEq⟩ :=
    hLowerSem env ysCore hEnvNorm hCoreEval
  have hSurfsSing : multiCoreInputSurfaces g2 hCore env =
      some #[surfaceOf ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims (xs ⟨0, hInSz'.symm ▸ Nat.zero_lt_one⟩)] := by
    rw [hInSurfs, inputSurfaces_singleton _ xs hInSz']
  obtain ⟨outSurfs, hOutSurfsSz, hRunTiled, hOutElem⟩ :=
    hTiledSem xs (fun hN => hXsNorm (hEnvNorm (hNormImpl hN)))
      (fun hW => hXsNonNaN (hEnvNonNaN hW)) tileTraces hTraces
  have hInD0 : ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims =
      ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSzFull.symm ▸ Nat.zero_lt_one)).dims :=
    congrArg DagAneInput.dims (array_getElem_congr_vt hRtEq _ _)
  let fullInSurf := surfaceOf ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims
    (xs ⟨0, hInSz'.symm ▸ Nat.zero_lt_one⟩)
  have hRunTiled' : runTiledConcurrent ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSzFull.symm ▸ Nat.zero_lt_one)).dims
      (multiDagAneDesc aneProg hDag).outputs tiled fullInSurf tileTraces = .ok outSurfs :=
    hInD0 ▸ hRunTiled
  refine ⟨fullInSurf, outSurfs, hOutSurfsSz.trans hOutSz, hLen, hSurfsSing, hRunTiled', fun oi => ?_⟩
  obtain ⟨hsh, hPixCore⟩ := hCoreOutEq oi
  refine ⟨hsh, fun ch r col => ?_⟩
  have hElem := hOutElem ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
    ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
    ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
    ⟨col.val, (hDims oi).symm ▸ col.isLt⟩
  rw [hPixCore ch r col] at hElem
  have hCastElem : ∀ (d1 d2 : TensorDims) (heq : d1 = d2) (s : Machine.Surface UInt16)
      (c' r' w' : Nat) (hc1 : c' < d1.c) (hr1 : r' < d1.h) (hw1 : w' < d1.w)
      (hc2 : c' < d2.c) (hr2 : r' < d2.h) (hw2 : w' < d2.w),
      elem d1 s ⟨c', hc1⟩ ⟨r', hr1⟩ ⟨w', hw1⟩ = elem d2 s ⟨c', hc2⟩ ⟨r', hr2⟩ ⟨w', hw2⟩ := by
    intro d1 d2 heq; subst heq; intros; rfl
  exact (hCastElem _ _ (hDims oi) (outSurfs[oi.val]'(hOutSurfsSz.symm ▸ hOutSz.symm ▸ oi.isLt))
    ch.val r.val col.val _ _ _ ch.isLt r.isLt col.isLt).symm.trans hElem


end Vane.Proofs
