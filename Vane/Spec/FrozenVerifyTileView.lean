module

public import Vane.Backend.LayoutSelect
public import Vane.IR.Passes.ViewSimplify
public import Vane.Spec.FrozenVerifyTile
public import Vane.VerifyTileView

@[expose] public section

/-!
# Frozen End-to-End 2D Spatial Tiling with Spatial View Macros Soundness Specification (`Vane.Spec.FrozenVerifyTileView`)

Reuses `Vane.Spec.runTiledConcurrent` directly from `Vane.Spec.FrozenVerifyTile` (zero duplication)
and pins two monomorphic end-to-end concurrent soundness propositions covering `VerifiedTiledWithViews`
(all single-node ops from `Vane.VerifyTile` plus all 6 spatial view macro blocks `d2sH`, `d2sW`,
`s2dH`, `s2dW`, `upsampleH`, `upsampleW`):

1. `S_verifyTiledWithViews_e2e_concurrent`: for every sealed `vt : VerifiedTiledWithViews` and every
   `hProg : MultiDagAneProgram vt.prog`, every compiled tile program independently parses via
   `validateHwx` with chip target matching `vt.prog.graph.target` and passes
   `verifyHwxTasksWithFootprints`, and for every valid full-frame input `xs` and every family of
   complete per-tile concurrent hardware traces `tileTraces`, `runTiledConcurrent` produces the
   exact bit-for-bit `UInt16` output of `multiDagAneSem vt.prog hProg xs` at every logical output
   `oi` and every coordinate `(ch, r, col)`.
2. `S_e2e_core_to_tiledWithViews_concurrent`: unbroken end-to-end CoreIR → `dce` → `viewSimplify` →
   `lowerCoreToAne` → `verifyAndSealTiledWithViews` → 2D spatially tiled concurrent HWX execution
   soundness under `WellFormed g0`.
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SpatialTile
open Vane.VerifyTileView
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-- Frozen end-to-end 2D spatial tiling (with spatial view macros) concurrent soundness proposition
    for any sealed `vt : VerifiedTiledWithViews` and `hProg : MultiDagAneProgram vt.prog`:
    `runTiledConcurrent` produces the exact bit-for-bit `UInt16` output of
    `multiDagAneSem vt.prog hProg xs` at every logical output `oi` and coordinate `(ch, r, col)`
    across all valid complete per-tile concurrent hardware traces. -/
def S_verifyTiledWithViews_e2e_concurrent : Prop :=
  ∀ (vt : VerifiedTiledWithViews) (hProg : MultiDagAneProgram vt.prog),
    ∃ (hInSz : (multiDagAneDesc vt.prog hProg).runtimeInputs.size = 1)
      (tileFps : Fin vt.tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin vt.tiled.programs.size,
        ∃ summary,
          validateHwx (vt.tiled.programs[pi]'pi.isLt).compiled.hwx =
            .ok (vt.tiled.programs[pi]'pi.isLt).compiled.info ∧
          (vt.tiled.programs[pi]'pi.isLt).compiled.info.target = vt.prog.graph.target ∧
          verifyHwxTasksWithFootprints (vt.tiled.programs[pi]'pi.isLt).compiled.hwx
            (vt.tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (xs : MultiDagAneInputs vt.prog hProg),
        ((multiDagAneDesc vt.prog hProg).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc vt.prog hProg).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (xs ii ch r col) = xs ii ch r col) →
        ((∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc vt.prog hProg).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (xs ii ch r col) = false) →
        ∀ (tileTraces : Fin vt.tiled.tiles.size → List MicroOp),
          (∀ ti : Fin vt.tiled.tiles.size,
            ∃ (hIdx : (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let fullInD := ((multiDagAneDesc vt.prog hProg).runtimeInputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (xs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16))
            (hOutSz : outSurfs.size = (multiDagAneOuts vt.prog hProg).size),
            runTiledConcurrent fullInD (multiDagAneOuts vt.prog hProg) vt.tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiDagAneOuts vt.prog hProg).size)
              (ch : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.c)
              (r : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.h)
              (col : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.w),
              elem ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims
                (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (multiDagAneSem vt.prog hProg xs oi ch r col)

/-- Frozen end-to-end CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` →
    `verifyAndSealTiledWithViews` → 2D spatially tiled concurrent HWX execution soundness
    proposition. -/
def S_e2e_core_to_tiledWithViews_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (aneProg : AneProgram) (tiled : SpatialTiledProgram) (vt : VerifiedTiledWithViews),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    lowerCoreToAne g2 opts = .ok aneProg →
    verifyAndSealTiledWithViews aneProg tiled = .ok vt →
    ∃ (hCore : MultiCoreDagGraph g2)
      (hDag : MultiDagAneProgram aneProg)
      (hInSz : (multiDagAneDesc aneProg hDag).inputs.size = 1)
      (hOutSz : (multiDagAneOuts aneProg hDag).size = (multiCoreDagOuts g2 hCore).size)
      (_hDims : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
        ((multiDagAneOuts aneProg hDag)[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims)
      (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin tiled.programs.size,
        ∃ summary,
          validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx =
            .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
          (tiled.programs[pi]'pi.isLt).compiled.info.target = aneProg.graph.target ∧
          verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
            (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
        ((∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) → EnvNonNaN env) →
        evalCoreFp16Outputs g0 env = some ysCore →
        ∀ (tileTraces : Fin tiled.tiles.size → List MicroOp),
          (∀ ti : Fin tiled.tiles.size,
            ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let fullInD := ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
          ∃ (fullInSurf : Machine.Surface UInt16) (outSurfs : Array (Machine.Surface UInt16))
            (hSurfsSz : outSurfs.size = (multiCoreDagOuts g2 hCore).size)
            (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
            multiCoreInputSurfaces g2 hCore env = some #[fullInSurf] ∧
            runTiledConcurrent fullInD (multiDagAneOuts aneProg hDag) tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]'oi.isLt
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elem outSpec.dims (outSurfs[oi.val]'(hSurfsSz.symm ▸ oi.isLt)) ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩)

end Vane.Spec
