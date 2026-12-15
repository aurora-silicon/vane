module

public import Vane.Backend.SpatialTile
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag

@[expose] public section

/-!
# Independent 2D Spatial Tiling Translation Validator (`Vane.VerifyTile`)

Computable, fail-closed, total translation validator for 2D spatially tiled ANE programs
(`SpatialTiledProgram` against its full-frame `AneProgram`), plus a sealed `VerifiedTiled`
wrapper whose constructor is `private`.

Checks:
1. Target, `borderMode = "zero"`, single-input / whole-graph input & output shape consistency
   (supports single-output and multi-output `MultiDagAneDesc` where all outputs share `(fullOutH, fullOutW)`).
2. Exact 2D output partition: `tiled.tiles` output rectangles `(outY0, outX0, outH, outW)` are
   positive, within `[0, fullOutH) × [0, fullOutW)`, pairwise disjoint, and sum to exact area
   `fullOutH * fullOutW` (complete, disjoint 1-to-1 cover of every output pixel).
3. Structural HWX binding for EVERY unique compiled tile program `p ∈ tiled.programs`:
   - `verifyHwxTasksWithFootprints p.compiled.hwx p.compiled.info true`,
   - `validateDonationsHwxRaw`, `validateScratchDepDistFresh`, `validateNeMatmulKeepLive`,
   - strict HWX-to-`AneProgram` translation validation (`validateMultiDagHwx` /
     `validateMultiStripDagHwx` / `validateWStripDagHwx` with `strict = true`) between
     `p.tileProgram` and `p.compiled.hwx`.
4. Exact lockstep DAG structure & 2D receptive-field / halo / crop / boundary-padding fidelity
   for EVERY tile `t ∈ tiled.tiles`, propagating exact valid spatial boxes `[validLo, validHi)`
   along Y and X across `unary`, `binary` (spatial + spatial / broadcast1x1), `neConv`
   (zero-padded fp16, phase-conv `hx, vy ∈ {1, 2}`, zero-weight `constGen`), `neConvQuant`,
   `pePool`, `nePool`, `cSlice`, `cConcat`, `neChannelReduce`, and `constAnchor`.

Outside the 5-module TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.VerifyTile

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Tiling
open Vane.Pe
open Vane.Program
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SpatialTile
open Vane.Machine
open Vane.Spec

-- ============================================================================
-- 1. 2D Receptive-Field & Spatial Validity State
-- ============================================================================

/-- Exact 1D spatial correspondence and valid interval of a tiled tensor along one axis:
    tile coordinate `ti ∈ [0, tileDim)` corresponds to full-frame coordinate `origin + ti`,
    and every full-frame coordinate `y ∈ [validLo, validHi)` is guaranteed to lie inside
    `[origin, origin + tileDim) ∩ [0, fullDim)` and agree bit-for-bit with the full-frame tensor. -/
structure AxisValidState where
  fullDim : Nat
  tileDim : Nat
  origin : Nat
  validLo : Nat
  validHi : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Role and exact 2D spatial validity state of a DAG value during tile validation. -/
inductive TileValState where
  | spatial (y : AxisValidState) (x : AxisValidState)
  | broadcast1x1
  | constAnchor
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Look up the `TileValState` bound to `v` in an association list. -/
def lookupTileState : List (ValueId × TileValState) → ValueId → Option TileValState
  | [], _ => none
  | (k, st) :: rest, v => if k == v then some st else lookupTileState rest v

/-- Intersect two valid intervals sharing `(fullDim, tileDim, origin)`. -/
def intersectAxis (a b : AxisValidState) : AxisValidState :=
  let lo := max a.validLo b.validLo
  let hi := min a.validHi b.validHi
  if lo ≤ hi then { a with validLo := lo, validHi := hi }
  else { a with validLo := a.origin, validHi := a.origin }

/-- Exact forward 1D spatial validity propagation across a zero-padded windowed operator
    (convolution or pooling) with kernel `k`, stride `s`, full/tile leading pad `ptFull`/`ptTile`,
    and phase upsampling factor `up` (`1` for standard conv/pool, `hx`/`vy` for phase-conv). -/
def stepWindowAxis
    (inSt : AxisValidState) (outFullQ outTileQ k s ptFull ptTile up : Nat) :
    Except String AxisValidState := do
  if outFullQ == 0 || outTileQ == 0 || k == 0 || s == 0 || up == 0 then
    throw "verify-tile: zero window parameter"
  if inSt.origin + inSt.tileDim > inSt.fullDim then
    throw s!"verify-tile: tile window [{inSt.origin}, {inSt.origin + inSt.tileDim}) exceeds full dim {inSt.fullDim}"
  if inSt.origin + ptFull < ptTile then
    throw s!"verify-tile: window origin phase underflow (origin={inSt.origin}, ptFull={ptFull}, ptTile={ptTile})"
  let num := inSt.origin + ptFull - ptTile
  if num % s != 0 then
    throw s!"verify-tile: window stride phase misalignment (num={num}, stride={s})"
  let qOff := num / s
  if qOff > outFullQ then
    throw s!"verify-tile: window query origin {qOff} exceeds full output dim {outFullQ}"
  let qTileEnd := min outFullQ (qOff + outTileQ)
  let qValLoRaw : Nat :=
    if inSt.validLo == 0 then 0
    else ceilDiv (inSt.validLo + ptFull) s
  let qValHiRaw : Nat :=
    if inSt.validHi == inSt.fullDim then outFullQ
    else if inSt.validHi + ptFull < k then 0
    else (inSt.validHi + ptFull - k) / s + 1
  let qLo0 := max qOff qValLoRaw
  let qHi0 := min qTileEnd qValHiRaw
  let (qValLo, qValHi) := if qLo0 ≤ qHi0 then (qLo0, qHi0) else (qOff, qOff)
  pure {
    fullDim := outFullQ * up
    tileDim := outTileQ * up
    origin := qOff * up
    validLo := qValLo * up
    validHi := qValHi * up
  }

/-- Check whether two `AxisValidState`s agree on full dim, tile dim, and tile origin. -/
def axisCompat (a b : AxisValidState) : Bool :=
  a.fullDim == b.fullDim && a.tileDim == b.tileDim && a.origin == b.origin

-- ============================================================================
-- 2. Lockstep DAG Node Validation & Receptive-Field Propagation
-- ============================================================================

/-- Validate all inputs of a C-axis `cConcat` node against `env`, ensuring matching channel counts,
    consistent role (all `.spatial` with matching `(fullDim, tileDim, origin)` or all `.broadcast1x1`),
    and returning the intersected output `TileValState`. -/
def validateConcatInputsAux (env : List (ValueId × TileValState))
    (refSt : TileValState) :
    List ValueId → List TensorDims → List TensorDims → Except String TileValState
  | [], [], [] => .ok refSt
  | v :: vs, fd :: fds, td :: tds => do
    if fd.c != td.c then
      throw s!"verify-tile: cConcat channel mismatch on %{v} ({fd.c} != {td.c})"
    let st ← match lookupTileState env v with
      | some s => pure s
      | none => throw s!"verify-tile: cConcat missing state for %{v}"
    match refSt, st with
    | .spatial ry rx, .spatial sy sx =>
      if !axisCompat ry sy || !axisCompat rx sx then
        throw s!"verify-tile: cConcat spatial origin/dim mismatch on %{v}"
      if fd.h != sy.fullDim || fd.w != sx.fullDim || td.h != sy.tileDim || td.w != sx.tileDim then
        throw s!"verify-tile: cConcat input dims mismatch on %{v}"
      validateConcatInputsAux env (.spatial (intersectAxis ry sy) (intersectAxis rx sx)) vs fds tds
    | .broadcast1x1, .broadcast1x1 =>
      if fd.h != 1 || fd.w != 1 || td.h != 1 || td.w != 1 then
        throw s!"verify-tile: cConcat broadcast1x1 dims mismatch on %{v}"
      validateConcatInputsAux env .broadcast1x1 vs fds tds
    | _, _ =>
      throw s!"verify-tile: cConcat mixed or unsupported input role on %{v}"
  | _, _, _ => throw "verify-tile: cConcat input list length mismatch"

/-- Validate the non-empty input list of a C-axis `cConcat` node. -/
def validateConcatInputs (env : List (ValueId × TileValState))
    (inIds : List ValueId) (fDims tDims : List TensorDims) : Except String TileValState :=
  match inIds, fDims, tDims with
  | v :: vs, fd :: fds, td :: tds => do
    if fd.c != td.c then
      throw s!"verify-tile: cConcat channel mismatch on %{v} ({fd.c} != {td.c})"
    let st ← match lookupTileState env v with
      | some s => pure s
      | none => throw s!"verify-tile: cConcat missing state for %{v}"
    match st with
    | .spatial sy sx =>
      if fd.h != sy.fullDim || fd.w != sx.fullDim || td.h != sy.tileDim || td.w != sx.tileDim then
        throw s!"verify-tile: cConcat input dims mismatch on %{v}"
      validateConcatInputsAux env (.spatial sy sx) vs fds tds
    | .broadcast1x1 =>
      if fd.h != 1 || fd.w != 1 || td.h != 1 || td.w != 1 then
        throw s!"verify-tile: cConcat broadcast1x1 dims mismatch on %{v}"
      validateConcatInputsAux env .broadcast1x1 vs fds tds
    | .constAnchor =>
      throw s!"verify-tile: cConcat cannot consume constAnchor %{v}"
  | _, _, _ => throw "verify-tile: cConcat has empty or mismatched input lists"

/-- Validate one lockstep pair `(fNd, tNd)` of full-frame and tile `DagAneNode`s and extend `env`
    with the output's exact `TileValState`. -/
def validateTileNodePair (env : List (ValueId × TileValState)) (fNd tNd : DagAneNode) :
    Except String (List (ValueId × TileValState)) :=
  match fNd, tNd with
  | .unary fIn fOut fD fOp, .unary tIn tOut tD tOp => do
    if fIn != tIn || fOut != tOut || decide (fOp ≠ tOp) || fD.c != tD.c then
      throw s!"verify-tile: unary node mismatch (full %{fOut} vs tile %{tOut})"
    let inSt ← match lookupTileState env fIn with
      | some s => pure s
      | none => throw s!"verify-tile: unary %{fOut} missing state for input %{fIn}"
    match inSt with
    | .spatial ySt xSt =>
      if fD.h != ySt.fullDim || fD.w != xSt.fullDim || tD.h != ySt.tileDim || tD.w != xSt.tileDim then
        throw s!"verify-tile: unary %{fOut} spatial dims mismatch"
      pure ((fOut, .spatial ySt xSt) :: env)
    | .broadcast1x1 =>
      if fD.h != 1 || fD.w != 1 || tD.h != 1 || tD.w != 1 then
        throw s!"verify-tile: unary %{fOut} broadcast1x1 dims mismatch"
      pure ((fOut, .broadcast1x1) :: env)
    | .constAnchor =>
      throw s!"verify-tile: unary %{fOut} cannot consume constAnchor"

  | .binary fX fZ fOut fxD fzD foD fOp fRev, .binary tX tZ tOut txD tzD toD tOp tRev => do
    if fX != tX || fZ != tZ || fOut != tOut || decide (fOp ≠ tOp) || fRev != tRev ||
       fxD.c != txD.c || fzD.c != tzD.c || foD.c != toD.c then
      throw s!"verify-tile: binary node mismatch (full %{fOut} vs tile %{tOut})"
    let xSt ← match lookupTileState env fX with
      | some s => pure s
      | none => throw s!"verify-tile: binary %{fOut} missing state for lhs %{fX}"
    let zSt ← match lookupTileState env fZ with
      | some s => pure s
      | none => throw s!"verify-tile: binary %{fOut} missing state for rhs %{fZ}"
    match xSt, zSt with
    | .spatial y0 x0, .spatial y1 x1 =>
      if !axisCompat y0 y1 || !axisCompat x0 x1 then
        throw s!"verify-tile: binary %{fOut} spatial branch mismatch"
      if fxD.h != y0.fullDim || fxD.w != x0.fullDim || fzD.h != y1.fullDim || fzD.w != x1.fullDim ||
         foD.h != y0.fullDim || foD.w != x0.fullDim ||
         txD.h != y0.tileDim || txD.w != x0.tileDim || tzD.h != y1.tileDim || tzD.w != x1.tileDim ||
         toD.h != y0.tileDim || toD.w != x0.tileDim then
        throw s!"verify-tile: binary %{fOut} spatial dims mismatch"
      pure ((fOut, .spatial (intersectAxis y0 y1) (intersectAxis x0 x1)) :: env)
    | .spatial y0 x0, .broadcast1x1 =>
      if fxD.h != y0.fullDim || fxD.w != x0.fullDim || fzD.h != 1 || fzD.w != 1 ||
         foD.h != y0.fullDim || foD.w != x0.fullDim ||
         txD.h != y0.tileDim || txD.w != x0.tileDim || tzD.h != 1 || tzD.w != 1 ||
         toD.h != y0.tileDim || toD.w != x0.tileDim then
        throw s!"verify-tile: binary %{fOut} spatial+broadcast1x1 dims mismatch"
      pure ((fOut, .spatial y0 x0) :: env)
    | .broadcast1x1, .spatial y1 x1 =>
      if fxD.h != 1 || fxD.w != 1 || fzD.h != y1.fullDim || fzD.w != x1.fullDim ||
         foD.h != y1.fullDim || foD.w != x1.fullDim ||
         txD.h != 1 || txD.w != 1 || tzD.h != y1.tileDim || tzD.w != x1.tileDim ||
         toD.h != y1.tileDim || toD.w != x1.tileDim then
        throw s!"verify-tile: binary %{fOut} broadcast1x1+spatial dims mismatch"
      pure ((fOut, .spatial y1 x1) :: env)
    | .broadcast1x1, .broadcast1x1 =>
      if fxD.h != 1 || fxD.w != 1 || fzD.h != 1 || fzD.w != 1 ||
         foD.h != 1 || foD.w != 1 ||
         txD.h != 1 || txD.w != 1 || tzD.h != 1 || tzD.w != 1 ||
         toD.h != 1 || toD.w != 1 then
        throw s!"verify-tile: binary %{fOut} broadcast1x1 dims mismatch"
      pure ((fOut, .broadcast1x1) :: env)
    | _, _ =>
      throw s!"verify-tile: binary %{fOut} cannot consume constAnchor"

  | .neConv fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fDw fW fB fAct fHx fVy fEp,
    .neConv tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tDw tW tB tAct tHx tVy tEp => do
    if fIn != tIn || fOut != tOut ||
       fInD.c != tInD.c || fOutD.c != tOutD.c ||
       fKh != tKh || fKw != tKw || fSy != tSy || fSx != tSx ||
       fDw != tDw || fW != tW || fB != tB || decide (fAct ≠ tAct) ||
       fHx != tHx || fVy != tVy || fEp != false || tEp != false then
      throw s!"verify-tile: neConv parameter/weight/bias mismatch on %{fOut}"
    let inSt ← match lookupTileState env fIn with
      | some s => pure s
      | none => throw s!"verify-tile: neConv %{fOut} missing state for input %{fIn}"
    match inSt with
    | .spatial yIn xIn =>
      if fInD.h != yIn.fullDim || fInD.w != xIn.fullDim ||
         tInD.h != yIn.tileDim || tInD.w != xIn.tileDim then
        throw s!"verify-tile: neConv %{fOut} input spatial dims mismatch"
      if fOutD.h % fVy != 0 || fOutD.w % fHx != 0 || tOutD.h % fVy != 0 || tOutD.w % fHx != 0 then
        throw s!"verify-tile: neConv %{fOut} phase divisibility failure"
      let yOut ← stepWindowAxis yIn (fOutD.h / fVy) (tOutD.h / fVy) fKh fSy fPt tPt fVy
      let xOut ← stepWindowAxis xIn (fOutD.w / fHx) (tOutD.w / fHx) fKw fSx fPl tPl fHx
      pure ((fOut, .spatial yOut xOut) :: env)
    | .constAnchor =>
      if fKh != 1 || fKw != 1 || fSy != 1 || fSx != 1 ||
         fPt != 0 || fPl != 0 || tPt != 0 || tPl != 0 ||
         fHx != 1 || fVy != 1 || fDw != false ||
         fInD.h != 1 || fInD.w != 1 || tInD.h != 1 || tInD.w != 1 ||
         fOutD.h != 1 || fOutD.w != 1 || tOutD.h != 1 || tOutD.w != 1 ||
         !fW.all (fun w => (w &&& 0x7fff) == 0) then
        throw s!"verify-tile: neConv %{fOut} on constAnchor must be 1x1 all-zero-weight const_gen"
      pure ((fOut, .broadcast1x1) :: env)
    | .broadcast1x1 =>
      if fKh != 1 || fKw != 1 || fSy != 1 || fSx != 1 ||
         fPt != 0 || fPl != 0 || tPt != 0 || tPl != 0 ||
         fHx != 1 || fVy != 1 ||
         fInD.h != 1 || fInD.w != 1 || tInD.h != 1 || tInD.w != 1 ||
         fOutD.h != 1 || fOutD.w != 1 || tOutD.h != 1 || tOutD.w != 1 then
        throw s!"verify-tile: neConv %{fOut} on broadcast1x1 must be 1x1 stride-1 unpadded"
      pure ((fOut, .broadcast1x1) :: env)

  | .neConvQuant fIn fOut fInD fOutD fKh fKw fPt fPl fQW fB fAct,
    .neConvQuant tIn tOut tInD tOutD tKh tKw tPt tPl tQW tB tAct => do
    if fIn != tIn || fOut != tOut ||
       fInD.c != tInD.c || fOutD.c != tOutD.c ||
       fKh != tKh || fKw != tKw ||
       decide (fQW ≠ tQW) || fB != tB || decide (fAct ≠ tAct) then
      throw s!"verify-tile: neConvQuant parameter/weight/bias mismatch on %{fOut}"
    let inSt ← match lookupTileState env fIn with
      | some s => pure s
      | none => throw s!"verify-tile: neConvQuant %{fOut} missing state for input %{fIn}"
    match inSt with
    | .spatial yIn xIn =>
      if fInD.h != yIn.fullDim || fInD.w != xIn.fullDim ||
         tInD.h != yIn.tileDim || tInD.w != xIn.tileDim then
        throw s!"verify-tile: neConvQuant %{fOut} input spatial dims mismatch"
      let yOut ← stepWindowAxis yIn fOutD.h tOutD.h fKh 1 fPt tPt 1
      let xOut ← stepWindowAxis xIn fOutD.w tOutD.w fKw 1 fPl tPl 1
      pure ((fOut, .spatial yOut xOut) :: env)
    | _ =>
      throw s!"verify-tile: neConvQuant %{fOut} requires spatial input"

  | .pePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind,
    .pePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind => do
    if fIn != tIn || fOut != tOut ||
       fInD.c != tInD.c || fOutD.c != tOutD.c ||
       fKh != tKh || fKw != tKw || fSy != tSy || fSx != tSx || decide (fKind ≠ tKind) then
      throw s!"verify-tile: pePool parameter mismatch on %{fOut}"
    let inSt ← match lookupTileState env fIn with
      | some s => pure s
      | none => throw s!"verify-tile: pePool %{fOut} missing state for input %{fIn}"
    match inSt with
    | .spatial yIn xIn =>
      if fInD.h != yIn.fullDim || fInD.w != xIn.fullDim ||
         tInD.h != yIn.tileDim || tInD.w != xIn.tileDim then
        throw s!"verify-tile: pePool %{fOut} input spatial dims mismatch"
      let yOut ← stepWindowAxis yIn fOutD.h tOutD.h fKh fSy fPt tPt 1
      let xOut ← stepWindowAxis xIn fOutD.w tOutD.w fKw fSx fPl tPl 1
      pure ((fOut, .spatial yOut xOut) :: env)
    | _ =>
      throw s!"verify-tile: pePool %{fOut} requires spatial input"

  | .nePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind,
    .nePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind => do
    if fIn != tIn || fOut != tOut ||
       fInD.c != tInD.c || fOutD.c != tOutD.c ||
       fKh != tKh || fKw != tKw || fSy != tSy || fSx != tSx || decide (fKind ≠ tKind) then
      throw s!"verify-tile: nePool parameter mismatch on %{fOut}"
    let inSt ← match lookupTileState env fIn with
      | some s => pure s
      | none => throw s!"verify-tile: nePool %{fOut} missing state for input %{fIn}"
    match inSt with
    | .spatial yIn xIn =>
      if fInD.h != yIn.fullDim || fInD.w != xIn.fullDim ||
         tInD.h != yIn.tileDim || tInD.w != xIn.tileDim then
        throw s!"verify-tile: nePool %{fOut} input spatial dims mismatch"
      let yOut ← stepWindowAxis yIn fOutD.h tOutD.h fKh fSy fPt tPt 1
      let xOut ← stepWindowAxis xIn fOutD.w tOutD.w fKw fSx fPl tPl 1
      pure ((fOut, .spatial yOut xOut) :: env)
    | _ =>
      throw s!"verify-tile: nePool %{fOut} requires spatial input"

  | .cSlice fIn fOut fInD fOutD fC0, .cSlice tIn tOut tInD tOutD tC0 => do
    if fIn != tIn || fOut != tOut || fC0 != tC0 || fInD.c != tInD.c || fOutD.c != tOutD.c then
      throw s!"verify-tile: cSlice mismatch on %{fOut}"
    let inSt ← match lookupTileState env fIn with
      | some s => pure s
      | none => throw s!"verify-tile: cSlice %{fOut} missing state for input %{fIn}"
    match inSt with
    | .spatial ySt xSt =>
      if fInD.h != ySt.fullDim || fInD.w != xSt.fullDim ||
         fOutD.h != ySt.fullDim || fOutD.w != xSt.fullDim ||
         tInD.h != ySt.tileDim || tInD.w != xSt.tileDim ||
         tOutD.h != ySt.tileDim || tOutD.w != xSt.tileDim then
        throw s!"verify-tile: cSlice %{fOut} spatial dims mismatch"
      pure ((fOut, .spatial ySt xSt) :: env)
    | .broadcast1x1 =>
      if fInD.h != 1 || fInD.w != 1 || fOutD.h != 1 || fOutD.w != 1 ||
         tInD.h != 1 || tInD.w != 1 || tOutD.h != 1 || tOutD.w != 1 then
        throw s!"verify-tile: cSlice %{fOut} broadcast1x1 dims mismatch"
      pure ((fOut, .broadcast1x1) :: env)
    | .constAnchor =>
      throw s!"verify-tile: cSlice %{fOut} cannot consume constAnchor"

  | .cConcat fIns fOut fInDs fOutD, .cConcat tIns tOut tInDs tOutD => do
    if fIns != tIns || fOut != tOut || fOutD.c != tOutD.c then
      throw s!"verify-tile: cConcat mismatch on %{fOut}"
    let outSt ← validateConcatInputs env fIns fInDs tInDs
    match outSt with
    | .spatial ySt xSt =>
      if fOutD.h != ySt.fullDim || fOutD.w != xSt.fullDim ||
         tOutD.h != ySt.tileDim || tOutD.w != xSt.tileDim then
        throw s!"verify-tile: cConcat %{fOut} output spatial dims mismatch"
      pure ((fOut, .spatial ySt xSt) :: env)
    | .broadcast1x1 =>
      if fOutD.h != 1 || fOutD.w != 1 || tOutD.h != 1 || tOutD.w != 1 then
        throw s!"verify-tile: cConcat %{fOut} broadcast1x1 output dims mismatch"
      pure ((fOut, .broadcast1x1) :: env)
    | .constAnchor =>
      throw s!"verify-tile: cConcat %{fOut} produced constAnchor"

  | .neChannelReduce fIn fOut fInD fOutD fKind, .neChannelReduce tIn tOut tInD tOutD tKind => do
    if fIn != tIn || fOut != tOut || decide (fKind ≠ tKind) || fInD.c != tInD.c || fOutD.c != tOutD.c then
      throw s!"verify-tile: neChannelReduce mismatch on %{fOut}"
    let inSt ← match lookupTileState env fIn with
      | some s => pure s
      | none => throw s!"verify-tile: neChannelReduce %{fOut} missing state for input %{fIn}"
    match inSt with
    | .spatial ySt xSt =>
      if fInD.h != ySt.fullDim || fInD.w != xSt.fullDim ||
         fOutD.h != ySt.fullDim || fOutD.w != xSt.fullDim ||
         tInD.h != ySt.tileDim || tInD.w != xSt.tileDim ||
         tOutD.h != ySt.tileDim || tOutD.w != xSt.tileDim then
        throw s!"verify-tile: neChannelReduce %{fOut} spatial dims mismatch"
      pure ((fOut, .spatial ySt xSt) :: env)
    | .broadcast1x1 =>
      if fInD.h != 1 || fInD.w != 1 || fOutD.h != 1 || fOutD.w != 1 ||
         tInD.h != 1 || tInD.w != 1 || tOutD.h != 1 || tOutD.w != 1 then
        throw s!"verify-tile: neChannelReduce %{fOut} broadcast1x1 dims mismatch"
      pure ((fOut, .broadcast1x1) :: env)
    | .constAnchor =>
      throw s!"verify-tile: neChannelReduce %{fOut} cannot consume constAnchor"

  | .constAnchor fIn fOut fInD, .constAnchor tIn tOut tInD => do
    if fIn != tIn || fOut != tOut || fInD.c != tInD.c then
      throw s!"verify-tile: constAnchor mismatch on %{fOut}"
    match lookupTileState env fIn with
    | some _ => pure ((fOut, .constAnchor) :: env)
    | none => throw s!"verify-tile: constAnchor %{fOut} missing state for input %{fIn}"

  | _, _ =>
    throw s!"verify-tile: unsupported or mismatched node pair (full %{fNd.outId} vs tile %{tNd.outId})"

/-- Walk full-frame and tile `DagAneNode` lists in lockstep, validating node equivalence and
    propagating 2D spatial validity states. -/
def validateTileNodes (env : List (ValueId × TileValState)) :
    List DagAneNode → List DagAneNode → Except String (List (ValueId × TileValState))
  | [], [] => .ok env
  | fNd :: fRest, tNd :: tRest => do
    let env' ← validateTileNodePair env fNd tNd
    validateTileNodes env' fRest tRest
  | _, _ => throw "verify-tile: node count mismatch between full program and tile program"

/-- Verify that every logical output `o` of the graph is `.spatial` in `env` with exact
    full/tile dims, crop alignment `origin + crop == out0`, and exact valid interval coverage
    `validLo ≤ out0` and `out0 + outDim ≤ validHi`. -/
def validateTileOutputsCovered
    (env : List (ValueId × TileValState)) (p : CompiledTileProgram) (t : TilePlacement)
    (fullOutH fullOutW : Nat) : List DagAneOutput → Except String Unit
  | [] => .ok ()
  | o :: rest => do
    let st ← match lookupTileState env o.id with
      | some s => pure s
      | none => throw s!"verify-tile: tile '{t.name}' missing output %{o.id} state"
    match st with
    | .spatial outY outX =>
      if outY.fullDim != fullOutH || outX.fullDim != fullOutW ||
         outY.tileDim != p.outH || outX.tileDim != p.outW then
        throw s!"verify-tile: tile '{t.name}' output %{o.id} spatial dims mismatch"
      if outY.origin + t.cropY != t.outY0 || outX.origin + t.cropX != t.outX0 then
        throw s!"verify-tile: tile '{t.name}' output %{o.id} crop/origin mismatch (origin=({outY.origin},{outX.origin}), crop=({t.cropY},{t.cropX}), out0=({t.outY0},{t.outX0}))"
      if outY.validLo > t.outY0 || t.outY0 + t.outH > outY.validHi then
        throw s!"verify-tile: tile '{t.name}' output %{o.id} Y target [{t.outY0},{t.outY0 + t.outH}) outside valid [{outY.validLo},{outY.validHi})"
      if outX.validLo > t.outX0 || t.outX0 + t.outW > outX.validHi then
        throw s!"verify-tile: tile '{t.name}' output %{o.id} X target [{t.outX0},{t.outX0 + t.outW}) outside valid [{outX.validLo},{outX.validHi})"
      validateTileOutputsCovered env p t fullOutH fullOutW rest
    | _ =>
      throw s!"verify-tile: tile '{t.name}' output %{o.id} is not spatial"

-- ============================================================================
-- 3. Exact 2D Output Partition Validation
-- ============================================================================

/-- `true` iff two output rectangles are disjoint. -/
def rectsDisjoint (a b : TilePlacement) : Bool :=
  a.outY0 + a.outH ≤ b.outY0 ||
  b.outY0 + b.outH ≤ a.outY0 ||
  a.outX0 + a.outW ≤ b.outX0 ||
  b.outX0 + b.outW ≤ a.outX0

/-- `true` iff `a` is disjoint from every tile in `rest`. -/
def checkDisjointFrom (a : TilePlacement) : List TilePlacement → Bool
  | [] => true
  | b :: rest => rectsDisjoint a b && checkDisjointFrom a rest

/-- `true` iff all tiles in `tiles` are pairwise disjoint. -/
def checkPairwiseDisjoint : List TilePlacement → Bool
  | [] => true
  | a :: rest => checkDisjointFrom a rest && checkPairwiseDisjoint rest

/-- `true` iff every tile has positive `(outH, outW)` and lies within `[0, fullOutH) × [0, fullOutW)`. -/
def checkRectsInBounds (fullOutH fullOutW : Nat) : List TilePlacement → Bool
  | [] => true
  | t :: rest =>
    0 < t.outH && 0 < t.outW &&
    t.outY0 + t.outH ≤ fullOutH &&
    t.outX0 + t.outW ≤ fullOutW &&
    checkRectsInBounds fullOutH fullOutW rest

/-- Total pixel area covered by `tiles`. -/
def sumTileAreas : List TilePlacement → Nat
  | [] => 0
  | t :: rest => t.outH * t.outW + sumTileAreas rest

/-- Validate that `tiles` form an exact, disjoint, complete partition of `[0, fullOutH) × [0, fullOutW)`. -/
def validateOutputPartition (fullOutH fullOutW : Nat) (tiles : Array TilePlacement) :
    Except String Unit := do
  if tiles.isEmpty then
    throw "verify-tile: tile list is empty"
  let ts := tiles.toList
  if !checkRectsInBounds fullOutH fullOutW ts then
    throw s!"verify-tile: tile output rectangle out of bounds or empty for {fullOutH}x{fullOutW}"
  if !checkPairwiseDisjoint ts then
    throw "verify-tile: overlapping tile output rectangles detected"
  if sumTileAreas ts != fullOutH * fullOutW then
    throw s!"verify-tile: tile area sum {sumTileAreas ts} != full output area {fullOutH * fullOutW} (uncovered pixels)"
  pure ()

-- ============================================================================
-- 4. Structural `HwxInfo` Equality & Machine Output Slot Validation
-- ============================================================================

/-- Structural equality on `List` parameterized by element comparator `eq`. -/
def listEqBy {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listEqBy eq as bs
  | _, _ => false

/-- Structural equality on `Array` parameterized by element comparator `eq`. -/
def arrayEqBy {α : Type} (eq : α → α → Bool) (a b : Array α) : Bool :=
  listEqBy eq a.toList b.toList

/-- Structural equality on `SectionInfo`. -/
def sectionInfoEq (a b : SectionInfo) : Bool :=
  a.ordinal == b.ordinal &&
  a.sectName == b.sectName &&
  a.segName == b.segName &&
  a.addr == b.addr &&
  a.size == b.size &&
  a.offset == b.offset &&
  a.align == b.align &&
  a.reloff == b.reloff &&
  a.nreloc == b.nreloc &&
  a.flags == b.flags

/-- Structural equality on `Option SectionInfo`. -/
def optSectionInfoEq : Option SectionInfo → Option SectionInfo → Bool
  | none, none => true
  | some a, some b => sectionInfoEq a b
  | _, _ => false

/-- Structural equality on `SurfaceDirection`. -/
def surfaceDirectionEq : SurfaceDirection → SurfaceDirection → Bool
  | .input, .input => true
  | .output, .output => true
  | _, _ => false

/-- Structural equality on `ValidatedSurface`. -/
def validatedSurfaceEq (a b : ValidatedSurface) : Bool :=
  a.shortName == b.shortName &&
  a.symbolName == b.symbolName &&
  surfaceDirectionEq a.direction b.direction &&
  a.n == b.n &&
  a.channels == b.channels &&
  a.height == b.height &&
  a.width == b.width &&
  a.rowStride == b.rowStride &&
  a.planeStride == b.planeStride &&
  a.batchStride == b.batchStride &&
  a.span == b.span &&
  sectionInfoEq a.sect b.sect &&
  a.vmSize == b.vmSize

/-- Structural equality on `TaskStreamInfo`. -/
def taskStreamInfoEq (a b : TaskStreamInfo) : Bool :=
  a.prologue == b.prologue &&
  a.taskCount == b.taskCount &&
  a.recordCount == b.recordCount &&
  a.recordLimit == b.recordLimit &&
  a.barSlots == b.barSlots &&
  a.payloadSites == b.payloadSites

/-- Structural equality on `HwxInfo` covering all 19 fields (used to bind `compiled.info` to
    `validateHwx compiled.hwx` with an exact Leibniz equality soundness proof). -/
def hwxInfoEq (a b : HwxInfo) : Bool :=
  a.target == b.target &&
  sectionInfoEq a.textSection b.textSection &&
  sectionInfoEq a.constSection b.constSection &&
  optSectionInfoEq a.kernelSection b.kernelSection &&
  optSectionInfoEq a.scratchSection b.scratchSection &&
  a.scratchVmSize == b.scratchVmSize &&
  a.scratchUsable == b.scratchUsable &&
  arrayEqBy validatedSurfaceEq a.surfaces b.surfaces &&
  a.programDescOffset == b.programDescOffset &&
  a.programDescSize == b.programDescSize &&
  a.programDescBytes.data == b.programDescBytes.data &&
  a.barTableOffset == b.barTableOffset &&
  taskStreamInfoEq a.taskStream b.taskStream &&
  a.records == b.records &&
  a.workHint == b.workHint &&
  a.relocCount == b.relocCount &&
  a.relocPatchOffsets == b.relocPatchOffsets &&
  a.ident == b.ident &&
  a.noteVersion == b.noteVersion

/-- Validate that `p.compiled.machine.inputSurfaces` contains exactly 1 input surface with `N = 1`
    and exact `(C, H, W, rowStride, planeStride, batchStride)` matching `tileIn` (matching
    `internal/ane/tiled.go` surface checks). -/
def validateMachineInputSurfaces (tileIn : DagAneInput) (inSurfs : Array SurfaceSpec) :
    Except String Unit := do
  if inSurfs.size != 1 then
    throw s!"verify-tile: expected 1 machine input surface, got {inSurfs.size}"
  let s := inSurfs[0]!
  if s.direction != .input then
    throw s!"verify-tile: machine input surface '{s.symbolName}' has non-input direction"
  if s.n != 1 then
    throw s!"verify-tile: machine input surface '{s.symbolName}' batch dimension N={s.n} != 1"
  if s.channels.toNat != tileIn.dims.c || s.height.toNat != tileIn.dims.h || s.width.toNat != tileIn.dims.w ||
     s.rowStride.toNat != surfRow tileIn.dims || s.planeStride.toNat != surfPlane tileIn.dims ||
     s.batchStride.toNat != surfSpan tileIn.dims then
    throw s!"verify-tile: machine input surface '{s.symbolName}' layout mismatch"

/-- Validate that `p.compiled.machine.outputSurfaces` contains exactly 1 ABI v3 output surface with
    `N = 1` (matching `internal/ane/tiled.go` surface checks). -/
def validateMachineOutputSurfaces (outSurfs : Array SurfaceSpec) : Except String Unit := do
  if outSurfs.size != 1 then
    throw s!"verify-tile: expected 1 machine output surface, got {outSurfs.size}"
  let s := outSurfs[0]!
  if s.direction != .output then
    throw s!"verify-tile: machine output surface '{s.symbolName}' has non-output direction"
  if s.n != 1 then
    throw s!"verify-tile: machine output surface '{s.symbolName}' batch dimension N={s.n} != 1"

/-- Validate that every HWX surface in `parsedInfo.surfaces` has batch dimension `N = 1`. -/
def validateHwxSurfacesBatch1 : List ValidatedSurface → Except String Unit
  | [] => .ok ()
  | s :: rest => do
    if s.n != 1 then
      throw s!"verify-tile: HWX surface '{s.symbolName}' batch dimension N={s.n} != 1"
    validateHwxSurfacesBatch1 rest

/-- Pre-extraction fail-closed check on `prog.graph`: require exactly 1 input with batch `N = 1`
    and non-empty outputs (parity with `internal/ane/tiled.go`). -/
def validateGraphInputsAndBatch1 (prog : AneProgram) : Except String Unit := do
  if prog.graph.inputs.isEmpty then
    throw "verify-tile: full program has 0 inputs"
  if prog.graph.inputs.size != 1 then
    throw s!"verify-tile: expected 1 graph input, got {prog.graph.inputs.size}"
  if prog.graph.outputs.isEmpty then
    throw "verify-tile: full program has 0 outputs"
  match prog.graph.inputs[0]? with
  | some (_, _, ty) =>
    if ty.shape.size == 4 && ty.shape[0]! != 1 then
      throw s!"verify-tile: full program input batch dimension N={ty.shape[0]!} != 1"
  | none => throw "verify-tile: full program has 0 inputs"

/-- Validate that `p.compiled.machine.outputs` matches `tileDesc.outputs` in count, 4D shape,
    cumulative packed byte offset (`packedOutOffset`), byte size (`surfSpan`), row stride
    (`surfRow`), and plane stride (`surfPlane`). -/
def validateMachineOutputs (accOff : Nat) :
    List DagAneOutput → List OutputSlot → Except String Unit
  | [], [] => .ok ()
  | o :: os, slot :: slots => do
    let d := o.dims
    let expShape : Shape4D := { n := 1, c := d.c, h := d.h, w := d.w }
    let expRow := surfRow d
    let expPlane := surfPlane d
    let expSpan := surfSpan d
    if slot.shape != expShape || slot.byteOffset != accOff || slot.byteSize != expSpan ||
       slot.rowStride != expRow || slot.planeStride != expPlane then
      throw s!"verify-tile: machine output slot '{slot.name}' mismatch (off={slot.byteOffset} vs {accOff}, size={slot.byteSize} vs {expSpan})"
    validateMachineOutputs (accOff + expSpan) os slots
  | _, _ => throw "verify-tile: machine output slot count mismatch"

-- ============================================================================
-- 5. Per-Program HWX Binding & Full `SpatialTiledProgram` Validation
-- ============================================================================

/-- Check that all logical outputs of `fullDesc` share `(fullOutH, fullOutW)` and return the sum
    of their channel counts. -/
def validateFullOutputsSpatial (fullOutH fullOutW : Nat) : List DagAneOutput → Except String Nat
  | [] => .ok 0
  | o :: rest => do
    if o.dims.h != fullOutH || o.dims.w != fullOutW then
      throw s!"verify-tile: full output %{o.id} spatial dims ({o.dims.h}x{o.dims.w}) != ({fullOutH}x{fullOutW})"
    let restC ← validateFullOutputsSpatial fullOutH fullOutW rest
    pure (o.dims.c + restC)

/-- Check that `tileOuts` matches `fullOuts` in IDs and channels, with spatial dims `(pOutH, pOutW)`. -/
def validateTileProgramOutputs (pOutH pOutW : Nat) :
    List DagAneOutput → List DagAneOutput → Except String Unit
  | [], [] => .ok ()
  | fo :: fRest, to :: tRest => do
    if fo.id != to.id || fo.dims.c != to.dims.c || to.dims.h != pOutH || to.dims.w != pOutW then
      throw s!"verify-tile: tile program output %{to.id} mismatch against full output %{fo.id}"
    validateTileProgramOutputs pOutH pOutW fRest tRest
  | _, _ => throw "verify-tile: tile program output count mismatch"

/-- Validate one unique compiled tile program `p` against `prog`/`fullDesc` and cryptographically /
    structurally bind `p.tileProgram` to `p.compiled.hwx` by independently parsing
    `parsedInfo ← validateHwx p.compiled.hwx`, verifying `hwxInfoEq parsedInfo p.compiled.info`,
    enforcing chip target match `parsedInfo.target == prog.graph.target`, validating
    `p.compiled.machine.{inputSurfaces,outputSurfaces,outputs}` and HWX `N = 1` surfaces, and
    running `verifyHwxTasksWithFootprints`, donation/scratch/matmul checks, and strict DAG-to-HWX
    translation validation against `parsedInfo`. -/
def validateCompiledTileProgram
    (prog : AneProgram) (fullDesc : MultiDagAneDesc) (idx : Nat) (p : CompiledTileProgram) :
    Except String MultiDagAneDesc := do
  if p.programIdx != idx then
    throw s!"verify-tile: program[{idx}] has programIdx={p.programIdx} != {idx}"
  if p.inH == 0 || p.inW == 0 || p.outH == 0 || p.outW == 0 then
    throw s!"verify-tile: program '{p.name}' has zero spatial dimension"
  if p.tileProgram.graph.target != prog.graph.target then
    throw s!"verify-tile: program '{p.name}' tileProgram target mismatch"
  if !p.tileProgram.donations.isEmpty then
    throw s!"verify-tile: program '{p.name}' must not carry buffer donations"
  if p.tileProgram.graph.inputs.isEmpty then
    throw s!"verify-tile: program '{p.name}' has 0 inputs"
  if p.tileProgram.graph.inputs.size != 1 then
    throw s!"verify-tile: program '{p.name}' expected 1 input, got {p.tileProgram.graph.inputs.size}"
  let tileDesc ← match extractMultiDagAne? p.tileProgram with
    | some d => pure d
    | none => throw s!"verify-tile: program '{p.name}' tileProgram is outside MultiDagAneProgram"
  if tileDesc.inputs.size != 1 then
    throw s!"verify-tile: program '{p.name}' expected 1 input, got {tileDesc.inputs.size}"
  if !tileDesc.staticInputs.isEmpty then
    throw s!"verify-tile: program '{p.name}' bundled static constant inputs are not supported in spatial tiling"
  let fullIn ← match fullDesc.inputs[0]? with
    | some x => pure x
    | none => throw "verify-tile: full program has no inputs"
  let tileIn ← match tileDesc.inputs[0]? with
    | some x => pure x
    | none => throw s!"verify-tile: program '{p.name}' has no inputs"
  if tileIn.id != fullIn.id || tileIn.dims.c != fullIn.dims.c ||
     tileIn.dims.h != p.inH || tileIn.dims.w != p.inW then
    throw s!"verify-tile: program '{p.name}' input descriptor mismatch"
  validateTileProgramOutputs p.outH p.outW fullDesc.outputs.toList tileDesc.outputs.toList
  validateMachineInputSurfaces tileIn p.compiled.machine.inputSurfaces
  validateMachineOutputSurfaces p.compiled.machine.outputSurfaces
  validateMachineOutputs 0 tileDesc.outputs.toList p.compiled.machine.outputs.toList
  if tileDesc.needsInputNeNorm != fullDesc.needsInputNeNorm then
    throw s!"verify-tile: program '{p.name}' needsInputNeNorm mismatch"

  -- Independently parse HWX bytes and bind `p.compiled.info` + chip target to `parsedInfo`
  let parsedInfo ← validateHwx p.compiled.hwx
  if !hwxInfoEq parsedInfo p.compiled.info then
    throw s!"verify-tile: program '{p.name}' compiled.info does not match validateHwx(hwx)"
  if parsedInfo.target != prog.graph.target then
    throw s!"verify-tile: program '{p.name}' HWX target {parsedInfo.target.name} != program target {prog.graph.target.name}"
  validateHwxSurfacesBatch1 parsedInfo.surfaces.toList

  -- Independent TCB HWX verification + strict HWX-to-AneProgram translation validation on `parsedInfo`
  let _ ← verifyHwxTasksWithFootprints p.compiled.hwx parsedInfo true
  validateDonationsHwxRaw p.tileProgram p.compiled.hwx parsedInfo
    (p.compiled.machine.donations.map fun d => (d.inputSurfIdx, d.outputSurfIdx))
  validateScratchDepDistFresh p.compiled.hwx parsedInfo
  validateNeMatmulKeepLive p.compiled.hwx parsedInfo
  if p.aneProgram.stripCount == 1 then
    validateMultiDagHwx p.tileProgram p.compiled.hwx parsedInfo true
  else if p.aneProgram.stripAxis == 2 && p.aneProgram.stripCount > 1 then
    validateMultiStripDagHwx p.tileProgram p.aneProgram p.compiled.hwx parsedInfo true
  else if p.aneProgram.stripAxis == 3 && p.aneProgram.stripCount > 1 then
    validateWStripDagHwx p.tileProgram p.aneProgram p.compiled.hwx parsedInfo true
  else
    throw s!"verify-tile: program '{p.name}' unsupported strip configuration (axis={p.aneProgram.stripAxis}, count={p.aneProgram.stripCount})"
  pure tileDesc

/-- Validate all unique compiled tile programs in order, returning their extracted `MultiDagAneDesc`s. -/
def validateAllTilePrograms
    (prog : AneProgram) (fullDesc : MultiDagAneDesc) (idx : Nat) :
    List CompiledTileProgram → Except String (List MultiDagAneDesc)
  | [] => .ok []
  | p :: rest => do
    let d ← validateCompiledTileProgram prog fullDesc idx p
    let ds ← validateAllTilePrograms prog fullDesc (idx + 1) rest
    pure (d :: ds)

/-- Validate one concrete tile placement `t` against `fullDesc` and its referenced compiled program. -/
def validateOneTile
    (fullDesc : MultiDagAneDesc) (programs : Array CompiledTileProgram)
    (tileDescs : Array MultiDagAneDesc) (fullOutH fullOutW : Nat)
    (t : TilePlacement) : Except String Unit := do
  let p ← match programs[t.programIdx]? with
    | some p => pure p
    | none => throw s!"verify-tile: tile '{t.name}' programIdx {t.programIdx} out of bounds ({programs.size})"
  let tileDesc ← match tileDescs[t.programIdx]? with
    | some d => pure d
    | none => throw s!"verify-tile: tile '{t.name}' missing tileDesc for programIdx {t.programIdx}"
  if t.programName != p.name then
    throw s!"verify-tile: tile '{t.name}' programName '{t.programName}' != '{p.name}'"
  let fullIn ← match fullDesc.inputs[0]? with
    | some x => pure x
    | none => throw "verify-tile: full program has no inputs"
  if t.inY0 + p.inH > fullIn.dims.h || t.inX0 + p.inW > fullIn.dims.w then
    throw s!"verify-tile: tile '{t.name}' input window [{t.inY0}+{p.inH}, {t.inX0}+{p.inW}] exceeds full input ({fullIn.dims.h}x{fullIn.dims.w})"
  if t.cropY + t.outH > p.outH || t.cropX + t.outW > p.outW then
    throw s!"verify-tile: tile '{t.name}' crop [{t.cropY}+{t.outH}, {t.cropX}+{t.outW}] exceeds program output ({p.outH}x{p.outW})"
  let initY : AxisValidState := {
    fullDim := fullIn.dims.h, tileDim := p.inH,
    origin := t.inY0, validLo := t.inY0, validHi := t.inY0 + p.inH
  }
  let initX : AxisValidState := {
    fullDim := fullIn.dims.w, tileDim := p.inW,
    origin := t.inX0, validLo := t.inX0, validHi := t.inX0 + p.inW
  }
  let envFinal ← validateTileNodes [(fullIn.id, .spatial initY initX)]
    fullDesc.nodes.toList tileDesc.nodes.toList
  validateTileOutputsCovered envFinal p t fullOutH fullOutW fullDesc.outputs.toList

/-- Validate every tile placement in `tiles`. -/
def validateAllTiles
    (fullDesc : MultiDagAneDesc) (programs : Array CompiledTileProgram)
    (tileDescs : Array MultiDagAneDesc) (fullOutH fullOutW : Nat) :
    List TilePlacement → Except String Unit
  | [] => .ok ()
  | t :: rest => do
    validateOneTile fullDesc programs tileDescs fullOutH fullOutW t
    validateAllTiles fullDesc programs tileDescs fullOutH fullOutW rest

/-- Fail-closed, total 2D spatial tile translation validator verifying that `tiled` is an exact,
    bit-for-bit sound 2D spatial tiling of `prog`, with independent HWX verification and strict
    HWX-to-`AneProgram` translation validation on every unique compiled tile program. -/
def validateSpatialTiledProgram (prog : AneProgram) (tiled : SpatialTiledProgram) :
    Except String Unit := do
  if tiled.target != prog.graph.target then
    throw s!"verify-tile: tiled target {tiled.target.name} != program target {prog.graph.target.name}"
  if tiled.borderMode != "zero" then
    throw s!"verify-tile: unsupported borderMode '{tiled.borderMode}' (only 'zero' is verified)"
  if tiled.programs.isEmpty then
    throw "verify-tile: tiled program list is empty"
  validateGraphInputsAndBatch1 prog
  let fullDesc ← match extractMultiDagAne? prog with
    | some d => pure d
    | none => throw "verify-tile: full program is outside MultiDagAneProgram"
  if fullDesc.inputs.size != 1 then
    throw s!"verify-tile: expected 1 graph input, got {fullDesc.inputs.size}"
  if !fullDesc.staticInputs.isEmpty then
    throw "verify-tile: bundled static constant inputs are not supported in spatial tiling"
  if fullDesc.outputs.isEmpty then
    throw "verify-tile: full program has 0 outputs"
  let fullIn ← match fullDesc.inputs[0]? with
    | some x => pure x
    | none => throw "verify-tile: full program has no inputs"
  if tiled.input.c != fullIn.dims.c || tiled.input.h != fullIn.dims.h || tiled.input.w != fullIn.dims.w ||
     tiled.input.rowStride != alignUp (2 * fullIn.dims.w) dmaLineBytes then
    throw "verify-tile: full input surface metadata mismatch"
  let totalOutC ← validateFullOutputsSpatial tiled.output.h tiled.output.w fullDesc.outputs.toList
  if tiled.output.h == 0 || tiled.output.w == 0 || tiled.output.c != totalOutC ||
     tiled.output.rowStride != alignUp (2 * tiled.output.w) dmaLineBytes then
    throw "verify-tile: full output surface metadata mismatch"
  validateOutputPartition tiled.output.h tiled.output.w tiled.tiles
  let tileDescsList ← validateAllTilePrograms prog fullDesc 0 tiled.programs.toList
  validateAllTiles fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w
    tiled.tiles.toList

end Vane.VerifyTile
end

public section

namespace Vane.VerifyTile

open Vane.Backend.SpatialTile
open Vane.Ane

-- ============================================================================
-- 6. Sealed `VerifiedTiled` Wrapper & Verified Compiler Entry Point
-- ============================================================================

/-- Sealed proof-carrying witness that `tiled` passed `validateSpatialTiledProgram prog tiled`.
    Its constructor `mk` is `private`, so a `VerifiedTiled` can only be produced by
    `verifyAndSealTiled` or `compileVerifiedSpatialTiledAneProgram`. -/
structure VerifiedTiled where
  private mk ::
  prog : AneProgram
  tiled : SpatialTiledProgram
  valid : validateSpatialTiledProgram prog tiled = .ok ()

/-- Independently validate `tiled` against `prog` and seal it into a `VerifiedTiled` certificate. -/
def verifyAndSealTiled (prog : AneProgram) (tiled : SpatialTiledProgram) :
    Except String VerifiedTiled :=
  match h : validateSpatialTiledProgram prog tiled with
  | .ok () => .ok (VerifiedTiled.mk prog tiled h)
  | .error e => .error e

/-- Compile `prog` into a 2D spatial tile grid and seal the result via `verifyAndSealTiled`. -/
def compileVerifiedSpatialTiledAneProgram
    (prog : AneProgram)
    (mode : SpatialTileMode)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true) : Except String VerifiedTiled := do
  let tiled ← compileSpatialTiledAneProgram prog mode stripMode allowSequenceWStrip
  verifyAndSealTiled prog tiled

theorem verifyAndSealTiled_ok {prog : AneProgram} {tiled : SpatialTiledProgram} {vt : VerifiedTiled}
    (h : verifyAndSealTiled prog tiled = .ok vt) :
    vt.prog = prog ∧ vt.tiled = tiled := by
  unfold verifyAndSealTiled at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem compileVerifiedSpatialTiledAneProgram_ok
    {prog : AneProgram} {mode : SpatialTileMode} {stripMode : StripMode} {allowW : Bool}
    {vt : VerifiedTiled}
    (h : compileVerifiedSpatialTiledAneProgram prog mode stripMode allowW = .ok vt) :
    vt.prog = prog := by
  unfold compileVerifiedSpatialTiledAneProgram at h
  cases hc : compileSpatialTiledAneProgram prog mode stripMode allowW with
  | error _ => rw [hc] at h; cases h
  | ok tiled =>
    simp only [hc, bind, Except.bind] at h
    exact (verifyAndSealTiled_ok h).1

end Vane.VerifyTile
