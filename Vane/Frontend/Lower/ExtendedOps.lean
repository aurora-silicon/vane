module

public import Vane.Frontend.Lower.Views

@[expose] public section

/-!
# Pure CoreIR Expand, Gather, Rank-5 collapse, Patchify, Cos, ResizeNearest, and ReflectPad builders.
-/

namespace Vane.Frontend.Lower

open Vane.IR
open Vane.Spec

/-- Expand a 4D `[1, c0, h0, w0]` CoreIR tensor into `[1, c1, h1, w1]` (where each `d0 == d1` or
    `d0 == 1 && d1 > 1`) via legal CoreIR `.concat` / `emitChunkedTransposeHW` stages. -/
def emitExpand4D (baseName : String) (inVid : ValueId) (c0 h0 w0 c1 h1 w1 nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  -- Step 1: expand W (`w0 = 1 -> w1 > 1`) via H-axis concat + chunked transpose
  let (nv1, v1, nds1) :=
    if w0 == w1 then
      (nextVid, inVid, [])
    else if h0 == 1 then
      let catVid := nextVid
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_ewcat"
        op := .concat 2
        inputs := Array.replicate w1 inVid
        outputs := #[(catVid, { shape := #[1, c0, w1, 1], dtype := .fp16 })]
      }
      let (nvT, vT, trNds) := emitChunkedTransposeHW s!"{baseName}_ewtr" catVid c0 w1 1 (nextVid + 1)
      (nvT, vT, catNd :: trNds)
    else
      let (nvT1, vT1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_ewt1" inVid c0 h0 1 nextVid
      let catVid := nvT1
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_ewcat"
        op := .concat 2
        inputs := Array.replicate w1 vT1
        outputs := #[(catVid, { shape := #[1, c0, w1, h0], dtype := .fp16 })]
      }
      let (nvT2, vT2, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_ewt2" catVid c0 w1 h0 (nvT1 + 1)
      (nvT2, vT2, tr1Nds ++ [catNd] ++ tr2Nds)
  -- Step 2: expand H (`h0 = 1 -> h1 > 1`) via `.concat 2`
  let (nv2, v2, nds2) :=
    if h0 == h1 then
      (nv1, v1, [])
    else
      let catVid := nv1
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_ehcat"
        op := .concat 2
        inputs := Array.replicate h1 v1
        outputs := #[(catVid, { shape := #[1, c0, h1, w1], dtype := .fp16 })]
      }
      (nv1 + 1, catVid, [catNd])
  -- Step 3: expand C (`c0 = 1 -> c1 > 1`) via `.concat 1`
  let (nv3, v3, nds3) :=
    if c0 == c1 then
      (nv2, v2, [])
    else
      let catVid := nv2
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_eccat"
        op := .concat 1
        inputs := Array.replicate c1 v2
        outputs := #[(catVid, { shape := #[1, c1, h1, w1], dtype := .fp16 })]
      }
      (nv2 + 1, catVid, [catNd])
  (nv3, v3, nds1 ++ nds2 ++ nds3)

/-- Check if a non-empty list of normalized indices forms a contiguous increasing run `[s, s+1, ...]`. -/
def isContiguousRunAux : Nat → List Nat → Bool
  | _, [] => true
  | expected, x :: rest => x == expected && isContiguousRunAux (expected + 1) rest

/-- Return `some (start, len)` iff `xs` is a non-empty contiguous run `[start, start+1, ..., start+len-1]`. -/
def contiguousRun? : List Nat → Option (Nat × Nat)
  | [] => none
  | x :: rest =>
    if isContiguousRunAux (x + 1) rest then some (x, rest.length + 1) else none

/-- Emit one 4D `.slice` per index in `idxs` along axis `ax4 ∈ {1, 2}` of `[1, c, h, w]`. -/
def emitGatherSlices4D (baseName : String) (inVid : ValueId) (inSh4 : List Nat) (ax4 : Nat) :
    List Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | [], nextVid => (nextVid, [], [])
  | sel :: rest, nextVid =>
    let beg := (Array.replicate 4 0).set! ax4 sel
    let en := inSh4.toArray.set! ax4 (sel + 1)
    let outSh := inSh4.set ax4 1
    let slVid := nextVid
    let slNd : IRNode CoreOp := {
      name := s!"{baseName}_gsl_{nextVid}"
      op := .slice beg en #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(slVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    let (nv', vidsRest, ndsRest) := emitGatherSlices4D baseName inVid inSh4 ax4 rest (nextVid + 1)
    (nv', slVid :: vidsRest, slNd :: ndsRest)

/-- Emit a 4D activation gather on `[1, c, h, w]` along axis `ax4 ∈ {0, 1, 2, 3}` for non-empty
    normalized indices `idxs`, producing 4D shape `inSh4.set ax4 idxs.length`. -/
def emitGatherAxis4D (baseName : String) (inVid : ValueId) (c h w ax4 : Nat)
    (idxs : List Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let inSh4 := [1, c, h, w]
  let kLen := idxs.length
  if ax4 == 0 then
    -- Axis 0 has dim 1, so every index in `idxs` is 0; output has dim `kLen` (must be 1 in 4D).
    (nextVid, inVid, [])
  else if ax4 == 3 then
    -- Check direct aligned contiguous slice along W first
    match contiguousRun? idxs with
    | some (s, len) =>
      if s % 32 == 0 then
        let outVid := nextVid
        let slNd : IRNode CoreOp := {
          name := s!"{baseName}_gwsl"
          op := .slice #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1]
          inputs := #[inVid]
          outputs := #[(outVid, { shape := #[1, c, h, len], dtype := .fp16 })]
        }
        (nextVid + 1, outVid, [slNd])
      else
        let (nv1, vTr, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid
        let slVid := nv1
        let slNd : IRNode CoreOp := {
          name := s!"{baseName}_gwsl"
          op := .slice #[0, 0, s, 0] #[1, c, s + len, h] #[1, 1, 1, 1]
          inputs := #[vTr]
          outputs := #[(slVid, { shape := #[1, c, len, h], dtype := .fp16 })]
        }
        let (nv2, outVid, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_gwt2" slVid c len h (nv1 + 1)
        (nv2, outVid, tr1Nds ++ [slNd] ++ tr2Nds)
    | none =>
      let (nv1, vTr, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid
      let (nv2, slVids, slNds) := emitGatherSlices4D baseName vTr [1, c, w, h] 2 idxs nv1
      let (nv3, vSel, catNds) :=
        match slVids with
        | [singleVid] => (nv2, singleVid, [])
        | _ =>
          let catNd : IRNode CoreOp := {
            name := s!"{baseName}_gwcat"
            op := .concat 2
            inputs := slVids.toArray
            outputs := #[(nv2, { shape := #[1, c, kLen, h], dtype := .fp16 })]
          }
          (nv2 + 1, nv2, [catNd])
      let (nv4, outVid, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_gwt2" vSel c kLen h nv3
      (nv4, outVid, tr1Nds ++ slNds ++ catNds ++ tr2Nds)
  else
    -- Axis 1 (C) or Axis 2 (H): direct `.slice` (contiguous) or per-index `.slice` + `.concat ax4`
    match contiguousRun? idxs with
    | some (s, len) =>
      let beg := (Array.replicate 4 0).set! ax4 s
      let en := inSh4.toArray.set! ax4 (s + len)
      let outSh4 := inSh4.set ax4 len
      let outVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_gsl"
        op := .slice beg en #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(outVid, { shape := outSh4.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, outVid, [slNd])
    | none =>
      let (nv1, slVids, slNds) := emitGatherSlices4D baseName inVid inSh4 ax4 idxs nextVid
      match slVids with
      | [singleVid] => (nv1, singleVid, slNds)
      | _ =>
        let outSh4 := inSh4.set ax4 kLen
        let catVid := nv1
        let catNd : IRNode CoreOp := {
          name := s!"{baseName}_gcat"
          op := .concat ax4
          inputs := slVids.toArray
          outputs := #[(catVid, { shape := outSh4.toArray, dtype := .fp16 })]
        }
        (nv1 + 1, catVid, slNds ++ [catNd])

/-- Emit 4D CoreIR lowering for collapsing a rank-5 packed QKV/multi-head view
    (`base [1, s, k*h*dh]` or `[1, 1, s, k*h*dh]`) at selected index `idx < k` into
    `[1, h, s, dh]` (`swapSH = true`) or `[1, s, h, dh]` (`swapSH = false`).
    Checks 32-element (64-byte) row alignment for zero-copy strided reshapes. -/
def emitPackedRank5Collapse4D (baseName : String) (baseVid : ValueId)
    (s k h dh idx : Nat) (swapSH : Bool) (nextVid : Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) := do
  if k > 1 && (h * dh) % 32 != 0 then
    throw s!"lowerOnnxToCore: rank-5 view collapse requires (H*d_h) % 32 == 0 when K={k} > 1, got H={h} d_h={dh}"
  if h > 1 && dh % 32 != 0 then
    throw s!"lowerOnnxToCore: rank-5 view collapse requires d_h % 32 == 0 when H={h} > 1, got d_h={dh}"
  let vR1 := nextVid
  let vSl := nextVid + 1
  let vR2 := nextVid + 2
  let r1Nd : IRNode CoreOp := {
    name := s!"{baseName}_r5_1"
    op := .reshape #[1, s, k, h * dh]
    inputs := #[baseVid]
    outputs := #[(vR1, { shape := #[1, s, k, h * dh], dtype := .fp16 })]
  }
  let slNd : IRNode CoreOp := {
    name := s!"{baseName}_r5_sl"
    op := .slice #[0, 0, idx, 0] #[1, s, idx + 1, h * dh] #[1, 1, 1, 1]
    inputs := #[vR1]
    outputs := #[(vSl, { shape := #[1, s, 1, h * dh], dtype := .fp16 })]
  }
  let r2Nd : IRNode CoreOp := {
    name := if swapSH then s!"{baseName}_r5_2" else baseName
    op := .reshape #[1, s, h, dh]
    inputs := #[vSl]
    outputs := #[(vR2, { shape := #[1, s, h, dh], dtype := .fp16 })]
  }
  if swapSH then
    let outVid := nextVid + 3
    let trNd : IRNode CoreOp := {
      name := baseName
      op := .transpose #[0, 2, 1, 3]
      inputs := #[vR2]
      outputs := #[(outVid, { shape := #[1, h, s, dh], dtype := .fp16 })]
    }
    pure (nextVid + 4, outVid, [r1Nd, slNd, r2Nd, trNd])
  else
    pure (nextVid + 3, vR2, [r1Nd, slNd, r2Nd])

/-- Emit `remStages` sequential one-hot `2×2` stride-2 `CoreOp.conv` packing stages matching
    `runPatchifyPackStages`. -/
def emitPatchifyPackStages (baseName : String) :
    Nat → ValueId → Nat → Nat → Nat → Nat →
      Except String (Nat × ValueId × Nat × Nat × Nat × List (IRNode CoreOp))
  | 0, curVid, c, h, w, nextVid => .ok (nextVid, curVid, c, h, w, [])
  | s + 1, curVid, c, h, w, nextVid => do
    if c == 0 || h < 2 || w < 2 || h % 2 != 0 || w % 2 != 0 then
      throw s!"lowerOnnxToCore: Conv patchify pack stage invalid shape [1, {c}, {h}, {w}]"
    let cNext := 4 * c
    let hNext := h / 2
    let wNext := w / 2
    if cNext > 65535 then
      throw s!"lowerOnnxToCore: Conv patchify packed channels {cNext} exceed 65535"
    let pW := mkPatchifyPackWeight c
    let pWords := Array.ofFn (n := shapeProd pW.shape) fun idx => pW.data idx
    let pBytes := f16WordsToBytes pWords
    let wVid := nextVid
    let outVid := nextVid + 1
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_pw_{s}"
      op := .const (.fp16 pBytes)
      inputs := #[]
      outputs := #[(wVid, { shape := #[cNext, c, 2, 2], dtype := .fp16 })]
    }
    let cNd : IRNode CoreOp := {
      name := s!"{baseName}_pack_{s}"
      op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 false .none
      inputs := #[curVid, wVid]
      outputs := #[(outVid, { shape := #[1, cNext, hNext, wNext], dtype := .fp16 })]
    }
    let (nvRest, vidEnd, cEnd, hEnd, wEnd, ndsRest) ←
      emitPatchifyPackStages baseName s outVid cNext hNext wNext (nextVid + 2)
    pure (nvRest, vidEnd, cEnd, hEnd, wEnd, wNd :: cNd :: ndsRest)

/-- Emit the 9-node CoreIR 4-fold tent reduction + `LutSpec.sinHalfPi` chain for `Cos`
    (`|x| -> -4π -> |·| -> -2π -> |·| -> -π -> |·| -> -π/2 -> sinHalfPi`), matching
    `evalOnnxCosTensor` bit-for-bit. -/
def emitCosChain (baseName : String) (inVid : ValueId) (coreSh : List Nat) (nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let ty : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let v0 := nextVid
  let v1 := nextVid + 1
  let v2 := nextVid + 2
  let v3 := nextVid + 3
  let v4 := nextVid + 4
  let v5 := nextVid + 5
  let v6 := nextVid + 6
  let v7 := nextVid + 7
  let v8 := nextVid + 8
  let mkU (nm : String) (uop : ElemUnaryOp) (src dst : ValueId) : IRNode CoreOp :=
    { name := nm, op := .elemUnary uop, inputs := #[src], outputs := #[(dst, ty)] }
  let nds : List (IRNode CoreOp) := [
    mkU s!"{baseName}_abs0" .abs inVid v0,
    mkU s!"{baseName}_sub4" (.scalarSub f16FourPiBits) v0 v1,
    mkU s!"{baseName}_abs1" .abs v1 v2,
    mkU s!"{baseName}_sub2" (.scalarSub f16TwoPiBits) v2 v3,
    mkU s!"{baseName}_abs2" .abs v3 v4,
    mkU s!"{baseName}_sub1" (.scalarSub f16PiBits) v4 v5,
    mkU s!"{baseName}_abs3" .abs v5 v6,
    mkU s!"{baseName}_subh" (.scalarSub f16HalfPiBits) v6 v7,
    { name := baseName, op := .lut (.lut .sinHalfPi), inputs := #[v7], outputs := #[(v8, ty)] }
  ]
  (nextVid + 9, v8, nds)

/-- Fast-path H-axis nearest-neighbor replication (`c * h ≤ 1024`, `factor ≥ 2`):
    `[1, c, h, w] → reshape [1, c * h, 1, w] → concat(axis=2, factor copies) [1, c * h, factor, w]
    → reshape [1, c, h * factor, w]`. Zero-copy reshapes keep `w` unchanged regardless of `w % 32`
    and match `SpatialTile.upsampleH`. -/
def emitRepeatHFast (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v0 := nextVid
  let v1 := nextVid + 1
  let v2 := nextVid + 2
  let r0Nd : IRNode CoreOp := {
    name := s!"{baseName}_r0"
    op := .reshape #[1, c * h, 1, w]
    inputs := #[inVid]
    outputs := #[(v0, { shape := #[1, c * h, 1, w], dtype := .fp16 })]
  }
  let catNd : IRNode CoreOp := {
    name := s!"{baseName}_cat"
    op := .concat 2
    inputs := Array.replicate factor v0
    outputs := #[(v1, { shape := #[1, c * h, factor, w], dtype := .fp16 })]
  }
  let r1Nd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, c, h * factor, w]
    inputs := #[v1]
    outputs := #[(v2, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
  }
  (nextVid + 3, v2, [r0Nd, catNd, r1Nd])

/-- Slice axis 1 (`C`) into chunks of size `≤ chunkC` (with `chunkC * h ≤ 1024`), replicate each
    chunk along H via `emitRepeatHFast`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitRepeatHChunkC (baseName : String) (inVid : ValueId) (c h w factor chunkC : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= c then (nextVid, [], [])
    else
      let chunk := min chunkC (c - off)
      let slVid := nextVid
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_csl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, h, w], dtype := .fp16 })]
      }
      let (nv1, repVid, repNds) :=
        emitRepeatHFast s!"{baseName}_cf_{off}" slVid chunk h w factor (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitRepeatHChunkC baseName inVid c h w factor chunkC fuel (off + chunk) nv1
      (nv2, repVid :: vidsRest, slNode :: repNds ++ ndsRest)

/-- Exact bit-preserving H-axis replication `[1, c, h, w] → [1, c, h * factor, w]` for `h ≤ 1024`
    (fast path when `c * h ≤ 1024`, else C-axis chunked with `chunkC = max 1 (1024 / h)`). -/
def emitRepeatHSmallH (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if c * h <= 1024 then
    emitRepeatHFast baseName inVid c h w factor nextVid
  else
    let chunkC := max 1 (1024 / h)
    let (nv1, chunkVids, chunkNds) :=
      emitRepeatHChunkC baseName inVid c h w factor chunkC c 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Slice axis 2 (`H`) into chunks of size `≤ 1024`, replicate each chunk along H via
    `emitRepeatHSmallH`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitRepeatHChunkH (baseName : String) (inVid : ValueId) (c h w factor : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= h then (nextVid, [], [])
    else
      let chunk := min 1024 (h - off)
      let slVid := nextVid
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_hsl_{off}"
        op := .slice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, chunk, w], dtype := .fp16 })]
      }
      let (nv1, repVid, repNds) :=
        emitRepeatHSmallH s!"{baseName}_hf_{off}" slVid c chunk w factor (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitRepeatHChunkH baseName inVid c h w factor fuel (off + chunk) nv1
      (nv2, repVid :: vidsRest, slNode :: repNds ++ ndsRest)

/-- Exact bit-preserving H-axis replication `[1, c, h, w] → [1, c, h * factor, w]` (`factor ≥ 2`)
    built strictly from `.reshape`, `.concat`, and `.slice` keeping every `.concat 2` source
    channel count `≤ 1024`. -/
def emitRepeatH (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h <= 1024 then
    emitRepeatHSmallH baseName inVid c h w factor nextVid
  else
    let (nv1, chunkVids, chunkNds) :=
      emitRepeatHChunkH baseName inVid c h w factor h 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 2
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Exact bit-preserving W-axis replication `[1, c, h, w] → [1, c, h, w * factor]` (`factor ≥ 2`)
    via `emitChunkedTransposeHW → emitRepeatH → emitChunkedTransposeHW`. -/
def emitRepeatW (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let (nv1, vTr1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_tr1" inVid c h w nextVid
  let (nv2, vRep, repNds) := emitRepeatH s!"{baseName}_rh" vTr1 c w h factor nv1
  let (nv3, vOut, tr2Nds) := emitChunkedTransposeHW baseName vRep c (w * factor) h nv2
  (nv3, vOut, tr1Nds ++ repNds ++ tr2Nds)

/-- Emit exact bit-preserving nearest-neighbor spatial replication for 4D `[1, c, h, w]` or 3D
    `[1, c, w]` (`h = 1, sy = 1`) matching `evalResizeNearestTensor` bit-for-bit using only
    CoreIR view ops (`.reshape`, `.concat`, `.slice`, `emitChunkedTransposeHW`). -/
def emitResizeNearest (baseName : String) (is3D : Bool) (c h w sy sx : Nat)
    (xVid nextVid : Nat) : Nat × ValueId × List Nat × List (IRNode CoreOp) :=
  if is3D then
    if sx <= 1 then
      (nextVid, xVid, [1, c, w], [])
    else
      let v4In := nextVid
      let rInNd : IRNode CoreOp := {
        name := s!"{baseName}_in4d"
        op := .reshape #[1, c, 1, w]
        inputs := #[xVid]
        outputs := #[(v4In, { shape := #[1, c, 1, w], dtype := .fp16 })]
      }
      let (nv1, v4Out, repNds) := emitRepeatW s!"{baseName}_rw" v4In c 1 w sx (nextVid + 1)
      let vOut := nv1
      let rOutNd : IRNode CoreOp := {
        name := baseName
        op := .reshape #[1, c, w * sx]
        inputs := #[v4Out]
        outputs := #[(vOut, { shape := #[1, c, w * sx], dtype := .fp16 })]
      }
      (nv1 + 1, vOut, [1, c, w * sx], rInNd :: repNds ++ [rOutNd])
  else
    let (nv1, vW, wNds) :=
      if sx <= 1 then (nextVid, xVid, [])
      else emitRepeatW (if sy <= 1 then baseName else s!"{baseName}_rw") xVid c h w sx nextVid
    let (nv2, vOut, hNds) :=
      if sy <= 1 then (nv1, vW, [])
      else emitRepeatH baseName vW c h (w * sx) sy nv1
    (nv2, vOut, [1, c, h * sy, w * sx], wNds ++ hNds)

/-- Emit single-row H-axis slices `[1, c, 1, w]` for each row index in `rows`, returning
    `(nextVid', sliceVids, sliceNodes)`. -/
def emitReflectRowSlices (baseName : String) (inVid : ValueId) (c w : Nat) :
    List Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | [], nextVid => (nextVid, [], [])
  | r :: rest, nextVid =>
    let slVid := nextVid
    let slNd : IRNode CoreOp := {
      name := s!"{baseName}_r_{r}_{nextVid}"
      op := .slice #[0, 0, r, 0] #[1, c, r + 1, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(slVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
    }
    let (nv', vidsRest, ndsRest) := emitReflectRowSlices baseName inVid c w rest (nextVid + 1)
    (nv', slVid :: vidsRest, slNd :: ndsRest)

/-- Emit exact bit-preserving H-axis reflect padding `[1, c, h, w] → [1, c, h + pT + pB, w]`
    (`pT < h`, `pB < h`, `pT > 0 || pB > 0`) using single-row H-slices + `.concat 2`. -/
def emitReflectH (baseName : String) (inVid : ValueId) (c h w pT pB nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let topRows := (List.range pT).map (fun k => pT - k)
  let botRows := (List.range pB).map (fun k => h - 2 - k)
  let (nv1, topVids, topNds) := emitReflectRowSlices s!"{baseName}_t" inVid c w topRows nextVid
  let (nv2, botVids, botNds) := emitReflectRowSlices s!"{baseName}_b" inVid c w botRows nv1
  let outVid := nv2
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 2
    inputs := (topVids ++ [inVid] ++ botVids).toArray
    outputs := #[(outVid, { shape := #[1, c, h + pT + pB, w], dtype := .fp16 })]
  }
  (nv2 + 1, outVid, topNds ++ botNds ++ [catNd])

/-- Emit single-channel C-axis slices `[1, 1, 1, w]` for each channel index in `chs`, returning
    `(nextVid', sliceVids, sliceNodes)`. -/
def emitReflectChanSlices (baseName : String) (inVid : ValueId) (w : Nat) :
    List Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | [], nextVid => (nextVid, [], [])
  | ch :: rest, nextVid =>
    let slVid := nextVid
    let slNd : IRNode CoreOp := {
      name := s!"{baseName}_c_{ch}_{nextVid}"
      op := .slice #[0, ch, 0, 0] #[1, ch + 1, 1, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(slVid, { shape := #[1, 1, 1, w], dtype := .fp16 })]
    }
    let (nv', vidsRest, ndsRest) := emitReflectChanSlices baseName inVid w rest (nextVid + 1)
    (nv', slVid :: vidsRest, slNd :: ndsRest)

/-- Emit exact bit-preserving C-axis reflect padding `[1, c, 1, w] → [1, c + pL + pR, 1, w]`
    (`pL < c`, `pR < c`, `pL > 0 || pR > 0`) using aliasable single-channel C-slices + `.concat 1`. -/
def emitReflectC (baseName : String) (inVid : ValueId) (c w pL pR nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let leftChs := (List.range pL).map (fun k => pL - k)
  let rightChs := (List.range pR).map (fun k => c - 2 - k)
  let (nv1, leftVids, leftNds) := emitReflectChanSlices s!"{baseName}_l" inVid w leftChs nextVid
  let (nv2, rightVids, rightNds) := emitReflectChanSlices s!"{baseName}_r" inVid w rightChs nv1
  let outVid := nv2
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 1
    inputs := (leftVids ++ [inVid] ++ rightVids).toArray
    outputs := #[(outVid, { shape := #[1, c + pL + pR, 1, w], dtype := .fp16 })]
  }
  (nv2 + 1, outVid, leftNds ++ rightNds ++ [catNd])

/-- Emit exact bit-preserving C-as-W 1D reflect padding `[1, c, 1, w] → [1, c, 1, w + pL + pR]`
    when `c % 32 == 0`, `c ≤ 512`, and `w + pL + pR ≤ 32000` (eliminating W=1 row-stride bloat):
    `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, w, 1, c]`)
    → `emitReflectC` (`[1, w + pL + pR, 1, c]`)
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, c, 1, w + pL + pR]`). -/
def emitReflectWCasW (baseName : String) (inVid : ValueId) (c w pL pR nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let (nv1, vTr1, tr1Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw1" inVid c 1 w w 1 #[0, 3, 2, 1] nextVid
  let (nv2, vRef, refNds) := emitReflectC s!"{baseName}_wc" vTr1 w c pL pR nv1
  let (nv3, vOut, tr2Nds) :=
    emitChunkedTransposeC4D baseName vRef (w + pL + pR) 1 c c 1 #[0, 3, 2, 1] nv2
  (nv3, vOut, tr1Nds ++ refNds ++ tr2Nds)

/-- Emit exact bit-preserving W-axis reflect padding `[1, c, h, w] → [1, c, h, w + pL + pR]`
    (`pL < w`, `pR < w`, `pL > 0 || pR > 0`), using C-as-W contiguous lowering when
    `h == 1 && c % 32 == 0 && c ≤ 512 && w + pL + pR ≤ 32000` and
    `emitChunkedTransposeHW → emitReflectH → emitChunkedTransposeHW` otherwise. -/
def emitReflectW (baseName : String) (inVid : ValueId) (c h w pL pR nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h == 1 && c % 32 == 0 && c <= 512 && w + pL + pR <= 32000 then
    emitReflectWCasW baseName inVid c w pL pR nextVid
  else
    let (nv1, vTr1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_wt1" inVid c h w nextVid
    let (nv2, vRef, refNds) := emitReflectH s!"{baseName}_wh" vTr1 c w h pL pR nv1
    let (nv3, vOut, tr2Nds) := emitChunkedTransposeHW baseName vRef c (w + pL + pR) h nv2
    (nv3, vOut, tr1Nds ++ refNds ++ tr2Nds)

end Vane.Frontend.Lower
