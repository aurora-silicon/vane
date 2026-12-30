module

public import Vane.Frontend.Lower.Helpers

@[expose] public section

/-!
# Pure CoreIR view, chunked transpose, flatten, reshape-bridge, concat, split, and pad builders.
-/

namespace Vane.Frontend.Lower

open Vane.IR
open Vane.Spec

/-- Build chunked `.slice` (axis 2) + `.transpose #[0, 1, 3, 2]` nodes covering `[off, h)` in
    chunks of size `≤ 128` (every non-final chunk has size `128`, a multiple of 32), returning
    `(nextVid', chunkVids, chunkNodes)`. -/
def emitChunkedTransposeHWChunks (baseName : String) (inVid : ValueId) (c h w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= h then (nextVid, [], [])
    else
      let chunk := min 128 (h - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_sl_{off}"
        op := .slice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, chunk, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_tr_{off}"
        op := .transpose #[0, 1, 3, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, c, w, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChunkedTransposeHWChunks baseName inVid c h w fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Emit a 4D `[1, c, h, w] → [1, c, w, h]` transpose (`perm = #[0, 1, 3, 2]`).
    - When `h ≤ 128`: emits a single `.transpose #[0, 1, 3, 2]` (fast path preserving
      `fuseMatmulTransposeBitExactLoop`).
    - When `h > 128`: slices axis 2 into chunks of size `≤ 128` (non-final chunks have size
      `128`, keeping W-concat prefix offsets 32-element / 64-byte aligned), transposes each
      chunk (`tc ≤ 128`), and joins along axis 3 via `.concat 3`. -/
def emitChunkedTransposeHW (baseName : String) (inVid : ValueId) (c h w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h <= 128 then
    let outVid := nextVid
    let trNode : IRNode CoreOp := {
      name := baseName
      op := .transpose #[0, 1, 3, 2]
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, c, w, h], dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [trNode])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChunkedTransposeHWChunks baseName inVid c h w h 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, w, h], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Build chunked `.slice` (axis 1) + `.transpose effPerm` nodes covering `[off, c)` in chunks
    of size `≤ 128` for 4D C-to-W transposes (`effPerm = #[0, 3, 2, 1]` with `outC = w, outH = h`
    or `effPerm = #[0, 2, 3, 1]` with `outC = h, outH = w`). -/
def emitChunkedTransposeC4DChunks (baseName : String) (inVid : ValueId) (c h w outC outH : Nat)
    (effPerm : Array Nat) : Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= c then (nextVid, [], [])
    else
      let chunk := min 128 (c - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_csl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, h, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_ctr_{off}"
        op := .transpose effPerm
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, outC, outH, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChunkedTransposeC4DChunks baseName inVid c h w outC outH effPerm fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Emit a 4D C-to-W transpose (`effPerm = #[0, 3, 2, 1]` or `#[0, 2, 3, 1]`) on `[1, c, h, w]`,
    chunking axis 1 into `≤ 128`-channel slices when `c > 128`. -/
def emitChunkedTransposeC4D (baseName : String) (inVid : ValueId) (c h w outC outH : Nat)
    (effPerm : Array Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  if c <= 128 then
    let outVid := nextVid
    let trNode : IRNode CoreOp := {
      name := baseName
      op := .transpose effPerm
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, outC, outH, c], dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [trNode])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChunkedTransposeC4DChunks baseName inVid c h w outC outH effPerm c 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, outC, outH, c], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Build chunked `.slice` (axis 2) + `.transpose #[0, 3, 1, 2]` nodes covering `[off, h)` in
    chunks of size `≤ 128` for `[1, c, h, w] → [1, w, c, h]`. -/
def emitChunkedTransposeH312Chunks (baseName : String) (inVid : ValueId) (c h w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= h then (nextVid, [], [])
    else
      let chunk := min 128 (h - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_hsl_{off}"
        op := .slice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, chunk, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_htr_{off}"
        op := .transpose #[0, 3, 1, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, w, c, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChunkedTransposeH312Chunks baseName inVid c h w fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Emit a 4D `[1, c, h, w] → [1, w, c, h]` transpose (`perm = #[0, 3, 1, 2]`), chunking axis 2
    into `≤ 128`-row slices when `h > 128`. -/
def emitChunkedTransposeH312 (baseName : String) (inVid : ValueId) (c h w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h <= 128 then
    let outVid := nextVid
    let trNode : IRNode CoreOp := {
      name := baseName
      op := .transpose #[0, 3, 1, 2]
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, w, c, h], dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [trNode])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChunkedTransposeH312Chunks baseName inVid c h w h 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, w, c, h], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Emit a 3D `[1, m, k] → [1, k, m]` transpose when `m > 128` via
    `.reshape #[1, m, 1, k]` → `emitChunkedTransposeC4D #[0, 3, 2, 1]` → `.reshape #[1, k, m]`. -/
def emitChunkedTranspose3DCW (baseName : String) (inVid : ValueId) (m k nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, m, 1, k]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, m, 1, k], dtype := .fp16 })]
  }
  let (nv1, vTr, trNds) :=
    emitChunkedTransposeC4D s!"{baseName}_c4d" v4d m 1 k k 1 #[0, 3, 2, 1] (nextVid + 1)
  let outVid := nv1
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, k, m]
    inputs := #[vTr]
    outputs := #[(outVid, { shape := #[1, k, m], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, [r1] ++ trNds ++ [r2])

/-- Emit a batched 3D `[h, m, k] → [h, k, m]` transpose when `h > 1 && m > 128` via
    `.reshape #[1, h, m, k]` → `emitChunkedTransposeHW` → `.reshape #[h, k, m]`. -/
def emitChunkedTranspose3DBatched (baseName : String) (inVid : ValueId) (h m k nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_b4d"
    op := .reshape #[1, h, m, k]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, h, m, k], dtype := .fp16 })]
  }
  let (nv1, vTr, trNds) := emitChunkedTransposeHW s!"{baseName}_btr" v4d h m k (nextVid + 1)
  let outVid := nv1
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape #[h, k, m]
    inputs := #[vTr]
    outputs := #[(outVid, { shape := #[h, k, m], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, [r1] ++ trNds ++ [r2])

/-- Build `h` per-row `.slice` (axis 2, size 1) + `.transpose #[0, 1, 3, 2]` (`[1, c, 1, w] → [1, c, w, 1]`)
    pairs covering rows `[row, h)` for non-32-aligned W flatten. -/
def emitFlattenHWRows (baseName : String) (inVid : ValueId) (c h w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, row, nextVid =>
    if row >= h then (nextVid, [], [])
    else
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_fsl_{row}"
        op := .slice #[0, 0, row, 0] #[1, c, row + 1, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_ftr_{row}"
        op := .transpose #[0, 1, 3, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, c, w, 1], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitFlattenHWRows baseName inVid c h w fuel (row + 1) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Bridge a 4D `[1, c, h, w]` tensor with `h > 1` and non-32-aligned `w` (`w % 32 ≠ 0`) into
    flattened shape `outCoreSh` (`[1, c, h*w]` or `[1, c, 1, h*w]`) via per-row slice +
    `[1, c, 1, w] → [1, c, w, 1]` transpose + H-axis `.concat 2` (`[1, c, h*w, 1]`) +
    `emitChunkedTransposeHW` (`[1, c, 1, h*w]`) + optional `.reshape #[1, c, h*w]`. -/
def emitFlattenHW (baseName : String) (inVid : ValueId) (c h w : Nat) (outCoreSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let hw := h * w
  let (nv1, vFlatH, preNds) :=
    if w == 1 then
      (nextVid, inVid, [])
    else
      let (nvR, rowVids, rowNds) := emitFlattenHWRows baseName inVid c h w h 0 nextVid
      let catVid := nvR
      let catNode : IRNode CoreOp := {
        name := s!"{baseName}_fcat"
        op := .concat 2
        inputs := rowVids.toArray
        outputs := #[(catVid, { shape := #[1, c, hw, 1], dtype := .fp16 })]
      }
      (nvR + 1, catVid, rowNds ++ [catNode])
  let (nv2, v4d, trNds) :=
    emitChunkedTransposeHW (if outCoreSh.length == 4 then baseName else s!"{baseName}_f4d")
      vFlatH c hw 1 nv1
  if outCoreSh.length == 4 then
    (nv2, v4d, preNds ++ trNds)
  else
    let outVid := nv2
    let rNode : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[v4d]
      outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nv2 + 1, outVid, preNds ++ trNds ++ [rNode])

/-- Fast constant-32 pure-view flatten of `[1, c, 32 * m, w]` into `[1, c, 1, 32 * m * w]`
    when `c * m ≤ 512` via zero-copy `.reshape [1, c * m, 32, w]` → `emitFlattenHW` on `H = 32`
    → zero-copy `.reshape [1, c, 1, 32 * m * w]`. -/
def emitFlattenHWBlock32Fast (baseName : String) (inVid : ValueId) (c m w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let cm := c * m
  let v0 := nextVid
  let r0Nd : IRNode CoreOp := {
    name := s!"{baseName}_r0"
    op := .reshape #[1, cm, 32, w]
    inputs := #[inVid]
    outputs := #[(v0, { shape := #[1, cm, 32, w], dtype := .fp16 })]
  }
  let (nv1, vFlat, flatNds) :=
    emitFlattenHW s!"{baseName}_f32" v0 cm 32 w [1, cm, 1, 32 * w] (nextVid + 1)
  let vOut := nv1
  let r1Nd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, c, 1, 32 * m * w]
    inputs := #[vFlat]
    outputs := #[(vOut, { shape := #[1, c, 1, 32 * m * w], dtype := .fp16 })]
  }
  (nv1 + 1, vOut, r0Nd :: flatNds ++ [r1Nd])

/-- Slice axis 2 (`H = 32 * m`) into chunks of `32 * chunk` rows (`chunk ≤ chunkM`), flatten each
    chunk via `emitFlattenHWBlock32Fast` into `[1, c, 1, 32 * chunk * w]`, and return
    `(nextVid', chunkVids, chunkNodes)`. -/
def emitFlattenHWBlock32ChunkM (baseName : String) (inVid : ValueId) (c m w chunkM : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offM, nextVid =>
    if offM >= m then (nextVid, [], [])
    else
      let chunk := min chunkM (m - offM)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_msl_{offM}"
        op := .slice #[0, 0, 32 * offM, 0] #[1, c, 32 * (offM + chunk), w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, 32 * chunk, w], dtype := .fp16 })]
      }
      let (nv1, flVid, flNds) :=
        emitFlattenHWBlock32Fast s!"{baseName}_mf_{offM}" slVid c chunk w (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitFlattenHWBlock32ChunkM baseName inVid c m w chunkM fuel (offM + chunk) nv1
      (nv2, flVid :: vidsRest, slNd :: flNds ++ ndsRest)

/-- Flatten `[1, c, 32 * m, w]` into `[1, c, 1, 32 * m * w]` for `c ≤ 512`, chunking `m` into
    slices of `chunkM = max 1 (512 / c)` joined via 64-byte-aligned `.concat 3` when `c * m > 512`. -/
def emitFlattenHWBlock32SmallC (baseName : String) (inVid : ValueId) (c m w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if c * m <= 512 then
    emitFlattenHWBlock32Fast baseName inVid c m w nextVid
  else
    let chunkM := max 1 (512 / c)
    let (nv1, chunkVids, chunkNds) :=
      emitFlattenHWBlock32ChunkM baseName inVid c m w chunkM m 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, 1, 32 * m * w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- Slice axis 1 (`C`) into chunks of size `≤ 512`, flatten each chunk `[1, chunk, 32 * m, w]`
    via `emitFlattenHWBlock32SmallC`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitFlattenHWBlock32ChunkC (baseName : String) (inVid : ValueId) (c m w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offC, nextVid =>
    if offC >= c then (nextVid, [], [])
    else
      let chunk := min 512 (c - offC)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_csl_{offC}"
        op := .slice #[0, offC, 0, 0] #[1, offC + chunk, 32 * m, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, 32 * m, w], dtype := .fp16 })]
      }
      let (nv1, flVid, flNds) :=
        emitFlattenHWBlock32SmallC s!"{baseName}_cf_{offC}" slVid chunk m w (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitFlattenHWBlock32ChunkC baseName inVid c m w fuel (offC + chunk) nv1
      (nv2, flVid :: vidsRest, slNd :: flNds ++ ndsRest)

/-- Flatten `[1, c, 32 * m, w]` into `[1, c, 1, 32 * m * w]` using constant-32 pure-view
    blocking, keeping every reshape/flatten channel count `≤ 512`. -/
def emitFlattenHWBlock32 (baseName : String) (inVid : ValueId) (c m w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if c <= 512 then
    emitFlattenHWBlock32SmallC baseName inVid c m w nextVid
  else
    let (nv1, chunkVids, chunkNds) :=
      emitFlattenHWBlock32ChunkC baseName inVid c m w c 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, 1, 32 * m * w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- C-as-W contiguous flatten `[1, c, h, w] → outCoreSh` (`[1, c, h * w]` or `[1, c, 1, h * w]`)
    when `c % 32 == 0`, `c ≤ 512`, and `h * w ≤ 32000`:
    `emitChunkedTransposeC4D #[0, 2, 3, 1]` (`[1, h, w, c]`, exact 64B-aligned `rowStride = 2 * c`)
    → single-task `.reshape #[1, h * w, 1, c]`
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, c, 1, h * w]`)
    → optional zero-copy `.reshape outCoreSh`. -/
def emitFlattenHWCasW (baseName : String) (inVid : ValueId) (c h w : Nat)
    (outCoreSh : List Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let hw := h * w
  let (nv1, vTr1, tr1Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw1" inVid c h w h w #[0, 2, 3, 1] nextVid
  let vFlat := nv1
  let rFlatNd : IRNode CoreOp := {
    name := s!"{baseName}_cwf"
    op := .reshape #[1, hw, 1, c]
    inputs := #[vTr1]
    outputs := #[(vFlat, { shape := #[1, hw, 1, c], dtype := .fp16 })]
  }
  let (nv2, v4d, tr2Nds) :=
    emitChunkedTransposeC4D (if outCoreSh.length == 4 then baseName else s!"{baseName}_cw2")
      vFlat hw 1 c c 1 #[0, 3, 2, 1] (nv1 + 1)
  if outCoreSh.length == 4 then
    (nv2, v4d, tr1Nds ++ [rFlatNd] ++ tr2Nds)
  else
    let outVid := nv2
    let rOutNd : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[v4d]
      outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nv2 + 1, outVid, tr1Nds ++ [rFlatNd] ++ tr2Nds ++ [rOutNd])

/-- Scalable bit-exact pure-view flattening of `[1, c, h, w]` into `outCoreSh` (`[1, c, h * w]`
    or `[1, c, 1, h * w]`):
    - `h == 1 || w % 32 == 0`: single `.reshape outCoreSh`
    - `c % 32 == 0 && c ≤ 512 && h * w ≤ 32000`: C-as-W contiguous flatten (`emitFlattenHWCasW`)
    - `h > 32 && h % 32 == 0`: constant-32 blocked pure-view flatten (`emitFlattenHWBlock32`)
      + optional `.reshape outCoreSh`
    - otherwise: `emitFlattenHW`. -/
def emitFlattenHWScalable (baseName : String) (inVid : ValueId) (c h w : Nat)
    (outCoreSh : List Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  if h == 1 || w % 32 == 0 then
    let outVid := nextVid
    let rNd : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[inVid]
      outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [rNd])
  else if c % 32 == 0 && c <= 512 && h * w <= 32000 then
    emitFlattenHWCasW baseName inVid c h w outCoreSh nextVid
  else if h > 32 && h % 32 == 0 then
    let m := h / 32
    let (nv1, v4d, flNds) :=
      emitFlattenHWBlock32 (if outCoreSh.length == 4 then baseName else s!"{baseName}_b32")
        inVid c m w nextVid
    if outCoreSh.length == 4 then
      (nv1, v4d, flNds)
    else
      let outVid := nv1
      let rNd : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[v4d]
        outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nv1 + 1, outVid, flNds ++ [rNd])
  else
    emitFlattenHW baseName inVid c h w outCoreSh nextVid

/-- Bridge a row-contiguous tensor of shape `[1, 1, n]` or `[1, 1, 1, n]` (physical `[1, 1, 1, n]`)
    into channel-contiguous shape `outSh` (`[1, n]` or `[1, n, 1, 1]`, physical `[1, n, 1, 1]`)
    via `.reshape #[1, 1, 1, n]` → `.transpose #[0, 3, 2, 1]` (`tc = 1 ≤ 128`) → `.reshape outSh`. -/
def emitRowToChannel (baseName : String) (inVid : ValueId) (n : Nat) (outSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let vTr := nextVid + 1
  let outVid := nextVid + 2
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, 1, 1, n]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, 1, 1, n], dtype := .fp16 })]
  }
  let tr : IRNode CoreOp := {
    name := s!"{baseName}_w2c"
    op := .transpose #[0, 3, 2, 1]
    inputs := #[v4d]
    outputs := #[(vTr, { shape := #[1, n, 1, 1], dtype := .fp16 })]
  }
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape outSh.toArray
    inputs := #[vTr]
    outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
  }
  (nextVid + 3, outVid, [r1, tr, r2])

/-- Build chunked `.slice` (axis 1) + `.transpose #[0, 3, 2, 1]` nodes covering `[off, n)` in
    chunks of size `≤ 128` for `[1, n, 1, 1] → [1, 1, 1, n]`. -/
def emitChannelToRowChunks (baseName : String) (v4d : ValueId) (n : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= n then (nextVid, [], [])
    else
      let chunk := min 128 (n - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_sl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + chunk, 1, 1] #[1, 1, 1, 1]
        inputs := #[v4d]
        outputs := #[(slVid, { shape := #[1, chunk, 1, 1], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_tr_{off}"
        op := .transpose #[0, 3, 2, 1]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, 1, 1, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChannelToRowChunks baseName v4d n fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Bridge a channel-contiguous tensor of shape `[1, n]` or `[1, n, 1, 1]` (physical `[1, n, 1, 1]`)
    into row-contiguous shape `outSh` (`[1, 1, n]` or `[1, 1, 1, n]`, physical `[1, 1, 1, n]`)
    via `.reshape #[1, n, 1, 1]` → (chunked when `n > 128`) `.transpose #[0, 3, 2, 1]` →
    `.reshape outSh`. -/
def emitChannelToRow (baseName : String) (inVid : ValueId) (n : Nat) (outSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, n, 1, 1]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, n, 1, 1], dtype := .fp16 })]
  }
  if n <= 128 then
    let vTr := nextVid + 1
    let outVid := nextVid + 2
    let tr : IRNode CoreOp := {
      name := s!"{baseName}_c2w"
      op := .transpose #[0, 3, 2, 1]
      inputs := #[v4d]
      outputs := #[(vTr, { shape := #[1, 1, 1, n], dtype := .fp16 })]
    }
    let r2 : IRNode CoreOp := {
      name := baseName
      op := .reshape outSh.toArray
      inputs := #[vTr]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    (nextVid + 3, outVid, [r1, tr, r2])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChannelToRowChunks baseName v4d n n 0 (nextVid + 1)
    let vCat := nv1
    let outVid := nv1 + 1
    let catNode : IRNode CoreOp := {
      name := s!"{baseName}_cat"
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(vCat, { shape := #[1, 1, 1, n], dtype := .fp16 })]
    }
    let r2 : IRNode CoreOp := {
      name := baseName
      op := .reshape outSh.toArray
      inputs := #[vCat]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    (nv1 + 2, outVid, [r1] ++ chunkNds ++ [catNode, r2])

/-- Emit a CoreIR reshape from `inCoreSh` to `outCoreSh`, inserting a transpose bridge when
    crossing between row-contiguous `[1, 1, n]`/`[1, 1, 1, n]` and channel-contiguous
    `[1, n]`/`[1, n, 1, 1]` (`n > 1`) where direct `planReshape` fails 64-byte row alignment. -/
def emitReshapeBridged (baseName : String) (inVid : ValueId) (inCoreSh outCoreSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  match inCoreSh, outCoreSh with
  | [1, 1, n], [1, n'] | [1, 1, 1, n], [1, n']
  | [1, 1, n], [1, n', 1, 1] | [1, 1, 1, n], [1, n', 1, 1] =>
    if n == n' && n > 1 then
      emitRowToChannel baseName inVid n outCoreSh nextVid
    else
      let rNode : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, nextVid, [rNode])
  | [1, n], [1, 1, n'] | [1, n], [1, 1, 1, n']
  | [1, n, 1, 1], [1, 1, n'] | [1, n, 1, 1], [1, 1, 1, n'] =>
    if n == n' && n > 1 then
      emitChannelToRow baseName inVid n outCoreSh nextVid
    else
      let rNode : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, nextVid, [rNode])
  | [1, c, h, w], [1, c', hw] | [1, c, h, w], [1, c', 1, hw] =>
    if c == c' && h > 1 && w > 0 && w % 32 != 0 && hw == h * w then
      emitFlattenHW baseName inVid c h w outCoreSh nextVid
    else
      let rNode : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, nextVid, [rNode])
  | _, _ =>
    let rNode : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nextVid + 1, nextVid, [rNode])

/-- Prepare one operand of a 2D `[M, K]` (`M ≥ 2`) PE binary fallback node by lifting any 2D
    `[r, c]` operand to CoreIR `[1, r, c]` (matching `liftOnnxTensorVal2DTo3D`) while leaving
    rank-0/rank-1 operands unchanged. -/
def liftBinaryOperand2D (opName baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat)
    (inName : String) (vid : ValueId) (sh : List Nat) (isConst : Bool) :
    Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) :=
  match sh with
  | [r, c] =>
    if isConst then
      match lookupOnnxInitSpec inits inName with
      | some spec =>
        let cNode : IRNode CoreOp := {
          name := s!"{baseName}_c3d"
          op := .const (.fp16 spec.fp16Bytes)
          inputs := #[]
          outputs := #[(nextVid, { shape := #[1, r, c], dtype := .fp16 })]
        }
        pure (nextVid + 1, nextVid, [1, r, c], [cNode])
      | none => throw s!"lowerOnnxToCore: {opName} missing initializer spec '{inName}'"
    else if r >= 2 && c >= 1 then
      pure (nextVid, vid, [1, r, c], [])
    else
      let (nv1, outVid, nds) :=
        emitReshapeBridged s!"{baseName}_r3d" vid (onnxShapeToCoreShape [r, c]) [1, r, c] nextVid
      pure (nv1, outVid, [1, r, c], nds)
  | _ => pure (nextVid, vid, sh, [])

/-- Emit two FP16 `.const` nodes splitting `bytes` at `mid` and concatenate them along `axis`. -/
def emitSplitConstConcat (baseName : String) (bytes : ByteArray) (mid : Nat)
    (sh0 sh1 outSh : Array Nat) (catName : String) (axis nextVid : Nat) :
    List (IRNode CoreOp) :=
  let c0 : IRNode CoreOp := {
    name := s!"{baseName}_c0"
    op := .const (.fp16 (bytes.extract 0 mid))
    inputs := #[]
    outputs := #[(nextVid, { shape := sh0, dtype := .fp16 })]
  }
  let c1 : IRNode CoreOp := {
    name := s!"{baseName}_c1"
    op := .const (.fp16 (bytes.extract mid bytes.size))
    inputs := #[]
    outputs := #[(nextVid + 1, { shape := sh1, dtype := .fp16 })]
  }
  let cat : IRNode CoreOp := {
    name := catName
    op := .concat axis
    inputs := #[nextVid, nextVid + 1]
    outputs := #[(nextVid + 2, { shape := outSh, dtype := .fp16 })]
  }
  [c0, c1, cat]

/-- Emit `.const` + self-`.concat 1` + `.slice` to materialize a single-row constant activation. -/
def emitDupSliceConst (baseName : String) (bytes : ByteArray)
    (sh dupSh slBeg slEnd slSt : Array Nat) (nextVid : Nat) :
    List (IRNode CoreOp) :=
  let c0 : IRNode CoreOp := {
    name := s!"{baseName}_c0"
    op := .const (.fp16 bytes)
    inputs := #[]
    outputs := #[(nextVid, { shape := sh, dtype := .fp16 })]
  }
  let cat : IRNode CoreOp := {
    name := s!"{baseName}_dup"
    op := .concat 1
    inputs := #[nextVid, nextVid]
    outputs := #[(nextVid + 1, { shape := dupSh, dtype := .fp16 })]
  }
  let sl : IRNode CoreOp := {
    name := s!"{baseName}_mat"
    op := .slice slBeg slEnd slSt
    inputs := #[nextVid + 1]
    outputs := #[(nextVid + 2, { shape := sh, dtype := .fp16 })]
  }
  [c0, cat, sl]

/-- Materialize a static FP16 initializer byte payload into a runtime CoreIR activation SSA value
    with logical shape `targetSh` (via `CoreOp.const` + `CoreOp.concat`, plus `.slice`/`.reshape`
    when needed so the payload is bundled into `constants.bin` with 0 `const_gen` tasks). -/
def materializeConstAsActivation (baseName : String) (bytes : ByteArray)
    (targetSh : List Nat) (nextVid : Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) :=
  match targetSh with
  | [1, r, c] =>
    if r == 0 || c == 0 || bytes.size != 2 * (r * c) then
      throw s!"lowerOnnxToCore: invalid constant materialization shape {targetSh}"
    else if r >= 2 then
      pure (nextVid + 3, nextVid + 2,
        emitSplitConstConcat baseName bytes (2 * c)
          #[1, 1, c] #[1, r - 1, c] #[1, r, c] s!"{baseName}_mat" 1 nextVid)
    else
      pure (nextVid + 3, nextVid + 2,
        emitDupSliceConst baseName bytes #[1, 1, c] #[1, 2, c]
          #[0, 0, 0] #[1, 1, c] #[1, 1, 1] nextVid)
  | [h, r, c] =>
    if h < 2 || r == 0 || c == 0 || bytes.size != 2 * (h * (r * c)) then
      throw s!"lowerOnnxToCore: invalid 3D constant materialization shape {targetSh}"
    else
      let splitNds := emitSplitConstConcat baseName bytes (2 * (r * c))
        #[1, 1, r, c] #[1, h - 1, r, c] #[1, h, r, c] s!"{baseName}_cat4" 1 nextVid
      let rsh : IRNode CoreOp := {
        name := s!"{baseName}_mat"
        op := .reshape #[h, r, c]
        inputs := #[nextVid + 2]
        outputs := #[(nextVid + 3, { shape := #[h, r, c], dtype := .fp16 })]
      }
      pure (nextVid + 4, nextVid + 3, splitNds ++ [rsh])
  | [1, h, r, c] =>
    if h == 0 || r == 0 || c == 0 || bytes.size != 2 * (h * (r * c)) then
      throw s!"lowerOnnxToCore: invalid 4D constant materialization shape {targetSh}"
    else if h >= 2 then
      pure (nextVid + 3, nextVid + 2,
        emitSplitConstConcat baseName bytes (2 * (r * c))
          #[1, 1, r, c] #[1, h - 1, r, c] #[1, h, r, c] s!"{baseName}_mat" 1 nextVid)
    else if r >= 2 then
      pure (nextVid + 3, nextVid + 2,
        emitSplitConstConcat baseName bytes (2 * c)
          #[1, 1, 1, c] #[1, 1, r - 1, c] #[1, 1, r, c] s!"{baseName}_mat" 2 nextVid)
    else
      pure (nextVid + 3, nextVid + 2,
        emitDupSliceConst baseName bytes #[1, 1, 1, c] #[1, 2, 1, c]
          #[0, 0, 0, 0] #[1, 1, 1, c] #[1, 1, 1, 1] nextVid)
  | _ =>
    throw s!"lowerOnnxToCore: unsupported constant materialization shape {targetSh}"

/-- Validate general ONNX `Concat` input shapes along normalized axis `ax` and compute the
    output shape matching `Vane.IR.evalConcat`. -/
def resolveOnnxConcatGeneralShape (ax : Nat) (inShapes : List (List Nat)) : Except String (List Nat) :=
  match inShapes with
  | [] => .error "lowerOnnxToCore: Concat expects >= 1 input"
  | sh0 :: _ =>
    let r := sh0.length
    if ax >= r || !sh0.all (· > 0) then
      .error s!"lowerOnnxToCore: Concat invalid axis {ax} or non-positive shape {sh0}"
    else
      let compat := inShapes.all fun sh =>
        sh.length == r &&
        sh.all (· > 0) &&
        (List.range r).all fun i => i == ax || sh.getD i 0 == sh0.getD i 0
      if !compat then
        .error s!"lowerOnnxToCore: Concat incompatible input shapes {inShapes} for axis {ax}"
      else
        let sumAxis := inShapes.foldl (fun acc sh => acc + sh.getD ax 0) 0
        let outSh := (List.range r).map fun i => if i == ax then sumAxis else sh0.getD i 0
        .ok outSh

/-- Check whether every prefix width sum (except the last) of 4D shapes `[1, c, h, w]` is 32-aligned. -/
def concatWPrefixAligned (acc : Nat) : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | [1, _, _, w] :: rest => (acc + w) % 32 == 0 && concatWPrefixAligned (acc + w) rest
  | _ => false

/-- Reshape each `[1, c, 1, wi]` operand (activation or FP16 initializer) to `[1, c, wi, 1]` so
    non-32-aligned 4D `H=1` W-axis `Concat` lowers cleanly via `CoreOp.concat 2` + reshape back. -/
def prepareConcatH1WInputs (baseName : String) (inits : List OnnxInitSpec) (cO : Nat)
    (nextVid : Nat) :
    List (String × ValueId × List Nat × Bool) →
    Except String (Nat × List ValueId × List (IRNode CoreOp))
  | [] => .ok (nextVid, [], [])
  | (nm, vid, sh, isConst) :: rest =>
    match sh with
    | [1, _, 1, wi] => do
      let (nv1, v1, nds1) ←
        if isConst then
          match lookupOnnxInitSpec inits nm with
          | some spec =>
            let cNd : IRNode CoreOp := {
              name := s!"{baseName}_cw_{nextVid}"
              op := .const (.fp16 spec.fp16Bytes)
              inputs := #[]
              outputs := #[(nextVid, { shape := #[1, cO, wi, 1], dtype := .fp16 })]
            }
            pure (nextVid + 1, nextVid, [cNd])
          | none => throw s!"lowerOnnxToCore: Concat missing initializer spec '{nm}'"
        else
          let rNd : IRNode CoreOp := {
            name := s!"{baseName}_rw_{nextVid}"
            op := .transpose #[0, 1, 3, 2]
            inputs := #[vid]
            outputs := #[(nextVid, { shape := #[1, cO, wi, 1], dtype := .fp16 })]
          }
          pure (nextVid + 1, nextVid, [rNd])
      let (nv2, vidsRest, ndsRest) ← prepareConcatH1WInputs baseName inits cO nv1 rest
      pure (nv2, v1 :: vidsRest, nds1 ++ ndsRest)
    | _ => throw s!"lowerOnnxToCore: Concat H=1 W-axis expected [1, {cO}, 1, W], got {sh}"

/-- Lift each 2D `[r, c]` operand (activation or FP16 initializer) to `[1, r, c]` for 2D `Concat`
    when the output shape `[m, k]` has `m ≥ 2`. -/
def prepareConcat2DInputs (baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat) :
    List (String × ValueId × List Nat × Bool) →
    Except String (Nat × List ValueId × List (IRNode CoreOp))
  | [] => .ok (nextVid, [], [])
  | (nm, vid, sh, isConst) :: rest => do
    let (nv1, v1, _, nds1) ← liftBinaryOperand2D "Concat" s!"{baseName}_{nextVid}" inits nextVid nm vid sh isConst
    let (nv2, vidsRest, ndsRest) ← prepareConcat2DInputs baseName inits nv1 rest
    pure (nv2, v1 :: vidsRest, nds1 ++ ndsRest)

/-- Verify that every FP16 initializer input passed directly to `Concat` has no NaN words
    (so promoting initializer words into an activation preserves `AllNonNaN`). -/
def checkConcatConstsNonNaN (inits : List OnnxInitSpec) :
    List (String × ValueId × List Nat × Bool) → Except String Unit
  | [] => .ok ()
  | (nm, _, _, isConst) :: rest => do
    if isConst then
      match lookupOnnxInitSpec inits nm with
      | some spec =>
        if !(f16BytesToWords spec.fp16Bytes).all (fun w => !isF16NaN w) then
          throw s!"lowerOnnxToCore: Concat initializer '{nm}' contains NaN"
      | none => throw s!"lowerOnnxToCore: Concat missing initializer spec '{nm}'"
    checkConcatConstsNonNaN inits rest

/-- Classification of multi-input ONNX `Concat` lowering strategy. -/
inductive ConcatLoweringMode where
  | h1w (cO wO : Nat)
  | lift2D (m k : Nat)
  | direct

/-- Select the multi-input ONNX `Concat` lowering strategy for normalized axis `ax`. -/
def classifyConcatMode (ax : Nat) (inShapes : List (List Nat)) (outShape : List Nat) :
    ConcatLoweringMode :=
  match outShape with
  | [1, cO, 1, wO] =>
    if ax == 3 && !concatWPrefixAligned 0 inShapes then .h1w cO wO else .direct
  | [m, k] =>
    if m >= 2 && k >= 1 then .lift2D m k else .direct
  | _ => .direct

/-- Emit a single direct CoreIR `.concat ax` node with logical output shape `outShape`. -/
def emitDirectConcat (baseName outName : String) (ax nextVid : Nat) (mp : OnnxLowerMap)
    (inVids : List ValueId) (outShape : List Nat) :
    Nat × OnnxLowerMap × List (IRNode CoreOp) :=
  let coreNode : IRNode CoreOp := {
    name := baseName
    op := .concat ax
    inputs := inVids.toArray
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  (nextVid + 1, (outName, nextVid, outShape, false) :: mp, [coreNode])

/-- Emit the CoreIR node(s) for a 4D `[1, c, h, w]` transpose under effective permutation `effPerm`. -/
def emitTranspose4DCore (baseName : String) (inVid : ValueId) (c h w : Nat)
    (effPerm : Array Nat) (outShape : List Nat) (nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if effPerm == #[0, 1, 3, 2] then
    emitChunkedTransposeHW baseName inVid c h w nextVid
  else if effPerm == #[0, 3, 2, 1] then
    emitChunkedTransposeC4D baseName inVid c h w w h #[0, 3, 2, 1] nextVid
  else if effPerm == #[0, 2, 3, 1] then
    emitChunkedTransposeC4D baseName inVid c h w h w #[0, 2, 3, 1] nextVid
  else if effPerm == #[0, 3, 1, 2] then
    emitChunkedTransposeH312 baseName inVid c h w nextVid
  else
    let coreNode : IRNode CoreOp := {
      name := baseName
      op := .transpose effPerm
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    (nextVid + 1, nextVid, [coreNode])

/-- Emit a 3D `[1, m, k]` transpose bridged through 4D `[1, m, 1, k] -> trOutSh -> outSh3d`. -/
def emitTranspose3DVia4D (baseName : String) (inVid : ValueId) (m k : Nat)
    (perm4d trOutSh outSh3d : Array Nat) (nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v1 := nextVid
  let v2 := nextVid + 1
  let outVid := nextVid + 2
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, m, 1, k]
    inputs := #[inVid]
    outputs := #[(v1, { shape := #[1, m, 1, k], dtype := .fp16 })]
  }
  let trNode : IRNode CoreOp := {
    name := s!"{baseName}_tr"
    op := .transpose perm4d
    inputs := #[v1]
    outputs := #[(v2, { shape := trOutSh, dtype := .fp16 })]
  }
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape outSh3d
    inputs := #[v2]
    outputs := #[(outVid, { shape := outSh3d, dtype := .fp16 })]
  }
  (nextVid + 3, outVid, [r1, trNode, r2])

/-- Verify every `Split` output tensor name is non-empty, pairwise distinct, and disjoint from
    `mp`, `int64Inits`, `quantInits`, and `deqMp`. -/
def checkSplitOutputsFreshLower (int64Inits : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap)
    (deqMp : OnnxDeqLowerMap) (mp : OnnxLowerMap) (seen : List String) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if name.isEmpty then
      .error "lowerOnnxToCore: Split output name is empty"
    else if seen.contains name || (lookupLowerMap mp name).isSome ||
            (onnxInt64EnvLookup int64Inits name).isSome ||
            (onnxQuantInitLookup quantInits name).isSome ||
            (lookupDeqLowerMap deqMp name).isSome then
      .error s!"lowerOnnxToCore: duplicate SSA tensor name '{name}'"
    else
      checkSplitOutputsFreshLower int64Inits quantInits deqMp mp (name :: seen) rest

/-- Sequentially emit CoreIR `.slice` (and optional `[1, 1, o1] -> [1, o1]` unlift) nodes for each
    `(outName, sz)` output of an ONNX `Split` node, binding all `K` outputs into `mp`. -/
def lowerSplitOutputsAux (baseName : String) (inVid : ValueId) (inShape : List Nat)
    (ax offset nextVid : Nat) (mp : OnnxLowerMap) :
    List String → List Nat → Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))
  | [], [] => .ok (nextVid, mp, [])
  | outName :: restNames, sz :: restSizes => do
    let rank := inShape.length
    let beg := (Array.replicate rank 0).set! ax offset
    let en := inShape.toArray.set! ax (offset + sz)
    let st := Array.replicate rank 1
    if !validSliceParams inShape beg en st then
      throw s!"lowerOnnxToCore: Split invalid slice bounds for '{outName}' shape={inShape} axis={ax} [{offset}, {offset + sz})"
    let outShape := sliceShape inShape beg en st
    if (onnxShapeToDims? outShape).isNone then
      throw s!"lowerOnnxToCore: Split output '{outName}' has unsupported shape {outShape}"
    let outBase := s!"{baseName}_{outName}"
    let (nv1, outVid, nds1) :=
      if inShape.length == 2 && inShape.getD 0 0 >= 2 then
        let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
        let en3 := #[1, en.getD 0 0, en.getD 1 0]
        let st3 := #[1, st.getD 0 0, st.getD 1 0]
        let o0 := outShape.getD 0 0
        let o1 := outShape.getD 1 0
        let slVid := nextVid
        let slNode : IRNode CoreOp := {
          name := if o0 == 1 then s!"{outBase}_sl3" else outBase
          op := .slice beg3 en3 st3
          inputs := #[inVid]
          outputs := #[(slVid, { shape := #[1, o0, o1], dtype := .fp16 })]
        }
        if o0 == 1 then
          let (nv2, rVid, rshNds) := emitReshapeBridged outBase slVid [1, 1, o1] [1, o1] (nextVid + 1)
          (nv2, rVid, slNode :: rshNds)
        else
          (nextVid + 1, slVid, [slNode])
      else
        let slNode : IRNode CoreOp := {
          name := outBase
          op := .slice beg en st
          inputs := #[inVid]
          outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
        }
        (nextVid + 1, nextVid, [slNode])
    let (nvRest, mpRest, ndsRest) ←
      lowerSplitOutputsAux baseName inVid inShape ax (offset + sz) nv1
        ((outName, outVid, outShape, false) :: mp) restNames restSizes
    pure (nvRest, mpRest, nds1 ++ ndsRest)
  | _, _ =>
    .error "lowerOnnxToCore: Split output count mismatch"

/-- Validate a `Pad` input shape (`[1, C, H, W]` or `[1, C, T]` with dims in `1..65535`),
    returning `(is3D, c, h, w)`. -/
def resolvePadInputShape (xShape : List Nat) : Except String (Bool × Nat × Nat × Nat) :=
  match xShape with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: Pad 4D input dims out of range [1, {c}, {h}, {w}]"
    else
      pure (false, c, h, w)
  | [1, c, t] =>
    if c == 0 || t == 0 || c > 65535 || t > 65535 then
      throw s!"lowerOnnxToCore: Pad 3D input dims out of range [1, {c}, {t}]"
    else
      pure (true, c, 1, t)
  | other =>
    throw s!"lowerOnnxToCore: Pad expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"

/-- Emit constant fill tensor(s) and a single `.concat axis` CoreIR node to pad a 4D tensor
    along `axis ∈ {1, 2, 3}` when `p0 > 0 || p1 > 0` (otherwise a no-op).
    Returns `(nextVid', outVid, emittedNodes)`. -/
def emitPadAxis (baseName tag : String) (axis : Nat)
    (curVid : ValueId) (shPre shPost shOut : List Nat)
    (p0 p1 : Nat) (fillWord : UInt16) (nv : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if p0 > 0 || p1 > 0 then
    let (nv1, preVids, preNds) :=
      if p0 > 0 then
        let preNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_pre"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPre)))
          inputs := #[]
          outputs := #[(nv, { shape := shPre.toArray, dtype := .fp16 })]
        }
        (nv + 1, [nv], [preNd])
      else
        (nv, [], [])
    let (nv2, postVids, postNds) :=
      if p1 > 0 then
        let postNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_post"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPost)))
          inputs := #[]
          outputs := #[(nv1, { shape := shPost.toArray, dtype := .fp16 })]
        }
        (nv1 + 1, [nv1], [postNd])
      else
        (nv1, [], [])
    let outVid := nv2
    let catNd : IRNode CoreOp := {
      name := s!"{baseName}_{tag}"
      op := .concat axis
      inputs := (preVids ++ [curVid] ++ postVids).toArray
      outputs := #[(outVid, { shape := shOut.toArray, dtype := .fp16 })]
    }
    (nv2 + 1, outVid, preNds ++ postNds ++ [catNd])
  else
    (nv, curVid, [])

/-- Unpack a validated non-negative `pads` list (`length 6` for 3D `[1, C, T]` or `length 8` for
    4D `[1, C, H, W]`, rejecting non-zero batch pads) into `(pC0, pH0, pW0, pC1, pH1, pW1)`. -/
def unpackPadTuple (is3D : Bool) (padsName : String) (padsNat : List Nat) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat) :=
  if is3D then
    match padsNat with
    | [pN0, pC0, pT0, pN1, pC1, pT1] =>
      if pN0 != 0 || pN1 != 0 then
        .error s!"lowerOnnxToCore: Pad batch pads must be 0, got [{pN0}, {pN1}]"
      else
        .ok (pC0, 0, pT0, pC1, 0, pT1)
    | _ =>
      .error s!"lowerOnnxToCore: Pad 3D pads initializer '{padsName}' must have length 6, got {padsNat.length}"
  else
    match padsNat with
    | [pN0, pC0, pH0, pW0, pN1, pC1, pH1, pW1] =>
      if pN0 != 0 || pN1 != 0 then
        .error s!"lowerOnnxToCore: Pad batch pads must be 0, got [{pN0}, {pN1}]"
      else
        .ok (pC0, pH0, pW0, pC1, pH1, pW1)
    | _ =>
      .error s!"lowerOnnxToCore: Pad 4D pads initializer '{padsName}' must have length 8, got {padsNat.length}"

/-- Resolve the optional scalar non-NaN static FP16 `constant_value` initializer for `Pad`,
    canonicalizing `-0.0 → +0.0` (defaulting to `+0.0 = 0x0000` when omitted). -/
def resolvePadFillWord (inits : List OnnxInitSpec) (constValName? : Option String) :
    Except String UInt16 :=
  match constValName? with
  | none => .ok 0x0000
  | some cvName =>
    match lookupOnnxInitSpec inits cvName with
    | none =>
      .error s!"lowerOnnxToCore: Pad constant_value '{cvName}' must be a static FP16 initializer"
    | some cvSpec =>
      if cvSpec.shape != [] && cvSpec.shape != [1] then
        .error s!"lowerOnnxToCore: Pad constant_value must be scalar ([] or [1]), got shape {cvSpec.shape}"
      else
        let raw := (f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000
        if isF16NaN raw then
          .error s!"lowerOnnxToCore: Pad constant_value '{cvName}' must not be NaN"
        else
          .ok (canonicalZeroF16 raw)

end Vane.Frontend.Lower
