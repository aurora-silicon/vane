module

public import Vane.Alloc
public import Vane.Pool
import Vane.Program
import Vane.Tiling

public section

namespace Vane.Pool

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Alloc
open Vane.Tiling
open Vane.Program
open Vane.Pe

private def maxEndOf (rs : List Range) : Nat :=
  rs.foldl (fun acc r => max acc r.hi) 0

private def placeTwoTemps (occupied : List Range) (srcSz resSz : Nat) (srcIsL2 resIsL2 : Bool) :
    Option (Nat × Nat × Nat) := Id.run do
  let mut occ := occupied
  let mut sb := 0
  let mut rb := 0
  let mut peak := maxEndOf occupied
  if !srcIsL2 then
    let sz := alignUp srcSz dmaLineBytes
    match findFreeOffset occ sz l2CapacityBytes with
    | none => return none
    | some off =>
      sb := off
      peak := max peak (off + sz)
      occ := { base := off, bytes := sz } :: occ
  if !resIsL2 then
    let sz := alignUp resSz dmaLineBytes
    match findFreeOffset occ sz l2CapacityBytes with
    | none => return none
    | some off =>
      rb := off
      peak := max peak (off + sz)
  some (sb, rb, peak)

/-- Budget-aware O(1) tile chooser for `pePool` respecting `occupied` live L2 ranges. -/
def choosePePoolTilingForL2
    (target : Target) (c : Nat) (gh gw : PoolAxisGeom)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) : Except String PePoolPlan := do
  let owAligned := alignUp gw.out 8
  let mut best? : Option (PePoolPlan × Nat × Nat × Nat) := none

  for step in [:5] do
    let k := 9 - step
    let stripW := (1 : Nat) <<< k
    let direct := if resIsL2 then false else pePoolDirect target gw.out k
    let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
    let row := 2 * px
    let u := c * row
    let drow := 2 * min owAligned (max stripW 32)
    let du := c * drow
    let tryTh := fun (th : Nat) =>
      let srcSz := if srcIsL2 then 0 else alignUp (poolInRows gh.used gh.k gh.sEff gh.padBefore gh.out th false * u) dmaLineBytes
      let resSz :=
        if resIsL2 then 0
        else if direct then peDirectResBytes c drow th
        else alignUp (th * du) dmaLineBytes
      placeTwoTemps occupied srcSz resSz srcIsL2 resIsL2

    let found? : Option (Nat × Nat × Nat × Nat) := Id.run do
      if let some (sb, rb, pk) := tryTh gh.out then
        return some (gh.out, sb, rb, pk)
      if gh.out <= 1 then
        return none
      let mut lo := 1
      let mut hi := gh.out - 1
      let mut b : Option (Nat × Nat × Nat × Nat) := none
      for _ in [:64] do
        if !(lo <= hi) then break
        let mid := (lo + hi) / 2
        match tryTh mid with
        | some (sb, rb, pk) =>
          b := some (mid, sb, rb, pk)
          lo := mid + 1
        | none =>
          if mid == 0 then break
          hi := mid - 1
      return b

    if let some (th, sb, rb, pk) := found? then
      let strips := ceilDiv owAligned stripW * ceilDiv gh.out th
      let area := stripW * th
      let plan : PePoolPlan := {
        k := k, tileHeight := th, direct := direct,
        srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk
      }
      let isBetter := match best? with
        | none => true
        | some (bp, bStrips, bArea, bStripW) =>
          if strips != bStrips then strips < bStrips
          else if plan.direct != bp.direct then plan.direct
          else if area != bArea then area > bArea
          else stripW < bStripW
      if isBetter then
        best? := some (plan, strips, area, stripW)

  match best? with
  | some (winner, _, _, _) => pure winner
  | none => throw s!"no legal {target.name} PE pool tiling fits available L2 budget (C={c}, out={gh.out}x{gw.out})"

/-- Budget-aware O(1) tile chooser for `peReduce` respecting `occupied` live L2 ranges. -/
def choosePeReduceTilingForL2
    (target : Target) (w : Nat) (ax : PeReduceAxisMap)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) : Except String PeReducePlan := do
  let wAligned := alignUp w 8
  let resSz := if resIsL2 then 0 else 2048
  if srcIsL2 then
    -- Force k = 9 (zero L2 cost since srcSz = 0) so m = min (9 - k) (ceilLog2 th) = 0;
    -- m > 0 packs 2^m rows into the 11-bit PE tree and diverges from 24-bit sH accumulation.
    -- Silicon's PE reduction partial-sum SRAM holds 384 channels (`0..383`); multi-pass
    -- reductions (`sH > 1 || sD > 1 || w > 512`) corrupt channels `>= 384`.
    -- Multi-tile (`w > 512`) with `th > 1` accumulates strip-major inside each tile rather
    -- than row-major, so cap `th := 1` whenever `w > 512`.
    let k := 9
    if ax.sC > 384 && (ax.sH > 1 || ax.sD > 1 || w > 512) then
      throw s!"no legal {target.name} PE reduce L2 tiling: multi-pass sC={ax.sC} > 384 (sH={ax.sH}, sD={ax.sD}, W={w}, k={k})"
    let th := if w <= 512 then ax.sH else 1
    match placeTwoTemps occupied 0 resSz true resIsL2 with
    | some (_, rb, pk) =>
      return { k := k, tileHeight := th, direct := !resIsL2, srcStageBase := 0, resStageBase := rb, l2TaskPeak := pk }
    | none =>
      throw s!"no legal {target.name} PE reduce L2 result staging fits available L2 budget"

  let mut best? : Option (PeReducePlan × Nat × Nat × Nat) := none
  for step in [:5] do
    let k := 9 - step
    let stripW := (1 : Nat) <<< k
    if ax.sC > 384 && (ax.sH > 1 || ax.sD > 1 || w > stripW) then
      continue
    let px := min wAligned (max stripW 32)
    let row := 2 * px
    let u := ax.sC * ax.sD * row
    let tryTh := fun (th : Nat) =>
      let srcSz := alignUp (th * u) dmaLineBytes
      placeTwoTemps occupied srcSz resSz false resIsL2

    -- Cap maxTh to 1 whenever k < 9 (guarantees m = 0) or w > 512 (keeps multi-tile row-major).
    let maxTh := if k == 9 && w <= 512 then ax.sH else 1
    let found? : Option (Nat × Nat × Nat × Nat) := Id.run do
      if let some (sb, rb, pk) := tryTh maxTh then
        return some (maxTh, sb, rb, pk)
      if maxTh <= 1 then
        return none
      let mut lo := 1
      let mut hi := maxTh - 1
      let mut b : Option (Nat × Nat × Nat × Nat) := none
      for _ in [:64] do
        if !(lo <= hi) then break
        let mid := (lo + hi) / 2
        match tryTh mid with
        | some (sb, rb, pk) =>
          b := some (mid, sb, rb, pk)
          lo := mid + 1
        | none =>
          if mid == 0 then break
          hi := mid - 1
      return b

    if let some (th, sb, rb, pk) := found? then
      let strips := ceilDiv wAligned stripW * ceilDiv ax.sH th
      let area := stripW * th
      let plan : PeReducePlan := {
        k := k, tileHeight := th, direct := !resIsL2, srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk
      }
      let isBetter := match best? with
        | none => true
        | some (_, bStrips, bArea, bStripW) =>
          if strips != bStrips then strips < bStrips
          else if area != bArea then area > bArea
          else stripW < bStripW
      if isBetter then
        best? := some (plan, strips, area, stripW)

  match best? with
  | some (winner, _, _, _) => pure winner
  | none => throw s!"no legal {target.name} PE reduce tiling fits available L2 budget (sC={ax.sC}, sH={ax.sH}, sD={ax.sD}, W={w})"

/-- Budget-aware O(1) tile chooser for weightless `nePool` respecting `occupied` live L2 ranges. -/
def chooseNePoolTilingForL2
    (target : Target) (c : Nat) (gh gw : PoolAxisGeom)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) : Except String NeWeightlessPlan := do
  let owAligned := alignUp gw.out 8
  let resSz := if resIsL2 then 0 else neDirectResBytes 4 0 0 0
  let mut best? : Option (NeWeightlessPlan × Nat × Nat × Nat) := none

  for shP in [:3] do
    let stripW := 128 >>> shP
    let px := poolStripPx gw.used gw.k gw.sEff gw.padBefore stripW gw.out
    let row := 2 * px
    let u := c * row
    let tryTh := fun (th : Nat) =>
      let srcSz := if srcIsL2 then 0 else alignUp (poolInRows gh.used gh.k gh.sEff gh.padBefore gh.out th true * u) dmaLineBytes
      placeTwoTemps occupied srcSz resSz srcIsL2 resIsL2

    let found? : Option (Nat × Nat × Nat × Nat) := Id.run do
      if let some (sb, rb, pk) := tryTh gh.out then
        return some (gh.out, sb, rb, pk)
      if gh.out <= 1 then
        return none
      let mut lo := 1
      let mut hi := gh.out - 1
      let mut b : Option (Nat × Nat × Nat × Nat) := none
      for _ in [:64] do
        if !(lo <= hi) then break
        let mid := (lo + hi) / 2
        match tryTh mid with
        | some (sb, rb, pk) =>
          b := some (mid, sb, rb, pk)
          lo := mid + 1
        | none =>
          if mid == 0 then break
          hi := mid - 1
      return b

    if let some (th, sb, rb, pk) := found? then
      let strips := ceilDiv owAligned stripW * ceilDiv gh.out th
      let area := stripW * th
      let plan : NeWeightlessPlan := {
        logNE := 4, f := 4, fat := 0, shPref := shP, shMax := shP,
        tileHeight := th, direct := !resIsL2,
        srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk
      }
      let isBetter := match best? with
        | none => true
        | some (_, bStrips, bArea, bStripW) =>
          if strips != bStrips then strips < bStrips
          else if area != bArea then area > bArea
          else stripW < bStripW
      if isBetter then
        best? := some (plan, strips, area, stripW)

  match best? with
  | some (winner, _, _, _) => pure winner
  | none => throw s!"no legal {target.name} NE pool tiling fits available L2 budget (C={c}, out={gh.out}x{gw.out})"

/-- Budget-aware O(1) tile chooser for weightless `neChannelReduce` respecting `occupied` live L2 ranges. -/
def chooseNeChannelReduceTilingForL2
    (target : Target) (dims : TensorDims)
    (srcIsL2 resIsL2 : Bool) (occupied : List Range) : Except String NeWeightlessPlan := do
  let wAligned := alignUp dims.w 8
  let resSz := if resIsL2 then 0 else neDirectResBytes 4 0 0 0
  let mut best? : Option (NeWeightlessPlan × Nat × Nat × Nat) := none

  for shP in [:3] do
    let stripW := 128 >>> shP
    let px := min wAligned stripW
    let row := 2 * px
    let u := dims.c * row
    let tryTh := fun (th : Nat) =>
      let srcSz := if srcIsL2 then 0 else alignUp (th * u) dmaLineBytes
      placeTwoTemps occupied srcSz resSz srcIsL2 resIsL2

    let found? : Option (Nat × Nat × Nat × Nat) := Id.run do
      if let some (sb, rb, pk) := tryTh dims.h then
        return some (dims.h, sb, rb, pk)
      if dims.h <= 1 then
        return none
      let mut lo := 1
      let mut hi := dims.h - 1
      let mut b : Option (Nat × Nat × Nat × Nat) := none
      for _ in [:64] do
        if !(lo <= hi) then break
        let mid := (lo + hi) / 2
        match tryTh mid with
        | some (sb, rb, pk) =>
          b := some (mid, sb, rb, pk)
          lo := mid + 1
        | none =>
          if mid == 0 then break
          hi := mid - 1
      return b

    if let some (th, sb, rb, pk) := found? then
      let strips := ceilDiv wAligned stripW * ceilDiv dims.h th
      let area := stripW * th
      let plan : NeWeightlessPlan := {
        logNE := 4, f := 4, fat := 0, shPref := shP, shMax := shP,
        tileHeight := th, direct := !resIsL2,
        srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk
      }
      let isBetter := match best? with
        | none => true
        | some (_, bStrips, bArea, bStripW) =>
          if strips != bStrips then strips < bStrips
          else if area != bArea then area > bArea
          else stripW < bStripW
      if isBetter then
        best? := some (plan, strips, area, stripW)

  match best? with
  | some (winner, _, _, _) => pure winner
  | none => throw s!"no legal {target.name} NE channel reduce tiling fits available L2 budget (dims={repr dims})"


end Vane.Pool
