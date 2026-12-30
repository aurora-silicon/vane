module

public import Vane.Backend.SyncAndEmit.Types
public import Vane.Reach

@[expose] public section

namespace Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Reach
open Vane.Alloc
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Ane
open Vane.Machine


-- ============================================================================
-- Phase 2: Unified S1–S5 Synchronization & Barrier Fixpoint Solver
-- ============================================================================

def intervalsOverlap (lo1 hi1 lo2 hi2 : Nat) : Bool :=
  lo1 < hi2 && lo2 < hi1

def latestEngineBefore (pre : Array PreparedEmitTask) (eng : Engine) (i : Nat) : Option Nat := Id.run do
  let mut best : Option Nat := none
  for j in [:i] do
    if pre[j]!.task.engine == eng then best := some j
  return best

def latestScratchWriterBefore (pre : Array PreparedEmitTask) (i lo hi : Nat) : Option Nat := Id.run do
  let mut latestW? : Option Nat := none
  for j in [:i] do
    for a in pre[j]!.dramAccesses do
      if a.resource == .scratch && a.isWrite && intervalsOverlap a.lo a.hi lo hi then
        latestW? := some j
  return latestW?

def anyActiveMultiBatchScratchWriterBefore (pre : Array PreparedEmitTask) (i lo hi : Nat) : Bool := Id.run do
  let mut writers : Array (Nat × VerifiedDramAccess) := #[]
  for j in [:i] do
    for a in pre[j]!.dramAccesses do
      if a.resource == .scratch && a.isWrite && intervalsOverlap a.lo a.hi lo hi then
        writers := writers.push (j, a)
  for idx in [:writers.size] do
    let (j, a) := writers[idx]!
    if pre[j]!.task.isMultiBatch then
      let ovLo := max a.lo lo
      let ovHi := min a.hi hi
      let mut laterCovs : List WriteCoverage := []
      for idx2 in [idx + 1 : writers.size] do
        let (j2, a2) := writers[idx2]!
        if j2 > j then
          let cov2 := match a2.coverage with
            | .sparse =>
              match pre[j2]!.task.op with
              | .dmaView .. => .sparse
              | _ => .dense a2.lo a2.hi
            | other => other
          laterCovs := cov2 :: laterCovs
      let laterIvs := effectiveCoveredIntervals laterCovs
      if !intervalsCover laterIvs ovLo ovHi then return true
  return false

def taskKindOf (mt : MachineTask) : TaskKind :=
  match mt.tilePlan with
  | .neConv .. => .neConv
  | .neAct .. => .neAct
  | .nePool .. => .nePool
  | .neChannelReduce .. => .neChannelReduce
  | .neMatmul .. => .neMatmul
  | .dmaView .. => .neView
  | .pe .. => .peOp
  | .pePool .. => .pePool
  | .peReduce .. => .peReduce

/-- Clear redundant L2 handoff bits when stronger whole-task wait bits (`waitNe5`/`waitPe22`) are set. -/
def cleanupRedundantHandoffs (s : TaskSyncInfo) : TaskSyncInfo :=
  { s with
    src1HandoffNe := s.src1HandoffNe && !s.src1WaitNe5
    src1HandoffPe := s.src1HandoffPe && !s.src1WaitPe22
    src2HandoffNe := s.src2HandoffNe && !s.src2WaitNe5
    src2HandoffPe := s.src2HandoffPe && !s.src2WaitPe22 }

/-- Assemble `VerifiedTaskFootprint` array from prepared tasks and current `TaskSyncInfo`s. -/
def buildSyncFootprints (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) : Array VerifiedTaskFootprint :=
  Array.ofFn (n := pre.size) fun i => {
    taskIndex := i.val
    kind := taskKindOf pre[i.val]!.task
    engine := pre[i.val]!.task.engine
    isMultiBatch := pre[i.val]!.task.isMultiBatch
    extProducerTask := pre[i.val]!.extProducerTask?
    l2Accesses := pre[i.val]!.l2Accesses
    dramAccesses := pre[i.val]!.dramAccesses
    sync := syncs[i.val]!
  }

/-- Pure predicate checked by `computeSynchronization` for a conflicting DRAM pair `(a, b)` on `k < i`. -/
def syncDramPairSatisfied
    (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPe : Option Nat)
    (k i : Nat) (a b : VerifiedDramAccess) : Bool :=
  let ti := fps[i]!
  let hb := fun x y => reachB hbTbl x y
  let hbEq := fun x y => x == y || hb x y
  if b.port == .kernel then
    match ti.extProducerTask with
    | some p => hbEq k p
    | none => true
  else if ti.engine == .ne && b.port == .src1Dma then
    ti.sync.src1DepKind == 1 && ti.sync.src1DepDist == 0 && hbEq k (i - 1)
  else if ti.engine == .pe && b.port == .src2Dma then
    vSrc2Kind fps hbEq k i || vSrc2Wait22 ti hbEq latestPe k || vSrc2Wait5 fps hbEq k i
  else if ti.engine == .ne && ti.sync.hasSrc1Dma && b.port != .resDma then
    ti.sync.src1DepKind == 1 && ti.sync.src1DepDist == 0 && hbEq k (i - 1)
  else if a.isWrite && !b.isWrite then
    hb k i || vDramRawKind fps hbEq k i
  else
    hb k i

/-- Pure predicate checked by `computeSynchronization` for a conflicting L2 pair `(a, b)` on `k < i`. -/
def syncL2PairSatisfied
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat) (a b : VerifiedL2Access) : Bool :=
  vL2PairOrdered fps hbTbl hblTbl latestNe latestPe k i a b

/-- Pure predicate checked by `computeSynchronization` for a `BufferDonation` barrier. -/
def syncDonationSatisfied (hbTbl : Array (Array Bool)) (d : BufferDonation) : Bool :=
  reachB hbTbl d.lastReadTask d.firstWriteTask

/-- `true` iff `tk` reads a donated input surface and `ti` writes an output surface, requiring
    all-pairs happens-before `reachB hbTbl k i` so cross-engine multi-reader donations never race. -/
def syncDonationPairConflict (donations : Array BufferDonation)
    (tk ti : VerifiedTaskFootprint) : Bool :=
  donations.any fun d =>
    tk.dramAccesses.any (fun a =>
      match a.resource with
      | .surface idx _ => idx == d.inputSurfIdx && !a.isWrite
      | _ => false) &&
    ti.dramAccesses.any (fun b =>
      match b.resource with
      | .surface _ _ => b.isWrite
      | _ => false)

/-- Monotone wait-bit update on `src1` for prior engine `eng`, clearing dominated handoff bits. -/
def syncSetSrc1Wait (s : TaskSyncInfo) (eng : Engine) : TaskSyncInfo × Bool :=
  match eng with
  | .ne =>
    if !s.src1WaitNe5 then ({ s with src1WaitNe5 := true, src1HandoffNe := false }, true)
    else (s, false)
  | .pe =>
    if !s.src1WaitPe22 then ({ s with src1WaitPe22 := true, src1HandoffPe := false }, true)
    else (s, false)

/-- Monotone wait-bit update on `src2` for prior engine `eng`. -/
def syncSetSrc2Wait (s : TaskSyncInfo) (eng : Engine) : TaskSyncInfo × Bool :=
  match eng with
  | .ne =>
    if !s.src2WaitNe5 then ({ s with src2WaitNe5 := true }, true)
    else (s, false)
  | .pe =>
    if !s.src2WaitPe22 then ({ s with src2WaitPe22 := true }, true)
    else (s, false)

/-- Total bounded universal quantifier over `0 ≤ i < n` (matching `Vane.Verify.allLt`). -/
def syncAllLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => syncAllLt p n && p n

/-- Exact convergence predicate of `computeSynchronization`: returns `true` iff every conflicting
    DRAM pair, conflicting L2 pair, and active `BufferDonation` is already satisfied under
    `buildHBReachTables (buildSyncFootprints pre syncs)`. -/
def syncStateConverged
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (syncs : Array TaskSyncInfo) : Bool :=
  let fps := buildSyncFootprints pre syncs
  let (hbTbl, hblTbl) := buildHBReachTables fps
  let (latestNeArr, latestPeArr) := vLatestEngArrays fps
  let n := fps.size
  syncAllLt (fun i =>
    if i == 0 then true
    else
      let ti := fps[i]!
      let latestNe := latestNeArr[i]!
      let latestPe := latestPeArr[i]!
      syncAllLt (fun k =>
        let tk := fps[k]!
        let dramOk :=
          syncAllLt (fun ia =>
            let a := tk.dramAccesses[ia]!
            syncAllLt (fun ib =>
              let b := ti.dramAccesses[ib]!
              if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
                syncDramPairSatisfied fps hbTbl latestPe k i a b
              else true) ti.dramAccesses.size) tk.dramAccesses.size
        let l2Ok :=
          syncAllLt (fun ia =>
            let a := tk.l2Accesses[ia]!
            syncAllLt (fun ib =>
              let b := ti.l2Accesses[ib]!
              if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
                syncL2PairSatisfied fps hbTbl hblTbl latestNe latestPe k i a b
              else true) ti.l2Accesses.size) tk.l2Accesses.size
        let donOk :=
          if syncDonationPairConflict donations tk ti then
            reachB hbTbl k i
          else true
        dramOk && l2Ok && donOk) i) n &&
  syncAllLt (fun di =>
    let d := donations[di]!
    if d.firstWriteTask < n && d.lastReadTask < d.firstWriteTask then
      syncDonationSatisfied hbTbl d
    else true) donations.size

/-- Fast O(N^2) rebuild of transitive-closure reachability tables `(hbTbl, hblTbl)` matching
    `buildHBReachTables (buildSyncFootprints pre syncs)` by maintaining running unions of
    reachable predecessors over prior NE tasks. -/
def rebuildHBReachTablesFast
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (syncs : Array TaskSyncInfo) : Array (Array Bool) × Array (Array Bool) := Id.run do
  let n := pre.size
  let mut hbTbl : Array (Array Bool) := Array.mkEmpty n
  let mut hblTbl : Array (Array Bool) := Array.mkEmpty n
  let mut hbNeUnion : Array Bool := Array.replicate n false
  let mut hblNeUnion : Array Bool := Array.replicate n false
  for r in [:n] do
    let sr := syncs[r]!
    let isPe := pre[r]!.task.engine == .pe
    let lp? := latestPeArr[r]!
    let mut hbRow : Array Bool :=
      if sr.src1WaitNe5 then hbNeUnion else Array.replicate n false
    if sr.src1WaitPe22 then
      if let some lp := lp? then
        let lpRow := hbTbl[lp]!
        hbRow := hbRow.set! lp true
        for k in [:lp] do
          if lpRow[k]! then
            hbRow := hbRow.set! k true
    let mut hblRow : Array Bool :=
      if sr.src1WaitNe5 then hblNeUnion else Array.replicate n false
    if sr.src1WaitPe22 || isPe then
      if let some lp := lp? then
        let lpRow := hblTbl[lp]!
        hblRow := hblRow.set! lp true
        for k in [:lp] do
          if lpRow[k]! then
            hblRow := hblRow.set! k true
    hbTbl := hbTbl.push hbRow
    hblTbl := hblTbl.push hblRow
    if pre[r]!.task.engine == .ne then
      hbNeUnion := hbNeUnion.set! r true
      hblNeUnion := hblNeUnion.set! r true
      for k in [:r] do
        if hbRow[k]! then
          hbNeUnion := hbNeUnion.set! k true
        if hblRow[k]! then
          hblNeUnion := hblNeUnion.set! k true
  return (hbTbl, hblTbl)

/-- Live mutable state threaded through one pass of `syncStep`. -/
structure SyncStepState where
  syncs : Array TaskSyncInfo
  fps : Array VerifiedTaskFootprint
  hbTbl : Array (Array Bool)
  hblTbl : Array (Array Bool)
  changed : Bool

/-- Update task `idx`'s `src1DepKind`/`src1DepDist` in `SyncStepState` (does not alter HB tables). -/
def syncStateSetDep (st : SyncStepState) (idx depKind depDist : Nat) : SyncStepState :=
  let sNew := { st.syncs[idx]! with src1DepKind := depKind, src1DepDist := depDist }
  { st with
    syncs := st.syncs.set! idx sNew
    fps := st.fps.set! idx { st.fps[idx]! with sync := sNew }
    changed := true }

/-- Apply `syncSetSrc1Wait`/`syncSetSrc2Wait` on `target` plus PE cascade chain (when `eng == .pe`),
    keeping `fps` in sync in O(1) per flipped task and rebuilding `(hbTbl, hblTbl)` in O(N^2) only
    when an HB-affecting bit (`src1WaitNe5` or `src1WaitPe22`) actually flips. -/
def syncStateApplyWait
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (isSrc2 : Bool) (k target : Nat) (eng : Engine) (st : SyncStepState) : SyncStepState := Id.run do
  let n := pre.size
  let mut syncs := st.syncs
  let mut fps := st.fps
  let mut changed := st.changed
  let mut hbDirty := false
  let (s', ch) := if isSrc2 then syncSetSrc2Wait syncs[target]! eng else syncSetSrc1Wait syncs[target]! eng
  if ch then
    syncs := syncs.set! target s'
    fps := fps.set! target { fps[target]! with sync := s' }
    changed := true
    if !isSrc2 then hbDirty := true
  if eng == .pe then
    let mut cur? := latestPeArr[target]!
    for _ in [:n] do
      match cur? with
      | some cur =>
        if k < cur && !(k == cur || reachB st.hbTbl k cur) then
          let (sc, c) := syncSetSrc1Wait syncs[cur]! .pe
          if c then
            syncs := syncs.set! cur sc
            fps := fps.set! cur { fps[cur]! with sync := sc }
            changed := true
            hbDirty := true
          cur? := latestPeArr[cur]!
        else
          break
      | none => break
  let (hbTbl, hblTbl) :=
    if hbDirty then rebuildHBReachTablesFast pre latestPeArr syncs
    else (st.hbTbl, st.hblTbl)
  return { syncs := syncs, fps := fps, hbTbl := hbTbl, hblTbl := hblTbl, changed := changed }

/-- One monotone fixpoint iteration of `computeSynchronization`. -/
def syncStep
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) : Array TaskSyncInfo × Bool := Id.run do
  let n := pre.size
  let initFps := buildSyncFootprints pre initSyncs
  let (initHbTbl, initHblTbl) := buildHBReachTables initFps
  let (latestNeArr, latestPeArr) := vLatestEngArrays initFps
  let mut st : SyncStepState := {
    syncs := initSyncs
    fps := initFps
    hbTbl := initHbTbl
    hblTbl := initHblTbl
    changed := false
  }

  for i in [1 : n] do
    let ti0 := initFps[i]!
    let latestNe := latestNeArr[i]!
    let latestPe := latestPeArr[i]!
    for kRev in [:i] do
      let k := i - 1 - kRev
      let tk0 := initFps[k]!

      -- A. DRAM conflicts
      for a in tk0.dramAccesses do
        for b in ti0.dramAccesses do
          if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
            if !syncDramPairSatisfied st.fps st.hbTbl latestPe k i a b then
              if b.port == .kernel then
                if let some p := ti0.extProducerTask then
                  if k < p then
                    st := syncStateApplyWait pre latestPeArr false k p tk0.engine st
              else if ti0.engine == .ne &&
                      (b.port == .src1Dma || (ti0.sync.hasSrc1Dma && b.port != .resDma)) then
                if st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0 then
                  st := syncStateSetDep st i 1 0
                if !(k == i - 1 || reachB st.hbTbl k (i - 1)) then
                  st := syncStateApplyWait pre latestPeArr false k (i - 1) tk0.engine st
                else
                  st := syncStateApplyWait pre latestPeArr false k i tk0.engine st
              else if ti0.engine == .pe && b.port == .src2Dma then
                st := syncStateApplyWait pre latestPeArr true k i tk0.engine st
              else
                st := syncStateApplyWait pre latestPeArr false k i tk0.engine st

      -- B. L2 conflicts (including cross-strip WAR/WAW when Vane.Alloc reuses rolling L2 slots!)
      for a in tk0.l2Accesses do
        for b in ti0.l2Accesses do
          if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
            if !syncL2PairSatisfied st.fps st.hbTbl st.hblTbl latestNe latestPe k i a b then
              if ti0.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
                st := syncStateApplyWait pre latestPeArr true k i tk0.engine st
              else if ti0.engine == .ne && ti0.sync.hasSrc1Dma &&
                      b.role != .resStage && b.role != .resL2 then
                if st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0 then
                  st := syncStateSetDep st i 1 0
                if !(k == i - 1 || reachB st.hbTbl k (i - 1)) then
                  st := syncStateApplyWait pre latestPeArr false k (i - 1) tk0.engine st
                let resNeedsR := a.role == .resStage || (a.role == .resL2 && tk0.isMultiBatch)
                if b.role == .src1Stage && resNeedsR then
                  st := syncStateApplyWait pre latestPeArr false k i tk0.engine st
              else
                st := syncStateApplyWait pre latestPeArr false k i tk0.engine st

      -- B2. All-pairs BufferDonation conflicts: every reader `k` of donated `inSurf` must HB every writer `i` of `outSurf`
      if syncDonationPairConflict donations tk0 ti0 then
        if !reachB st.hbTbl k i then
          st := syncStateApplyWait pre latestPeArr false k i tk0.engine st

    -- C. Explicit happens-before edge for every active BufferDonation (`lastReadTask < firstWriteTask`)
    for d in donations do
      if d.firstWriteTask == i && d.lastReadTask < i then
        if !syncDonationSatisfied st.hbTbl d then
          let eng := pre[d.lastReadTask]!.task.engine
          st := syncStateApplyWait pre latestPeArr false d.lastReadTask i eng st

  return (st.syncs, st.changed)

/-- Compute exact monotone S1–S5 barrier/dependency bits across all `MachineTask`s, uniformly
    covering DRAM RAW/WAR/WAW, L2 RAW/WAR/WAW (including cross-strip slot reuse!),
    multi-batch `depKind = 1`, BAR 3 scratch coherence, and multi-output surface writes. -/
def computeSynchronization (pre : Array PreparedEmitTask)
    (donations : Array BufferDonation := #[]) : Array TaskSyncInfo := Id.run do
  let n := pre.size
  let mut syncs : Array TaskSyncInfo := Array.ofFn (n := n) fun i => {
    hasSrc1Dma := pre[i.val]!.hasSrc1Dma
    hasSrc2Dma := pre[i.val]!.hasSrc2Dma
  }

  -- 1. Seed L2 handoff bits (or whole-task wait on NE producers, PE2 L2 broadcast src1, or multi-batch producers)
  for i in [1 : n] do
    if let .l2 _ _ := pre[i]!.src1Storage then
      let isBcastSrc1 : Bool := match pre[i]!.task.tilePlan with
        | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims
        | _ => false
      if let some prod := pre[i]!.src1L2Producer? then
        let prodEng := pre[prod]!.task.engine
        if isBcastSrc1 || pre[prod]!.task.isMultiBatch || prodEng == .ne then
          if prodEng == .ne then syncs := syncs.set! i { syncs[i]! with src1WaitNe5 := true }
          else syncs := syncs.set! i { syncs[i]! with src1WaitPe22 := true }
        else if prodEng == .pe && latestEngineBefore pre .pe i == some prod then
          syncs := syncs.set! i { syncs[i]! with src1HandoffPe := true }

  -- 2. Seed BAR 3 scratch read coherence on PE tasks (depKind = 1 for multi-batch, else 2)
  for i in [1 : n] do
    if pre[i]!.task.engine == .pe then
      for b in pre[i]!.dramAccesses do
        if b.resource == .scratch && !b.isWrite then
          if let some j := latestScratchWriterBefore pre i b.lo b.hi then
            let depKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
            let dist := min 15 (i - j - 1)
            if b.port == .src1Dma then
              syncs := syncs.set! i { syncs[i]! with src1DepKind := depKind, src1DepDist := dist }
            else if b.port == .src2Dma then
              syncs := syncs.set! i { syncs[i]! with src2DepKind := depKind, src2DepDist := dist }

  -- 3. Monotone fixpoint loop
  for _ in [:8 * n + 2] do
    if syncStateConverged pre donations syncs then break
    let (nextSyncs, changed) := syncStep pre donations syncs
    syncs := nextSyncs
    if !changed then break

  -- Clean up redundant handoff bits when stronger whole-task wait bits are set
  for i in [:n] do
    syncs := syncs.set! i (cleanupRedundantHandoffs syncs[i]!)
  return syncs


end Vane.Backend.SyncAndEmit
