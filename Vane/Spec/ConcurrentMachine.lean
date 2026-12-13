module

public import Vane.Backend.LayoutSelect
public import Vane.Backend.SyncAndEmit
public import Vane.IR.Passes.ViewSimplify

@[expose] public section

/-!
# Concurrent ANE Multi-Task Hardware Operational Semantics & Trace Equivalence Specification

Models the silicon-calibrated, unbounded-`N` 4-micro-op concurrent ANE hardware operational
semantics matching `/spec/facts/multitask-chaining.md` (§7.2–§8) and `Vane.Verify` S5 1:1:

1. Each task `t < N` executes four micro-ops: `s1 t` (src1/kernel/LUT DMA or L2 read),
   `s2 t` (PE src2 DMA or L2 read; run-ahead allowed on PE), `c t` (NE/PE compute & L2 writes),
   and `r t` (asynchronous DRAM result DMA drain).
2. Explicit `0x4104` (`src1`) wait bits (`bit 5`, `bit 22`) establish whole-task DRAM-drain
   ordering for compute (`C`), result drain (`R`), and non-NE-compute `src1` reads (`S1`);
   `0x4108` (`src2`) wait bits and `0x4d04` `depKind` gate PE `src2` only;
   same-engine PE program order (`poPe`) and `handoffPe` (bit 3) order PE compute (`C`) only
   (NE→NE `poNe` and `handoffNe` (bit 2) do NOT hold tail-first L2 reads on M4/M5 silicon);
   on NE compute tasks with DRAM `src1Dma`, `0x4104` wait bits and `depKind = 2` / `depDist > 0`
   do NOT reliably hold `src1Dma` — whole-task `0x4d00` `depKind = 1, depDist = 0` holds `S1`
   until task `i - 1` finishes `R`; on non-NE-compute tasks, `0x4d00` `depKind ∈ {1, 2}` at
   `depDist = 0` orders `src1Dma` RAW when `vSrc1DramReadsFromWrite fps[i - 1]! fps[i]!` holds.
3. Defines `DeadlockFree`, `NoL2DataRace`, `NoDramDataRace`, `NoStaleScratchRead`,
   Mazurkiewicz `MicroOpsConflict` / `TraceEquiv`, `FootprintRespecting`, a concrete
   byte-level `ByteMemState` model (proving non-vacuity), and the frozen end-to-end
   specification `S_e2e_core_to_hwx_concurrent`.
-/

namespace Vane.Spec.ConcurrentMachine

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec

-- ============================================================================
-- 1. Four-Phase Micro-Ops & Canonical Sequential Trace
-- ============================================================================

/-- Hardware execution micro-operation for task `t`:
    - `s1 t`: source-1 DMA fill / L2 read / kernel & LUT fetch (`phase = 0`)
    - `s2 t`: PE source-2 DMA fill / L2 read (`phase = 1`, runs ahead of PE `C`/`R` unless gated by `0x4108`/`0x4d04`)
    - `c t`: NE/PE compute and L2 staging/resident writes (`phase = 2`)
    - `r t`: asynchronous result DMA drain from `resStage` to DRAM (`phase = 3`) -/
inductive MicroOp where
  | s1 (t : Nat)
  | s2 (t : Nat)
  | c (t : Nat)
  | r (t : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def MicroOp.task : MicroOp → Nat
  | .s1 t | .s2 t | .c t | .r t => t

def MicroOp.phase : MicroOp → Nat
  | .s1 _ => 0
  | .s2 _ => 1
  | .c _ => 2
  | .r _ => 3

def MicroOp.seqIdx (m : MicroOp) : Nat :=
  4 * m.task + m.phase

/-- Canonical sequential micro-op trace for `n` tasks: `[s1 0, s2 0, c 0, r 0, ..., r (n-1)]`. -/
def seqTraceAux : Nat → List MicroOp
  | 0 => []
  | k + 1 => seqTraceAux k ++ [.s1 k, .s2 k, .c k, .r k]

def seqTrace (n : Nat) : List MicroOp :=
  seqTraceAux n

-- ============================================================================
-- 2. Concurrent Hardware State & Silicon-Calibrated Enabling Predicates
-- ============================================================================

/-- Completion state of all four micro-op phases across all tasks. -/
structure ConcState where
  s1Done : Nat → Bool
  s2Done : Nat → Bool
  cDone : Nat → Bool
  rDone : Nat → Bool

def initConcState : ConcState :=
  { s1Done := fun _ => false
    s2Done := fun _ => false
    cDone := fun _ => false
    rDone := fun _ => false }

def allDone (n : Nat) (st : ConcState) : Prop :=
  ∀ i < n, st.s1Done i = true ∧ st.s2Done i = true ∧ st.cDone i = true ∧ st.rDone i = true

def microOpDone (st : ConcState) : MicroOp → Bool
  | .s1 t => st.s1Done t
  | .s2 t => st.s2Done t
  | .c t => st.cDone t
  | .r t => st.rDone t

def setMicroOpDone (st : ConcState) : MicroOp → ConcState
  | .s1 t => { st with s1Done := fun x => if x == t then true else st.s1Done x }
  | .s2 t => { st with s2Done := fun x => if x == t then true else st.s2Done x }
  | .c t => { st with cDone := fun x => if x == t then true else st.cDone x }
  | .r t => { st with rDone := fun x => if x == t then true else st.rDone x }

/-- Every NE task strictly before `i` has finished its asynchronous DRAM result drain `R`. -/
def allPriorNeRDone (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  ∀ j < i, fps[j]!.engine = .ne → st.rDone j = true

/-- The latest PE task strictly before `i` (if any) has finished its DRAM result drain `R`. -/
def latestPeRDone (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  match vLatestEngBefore fps .pe i with
  | some j => st.rDone j = true
  | none => True

/-- The latest PE task strictly before `i` (if any) has finished compute/L2 phase `C`. -/
def latestPeCDone (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  match vLatestEngBefore fps .pe i with
  | some j => st.cDone j = true
  | none => True

/-- Explicit `0x4104` (`src1`) wait-bit readiness (`bit 5` for all prior NE `R`, `bit 22` for latest prior PE `R`). -/
def src1WaitOk (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  (fps[i]!.sync.src1WaitNe5 = true → allPriorNeRDone fps st i) ∧
  (fps[i]!.sync.src1WaitPe22 = true → latestPeRDone fps st i)

/-- Explicit `0x4108` (`src2`) wait-bit readiness (`bit 5` for all prior NE `R`, `bit 22` for latest prior PE `R`). -/
def src2WaitOk (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  (fps[i]!.sync.src2WaitNe5 = true → allPriorNeRDone fps st i) ∧
  (fps[i]!.sync.src2WaitPe22 = true → latestPeRDone fps st i)

/-- Enabling predicate for `s1 i` (source-1 DMA / L2 read / kernel & LUT fetch).
    - On NE compute tasks with DRAM `src1Dma` (`engine = .ne ∧ isNeCompute ∧ hasSrc1Dma`),
      `0x4104` wait bits (`src1WaitOk`) and `0x4d00` `depKind = 2` / `depDist > 0` do NOT hold
      `src1Dma` on M4/M5 silicon; instead `0x4d00` `depKind = 1, depDist = 0` holds `s1 i` until
      task `i - 1` completes `R` (and transitively any earlier `k` with `hbEq k (i - 1)`).
    - On all other tasks (PE, NE non-compute DMA, and NE L2 reads), `src1WaitOk` holds `s1 i`,
      and adjacent RAW `0x4d00` `depKind ∈ {1, 2}` at `depDist = 0` holds `s1 i`.
    - NE→NE `poNe` and `handoffNe` (bit 2) do not hold tail-first L2 reads on M4/M5 silicon
      and are excluded; PE→PE `poPe` and `handoffPe` (bit 3) remain. -/
def canStartS1 (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  i < fps.size ∧ st.s1Done i = false ∧
  (¬ (fps[i]!.engine = .ne ∧ fps[i]!.isNeCompute = true ∧ fps[i]!.sync.hasSrc1Dma = true) →
    src1WaitOk fps st i) ∧
  (fps[i]!.sync.src1HandoffPe = true → latestPeCDone fps st i) ∧
  ((fps[i]!.engine = .ne ∧ fps[i]!.isNeCompute = true ∧
    fps[i]!.sync.hasSrc1Dma = true ∧
    fps[i]!.sync.src1DepKind = 1 ∧
    fps[i]!.sync.src1DepDist = 0 ∧
    0 < i) → st.rDone (i - 1) = true) ∧
  ((¬ (fps[i]!.engine = .ne ∧ fps[i]!.isNeCompute = true) ∧
    fps[i]!.sync.hasSrc1Dma = true ∧
    (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
    fps[i]!.sync.src1DepDist = 0 ∧
    0 < i ∧
    vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → st.rDone (i - 1) = true) ∧
  (fps[i]!.engine = .pe → latestPeCDone fps st i) ∧
  (∀ p, fps[i]!.extProducerTask = some p → p < i → st.rDone p = true)

/-- Enabling predicate for `s2 i` (PE source-2 DMA / L2 read; no-op on NE).
    On PE tasks, `S2` is allowed to run ahead of prior PE `C`/`R` (`src2AheadPE`) and is
    gated strictly by `0x4108` wait bits or `0x4d04` `depKind` (never `0x4104`/`0x4d00`
    or `handoffNe`). -/
def canStartS2 (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  i < fps.size ∧ st.s2Done i = false ∧
  src2WaitOk fps st i ∧
  ((fps[i]!.engine = .pe ∧
    fps[i]!.sync.hasSrc2Dma = true ∧
    (fps[i]!.sync.src2DepKind = 1 ∨ fps[i]!.sync.src2DepKind = 2) ∧
    fps[i]!.sync.src2DepDist = 0 ∧
    0 < i ∧
    fps[i - 1]!.engine = .pe) → st.rDone (i - 1) = true) ∧
  (fps[i]!.engine = .ne → st.s1Done i = true)

/-- Enabling predicate for `c i` (NE/PE compute & L2 writes). -/
def canStartC (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  i < fps.size ∧ st.cDone i = false ∧
  st.s1Done i = true ∧ st.s2Done i = true ∧
  (fps[i]!.engine = .pe → latestPeCDone fps st i) ∧
  src1WaitOk fps st i

/-- Enabling predicate for `r i` (asynchronous DRAM result DMA drain). -/
def canStartR (fps : Array VerifiedTaskFootprint) (st : ConcState) (i : Nat) : Prop :=
  i < fps.size ∧ st.rDone i = false ∧ st.cDone i = true

def canStartOp (fps : Array VerifiedTaskFootprint) (st : ConcState) : MicroOp → Prop
  | .s1 t => canStartS1 fps st t
  | .s2 t => canStartS2 fps st t
  | .c t => canStartC fps st t
  | .r t => canStartR fps st t

/-- Single concurrent hardware step executing an enabled micro-op `m`. -/
inductive ConcStep (fps : Array VerifiedTaskFootprint) :
    ConcState → MicroOp → ConcState → Prop where
  | step {st : ConcState} {m : MicroOp} :
      canStartOp fps st m →
      ConcStep fps st m (setMicroOpDone st m)

/-- Multi-step concurrent hardware execution trace. -/
inductive ConcTrace (fps : Array VerifiedTaskFootprint) :
    ConcState → List MicroOp → ConcState → Prop where
  | nil (st : ConcState) : ConcTrace fps st [] st
  | cons {st0 st1 st2 : ConcState} {m : MicroOp} {tr : List MicroOp} :
      ConcStep fps st0 m st1 →
      ConcTrace fps st1 tr st2 →
      ConcTrace fps st0 (m :: tr) st2

-- ============================================================================
-- 3. Safety, Coherence, and Liveness Predicates
-- ============================================================================

/-- Every extended-header dynamic-kernel producer index points strictly earlier (`p < i`). -/
def ExtProducersValid (fps : Array VerifiedTaskFootprint) : Prop :=
  ∀ i < fps.size, ∀ p, fps[i]!.extProducerTask = some p → p < i

/-- Starting micro-op for an L2 access `a` of task `t`. -/
def l2AccessStartOp (t : Nat) (a : VerifiedL2Access) : MicroOp :=
  match a.role with
  | .src1Stage | .src1L2 => .s1 t
  | .src2Stage | .src2L2 => .s2 t
  | .resStage | .resL2 => .c t

/-- Completion predicate for an L2 access `a` of task `k`:
    `resStage` and multi-batch (`isMultiBatch = true`) `resL2` stay live until asynchronous
    phase `R` finishes; all other L2 roles complete at compute phase `C`. -/
def l2AccessDone (fps : Array VerifiedTaskFootprint) (st : ConcState) (k : Nat) (a : VerifiedL2Access) : Prop :=
  if a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch) then st.rDone k = true else st.cDone k = true

/-- Micro-op performing a DRAM access `a` of task `t`. -/
def dramAccessOp (t : Nat) (a : VerifiedDramAccess) : MicroOp :=
  match a.port with
  | .src1Dma | .kernel | .lut => .s1 t
  | .src2Dma => .s2 t
  | .resDma => .r t

/-- Completion predicate for a DRAM access `a` of task `k`. -/
def dramAccessDone (st : ConcState) (k : Nat) (a : VerifiedDramAccess) : Prop :=
  microOpDone st (dramAccessOp k a) = true

/-- No L2 data race at state `st`: whenever task `i`'s micro-op starting L2 access `b` is
    enabled, every conflicting earlier task `k < i`'s L2 access `a` has already completed. -/
def NoL2DataRace (fps : Array VerifiedTaskFootprint) (st : ConcState) : Prop :=
  ∀ k i, k < i → i < fps.size →
    ∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
      (a.isWrite = true ∨ b.isWrite = true) →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
      canStartOp fps st (l2AccessStartOp i b) →
      l2AccessDone fps st k a

/-- No DRAM data race at state `st`: whenever task `i`'s micro-op performing DRAM access `b`
    is enabled, every conflicting earlier task `k < i`'s DRAM access `a` on the same resource
    has already completed. -/
def NoDramDataRace (fps : Array VerifiedTaskFootprint) (st : ConcState) : Prop :=
  ∀ k i, k < i → i < fps.size →
    ∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
      a.resource = b.resource →
      (a.isWrite = true ∨ b.isWrite = true) →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
      canStartOp fps st (dramAccessOp i b) →
      dramAccessDone st k a

/-- Byte-level write-coverage semantics (definitionally identical to `Vane.Proofs.coversByte`). -/
def writeCoversByte : WriteCoverage → Nat → Prop
  | .dense lo hi, x => lo ≤ x ∧ x < hi
  | .periodic start innerLen outerCount outerStride, x =>
    ∃ j < outerCount, start + j * outerStride ≤ x ∧ x < start + j * outerStride + innerLen
  | .sparse, _ => False

/-- No stale or uninitialized BAR 3 DRAM-scratch read: every scratch read `b` of task `i`
    is byte-covered by prior `resDma` writes, carries hardware coherence `depKind ∈ {1, 2}`
    (or `extProducerTask` for `.kernel`), and sets `depKind = 1` when `ti.isMultiBatch`. -/
def NoStaleScratchRead (fps : Array VerifiedTaskFootprint) : Prop :=
  ∀ i < fps.size, ∀ b ∈ fps[i]!.dramAccesses.toList,
    b.resource = .scratch → b.isWrite = false →
    (∀ x, b.lo ≤ x → x < b.hi →
      ∃ p < i, ∃ a ∈ fps[p]!.dramAccesses.toList,
        a.resource = .scratch ∧ a.port = .resDma ∧ a.isWrite = true ∧
        writeCoversByte a.coverage x ∧ vIntervalsOverlap a.lo a.hi b.lo b.hi = true) ∧
    (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1 ∨ fps[i]!.sync.src2DepKind = 2) ∧
    (b.port = .kernel → fps[i]!.extProducerTask.isSome = true) ∧
    (fps[i]!.isMultiBatch = true →
      (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1) ∧
      (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1))

/-- Every BAR 3 scratch read via `src1Dma` or `src2Dma` on task `i` carries a fresh `depDist`
    covering every earlier overlapping `resDma` scratch writer `p < i` (`p ≤ i - 1 - dist`). -/
def ScratchDepDistFresh (fps : Array VerifiedTaskFootprint) : Prop :=
  ∀ i < fps.size, ∀ b ∈ fps[i]!.dramAccesses.toList,
    b.resource = .scratch → b.isWrite = false →
    ∀ p < i, ∀ a ∈ fps[p]!.dramAccesses.toList,
      a.resource = .scratch → a.port = .resDma → a.isWrite = true →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
      (b.port = .src1Dma → p ≤ i - 1 - fps[i]!.sync.src1DepDist) ∧
      (b.port = .src2Dma → p ≤ i - 1 - fps[i]!.sync.src2DepDist)

/-- Deadlock freedom at state `st`: either all `fps.size` tasks are complete, or at least
    one micro-op is enabled. -/
def DeadlockFree (fps : Array VerifiedTaskFootprint) (st : ConcState) : Prop :=
  allDone fps.size st ∨ ∃ m, canStartOp fps st m

-- ============================================================================
-- 4. Mazurkiewicz Conflict Relation, Trace Equivalence & Footprint Semantics
-- ============================================================================

/-- Whether micro-op `m` of task `m.task` actively accesses L2 access `a`. -/
def l2OpTouches (fps : Array VerifiedTaskFootprint) (m : MicroOp) (a : VerifiedL2Access) : Prop :=
  match a.role, m with
  | .src1Stage, .s1 _ => True
  | .src1Stage, .c _ => True
  | .src1L2, .s1 _ => True
  | .src1L2, .c _ => True
  | .src2Stage, .s2 _ => True
  | .src2Stage, .c _ => True
  | .src2L2, .s2 _ => True
  | .src2L2, .c _ => True
  | .resL2, .c _ => True
  | .resL2, .r t => fps[t]!.isMultiBatch = true
  | .resStage, .c _ => True
  | .resStage, .r _ => True
  | _, _ => False

/-- Two micro-ops conflict in L2 when they actively touch overlapping L2 ranges with at least one write. -/
def L2MicroOpsConflict (fps : Array VerifiedTaskFootprint) (m1 m2 : MicroOp) : Prop :=
  m1.task < fps.size ∧ m2.task < fps.size ∧
  ∃ a ∈ fps[m1.task]!.l2Accesses.toList,
  ∃ b ∈ fps[m2.task]!.l2Accesses.toList,
    l2OpTouches fps m1 a ∧ l2OpTouches fps m2 b ∧
    (a.isWrite = true ∨ b.isWrite = true) ∧
    vIntervalsOverlap a.lo a.hi b.lo b.hi = true

/-- Two micro-ops conflict in DRAM when they access overlapping ranges on the same BAR resource
    with at least one write. -/
def DramMicroOpsConflict (fps : Array VerifiedTaskFootprint) (m1 m2 : MicroOp) : Prop :=
  m1.task < fps.size ∧ m2.task < fps.size ∧
  ∃ a ∈ fps[m1.task]!.dramAccesses.toList,
  ∃ b ∈ fps[m2.task]!.dramAccesses.toList,
    m1 = dramAccessOp m1.task a ∧ m2 = dramAccessOp m2.task b ∧
    a.resource = b.resource ∧
    (a.isWrite = true ∨ b.isWrite = true) ∧
    vIntervalsOverlap a.lo a.hi b.lo b.hi = true

/-- Symmetric Mazurkiewicz conflict relation on micro-ops:
    - Same-task micro-ops conflict except the independent `(s1 t, s2 t)` source-load pair;
    - Distinct-task micro-ops conflict iff they have a conflicting L2 or DRAM access pair. -/
def MicroOpsConflict (fps : Array VerifiedTaskFootprint) (m1 m2 : MicroOp) : Prop :=
  (m1.task = m2.task ∧
    ¬ ((m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0))) ∨
  (m1.task ≠ m2.task ∧
    (L2MicroOpsConflict fps m1 m2 ∨ DramMicroOpsConflict fps m1 m2))

/-- Single Mazurkiewicz adjacent-swap step on non-conflicting micro-ops. -/
inductive TraceSwapStep (fps : Array VerifiedTaskFootprint) :
    List MicroOp → List MicroOp → Prop where
  | swap (pre suf : List MicroOp) (a b : MicroOp) :
      ¬ MicroOpsConflict fps a b →
      TraceSwapStep fps (pre ++ a :: b :: suf) (pre ++ b :: a :: suf)

/-- Mazurkiewicz trace equivalence: reflexive-transitive closure of swapping adjacent
    non-conflicting micro-ops. -/
inductive TraceEquiv (fps : Array VerifiedTaskFootprint) :
    List MicroOp → List MicroOp → Prop where
  | refl (tr : List MicroOp) : TraceEquiv fps tr tr
  | head {tr1 tr2 tr3 : List MicroOp} :
      TraceSwapStep fps tr1 tr2 →
      TraceEquiv fps tr2 tr3 →
      TraceEquiv fps tr1 tr3

/-- A micro-op state transition semantics `sem` respects footprints `fps` when every pair
    of non-conflicting micro-ops commutes identically on all states. -/
def FootprintRespecting {σ : Type} (fps : Array VerifiedTaskFootprint)
    (sem : MicroOp → σ → Except String σ) : Prop :=
  ∀ m1 m2, ¬ MicroOpsConflict fps m1 m2 →
    ∀ s : σ, (sem m1 s >>= sem m2) = (sem m2 s >>= sem m1)

/-- Execute a micro-op trace sequentially under `sem`. -/
def evalMicroTrace {σ : Type} (sem : MicroOp → σ → Except String σ) :
    List MicroOp → σ → Except String σ
  | [], s => .ok s
  | m :: ms, s => sem m s >>= evalMicroTrace sem ms

-- ============================================================================
-- 5. Concrete Byte-Level Memory Model (Non-Vacuity Witness for `FootprintRespecting`)
-- ============================================================================

/-- Concrete byte-addressable ANE memory state (L2 SRAM, BAR 3 scratch, surfaces, kernel). -/
structure ByteMemState where
  l2 : Nat → UInt8
  scratch : Nat → UInt8
  surfaces : Nat → Nat → UInt8
  kernel : Nat → UInt8

/-- Read one byte from a `BarResource` at offset `addr`. -/
def ByteMemState.readDram (s : ByteMemState) (res : BarResource) (addr : Nat) : UInt8 :=
  match res with
  | .scratch => s.scratch addr
  | .surface idx _ => s.surfaces idx addr
  | .kernel => s.kernel addr

/-- Write one byte to a `BarResource` at offset `addr`. -/
def ByteMemState.writeDram (s : ByteMemState) (res : BarResource) (addr : Nat) (v : UInt8) : ByteMemState :=
  match res with
  | .scratch => { s with scratch := fun x => if x == addr then v else s.scratch x }
  | .surface idx _ =>
    { s with surfaces := fun i x => if i == idx && x == addr then v else s.surfaces i x }
  | .kernel => { s with kernel := fun x => if x == addr then v else s.kernel x }

/-- Whether byte `addr` lies in an L2 access (optionally restricted to writes) touched by `m`. -/
def ByteInL2Footprint (fps : Array VerifiedTaskFootprint) (m : MicroOp)
    (writeOnly : Bool) (addr : Nat) : Prop :=
  m.task < fps.size ∧
  ∃ a ∈ fps[m.task]!.l2Accesses.toList,
    l2OpTouches fps m a ∧ (writeOnly = false ∨ a.isWrite = true) ∧ a.lo ≤ addr ∧ addr < a.hi

/-- Whether byte `(res, addr)` lies in a DRAM access (optionally restricted to writes) of `m`. -/
def ByteInDramFootprint (fps : Array VerifiedTaskFootprint) (m : MicroOp)
    (writeOnly : Bool) (res : BarResource) (addr : Nat) : Prop :=
  m.task < fps.size ∧
  ∃ a ∈ fps[m.task]!.dramAccesses.toList,
    m = dramAccessOp m.task a ∧ a.resource = res ∧
    (writeOnly = false ∨ a.isWrite = true) ∧ a.lo ≤ addr ∧ addr < a.hi

/-- Intra-task `s1`/`s2` disjointness (enforced by S4 `vCheckTaskL2Accesses` and no `s1`/`s2` DRAM writes). -/
def IntraTaskS1S2Disjoint (fps : Array VerifiedTaskFootprint) : Prop :=
  ∀ t < fps.size,
    (∀ a ∈ fps[t]!.l2Accesses.toList, ∀ b ∈ fps[t]!.l2Accesses.toList,
      l2OpTouches fps (.s1 t) a → l2OpTouches fps (.s2 t) b →
      (a.isWrite = true ∨ b.isWrite = true) →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = false) ∧
    (∀ a ∈ fps[t]!.dramAccesses.toList, ∀ b ∈ fps[t]!.dramAccesses.toList,
      .s1 t = dramAccessOp t a → .s2 t = dramAccessOp t b →
      a.resource = b.resource → (a.isWrite = true ∨ b.isWrite = true) →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = false)

/-- A concrete byte-level micro-op semantics reading only bytes inside its footprint accesses
    and writing only bytes inside its footprint write accesses. -/
structure ByteMicroOpSem (fps : Array VerifiedTaskFootprint) where
  step : MicroOp → ByteMemState → ByteMemState
  l2Frame : ∀ m s addr, ¬ ByteInL2Footprint fps m true addr → (step m s).l2 addr = s.l2 addr
  dramFrame : ∀ m s res addr,
    ¬ ByteInDramFootprint fps m true res addr → (step m s).readDram res addr = s.readDram res addr
  readDeps : ∀ m s1 s2,
    (∀ addr, ByteInL2Footprint fps m false addr → s1.l2 addr = s2.l2 addr) →
    (∀ res addr, ByteInDramFootprint fps m false res addr → s1.readDram res addr = s2.readDram res addr) →
    (∀ addr, ByteInL2Footprint fps m true addr → (step m s1).l2 addr = (step m s2).l2 addr) ∧
    (∀ res addr, ByteInDramFootprint fps m true res addr →
      (step m s1).readDram res addr = (step m s2).readDram res addr)

/-- Lift a `ByteMicroOpSem` into a total `Except String` micro-op semantics. -/
def ByteMicroOpSem.toSem {fps : Array VerifiedTaskFootprint} (b : ByteMicroOpSem fps) :
    MicroOp → ByteMemState → Except String ByteMemState :=
  fun m s => .ok (b.step m s)

-- ============================================================================
-- 6. Frozen End-to-End CoreIR → Concurrent HWX Specification
-- ============================================================================

/-- Frozen end-to-end CoreIR → HWX concurrent execution soundness specification.
    Composes `S_e2e_core_to_hwx` (exact fp16 functional equivalence under `Machine.runProgram`)
    with independent S1–S5 verification (`verifyHwxTasksWithFootprints`), concurrent deadlock-
    freedom, L2/DRAM race-freedom, BAR 3 scratch coherence, Mazurkiewicz trace equivalence to
    `seqTrace fps.size`, and exact semantic equivalence for all `FootprintRespecting` semantics. -/
def S_e2e_core_to_hwx_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    (hCore : CoreDagGraph g2) →
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    cm.verifySummary.total = aneProg.graph.nodes.size →
    (∀ (env : Env UInt16) (yCore : TensorVal UInt16),
      evalCoreFp16Outputs g0 env = some [yCore] →
      ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
        coreInputSurfaces g2 hCore env = some inSurfs ∧
        Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
        ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
          ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
            (r : Fin (coreDagOutDims g2 hCore).h)
            (col : Fin (coreDagOutDims g2 hCore).w),
            elem (coreDagOutDims g2 hCore) yHwx ch r col =
              some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩)) ∧
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      NoStaleScratchRead fps ∧
      (∀ (tr : List MicroOp) (st : ConcState),
        ConcTrace fps initConcState tr st →
        DeadlockFree fps st ∧ NoL2DataRace fps st ∧ NoDramDataRace fps st) ∧
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        TraceEquiv fps tr (seqTrace fps.size) ∧
        ∀ {σ : Type} (sem : MicroOp → σ → Except String σ),
          FootprintRespecting fps sem →
          ∀ (s0 : σ),
            evalMicroTrace sem tr s0 = evalMicroTrace sem (seqTrace fps.size) s0)

end Vane.Spec.ConcurrentMachine
