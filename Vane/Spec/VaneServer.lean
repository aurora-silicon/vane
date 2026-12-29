module

public import AsmCore.Process.Semantics
public import Vane.Spec.OnnxGraphSem
public import Vane.Spec.VaneMachine

@[expose] public section

/-!
# Permanent Persistent `VaneServer` Specification (`Vane.Spec.VaneServer`)

Definitions-only specification (zero theorems, zero proof tactics) establishing the permanent
whole-process soundness contract for persistent static `aarch64-linux` ELF64 accelerator servers
running over `Vane.Spec.VaneMachine.vaneServerMachine`:

1. **16-byte Framed Binary Wire Protocol**: `VanePacketHeader` (`tag : UInt32`, `flags : UInt32`,
   `reqId : UInt64`, little-endian), request tags (`TAG_RUN_SLOT`, `TAG_PREFILL_CHUNK`,
   `TAG_DECODE_BATCH`, `TAG_FREE_SLOT`), response tags (`TAG_SLOT_DONE`, `TAG_PREFILL_OK`,
   `TAG_DECODE_TOKENS`, `TAG_FREE_OK`, `TAG_ERR`), and structured per-request error codes
   (`ERR_FP16_NAN`, `ERR_FP16_NENORM`, `ERR_BAD_SLOT`, `ERR_BAD_POS`, `ERR_BAD_TAG`).
2. **Apple Silicon 16 KiB Page Safety (`Elf16KPageSafe`)**: verifies static ELF64 parseability,
   `p_align ≥ 0x4000`, `p_vaddr % 0x4000 == p_offset % 0x4000`, and pairwise 16 KiB-page
   disjointness across all `PT_LOAD` segments.
3. **Generic Persistent Server Specification (`S_vaneServer_e2e_sound`)** over
   `AsmCore.Process.Responsive`: covers non-vacuity, load-once startup, fail-closed device fault
   handling, per-request `Responsive` streaming under arbitrary short `read`/`write` + `-EINTR`
   with ping-pong `SHM_SLOT` disjoint ownership and in-band `TAG_ERR` recovery (server stays alive
   on bad client inputs), clean `EOF` shutdown (`exitCode = 0`, balanced ANE opens/closes, all
   dmabuf/sync fds closed), and truncated-framing shutdown (`exitCode = 1`, zero spurious execs).
4. **Concrete ONNX Server Specification (`S_compileOnnxToServerElf_e2e_sound`)**: pairs the
   compiled ELF64 with static `(reqNonNaN, reqNeNorm, shmSlotLayout)` metadata in
   `CompiledOnnxServer` and instantiates `S_vaneServer_e2e_sound opts.target`.
5. **Batched KV-Cache Non-Interference (`BatchNonInterference`)**: slot isolation and
   singleton-batch equivalence for multi-slot `DECODE_BATCH` requests.
-/

namespace Vane.Spec

open Vane.TaskStream
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine

-- ============================================================================
-- 1. 16-Byte Framed Wire Protocol & Little-Endian Codecs
-- ============================================================================

/-- Fixed wire header size in bytes (`tag : u32`, `flags : u32`, `reqId : u64`). -/
def VANE_HEADER_SIZE : Nat := 16

/-- Request packet tags (host → server on `stdin`). -/
def TAG_RUN_SLOT      : UInt32 := 1
def TAG_PREFILL_CHUNK : UInt32 := 2
def TAG_DECODE_BATCH  : UInt32 := 3
def TAG_FREE_SLOT     : UInt32 := 4

/-- Response packet tags (server → host on `stdout`). -/
def TAG_SLOT_DONE     : UInt32 := 0x81
def TAG_PREFILL_OK    : UInt32 := 0x82
def TAG_DECODE_TOKENS : UInt32 := 0x83
def TAG_FREE_OK       : UInt32 := 0x84
def TAG_ERR           : UInt32 := 0xff

/-- Structured per-request error codes returned in `TAG_ERR` packets without killing the server. -/
def ERR_FP16_NAN    : UInt32 := 1
def ERR_FP16_NENORM : UInt32 := 2
def ERR_BAD_SLOT    : UInt32 := 3
def ERR_BAD_POS     : UInt32 := 4
def ERR_BAD_TAG     : UInt32 := 5

/-- Encode a `UInt32` as 4 little-endian bytes. -/
def encodeU32LE (v : UInt32) : List (BitVec 8) :=
  let n := v.toNat
  [ BitVec.ofNat 8 (n &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 8) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 16) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 24) &&& 0xff) ]

/-- Encode a `UInt64` as 8 little-endian bytes. -/
def encodeU64LE (v : UInt64) : List (BitVec 8) :=
  let n := v.toNat
  [ BitVec.ofNat 8 (n &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 8) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 16) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 24) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 32) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 40) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 48) &&& 0xff)
  , BitVec.ofNat 8 ((n >>> 56) &&& 0xff) ]

/-- 16-byte framed binary packet header shared by all host↔server requests and responses. -/
structure VanePacketHeader where
  tag   : UInt32
  flags : UInt32 := 0
  reqId : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Encode a `VanePacketHeader` as 16 little-endian bytes (`tag`, `flags`, `reqId`). -/
def encodePacketHeader (h : VanePacketHeader) : List (BitVec 8) :=
  encodeU32LE h.tag ++ encodeU32LE h.flags ++ encodeU64LE h.reqId

/-- Single slot entry inside a `TAG_DECODE_BATCH` request payload (16 bytes LE). -/
structure DecodeBatchItem where
  kvSlot : UInt32
  pos    : UInt32
  token  : UInt32
  flags  : UInt32 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Encode a `DecodeBatchItem` as 16 little-endian bytes. -/
def encodeDecodeBatchItem (it : DecodeBatchItem) : List (BitVec 8) :=
  encodeU32LE it.kvSlot ++ encodeU32LE it.pos ++ encodeU32LE it.token ++ encodeU32LE it.flags

/-- Wire-level `VaneServer` request packets. -/
inductive VaneRequest where
  /-- Execute the loaded graph on ping-pong `SHM_SLOT` index `shmSlotIdx`. -/
  | runSlot      (reqId : UInt64) (shmSlotIdx : UInt32)
  /-- Prefill `tokens` into LLM KV-cache slot `kvSlot` starting at sequence position `pos`. -/
  | prefillChunk (reqId : UInt64) (kvSlot pos : UInt32) (tokens : List UInt32)
  /-- Decode one batched step across `items` using deterministic sampling `seed`. -/
  | decodeBatch  (reqId : UInt64) (seed : UInt64) (items : List DecodeBatchItem)
  /-- Release LLM KV-cache slot `kvSlot`. -/
  | freeSlot     (reqId : UInt64) (kvSlot : UInt32)
  /-- Header-only packet carrying an unrecognized/unsupported tag (yields `TAG_ERR ERR_BAD_TAG`). -/
  | badTag       (hdr : VanePacketHeader)
  deriving DecidableEq, Repr

/-- Extract the correlation `reqId` from a `VaneRequest`. -/
def VaneRequest.reqId : VaneRequest → UInt64
  | .runSlot id _ => id
  | .prefillChunk id _ _ _ => id
  | .decodeBatch id _ _ => id
  | .freeSlot id _ => id
  | .badTag hdr => hdr.reqId

/-- Canonical little-endian wire encoding of a `VaneRequest`. -/
def encodeVaneRequest : VaneRequest → List (BitVec 8)
  | .runSlot reqId shmSlotIdx =>
    encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ encodeU32LE shmSlotIdx
  | .prefillChunk reqId kvSlot pos tokens =>
    encodePacketHeader { tag := TAG_PREFILL_CHUNK, reqId := reqId } ++
    encodeU32LE kvSlot ++ encodeU32LE pos ++ encodeU32LE tokens.length.toUInt32 ++
    tokens.flatMap encodeU32LE
  | .decodeBatch reqId seed items =>
    encodePacketHeader { tag := TAG_DECODE_BATCH, reqId := reqId } ++
    encodeU32LE items.length.toUInt32 ++ encodeU32LE 0 ++ encodeU64LE seed ++
    items.flatMap encodeDecodeBatchItem
  | .freeSlot reqId kvSlot =>
    encodePacketHeader { tag := TAG_FREE_SLOT, reqId := reqId } ++ encodeU32LE kvSlot
  | .badTag hdr =>
    encodePacketHeader hdr

/-- Wire-level `VaneServer` response packets. -/
inductive VaneResponse where
  | slotDone     (reqId : UInt64) (shmSlotIdx : UInt32)
  | prefillOk    (reqId : UInt64) (kvSlot newPos : UInt32)
  | decodeTokens (reqId : UInt64) (tokens : List UInt32)
  | freeOk       (reqId : UInt64) (kvSlot : UInt32)
  | err          (reqId : UInt64) (errCode : UInt32)
  deriving DecidableEq, Repr

/-- Canonical little-endian wire encoding of a `VaneResponse`. -/
def encodeVaneResponse : VaneResponse → List (BitVec 8)
  | .slotDone reqId shmSlotIdx =>
    encodePacketHeader { tag := TAG_SLOT_DONE, reqId := reqId } ++ encodeU32LE shmSlotIdx
  | .prefillOk reqId kvSlot newPos =>
    encodePacketHeader { tag := TAG_PREFILL_OK, reqId := reqId } ++
    encodeU32LE kvSlot ++ encodeU32LE newPos
  | .decodeTokens reqId tokens =>
    encodePacketHeader { tag := TAG_DECODE_TOKENS, reqId := reqId } ++
    encodeU32LE tokens.length.toUInt32 ++ tokens.flatMap encodeU32LE
  | .freeOk reqId kvSlot =>
    encodePacketHeader { tag := TAG_FREE_OK, reqId := reqId } ++ encodeU32LE kvSlot
  | .err reqId errCode =>
    encodePacketHeader { tag := TAG_ERR, reqId := reqId } ++ encodeU32LE errCode

/-- Canonical 20-byte `TAG_ERR` response encoding for `(reqId, errCode)`. -/
def encodeErrResponse (reqId : UInt64) (errCode : UInt32) : List (BitVec 8) :=
  encodeVaneResponse (.err reqId errCode)

-- ============================================================================
-- 2. Apple Silicon 16 KiB ELF Page Safety (`Elf16KPageSafe`)
-- ============================================================================

/-- Check whether two 16 KiB-page spans `[s1, e1)` and `[s2, e2)` are disjoint. -/
def page16KSpansDisjoint (a b : Nat × Nat) : Bool :=
  a.2 ≤ b.1 || b.2 ≤ a.1

/-- Check that every pair of spans in a list is pairwise disjoint. -/
def allSpansPairwiseDisjoint : List (Nat × Nat) → Bool
  | [] => true
  | x :: xs => xs.all (page16KSpansDisjoint x) && allSpansPairwiseDisjoint xs

/-- Extract and validate 16 KiB-page spans from `n` raw 56-byte ELF64 program headers. -/
def collectPtLoad16KSpans : Nat → List (BitVec 8) → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, _, acc => some acc.reverse
  | n + 1, ph, acc =>
    let pType   := AsmCore.Process.listReadU32LE ph 0
    let pOffset := AsmCore.Process.listReadU64LE ph 8
    let pVaddr  := AsmCore.Process.listReadU64LE ph 16
    let pMemsz  := AsmCore.Process.listReadU64LE ph 40
    let pAlign  := AsmCore.Process.listReadU64LE ph 48
    if pType == 1 && pMemsz > 0 then
      if pAlign < ANE_PAGE_SIZE_16K ||
         pAlign % ANE_PAGE_SIZE_16K != 0 ||
         (pAlign &&& (pAlign - 1)) != 0 ||
         pVaddr % ANE_PAGE_SIZE_16K != pOffset % ANE_PAGE_SIZE_16K then
        none
      else
        let pStart := (pVaddr / ANE_PAGE_SIZE_16K) * ANE_PAGE_SIZE_16K
        let pEnd   := alignUp16K (pVaddr + pMemsz)
        if pStart < MMAP_MIN_ADDR_16K || pEnd ≤ pStart then
          none
        else
          collectPtLoad16KSpans n (ph.drop 56) ((pStart, pEnd) :: acc)
    else
      collectPtLoad16KSpans n (ph.drop 56) acc

/-- Computable 16 KiB host-page safety check over raw ELF64 `PT_LOAD` program headers:
    every `PT_LOAD` segment has power-of-two `p_align ≥ 0x4000` (a multiple of `0x4000`),
    `p_vaddr % 0x4000 == p_offset % 0x4000`, maps at or above `MMAP_MIN_ADDR_16K` (`0x10000`),
    and no two `PT_LOAD` segments share a 16 KiB page. -/
def checkElf16KPageSafe (elfBytes : List (BitVec 8)) : Bool :=
  let fileSize := elfBytes.length
  if fileSize < 64 then false
  else
    let ePhoff     := AsmCore.Process.listReadU64LE elfBytes 32
    let ePhentsize := AsmCore.Process.listReadU16LE elfBytes 54
    let ePhnum     := AsmCore.Process.listReadU16LE elfBytes 56
    if ePhentsize != 56 || ePhnum == 0 || ePhoff == 0 || ePhoff + ePhnum * 56 > fileSize then
      false
    else
      match collectPtLoad16KSpans ePhnum (elfBytes.drop ePhoff) [] with
      | none => false
      | some spans => !spans.isEmpty && allSpansPairwiseDisjoint spans

/-- Apple Silicon Linux 16 KiB page safety predicate for static `aarch64-linux` ELF64 binaries:
    parses cleanly via `Arm64.Process.ElfImage.parse` and satisfies `checkElf16KPageSafe`. -/
def Elf16KPageSafe (elfBytes : List (BitVec 8)) : Prop :=
  (∃ img, Arm64.Process.ElfImage.parse elfBytes = .ok img) ∧
  checkElf16KPageSafe elfBytes = true

-- ============================================================================
-- 3. `SHM_SLOT` Layout & Disjoint Ownership Predicates
-- ============================================================================

/-- Well-formedness of a ping-pong `SHM_SLOT` layout on `fd 3`:
    at least 2 ping-pong slots, non-empty disjoint input/output windows within each slot,
    and 16 KiB-aligned total backing size. -/
def shmSlotLayoutWellFormed (lay : ShmSlotLayout) : Prop :=
  2 ≤ lay.numSlots ∧
  0 < lay.inBytes ∧
  0 < lay.outBytes ∧
  (lay.inOffset + lay.inBytes ≤ lay.outOffset ∨ lay.outOffset + lay.outBytes ≤ lay.inOffset) ∧
  lay.inOffset + lay.inBytes ≤ lay.slotStride ∧
  lay.outOffset + lay.outBytes ≤ lay.slotStride ∧
  lay.numSlots * lay.slotStride ≤ lay.totalSize ∧
  lay.totalSize % ANE_PAGE_SIZE_16K = 0

/-- Initial `ShmSlotState` matches static geometry `lay` on inherited `fd 3` prior to `mmap`. -/
def shmSlotMatchesLayout (shm : ShmSlotState) (lay : ShmSlotLayout) : Prop :=
  shm.fd = 3#64 ∧
  shm.totalSize = lay.totalSize ∧
  shm.numSlots = lay.numSlots ∧
  shm.slotStride = lay.slotStride ∧
  shm.mappedBase = none ∧
  shm.mappedLen = 0 ∧
  shm.bytes.length = lay.totalSize

/-- Read `[off, off + len)` from the process's `SHM_SLOT` (live CPU `mmap` when mapped, else
    backing `shm.bytes`). -/
def readShmRegion (s : VaneState) (off len : Nat) : Option (List (BitVec 8)) :=
  match s.dev.ane.shm with
  | none => none
  | some shm =>
    if off + len > shm.totalSize then none
    else
      match shm.mappedBase with
      | some base =>
        if off + len ≤ shm.mappedLen && s.cpu.mem.canRead (base + BitVec.ofNat 64 off) len then
          some (s.cpu.mem.readBytes (base + BitVec.ofNat 64 off) len)
        else none
      | none => some ((shm.bytes.drop off).take len)

/-- Read `[off, off + len)` inside ping-pong slot `shmSlotIdx` under layout `lay`. -/
def readShmSlice (s : VaneState) (lay : ShmSlotLayout) (shmSlotIdx off len : Nat) :
    Option (List (BitVec 8)) :=
  if shmSlotIdx < lay.numSlots then
    readShmRegion s (shmSlotIdx * lay.slotStride + off) len
  else
    none

/-- Entire `SHM_SLOT` byte contents are identical between `s0` and `s1`. -/
def shmUnchanged (s0 s1 : VaneState) : Prop :=
  match s0.dev.ane.shm with
  | none => s1.dev.ane.shm = none
  | some shm0 => readShmRegion s1 0 shm0.totalSize = readShmRegion s0 0 shm0.totalSize

/-- Disjoint ping-pong `SHM_SLOT` ownership: every slot `j ≠ activeSlot` is bit-for-bit
    preserved between `s0` and `s1`. -/
def otherShmSlotsUnchanged (s0 s1 : VaneState) (lay : ShmSlotLayout) (activeSlot : Nat) : Prop :=
  ∀ j : Nat, j < lay.numSlots → j ≠ activeSlot →
    readShmSlice s1 lay j 0 lay.slotStride = readShmSlice s0 lay j 0 lay.slotStride

/-- Overwrite `[off, off + data.length)` inside `old` with `data`. -/
def overwriteSlice (old : List (BitVec 8)) (off : Nat) (data : List (BitVec 8)) : List (BitVec 8) :=
  old.take off ++ data ++ old.drop (off + data.length)

/-- Inter-request host mutation appending `extra` bytes to the tail of `stdin` without moving
    `stdinPos` (so `unreadStdin` becomes `unreadStdin ++ extra`). -/
def hostAppendStdin (s : VaneState) (extra : List (BitVec 8)) : VaneState :=
  let fs := s.cpu.os.fs
  let fs' :=
    if fs.stdinQueue.isEmpty then
      { fs with stdin := fs.stdin ++ extra }
    else
      { fs with stdinQueue := fs.stdinQueue ++ [extra] }
  { s with cpu := { s.cpu with os := s.cpu.os.setFs fs' } }

/-- Inter-request host mutation setting the finite `-EINTR` interruption budget for subsequent
    pipe/poll syscalls. -/
def hostSetEintrBudget (s : VaneState) (budget : Nat) : VaneState :=
  { s with dev := { s.dev with eintrBudget := budget } }

/-- Inter-request host mutation writing `data` into `[off, off + data.length)` of `SHM_SLOT`,
    keeping backing `shm.bytes` and any live CPU `mmap` in `s.cpu.mem` coherent. -/
def hostWriteShmRegion (s : VaneState) (off : Nat) (data : List (BitVec 8)) : Option VaneState :=
  match s.dev.ane.shm with
  | none => none
  | some shm =>
    if off + data.length > shm.totalSize then none
    else
      let shm' := { shm with bytes := overwriteSlice shm.bytes off data }
      let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
      match shm.mappedBase with
      | none => some { s with dev := dev' }
      | some base =>
        let dst := base + BitVec.ofNat 64 off
        if off + data.length ≤ shm.mappedLen && s.cpu.mem.canWrite dst data.length then
          some { cpu := { s.cpu with mem := s.cpu.mem.writeBytes dst data }, dev := dev' }
        else
          none

/-- Linux `MAX_ERRNO` (`4095`, `include/linux/err.h`): valid positive Linux errno values lie in
    `[1, LINUX_MAX_ERRNO]`, guaranteeing `-err` is strictly negative and distinct from any fd. -/
def LINUX_MAX_ERRNO : Nat := 4095

-- ============================================================================
-- 4. Generic Permanent `VaneServer` Specification (`S_vaneServer_e2e_sound`)
-- ============================================================================

/-- Logical transition outcome for one request handled by a persistent `VaneServer`:
    - `ok nextState resp expectedExecs`: request accepted; state advances to `nextState`, server
      emits `resp` and performs `expectedExecs` hardware executions.
    - `reject errCode`: invalid client input; server preserves state, performs `0` hardware
      executions, emits `TAG_ERR(reqId, errCode)`, and stays alive for subsequent requests. -/
inductive ServerStepOutcome (ServerState Resp : Type) where
  | ok     (nextState : ServerState) (resp : Resp) (expectedExecs : Nat)
  | reject (errCode : UInt32)

/-- Non-empty byte stream on `stdin` that hits EOF before completing a valid framed request
    (either shorter than the 16-byte header or a strict prefix of a valid encoded request). -/
def IsTruncatedFrame {ServerState Req : Type}
    (validReq : ServerState → Req → Prop)
    (encodeReq : Req → List (BitVec 8))
    (σ : ServerState) (bs : List (BitVec 8)) : Prop :=
  bs ≠ [] ∧
  (bs.length < VANE_HEADER_SIZE ∨
    ∃ req, validReq σ req ∧
      bs.length < (encodeReq req).length ∧
      bs = (encodeReq req).take bs.length)

/-- Permanent, target-indexed whole-process soundness specification for any persistent
    `VaneServer` ELF64 over `AsmCore.Process.Responsive` and `vaneServerMachine target`.

    Guarantees:
    1. **16 KiB ELF page safety**: `Elf16KPageSafe elfBytes`.
    2. **Non-vacuity**: `validReq initSpecState` admits at least one `.ok` request, and healthy
       `srvInitValid` is inhabited.
    3. **Host-environment closure**: `ServerInv` is closed under inter-request host `stdin`
       appends (`hostAppendStdin`), `-EINTR` budget refreshes (`hostSetEintrBudget`), and
       protocol-specific host memory updates (`hostMutate`, e.g., filling `SHM_SLOT`).
    4. **Load-once startup**: on any valid `execve(2)` inputs and healthy `srvInit`
       (`deviceFault = none`), loads `numProgs` ANE programs once (`aneLoadCount = numProgs`,
       `accelExecCount = 0`, silent `stdout`/`stderr`, `stdinPos = 0`) and enters `ServerInv`.
    5. **Fail-closed device error**: when `srvInit.deviceFault = some err` with valid Linux errno
       `1 ≤ err ≤ 4095`, terminates cleanly with non-zero `exitCode`, `signal = none`, empty
       `stdout`/`stderr`, zero accelerator execs, and balanced ANE open/close counts.
    6. **Per-request `Responsive` streaming**: at every `(σ, s, tr)` satisfying `ServerInv`,
       every valid request `req` followed by arbitrary `trailing` bytes is handled under
       arbitrary short `read`/`write` splits and `-EINTR` interruptions:
       - `.ok σ' resp expectedExecs` → advances to `ServerInv σ'`, emits `encodeResp resp`
         immediately (`stderrDelta = []`, `loadDelta = 0`, `execDelta = expectedExecs`,
         `shmPost`).
       - `.reject errCode` → stays alive in `ServerInv σ`, emits `encodeErrResponse`,
         (`stderrDelta = []`, `loadDelta = 0`, `execDelta = 0`, `shmUnchanged`).
    7. **Clean `EOF` shutdown**: empty `unreadStdin` exits cleanly with `exitCode = 0`,
       `signal = none`, empty deltas, zero loads/execs, balanced `aneOpenCount = aneCloseCount`,
       and `allAneFdsClosed`.
    8. **Truncated framing shutdown**: any `IsTruncatedFrame` on `unreadStdin` exits cleanly with
       `exitCode = 1`, `signal = none`, empty deltas, zero loads/execs, balanced
       `aneOpenCount = aneCloseCount`, and `allAneFdsClosed`. -/
def S_vaneServer_e2e_sound
    (target : Target)
    {ServerState Req Resp : Type}
    (initSpecState : ServerState)
    (numProgs : Nat)
    (validReq : ServerState → Req → Prop)
    (reqIdOf : Req → UInt64)
    (encodeReq : Req → List (BitVec 8))
    (encodeResp : Resp → List (BitVec 8))
    (specStep : ServerState → Req → ServerStepOutcome ServerState Resp)
    (shmPre : ServerState → Req → VaneState → Prop)
    (shmPost : ServerState → Req → Resp → VaneState → VaneState → Prop)
    (hostMutate : ServerState → VaneState → VaneState → Prop)
    (srvInitValid : VaneServerInit → Prop)
    (elfBytes : List (BitVec 8)) : Prop :=
  Elf16KPageSafe elfBytes ∧
  (∃ req σ' resp n, validReq initSpecState req ∧ specStep initSpecState req = .ok σ' resp n) ∧
  (∃ srvInit, srvInitValid srvInit ∧ srvInit.deviceFault = none) ∧
  ∃ (ServerInv : ServerState → VaneState → List VaneEffect → Prop),
    -- (0) Inter-request host-environment closure
    (∀ σ s tr extra, ServerInv σ s tr → ServerInv σ (hostAppendStdin s extra) tr) ∧
    (∀ σ s tr budget, ServerInv σ s tr → ServerInv σ (hostSetEintrBudget s budget) tr) ∧
    (∀ σ s tr s', ServerInv σ s tr → hostMutate σ s s' → ServerInv σ s' tr) ∧
    -- (1) Load-once startup on healthy device
    (∀ img inputs srvInit,
      Arm64.Process.ElfImage.parse elfBytes = .ok img →
      inputs.Valid →
      srvInitValid srvInit →
      srvInit.deviceFault = none →
      ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
        VaneServerStepReachesTrace target
          (fun s tr =>
            ServerInv initSpecState s tr ∧
            s.cpu.status = .Running ∧
            aneLoadCount tr = numProgs ∧
            accelExecCount tr = 0 ∧
            s.cpu.os.stdoutBytes = [] ∧
            s.cpu.os.stderrBytes = [] ∧
            s.cpu.os.fs.stdinPos = 0)
          s0 []) ∧
    -- (2) Fail-closed startup on faulted / missing / busy device (valid Linux errno 1..4095)
    (∀ img inputs srvInit,
      Arm64.Process.ElfImage.parse elfBytes = .ok img →
      inputs.Valid →
      srvInitValid srvInit →
      (∃ err, srvInit.deviceFault = some err ∧ 1 ≤ err.toNat ∧ err.toNat ≤ LINUX_MAX_ERRNO) →
      ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
        AsmCore.Process.ProcessRunsTo (vaneServerMachine target) () s0
          (post := fun out =>
            out.exitCode ≠ 0#64 ∧
            out.signal = none ∧
            out.stdout = [] ∧
            out.stderr = [])
          (tracePost := fun _ tr =>
            accelExecCount tr = 0 ∧
            aneOpenCount tr = aneCloseCount tr)) ∧
    -- (3) Per-request Responsive streaming under partial read/write + -EINTR
    (∀ (σ : ServerState) (s : VaneState) (tr : List VaneEffect),
      AsmCore.Process.Responsive (vaneServerMachine target) ()
        (Request := Req × List (BitVec 8))
        (requestReady := fun s0 tr0 (req, trailing) =>
          ServerInv σ s0 tr0 ∧
          s0.cpu.status = .Running ∧
          validReq σ req ∧
          s0.cpu.os.fs.unreadStdin = encodeReq req ++ trailing ∧
          shmPre σ req s0)
        (requestHandled := fun s0 tr0 (req, trailing) s1 tr1 =>
          s1.cpu.status = .Running ∧
          s1.cpu.os.fs.unreadStdin = trailing ∧
          stderrDelta s0.cpu.os s1.cpu.os = [] ∧
          aneLoadCount (tr1.drop tr0.length) = 0 ∧
          match specStep σ req with
          | .ok σ' resp expectedExecs =>
            ServerInv σ' s1 tr1 ∧
            stdoutDelta s0.cpu.os s1.cpu.os = encodeResp resp ∧
            accelExecCount (tr1.drop tr0.length) = expectedExecs ∧
            shmPost σ req resp s0 s1
          | .reject errCode =>
            ServerInv σ s1 tr1 ∧
            stdoutDelta s0.cpu.os s1.cpu.os = encodeErrResponse (reqIdOf req) errCode ∧
            accelExecCount (tr1.drop tr0.length) = 0 ∧
            shmUnchanged s0 s1)
        s tr) ∧
    -- (4) Clean EOF shutdown
    (∀ (σ : ServerState) (s : VaneState) (tr : List VaneEffect),
      ServerInv σ s tr →
      s.cpu.status = .Running →
      s.cpu.os.fs.unreadStdin = [] →
      VaneServerStepReachesTrace target
        (fun sf trf =>
          ∃ out, AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
            out.exitCode = 0#64 ∧
            out.signal = none ∧
            stdoutDelta s.cpu.os sf.cpu.os = [] ∧
            stderrDelta s.cpu.os sf.cpu.os = [] ∧
            aneLoadCount (trf.drop tr.length) = 0 ∧
            accelExecCount (trf.drop tr.length) = 0 ∧
            aneOpenCount trf = aneCloseCount trf ∧
            allAneFdsClosed sf.dev.ane)
        s tr) ∧
    -- (5) Truncated framing shutdown (exitCode = 1, zero spurious execs)
    (∀ (σ : ServerState) (s : VaneState) (tr : List VaneEffect),
      ServerInv σ s tr →
      s.cpu.status = .Running →
      IsTruncatedFrame validReq encodeReq σ s.cpu.os.fs.unreadStdin →
      VaneServerStepReachesTrace target
        (fun sf trf =>
          ∃ out, AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
            out.exitCode = 1#64 ∧
            out.signal = none ∧
            stdoutDelta s.cpu.os sf.cpu.os = [] ∧
            stderrDelta s.cpu.os sf.cpu.os = [] ∧
            aneLoadCount (trf.drop tr.length) = 0 ∧
            accelExecCount (trf.drop tr.length) = 0 ∧
            aneOpenCount trf = aneCloseCount trf ∧
            allAneFdsClosed sf.dev.ane)
        s tr)

-- ============================================================================
-- 5. Concrete ONNX Server Instantiation (`S_compileOnnxToServerElf_e2e_sound`)
-- ============================================================================

/-- Frame-level FP16 input-domain precondition predicate enforced at runtime by compiled static
    ELFs when `reqNonNaN` (`requires_non_nan_inputs`) or `reqNeNorm` (`requires_ne_norm_inputs`)
    is enabled. -/
def FramePreconditionsOk (reqNonNaN reqNeNorm : Bool)
    (frame : Array (Machine.Surface UInt16)) : Prop :=
  (reqNonNaN = true → InputsNonNaN frame) ∧
  (reqNeNorm = true → InputsNeNorm frame)

/-- Static artifact returned by an ONNX → `VaneServer` ELF64 compiler so callers know the exact
    compile-time FP16 input-domain guards and ping-pong `SHM_SLOT` geometry statically. -/
structure CompiledOnnxServer where
  elfBytes      : List (BitVec 8)
  reqNonNaN     : Bool
  reqNeNorm     : Bool
  shmSlotLayout : ShmSlotLayout
  deriving DecidableEq, Repr

/-- Computable FP16 non-NaN check across all populated cells of an input frame. -/
def inputsNonNaNBool (inputs : Array (Machine.Surface UInt16)) : Bool :=
  inputs.all fun sf => sf.all fun cell =>
    match cell with
    | none => true
    | some u => !isF16NaN u

/-- Computable FP16 `neNorm` fixed-point check across all populated cells of an input frame. -/
def inputsNeNormBool (inputs : Array (Machine.Surface UInt16)) : Bool :=
  inputs.all fun sf => sf.all fun cell =>
    match cell with
    | none => true
    | some u => neNorm u == u

/-- Logical requests accepted by an ONNX `VaneServer`: valid/FP16-guarded `TAG_RUN_SLOT`,
    out-of-range slot index (`ERR_BAD_SLOT`), and unrecognized tag header (`ERR_BAD_TAG`). -/
inductive OnnxServerReq where
  | runSlot (reqId : UInt64) (shmSlotIdx : UInt32) (frame : Array (Machine.Surface UInt16))
  | badSlot (reqId : UInt64) (shmSlotIdx : UInt32)
  | badTag  (hdr : VanePacketHeader)

/-- Extract the correlation `reqId` from an `OnnxServerReq`. -/
def OnnxServerReq.reqId : OnnxServerReq → UInt64
  | .runSlot id _ _ => id
  | .badSlot id _ => id
  | .badTag hdr => hdr.reqId

/-- Wire encoding of an `OnnxServerReq` via the canonical `VaneRequest` packet encoder. -/
def encodeOnnxServerReq : OnnxServerReq → List (BitVec 8)
  | .runSlot reqId shmSlotIdx _ => encodeVaneRequest (.runSlot reqId shmSlotIdx)
  | .badSlot reqId shmSlotIdx   => encodeVaneRequest (.runSlot reqId shmSlotIdx)
  | .badTag hdr                 => encodeVaneRequest (.badTag hdr)

/-- Well-formedness of an `OnnxServerReq` against `(rawOnnx, opts, lay)`. -/
def validOnnxServerReq (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (lay : ShmSlotLayout)
    (_ : Unit) : OnnxServerReq → Prop
  | .runSlot _ shmSlotIdx frame =>
    shmSlotIdx.toNat < lay.numSlots ∧
    ValidOnnxInputs rawOnnx opts frame ∧
    (surfacesToBytes frame).length = lay.inBytes
  | .badSlot _ shmSlotIdx =>
    lay.numSlots ≤ shmSlotIdx.toNat
  | .badTag hdr =>
    hdr.tag ≠ TAG_RUN_SLOT

/-- Logical per-request step outcome for an ONNX `VaneServer` (rejecting bad slots, bad tags,
    NaN inputs, and `-0.0` inputs in-band with `TAG_ERR` while keeping the server alive). -/
def onnxServerSpecStep (reqNonNaN reqNeNorm : Bool) (stepsPerFrame : Nat)
    (_ : Unit) : OnnxServerReq → ServerStepOutcome Unit VaneResponse
  | .runSlot reqId shmSlotIdx frame =>
    if reqNonNaN && !inputsNonNaNBool frame then
      .reject ERR_FP16_NAN
    else if reqNeNorm && !inputsNeNormBool frame then
      .reject ERR_FP16_NENORM
    else
      .ok () (.slotDone reqId shmSlotIdx) stepsPerFrame
  | .badSlot _ _ => .reject ERR_BAD_SLOT
  | .badTag _    => .reject ERR_BAD_TAG

/-- `SHM_SLOT` input precondition for `OnnxServerReq`: for `.runSlot`, slot `shmSlotIdx` holds
    the flat little-endian FP16 bytes of `frame` at `[inOffset, inOffset + inBytes)`. -/
def onnxServerShmPre (lay : ShmSlotLayout) (_ : Unit) (req : OnnxServerReq) (s0 : VaneState) : Prop :=
  match req with
  | .runSlot _ shmSlotIdx frame =>
    readShmSlice s0 lay shmSlotIdx.toNat lay.inOffset lay.inBytes = some (surfacesToBytes frame)
  | _ => True

/-- `SHM_SLOT` output postcondition for `OnnxServerReq`: for accepted `.runSlot`, slot
    `shmSlotIdx` holds the exact `evalOnnxBytes` output bytes at `[outOffset, outOffset + outBytes)`
    and every other ping-pong slot `j ≠ shmSlotIdx` is bit-for-bit unchanged. -/
def onnxServerShmPost (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (lay : ShmSlotLayout)
    (_ : Unit) (req : OnnxServerReq) (_ : VaneResponse) (s0 s1 : VaneState) : Prop :=
  match req with
  | .runSlot _ shmSlotIdx frame =>
    ∃ outSurfs,
      evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
      (surfacesToBytes outSurfs).length = lay.outBytes ∧
      readShmSlice s1 lay shmSlotIdx.toNat lay.outOffset lay.outBytes = some (surfacesToBytes outSurfs) ∧
      otherShmSlotsUnchanged s0 s1 lay shmSlotIdx.toNat
  | _ => shmUnchanged s0 s1

/-- Concrete ONNX → persistent `VaneServer` ELF64 end-to-end soundness specification.
    Fixes the static metadata contract (`CompiledOnnxServer` exposes `reqNonNaN`, `reqNeNorm`,
    and `shmSlotLayout` directly to callers), binds `vaneServerMachine opts.target`, and
    instantiates `S_vaneServer_e2e_sound`. -/
def S_compileOnnxToServerElf_e2e_sound
    (compileServerFn : ByteArray → CompileOnnxOpts → Except String CompiledOnnxServer) : Prop :=
  ∀ (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (srv : CompiledOnnxServer),
    compileServerFn rawOnnx opts = .ok srv →
      shmSlotLayoutWellFormed srv.shmSlotLayout ∧
      (∀ frame,
        ValidOnnxInputs rawOnnx opts frame →
        FramePreconditionsOk srv.reqNonNaN srv.reqNeNorm frame →
        ∃ outSurfs,
          evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
          (surfacesToBytes frame).length = srv.shmSlotLayout.inBytes ∧
          (surfacesToBytes outSurfs).length = srv.shmSlotLayout.outBytes) ∧
      ∃ (numProgs stepsPerFrame : Nat),
        0 < numProgs ∧
        0 < stepsPerFrame ∧
        S_vaneServer_e2e_sound
          (target := opts.target)
          (initSpecState := ())
          (numProgs := numProgs)
          (validReq := validOnnxServerReq rawOnnx opts srv.shmSlotLayout)
          (reqIdOf := OnnxServerReq.reqId)
          (encodeReq := encodeOnnxServerReq)
          (encodeResp := encodeVaneResponse)
          (specStep := onnxServerSpecStep srv.reqNonNaN srv.reqNeNorm stepsPerFrame)
          (shmPre := onnxServerShmPre srv.shmSlotLayout)
          (shmPost := onnxServerShmPost rawOnnx opts srv.shmSlotLayout)
          (hostMutate := fun _ s s' => ∃ off data, hostWriteShmRegion s off data = some s')
          (srvInitValid := fun srvInit =>
            srvInit.weights = none ∧
            ∃ shm, srvInit.shm = some shm ∧ shmSlotMatchesLayout shm srv.shmSlotLayout)
          srv.elfBytes

-- ============================================================================
-- 6. Multi-Slot `DECODE_BATCH` Non-Interference (`BatchNonInterference`)
-- ============================================================================

/-- Multi-slot `DECODE_BATCH` non-interference (`kvSlot` isolation & batch-invariance):
    given a per-slot KV-cache state projection `slotView`, validity predicate `validState`, and
    batched decode transition `decodeBatchStep`:
    1. Every slot not referenced in `items` has its `slotView` preserved bit-for-bit.
    2. For every pairwise-distinct valid batch `items` and every item `items[i]`, the emitted
       token `toks[i]` and updated `slotView σ' item.kvSlot` agree bit-for-bit with running
       the singleton batch `[items[i]]` on any valid state `σSingle` matching `slotView` on
       `item.kvSlot`. -/
def BatchNonInterference {KvState SlotView : Type}
    (slotView : KvState → UInt32 → SlotView)
    (validState : KvState → Prop)
    (decodeBatchStep : KvState → UInt64 → List DecodeBatchItem →
      Except UInt32 (KvState × List UInt32)) : Prop :=
  ∀ (σ : KvState) (seed : UInt64) (items : List DecodeBatchItem)
    (σ' : KvState) (toks : List UInt32),
    validState σ →
    (items.map (·.kvSlot)).Pairwise (· ≠ ·) →
    decodeBatchStep σ seed items = .ok (σ', toks) →
    toks.length = items.length ∧
    (∀ slot, slot ∉ items.map (·.kvSlot) → slotView σ' slot = slotView σ slot) ∧
    (∀ (i : Fin items.length) (σSingle : KvState),
      validState σSingle →
      slotView σSingle (items[i]'i.isLt).kvSlot = slotView σ (items[i]'i.isLt).kvSlot →
      ∃ σSingle' tokSingle,
        decodeBatchStep σSingle seed [items[i]'i.isLt] = .ok (σSingle', [tokSingle]) ∧
        toks.getD i.val 0 = tokSingle ∧
        slotView σ' (items[i]'i.isLt).kvSlot = slotView σSingle' (items[i]'i.isLt).kvSlot)

end Vane.Spec
