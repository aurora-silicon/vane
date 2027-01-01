module

public import Vane.Proofs.Elf.Llm.Loader
public import Vane.Proofs.Elf.Llm.TopK.Props
import all Vane.Proofs.Elf.Llm.Loader
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Core.Loader
import Vane.Proofs.Elf.Core.Padding
import Vane.Proofs.Elf.Core.StepRules
public import Vane.Proofs.Elf.Llm.Host.PackHelpers
public import Vane.Proofs.Elf.Llm.Plan.Rodata
public section

/-!
# Persistent LLM `VaneServer` Invariant & Host-Environment Closure (`Vane.Proofs.Elf.LlmInv`)

Proves:
1. Frame-preservation lemmas (`LlmMemOk.of_frame`, `WeightsMappedOk.of_frame`,
   `LlmShmMappedOk.of_frame`, `llmRodata_frozenRead64`, `llmCfg_frozenRead64`).
2. Surface-in-memory & per-slot KV-cache representation (`LlmSlotMatchesMem`,
   `surfaceToBytes_llmZeroSurface`, `llmSlotMatchesMem_init`, preservation under disjoint writes).
3. Persistent whole-server execution invariant `LlmExecInv` and top-level `LlmServerInv`
   (existentially quantifying `ctx`, `wBase`, `shmBase`).
4. `SHM_SLOT` readout & preservation helpers (`llmReadShmRegion_mapped`, `llmReadShmSlice_mapped`,
   `llmShmUnchanged_of_readBytes`, `llmWriteBytes_bss_shm_unchanged`, `.bss`/`SHM`/weights
   address disjointness).
5. Clause (0) inter-request host-environment closure (`LlmExecInv.hostAppendStdin`,
   `LlmExecInv.hostSetEintrBudget`, `llmServerInv_clause0`).
-/

namespace Vane.Proofs.Elf.LlmInv

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack

-- ============================================================================
-- 1. `MemFramePreserved` Bridges & Frozen `.rodata` Readouts
-- ============================================================================

theorem llmMemOk_of_frame {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m m' : Arm64.Memory}
    (h : LlmMemOk L ctx m) (hf : MemFramePreserved m m') :
    LlmMemOk L ctx m' where
  keepsFrozen := keepsFrozen_trans h.keepsFrozen hf.1
  bssPerm := fun off hoff => by rw [hf.2.1]; exact h.bssPerm off hoff
  bssMeta := fun off hoff => hf.2.2 _ (h.bssMeta off hoff)

theorem weightsMappedOk_of_frame {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m m' : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat}
    (h : WeightsMappedOk L m wBase wSize) (hf : MemFramePreserved m m') :
    WeightsMappedOk L m' wBase wSize where
  sizeEq := h.sizeEq
  minAddr := h.minAddr
  aligned16K := h.aligned16K
  vaLimit := h.vaLimit
  wtPerm := fun off hoff => by rw [hf.2.1]; exact h.wtPerm off hoff
  wtMeta := fun off hoff => hf.2.2 _ (h.wtMeta off hoff)
  wtBytes := fun off hoff => by
    have hfr : m.Frozen (wBase + BitVec.ofNat 64 off) := by
      unfold Mem.Frozen; rw [h.wtPerm off hoff]; rfl
    rw [(hf.1 _ hfr).1]; exact h.wtBytes off hoff
  disjBss := h.disjBss
  disjSeg0 := h.disjSeg0

theorem llmShmMappedOk_of_frame {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m m' : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (h : LlmShmMappedOk L m wBase wSize shmBase shmSize) (hf : MemFramePreserved m m') :
    LlmShmMappedOk L m' wBase wSize shmBase shmSize where
  minAddr := h.minAddr
  aligned16K := h.aligned16K
  vaLimit := h.vaLimit
  shmPerm := fun off hoff => by rw [hf.2.1]; exact h.shmPerm off hoff
  shmMeta := fun off hoff => hf.2.2 _ (h.shmMeta off hoff)
  disjBss := h.disjBss
  disjSeg0 := h.disjSeg0
  disjWeights := h.disjWeights

theorem llmSeg0_frozen_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} (hoff : off < L.seg0Len) :
    m.Frozen (llmRodataAddr off) := by
  have hSeg0Le : L.seg0Len ≤ (llmSeg0Region L).bytes.length := by
    rw [llmSeg0Region_length L]
    have hge : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
      unfold pageAlignUp Obj.pageSize; omega
    omega
  have hc := llm_seg0_cell ctx (off := off) (by omega)
  have hkf := keepsFrozen_seg0_byte hmem.keepsFrozen hc.1 hc.2.1 hc.2.2.1
  unfold Mem.Frozen llmRodataAddr
  rw [hkf.2.1]; rfl

theorem llmRodata_frozenRead64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off v : Nat} (h : BytesAt srv.elfBytes off (u64BytesLE v)) :
    FrozenRead64 m (llmRodataAddr off) (BitVec.ofNat 64 v) := by
  have hr := llmRodata_read64 hmem h
  have hLen : off + 8 ≤ L.seg0Len := by
    have h1 := h.1
    rw [L.elfBytes_eq, baBytes_length, L.buf_size] at h1
    simpa [u64BytesLE] using h1
  refine ⟨hr.2, hr.1, fun k hk => ?_⟩
  rw [llmRodataAddr_add]
  exact llmSeg0_frozen_at hmem (by omega)

theorem llmCfg_frozenRead64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    (k : Nat) (hk : k < LLM_CFG_U64_COUNT) :
    FrozenRead64 m
      (BitVec.ofNat 64 LLM_CFG_VADDR + BitVec.ofNat 64 (8 * k))
      (BitVec.ofNat 64 (L.cfg_fields[k]'(L.cfg_fields_len ▸ hk))) := by
  have hkLen : k < L.cfg_fields.length := L.cfg_fields_len ▸ hk
  have h := llmRodata_frozenRead64 hmem (L.cfg_at k hkLen)
  have hAddr : llmRodataAddr (LLM_CFG_OFFSET + 8 * k) =
      BitVec.ofNat 64 LLM_CFG_VADDR + BitVec.ofNat 64 (8 * k) := by
    unfold llmRodataAddr LLM_CFG_VADDR
    rw [bv64_add_ofNat, Nat.add_assoc]
  rwa [hAddr] at h

-- ============================================================================
-- 2. Address Disjointness Helpers (`.bss` vs `.bss`, `.bss` vs `SHM`, `.bss` vs `weights`)
-- ============================================================================

theorem llmBss_total_le_seg1MemSz {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    L.bundle.bss.totalBssUsed ≤ L.seg1MemSz := by
  rw [L.seg1MemSz_eq]
  exact Nat.le_trans (Nat.le_max_right 1 _) (alignUp_ge _ _)

theorem llmBss_addr_ne_of_disj {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {a alen b blen i j : Nat}
    (ha : a + alen ≤ L.seg1MemSz) (hb : b + blen ≤ L.seg1MemSz)
    (hdisj : BssRangesDisjoint a alen b blen) (hi : i < alen) (hj : j < blen) :
    llmBssAddr L (a + i) ≠ llmBssAddr L (b + j) := by
  intro heq
  have hMax := L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have ht := congrArg BitVec.toNat heq
  unfold llmBssAddr at ht
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  rcases hdisj with h1 | h2 <;> omega

theorem llmBss_addr_ne_shm {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hshm : LlmShmMappedOk L m wBase wSize shmBase shmSize)
    {bssOff shmOff : Nat} (hbss : bssOff < L.seg1MemSz) (hshmOff : shmOff < shmSize) :
    llmBssAddr L bssOff ≠ shmBase + BitVec.ofNat 64 shmOff := by
  intro heq
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshm.vaLimit
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hDisj := hshm.disjBss
  have hL : (llmBssAddr L bssOff).toNat = L.seg1Vaddr + bssOff := by
    unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hR : (shmBase + BitVec.ofNat 64 shmOff).toNat = shmBase.toNat + shmOff := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ht := congrArg BitVec.toNat heq; rw [hL, hR] at ht
  rcases hDisj with h1 | h2 <;> omega

theorem llmBss_addr_ne_weights {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat}
    (hwm : WeightsMappedOk L m wBase wSize)
    {bssOff wOff : Nat} (hbss : bssOff < L.seg1MemSz) (hwOff : wOff < wSize) :
    llmBssAddr L bssOff ≠ wBase + BitVec.ofNat 64 wOff := by
  intro heq
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hwm.vaLimit
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hDisj := hwm.disjBss
  have hL : (llmBssAddr L bssOff).toNat = L.seg1Vaddr + bssOff := by
    unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hR : (wBase + BitVec.ofNat 64 wOff).toNat = wBase.toNat + wOff := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ht := congrArg BitVec.toNat heq; rw [hL, hR] at ht
  rcases hDisj with h1 | h2 <;> omega

theorem llmWriteBytes_bss_shm_unchanged {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hshm : LlmShmMappedOk L m wBase wSize shmBase shmSize)
    {bssOff : Nat} {bs : List (BitVec 8)} (hfit : bssOff + bs.length ≤ L.seg1MemSz)
    {shmOff : Nat} (hshmOff : shmOff < shmSize) :
    (m.writeBytes (llmBssAddr L bssOff) bs).read8 (shmBase + BitVec.ofNat 64 shmOff) =
      m.read8 (shmBase + BitVec.ofNat 64 shmOff) := by
  apply writeBytes_read8_disjoint
  intro k hk heq
  rw [llmBssAddr_add] at heq
  exact (llmBss_addr_ne_shm hshm (by omega) hshmOff) heq.symm

-- ============================================================================
-- 3. Surface-to-Bytes & Per-Slot KV Cache Memory Representation
-- ============================================================================

theorem llmSurfSpan_eq_surfSpan (c h w : Nat) :
    llmSurfSpan c h w = surfSpan { c := c, h := h, w := w } := rfl

theorem llmSurfSpan_mod64 (c h w : Nat) : llmSurfSpan c h w % 64 = 0 := by
  unfold llmSurfSpan llmSurfPlane llmSurfRow
  have h64 := alignUp64_mod (2 * w)
  rw [Nat.mul_mod, Nat.mul_mod h, h64]
  simp

theorem surfaceToBytes_llmZeroSurface (c h w : Nat) :
    surfaceToBytes (llmZeroSurface c h w) = List.replicate (llmSurfSpan c h w) 0#8 := by
  have hmod2 : llmSurfSpan c h w % 2 = 0 := by
    have h64 := llmSurfSpan_mod64 c h w; omega
  have hlen : (surfaceToBytes (llmZeroSurface c h w)).length = llmSurfSpan c h w := by
    rw [surfaceToBytes_length]
    unfold llmZeroSurface surfaceOf
    rw [Array.size_ofFn, ← llmSurfSpan_eq_surfSpan]; omega
  apply List.ext_getElem (by rw [hlen, List.length_replicate])
  intro k hk1 hk2
  rw [List.getElem_replicate]
  simp only [surfaceToBytes, byteArrayToBytes, List.getElem_map, Array.getElem_toList]
  have hkData : k < (bytesOfSurface (llmZeroSurface c h w)).data.size := by
    change k < (bytesOfSurface (llmZeroSurface c h w)).size
    rw [bytesOfSurface_size]; rw [surfaceToBytes_length] at hk1; exact hk1
  change BitVec.ofNat 8 ((bytesOfSurface (llmZeroSurface c h w)).data[k]'hkData).toNat = 0#8
  simp only [bytesOfSurface, Array.getElem_ofFn]
  have hsz : (llmZeroSurface c h w).size = llmSurfSpan c h w / 2 := by
    unfold llmZeroSurface surfaceOf; rw [Array.size_ofFn, ← llmSurfSpan_eq_surfSpan]
  have hkd : k / 2 < (llmZeroSurface c h w).size := by rw [hsz]; omega
  have hcell : (llmZeroSurface c h w).getD (k / 2) none = some 0x0000 ∨
      (llmZeroSurface c h w).getD (k / 2) none = none := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkd, Option.getD_some]
    simp only [llmZeroSurface, surfaceOf, Array.getElem_ofFn]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcell with hc | hc <;> rw [hc] <;> dsimp only [Fp16Codec.toF16] <;> split <;> rfl

/-- Persistent `.bss` representation of one logical KV cache slot `slotIdx`:
    - `KvCacheClean spec slot`,
    - `slot.pos ≤ spec.ctxLen`,
    - `slotPos[slotIdx] = slot.pos`,
    - every layer's `kCache[l]` / `vCache[l]` has canonical `[numKVHeads, ctxLen - 1, headDim]`
      shape and matches `.bss` `kvBase + slotIdx * kvSlotStride + (2*l + isV) * kvPersistBytes`
      byte-for-byte via `surfaceToBytes`. -/
structure LlmSlotMatchesMem {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (m : Arm64.Memory) (slotIdx : Nat) (slot : LlmKvSlotState) : Prop where
  clean : KvCacheClean spec slot
  kSize : slot.kCache.size = spec.numLayers
  vSize : slot.vCache.size = spec.numLayers
  posLe : slot.pos ≤ spec.ctxLen
  posEq : m.read64 (llmBssAddr L (L.bundle.bss.slotPosOff + 8 * slotIdx)) = BitVec.ofNat 64 slot.pos
  kDims : ∀ l (hl : l < spec.numLayers),
    SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
      (slot.kCache[l]'(kSize.symm ▸ hl))
  vDims : ∀ l (hl : l < spec.numLayers),
    SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
      (slot.vCache[l]'(vSize.symm ▸ hl))
  kMem : ∀ l (hl : l < spec.numLayers),
    m.readBytes
      (llmBssAddr L (L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride +
        (2 * l) * L.bundle.bss.kvPersistBytes))
      L.bundle.bss.kvPersistBytes =
      surfaceToBytes (slot.kCache[l]'(kSize.symm ▸ hl))
  vMem : ∀ l (hl : l < spec.numLayers),
    m.readBytes
      (llmBssAddr L (L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride +
        (2 * l + 1) * L.bundle.bss.kvPersistBytes))
      L.bundle.bss.kvPersistBytes =
      surfaceToBytes (slot.vCache[l]'(vSize.symm ▸ hl))

theorem llmSlotMatchesMem_init {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m : Arm64.Memory} {slotIdx : Nat} (_hslot : slotIdx < spec.maxSlots)
    (hPos0 : m.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = 0#64)
    (hKv0 : ∀ off < P.L.bundle.bss.kvSlotStride,
      m.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) = 0#8) :
    LlmSlotMatchesMem P.L m slotIdx (initLlmKvSlotState spec) := by
  have hKvP : P.L.bundle.bss.kvPersistBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim :=
    P.hBssFields.2.1
  have hReadZero : ∀ (l : Nat) (hl : l < spec.numLayers) (isV : Bool),
      let idx := 2 * l + if isV then 1 else 0
      m.readBytes
        (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          idx * P.L.bundle.bss.kvPersistBytes))
        P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (llmZeroSurface spec.numKVHeads (spec.ctxLen - 1) spec.headDim) := by
    intro l hl isV
    dsimp only
    rw [surfaceToBytes_llmZeroSurface, ← hKvP]
    apply List.ext_getElem (by rw [readBytes_len, List.length_replicate])
    intro k hk1 hk2
    have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, List.getElem_replicate, llmBssAddr_add]
    have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl isV
    dsimp only at hIn
    have hEqOff : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + if isV then 1 else 0) * P.L.bundle.bss.kvPersistBytes + k =
        P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        ((2 * l + if isV then 1 else 0) * P.L.bundle.bss.kvPersistBytes + k) := by omega
    rw [hEqOff]
    exact hKv0 _ (by omega)
  refine {
    clean := surfaceClean_initLlmKvSlotState spec
    kSize := by simp [initLlmKvSlotState]
    vSize := by simp [initLlmKvSlotState]
    posLe := Nat.zero_le _
    posEq := hPos0
    kDims := fun l hl => ⟨fun _ _ _ => 0x0000, by simp [initLlmKvSlotState, llmZeroSurface]⟩
    vDims := fun l hl => ⟨fun _ _ _ => 0x0000, by simp [initLlmKvSlotState, llmZeroSurface]⟩
    kMem := fun l hl => by
      have h := hReadZero l hl false
      simpa [initLlmKvSlotState] using h
    vMem := fun l hl => by
      have h := hReadZero l hl true
      simpa [initLlmKvSlotState] using h
  }

theorem llmSlotMatchesMem_of_eq {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m m' : Arm64.Memory} {slotIdx : Nat} {slot : LlmKvSlotState}
    (h : LlmSlotMatchesMem L m slotIdx slot)
    (hPos : ∀ k < 8,
      m'.read8 (llmBssAddr L (L.bundle.bss.slotPosOff + 8 * slotIdx + k)) =
      m.read8 (llmBssAddr L (L.bundle.bss.slotPosOff + 8 * slotIdx + k)))
    (hKv : ∀ off < L.bundle.bss.kvSlotStride,
      m'.read8 (llmBssAddr L (L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride + off)) =
      m.read8 (llmBssAddr L (L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride + off))) :
    LlmSlotMatchesMem L m' slotIdx slot where
  clean := h.clean
  kSize := h.kSize
  vSize := h.vSize
  posLe := h.posLe
  posEq := by
    rw [read64_eq_of_read8 (m1 := m') (m2 := m) fun k hk => by rw [llmBssAddr_add]; exact hPos k hk]
    exact h.posEq
  kDims := h.kDims
  vDims := h.vDims
  kMem := fun l hl => by
    rw [← h.kMem l hl]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _
    have hk : k < L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hIn := L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
    have hEqOff : L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride +
        2 * l * L.bundle.bss.kvPersistBytes + k =
        L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride +
        (2 * l * L.bundle.bss.kvPersistBytes + k) := by omega
    rw [hEqOff]
    exact hKv _ (by omega)
  vMem := fun l hl => by
    rw [← h.vMem l hl]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _
    have hk : k < L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hIn := L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
    simp only [↓reduceIte] at hIn
    have hEqOff : L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride +
        (2 * l + 1) * L.bundle.bss.kvPersistBytes + k =
        L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride +
        ((2 * l + 1) * L.bundle.bss.kvPersistBytes + k) := by omega
    rw [hEqOff]
    exact hKv _ (by omega)

-- ============================================================================
-- 4. Persistent Whole-Server Invariant (`LlmExecInv` & `LlmServerInv`)
-- ============================================================================

/-- Persistent whole-server execution invariant after `loaded` programs are opened and loaded
    on ANE fds `5, 6, ..., 5 + loaded - 1`, `WEIGHTS_FD` (`fd 4`) is mapped `Perm.ro` at `wBase`,
    and `SHM_SLOT` (`fd 3`) is mapped `Perm.rw` at `shmBase`. -/
structure LlmExecInv {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (ctx : LlmLoadedCtx P.L) (σ : LlmServerState) (s : VaneState)
    (loaded : Nat) (wBase shmBase : BitVec 64) : Prop where
  running : s.cpu.status = .Running
  memOk : LlmMemOk P.L ctx s.cpu.mem
  wtMapped : WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size
  wtState : ∃ wt, s.dev.ane.weights = some wt ∧
    wt.fd = 4#64 ∧
    wt.size = srv.bundleBytes.size ∧
    wt.bytes = byteArrayToBytes srv.bundleBytes ∧
    wt.mappedBase = some wBase ∧
    wt.mappedLen = srv.bundleBytes.size
  shmMapped : LlmShmMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize
  shmState : ∃ shm, s.dev.ane.shm = some shm ∧
    shm.fd = 3#64 ∧
    shm.totalSize = P.L.bundle.shmLayout.totalSize ∧
    shm.numSlots = P.L.bundle.shmLayout.numSlots ∧
    shm.slotStride = P.L.bundle.shmLayout.slotStride ∧
    shm.mappedBase = some shmBase ∧
    shm.mappedLen = P.L.bundle.shmLayout.totalSize ∧
    shm.bytes.length = P.L.bundle.shmLayout.totalSize
  loadedLe : loaded ≤ P.L.bundle.numProgs
  x19_eq : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR
  x20_eq : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff
  x21_eq : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded
  x22_eq : s.cpu.readReg64 (.gpr 22#5) = wBase
  x23_eq : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff
  x28_eq : s.cpu.readReg64 (.gpr 28#5) = shmBase
  stdioClosed0 : s.cpu.os.fs.stdioClosed = 0#3
  stdinQueueNil : s.cpu.os.fs.stdinQueue = []
  fd0 : ∃ d0, s.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true
  fd1 : ∃ d1, s.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true
  fd3 : ∃ d3, s.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG
  fd4 : ∃ d4, s.cpu.os.fs.fds 4#64 = some d4 ∧ d4.kind = .custom WEIGHTS_FD_TAG
  aneOpen : ∀ j < loaded, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true
  fdsFree : ∀ n, 5 + loaded ≤ n → n < AsmCore.FsState.maxOpenFds →
    s.cpu.os.fs.fds (BitVec.ofNat 64 n) = none
  slotFdsMem : ∀ j < loaded,
    s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j)
  aneSlots : ∀ j (hj : j < loaded),
    let vh := P.progVh j (P.progsLen.symm ▸ Nat.lt_of_lt_of_le hj loadedLe)
    ∃ prog : AneLoadedProg,
      s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
      prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
      verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps)
  dmabufsNone : s.dev.ane.dmabufs = (fun _ => none)
  fencesNone : s.dev.ane.fences = (fun _ => none)
  deviceFaultNone : s.dev.ane.deviceFault = none
  loadsTotalEq : s.dev.ane.loadsTotal = loaded
  slotsSize : σ.slots.size = spec.maxSlots
  slotsMatch : ∀ slotIdx (hs : slotIdx < spec.maxSlots),
    LlmSlotMatchesMem P.L s.cpu.mem slotIdx (σ.slots[slotIdx]'(slotsSize.symm ▸ hs))

/-- Top-level persistent invariant `Inv : LlmServerState → VaneState → List VaneEffect → Prop`
    at `req_loop` (`pcAt 96`) with all `numProgs` ANE programs resident. -/
def LlmServerInv {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (σ : LlmServerState) (s : VaneState) (tr : List VaneEffect) : Prop :=
  ∃ (ctx : LlmLoadedCtx P.L) (wBase shmBase : BitVec 64),
    LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase ∧
    s.cpu.pc = pcAt 96 ∧
    aneOpenCount tr = P.L.bundle.numProgs ∧
    aneCloseCount tr = 0 ∧
    (∀ fd, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)

/-- Preserve `LlmExecInv` whenever memory, filesystem, `dev.ane`, and persistent registers
    `x19, x20, x21, x22, x23, x28` are unchanged. -/
theorem llmExecInv_of_unchanged {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s s' : VaneState}
    {loaded : Nat} {wBase shmBase : BitVec 64}
    (hinv : LlmExecInv P ctx σ s loaded wBase shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hmem' : s'.cpu.mem = s.cpu.mem)
    (hfs' : s'.cpu.os.fs = s.cpu.os.fs)
    (hane' : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    LlmExecInv P ctx σ s' loaded wBase shmBase := {
  running := hrun'
  memOk := by rw [hmem']; exact hinv.memOk
  wtMapped := by rw [hmem']; exact hinv.wtMapped
  wtState := by rw [hane']; exact hinv.wtState
  shmMapped := by rw [hmem']; exact hinv.shmMapped
  shmState := by rw [hane']; exact hinv.shmState
  loadedLe := hinv.loadedLe
  x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
  x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
  x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
  x22_eq := by rw [hregs 22#5 (by simp), hinv.x22_eq]
  x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
  x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
  stdioClosed0 := by rw [hfs']; exact hinv.stdioClosed0
  stdinQueueNil := by rw [hfs']; exact hinv.stdinQueueNil
  fd0 := by rw [hfs']; exact hinv.fd0
  fd1 := by rw [hfs']; exact hinv.fd1
  fd3 := by rw [hfs']; exact hinv.fd3
  fd4 := by rw [hfs']; exact hinv.fd4
  aneOpen := fun j hj => by unfold isAneFd; rw [hfs']; exact hinv.aneOpen j hj
  fdsFree := fun n h1 h2 => by rw [hfs']; exact hinv.fdsFree n h1 h2
  slotFdsMem := fun j hj => by rw [hmem']; exact hinv.slotFdsMem j hj
  aneSlots := by rw [hane']; exact hinv.aneSlots
  dmabufsNone := by rw [hane']; exact hinv.dmabufsNone
  fencesNone := by rw [hane']; exact hinv.fencesNone
  deviceFaultNone := by rw [hane']; exact hinv.deviceFaultNone
  loadsTotalEq := by rw [hane']; exact hinv.loadsTotalEq
  slotsSize := hinv.slotsSize
  slotsMatch := fun slotIdx hs => by rw [hmem']; exact hinv.slotsMatch slotIdx hs
}

/-- Preserve `LlmExecInv` across a `MemFramePreserved` memory update when `slotFds` and all
    KV slot metadata (`slotPos` + `kvBase`) are untouched (or explicitly updated to `σ'`). -/
theorem llmExecInv_of_frame {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ σ' : LlmServerState} {s s' : VaneState}
    {loaded : Nat} {wBase shmBase : BitVec 64}
    (hinv : LlmExecInv P ctx σ s loaded wBase shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hfs' : s'.cpu.os.fs = s.cpu.os.fs)
    (hane' : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hSlotFds : ∀ j < loaded,
      s'.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j))
    (hSlotsSz : σ'.slots.size = spec.maxSlots)
    (hSlotsMatch : ∀ slotIdx (hs : slotIdx < spec.maxSlots),
      LlmSlotMatchesMem P.L s'.cpu.mem slotIdx (σ'.slots[slotIdx]'(hSlotsSz.symm ▸ hs))) :
    LlmExecInv P ctx σ' s' loaded wBase shmBase := {
  running := hrun'
  memOk := llmMemOk_of_frame hinv.memOk hf
  wtMapped := weightsMappedOk_of_frame hinv.wtMapped hf
  wtState := by rw [hane']; exact hinv.wtState
  shmMapped := llmShmMappedOk_of_frame hinv.shmMapped hf
  shmState := by rw [hane']; exact hinv.shmState
  loadedLe := hinv.loadedLe
  x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
  x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
  x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
  x22_eq := by rw [hregs 22#5 (by simp), hinv.x22_eq]
  x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
  x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
  stdioClosed0 := by rw [hfs']; exact hinv.stdioClosed0
  stdinQueueNil := by rw [hfs']; exact hinv.stdinQueueNil
  fd0 := by rw [hfs']; exact hinv.fd0
  fd1 := by rw [hfs']; exact hinv.fd1
  fd3 := by rw [hfs']; exact hinv.fd3
  fd4 := by rw [hfs']; exact hinv.fd4
  aneOpen := fun j hj => by unfold isAneFd; rw [hfs']; exact hinv.aneOpen j hj
  fdsFree := fun n h1 h2 => by rw [hfs']; exact hinv.fdsFree n h1 h2
  slotFdsMem := hSlotFds
  aneSlots := by rw [hane']; exact hinv.aneSlots
  dmabufsNone := by rw [hane']; exact hinv.dmabufsNone
  fencesNone := by rw [hane']; exact hinv.fencesNone
  deviceFaultNone := by rw [hane']; exact hinv.deviceFaultNone
  loadsTotalEq := by rw [hane']; exact hinv.loadsTotalEq
  slotsSize := hSlotsSz
  slotsMatch := hSlotsMatch
}

-- ============================================================================
-- 5. `SHM_SLOT` Readouts & Unchanged Helpers
-- ============================================================================

/-- Reading a mapped `SHM_SLOT` region under `LlmExecInv` returns the live CPU memory bytes. -/
theorem llmReadShmRegion_mapped {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState}
    {loaded : Nat} {wBase shmBase : BitVec 64}
    (hinv : LlmExecInv P ctx σ s loaded wBase shmBase) {off len : Nat}
    (hfit : off + len ≤ P.L.bundle.shmLayout.totalSize) :
    readShmRegion s off len = some (s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 off) len) := by
  rcases hinv.shmState with ⟨shm, hshm, _, htot, _, _, hmBase, hmLen, _⟩
  unfold readShmRegion
  have hnotgt : ¬ (off + len > shm.totalSize) := by omega
  have hle : off + len ≤ shm.mappedLen := by omega
  have hrd : s.cpu.mem.canRead (shmBase + BitVec.ofNat 64 off) len = true :=
    hinv.shmMapped.canRead_shm hfit
  simp [hshm, hnotgt, hmBase, hle, hrd]

/-- Reading one per-slot `SHM_SLOT` slice under `LlmExecInv` returns the live CPU memory bytes. -/
theorem llmReadShmSlice_mapped {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState}
    {loaded : Nat} {wBase shmBase : BitVec 64}
    (hinv : LlmExecInv P ctx σ s loaded wBase shmBase) {shmSlotIdx off len : Nat}
    (hslot : shmSlotIdx < P.L.bundle.shmLayout.numSlots)
    (hfit : off + len ≤ P.L.bundle.shmLayout.slotStride) :
    readShmSlice s P.L.bundle.shmLayout shmSlotIdx off len =
      some (s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.bundle.shmLayout.slotStride + off)) len) := by
  unfold readShmSlice
  have hwf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
  have htotLe : P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride ≤ P.L.bundle.shmLayout.totalSize :=
    hwf.2.2.2.2.2.2.1
  have hmul : shmSlotIdx * P.L.bundle.shmLayout.slotStride + off + len ≤ P.L.bundle.shmLayout.totalSize := by
    have h1 : (shmSlotIdx + 1) * P.L.bundle.shmLayout.slotStride ≤
        P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  simp only [hslot, ↓reduceIte]
  exact llmReadShmRegion_mapped hinv hmul

/-- Two states satisfying `LlmExecInv` with identical live SHM bytes satisfy `shmUnchanged`. -/
theorem llmShmUnchanged_of_readBytes {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ0 σ1 : LlmServerState} {s0 s1 : VaneState}
    {loaded0 loaded1 : Nat} {wBase shmBase : BitVec 64}
    (hinv0 : LlmExecInv P ctx σ0 s0 loaded0 wBase shmBase)
    (hinv1 : LlmExecInv P ctx σ1 s1 loaded1 wBase shmBase)
    (heq : ∀ off < P.L.bundle.shmLayout.totalSize,
      s1.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s0.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off)) :
    shmUnchanged s0 s1 := by
  rcases hinv0.shmState with ⟨shm0, hshm0, _, htot0, _, _, _, _, _⟩
  unfold shmUnchanged
  rw [hshm0]; dsimp only []
  rw [htot0, llmReadShmRegion_mapped hinv0 (by omega), llmReadShmRegion_mapped hinv1 (by omega)]
  congr 1
  apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
  intro k hk1 _
  have hk : k < P.L.bundle.shmLayout.totalSize := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk]
  simpa using heq k hk

-- ============================================================================
-- 6. Clause (0): Inter-Request Host-Environment Closure
-- ============================================================================

/-- `hostAppendStdin` preserves `LlmExecInv`. -/
theorem LlmExecInv.hostAppendStdin {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState}
    {loaded : Nat} {wBase shmBase : BitVec 64}
    (hinv : LlmExecInv P ctx σ s loaded wBase shmBase) (extra : List (BitVec 8)) :
    LlmExecInv P ctx σ (Vane.Spec.hostAppendStdin s extra) loaded wBase shmBase := by
  have hEmpty : s.cpu.os.fs.stdinQueue.isEmpty = true := by rw [hinv.stdinQueueNil]; rfl
  refine {
    running := hinv.running, memOk := hinv.memOk
    wtMapped := hinv.wtMapped, wtState := hinv.wtState
    shmMapped := hinv.shmMapped, shmState := hinv.shmState
    loadedLe := hinv.loadedLe
    x19_eq := hinv.x19_eq, x20_eq := hinv.x20_eq, x21_eq := hinv.x21_eq
    x22_eq := hinv.x22_eq, x23_eq := hinv.x23_eq, x28_eq := hinv.x28_eq
    stdioClosed0 := by simp [Vane.Spec.hostAppendStdin, hEmpty, hinv.stdioClosed0]
    stdinQueueNil := by simp [Vane.Spec.hostAppendStdin, hinv.stdinQueueNil]
    fd0 := by simp [Vane.Spec.hostAppendStdin, hEmpty]; exact hinv.fd0
    fd1 := by simp [Vane.Spec.hostAppendStdin, hEmpty]; exact hinv.fd1
    fd3 := by simp [Vane.Spec.hostAppendStdin, hEmpty]; exact hinv.fd3
    fd4 := by simp [Vane.Spec.hostAppendStdin, hEmpty]; exact hinv.fd4
    aneOpen := fun j hj => by simpa [Vane.Spec.hostAppendStdin, isAneFd, hEmpty] using hinv.aneOpen j hj
    fdsFree := fun n h1 h2 => by simpa [Vane.Spec.hostAppendStdin, hEmpty] using hinv.fdsFree n h1 h2
    slotFdsMem := hinv.slotFdsMem, aneSlots := hinv.aneSlots
    dmabufsNone := hinv.dmabufsNone, fencesNone := hinv.fencesNone
    deviceFaultNone := hinv.deviceFaultNone, loadsTotalEq := hinv.loadsTotalEq
    slotsSize := hinv.slotsSize, slotsMatch := hinv.slotsMatch
  }

/-- `hostSetEintrBudget` preserves `LlmExecInv`. -/
theorem LlmExecInv.hostSetEintrBudget {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState}
    {loaded : Nat} {wBase shmBase : BitVec 64}
    (hinv : LlmExecInv P ctx σ s loaded wBase shmBase) (budget : Nat) :
    LlmExecInv P ctx σ (Vane.Spec.hostSetEintrBudget s budget) loaded wBase shmBase :=
  { hinv with }

/-- Clause (0) of `S_vaneServer_e2e_sound` for `LlmServerInv`:
    closed under `hostAppendStdin`, `hostSetEintrBudget`, and `hostMutate := fun _ s s' => s' = s`. -/
theorem llmServerInv_clause0 {spec buf srv} (P : CompiledLlmPlan spec buf srv) :
    (∀ σ s tr extra, LlmServerInv P σ s tr → LlmServerInv P σ (Vane.Spec.hostAppendStdin s extra) tr) ∧
    (∀ σ s tr budget, LlmServerInv P σ s tr → LlmServerInv P σ (Vane.Spec.hostSetEintrBudget s budget) tr) ∧
    (∀ σ s tr s', LlmServerInv P σ s tr → s' = s → LlmServerInv P σ s' tr) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro σ s tr extra ⟨ctx, wBase, shmBase, hinv, hpc, ho, hc, hout⟩
    exact ⟨ctx, wBase, shmBase, hinv.hostAppendStdin extra, hpc, ho, hc, hout⟩
  · rintro σ s tr budget ⟨ctx, wBase, shmBase, hinv, hpc, ho, hc, hout⟩
    exact ⟨ctx, wBase, shmBase, hinv.hostSetEintrBudget budget, hpc, ho, hc, hout⟩
  · rintro σ s tr s' hinv rfl
    exact hinv

end Vane.Proofs.Elf.LlmInv
