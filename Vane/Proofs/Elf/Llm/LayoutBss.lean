module

import all Vane.Elf.LlmServerEmit
public import Vane.Elf.LlmBundle
public section

/-!
# LLM Server `.bss` Bounds & Disjointness (`Vane.Proofs.Elf.LlmLayoutBss`)

Monotone `.bss` layout chain (`LlmBssBounds`) and pairwise disjointness of all
`.bss` regions, `loadArgs` sub-buffers, distinct KV slots and KV surfaces.
Submodule of `Vane.Proofs.Elf.LlmLayout`.
-/
namespace Vane.Proofs.Elf.LlmLayout

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
-- ============================================================================
-- 2. `.bss` Monotone Bounds & Complete Pairwise Disjointness
-- ============================================================================

/-- Half-open byte interval disjointness `[a0, a0 + alen) ∩ [b0, b0 + blen) = ∅`. -/
@[expose] def BssRangesDisjoint (a0 alen b0 blen : Nat) : Prop :=
  a0 + alen ≤ b0 ∨ b0 + blen ≤ a0

theorem bssRangesDisjoint_symm {a0 alen b0 blen : Nat}
    (h : BssRangesDisjoint a0 alen b0 blen) : BssRangesDisjoint b0 blen a0 alen :=
  h.elim Or.inr Or.inl

theorem bssRangesDisjoint_ne {a0 alen b0 blen : Nat}
    (h : BssRangesDisjoint a0 alen b0 blen) {i j : Nat} (hi : i < alen) (hj : j < blen) :
    a0 + i ≠ b0 + j := by
  rcases h with h1 | h2 <;> omega

/-- All 17 top-level `.bss` regions in strict monotone offset order. -/
inductive LlmBssRegion where
  | slotFds
  | loadArgsBlock
  | reqBuf
  | respBuf
  | seenSlots
  | slotPos
  | topKBuf
  | xBufA
  | xBufB
  | cosScratch
  | sinScratch
  | maskScratch
  | kvNewScratch
  | prefillKvScratch
  | lmOutScratch
  | stageScratch
  | kvBase
  deriving DecidableEq, Repr

/-- Exact monotone size & offset chain for `LlmBssLayout` produced by `assembleLlmBundle`. -/
structure LlmBssBounds (spec : LlmModelSpec) (numProgs : Nat) (bss : LlmBssLayout) where
  reqBufBytes : Nat
  respBufBytes : Nat
  seenSlotsBytes : Nat
  slotPosBytes : Nat
  topKBufBytes : Nat
  xBufBytes : Nat
  ropeBufBytes : Nat
  maskBufBytes : Nat
  kvNewScratchBytes : Nat
  prefillKvScratchBytes : Nat
  lmOutScratchBytes : Nat
  stageScratchBytes : Nat
  slotFdsOff_eq : bss.slotFdsOff = 0
  slotFds_le_loadArgs : numProgs * 8 ≤ bss.loadArgsOff
  loadArgs_le_reqBuf : bss.loadArgsOff + 448 ≤ bss.reqBufOff
  reqBuf_le_respBuf : bss.reqBufOff + reqBufBytes ≤ bss.respBufOff
  respBuf_le_seenSlots : bss.respBufOff + respBufBytes ≤ bss.seenSlotsOff
  seenSlots_le_slotPos : bss.seenSlotsOff + seenSlotsBytes ≤ bss.slotPosOff
  slotPos_le_topKBuf : bss.slotPosOff + slotPosBytes ≤ bss.topKBufOff
  topKBuf_le_xBufA : bss.topKBufOff + topKBufBytes ≤ bss.xBufAOff
  xBufA_le_xBufB : bss.xBufAOff + xBufBytes ≤ bss.xBufBOff
  xBufB_le_cosScratch : bss.xBufBOff + xBufBytes ≤ bss.cosScratchOff
  cosScratch_le_sinScratch : bss.cosScratchOff + ropeBufBytes ≤ bss.sinScratchOff
  sinScratch_le_maskScratch : bss.sinScratchOff + ropeBufBytes ≤ bss.maskScratchOff
  maskScratch_le_kvNewScratch : bss.maskScratchOff + maskBufBytes ≤ bss.kvNewScratchOff
  kvNewScratch_le_prefillKv : bss.kvNewScratchOff + kvNewScratchBytes ≤ bss.prefillKvScratchOff
  prefillKv_le_lmOut : bss.prefillKvScratchOff + prefillKvScratchBytes ≤ bss.lmOutScratchOff
  lmOut_le_stageScratch : bss.lmOutScratchOff + lmOutScratchBytes ≤ bss.stageScratchOff
  stageScratch_le_kvBase : bss.stageScratchOff + stageScratchBytes ≤ bss.kvBaseOff
  kvSlotStride_eq : bss.kvSlotStride = spec.numLayers * 2 * bss.kvPersistBytes
  totalBssUsed_eq : bss.totalBssUsed = bss.kvBaseOff + spec.maxSlots * bss.kvSlotStride
  -- Sizing lower bounds for every buffer
  reqBuf_ge_prefill : 28 + 4 * spec.maxPrefillTokens ≤ reqBufBytes
  reqBuf_ge_decode : 32 + 16 * spec.maxSlots ≤ reqBufBytes
  respBuf_ge : 20 + 4 * spec.maxSlots ≤ respBufBytes
  seenSlots_ge : spec.maxSlots ≤ seenSlotsBytes
  slotPos_ge : spec.maxSlots * 8 ≤ slotPosBytes
  topKBuf_ge : spec.topK * 8 ≤ topKBufBytes
  xDec_le_xBuf : bss.xDecBytes ≤ xBufBytes
  xPre_le_xBuf : bss.xPreBytes ≤ xBufBytes
  ropeDec_le_ropeBuf : bss.ropeDecBytes ≤ ropeBufBytes
  ropePre_le_ropeBuf : bss.ropePreBytes ≤ ropeBufBytes
  maskDec_le_maskBuf : bss.maskDecBytes ≤ maskBufBytes
  maskPre_le_maskBuf : bss.maskPreBytes ≤ maskBufBytes

/-- Byte range `(offset, length)` of each top-level `.bss` region. -/
@[expose] def LlmBssBounds.regionRange {spec numProgs bss} (B : LlmBssBounds spec numProgs bss) :
    LlmBssRegion → Nat × Nat
  | .slotFds          => (bss.slotFdsOff, numProgs * 8)
  | .loadArgsBlock    => (bss.loadArgsOff, 448)
  | .reqBuf           => (bss.reqBufOff, B.reqBufBytes)
  | .respBuf          => (bss.respBufOff, B.respBufBytes)
  | .seenSlots        => (bss.seenSlotsOff, B.seenSlotsBytes)
  | .slotPos          => (bss.slotPosOff, B.slotPosBytes)
  | .topKBuf          => (bss.topKBufOff, B.topKBufBytes)
  | .xBufA            => (bss.xBufAOff, B.xBufBytes)
  | .xBufB            => (bss.xBufBOff, B.xBufBytes)
  | .cosScratch       => (bss.cosScratchOff, B.ropeBufBytes)
  | .sinScratch       => (bss.sinScratchOff, B.ropeBufBytes)
  | .maskScratch      => (bss.maskScratchOff, B.maskBufBytes)
  | .kvNewScratch     => (bss.kvNewScratchOff, B.kvNewScratchBytes)
  | .prefillKvScratch => (bss.prefillKvScratchOff, B.prefillKvScratchBytes)
  | .lmOutScratch     => (bss.lmOutScratchOff, B.lmOutScratchBytes)
  | .stageScratch     => (bss.stageScratchOff, B.stageScratchBytes)
  | .kvBase           => (bss.kvBaseOff, spec.maxSlots * bss.kvSlotStride)

private def LlmBssRegion.rank : LlmBssRegion → Nat
  | .slotFds => 0 | .loadArgsBlock => 1 | .reqBuf => 2 | .respBuf => 3
  | .seenSlots => 4 | .slotPos => 5 | .topKBuf => 6 | .xBufA => 7
  | .xBufB => 8 | .cosScratch => 9 | .sinScratch => 10 | .maskScratch => 11
  | .kvNewScratch => 12 | .prefillKvScratch => 13 | .lmOutScratch => 14
  | .stageScratch => 15 | .kvBase => 16

@[expose] def LlmBssBounds.regionStart {spec numProgs bss} (B : LlmBssBounds spec numProgs bss) (r : LlmBssRegion) : Nat :=
  (B.regionRange r).1

@[expose] def LlmBssBounds.regionEnd {spec numProgs bss} (B : LlmBssBounds spec numProgs bss) (r : LlmBssRegion) : Nat :=
  (B.regionRange r).1 + (B.regionRange r).2

@[expose] def LlmBssRegion.ofRank : Nat → LlmBssRegion
  | 0 => .slotFds | 1 => .loadArgsBlock | 2 => .reqBuf | 3 => .respBuf
  | 4 => .seenSlots | 5 => .slotPos | 6 => .topKBuf | 7 => .xBufA
  | 8 => .xBufB | 9 => .cosScratch | 10 => .sinScratch | 11 => .maskScratch
  | 12 => .kvNewScratch | 13 => .prefillKvScratch | 14 => .lmOutScratch
  | 15 => .stageScratch | _ => .kvBase

private theorem LlmBssBounds.step_le {spec numProgs bss} (B : LlmBssBounds spec numProgs bss)
    (k : Nat) (hk : k < 16) :
    B.regionEnd (LlmBssRegion.ofRank k) ≤ B.regionStart (LlmBssRegion.ofRank (k + 1)) := by
  have h0 := B.slotFdsOff_eq
  have h1 := B.slotFds_le_loadArgs; have h2 := B.loadArgs_le_reqBuf
  have h3 := B.reqBuf_le_respBuf; have h4 := B.respBuf_le_seenSlots
  have h5 := B.seenSlots_le_slotPos; have h6 := B.slotPos_le_topKBuf
  have h7 := B.topKBuf_le_xBufA; have h8 := B.xBufA_le_xBufB
  have h9 := B.xBufB_le_cosScratch; have h10 := B.cosScratch_le_sinScratch
  have h11 := B.sinScratch_le_maskScratch; have h12 := B.maskScratch_le_kvNewScratch
  have h13 := B.kvNewScratch_le_prefillKv; have h14 := B.prefillKv_le_lmOut
  have h15 := B.lmOut_le_stageScratch; have h16 := B.stageScratch_le_kvBase
  match k with
  | 0 => change bss.slotFdsOff + numProgs * 8 ≤ bss.loadArgsOff; omega
  | 1 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 2 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 3 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 4 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 5 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 6 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 7 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 8 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 9 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 10 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 11 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 12 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 13 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 14 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | 15 => dsimp only [LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange, LlmBssRegion.ofRank]; omega
  | _ + 16 => omega

theorem LlmBssBounds.chain_lt {spec numProgs bss} (B : LlmBssBounds spec numProgs bss)
    {a b : Nat} (hab : a < b) (hb : b ≤ 16) :
    B.regionEnd (LlmBssRegion.ofRank a) ≤ B.regionStart (LlmBssRegion.ofRank b) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases heq : a = k
    · subst heq; exact B.step_le a (by omega)
    · have h1 := ih (by omega) (by omega)
      have h2 := B.step_le k (by omega)
      have h3 : B.regionStart (LlmBssRegion.ofRank k) ≤ B.regionEnd (LlmBssRegion.ofRank k) :=
        Nat.le_add_right _ _
      omega

/-- Every `.bss` region fits inside `[0, bss.totalBssUsed)`. -/
theorem LlmBssBounds.region_le_total {spec numProgs bss} (B : LlmBssBounds spec numProgs bss)
    (r : LlmBssRegion) :
    (B.regionRange r).1 + (B.regionRange r).2 ≤ bss.totalBssUsed := by
  have hr : LlmBssRegion.ofRank r.rank = r := by cases r <;> rfl
  have hle : r.rank ≤ 16 := by cases r <;> decide
  by_cases h16 : r.rank = 16
  · have : r = .kvBase := by cases r <;> simp [LlmBssRegion.rank] at h16 ⊢
    subst this; dsimp only [LlmBssBounds.regionRange]; rw [B.totalBssUsed_eq]; exact Nat.le_refl _
  · have hch := B.chain_lt (a := r.rank) (b := 16) (by omega) (Nat.le_refl 16)
    rw [hr] at hch
    change (B.regionRange r).1 + (B.regionRange r).2 ≤ bss.kvBaseOff at hch
    rw [B.totalBssUsed_eq]; omega

/-- Complete pairwise disjointness of all 17 top-level `.bss` regions. -/
theorem LlmBssBounds.regions_disjoint {spec numProgs bss} (B : LlmBssBounds spec numProgs bss)
    {r1 r2 : LlmBssRegion} (hne : r1 ≠ r2) :
    BssRangesDisjoint (B.regionRange r1).1 (B.regionRange r1).2
      (B.regionRange r2).1 (B.regionRange r2).2 := by
  have hr1 : LlmBssRegion.ofRank r1.rank = r1 := by cases r1 <;> rfl
  have hr2 : LlmBssRegion.ofRank r2.rank = r2 := by cases r2 <;> rfl
  have hneRank : r1.rank ≠ r2.rank := fun h => hne (by rw [← hr1, ← hr2, h])
  have hle1 : r1.rank ≤ 16 := by cases r1 <;> decide
  have hle2 : r2.rank ≤ 16 := by cases r2 <;> decide
  rcases Nat.lt_or_gt_of_ne hneRank with hlt | hgt
  · left; have h := B.chain_lt hlt hle2; rwa [hr1, hr2] at h
  · right; have h := B.chain_lt hgt hle1; rwa [hr1, hr2] at h

/-- Pairwise disjointness of the 4 sub-buffers inside `loadArgsBlock`:
    `loadArgs[248]` (`+0`), `secScratch[64]` (`+256`), `execArgs[16]` (`+320`), `bufsScratch[64]` (`+336`). -/
theorem llmLoadArgs_subbuffers_disjoint (loadArgsOff : Nat) :
    BssRangesDisjoint (loadArgsOff + 0) 248 (loadArgsOff + 256) 64 ∧
    BssRangesDisjoint (loadArgsOff + 0) 248 (loadArgsOff + 320) 16 ∧
    BssRangesDisjoint (loadArgsOff + 0) 248 (loadArgsOff + 336) 64 ∧
    BssRangesDisjoint (loadArgsOff + 256) 64 (loadArgsOff + 320) 16 ∧
    BssRangesDisjoint (loadArgsOff + 256) 64 (loadArgsOff + 336) 64 ∧
    BssRangesDisjoint (loadArgsOff + 320) 16 (loadArgsOff + 336) 64 ∧
    loadArgsOff + 336 + 64 ≤ loadArgsOff + 448 := by
  refine ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
    Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), by omega⟩

/-- Persistent KV slot `s` resides inside `[kvBaseOff, totalBssUsed)` and distinct slots `s1 ≠ s2`
    are strictly disjoint. -/
theorem LlmBssBounds.kvSlots_disjoint {spec numProgs bss} (_B : LlmBssBounds spec numProgs bss)
    {s1 s2 : Nat} (hne : s1 ≠ s2) :
    BssRangesDisjoint (bss.kvBaseOff + s1 * bss.kvSlotStride) bss.kvSlotStride
      (bss.kvBaseOff + s2 * bss.kvSlotStride) bss.kvSlotStride := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hmul : (s1 + 1) * bss.kvSlotStride ≤ s2 * bss.kvSlotStride :=
      Nat.mul_le_mul_right bss.kvSlotStride hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · right
    have hmul : (s2 + 1) * bss.kvSlotStride ≤ s1 * bss.kvSlotStride :=
      Nat.mul_le_mul_right bss.kvSlotStride hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem LlmBssBounds.kvSlot_in_bounds {spec numProgs bss} (B : LlmBssBounds spec numProgs bss)
    {s : Nat} (hs : s < spec.maxSlots) :
    bss.kvBaseOff + s * bss.kvSlotStride + bss.kvSlotStride ≤ bss.totalBssUsed := by
  have hmul : (s + 1) * bss.kvSlotStride ≤ spec.maxSlots * bss.kvSlotStride :=
    Nat.mul_le_mul_right bss.kvSlotStride hs
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [B.totalBssUsed_eq]; omega

/-- Distinct `(layer, isV)` persistent KV surfaces inside a slot `s` are strictly disjoint and
    contained within `[kvBaseOff + s * kvSlotStride, + kvSlotStride)`. -/
theorem LlmBssBounds.kvLayerSurfaces_disjoint {spec numProgs bss} (_B : LlmBssBounds spec numProgs bss)
    (s l1 l2 : Nat) (v1 v2 : Bool) (hne : l1 ≠ l2 ∨ v1 ≠ v2) :
    let idx1 := 2 * l1 + if v1 then 1 else 0
    let idx2 := 2 * l2 + if v2 then 1 else 0
    BssRangesDisjoint
      (bss.kvBaseOff + s * bss.kvSlotStride + idx1 * bss.kvPersistBytes) bss.kvPersistBytes
      (bss.kvBaseOff + s * bss.kvSlotStride + idx2 * bss.kvPersistBytes) bss.kvPersistBytes := by
  dsimp only
  have hneIdx : (2 * l1 + if v1 then 1 else 0) ≠ (2 * l2 + if v2 then 1 else 0) := by
    cases v1 <;> cases v2 <;> simp at hne ⊢ <;> omega
  rcases Nat.lt_or_gt_of_ne hneIdx with hlt | hgt
  · left
    have hmul : ((2 * l1 + if v1 then 1 else 0) + 1) * bss.kvPersistBytes ≤
        (2 * l2 + if v2 then 1 else 0) * bss.kvPersistBytes :=
      Nat.mul_le_mul_right bss.kvPersistBytes hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · right
    have hmul : ((2 * l2 + if v2 then 1 else 0) + 1) * bss.kvPersistBytes ≤
        (2 * l1 + if v1 then 1 else 0) * bss.kvPersistBytes :=
      Nat.mul_le_mul_right bss.kvPersistBytes hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem LlmBssBounds.kvLayerSurface_in_slot {spec numProgs bss} (B : LlmBssBounds spec numProgs bss)
    (s l : Nat) (hl : l < spec.numLayers) (isV : Bool) :
    let idx := 2 * l + if isV then 1 else 0
    bss.kvBaseOff + s * bss.kvSlotStride + idx * bss.kvPersistBytes + bss.kvPersistBytes ≤
      bss.kvBaseOff + s * bss.kvSlotStride + bss.kvSlotStride := by
  dsimp only
  have hidxLt : (2 * l + if isV then 1 else 0) + 1 ≤ spec.numLayers * 2 := by
    cases isV <;> simp <;> omega
  have hmul := Nat.mul_le_mul_right bss.kvPersistBytes hidxLt
  rw [Nat.add_mul, Nat.one_mul, ← B.kvSlotStride_eq] at hmul
  omega


end Vane.Proofs.Elf.LlmLayout
