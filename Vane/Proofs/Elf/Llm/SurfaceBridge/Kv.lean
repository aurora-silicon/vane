module

import Vane.Proofs.Elf.Llm.SurfaceBridge.Pack
import Vane.Proofs.Elf.Llm.SurfaceBridge.Base
public import Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Surface Bridge: KV-Cache Memory (`Vane.Proofs.Elf.LlmSurfaceBridgeKv`)

Bridges from the postconditions of `LlmHostOps` (`fn_write_kv_*`,
`fn_copy_kv_to_prefill`) to the pure functional spec
(`writeKVDecodeSlot`, `writeKVPrefillBlock`, `copyKVCacheToPrefill`).
-/

namespace Vane.Proofs.Elf.LlmSurfaceBridge

open Arm64
open Vane.Pe
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge


-- ============================================================================
-- 5. KV Cache Memory ↔ `writeKVDecodeSlot` / `writeKVPrefillBlock` / `copyKVCacheToPrefill`
-- ============================================================================

private theorem read16_eq_read16_of_read8 {m1 m2 : Arm64.Memory} {a1 a2 : BitVec 64}
    (h : ∀ k < 2, m1.read8 (a1 + BitVec.ofNat 64 k) = m2.read8 (a2 + BitVec.ofNat 64 k)) :
    m1.read16 a1 = m2.read16 a2 := by
  unfold Mem.read16
  rw [h 0 (by omega), h 1 (by omega)]

/-- Extract `elem d sf ch r col` from `m.readBytes base (llmSurfSpan d.c d.h d.w) = surfaceToBytes sf`
    for `SurfaceHasDims d sf`. -/
theorem read16_eq_elem_of_readBytes {m : Arm64.Memory} {base : BitVec 64}
    {d : TensorDims} {sf : Machine.Surface UInt16}
    (hDims : SurfaceHasDims d sf)
    (hMem : m.readBytes base (llmSurfSpan d.c d.h d.w) = surfaceToBytes sf)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    m.read16 (base + BitVec.ofNat 64 (ch.val * llmSurfPlane d.h d.w + r.val * llmSurfRow d.w + 2 * col.val)) =
      ((elem d sf ch r col).getD 0).toBitVec := by
  have hMod := llmSurfSpan_mod64 d.c d.h d.w
  have hSz := surfaceHasDims_size hDims
  have hSpan2 : llmSurfSpan d.c d.h d.w = 2 * sf.size := by omega
  rw [hSpan2, readBytes_eq_surfaceToBytes_iff] at hMem
  have hRowMod := alignUp64_mod (2 * d.w)
  have hRow2 : llmSurfRow d.w = 2 * (llmSurfRow d.w / 2) := by unfold llmSurfRow; omega
  have hPl2 : llmSurfPlane d.h d.w = 2 * (d.h * (llmSurfRow d.w / 2)) := by
    unfold llmSurfPlane; conv => lhs; rw [hRow2]
    rw [← Nat.mul_assoc, Nat.mul_comm d.h 2, Nat.mul_assoc]
  have hCol2 : 2 * col.val < llmSurfRow d.w := by
    have hge : 2 * d.w ≤ llmSurfRow d.w := alignUp64_ge _; omega
  let idx := (ch.val * llmSurfPlane d.h d.w + r.val * llmSurfRow d.w + 2 * col.val) / 2
  have h2idx : 2 * idx = ch.val * llmSurfPlane d.h d.w + r.val * llmSurfRow d.w + 2 * col.val := by
    dsimp only [idx]
    have hA : ch.val * llmSurfPlane d.h d.w = 2 * (ch.val * (d.h * (llmSurfRow d.w / 2))) := by
      rw [hPl2, ← Nat.mul_assoc, Nat.mul_comm ch.val 2, Nat.mul_assoc]
    have hB : r.val * llmSurfRow d.w = 2 * (r.val * (llmSurfRow d.w / 2)) := by
      conv => lhs; rw [hRow2]
      rw [← Nat.mul_assoc, Nat.mul_comm r.val 2, Nat.mul_assoc]
    have hSum2 : ch.val * llmSurfPlane d.h d.w + r.val * llmSurfRow d.w + 2 * col.val =
        2 * (ch.val * (d.h * (llmSurfRow d.w / 2)) + r.val * (llmSurfRow d.w / 2) + col.val) := by
      omega
    rw [hSum2, Nat.mul_div_cancel_left _ (by omega)]
  have hIdxLt : idx < sf.size := by
    rw [hSz]
    have h1 : r.val * llmSurfRow d.w + 2 * col.val < llmSurfPlane d.h d.w := by
      have hmul : (r.val + 1) * llmSurfRow d.w ≤ d.h * llmSurfRow d.w := Nat.mul_le_mul_right _ r.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; unfold llmSurfPlane; omega
    have h2 : ch.val * llmSurfPlane d.h d.w + (r.val * llmSurfRow d.w + 2 * col.val) < llmSurfSpan d.c d.h d.w := by
      have hmul : (ch.val + 1) * llmSurfPlane d.h d.w ≤ d.c * llmSurfPlane d.h d.w := Nat.mul_le_mul_right _ ch.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; unfold llmSurfSpan; omega
    omega
  rw [← h2idx, hMem idx hIdxLt]
  congr 1; unfold elem
  have hOffEq : surfOffset d ch r col / 2 = idx := rfl
  rw [hOffEq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hIdxLt, Option.getD_some]

theorem read8_pad_zero_of_readBytes {m : Arm64.Memory} {base : BitVec 64}
    {d : TensorDims} {sf : Machine.Surface UInt16}
    (hDims : SurfaceHasDims d sf)
    (hMem : m.readBytes base (llmSurfSpan d.c d.h d.w) = surfaceToBytes sf)
    (ch : Nat) (hch : ch < d.c) (r : Nat) (hr : r < d.h)
    (b : Nat) (hb1 : 2 * d.w ≤ b) (hb2 : b < llmSurfRow d.w) :
    m.read8 (base + BitVec.ofNat 64 (ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b)) = 0#8 := by
  rcases hDims with ⟨t, rfl⟩
  have hMod := llmSurfSpan_mod64 d.c d.h d.w
  have hSz := surfaceOf_size_eq d t
  have hRowMod : llmSurfRow d.w % 64 = 0 := alignUp64_mod (2 * d.w)
  have hOffLt : ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b < llmSurfSpan d.c d.h d.w := by
    have h1 : r * llmSurfRow d.w + b < llmSurfPlane d.h d.w := by
      have hmul : (r + 1) * llmSurfRow d.w ≤ d.h * llmSurfRow d.w := Nat.mul_le_mul_right _ hr
      rw [Nat.add_mul, Nat.one_mul] at hmul; unfold llmSurfPlane; omega
    have h2 : ch * llmSurfPlane d.h d.w + (r * llmSurfRow d.w + b) < llmSurfSpan d.c d.h d.w := by
      have hmul : (ch + 1) * llmSurfPlane d.h d.w ≤ d.c * llmSurfPlane d.h d.w := Nat.mul_le_mul_right _ hch
      rw [Nat.add_mul, Nat.one_mul] at hmul; unfold llmSurfSpan; omega
    omega
  have hElem := congrArg (fun l => l[ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b]?) hMem
  rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hOffLt),
      List.getElem?_eq_getElem (by rw [surfaceToBytes_length, hSz]; omega),
      Option.some.injEq, readBytes_getElem _ _ _ _ hOffLt] at hElem
  rw [hElem]
  let idx := (ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b) / 2
  have hIdxLt : idx < (surfaceOf d t).size := by rw [hSz]; omega
  have hCellNone : (surfaceOf d t)[idx]'hIdxLt = none := by
    have hRowPos : 0 < llmSurfRow d.w / 2 := by omega
    have hRow2 : llmSurfRow d.w = 2 * (llmSurfRow d.w / 2) := by omega
    have hPlEq : llmSurfPlane d.h d.w / 2 = d.h * (llmSurfRow d.w / 2) := by
      unfold llmSurfPlane
      have hEq : d.h * llmSurfRow d.w = 2 * (d.h * (llmSurfRow d.w / 2)) := by
        conv => lhs; rw [hRow2]
        rw [← Nat.mul_assoc, Nat.mul_comm d.h 2, Nat.mul_assoc]
      rw [hEq, Nat.mul_div_cancel_left _ (by omega)]
    have hPl2 : llmSurfPlane d.h d.w = 2 * (llmSurfPlane d.h d.w / 2) := by
      rw [hPlEq]; unfold llmSurfPlane; conv => lhs; rw [hRow2]
      rw [← Nat.mul_assoc, Nat.mul_comm d.h 2, Nat.mul_assoc]
    have hIdxEq : idx = ch * (llmSurfPlane d.h d.w / 2) + r * (llmSurfRow d.w / 2) + b / 2 := by
      dsimp only [idx]
      have hA : ch * llmSurfPlane d.h d.w = 2 * (ch * (llmSurfPlane d.h d.w / 2)) := by
        conv => lhs; rw [hPl2]
        rw [← Nat.mul_assoc, Nat.mul_comm ch 2, Nat.mul_assoc]
      have hB : r * llmSurfRow d.w = 2 * (r * (llmSurfRow d.w / 2)) := by
        conv => lhs; rw [hRow2]
        rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
      have hSum : ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b =
          2 * (ch * (llmSurfPlane d.h d.w / 2) + r * (llmSurfRow d.w / 2)) + b := by
        omega
      rw [hSum, Nat.mul_add_div (by omega)]
    have hCol : (idx % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2) = b / 2 := by
      rw [hIdxEq, hPlEq]
      have h1 : (ch * (d.h * (llmSurfRow d.w / 2)) + r * (llmSurfRow d.w / 2) + b / 2) % (d.h * (llmSurfRow d.w / 2)) =
          r * (llmSurfRow d.w / 2) + b / 2 := by
        rw [Nat.add_assoc, Nat.mul_comm ch _, Nat.mul_add_mod, Nat.mod_eq_of_lt]
        have hmul : (r + 1) * (llmSurfRow d.w / 2) ≤ d.h * (llmSurfRow d.w / 2) := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      rw [h1, Nat.mul_comm r _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    unfold surfaceOf at hIdxLt ⊢
    rw [Array.getElem_ofFn]
    have hCol2 : 2 * idx % surfPlane d % surfRow d / 2 = b / 2 := by
      have hSP : surfPlane d = 2 * (llmSurfPlane d.h d.w / 2) := hPl2
      have hSR : surfRow d = 2 * (llmSurfRow d.w / 2) := hRow2
      rw [hSP, Nat.mul_mod_mul_left, hSR, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by omega), hCol]
    dsimp only
    simp only [hCol2, show ¬(b / 2 < d.w) by omega, and_false, ↓reduceDIte]
  by_cases hev : (ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b) % 2 = 0
  · have hEq2 : ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b = 2 * idx := by dsimp only [idx]; omega
    have hStep : (surfaceToBytes (surfaceOf d t))[ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b]'(by rw [surfaceToBytes_length, hSz]; omega) =
        (surfaceToBytes (surfaceOf d t))[2 * idx]'(by rw [surfaceToBytes_length]; omega) := by congr 1
    rw [hStep, surfaceToBytes_getElem_even _ hIdxLt, hCellNone]; rfl
  · have hEq2 : ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b = 2 * idx + 1 := by dsimp only [idx]; omega
    have hStep : (surfaceToBytes (surfaceOf d t))[ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b]'(by rw [surfaceToBytes_length, hSz]; omega) =
        (surfaceToBytes (surfaceOf d t))[2 * idx + 1]'(by rw [surfaceToBytes_length]; omega) := by congr 1
    rw [hStep, surfaceToBytes_getElem_odd _ hIdxLt, hCellNone]; rfl

/-- Single-surface byte-exact bridge for `writeKVDecodeSlot` when `pos < cacheSlots`. -/
theorem writeKVDecodeSlot_mem_eq {m m' : Arm64.Memory} {dstBase srcBase : BitVec 64}
    {cache newKV : Machine.Surface UInt16} {pos numKVHeads cacheSlots headDim : Nat}
    (_hHPos : 0 < numKVHeads) (hCSPos : 0 < cacheSlots) (hDPos : 0 < headDim)
    (hPosLt : pos < cacheSlots)
    (hCacheDims : SurfaceHasDims { c := numKVHeads, h := cacheSlots, w := headDim } cache)
    (hNewDims : SurfaceHasDims { c := numKVHeads, h := 1, w := headDim } newKV)
    (hNewClean : SurfaceClean newKV)
    (hCacheMem : m.readBytes dstBase (llmSurfSpan numKVHeads cacheSlots headDim) = surfaceToBytes cache)
    (hNewMem : m.readBytes srcBase (llmSurfSpan numKVHeads 1 headDim) = surfaceToBytes newKV)
    (hCopied : ∀ h < numKVHeads, ∀ b < llmSurfRow headDim,
      m'.read8 (dstBase + BitVec.ofNat 64 (pos * llmSurfRow headDim + h * llmSurfPlane cacheSlots headDim + b)) =
        m.read8 (srcBase + BitVec.ofNat 64 (h * llmSurfRow headDim + b)))
    (hPres : ∀ h < numKVHeads, ∀ r < cacheSlots, r ≠ pos → ∀ b < llmSurfRow headDim,
      m'.read8 (dstBase + BitVec.ofNat 64 (h * llmSurfPlane cacheSlots headDim + r * llmSurfRow headDim + b)) =
        m.read8 (dstBase + BitVec.ofNat 64 (h * llmSurfPlane cacheSlots headDim + r * llmSurfRow headDim + b))) :
    m'.readBytes dstBase (llmSurfSpan numKVHeads cacheSlots headDim) =
      surfaceToBytes (writeKVDecodeSlot cache newKV pos numKVHeads cacheSlots headDim) := by
  unfold writeKVDecodeSlot
  simp only [show ¬(pos ≥ cacheSlots) by omega, ↓reduceIte]
  refine readBytes_eq_surfaceToBytes_of_coords (d := { c := numKVHeads, h := cacheSlots, w := headDim })
    hCSPos hDPos ?_ ?_
  · intro h r col
    have hhLt : h.val < numKVHeads := h.isLt
    have hrLt : r.val < cacheSlots := r.isLt
    have hcolLt : col.val < headDim := col.isLt
    by_cases hrp : r.val = pos
    · simp only [hrp, beq_self_eq_true, ↓reduceIte]
      have hCan : canonicalizeNegZeroU16 ((elem { c := numKVHeads, h := 1, w := headDim } newKV ⟨h.val, hhLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨col.val, hcolLt⟩).getD 0x0000) =
          (elem { c := numKVHeads, h := 1, w := headDim } newKV ⟨h.val, hhLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨col.val, hcolLt⟩).getD 0x0000 := by
        have hC := surfaceClean_elem_getD (d := { c := numKVHeads, h := 1, w := headDim }) hNewClean ⟨h.val, hhLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨col.val, hcolLt⟩
        exact canonicalizeNegZeroU16_of_clean hC.1 hC.2
      rw [hCan]
      have h16 := read16_eq_elem_of_readBytes hNewDims hNewMem ⟨h.val, hhLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨col.val, hcolLt⟩
      have hPl1 : llmSurfPlane 1 headDim = llmSurfRow headDim := by unfold llmSurfPlane; simp
      simp only [hPl1, Nat.zero_mul, Nat.add_zero] at h16
      rw [← h16]
      refine read16_eq_read16_of_read8 fun k hk => ?_
      have hRowGe : 2 * headDim ≤ llmSurfRow headDim := alignUp64_ge _
      rw [BitVec.add_assoc, bv64_add_ofNat, BitVec.add_assoc, bv64_add_ofNat]
      rw [show h.val * llmSurfPlane cacheSlots headDim + pos * llmSurfRow headDim + 2 * col.val + k =
        pos * llmSurfRow headDim + h.val * llmSurfPlane cacheSlots headDim + (2 * col.val + k) by omega,
        show h.val * llmSurfRow headDim + 2 * col.val + k =
        h.val * llmSurfRow headDim + (2 * col.val + k) by omega]
      exact hCopied h.val hhLt (2 * col.val + k) (by omega)
    · simp only [beq_false_of_ne hrp, Bool.false_eq_true, ↓reduceIte]
      have h16 := read16_eq_elem_of_readBytes hCacheDims hCacheMem h r col
      rw [← h16]
      refine read16_eq_read16_of_read8 fun k hk => ?_
      have hRowGe : 2 * headDim ≤ llmSurfRow headDim := alignUp64_ge _
      rw [BitVec.add_assoc, bv64_add_ofNat, show h.val * llmSurfPlane cacheSlots headDim + r.val * llmSurfRow headDim + 2 * col.val + k =
        h.val * llmSurfPlane cacheSlots headDim + r.val * llmSurfRow headDim + (2 * col.val + k) by omega]
      exact hPres h.val hhLt r.val hrLt hrp (2 * col.val + k) (by omega)
  · intro h hh r hr b hb1 hb2
    by_cases hrp : r = pos
    · subst hrp
      rw [show h * llmSurfPlane cacheSlots headDim + r * llmSurfRow headDim + b =
        r * llmSurfRow headDim + h * llmSurfPlane cacheSlots headDim + b by omega,
        hCopied h hh b hb2]
      have h0 := read8_pad_zero_of_readBytes hNewDims hNewMem h hh 0 Nat.zero_lt_one b hb1 hb2
      have hPl1 : llmSurfPlane 1 headDim = llmSurfRow headDim := by unfold llmSurfPlane; simp
      simpa [hPl1] using h0
    · rw [hPres h hh r hr hrp b hb2]
      exact read8_pad_zero_of_readBytes hCacheDims hCacheMem h hh r hr b hb1 hb2

/-- Single-surface byte-exact bridge for `writeKVPrefillBlock`. -/
theorem writeKVPrefillBlock_mem_eq {m m' : Arm64.Memory} {dstBase srcBase : BitVec 64}
    {cache newKV : Machine.Surface UInt16} {p0 prefillLen numKVHeads cacheSlots headDim : Nat}
    (_hHPos : 0 < numKVHeads) (hCSPos : 0 < cacheSlots) (hDPos : 0 < headDim)
    (hPrePos : 0 < prefillLen)
    (hCacheDims : SurfaceHasDims { c := numKVHeads, h := cacheSlots, w := headDim } cache)
    (hNewDims : SurfaceHasDims { c := numKVHeads, h := prefillLen, w := headDim } newKV)
    (hNewClean : SurfaceClean newKV)
    (hCacheMem : m.readBytes dstBase (llmSurfSpan numKVHeads cacheSlots headDim) = surfaceToBytes cache)
    (hNewMem : m.readBytes srcBase (llmSurfSpan numKVHeads prefillLen headDim) = surfaceToBytes newKV)
    (hCopied : ∀ h < numKVHeads, ∀ r < min prefillLen (cacheSlots - p0), ∀ b < llmSurfRow headDim,
      m'.read8 (dstBase + BitVec.ofNat 64 (p0 * llmSurfRow headDim + h * llmSurfPlane cacheSlots headDim + (r * llmSurfRow headDim + b))) =
        m.read8 (srcBase + BitVec.ofNat 64 (h * llmSurfPlane prefillLen headDim + (r * llmSurfRow headDim + b))))
    (hPres : ∀ h < numKVHeads, ∀ r < cacheSlots, (r < p0 ∨ p0 + prefillLen ≤ r) → ∀ b < llmSurfRow headDim,
      m'.read8 (dstBase + BitVec.ofNat 64 (h * llmSurfPlane cacheSlots headDim + r * llmSurfRow headDim + b)) =
        m.read8 (dstBase + BitVec.ofNat 64 (h * llmSurfPlane cacheSlots headDim + r * llmSurfRow headDim + b))) :
    m'.readBytes dstBase (llmSurfSpan numKVHeads cacheSlots headDim) =
      surfaceToBytes (writeKVPrefillBlock cache newKV p0 prefillLen numKVHeads cacheSlots headDim) := by
  unfold writeKVPrefillBlock
  by_cases hpGe : p0 ≥ cacheSlots
  · simp only [hpGe, ↓reduceIte]
    rw [← hCacheMem]
    apply readBytes_eq_of_read8_gen; intro k hk
    have hRowPos : 0 < llmSurfRow headDim := by
      have hge := alignUp64_ge (2 * headDim); change 2 * headDim ≤ llmSurfRow headDim at hge; omega
    have hPlPos : 0 < llmSurfPlane cacheSlots headDim := by unfold llmSurfPlane; exact Nat.mul_pos hCSPos hRowPos
    let h := k / llmSurfPlane cacheSlots headDim
    let rem := k % llmSurfPlane cacheSlots headDim
    let r := rem / llmSurfRow headDim
    let b := rem % llmSurfRow headDim
    have hh : h < numKVHeads := by
      unfold llmSurfSpan at hk
      exact (Nat.div_lt_iff_lt_mul hPlPos).mpr hk
    have hr : r < cacheSlots := by
      have hrem : rem < cacheSlots * llmSurfRow headDim := Nat.mod_lt k hPlPos
      exact (Nat.div_lt_iff_lt_mul hRowPos).mpr hrem
    have hb : b < llmSurfRow headDim := Nat.mod_lt rem hRowPos
    have hkEq : k = h * llmSurfPlane cacheSlots headDim + r * llmSurfRow headDim + b := by
      have h1 := Nat.div_add_mod k (llmSurfPlane cacheSlots headDim)
      have h2 := Nat.div_add_mod rem (llmSurfRow headDim)
      rw [Nat.mul_comm (llmSurfPlane cacheSlots headDim)] at h1
      rw [Nat.mul_comm (llmSurfRow headDim)] at h2
      dsimp only [h, rem, r, b] at *; omega
    rw [hkEq]; exact hPres h hh r hr (Or.inl (by omega)) b hb
  · simp only [hpGe, ↓reduceIte]
    refine readBytes_eq_surfaceToBytes_of_coords (d := { c := numKVHeads, h := cacheSlots, w := headDim })
      hCSPos hDPos ?_ ?_
    · intro h r col
      have hhLt : h.val < numKVHeads := h.isLt
      have hrLt : r.val < cacheSlots := r.isLt
      have hcolLt : col.val < headDim := col.isLt
      by_cases hIn : p0 ≤ r.val ∧ r.val - p0 < prefillLen
      · simp only [hIn.1, hIn.2, ↓reduceIte, ↓reduceDIte]
        have hCan : canonicalizeNegZeroU16 ((elem { c := numKVHeads, h := prefillLen, w := headDim } newKV ⟨h.val, hhLt⟩ ⟨r.val - p0, hIn.2⟩ ⟨col.val, hcolLt⟩).getD 0x0000) =
            (elem { c := numKVHeads, h := prefillLen, w := headDim } newKV ⟨h.val, hhLt⟩ ⟨r.val - p0, hIn.2⟩ ⟨col.val, hcolLt⟩).getD 0x0000 := by
          have hC := surfaceClean_elem_getD (d := { c := numKVHeads, h := prefillLen, w := headDim }) hNewClean ⟨h.val, hhLt⟩ ⟨r.val - p0, hIn.2⟩ ⟨col.val, hcolLt⟩
          exact canonicalizeNegZeroU16_of_clean hC.1 hC.2
        rw [hCan]
        have h16 := read16_eq_elem_of_readBytes hNewDims hNewMem ⟨h.val, hhLt⟩ ⟨r.val - p0, hIn.2⟩ ⟨col.val, hcolLt⟩
        rw [← h16]
        refine read16_eq_read16_of_read8 fun k hk => ?_
        have hRowGe : 2 * headDim ≤ llmSurfRow headDim := alignUp64_ge _
        rw [BitVec.add_assoc, bv64_add_ofNat, BitVec.add_assoc, bv64_add_ofNat]
        have hRowSum : p0 * llmSurfRow headDim + (r.val - p0) * llmSurfRow headDim = r.val * llmSurfRow headDim := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hIn.1]
        rw [show h.val * llmSurfPlane cacheSlots headDim + r.val * llmSurfRow headDim + 2 * col.val + k =
          p0 * llmSurfRow headDim + h.val * llmSurfPlane cacheSlots headDim + ((r.val - p0) * llmSurfRow headDim + (2 * col.val + k)) by omega,
          show h.val * llmSurfPlane prefillLen headDim + (r.val - p0) * llmSurfRow headDim + 2 * col.val + k =
          h.val * llmSurfPlane prefillLen headDim + ((r.val - p0) * llmSurfRow headDim + (2 * col.val + k)) by omega]
        exact hCopied h.val hhLt (r.val - p0) (by omega) (2 * col.val + k) (by omega)
      · have hOut : r.val < p0 ∨ p0 + prefillLen ≤ r.val := by omega
        have h16 := read16_eq_elem_of_readBytes hCacheDims hCacheMem h r col
        have hEqR : (if p0 ≤ r.val then if hLt : r.val - p0 < prefillLen then
            canonicalizeNegZeroU16 ((elem { c := numKVHeads, h := prefillLen, w := headDim } newKV ⟨h.val, hhLt⟩ ⟨r.val - p0, hLt⟩ ⟨col.val, hcolLt⟩).getD 0x0000)
            else (elem { c := numKVHeads, h := cacheSlots, w := headDim } cache h r col).getD 0x0000
          else (elem { c := numKVHeads, h := cacheSlots, w := headDim } cache h r col).getD 0x0000) =
            (elem { c := numKVHeads, h := cacheSlots, w := headDim } cache h r col).getD 0x0000 := by
          rcases hOut with h1 | h2
          · simp [show ¬(p0 ≤ r.val) by omega]
          · simp [show ¬(r.val - p0 < prefillLen) by omega]
        rw [hEqR, ← h16]
        refine read16_eq_read16_of_read8 fun k hk => ?_
        have hRowGe : 2 * headDim ≤ llmSurfRow headDim := alignUp64_ge _
        rw [BitVec.add_assoc, bv64_add_ofNat, show h.val * llmSurfPlane cacheSlots headDim + r.val * llmSurfRow headDim + 2 * col.val + k =
          h.val * llmSurfPlane cacheSlots headDim + r.val * llmSurfRow headDim + (2 * col.val + k) by omega]
        exact hPres h.val hhLt r.val hrLt hOut (2 * col.val + k) (by omega)
    · intro h hh r hr b hb1 hb2
      dsimp only at hh hr hb1 hb2
      by_cases hIn : p0 ≤ r ∧ r - p0 < prefillLen
      · have hRowSum : p0 * llmSurfRow headDim + (r - p0) * llmSurfRow headDim = r * llmSurfRow headDim := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hIn.1]
        rw [show h * llmSurfPlane cacheSlots headDim + r * llmSurfRow headDim + b =
          p0 * llmSurfRow headDim + h * llmSurfPlane cacheSlots headDim + ((r - p0) * llmSurfRow headDim + b) by omega,
          hCopied h hh (r - p0) (by omega) b hb2]
        rw [show h * llmSurfPlane prefillLen headDim + ((r - p0) * llmSurfRow headDim + b) =
          h * llmSurfPlane prefillLen headDim + (r - p0) * llmSurfRow headDim + b by omega]
        exact read8_pad_zero_of_readBytes hNewDims hNewMem h hh (r - p0) hIn.2 b hb1 hb2
      · rw [hPres h hh r hr (by omega) b hb2]
        exact read8_pad_zero_of_readBytes hCacheDims hCacheMem h hh r hr b hb1 hb2

/-- Single-surface byte-exact bridge for `copyKVCacheToPrefill`. -/
theorem copyKVCacheToPrefill_mem_eq {m m' : Arm64.Memory} {dstBase srcBase : BitVec 64}
    {persistCache : Machine.Surface UInt16} {p0 numKVHeads persistSlots prefillSlots headDim : Nat}
    (_hHPos : 0 < numKVHeads) (hPrPos : 0 < prefillSlots) (hDPos : 0 < headDim)
    (_hP0Le : p0 ≤ prefillSlots)
    (hPersDims : SurfaceHasDims { c := numKVHeads, h := persistSlots, w := headDim } persistCache)
    (hPersMem : m.readBytes srcBase (llmSurfSpan numKVHeads persistSlots headDim) = surfaceToBytes persistCache)
    (hCopied : ∀ h < numKVHeads, ∀ r < min p0 persistSlots, ∀ b < llmSurfRow headDim,
      m'.read8 (dstBase + BitVec.ofNat 64 (h * llmSurfPlane prefillSlots headDim + (r * llmSurfRow headDim + b))) =
        m.read8 (srcBase + BitVec.ofNat 64 (h * llmSurfPlane persistSlots headDim + (r * llmSurfRow headDim + b))))
    (hZero : ∀ h < numKVHeads, ∀ r, min p0 persistSlots ≤ r → r < prefillSlots → ∀ b < llmSurfRow headDim,
      m'.read8 (dstBase + BitVec.ofNat 64 (h * llmSurfPlane prefillSlots headDim + r * llmSurfRow headDim + b)) = 0#8) :
    m'.readBytes dstBase (llmSurfSpan numKVHeads prefillSlots headDim) =
      surfaceToBytes (copyKVCacheToPrefill persistCache p0 numKVHeads persistSlots prefillSlots headDim) := by
  unfold copyKVCacheToPrefill
  refine readBytes_eq_surfaceToBytes_of_coords (d := { c := numKVHeads, h := prefillSlots, w := headDim })
    hPrPos hDPos ?_ ?_
  · intro h r col
    have hhLt : h.val < numKVHeads := h.isLt
    have hrLt : r.val < prefillSlots := r.isLt
    have hcolLt : col.val < headDim := col.isLt
    by_cases hc : r.val < p0 ∧ r.val < persistSlots
    · simp only [hc.1, hc.2, and_self, ↓reduceDIte]
      have h16 := read16_eq_elem_of_readBytes hPersDims hPersMem ⟨h.val, hhLt⟩ ⟨r.val, hc.2⟩ ⟨col.val, hcolLt⟩
      rw [← h16]
      refine read16_eq_read16_of_read8 fun k hk => ?_
      have hRowGe : 2 * headDim ≤ llmSurfRow headDim := alignUp64_ge _
      rw [BitVec.add_assoc, bv64_add_ofNat, BitVec.add_assoc, bv64_add_ofNat]
      rw [show h.val * llmSurfPlane prefillSlots headDim + r.val * llmSurfRow headDim + 2 * col.val + k =
        h.val * llmSurfPlane prefillSlots headDim + (r.val * llmSurfRow headDim + (2 * col.val + k)) by omega,
        show h.val * llmSurfPlane persistSlots headDim + r.val * llmSurfRow headDim + 2 * col.val + k =
        h.val * llmSurfPlane persistSlots headDim + (r.val * llmSurfRow headDim + (2 * col.val + k)) by omega]
      exact hCopied h.val hhLt r.val (by omega) (2 * col.val + k) (by omega)
    · simp only [hc, ↓reduceDIte]
      have hRowGe : 2 * headDim ≤ llmSurfRow headDim := alignUp64_ge _
      have hb0 := hZero h.val hhLt r.val (by omega) hrLt (2 * col.val) (by omega)
      have hb1 := hZero h.val hhLt r.val (by omega) hrLt (2 * col.val + 1) (by omega)
      have hA1 : dstBase + BitVec.ofNat 64 (h.val * llmSurfPlane prefillSlots headDim + r.val * llmSurfRow headDim + 2 * col.val) + 1#64 =
          dstBase + BitVec.ofNat 64 (h.val * llmSurfPlane prefillSlots headDim + r.val * llmSurfRow headDim + (2 * col.val + 1)) := by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, Nat.add_assoc]
      unfold Mem.read16; rw [BitVec.add_zero, hA1, hb0, hb1]; rfl
  · intro h hh r hr b hb1 hb2
    by_cases hc : r < p0 ∧ r < persistSlots
    · rw [show h * llmSurfPlane prefillSlots headDim + r * llmSurfRow headDim + b =
        h * llmSurfPlane prefillSlots headDim + (r * llmSurfRow headDim + b) by omega,
        hCopied h hh r (by omega) b hb2]
      rw [show h * llmSurfPlane persistSlots headDim + (r * llmSurfRow headDim + b) =
        h * llmSurfPlane persistSlots headDim + r * llmSurfRow headDim + b by omega]
      exact read8_pad_zero_of_readBytes hPersDims hPersMem h hh r hc.2 b hb1 hb2
    · exact hZero h hh r (by omega) hr b hb2


end Vane.Proofs.Elf.LlmSurfaceBridge
