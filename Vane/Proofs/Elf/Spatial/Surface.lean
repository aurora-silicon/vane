module

public import Vane.Proofs.Elf.Core.Padding
public import Vane.Proofs.E2E.Surface
import all Vane.Proofs.Elf.Core.Padding
import all Vane.Proofs.E2E.Surface
import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Llm.LeafLoops.Mem

public section

/-!
# Spatial Tile Surface Byte Bridge (`Vane.Proofs.Elf.SpatialServerSurface`)

Pure mathematical bridge between byte-level `Arm64.Memory` operations (`fn_memzero8` +
`fn_rect_copy_u16`) and the frozen 2D spatial tiling semantics in `Vane.Spec.FrozenVerifyTile`:
1. `surfaceToBytes_getElem`: exact byte readout of `surfaceToBytes s` at any byte index `j`.
2. `spatial_extract_tile_bytes`: proves `fn_memzero8(tileInBuf)` + `fn_rect_copy_u16` yields
   `m'.readBytes tileInBuf (surfSpan tileInD) = surfaceToBytes (extractTileInputSurface ...)`.
3. `cPrefix` / `packedOutOffset_eq_cPrefix_mul_plane`: proves contiguous multi-output packing
   matches channel-stacked flat `(totalOutC, H, W)` plane layout.
4. `MemRefinesSpatialOutputs`: invariant across `runTiledConcurrentStep` tiles:
   - `memRefinesSpatialOutputs_init` (after `fn_memzero8 outBase`),
   - `memRefinesSpatialOutputs_step` (after `fn_rect_copy_u16` stitch from `tileOutBuf`),
   - `memRefinesSpatialOutputs_eq_surfacesToBytes` (exact bit-for-bit equality once all active
     coordinates are populated with canonical 64 B row-stride zero padding).
-/

namespace Vane.Proofs.Elf.SpatialServerSurface

open Arm64
open Vane.Hwx
open Vane.Pe
open Vane.Backend.SpatialTile
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.ProofHelpers
open Vane.Proofs.E2E
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.LlmLeafLoops

-- ============================================================================
-- 1. `u16ByteLE` & Exact Byte-Level Readout of `surfaceToBytes` / `decodeBytesToSurface`
-- ============================================================================

/-- Low (`lo = 0`) or high (`lo ≠ 0`) little-endian byte of a `UInt16`. -/
def u16ByteLE (u : UInt16) (lo : Nat) : BitVec 8 :=
  if lo % 2 == 0 then BitVec.ofNat 8 u.toUInt8.toNat
  else BitVec.ofNat 8 (u >>> 8).toUInt8.toNat

theorem u16ByteLE_zero (lo : Nat) : u16ByteLE 0x0000 lo = 0#8 := by
  unfold u16ByteLE; split <;> decide

theorem surfaceToBytes_getElem (s : Machine.Surface UInt16) (j : Nat)
    (hj : j < (surfaceToBytes s).length) :
    (surfaceToBytes s)[j]'hj = u16ByteLE ((s[j / 2]'(by rw [surfaceToBytes_length] at hj; omega)).getD 0x0000) j := by
  have hj2 : j < 2 * s.size := by rw [surfaceToBytes_length] at hj; exact hj
  unfold surfaceToBytes byteArrayToBytes bytesOfSurface at hj ⊢
  unfold u16ByteLE
  dsimp only [] at hj ⊢
  rw [List.getElem_map, Array.getElem_toList, Array.getElem_ofFn]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  cases h : s[j / 2]'(by omega) with
  | none =>
    simp only [Option.getD_none]
    split <;> decide
  | some u =>
    simp only [Option.getD_some]
    split <;> rfl

theorem decodeBytesToSurface_getElem_bytes {bs : List (BitVec 8)} (heven : bs.length % 2 = 0)
    (j : Nat) (hj : j < bs.length) :
    u16ByteLE ((decodeBytesToSurface (bytesToByteArray bs)).getD (j / 2) none |>.getD 0x0000) j = bs[j]'hj := by
  have hsz : (bytesToByteArray bs).size = bs.length := bytesToByteArray_size bs
  have hdiv : j / 2 < (decodeBytesToSurface (bytesToByteArray bs)).size := by
    simp [decodeBytesToSurface, hsz]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hdiv, Option.getD_some]
  simp only [decodeBytesToSurface, Array.getElem_ofFn, Option.getD_some]
  have hget : ∀ k (hk : k < bs.length),
      (bytesToByteArray bs)[k]'(by rw [bytesToByteArray_size]; exact hk) = (bs[k]'hk).toNat.toUInt8 := by
    intro k hk
    change ((bs.map (fun b => b.toNat.toUInt8)).toArray)[k]'(by simp [hk]) = _
    simp
  have h2lt : 2 * (j / 2) < bs.length := by omega
  have h2p1lt : 2 * (j / 2) + 1 < bs.length := by omega
  rw [hget (2 * (j / 2)) h2lt, hget (2 * (j / 2) + 1) h2p1lt]
  let b0 := bs[2 * (j / 2)]'h2lt
  let b1 := bs[2 * (j / 2) + 1]'h2p1lt
  have hlo : (b0.toNat.toUInt8.toUInt16 ||| (b1.toNat.toUInt8.toUInt16 <<< 8)).toUInt8.toNat = b0.toNat := by
    have hb1 : b1.toNat < 256 := b1.isLt
    simp [UInt16.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b1.toNat < 65536),
      Nat.mod_eq_of_lt (by omega : b1.toNat * 256 < 65536)]
  have hhi : ((b0.toNat.toUInt8.toUInt16 ||| (b1.toNat.toUInt8.toUInt16 <<< 8)) >>> 8).toUInt8.toNat = b1.toNat := by
    have hb0 : b0.toNat < 256 := b0.isLt; have hb1 : b1.toNat < 256 := b1.isLt
    have hEq : ((b0.toNat.toUInt8.toUInt16 ||| (b1.toNat.toUInt8.toUInt16 <<< 8)) >>> 8).toUInt8.toNat =
        ((b0.toNat ||| b1.toNat * 256) >>> 8) % 2 ^ 8 := by
      simp [UInt16.toNat_shiftRight, UInt16.toNat_or, UInt16.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : b0.toNat < 65536),
        Nat.mod_eq_of_lt (by omega : b1.toNat < 65536),
        Nat.mod_eq_of_lt (by omega : b1.toNat * 256 < 65536)]
    rw [hEq]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 8
    · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or]
      have hb0z : b0.toNat.testBit (8 + k) = false := Nat.testBit_lt_two_pow (by
        have : (256 : Nat) ≤ 2 ^ (8 + k) := by
          have h1 : (256 : Nat) = 2 ^ 8 := by decide
          rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      have hmul : (b1.toNat * 256).testBit (8 + k) = b1.toNat.testBit k := by
        rw [← Nat.shiftLeft_eq b1.toNat 8, Nat.testBit_shiftLeft]; simp [show 8 ≤ 8 + k by omega]
      rw [hb0z, hmul, Bool.false_or]
    · simp only [Nat.testBit_mod_two_pow, hk, decide_false, Bool.false_and]
      have h256 : (256 : Nat) ≤ 2 ^ k := by
        rw [show (256 : Nat) = 2 ^ 8 by decide]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.testBit_lt_two_pow (by omega : b1.toNat < 2 ^ k)).symm
  change u16ByteLE (b0.toNat.toUInt8.toUInt16 ||| (b1.toNat.toUInt8.toUInt16 <<< 8)) j = bs[j]'hj
  unfold u16ByteLE
  by_cases hmod : j % 2 = 0
  · simp only [hmod, beq_self_eq_true, ↓reduceIte]
    rw [hlo]
    have hjEq : 2 * (j / 2) = j := by omega
    apply BitVec.eq_of_toNat_eq; simp [b0, hjEq]
  · have hmod1 : j % 2 = 1 := by omega
    simp only [hmod1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hhi]
    have hjEq : 2 * (j / 2) + 1 = j := by omega
    apply BitVec.eq_of_toNat_eq; simp [b1, hjEq]

-- ============================================================================
-- 2. Surface Stride Arithmetic & Exact Tile Input Extraction Theorem
-- ============================================================================

theorem surfRow_ge_two_w (d : TensorDims) : 2 * d.w ≤ surfRow d := by
  unfold surfRow Vane.Binary.alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem surfSpan_even (d : TensorDims) : surfSpan d % 2 = 0 := by
  unfold surfSpan; rw [Nat.mul_mod, surfPlane_even]; simp

theorem surfRow_pos_of_w_pos {d : TensorDims} (hw : 0 < d.w) : 0 < surfRow d := by
  have := surfRow_ge_two_w d; omega

theorem surfPlane_pos_of_pos {d : TensorDims} (hh : 0 < d.h) (hw : 0 < d.w) : 0 < surfPlane d := by
  unfold surfPlane; exact Nat.mul_pos hh (surfRow_pos_of_w_pos hw)

theorem surfSpan_eq_c_mul_plane (d : TensorDims) : surfSpan d = d.c * surfPlane d := rfl

theorem surfPlane_eq_h_mul_row (d : TensorDims) : surfPlane d = d.h * surfRow d := rfl

theorem surfOffset_lt_surfSpan {d : TensorDims} {c r x : Nat}
    (hc : c < d.c) (hr : r < d.h) (hx : x < d.w) :
    surfOffset d c r x + 2 ≤ surfSpan d := by
  unfold surfOffset surfSpan surfPlane
  have hrow := surfRow_ge_two_w d
  have hr1 : (r + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
  have hc1 : (c + 1) * (d.h * surfRow d) ≤ d.c * (d.h * surfRow d) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hr1 hc1
  omega

/-- Unique coordinate decomposition of `c * surfPlane d + r * surfRow d + b` when `r < d.h`, `b < surfRow d`. -/
theorem surf_decomp_unique {d : TensorDims} {c r b : Nat}
    (hr : r < d.h) (hb : b < surfRow d) :
    let off := c * surfPlane d + r * surfRow d + b
    off / surfPlane d = c ∧
    (off % surfPlane d) / surfRow d = r ∧
    (off % surfPlane d) % surfRow d = b := by
  intro off
  have hrowPos : 0 < surfRow d := by omega
  have hplanePos : 0 < surfPlane d := by unfold surfPlane; exact Nat.mul_pos (by omega) hrowPos
  have hremLt : r * surfRow d + b < surfPlane d := by
    unfold surfPlane
    have h1 : (r + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hEq : off = r * surfRow d + b + surfPlane d * c := by
    dsimp only [off]; rw [Nat.mul_comm c (surfPlane d)]; omega
  have hdivP : off / surfPlane d = c := by
    rw [hEq, Nat.add_mul_div_left _ _ hplanePos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
  have hmodP : off % surfPlane d = r * surfRow d + b := by
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hremLt]
  have hEqR : r * surfRow d + b = b + surfRow d * r := by rw [Nat.mul_comm r (surfRow d)]; omega
  have hdivR : (off % surfPlane d) / surfRow d = r := by
    rw [hmodP, hEqR, Nat.add_mul_div_left _ _ hrowPos, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hmodR : (off % surfPlane d) % surfRow d = b := by
    rw [hmodP, hEqR, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  exact ⟨hdivP, hdivR, hmodR⟩

/-- Exact tile extraction theorem: after `fn_memzero8` zeroes `[tileInBuf, tileInBuf + surfSpan tileInD)`
    and `fn_rect_copy_u16` copies `(fullInD.c, validInH, 2 * validInW)` from
    `inBase + inY0 * surfRow fullInD + 2 * inX0` into `tileInBuf`, `tileInBuf` holds the exact
    byte-for-byte encoding `surfaceToBytes (extractTileInputSurface fullInD fullInSurf inY0 inX0 pInH pInW)`. -/
theorem spatial_extract_tile_bytes
    {m0 m1 : Arm64.Memory} {inBase tileInBuf : BitVec 64}
    {fullInD : TensorDims} {inY0 inX0 pInH pInW : Nat}
    {inBytes : List (BitVec 8)}
    (hPInH : 0 < pInH) (hPInW : 0 < pInW)
    (hY0 : inY0 ≤ fullInD.h) (hX0 : inX0 ≤ fullInD.w)
    (hTileSpanLt : surfSpan { c := fullInD.c, h := pInH, w := pInW } < 2 ^ 64)
    (hInBytesLen : inBytes.length = surfSpan fullInD)
    (hInMem : m0.readBytes inBase (surfSpan fullInD) = inBytes)
    (hZeroed : ∀ a,
      (∀ c < fullInD.c, ∀ r < Nat.min pInH (fullInD.h - inY0), ∀ b < 2 * Nat.min pInW (fullInD.w - inX0),
        a ≠ tileInBuf + BitVec.ofNat 64 (c * surfPlane { c := fullInD.c, h := pInH, w := pInW } +
            r * surfRow { c := fullInD.c, h := pInH, w := pInW } + b)) →
      (∃ j < surfSpan { c := fullInD.c, h := pInH, w := pInW }, a = tileInBuf + BitVec.ofNat 64 j) →
      m1.read8 a = 0#8)
    (hCopied : ∀ c < fullInD.c, ∀ r < Nat.min pInH (fullInD.h - inY0), ∀ b < 2 * Nat.min pInW (fullInD.w - inX0),
      m1.read8 (tileInBuf + BitVec.ofNat 64 (c * surfPlane { c := fullInD.c, h := pInH, w := pInW } +
          r * surfRow { c := fullInD.c, h := pInH, w := pInW } + b)) =
      m0.read8 (inBase + BitVec.ofNat 64 (inY0 * surfRow fullInD + 2 * inX0) +
          BitVec.ofNat 64 (c * surfPlane fullInD + r * surfRow fullInD + b))) :
    let tileInD : TensorDims := { c := fullInD.c, h := pInH, w := pInW }
    let fullInSurf := decodeBytesToSurface (bytesToByteArray inBytes)
    m1.readBytes tileInBuf (surfSpan tileInD) =
      surfaceToBytes (extractTileInputSurface fullInD fullInSurf inY0 inX0 pInH pInW) := by
  intro tileInD fullInSurf
  have hSpanEv : surfSpan tileInD % 2 = 0 := surfSpan_even tileInD
  have hFullSpanEv : surfSpan fullInD % 2 = 0 := surfSpan_even fullInD
  have hSurfLen : (extractTileInputSurface fullInD fullInSurf inY0 inX0 pInH pInW).size = surfSpan tileInD / 2 := by
    dsimp only [tileInD]; simp [extractTileInputSurface, surfaceOf]
  have hRhsLen : (surfaceToBytes (extractTileInputSurface fullInD fullInSurf inY0 inX0 pInH pInW)).length = surfSpan tileInD := by
    rw [surfaceToBytes_length, hSurfLen]; dsimp only [tileInD] at hSpanEv ⊢; omega
  apply List.ext_getElem (by rw [readBytes_len, hRhsLen])
  intro j hj1 hj2
  have hj : j < surfSpan tileInD := by rw [readBytes_len] at hj1; exact hj1
  rw [readBytes_getElem m1 tileInBuf (surfSpan tileInD) j hj, surfaceToBytes_getElem]
  have hPlanePos : 0 < surfPlane tileInD := surfPlane_pos_of_pos hPInH hPInW
  have hRowPos : 0 < surfRow tileInD := surfRow_pos_of_w_pos hPInW
  have hRowGe : 2 * pInW ≤ surfRow tileInD := surfRow_ge_two_w tileInD
  have hRowEv : surfRow tileInD % 2 = 0 := surfRow_even tileInD
  have hPlaneEv : surfPlane tileInD % 2 = 0 := surfPlane_even tileInD
  let i := j / 2
  have h2i : 2 * i = j - j % 2 := by omega
  have h2i_divP : (2 * i) / surfPlane tileInD = j / surfPlane tileInD := by
    have h1 := Nat.div_add_mod j (surfPlane tileInD)
    have h2 : (surfPlane tileInD * (j / surfPlane tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
    have h3 : (j % surfPlane tileInD) % 2 = j % 2 := by omega
    have h4 : 2 * i = j % surfPlane tileInD - j % 2 + surfPlane tileInD * (j / surfPlane tileInD) := by omega
    rw [h4, Nat.add_mul_div_left _ _ hPlanePos, Nat.div_eq_of_lt (by have := Nat.mod_lt j hPlanePos; omega), Nat.zero_add]
  have h2i_modP : (2 * i) % surfPlane tileInD = j % surfPlane tileInD - j % 2 := by
    have h1 := Nat.div_add_mod j (surfPlane tileInD)
    have h2 : (surfPlane tileInD * (j / surfPlane tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
    have h3 : (j % surfPlane tileInD) % 2 = j % 2 := by omega
    have h4 : 2 * i = j % surfPlane tileInD - j % 2 + surfPlane tileInD * (j / surfPlane tileInD) := by omega
    rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt j hPlanePos; omega)]
  have h2i_divR : ((2 * i) % surfPlane tileInD) / surfRow tileInD = (j % surfPlane tileInD) / surfRow tileInD := by
    rw [h2i_modP]
    have h1 := Nat.div_add_mod (j % surfPlane tileInD) (surfRow tileInD)
    have h2 : (surfRow tileInD * ((j % surfPlane tileInD) / surfRow tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
    have h3 : (j % surfPlane tileInD) % 2 = j % 2 := by
      have hm := Nat.div_add_mod j (surfPlane tileInD)
      have hp2 : (surfPlane tileInD * (j / surfPlane tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
      omega
    have h4 : ((j % surfPlane tileInD) % surfRow tileInD) % 2 = j % 2 := by omega
    have h5 : j % surfPlane tileInD - j % 2 =
        (j % surfPlane tileInD) % surfRow tileInD - j % 2 + surfRow tileInD * ((j % surfPlane tileInD) / surfRow tileInD) := by omega
    rw [h5, Nat.add_mul_div_left _ _ hRowPos, Nat.div_eq_of_lt (by have := Nat.mod_lt (j % surfPlane tileInD) hRowPos; omega), Nat.zero_add]
  have h2i_modR : ((2 * i) % surfPlane tileInD) % surfRow tileInD = (j % surfPlane tileInD) % surfRow tileInD - j % 2 := by
    rw [h2i_modP]
    have h1 := Nat.div_add_mod (j % surfPlane tileInD) (surfRow tileInD)
    have h2 : (surfRow tileInD * ((j % surfPlane tileInD) / surfRow tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
    have h3 : (j % surfPlane tileInD) % 2 = j % 2 := by
      have hm := Nat.div_add_mod j (surfPlane tileInD)
      have hp2 : (surfPlane tileInD * (j / surfPlane tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
      omega
    have h4 : ((j % surfPlane tileInD) % surfRow tileInD) % 2 = j % 2 := by omega
    have h5 : j % surfPlane tileInD - j % 2 =
        (j % surfPlane tileInD) % surfRow tileInD - j % 2 + surfRow tileInD * ((j % surfPlane tileInD) / surfRow tileInD) := by omega
    rw [h5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (j % surfPlane tileInD) hRowPos; omega)]
  have h2i_x : ((2 * i) % surfPlane tileInD) % surfRow tileInD / 2 = ((j % surfPlane tileInD) % surfRow tileInD) / 2 := by
    rw [h2i_modR]
    have h1 := Nat.div_add_mod (j % surfPlane tileInD) (surfRow tileInD)
    have h2 : (surfRow tileInD * ((j % surfPlane tileInD) / surfRow tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
    have h3 : (j % surfPlane tileInD) % 2 = j % 2 := by
      have hm := Nat.div_add_mod j (surfPlane tileInD)
      have hp2 : (surfPlane tileInD * (j / surfPlane tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
      omega
    have h4 : ((j % surfPlane tileInD) % surfRow tileInD) % 2 = j % 2 := by omega
    omega
  let ch := j / surfPlane tileInD
  let ty := (j % surfPlane tileInD) / surfRow tileInD
  let xb := (j % surfPlane tileInD) % surfRow tileInD
  let tx := xb / 2
  have hchLt : ch < fullInD.c := by
    have : j < fullInD.c * surfPlane tileInD := hj
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  have htyLt : ty < pInH := by
    have hmod := Nat.mod_lt j hPlanePos
    change j % surfPlane tileInD < pInH * surfRow tileInD at hmod
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmod)
  have hjRecon : j = ch * surfPlane tileInD + ty * surfRow tileInD + xb := by
    have h1 := Nat.div_add_mod j (surfPlane tileInD)
    have h2 := Nat.div_add_mod (j % surfPlane tileInD) (surfRow tileInD)
    dsimp only [ch, ty, xb]
    rw [Nat.mul_comm _ (surfPlane tileInD), Nat.mul_comm _ (surfRow tileInD)]
    omega
  have hxbMod : xb % 2 = j % 2 := by
    have h1 := Nat.div_add_mod j (surfPlane tileInD)
    have h2 := Nat.div_add_mod (j % surfPlane tileInD) (surfRow tileInD)
    have hp2 : (surfPlane tileInD * (j / surfPlane tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
    have hr2 : (surfRow tileInD * ((j % surfPlane tileInD) / surfRow tileInD)) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
    dsimp only [xb]; omega
  have hMinHL : Nat.min pInH (fullInD.h - inY0) ≤ pInH := Nat.min_le_left _ _
  have hMinHR : Nat.min pInH (fullInD.h - inY0) ≤ fullInD.h - inY0 := Nat.min_le_right _ _
  have hMinWL : Nat.min pInW (fullInD.w - inX0) ≤ pInW := Nat.min_le_left _ _
  have hMinWR : Nat.min pInW (fullInD.w - inX0) ≤ fullInD.w - inX0 := Nat.min_le_right _ _
  have hCell : ((extractTileInputSurface fullInD fullInSurf inY0 inX0 pInH pInW)[j / 2]'(by rw [hSurfLen]; dsimp only [tileInD] at hSpanEv hj ⊢; omega)).getD 0x0000 =
      if h1 : ch < fullInD.c ∧ ty < pInH ∧ tx < pInW then
        if h2 : inY0 + ty < fullInD.h ∧ inX0 + tx < fullInD.w then
          (elem fullInD fullInSurf ⟨ch, h1.1⟩ ⟨inY0 + ty, h2.1⟩ ⟨inX0 + tx, h2.2⟩).getD 0x0000
        else 0x0000
      else 0x0000 := by
    unfold extractTileInputSurface surfaceOf
    rw [Array.getElem_ofFn]
    dsimp only [i, ch, ty, xb, tx, tileInD] at h2i_divP h2i_divR h2i_x ⊢
    simp only [h2i_divP, h2i_divR, h2i_x]
    split <;> simp
  rw [hCell]
  by_cases hValid : ty < Nat.min pInH (fullInD.h - inY0) ∧ xb < 2 * Nat.min pInW (fullInD.w - inX0)
  · have hIn1' : ch < fullInD.c ∧ ty < pInH ∧ tx < pInW := by
      dsimp only [tx]; exact ⟨hchLt, htyLt, by omega⟩
    have hIn2 : inY0 + ty < fullInD.h ∧ inX0 + tx < fullInD.w := by
      dsimp only [tx]; exact ⟨by omega, by omega⟩
    simp only [hIn1', hIn2, and_self, ↓reduceDIte]
    have hLhs : m1.read8 (tileInBuf + BitVec.ofNat 64 j) =
        m0.read8 (inBase + BitVec.ofNat 64 (inY0 * surfRow fullInD + 2 * inX0 + (ch * surfPlane fullInD + ty * surfRow fullInD + xb))) := by
      rw [hjRecon, hCopied ch hchLt ty hValid.1 xb hValid.2, bv64_add_ofNat_eq]
    have hOffEq : inY0 * surfRow fullInD + 2 * inX0 + (ch * surfPlane fullInD + ty * surfRow fullInD + xb) =
        surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2 := by
      unfold surfOffset; rw [Nat.add_mul]; dsimp only [tx]; omega
    rw [hLhs, hOffEq]
    have hOffLt : surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2 < surfSpan fullInD := by
      have := surfOffset_lt_surfSpan (d := fullInD) hchLt hIn2.1 hIn2.2; omega
    have hReadIn : m0.read8 (inBase + BitVec.ofNat 64 (surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2)) =
        inBytes[surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2]'(hInBytesLen ▸ hOffLt) := by
      rw [← readBytes_getElem m0 inBase (surfSpan fullInD) _ hOffLt]
      exact List.getElem_of_eq hInMem _
    rw [hReadIn]
    have hOffEv : surfOffset fullInD ch (inY0 + ty) (inX0 + tx) % 2 = 0 := by
      unfold surfOffset
      have h1 : (ch * surfPlane fullInD) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even]; simp
      have h2 : ((inY0 + ty) * surfRow fullInD) % 2 = 0 := by rw [Nat.mul_mod, surfRow_even]; simp
      omega
    have hDec := decodeBytesToSurface_getElem_bytes (bs := inBytes) (hInBytesLen ▸ hFullSpanEv)
      (surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2) (hInBytesLen ▸ hOffLt)
    rw [show (surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2) / 2 =
        surfOffset fullInD ch (inY0 + ty) (inX0 + tx) / 2 by omega] at hDec
    unfold elem
    have hUeq : u16ByteLE ((fullInSurf.getD (surfOffset fullInD ch (inY0 + ty) (inX0 + tx) / 2) none).getD 0x0000) j =
        u16ByteLE ((fullInSurf.getD (surfOffset fullInD ch (inY0 + ty) (inX0 + tx) / 2) none).getD 0x0000)
          (surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2) := by
      unfold u16ByteLE; rw [show (surfOffset fullInD ch (inY0 + ty) (inX0 + tx) + j % 2) % 2 = j % 2 by omega]
    rw [hUeq]; exact hDec.symm
  · have hZero : m1.read8 (tileInBuf + BitVec.ofNat 64 j) = 0#8 := by
      apply hZeroed _ _ ⟨j, hj, rfl⟩
      intro c hc r hr b hb heq
      have hOffLt : c * surfPlane tileInD + r * surfRow tileInD + b < surfSpan tileInD := by
        have h1 : r * surfRow tileInD + b < surfPlane tileInD := by
          unfold surfPlane; dsimp only [tileInD]
          have hRowGe' : 2 * pInW ≤ surfRow { c := fullInD.c, h := pInH, w := pInW } := hRowGe
          have hr1 : (r + 1) * surfRow { c := fullInD.c, h := pInH, w := pInW } ≤ pInH * surfRow { c := fullInD.c, h := pInH, w := pInW } :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hr1; omega
        unfold surfSpan; dsimp only [tileInD]
        have hc1 : (c + 1) * surfPlane { c := fullInD.c, h := pInH, w := pInW } ≤ fullInD.c * surfPlane { c := fullInD.c, h := pInH, w := pInW } :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hc1; dsimp only [tileInD] at h1; omega
      have hEqNat : j = c * surfPlane tileInD + r * surfRow tileInD + b := by
        by_cases hne : j = c * surfPlane tileInD + r * surfRow tileInD + b
        · exact hne
        · exact absurd heq (bv64_add_ne_of_lt (by dsimp only [tileInD] at hj hTileSpanLt; omega)
            (by dsimp only [tileInD] at hOffLt hTileSpanLt; omega) hne)
      have hDec := surf_decomp_unique (d := tileInD) (c := c) (r := r) (b := b)
        (by dsimp only [tileInD]; omega)
        (by have hRowGe' : 2 * pInW ≤ surfRow tileInD := hRowGe; dsimp only [tileInD] at hRowGe' ⊢; omega)
      rw [← hEqNat] at hDec
      exact hValid ⟨by dsimp only [ty]; rw [hDec.2.1]; exact hr, by dsimp only [xb]; rw [hDec.2.2]; exact hb⟩
    rw [hZero]
    by_cases hIn1 : ch < fullInD.c ∧ ty < pInH ∧ tx < pInW
    · have hNotIn2 : ¬ (inY0 + ty < fullInD.h ∧ inX0 + tx < fullInD.w) := by
        intro h2
        have hMinH : ty < Nat.min pInH (fullInD.h - inY0) := Nat.lt_min.mpr ⟨hIn1.2.1, by omega⟩
        have hMinW : xb < 2 * Nat.min pInW (fullInD.w - inX0) := by
          have hW : tx < Nat.min pInW (fullInD.w - inX0) := Nat.lt_min.mpr ⟨hIn1.2.2, by omega⟩
          dsimp only [tx] at hW; omega
        exact hValid ⟨hMinH, hMinW⟩
      simp only [hIn1, hNotIn2, and_self, ↓reduceDIte, u16ByteLE_zero]
    · simp only [hIn1, ↓reduceDIte, u16ByteLE_zero]

-- ============================================================================
-- 3. Multi-Output Channel Prefix & `MemRefinesSpatialOutputs` Invariant
-- ============================================================================

/-- Cumulative channel prefix before logical output `oi` in `outSpecs`. -/
def cPrefix (outSpecs : Array DagAneOutput) (oi : Nat) : Nat :=
  ((outSpecs.toList.take oi).map (fun o => o.dims.c)).sum

theorem cPrefix_zero (outSpecs : Array DagAneOutput) : cPrefix outSpecs 0 = 0 := by
  simp [cPrefix]

theorem cPrefix_succ (outSpecs : Array DagAneOutput) {oi : Nat} (hoi : oi < outSpecs.size) :
    cPrefix outSpecs (oi + 1) = cPrefix outSpecs oi + (outSpecs[oi]'hoi).dims.c := by
  unfold cPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using hoi), List.map_append, List.sum_append]
  simp

theorem cPrefix_end (outSpecs : Array DagAneOutput) :
    cPrefix outSpecs outSpecs.size = (outSpecs.toList.map (fun o => o.dims.c)).sum := by
  unfold cPrefix; rw [List.take_of_length_le (by simp)]

theorem cPrefix_add_le_total (outSpecs : Array DagAneOutput) {oi : Nat} (hoi : oi < outSpecs.size) :
    cPrefix outSpecs oi + (outSpecs[oi]'hoi).dims.c ≤ (outSpecs.toList.map (fun o => o.dims.c)).sum := by
  have hMono : ∀ k, k ≤ outSpecs.size → cPrefix outSpecs k ≤ cPrefix outSpecs outSpecs.size := by
    intro k hk
    have hsplit : outSpecs.toList.take outSpecs.size =
        outSpecs.toList.take k ++ (outSpecs.toList.drop k).take (outSpecs.size - k) := by
      rw [← List.take_add, Nat.add_sub_of_le hk]
    unfold cPrefix; rw [hsplit, List.map_append, List.sum_append]; omega
  rw [← cPrefix_succ outSpecs hoi, ← cPrefix_end]
  exact hMono (oi + 1) (by omega)

theorem cPrefix_lt_of_lt (outSpecs : Array DagAneOutput) {i j : Nat}
    (hij : i < j) (hj : j < outSpecs.size) :
    cPrefix outSpecs i + (outSpecs[i]'(by omega)).dims.c ≤ cPrefix outSpecs j := by
  have hMono : ∀ a b, a ≤ b → b ≤ outSpecs.size → cPrefix outSpecs a ≤ cPrefix outSpecs b := by
    intro a b hab _
    have hsplit : outSpecs.toList.take b =
        outSpecs.toList.take a ++ (outSpecs.toList.drop a).take (b - a) := by
      rw [← List.take_add, Nat.add_sub_of_le hab]
    unfold cPrefix; rw [hsplit, List.map_append, List.sum_append]; omega
  rw [← cPrefix_succ outSpecs (by omega)]
  exact hMono (i + 1) j (by omega) (by omega)

theorem surfRow_eq_of_w {d1 d2 : TensorDims} (hw : d1.w = d2.w) : surfRow d1 = surfRow d2 := by
  unfold surfRow; rw [hw]

theorem surfPlane_eq_of_hw {d1 d2 : TensorDims} (hh : d1.h = d2.h) (hw : d1.w = d2.w) :
    surfPlane d1 = surfPlane d2 := by
  unfold surfPlane; rw [hh, surfRow_eq_of_w hw]

/-- `packedOutOffset` over outputs sharing `(h, w)` equals `cPrefix * surfPlane`. -/
theorem packedOutOffset_eq_cPrefix_mul_plane (outSpecs : Array DagAneOutput) (h w : Nat)
    (hHW : ∀ o ∈ outSpecs.toList, o.dims.h = h ∧ o.dims.w = w) (oi : Nat) (hoi : oi ≤ outSpecs.size) :
    packedOutOffset outSpecs oi = cPrefix outSpecs oi * surfPlane { c := 1, h := h, w := w } := by
  have hGo : ∀ j acc, j ≤ oi →
      packedOutOffset.go outSpecs oi j acc =
        acc + (cPrefix outSpecs oi - cPrefix outSpecs j) * surfPlane { c := 1, h := h, w := w } := by
    intro j
    have hRec : ∀ k j acc, oi - j = k → j ≤ oi →
        packedOutOffset.go outSpecs oi j acc =
          acc + (cPrefix outSpecs oi - cPrefix outSpecs j) * surfPlane { c := 1, h := h, w := w } := by
      intro k; induction k with
      | zero =>
        intro j acc hk hj
        have hEq : j = oi := by omega
        subst hEq; unfold packedOutOffset.go
        have hNot : ¬ (j < min j outSpecs.size) := by omega
        simp [hNot]
      | succ k' ih =>
        intro j acc hk hj
        have hjLt : j < outSpecs.size := by omega
        have hjMin : j < min oi outSpecs.size := by omega
        unfold packedOutOffset.go; simp only [hjMin, ↓reduceDIte]
        rw [ih (j + 1) _ (by omega) (by omega)]
        have hMem := Array.getElem_mem_toList hjLt
        have hSpan : surfSpan (outSpecs[j]'hjLt).dims = (outSpecs[j]'hjLt).dims.c * surfPlane { c := 1, h := h, w := w } := by
          unfold surfSpan; rw [surfPlane_eq_of_hw (d2 := { c := 1, h := h, w := w }) (hHW _ hMem).1 (hHW _ hMem).2]
        have hSucc := cPrefix_succ outSpecs hjLt
        have hLe : cPrefix outSpecs (j + 1) ≤ cPrefix outSpecs oi := by
          by_cases he : j + 1 = oi
          · rw [he]; exact Nat.le_refl _
          · have h1 := cPrefix_lt_of_lt outSpecs (i := j) (j := oi - 1) (by omega) (by omega)
            have h2 := cPrefix_succ outSpecs (oi := oi - 1) (by omega)
            have h3 : oi - 1 + 1 = oi := by omega
            rw [h3] at h2; omega
        rw [hSpan, Nat.add_assoc, ← Nat.add_mul]
        congr 2; omega
    intro acc hj; exact hRec (oi - j) j acc rfl hj
  unfold packedOutOffset
  rw [hGo 0 0 (Nat.zero_le _), cPrefix_zero, Nat.sub_zero, Nat.zero_add]

/-- Every logical output `oi` in `outBase` matches `acc[oi]` on all populated active coordinates
    and holds canonical `0#8` on all 64 B row-stride padding bytes. -/
structure MemRefinesSpatialOutputs (m : Arm64.Memory) (outBase : BitVec 64)
    (totalOutC fullOutH fullOutW : Nat) (outSpecs : Array DagAneOutput)
    (acc : Array (Machine.Surface UInt16)) : Prop where
  size_eq : acc.size = outSpecs.size
  active : ∀ (oi : Nat) (hoi : oi < outSpecs.size)
    (ch : Fin (outSpecs[oi]'hoi).dims.c) (y : Fin (outSpecs[oi]'hoi).dims.h) (x : Fin (outSpecs[oi]'hoi).dims.w) (u : UInt16),
    elem (outSpecs[oi]'hoi).dims (acc[oi]'(size_eq.symm ▸ hoi)) ch y x = some u →
    ∀ lo < 2,
      m.read8 (outBase + BitVec.ofNat 64
        ((cPrefix outSpecs oi + ch.val) * surfPlane { c := totalOutC, h := fullOutH, w := fullOutW } +
         y.val * surfRow { c := totalOutC, h := fullOutH, w := fullOutW } + 2 * x.val + lo)) =
        u16ByteLE u lo
  padding : ∀ (j : Nat), j < surfSpan { c := totalOutC, h := fullOutH, w := fullOutW } →
    2 * fullOutW ≤ (j % surfPlane { c := totalOutC, h := fullOutH, w := fullOutW }) %
      surfRow { c := totalOutC, h := fullOutH, w := fullOutW } →
    m.read8 (outBase + BitVec.ofNat 64 j) = 0#8

theorem memRefinesSpatialOutputs_init {m : Arm64.Memory} {outBase : BitVec 64}
    {totalOutC fullOutH fullOutW : Nat} {outSpecs : Array DagAneOutput}
    (hZero : ∀ j < surfSpan { c := totalOutC, h := fullOutH, w := fullOutW },
      m.read8 (outBase + BitVec.ofNat 64 j) = 0#8) :
    MemRefinesSpatialOutputs m outBase totalOutC fullOutH fullOutW outSpecs
      (Array.ofFn (n := outSpecs.size) fun oi =>
        Array.replicate (surfSpan (outSpecs[oi]'oi.isLt).dims / 2) none) := by
  refine ⟨by simp, ?_, fun j hj _ => hZero j hj⟩
  intro oi hoi ch y x u he
  simp only [Array.getElem_ofFn] at he
  unfold elem at he
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at he
  split at he <;> simp at he

private theorem elem_scatterTileOutput (fullOutD tileOutD : TensorDims) (tileByteOff : Nat)
    (t : TilePlacement) (yTile acc : Machine.Surface UInt16)
    (ch : Fin fullOutD.c) (y : Fin fullOutD.h) (x : Fin fullOutD.w) :
    elem fullOutD (scatterTileOutput fullOutD tileOutD tileByteOff t yTile acc) ch y x =
      if t.outY0 ≤ y.val ∧ y.val < t.outY0 + t.outH ∧ t.outX0 ≤ x.val ∧ x.val < t.outX0 + t.outW then
        let dy := y.val - t.outY0
        let dx := x.val - t.outX0
        if hTile : ch.val < tileOutD.c ∧ t.cropY + dy < tileOutD.h ∧ t.cropX + dx < tileOutD.w then
          elemAt tileOutD tileByteOff yTile ⟨ch.val, hTile.1⟩ ⟨t.cropY + dy, hTile.2.1⟩ ⟨t.cropX + dx, hTile.2.2⟩
        else
          elem fullOutD acc ch y x
      else
        elem fullOutD acc ch y x := by
  have hOffEv : surfOffset fullOutD ch.val y.val x.val % 2 = 0 := by
    unfold surfOffset
    have h1 : (ch.val * surfPlane fullOutD) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even]; simp
    have h2 : (y.val * surfRow fullOutD) % 2 = 0 := by rw [Nat.mul_mod, surfRow_even]; simp
    omega
  have hIdxLt : surfOffset fullOutD ch.val y.val x.val / 2 < surfSpan fullOutD / 2 := by
    have := surfOffset_lt_surfSpan ch.isLt y.isLt x.isLt; omega
  have h2div : 2 * (surfOffset fullOutD ch.val y.val x.val / 2) = surfOffset fullOutD ch.val y.val x.val := by omega
  have hCoord : MemPort.coordOf
      { layout := .chw, base := 0, chanStride := surfPlane fullOutD, rowStride := surfRow fullOutD }
      fullOutD.c fullOutD.h fullOutD.w (surfOffset fullOutD ch.val y.val x.val) = some (ch.val, y.val, x.val) := by
    have hDec := surf_decomp_unique (d := fullOutD) (c := ch.val) (r := y.val) (b := 2 * x.val)
      y.isLt (by have := surfRow_ge_two_w fullOutD; omega)
    unfold MemPort.coordOf surfOffset
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hDec.1, hDec.2.1, hDec.2.2]
    have h1 : ch.val < fullOutD.c := ch.isLt
    have h2 : y.val < fullOutD.h := y.isLt
    simp [h1, h2]
  unfold elem scatterTileOutput
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hIdxLt]), Option.getD_some,
      Array.getElem_ofFn, h2div, hCoord]

/-- Stitching one tile via `fn_rect_copy_u16` advances `MemRefinesSpatialOutputs` by one
    `runTiledConcurrentStep` scatter step across all logical outputs `oi`. -/
theorem memRefinesSpatialOutputs_step
    {m0 m1 : Arm64.Memory} {outBase tileOutBuf : BitVec 64}
    {totalOutC fullOutH fullOutW pOutH pOutW : Nat}
    {outSpecs : Array DagAneOutput} {t : TilePlacement}
    {yTile yTile' : Machine.Surface UInt16} {acc : Array (Machine.Surface UInt16)}
    (hOutHPos : 0 < fullOutH) (hOutWPos : 0 < fullOutW)
    (hCSum : totalOutC = (outSpecs.toList.map (fun o => o.dims.c)).sum)
    (hOutDims : ∀ o ∈ outSpecs.toList, 0 < o.dims.c ∧ o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hOutRect : t.outY0 + t.outH ≤ fullOutH ∧ t.outX0 + t.outW ≤ fullOutW)
    (hCropRect : t.cropY + t.outH ≤ pOutH ∧ t.cropX + t.outW ≤ pOutW)
    (hFullSpanLt : surfSpan { c := totalOutC, h := fullOutH, w := fullOutW } < 2 ^ 64)
    (hPrev : MemRefinesSpatialOutputs m0 outBase totalOutC fullOutH fullOutW outSpecs acc)
    (hRef : SurfaceRefines yTile yTile')
    (hTileOutLen : yTile'.size = surfSpan { c := totalOutC, h := pOutH, w := pOutW } / 2)
    (hTileOutMem : m0.readBytes tileOutBuf (surfSpan { c := totalOutC, h := pOutH, w := pOutW }) = surfaceToBytes yTile')
    (hCopied : ∀ c < totalOutC, ∀ r < t.outH, ∀ b < 2 * t.outW,
      m1.read8 (outBase + BitVec.ofNat 64 (t.outY0 * surfRow { c := totalOutC, h := fullOutH, w := fullOutW } + 2 * t.outX0) +
          BitVec.ofNat 64 (c * surfPlane { c := totalOutC, h := fullOutH, w := fullOutW } +
            r * surfRow { c := totalOutC, h := fullOutH, w := fullOutW } + b)) =
      m0.read8 (tileOutBuf + BitVec.ofNat 64 (t.cropY * surfRow { c := totalOutC, h := pOutH, w := pOutW } + 2 * t.cropX) +
          BitVec.ofNat 64 (c * surfPlane { c := totalOutC, h := pOutH, w := pOutW } +
            r * surfRow { c := totalOutC, h := pOutH, w := pOutW } + b)))
    (hPres : ∀ a,
      (∀ c < totalOutC, ∀ r < t.outH, ∀ b < 2 * t.outW,
        a ≠ outBase + BitVec.ofNat 64 (t.outY0 * surfRow { c := totalOutC, h := fullOutH, w := fullOutW } + 2 * t.outX0) +
          BitVec.ofNat 64 (c * surfPlane { c := totalOutC, h := fullOutH, w := fullOutW } +
            r * surfRow { c := totalOutC, h := fullOutH, w := fullOutW } + b)) →
      m1.read8 a = m0.read8 a) :
    let tileOuts := outSpecs.map fun o => { o with dims := { c := o.dims.c, h := pOutH, w := pOutW } }
    let acc' := Array.ofFn (n := outSpecs.size) fun oi =>
      let fullOutD := (outSpecs[oi]'oi.isLt).dims
      let tileOutD := (tileOuts[oi.val]'(by simp [tileOuts])).dims
      let byteOff := packedOutOffset tileOuts oi.val
      scatterTileOutput fullOutD tileOutD byteOff t yTile (acc.getD oi.val #[])
    MemRefinesSpatialOutputs m1 outBase totalOutC fullOutH fullOutW outSpecs acc' := by
  intro tileOuts acc'
  let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
  let tileOutFullD : TensorDims := { c := totalOutC, h := pOutH, w := pOutW }
  have hRowGe : 2 * fullOutW ≤ surfRow fullOutD := surfRow_ge_two_w fullOutD
  have hRowPos : 0 < surfRow fullOutD := surfRow_pos_of_w_pos hOutWPos
  have hPlanePos : 0 < surfPlane fullOutD := surfPlane_pos_of_pos hOutHPos hOutWPos
  have hTileSpanEv : surfSpan tileOutFullD % 2 = 0 := surfSpan_even tileOutFullD
  have hTileBytesLen : (surfaceToBytes yTile').length = surfSpan tileOutFullD := by
    rw [surfaceToBytes_length, hTileOutLen]; dsimp only [tileOutFullD] at hTileSpanEv ⊢; omega
  refine ⟨by simp [acc'], ?_, ?_⟩
  · intro oi hoi ch y x u he lo hlo
    have hMemO := Array.getElem_mem_toList hoi
    rcases hOutDims _ hMemO with ⟨_, hOh, hOw⟩
    have hRowO : surfRow (outSpecs[oi]'hoi).dims = surfRow fullOutD := surfRow_eq_of_w hOw
    have hPlaneO : surfPlane (outSpecs[oi]'hoi).dims = surfPlane fullOutD := surfPlane_eq_of_hw hOh hOw
    have hChGlobLt : cPrefix outSpecs oi + ch.val < totalOutC := by
      have := cPrefix_add_le_total outSpecs hoi; omega
    simp only [acc', Array.getElem_ofFn] at he
    change elem (outSpecs[oi]'hoi).dims
      (scatterTileOutput (outSpecs[oi]'hoi).dims (tileOuts[oi]'(by simp [tileOuts, hoi])).dims
        (packedOutOffset tileOuts oi) t yTile (acc.getD oi #[])) ch y x = some u at he
    rw [elem_scatterTileOutput] at he
    by_cases hInRect : t.outY0 ≤ y.val ∧ y.val < t.outY0 + t.outH ∧ t.outX0 ≤ x.val ∧ x.val < t.outX0 + t.outW
    · have hTileCond : ch.val < (tileOuts[oi]'(by simp [tileOuts, hoi])).dims.c ∧
          t.cropY + (y.val - t.outY0) < (tileOuts[oi]'(by simp [tileOuts, hoi])).dims.h ∧
          t.cropX + (x.val - t.outX0) < (tileOuts[oi]'(by simp [tileOuts, hoi])).dims.w := by
        simp only [tileOuts, Array.getElem_map]
        exact ⟨ch.isLt, by omega, by omega⟩
      simp only [hInRect, and_self, ↓reduceIte, hTileCond, ↓reduceDIte] at he
      have hRefCell := hRef.2 _ u he
      have hTileOutOff : packedOutOffset tileOuts oi = cPrefix outSpecs oi * surfPlane tileOutFullD := by
        have h1 := packedOutOffset_eq_cPrefix_mul_plane tileOuts pOutH pOutW (fun o ho => by
          simp only [tileOuts, Array.toList_map, List.mem_map] at ho
          rcases ho with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩) oi (by simp [tileOuts]; omega)
        have hcp : cPrefix tileOuts oi = cPrefix outSpecs oi := by
          unfold cPrefix
          simp only [tileOuts, Array.toList_map, ← List.map_take, List.map_map]; rfl
        rw [h1, hcp, surfPlane_eq_of_hw (d1 := { c := 1, h := pOutH, w := pOutW }) (d2 := tileOutFullD) rfl rfl]
      have hTileRow : surfRow (tileOuts[oi]'(by simp [tileOuts, hoi])).dims = surfRow tileOutFullD := by
        simp [tileOuts, tileOutFullD, surfRow]
      have hTilePlane : surfPlane (tileOuts[oi]'(by simp [tileOuts, hoi])).dims = surfPlane tileOutFullD := by
        simp [tileOuts, tileOutFullD, surfPlane, surfRow]
      have hSrcOffEq : t.cropY * surfRow tileOutFullD + 2 * t.cropX +
          ((cPrefix outSpecs oi + ch.val) * surfPlane tileOutFullD +
            (y.val - t.outY0) * surfRow tileOutFullD + (2 * (x.val - t.outX0) + lo)) =
          packedOutOffset tileOuts oi +
            surfOffset (tileOuts[oi]'(by simp [tileOuts, hoi])).dims ch.val (t.cropY + (y.val - t.outY0)) (t.cropX + (x.val - t.outX0)) + lo := by
        rw [hTileOutOff]; unfold surfOffset; rw [hTilePlane, hTileRow, Nat.add_mul, Nat.add_mul]; omega
      have hDstOffEq : (cPrefix outSpecs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + 2 * x.val + lo =
          t.outY0 * surfRow fullOutD + 2 * t.outX0 +
            ((cPrefix outSpecs oi + ch.val) * surfPlane fullOutD +
              (y.val - t.outY0) * surfRow fullOutD + (2 * (x.val - t.outX0) + lo)) := by
        have hY : t.outY0 + (y.val - t.outY0) = y.val := by omega
        have hMul : y.val * surfRow fullOutD = t.outY0 * surfRow fullOutD + (y.val - t.outY0) * surfRow fullOutD := by
          conv => lhs; rw [← hY]
          rw [Nat.add_mul]
        omega
      rw [hDstOffEq, ← bv64_add_ofNat_eq]
      rw [hCopied (cPrefix outSpecs oi + ch.val) hChGlobLt (y.val - t.outY0) (by omega)
            (2 * (x.val - t.outX0) + lo) (by omega)]
      rw [bv64_add_ofNat_eq, hSrcOffEq]
      have hTileOffEv : (packedOutOffset tileOuts oi +
          surfOffset (tileOuts[oi]'(by simp [tileOuts, hoi])).dims ch.val (t.cropY + (y.val - t.outY0)) (t.cropX + (x.val - t.outX0))) % 2 = 0 := by
        rw [hTileOutOff]; unfold surfOffset; rw [hTilePlane, hTileRow]
        have h1 : (cPrefix outSpecs oi * surfPlane tileOutFullD) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even]; simp
        have h2 : (ch.val * surfPlane tileOutFullD) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even]; simp
        have h3 : ((t.cropY + (y.val - t.outY0)) * surfRow tileOutFullD) % 2 = 0 := by rw [Nat.mul_mod, surfRow_even]; simp
        omega
      have hTileByteLt : packedOutOffset tileOuts oi +
          surfOffset (tileOuts[oi]'(by simp [tileOuts, hoi])).dims ch.val (t.cropY + (y.val - t.outY0)) (t.cropX + (x.val - t.outX0)) + lo <
          surfSpan tileOutFullD := by
        rw [hTileOutOff]; unfold surfOffset; rw [hTilePlane, hTileRow]
        have h1 := surfOffset_lt_surfSpan (d := tileOutFullD) hChGlobLt (by omega : t.cropY + (y.val - t.outY0) < pOutH)
          (by omega : t.cropX + (x.val - t.outX0) < pOutW)
        unfold surfOffset at h1; rw [Nat.add_mul] at h1; omega
      rw [← readBytes_getElem m0 tileOutBuf (surfSpan tileOutFullD) _ hTileByteLt]
      rw [List.getElem_of_eq hTileOutMem _, surfaceToBytes_getElem]
      have hDivEq : (packedOutOffset tileOuts oi +
          surfOffset (tileOuts[oi]'(by simp [tileOuts, hoi])).dims ch.val (t.cropY + (y.val - t.outY0)) (t.cropX + (x.val - t.outX0)) + lo) / 2 =
          (packedOutOffset tileOuts oi +
          surfOffset (tileOuts[oi]'(by simp [tileOuts, hoi])).dims ch.val (t.cropY + (y.val - t.outY0)) (t.cropX + (x.val - t.outX0))) / 2 := by omega
      have hModEq : (packedOutOffset tileOuts oi +
          surfOffset (tileOuts[oi]'(by simp [tileOuts, hoi])).dims ch.val (t.cropY + (y.val - t.outY0)) (t.cropX + (x.val - t.outX0)) + lo) % 2 = lo % 2 := by omega
      have hY'Get : yTile'[(packedOutOffset tileOuts oi +
          surfOffset (tileOuts[oi]'(by simp [tileOuts, hoi])).dims ch.val (t.cropY + (y.val - t.outY0)) (t.cropX + (x.val - t.outX0))) / 2]'(by rw [hTileOutLen]; dsimp only [tileOutFullD] at hTileByteLt hTileSpanEv; omega) = some u := by
        dsimp only [] at hRefCell
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hTileOutLen]; dsimp only [tileOutFullD] at hTileByteLt hTileSpanEv; omega), Option.getD_some] at hRefCell
        exact hRefCell
      simp only [hDivEq, hY'Get, Option.getD_some, u16ByteLE, hModEq]
    · simp only [hInRect, ↓reduceIte] at he
      have hAccGet : acc.getD oi #[] = acc[oi]'(by rw [hPrev.size_eq]; exact hoi) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hPrev.size_eq]; exact hoi), Option.getD_some]
      rw [hAccGet] at he
      have hOldElem : elem (outSpecs[oi]'hoi).dims (acc[oi]'(by rw [hPrev.size_eq]; exact hoi)) ch y x = some u := by
        unfold elem; exact he
      rw [hPres]
      · exact hPrev.active oi hoi ch y x u hOldElem lo hlo
      · intro c hc r hr b hb heq
        rw [bv64_add_ofNat_eq] at heq
        have hLhsLt : (cPrefix outSpecs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + 2 * x.val + lo < surfSpan fullOutD := by
          have := surfOffset_lt_surfSpan (d := fullOutD) hChGlobLt (by omega : y.val < fullOutH) (by omega : x.val < fullOutW)
          unfold surfOffset at this; omega
        have hRhsEq : t.outY0 * surfRow fullOutD + 2 * t.outX0 + (c * surfPlane fullOutD + r * surfRow fullOutD + b) =
            c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) := by
          rw [Nat.add_mul]; omega
        have hRhsLt : c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) < surfSpan fullOutD := by
          have h1 : (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) < surfPlane fullOutD := by
            unfold surfPlane; dsimp only [fullOutD]
            have h2 : (t.outY0 + r + 1) * surfRow fullOutD ≤ fullOutH * surfRow fullOutD := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h2; dsimp only [fullOutD] at h2 hRowGe; omega
          unfold surfSpan; dsimp only [fullOutD]
          have h3 : (c + 1) * surfPlane fullOutD ≤ totalOutC * surfPlane fullOutD := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h3; dsimp only [fullOutD] at h3 h1; omega
        rw [hRhsEq] at heq
        have hEqNat : (cPrefix outSpecs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + (2 * x.val + lo) =
            c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) := by
          by_cases hne : (cPrefix outSpecs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + (2 * x.val + lo) =
              c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b)
          · exact hne
          · have hL64 : (cPrefix outSpecs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + (2 * x.val + lo) < 2 ^ 64 := by
              have := Nat.lt_trans hLhsLt hFullSpanLt; omega
            have hR64 : c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) < 2 ^ 64 :=
              Nat.lt_trans hRhsLt hFullSpanLt
            have heq' : outBase + BitVec.ofNat 64 ((cPrefix outSpecs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + (2 * x.val + lo)) =
                outBase + BitVec.ofNat 64 (c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b)) := by
              simpa [fullOutD, Nat.add_assoc] using heq
            exact absurd heq' (bv64_add_ne_of_lt (base := outBase) hL64 hR64 hne)
        have hD1 := surf_decomp_unique (d := fullOutD) (c := cPrefix outSpecs oi + ch.val) (r := y.val) (b := 2 * x.val + lo)
          (by dsimp only [fullOutD]; omega) (by dsimp only [fullOutD] at hRowGe ⊢; omega)
        have hD2 := surf_decomp_unique (d := fullOutD) (c := c) (r := t.outY0 + r) (b := 2 * t.outX0 + b)
          (by dsimp only [fullOutD]; omega) (by dsimp only [fullOutD] at hRowGe ⊢; omega)
        rw [hEqNat] at hD1
        have hyEq : y.val = t.outY0 + r := hD1.2.1.symm.trans hD2.2.1
        have hxEq : 2 * x.val + lo = 2 * t.outX0 + b := hD1.2.2.symm.trans hD2.2.2
        exact hInRect ⟨by omega, by omega, by omega, by omega⟩
  · intro j hj hPad
    rw [hPres]
    · exact hPrev.padding j hj hPad
    · intro c hc r hr b hb heq
      rw [bv64_add_ofNat_eq] at heq
      have hRhsEq : t.outY0 * surfRow fullOutD + 2 * t.outX0 + (c * surfPlane fullOutD + r * surfRow fullOutD + b) =
          c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) := by
        rw [Nat.add_mul]; omega
      have hRhsLt : c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) < surfSpan fullOutD := by
        have h1 : (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) < surfPlane fullOutD := by
          unfold surfPlane; dsimp only [fullOutD]
          have h2 : (t.outY0 + r + 1) * surfRow fullOutD ≤ fullOutH * surfRow fullOutD := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2; dsimp only [fullOutD] at h2 hRowGe; omega
        unfold surfSpan; dsimp only [fullOutD]
        have h3 : (c + 1) * surfPlane fullOutD ≤ totalOutC * surfPlane fullOutD := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h3; dsimp only [fullOutD] at h3 h1; omega
      rw [hRhsEq] at heq
      have hEqNat : j = c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) := by
        by_cases hne : j = c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b)
        · exact hne
        · have hRhs64 : c * surfPlane fullOutD + (t.outY0 + r) * surfRow fullOutD + (2 * t.outX0 + b) < 2 ^ 64 := by
            exact Nat.lt_trans hRhsLt hFullSpanLt
          exact absurd heq (bv64_add_ne_of_lt (Nat.lt_trans hj hFullSpanLt) hRhs64 hne)
      have hD2 := surf_decomp_unique (d := fullOutD) (c := c) (r := t.outY0 + r) (b := 2 * t.outX0 + b)
        (by dsimp only [fullOutD]; omega) (by dsimp only [fullOutD] at hRowGe ⊢; omega)
      rw [← hEqNat] at hD2
      dsimp only [fullOutD] at hD2; omega

private theorem flatMap_surfaceToBytes_length (outSpecs : Array DagAneOutput)
    (outSurfs : Array (Machine.Surface UInt16)) (fullOutH fullOutW : Nat)
    (hSz : outSurfs.size = outSpecs.size)
    (hOutDims : ∀ o ∈ outSpecs.toList, 0 < o.dims.c ∧ o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hSurfSz : ∀ (oi : Nat) (hoi : oi < outSpecs.size),
      (outSurfs[oi]'(hSz.symm ▸ hoi)).size = surfSpan (outSpecs[oi]'hoi).dims / 2) :
    (surfacesToBytes outSurfs).length =
      (outSpecs.toList.map (fun o => o.dims.c)).sum * surfPlane { c := 1, h := fullOutH, w := fullOutW } := by
  have hAux : ∀ (k : Nat) (hk : k ≤ outSpecs.size),
      ((outSurfs.toList.take k).flatMap surfaceToBytes).length =
        cPrefix outSpecs k * surfPlane { c := 1, h := fullOutH, w := fullOutW } := by
    intro k; induction k with
    | zero => intro _; simp [cPrefix]
    | succ k' ih =>
      intro hk
      have hk' : k' < outSpecs.size := by omega
      rw [List.take_succ_eq_append_getElem (by simp [hSz]; omega), List.flatMap_append, List.length_append,
          ih (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Array.getElem_toList, surfaceToBytes_length, hSurfSz k' hk']
      have hEv : surfSpan (outSpecs[k']'hk').dims % 2 = 0 := surfSpan_even (outSpecs[k']'hk').dims
      have hMem := Array.getElem_mem_toList hk'
      have hPl : surfSpan (outSpecs[k']'hk').dims = (outSpecs[k']'hk').dims.c * surfPlane { c := 1, h := fullOutH, w := fullOutW } := by
        unfold surfSpan; rw [surfPlane_eq_of_hw (d2 := { c := 1, h := fullOutH, w := fullOutW }) (hOutDims _ hMem).2.1 (hOutDims _ hMem).2.2]
      rw [show 2 * (surfSpan (outSpecs[k']'hk').dims / 2) = surfSpan (outSpecs[k']'hk').dims by omega,
          hPl, cPrefix_succ outSpecs hk', Nat.add_mul]
  have hEnd := hAux outSpecs.size (Nat.le_refl _)
  rw [List.take_of_length_le (by simp [hSz]), cPrefix_end] at hEnd
  exact hEnd

private theorem flatMap_surfaceToBytes_getElem (outSpecs : Array DagAneOutput)
    (outSurfs : Array (Machine.Surface UInt16)) (fullOutH fullOutW : Nat)
    (hSz : outSurfs.size = outSpecs.size)
    (hOutDims : ∀ o ∈ outSpecs.toList, 0 < o.dims.c ∧ o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hSurfSz : ∀ (oi : Nat) (hoi : oi < outSpecs.size),
      (outSurfs[oi]'(hSz.symm ▸ hoi)).size = surfSpan (outSpecs[oi]'hoi).dims / 2)
    (oi : Nat) (hoi : oi < outSpecs.size) (localOff : Nat)
    (hLoc : localOff < surfSpan (outSpecs[oi]'hoi).dims)
    (hTot : cPrefix outSpecs oi * surfPlane { c := 1, h := fullOutH, w := fullOutW } + localOff < (surfacesToBytes outSurfs).length) :
    (surfacesToBytes outSurfs)[cPrefix outSpecs oi * surfPlane { c := 1, h := fullOutH, w := fullOutW } + localOff]'hTot =
      (surfaceToBytes (outSurfs[oi]'(hSz.symm ▸ hoi)))[localOff]'(by
        rw [surfaceToBytes_length, hSurfSz oi hoi]
        have := surfSpan_even (outSpecs[oi]'hoi).dims; omega) := by
  have hPrefLen : ((outSurfs.toList.take oi).flatMap surfaceToBytes).length =
      cPrefix outSpecs oi * surfPlane { c := 1, h := fullOutH, w := fullOutW } := by
    have hAux : ∀ (k : Nat) (hk : k ≤ outSpecs.size),
        ((outSurfs.toList.take k).flatMap surfaceToBytes).length =
          cPrefix outSpecs k * surfPlane { c := 1, h := fullOutH, w := fullOutW } := by
      intro k; induction k with
      | zero => intro _; simp [cPrefix]
      | succ k' ih =>
        intro hk
        have hk' : k' < outSpecs.size := by omega
        rw [List.take_succ_eq_append_getElem (by simp [hSz]; omega), List.flatMap_append, List.length_append,
            ih (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Array.getElem_toList, surfaceToBytes_length, hSurfSz k' hk']
        have hEv : surfSpan (outSpecs[k']'hk').dims % 2 = 0 := surfSpan_even (outSpecs[k']'hk').dims
        have hMem := Array.getElem_mem_toList hk'
        have hPl : surfSpan (outSpecs[k']'hk').dims = (outSpecs[k']'hk').dims.c * surfPlane { c := 1, h := fullOutH, w := fullOutW } := by
          unfold surfSpan; rw [surfPlane_eq_of_hw (d2 := { c := 1, h := fullOutH, w := fullOutW }) (hOutDims _ hMem).2.1 (hOutDims _ hMem).2.2]
        rw [show 2 * (surfSpan (outSpecs[k']'hk').dims / 2) = surfSpan (outSpecs[k']'hk').dims by omega,
            hPl, cPrefix_succ outSpecs hk', Nat.add_mul]
    exact hAux oi (by omega)
  have hSplit : outSurfs.toList = outSurfs.toList.take oi ++ (outSurfs[oi]'(hSz.symm ▸ hoi) :: outSurfs.toList.drop (oi + 1)) := by
    have h1 := List.take_append_drop oi outSurfs.toList
    rw [List.drop_eq_getElem_cons (by simp [hSz]; exact hoi), Array.getElem_toList] at h1
    exact h1.symm
  have hFlat : surfacesToBytes outSurfs =
      (outSurfs.toList.take oi).flatMap surfaceToBytes ++
        (surfaceToBytes (outSurfs[oi]'(hSz.symm ▸ hoi)) ++ (outSurfs.toList.drop (oi + 1)).flatMap surfaceToBytes) := by
    unfold surfacesToBytes
    calc outSurfs.toList.flatMap surfaceToBytes
      _ = (outSurfs.toList.take oi ++ (outSurfs[oi]'(hSz.symm ▸ hoi) :: outSurfs.toList.drop (oi + 1))).flatMap surfaceToBytes :=
        congrArg (fun l => l.flatMap surfaceToBytes) hSplit
      _ = (outSurfs.toList.take oi).flatMap surfaceToBytes ++
          (surfaceToBytes (outSurfs[oi]'(hSz.symm ▸ hoi)) ++ (outSurfs.toList.drop (oi + 1)).flatMap surfaceToBytes) := by
        rw [List.flatMap_append, List.flatMap_cons]
  rw [List.getElem_of_eq hFlat]
  rw [List.getElem_append_right (by omega)]
  simp only [hPrefLen, Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by rw [surfaceToBytes_length, hSurfSz oi hoi]; have := surfSpan_even (outSpecs[oi]'hoi).dims; omega)]

private theorem find_output_for_channel (outSpecs : Array DagAneOutput) (c : Nat)
    (hc : c < (outSpecs.toList.map (fun o => o.dims.c)).sum) :
    ∃ (oi : Nat) (hoi : oi < outSpecs.size),
      cPrefix outSpecs oi ≤ c ∧ c < cPrefix outSpecs oi + (outSpecs[oi]'hoi).dims.c := by
  have hGo : ∀ k (hk : k ≤ outSpecs.size), c < cPrefix outSpecs k →
      ∃ (oi : Nat) (hoi : oi < outSpecs.size),
        cPrefix outSpecs oi ≤ c ∧ c < cPrefix outSpecs oi + (outSpecs[oi]'hoi).dims.c := by
    intro k; induction k with
    | zero => intro _ h; simp [cPrefix] at h
    | succ k' ih =>
      intro hk hlt
      have hk' : k' < outSpecs.size := by omega
      rw [cPrefix_succ outSpecs hk'] at hlt
      by_cases hltPrev : c < cPrefix outSpecs k'
      · exact ih (by omega) hltPrev
      · exact ⟨k', hk', by omega, hlt⟩
  exact hGo outSpecs.size (Nat.le_refl _) (by rw [cPrefix_end]; exact hc)

/-- Final exactness theorem: once `MemRefinesSpatialOutputs` holds and every logical output `oi`
    has canonical padding and all active coordinates populated, `[outBase, outBase + surfSpan fullOutD)`
    equals `surfacesToBytes outSurfs` bit-for-bit! -/
theorem memRefinesSpatialOutputs_eq_surfacesToBytes
    {m : Arm64.Memory} {outBase : BitVec 64}
    {totalOutC fullOutH fullOutW : Nat} {outSpecs : Array DagAneOutput}
    {outSurfs : Array (Machine.Surface UInt16)}
    (hOutHPos : 0 < fullOutH) (hOutWPos : 0 < fullOutW)
    (hCSum : totalOutC = (outSpecs.toList.map (fun o => o.dims.c)).sum)
    (hOutDims : ∀ o ∈ outSpecs.toList, 0 < o.dims.c ∧ o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hRef : MemRefinesSpatialOutputs m outBase totalOutC fullOutH fullOutW outSpecs outSurfs)
    (hCanon : ∀ (oi : Fin outSpecs.size),
      SurfaceHasCanonicalPadding (outSpecs[oi.val]'oi.isLt).dims (outSurfs[oi.val]'(hRef.size_eq.symm ▸ oi.isLt)))
    (hPop : ∀ (oi : Fin outSpecs.size)
      (ch : Fin (outSpecs[oi.val]'oi.isLt).dims.c)
      (y : Fin (outSpecs[oi.val]'oi.isLt).dims.h)
      (x : Fin (outSpecs[oi.val]'oi.isLt).dims.w),
      ∃ u, elem (outSpecs[oi.val]'oi.isLt).dims (outSurfs[oi.val]'(hRef.size_eq.symm ▸ oi.isLt)) ch y x = some u) :
    m.readBytes outBase (surfSpan { c := totalOutC, h := fullOutH, w := fullOutW }) =
      surfacesToBytes outSurfs := by
  let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
  have hSurfSz : ∀ (oi : Nat) (hoi : oi < outSpecs.size),
      (outSurfs[oi]'(hRef.size_eq.symm ▸ hoi)).size = surfSpan (outSpecs[oi]'hoi).dims / 2 :=
    fun oi hoi => (hCanon ⟨oi, hoi⟩).1
  have hBytesLen : (surfacesToBytes outSurfs).length = surfSpan fullOutD := by
    rw [flatMap_surfaceToBytes_length outSpecs outSurfs fullOutH fullOutW hRef.size_eq hOutDims hSurfSz, ← hCSum]
    unfold surfSpan; rw [surfPlane_eq_of_hw (d1 := { c := 1, h := fullOutH, w := fullOutW }) (d2 := fullOutD) rfl rfl]
  have hPlanePos : 0 < surfPlane fullOutD := surfPlane_pos_of_pos hOutHPos hOutWPos
  have hRowPos : 0 < surfRow fullOutD := surfRow_pos_of_w_pos hOutWPos
  have hRowEv : surfRow fullOutD % 2 = 0 := surfRow_even fullOutD
  have hPlaneEv : surfPlane fullOutD % 2 = 0 := surfPlane_even fullOutD
  apply List.ext_getElem (by rw [readBytes_len, hBytesLen])
  intro j hj1 hj2
  have hj : j < surfSpan fullOutD := by rw [readBytes_len] at hj1; exact hj1
  rw [readBytes_getElem m outBase (surfSpan fullOutD) j hj]
  let cGlob := j / surfPlane fullOutD
  let y := (j % surfPlane fullOutD) / surfRow fullOutD
  let xb := (j % surfPlane fullOutD) % surfRow fullOutD
  have hcGlobLt : cGlob < totalOutC := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  have hyLt : y < fullOutH := by
    have hmod := Nat.mod_lt j hPlanePos
    change j % surfPlane fullOutD < fullOutH * surfRow fullOutD at hmod
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmod)
  have hjRecon : j = cGlob * surfPlane fullOutD + y * surfRow fullOutD + xb := by
    have h1 := Nat.div_add_mod j (surfPlane fullOutD)
    have h2 := Nat.div_add_mod (j % surfPlane fullOutD) (surfRow fullOutD)
    dsimp only [cGlob, y, xb]
    rw [Nat.mul_comm _ (surfPlane fullOutD), Nat.mul_comm _ (surfRow fullOutD)]; omega
  have hxbMod : xb % 2 = j % 2 := by
    have h1 := Nat.div_add_mod j (surfPlane fullOutD)
    have h2 := Nat.div_add_mod (j % surfPlane fullOutD) (surfRow fullOutD)
    have hp2 : (surfPlane fullOutD * (j / surfPlane fullOutD)) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
    have hr2 : (surfRow fullOutD * ((j % surfPlane fullOutD) / surfRow fullOutD)) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
    dsimp only [xb]; omega
  rcases find_output_for_channel outSpecs cGlob (hCSum ▸ hcGlobLt) with ⟨oi, hoi, hcLo, hcHi⟩
  have hMemO := Array.getElem_mem_toList hoi
  rcases hOutDims _ hMemO with ⟨_, hOh, hOw⟩
  have hRowO : surfRow (outSpecs[oi]'hoi).dims = surfRow fullOutD := surfRow_eq_of_w hOw
  have hPlaneO : surfPlane (outSpecs[oi]'hoi).dims = surfPlane fullOutD := surfPlane_eq_of_hw hOh hOw
  let chLoc := cGlob - cPrefix outSpecs oi
  let locOff := chLoc * surfPlane fullOutD + y * surfRow fullOutD + xb
  have hLocEvSpan : surfSpan (outSpecs[oi]'hoi).dims % 2 = 0 := surfSpan_even (outSpecs[oi]'hoi).dims
  have hLocLt : locOff < surfSpan (outSpecs[oi]'hoi).dims := by
    have h1 : y * surfRow fullOutD + xb < surfPlane fullOutD := by
      have h2 : (y + 1) * surfRow fullOutD ≤ fullOutH * surfRow fullOutD := Nat.mul_le_mul_right _ (by omega)
      have hxbLt : xb < surfRow fullOutD := Nat.mod_lt _ hRowPos
      rw [Nat.add_mul, Nat.one_mul] at h2; unfold surfPlane; dsimp only [fullOutD] at h2 hxbLt ⊢; omega
    unfold surfSpan; rw [hPlaneO]
    have h3 : (chLoc + 1) * surfPlane fullOutD ≤ (outSpecs[oi]'hoi).dims.c * surfPlane fullOutD :=
      Nat.mul_le_mul_right _ (by dsimp only [chLoc]; omega)
    rw [Nat.add_mul, Nat.one_mul] at h3; dsimp only [locOff]; omega
  have hjSplit : j = cPrefix outSpecs oi * surfPlane { c := 1, h := fullOutH, w := fullOutW } + locOff := by
    rw [hjRecon, surfPlane_eq_of_hw (d1 := { c := 1, h := fullOutH, w := fullOutW }) (d2 := fullOutD) rfl rfl]
    dsimp only [locOff, chLoc]
    have hAdd : cPrefix outSpecs oi + (cGlob - cPrefix outSpecs oi) = cGlob := by omega
    have hMul : cGlob * surfPlane fullOutD = cPrefix outSpecs oi * surfPlane fullOutD + (cGlob - cPrefix outSpecs oi) * surfPlane fullOutD := by
      conv => lhs; rw [← hAdd]
      rw [Nat.add_mul]
    omega
  have hRhsAt : (surfacesToBytes outSurfs)[j]'hj2 =
      u16ByteLE (((outSurfs[oi]'(hRef.size_eq.symm ▸ hoi))[locOff / 2]'(by rw [hSurfSz oi hoi]; omega)).getD 0x0000) locOff := by
    have h1 := flatMap_surfaceToBytes_getElem outSpecs outSurfs fullOutH fullOutW hRef.size_eq hOutDims hSurfSz
      oi hoi locOff hLocLt (hjSplit ▸ hj2)
    have h2 : (surfacesToBytes outSurfs)[j]'hj2 =
        (surfacesToBytes outSurfs)[cPrefix outSpecs oi * surfPlane { c := 1, h := fullOutH, w := fullOutW } + locOff]'(hjSplit ▸ hj2) := by
      congr 1
    rw [h2, h1, surfaceToBytes_getElem]
  rw [hRhsAt]
  by_cases hPad : 2 * fullOutW ≤ xb
  · rw [hRef.padding j hj hPad]
    have hNotAct : ¬ (2 * (locOff / 2) / surfPlane (outSpecs[oi]'hoi).dims < (outSpecs[oi]'hoi).dims.c ∧
        2 * (locOff / 2) % surfPlane (outSpecs[oi]'hoi).dims / surfRow (outSpecs[oi]'hoi).dims < (outSpecs[oi]'hoi).dims.h ∧
        2 * (locOff / 2) % surfPlane (outSpecs[oi]'hoi).dims % surfRow (outSpecs[oi]'hoi).dims / 2 < (outSpecs[oi]'hoi).dims.w) := by
      intro hAct
      have hLocEv : 2 * (locOff / 2) = chLoc * surfPlane fullOutD + y * surfRow fullOutD + (xb - xb % 2) := by
        have h1 : (chLoc * surfPlane fullOutD) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
        have h2 : (y * surfRow fullOutD) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
        dsimp only [locOff]; omega
      have hD := surf_decomp_unique (d := fullOutD) (c := chLoc) (r := y) (b := xb - xb % 2)
        hyLt (by have := Nat.mod_lt (j % surfPlane fullOutD) hRowPos; dsimp only [xb]; omega)
      rw [hPlaneO, hRowO, hLocEv, hD.2.2, hOw] at hAct
      omega
    have hNone := (hCanon ⟨oi, hoi⟩).2 (locOff / 2) (by rw [hSurfSz oi hoi]; omega) hNotAct
    rw [hNone, Option.getD_none, u16ByteLE_zero]
  · let x := xb / 2
    have hxLt : x < (outSpecs[oi]'hoi).dims.w := by rw [hOw]; dsimp only [x]; omega
    rcases hPop ⟨oi, hoi⟩ ⟨chLoc, by dsimp only [chLoc]; omega⟩ ⟨y, by rw [hOh]; exact hyLt⟩ ⟨x, hxLt⟩ with ⟨u, hu⟩
    have hActive := hRef.active oi hoi ⟨chLoc, by dsimp only [chLoc]; omega⟩ ⟨y, by rw [hOh]; exact hyLt⟩ ⟨x, hxLt⟩ u hu (xb % 2) (by omega)
    have hAddrEq : (cPrefix outSpecs oi + chLoc) * surfPlane fullOutD + y * surfRow fullOutD + 2 * x + xb % 2 = j := by
      rw [hjRecon]; dsimp only [chLoc, x]; have : cPrefix outSpecs oi + (cGlob - cPrefix outSpecs oi) = cGlob := by omega
      rw [this]; omega
    rw [hAddrEq] at hActive
    rw [hActive]
    have hLocDiv : locOff / 2 = surfOffset (outSpecs[oi]'hoi).dims chLoc y x / 2 := by
      unfold surfOffset; rw [hPlaneO, hRowO]; dsimp only [locOff, x]
      have h1 : (chLoc * surfPlane fullOutD) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
      have h2 : (y * surfRow fullOutD) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
      omega
    have hLocMod : locOff % 2 = xb % 2 := by
      dsimp only [locOff]
      have h1 : (chLoc * surfPlane fullOutD) % 2 = 0 := by rw [Nat.mul_mod, hPlaneEv]; simp
      have h2 : (y * surfRow fullOutD) % 2 = 0 := by rw [Nat.mul_mod, hRowEv]; simp
      omega
    unfold elem at hu
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hSurfSz oi hoi, ← hLocDiv]; omega), Option.getD_some] at hu
    have hElem : (outSurfs[oi]'(hRef.size_eq.symm ▸ hoi))[locOff / 2]'(by rw [hSurfSz oi hoi]; omega) = some u := by
      rw [← hu]; congr 1
    rw [hElem, Option.getD_some]
    unfold u16ByteLE; rw [hLocMod, Nat.mod_mod]

end Vane.Proofs.Elf.SpatialServerSurface
