module

import Vane.Proofs.Elf.Llm.SurfaceBridge.Base
public import Vane.Proofs.Elf.Llm.Loader
import Vane.Proofs.Elf.Llm.Inv
import all Vane.Proofs.Elf.Core.Layout
public import Vane.Proofs.Elf.Llm.Plan.Rodata

public section

/-!
# Surface Bridge: Host Packing & Mask Fills (`Vane.Proofs.Elf.LlmSurfaceBridgePack`)

Pure `surfaceOf` byte/halfword bridges from the postconditions of
`LlmHostPack` / `LlmHostOps` (`fn_pack_embed_*`, `fn_pack_rope_*`,
`fn_fill_*_mask`) to the pure functional spec (`packEmbed*`, `packRoPE*`,
`fill*Mask`).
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
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge


-- ============================================================================
-- 4. Pure `surfaceOf` Byte/Halfword Bridges for Host Packing & KV Ops
-- ============================================================================

private theorem surfaceOf_linear_props (d : TensorDims) (t : Tensor UInt16 d)
    {i : Nat} (hi : i < llmSurfSpan d.c d.h d.w / 2)
    (hhPos : 0 < d.h) (hwPos : 0 < d.w) :
    let rowElems := llmSurfRow d.w / 2
    let planeElems := llmSurfPlane d.h d.w / 2
    let ch := i / planeElems
    let rem := i % planeElems
    let r := rem / rowElems
    let col := rem % rowElems
    ∃ (hCh : ch < d.c) (hR : r < d.h),
      (surfaceOf d t)[i]'(by rw [surfaceOf_size_eq]; exact hi) =
        if hcol : col < d.w then some (t ⟨ch, hCh⟩ ⟨r, hR⟩ ⟨col, hcol⟩) else none := by
  intro rowElems planeElems ch rem r col
  have hRowMod : llmSurfRow d.w % 64 = 0 := alignUp64_mod _
  have hRowPos : 0 < rowElems := by
    have hge : 2 * d.w ≤ llmSurfRow d.w := alignUp64_ge _
    dsimp only [rowElems]; omega
  have hPlaneEq : planeElems = d.h * rowElems := by
    dsimp only [planeElems, rowElems, llmSurfPlane]
    have h2 : llmSurfRow d.w = 2 * (llmSurfRow d.w / 2) := by omega
    have hEq : d.h * llmSurfRow d.w = 2 * (d.h * (llmSurfRow d.w / 2)) := by
      conv => lhs; rw [h2]
      rw [← Nat.mul_assoc, Nat.mul_comm d.h 2, Nat.mul_assoc]
    rw [hEq, Nat.mul_div_cancel_left _ (by omega)]
  have hSpanEq : llmSurfSpan d.c d.h d.w / 2 = d.c * planeElems := by
    unfold llmSurfSpan
    have h2 : llmSurfPlane d.h d.w = 2 * planeElems := by
      have hRow2 : llmSurfRow d.w = 2 * (llmSurfRow d.w / 2) := by omega
      rw [hPlaneEq]; unfold llmSurfPlane; dsimp only [rowElems]
      conv => lhs; rw [hRow2]
      rw [← Nat.mul_assoc, Nat.mul_comm d.h 2, Nat.mul_assoc]
    have hEq : d.c * llmSurfPlane d.h d.w = 2 * (d.c * planeElems) := by
      conv => lhs; rw [h2]
      rw [← Nat.mul_assoc, Nat.mul_comm d.c 2, Nat.mul_assoc]
    rw [hEq, Nat.mul_div_cancel_left _ (by omega)]
  have hPlanePos : 0 < planeElems := by rw [hPlaneEq]; exact Nat.mul_pos hhPos hRowPos
  have hChLt : ch < d.c := by
    dsimp only [ch]; rw [hSpanEq] at hi; exact (Nat.div_lt_iff_lt_mul hPlanePos).mpr hi
  have hRLt : r < d.h := by
    have hmod : rem < d.h * rowElems := hPlaneEq ▸ Nat.mod_lt i hPlanePos
    dsimp only [r]; exact (Nat.div_lt_iff_lt_mul hRowPos).mpr hmod
  refine ⟨hChLt, hRLt, ?_⟩
  unfold surfaceOf
  rw [Array.getElem_ofFn]
  have hRowEq : surfRow d = 2 * rowElems := by
    change llmSurfRow d.w = 2 * (llmSurfRow d.w / 2); omega
  have hPlEq : surfPlane d = 2 * planeElems := by
    change llmSurfPlane d.h d.w = 2 * planeElems
    rw [hPlaneEq]; unfold llmSurfPlane; dsimp only [rowElems]
    have h2 : llmSurfRow d.w = 2 * (llmSurfRow d.w / 2) := by omega
    conv => lhs; rw [h2]
    rw [← Nat.mul_assoc, Nat.mul_comm d.h 2, Nat.mul_assoc]
  have hChEq : 2 * i / surfPlane d = ch := by
    rw [hPlEq, Nat.mul_div_mul_left _ _ (by omega)]
  have hRemEq : 2 * i % surfPlane d = 2 * rem := by
    rw [hPlEq, Nat.mul_mod_mul_left]
  have hREq : 2 * i % surfPlane d / surfRow d = r := by
    rw [hRemEq, hRowEq, Nat.mul_div_mul_left _ _ (by omega)]
  have hColEq : 2 * i % surfPlane d % surfRow d / 2 = col := by
    rw [hRemEq, hRowEq, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by omega)]
  dsimp only
  simp only [hChEq, hREq, hColEq]
  by_cases hcol : col < d.w
  · simp [hChLt, hRLt, hcol]
  · simp [hcol]

/-- General criterion: if `m.read16` matches `t ch r col` at every active `(ch, r, col)` and
    `m.read8` is `0#8` on every row-padding byte `[2*d.w .. llmSurfRow d.w)`, then
    `m.readBytes ptr (llmSurfSpan d.c d.h d.w) = surfaceToBytes (surfaceOf d t)`. -/
theorem readBytes_eq_surfaceToBytes_of_coords {m : Arm64.Memory} {ptr : BitVec 64}
    {d : TensorDims} {t : Tensor UInt16 d} (hhPos : 0 < d.h) (hwPos : 0 < d.w)
    (hAct : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      m.read16 (ptr + BitVec.ofNat 64 (ch.val * llmSurfPlane d.h d.w + r.val * llmSurfRow d.w + 2 * col.val)) =
        (t ch r col).toBitVec)
    (hPad : ∀ ch < d.c, ∀ r < d.h, ∀ b, 2 * d.w ≤ b → b < llmSurfRow d.w →
      m.read8 (ptr + BitVec.ofNat 64 (ch * llmSurfPlane d.h d.w + r * llmSurfRow d.w + b)) = 0#8) :
    m.readBytes ptr (llmSurfSpan d.c d.h d.w) = surfaceToBytes (surfaceOf d t) := by
  have hMod64 := llmSurfSpan_mod64 d.c d.h d.w
  have hSpan2 : llmSurfSpan d.c d.h d.w = 2 * (surfaceOf d t).size := by
    rw [surfaceOf_size_eq]; omega
  rw [hSpan2, readBytes_eq_surfaceToBytes_iff]
  intro i hi
  have hi' : i < llmSurfSpan d.c d.h d.w / 2 := (surfaceOf_size_eq d t) ▸ hi
  rcases surfaceOf_linear_props d t hi' hhPos hwPos with ⟨hCh, hR, hEq⟩
  have hRowMod : llmSurfRow d.w % 64 = 0 := alignUp64_mod _
  have hRow2 : 2 * (llmSurfRow d.w / 2) = llmSurfRow d.w := by omega
  have hPl2 : 2 * (llmSurfPlane d.h d.w / 2) = llmSurfPlane d.h d.w := by
    unfold llmSurfPlane
    have hEq : d.h * llmSurfRow d.w = 2 * (d.h * (llmSurfRow d.w / 2)) := by
      conv => lhs; rw [← hRow2]
      rw [← Nat.mul_assoc, Nat.mul_comm d.h 2, Nat.mul_assoc]
    rw [hEq, Nat.mul_div_cancel_left _ (by omega)]
  have hRowPos : 0 < llmSurfRow d.w / 2 := by
    have hge : 2 * d.w ≤ llmSurfRow d.w := alignUp64_ge _; omega
  have hOffEq : 2 * i = (i / (llmSurfPlane d.h d.w / 2)) * llmSurfPlane d.h d.w +
      ((i % (llmSurfPlane d.h d.w / 2)) / (llmSurfRow d.w / 2)) * llmSurfRow d.w +
      2 * ((i % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2)) := by
    have h1 := Nat.div_add_mod i (llmSurfPlane d.h d.w / 2)
    have h2 := Nat.div_add_mod (i % (llmSurfPlane d.h d.w / 2)) (llmSurfRow d.w / 2)
    have h3 : 2 * ((llmSurfPlane d.h d.w / 2) * (i / (llmSurfPlane d.h d.w / 2))) =
        (i / (llmSurfPlane d.h d.w / 2)) * llmSurfPlane d.h d.w := by
      rw [← Nat.mul_assoc, hPl2, Nat.mul_comm]
    have h4 : 2 * ((llmSurfRow d.w / 2) * ((i % (llmSurfPlane d.h d.w / 2)) / (llmSurfRow d.w / 2))) =
        ((i % (llmSurfPlane d.h d.w / 2)) / (llmSurfRow d.w / 2)) * llmSurfRow d.w := by
      rw [← Nat.mul_assoc, hRow2, Nat.mul_comm]
    calc 2 * i
        = 2 * ((llmSurfPlane d.h d.w / 2) * (i / (llmSurfPlane d.h d.w / 2)) + i % (llmSurfPlane d.h d.w / 2)) := by rw [h1]
      _ = 2 * ((llmSurfPlane d.h d.w / 2) * (i / (llmSurfPlane d.h d.w / 2))) +
          2 * ((llmSurfRow d.w / 2) * ((i % (llmSurfPlane d.h d.w / 2)) / (llmSurfRow d.w / 2)) +
            (i % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2)) := by rw [Nat.mul_add, h2]
      _ = _ := by rw [Nat.mul_add, h3, h4, Nat.add_assoc]
  rw [hEq]
  by_cases hcol : (i % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2) < d.w
  · simp only [hcol, ↓reduceDIte, Option.getD_some]
    rw [hOffEq]
    exact hAct ⟨_, hCh⟩ ⟨_, hR⟩ ⟨_, hcol⟩
  · simp only [hcol, ↓reduceDIte, Option.getD_none]
    have hColLt : (i % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2) < llmSurfRow d.w / 2 :=
      Nat.mod_lt _ hRowPos
    have hb0 := hPad _ hCh _ hR (2 * ((i % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2))) (by omega) (by omega)
    have hb1 := hPad _ hCh _ hR (2 * ((i % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2)) + 1) (by omega) (by omega)
    have hA1 : ptr + BitVec.ofNat 64 (2 * i) + 1#64 =
        ptr + BitVec.ofNat 64 ((i / (llmSurfPlane d.h d.w / 2)) * llmSurfPlane d.h d.w +
          ((i % (llmSurfPlane d.h d.w / 2)) / (llmSurfRow d.w / 2)) * llmSurfRow d.w +
          (2 * ((i % (llmSurfPlane d.h d.w / 2)) % (llmSurfRow d.w / 2)) + 1)) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
      congr 2; omega
    unfold Mem.read16
    rw [BitVec.add_zero, hA1, hb1, hOffEq, hb0]; rfl

/-- Read a `UInt16` from `weightsBase + relOff + 2*idx` when `BytesAt (baBytes bundleBytes) relOff (baBytes tbl)`
    and `WeightsMappedOk` holds: equals `(readU16LE tbl (2*idx)).toBitVec`! -/
theorem weights_read16_eq_readU16LE {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {relOff : Nat} {tbl : ByteArray}
    (hwt : WeightsMappedOk L m wBase srv.bundleBytes.size)
    (hAt : BytesAt (baBytes srv.bundleBytes) relOff (baBytes tbl))
    {byteOff : Nat} (hFit : byteOff + 2 ≤ tbl.size) :
    m.read16 (wBase + BitVec.ofNat 64 (relOff + byteOff)) = (readU16LE tbl byteOff).toBitVec := by
  have hLen := hAt.1
  rw [baBytes_length, baBytes_length] at hLen
  have h0 : m.read8 (wBase + BitVec.ofNat 64 (relOff + byteOff)) =
      (tbl[byteOff]'(by omega)).toBitVec := by
    rw [hwt.wtBytes (relOff + byteOff) (by omega)]
    have h1 := hAt.2 byteOff (by rw [baBytes_length]; omega)
    rw [h1]; simp only [baBytes, List.getElem_map, Array.getElem_toList]
    apply BitVec.eq_of_toNat_eq
    have hlt := (tbl[byteOff]'(by omega)).toBitVec.isLt
    simp only [BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
    exact Nat.mod_eq_of_lt hlt
  have h1 : m.read8 (wBase + BitVec.ofNat 64 (relOff + byteOff) + 1#64) =
      (tbl[byteOff + 1]'(by omega)).toBitVec := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat,
        show relOff + byteOff + 1 = relOff + (byteOff + 1) by omega]
    rw [hwt.wtBytes (relOff + (byteOff + 1)) (by omega)]
    have h2 := hAt.2 (byteOff + 1) (by rw [baBytes_length]; omega)
    rw [h2]; simp only [baBytes, List.getElem_map, Array.getElem_toList]
    apply BitVec.eq_of_toNat_eq
    have hlt := (tbl[byteOff + 1]'(by omega)).toBitVec.isLt
    simp only [BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
    exact Nat.mod_eq_of_lt hlt
  unfold Mem.read16 readU16LE
  rw [BitVec.add_zero, h0, h1]
  simp only [show byteOff < tbl.size by omega, show byteOff + 1 < tbl.size by omega, ↓reduceDIte]
  have hJoin : ∀ (b0 b1 : UInt8), (b1.toBitVec ++ b0.toBitVec) = (b0.toUInt16 ||| (b1.toUInt16 <<< 8)).toBitVec := by
    intro b0 b1
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16, BitVec.getLsbD_append]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp
    | _ + 16 => omega
  exact hJoin _ _

/-- Bridge `fn_pack_embed_decode_spec` postcondition → `m'.readBytes xBufA xDecBytes = surfaceToBytes (packEmbedDecode ...)`. -/
theorem packEmbedDecode_mem_eq {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m m' : Arm64.Memory} {wBase : BitVec 64} {tokenId : Nat}
    (htok : tokenId < spec.vocabSize)
    (hwt : WeightsMappedOk P.L m wBase srv.bundleBytes.size)
    (hAct : ∀ d < spec.hiddenSize,
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.xBufAOff + BitVec.ofNat 64 (64 * d)) =
        m.read16 (wBase + BitVec.ofNat 64 (P.L.bundle.embedRelOff + tokenId * (2 * spec.hiddenSize) + 2 * d)))
    (hPad : ∀ d < spec.hiddenSize, ∀ b, 2 ≤ b → b < 64 →
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.xBufAOff + BitVec.ofNat 64 (64 * d + b)) = 0#8) :
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.xBufAOff) P.L.bundle.bss.xDecBytes =
      surfaceToBytes (packEmbedDecode spec.embedTable spec.hiddenSize tokenId) := by
  have hXD := P.hBssFields.2.2.2.2.2.1
  have hEmbSz := specValid_embedSize P.specValid
  have hEmbCl := specValid_embedClean P.specValid
  rw [hXD]; unfold packEmbedDecode
  refine readBytes_eq_surfaceToBytes_of_coords (d := { c := spec.hiddenSize, h := 1, w := 1 })
    Nat.zero_lt_one Nat.zero_lt_one ?_ ?_
  · intro ch r col
    have hchLt : ch.val < spec.hiddenSize := ch.isLt
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    have hc0 : col.val = 0 := Nat.lt_one_iff.mp col.isLt
    have hRow64 : llmSurfRow 1 = 64 := by decide
    have hPl64 : llmSurfPlane 1 1 = 64 := by decide
    simp only [hr0, hc0, hRow64, hPl64, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    rw [show ch.val * 64 = 64 * ch.val by omega, hAct ch.val hchLt]
    have hMulC1 : tokenId * (2 * spec.hiddenSize) = 2 * (tokenId * spec.hiddenSize) := by
      rw [← Nat.mul_assoc, Nat.mul_comm tokenId 2, Nat.mul_assoc]
    have hMulC2 : tokenId * (spec.hiddenSize * 2) = 2 * (tokenId * spec.hiddenSize) := by
      rw [Nat.mul_comm spec.hiddenSize 2, hMulC1]
    have hFit : tokenId * (2 * spec.hiddenSize) + 2 * ch.val + 2 ≤ spec.embedTable.size := by
      have hmul : (tokenId + 1) * (spec.hiddenSize * 2) ≤ spec.vocabSize * (spec.hiddenSize * 2) :=
        Nat.mul_le_mul_right _ htok
      rw [Nat.add_mul, Nat.one_mul] at hmul; rw [hEmbSz, Nat.mul_assoc]; omega
    rw [show P.L.bundle.embedRelOff + tokenId * (2 * spec.hiddenSize) + 2 * ch.val =
      P.L.bundle.embedRelOff + (tokenId * (2 * spec.hiddenSize) + 2 * ch.val) by omega]
    rw [weights_read16_eq_readU16LE hwt P.L.embed_at hFit]
    have hIdx : tokenId * spec.hiddenSize + ch.val < spec.embedTable.size / 2 := by omega
    have hCl := hEmbCl.2 (tokenId * spec.hiddenSize + ch.val) hIdx
    have hCan := canonicalizeNegZeroU16_of_clean hCl.1 hCl.2
    rw [show 2 * (tokenId * spec.hiddenSize + ch.val) = tokenId * (spec.hiddenSize * 2) + 2 * ch.val by omega] at hCan
    rw [show tokenId * (2 * spec.hiddenSize) + 2 * ch.val = tokenId * (spec.hiddenSize * 2) + 2 * ch.val by omega, hCan]
  · intro ch hch r hr b hb1 hb2
    dsimp only at hch hr hb1 hb2
    have hr0 : r = 0 := by omega
    have hRow64 : llmSurfRow 1 = 64 := by decide
    have hPl64 : llmSurfPlane 1 1 = 64 := by decide
    simp only [hr0, hRow64, hPl64, Nat.zero_mul, Nat.add_zero] at hb2 ⊢
    rw [show ch * 64 = 64 * ch by omega]
    exact hPad ch hch b hb1 hb2

/-- Bridge `fn_pack_rope_decode_spec` postcondition → `cosScratch` and `sinScratch` match `packRoPEDecode`. -/
theorem packRoPEDecode_mem_eq {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m m' : Arm64.Memory} {wBase : BitVec 64} {pos : Nat}
    (hpos : pos < spec.ctxLen)
    (hwt : WeightsMappedOk P.L m wBase srv.bundleBytes.size)
    (hAct : ∀ j < spec.headDim / 2,
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.cosScratchOff + BitVec.ofNat 64 (64 * j)) =
        m.read16 (wBase + BitVec.ofNat 64 P.L.bundle.cosRelOff + BitVec.ofNat 64 (2 * (pos * (spec.headDim / 2)) + 2 * j)) ∧
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.sinScratchOff + BitVec.ofNat 64 (64 * j)) =
        m.read16 (wBase + BitVec.ofNat 64 P.L.bundle.sinRelOff + BitVec.ofNat 64 (2 * (pos * (spec.headDim / 2)) + 2 * j)))
    (hPad : ∀ j < spec.headDim / 2, ∀ b, 2 ≤ b → b < 64 →
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.cosScratchOff + BitVec.ofNat 64 (64 * j + b)) = 0#8 ∧
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.sinScratchOff + BitVec.ofNat 64 (64 * j + b)) = 0#8) :
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes =
      surfaceToBytes (packRoPEDecode spec.cosTable spec.sinTable pos spec.headDim).1 ∧
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes =
      surfaceToBytes (packRoPEDecode spec.cosTable spec.sinTable pos spec.headDim).2 := by
  have hRD := P.hBssFields.2.2.2.2.2.2.2.1
  have hHhdPos : 0 < spec.headDim / 2 := by
    have h1 := specValid_headDimPos P.specValid; have h2 := specValid_headDimEven P.specValid; omega
  have hCosSz := specValid_cosSize P.specValid
  have hSinSz := specValid_sinSize P.specValid
  have hCosCl := specValid_cosClean P.specValid
  have hSinCl := specValid_sinClean P.specValid
  have hOne : ∀ (dstOff relOff : Nat) (tbl : ByteArray),
      BytesAt (baBytes srv.bundleBytes) relOff (baBytes tbl) →
      tbl.size = spec.ctxLen * (spec.headDim / 2) * 2 →
      fp16TableClean tbl →
      (∀ j < spec.headDim / 2,
        m'.read16 (llmBssAddr P.L dstOff + BitVec.ofNat 64 (64 * j)) =
          m.read16 (wBase + BitVec.ofNat 64 relOff + BitVec.ofNat 64 (2 * (pos * (spec.headDim / 2)) + 2 * j))) →
      (∀ j < spec.headDim / 2, ∀ b, 2 ≤ b → b < 64 →
        m'.read8 (llmBssAddr P.L dstOff + BitVec.ofNat 64 (64 * j + b)) = 0#8) →
      m'.readBytes (llmBssAddr P.L dstOff) P.L.bundle.bss.ropeDecBytes =
        surfaceToBytes (packRoPETableDecode tbl pos spec.headDim) := by
    intro dstOff relOff tbl hAt hSz hCl hA hP
    rw [hRD]; unfold packRoPETableDecode
    refine readBytes_eq_surfaceToBytes_of_coords (d := { c := 1, h := spec.headDim / 2, w := 1 })
      hHhdPos Nat.zero_lt_one ?_ ?_
    · intro ch r col
      have hch0 : ch.val = 0 := Nat.lt_one_iff.mp ch.isLt
      have hrLt : r.val < spec.headDim / 2 := r.isLt
      have hcol0 : col.val = 0 := Nat.lt_one_iff.mp col.isLt
      have hRow64 : llmSurfRow 1 = 64 := by decide
      simp only [hch0, hcol0, hRow64, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rw [show r.val * 64 = 64 * r.val by omega, hA r.val hrLt, BitVec.add_assoc, bv64_add_ofNat]
      have hFit : 2 * (pos * (spec.headDim / 2)) + 2 * r.val + 2 ≤ tbl.size := by
        have hmul : (pos + 1) * (spec.headDim / 2) ≤ spec.ctxLen * (spec.headDim / 2) :=
          Nat.mul_le_mul_right _ hpos
        rw [Nat.add_mul, Nat.one_mul] at hmul; rw [hSz]; omega
      rw [weights_read16_eq_readU16LE hwt hAt hFit]
      have hIdx : pos * (spec.headDim / 2) + r.val < tbl.size / 2 := by omega
      have hC := hCl.2 (pos * (spec.headDim / 2) + r.val) hIdx
      have hCan := canonicalizeNegZeroU16_of_clean hC.1 hC.2
      rw [show 2 * (pos * (spec.headDim / 2)) + 2 * r.val = 2 * (pos * (spec.headDim / 2) + r.val) by omega, hCan]
    · intro ch hch r hr b hb1 hb2
      dsimp only at hch hr hb1 hb2
      have hch0 : ch = 0 := by omega
      have hRow64 : llmSurfRow 1 = 64 := by decide
      simp only [hch0, hRow64, Nat.zero_mul, Nat.zero_add] at hb2 ⊢
      rw [show r * 64 = 64 * r by omega]
      exact hP r hr b hb1 hb2
  exact ⟨hOne _ _ spec.cosTable P.L.cos_at hCosSz hCosCl (fun j hj => (hAct j hj).1) (fun j hj b h1 h2 => (hPad j hj b h1 h2).1),
         hOne _ _ spec.sinTable P.L.sin_at hSinSz hSinCl (fun j hj => (hAct j hj).2) (fun j hj b h1 h2 => (hPad j hj b h1 h2).2)⟩

/-- Bridge `fn_fill_decode_mask_spec` postcondition → `maskScratch` matches `fillDecodeMask`. -/
theorem fillDecodeMask_mem_eq {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m' : Arm64.Memory} {pos : Nat}
    (hAct : ∀ c < spec.ctxLen,
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.maskScratchOff + BitVec.ofNat 64 (2 * c)) =
        if pos ≤ c ∧ c < spec.ctxLen - 1 then spec.maskFP16.toBitVec else 0#16)
    (hPad : ∀ b, 2 * spec.ctxLen ≤ b → b < P.L.bundle.bss.maskDecBytes →
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.maskScratchOff + BitVec.ofNat 64 b) = 0#8) :
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskDecBytes =
      surfaceToBytes (fillDecodeMask pos spec.ctxLen spec.maskFP16) := by
  have hMD := P.hBssFields.2.2.2.2.2.2.2.2.2.1
  have hCtxPos : 0 < spec.ctxLen := by have := specValid_ctxGe2 P.specValid; omega
  have hMCl := specValid_maskClean P.specValid
  have hMCan : canonicalizeNegZeroU16 spec.maskFP16 = spec.maskFP16 :=
    canonicalizeNegZeroU16_of_clean hMCl.1 hMCl.2
  rw [hMD]; unfold fillDecodeMask
  refine readBytes_eq_surfaceToBytes_of_coords (d := { c := 1, h := 1, w := spec.ctxLen })
    Nat.zero_lt_one hCtxPos ?_ ?_
  · intro ch r col
    have hch0 : ch.val = 0 := Nat.lt_one_iff.mp ch.isLt
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    have hcolLt : col.val < spec.ctxLen := col.isLt
    simp only [hch0, hr0, Nat.zero_mul, Nat.zero_add, hMCan]
    rw [hAct col.val hcolLt]
    by_cases hc : pos ≤ col.val ∧ col.val < spec.ctxLen - 1
    · simp [hc, show col.val + 1 < spec.ctxLen by omega]
    · simp [hc, show ¬(pos ≤ col.val ∧ col.val + 1 < spec.ctxLen) by omega]
  · intro ch hch r hr b hb1 hb2
    dsimp only at hch hr hb1 hb2
    have hch0 : ch = 0 := by omega
    have hr0 : r = 0 := by omega
    simp only [hch0, hr0, Nat.zero_mul, Nat.zero_add]
    have hMD' : P.L.bundle.bss.maskDecBytes = llmSurfRow spec.ctxLen := by
      rw [hMD]; unfold llmSurfSpan llmSurfPlane; simp
    exact hPad b hb1 (by rw [hMD']; exact hb2)

/-- Bridge `fn_pack_embed_prefill_spec` postcondition → `xBufA` matches `packEmbedPrefill`. -/
theorem packEmbedPrefill_mem_eq {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m m' : Arm64.Memory} {wBase : BitVec 64} {tokens : List UInt32}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hLen : tokens.length = spec.prefillLen)
    (hToks : ∀ t (ht : t < tokens.length), (tokens[t]'ht).toNat < spec.vocabSize)
    (hwt : WeightsMappedOk P.L m wBase srv.bundleBytes.size)
    (hAct : ∀ t (ht : t < spec.prefillLen), ∀ d < spec.hiddenSize,
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.xBufAOff + BitVec.ofNat 64 (d * llmSurfRow spec.prefillLen + 2 * t)) =
        m.read16 (wBase + BitVec.ofNat 64 (P.L.bundle.embedRelOff + (tokens[t]'(hLen.symm ▸ ht)).toNat * (2 * spec.hiddenSize) + 2 * d)))
    (hPad : ∀ d < spec.hiddenSize, ∀ b, 2 * spec.prefillLen ≤ b → b < llmSurfRow spec.prefillLen →
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.xBufAOff + BitVec.ofNat 64 (d * llmSurfRow spec.prefillLen + b)) = 0#8) :
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.xBufAOff) P.L.bundle.bss.xPreBytes =
      surfaceToBytes (packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray) := by
  have hXP : P.L.bundle.bss.xPreBytes = llmSurfSpan spec.hiddenSize 1 spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.1, hHasPre]; rfl
  have hPrePos : 0 < spec.prefillLen := by
    have hPre := specValid_prefillCond P.specValid
    have hEmp : spec.prefillChunks.isEmpty = false := by revert hHasPre; cases spec.prefillChunks.isEmpty <;> decide
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hPre; omega
  have hEmbSz := specValid_embedSize P.specValid
  have hEmbCl := specValid_embedClean P.specValid
  rw [hXP]; unfold packEmbedPrefill
  have hSzEq : tokens.toArray.size = spec.prefillLen := by simpa using hLen
  have hEq : llmSurfSpan spec.hiddenSize 1 spec.prefillLen = llmSurfSpan spec.hiddenSize 1 tokens.toArray.size := by
    rw [hSzEq]
  rw [hEq]
  refine readBytes_eq_surfaceToBytes_of_coords (d := { c := spec.hiddenSize, h := 1, w := tokens.toArray.size })
    Nat.zero_lt_one (by rw [hSzEq]; exact hPrePos) ?_ ?_
  · intro ch r col
    have hchLt : ch.val < spec.hiddenSize := ch.isLt
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    have hcolLt' : col.val < tokens.toArray.size := col.isLt
    have hPlEq : llmSurfPlane 1 tokens.toArray.size = llmSurfRow spec.prefillLen := by
      rw [hSzEq]; unfold llmSurfPlane; simp
    simp only [hr0, Nat.zero_mul, Nat.add_zero, hPlEq]
    have hcolLt : col.val < spec.prefillLen := by omega
    rw [hAct col.val hcolLt ch.val hchLt]
    have hTokLt := hToks col.val (by omega)
    have hMulC1 : (tokens[col.val]'(by omega)).toNat * (2 * spec.hiddenSize) =
        2 * ((tokens[col.val]'(by omega)).toNat * spec.hiddenSize) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
    have hMulC2 : (tokens[col.val]'(by omega)).toNat * (spec.hiddenSize * 2) =
        2 * ((tokens[col.val]'(by omega)).toNat * spec.hiddenSize) := by
      rw [Nat.mul_comm spec.hiddenSize 2, hMulC1]
    have hFit : (tokens[col.val]'(by omega)).toNat * (2 * spec.hiddenSize) + 2 * ch.val + 2 ≤ spec.embedTable.size := by
      have hmul : ((tokens[col.val]'(by omega)).toNat + 1) * (spec.hiddenSize * 2) ≤ spec.vocabSize * (spec.hiddenSize * 2) :=
        Nat.mul_le_mul_right _ hTokLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; rw [hEmbSz, Nat.mul_assoc]; omega
    rw [show P.L.bundle.embedRelOff + (tokens[col.val]'(by omega)).toNat * (2 * spec.hiddenSize) + 2 * ch.val =
      P.L.bundle.embedRelOff + ((tokens[col.val]'(by omega)).toNat * (2 * spec.hiddenSize) + 2 * ch.val) by omega]
    rw [weights_read16_eq_readU16LE hwt P.L.embed_at hFit]
    have hIdx : (tokens[col.val]'(by omega)).toNat * spec.hiddenSize + ch.val < spec.embedTable.size / 2 := by omega
    have hC := hEmbCl.2 ((tokens[col.val]'(by omega)).toNat * spec.hiddenSize + ch.val) hIdx
    have hCan := canonicalizeNegZeroU16_of_clean hC.1 hC.2
    simp only [List.getElem_toArray]
    rw [show 2 * ((tokens[col.val]'(by omega)).toNat * spec.hiddenSize + ch.val) =
      (tokens[col.val]'(by omega)).toNat * (spec.hiddenSize * 2) + 2 * ch.val by omega] at hCan
    rw [show (tokens[col.val]'(by omega)).toNat * (2 * spec.hiddenSize) + 2 * ch.val =
      (tokens[col.val]'(by omega)).toNat * (spec.hiddenSize * 2) + 2 * ch.val by omega, hCan]
  · intro ch hch r hr b hb1 hb2
    dsimp only at hch hr hb1 hb2
    have hr0 : r = 0 := by omega
    have hPlEq : llmSurfPlane 1 tokens.toArray.size = llmSurfRow spec.prefillLen := by
      rw [hSzEq]; unfold llmSurfPlane; simp
    simp only [hr0, Nat.zero_mul, Nat.add_zero, hPlEq]
    exact hPad ch hch b (by rw [← hSzEq]; exact hb1) (by rw [← hSzEq]; exact hb2)

/-- Bridge `fn_pack_rope_prefill_spec` postcondition → `cosScratch` and `sinScratch` match `packRoPEPrefill`. -/
theorem packRoPEPrefill_mem_eq {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m m' : Arm64.Memory} {wBase : BitVec 64} {p0 : Nat}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hPosFit : p0 + spec.prefillLen ≤ spec.ctxLen)
    (hwt : WeightsMappedOk P.L m wBase srv.bundleBytes.size)
    (hAct : ∀ t < spec.prefillLen, ∀ j < spec.headDim / 2,
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.cosScratchOff + BitVec.ofNat 64 (j * llmSurfRow spec.prefillLen + 2 * t)) =
        m.read16 (wBase + BitVec.ofNat 64 P.L.bundle.cosRelOff + BitVec.ofNat 64 (2 * ((p0 + t) * (spec.headDim / 2)) + 2 * j)) ∧
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.sinScratchOff + BitVec.ofNat 64 (j * llmSurfRow spec.prefillLen + 2 * t)) =
        m.read16 (wBase + BitVec.ofNat 64 P.L.bundle.sinRelOff + BitVec.ofNat 64 (2 * ((p0 + t) * (spec.headDim / 2)) + 2 * j)))
    (hPad : ∀ j < spec.headDim / 2, ∀ b, 2 * spec.prefillLen ≤ b → b < llmSurfRow spec.prefillLen →
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.cosScratchOff + BitVec.ofNat 64 (j * llmSurfRow spec.prefillLen + b)) = 0#8 ∧
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.sinScratchOff + BitVec.ofNat 64 (j * llmSurfRow spec.prefillLen + b)) = 0#8) :
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes =
      surfaceToBytes (packRoPEPrefill spec.cosTable spec.sinTable p0 spec.prefillLen spec.headDim).1 ∧
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes =
      surfaceToBytes (packRoPEPrefill spec.cosTable spec.sinTable p0 spec.prefillLen spec.headDim).2 := by
  have hRP : P.L.bundle.bss.ropePreBytes = llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.1, hHasPre]; rfl
  have hPrePos : 0 < spec.prefillLen := by
    have hPre := specValid_prefillCond P.specValid
    have hEmp : spec.prefillChunks.isEmpty = false := by revert hHasPre; cases spec.prefillChunks.isEmpty <;> decide
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hPre; omega
  have hHhdPos : 0 < spec.headDim / 2 := by
    have h1 := specValid_headDimPos P.specValid; have h2 := specValid_headDimEven P.specValid; omega
  have hCosSz := specValid_cosSize P.specValid
  have hSinSz := specValid_sinSize P.specValid
  have hCosCl := specValid_cosClean P.specValid
  have hSinCl := specValid_sinClean P.specValid
  have hOne : ∀ (dstOff relOff : Nat) (tbl : ByteArray),
      BytesAt (baBytes srv.bundleBytes) relOff (baBytes tbl) →
      tbl.size = spec.ctxLen * (spec.headDim / 2) * 2 →
      fp16TableClean tbl →
      (∀ t < spec.prefillLen, ∀ j < spec.headDim / 2,
        m'.read16 (llmBssAddr P.L dstOff + BitVec.ofNat 64 (j * llmSurfRow spec.prefillLen + 2 * t)) =
          m.read16 (wBase + BitVec.ofNat 64 relOff + BitVec.ofNat 64 (2 * ((p0 + t) * (spec.headDim / 2)) + 2 * j))) →
      (∀ j < spec.headDim / 2, ∀ b, 2 * spec.prefillLen ≤ b → b < llmSurfRow spec.prefillLen →
        m'.read8 (llmBssAddr P.L dstOff + BitVec.ofNat 64 (j * llmSurfRow spec.prefillLen + b)) = 0#8) →
      m'.readBytes (llmBssAddr P.L dstOff) P.L.bundle.bss.ropePreBytes =
        surfaceToBytes (packRoPETablePrefill tbl p0 spec.prefillLen spec.headDim) := by
    intro dstOff relOff tbl hAt hSz hCl hA hP
    rw [hRP]; unfold packRoPETablePrefill
    refine readBytes_eq_surfaceToBytes_of_coords (d := { c := 1, h := spec.headDim / 2, w := spec.prefillLen })
      hHhdPos hPrePos ?_ ?_
    · intro ch r col
      have hch0 : ch.val = 0 := Nat.lt_one_iff.mp ch.isLt
      have hrLt : r.val < spec.headDim / 2 := r.isLt
      have hcolLt : col.val < spec.prefillLen := col.isLt
      simp only [hch0, Nat.zero_mul, Nat.zero_add]
      rw [hA col.val hcolLt r.val hrLt, BitVec.add_assoc, bv64_add_ofNat]
      have hFit : 2 * ((p0 + col.val) * (spec.headDim / 2)) + 2 * r.val + 2 ≤ tbl.size := by
        have hmul : (p0 + col.val + 1) * (spec.headDim / 2) ≤ spec.ctxLen * (spec.headDim / 2) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; rw [hSz]; omega
      rw [weights_read16_eq_readU16LE hwt hAt hFit]
      have hIdx : (p0 + col.val) * (spec.headDim / 2) + r.val < tbl.size / 2 := by omega
      have hC := hCl.2 ((p0 + col.val) * (spec.headDim / 2) + r.val) hIdx
      have hCan := canonicalizeNegZeroU16_of_clean hC.1 hC.2
      rw [show 2 * ((p0 + col.val) * (spec.headDim / 2)) + 2 * r.val =
        2 * ((p0 + col.val) * (spec.headDim / 2) + r.val) by omega, hCan]
    · intro ch hch r hr b hb1 hb2
      dsimp only at hch hr hb1 hb2
      have hch0 : ch = 0 := by omega
      simp only [hch0, Nat.zero_mul, Nat.zero_add]
      exact hP r hr b hb1 hb2
  exact ⟨hOne _ _ spec.cosTable P.L.cos_at hCosSz hCosCl (fun t ht j hj => (hAct t ht j hj).1) (fun j hj b h1 h2 => (hPad j hj b h1 h2).1),
         hOne _ _ spec.sinTable P.L.sin_at hSinSz hSinCl (fun t ht j hj => (hAct t ht j hj).2) (fun j hj b h1 h2 => (hPad j hj b h1 h2).2)⟩

/-- Bridge `fn_fill_prefill_mask_spec` postcondition → `maskScratch` matches `fillPrefillMask`. -/
theorem fillPrefillMask_mem_eq {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m' : Arm64.Memory} {p0 : Nat}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hAct : ∀ r < spec.prefillLen, ∀ c < spec.ctxLen,
      m'.read16 (llmBssAddr P.L P.L.bundle.bss.maskScratchOff + BitVec.ofNat 64 (r * llmSurfRow spec.ctxLen + 2 * c)) =
        if (p0 ≤ c ∧ c < spec.ctxLen - spec.prefillLen) ∨ spec.ctxLen - spec.prefillLen + r + 1 ≤ c
        then spec.maskFP16.toBitVec else 0#16)
    (hPad : ∀ r < spec.prefillLen, ∀ b, 2 * spec.ctxLen ≤ b → b < llmSurfRow spec.ctxLen →
      m'.read8 (llmBssAddr P.L P.L.bundle.bss.maskScratchOff + BitVec.ofNat 64 (r * llmSurfRow spec.ctxLen + b)) = 0#8) :
    m'.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskPreBytes =
      surfaceToBytes (fillPrefillMask p0 spec.prefillLen spec.ctxLen spec.maskFP16) := by
  have hMP : P.L.bundle.bss.maskPreBytes = llmSurfSpan 1 spec.prefillLen spec.ctxLen := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.2.2, hHasPre]; rfl
  have hPrePos : 0 < spec.prefillLen := by
    have hPre := specValid_prefillCond P.specValid
    have hEmp : spec.prefillChunks.isEmpty = false := by revert hHasPre; cases spec.prefillChunks.isEmpty <;> decide
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hPre; omega
  have hCtxPos : 0 < spec.ctxLen := by have := specValid_ctxGe2 P.specValid; omega
  have hMCl := specValid_maskClean P.specValid
  have hMCan : canonicalizeNegZeroU16 spec.maskFP16 = spec.maskFP16 :=
    canonicalizeNegZeroU16_of_clean hMCl.1 hMCl.2
  rw [hMP]; unfold fillPrefillMask
  refine readBytes_eq_surfaceToBytes_of_coords (d := { c := 1, h := spec.prefillLen, w := spec.ctxLen })
    hPrePos hCtxPos ?_ ?_
  · intro ch r col
    have hch0 : ch.val = 0 := Nat.lt_one_iff.mp ch.isLt
    have hrLt : r.val < spec.prefillLen := r.isLt
    have hcolLt : col.val < spec.ctxLen := col.isLt
    simp only [hch0, Nat.zero_mul, Nat.zero_add, hMCan]
    rw [hAct r.val hrLt col.val hcolLt]
    by_cases hc : (p0 ≤ col.val ∧ col.val < spec.ctxLen - spec.prefillLen) ∨
        spec.ctxLen - spec.prefillLen + r.val + 1 ≤ col.val
    · rcases hc with ⟨h1, h2⟩ | h3
      · simp [h1, h2]
      · simp [h3]
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hc, ↓reduceIte]; rfl
  · intro ch hch r hr b hb1 hb2
    dsimp only at hch hr hb1 hb2
    have hch0 : ch = 0 := by omega
    simp only [hch0, Nat.zero_mul, Nat.zero_add]
    exact hPad r hr b hb1 hb2


end Vane.Proofs.Elf.LlmSurfaceBridge
