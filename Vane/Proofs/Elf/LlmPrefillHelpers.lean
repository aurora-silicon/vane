module


import all Vane.Proofs.Elf.LlmStepRules
import Vane.Proofs.Elf.LlmSurfaceBridge
import Vane.Proofs.Elf.ServerInv
public import Vane.Proofs.Elf.LlmTopKProps
public import Vane.Proofs.Elf.LlmPlanRodata
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmSurfaceBridgeBase
import Vane.Proofs.Elf.LlmSurfaceBridgeKv

public section

/-!
# Prefill KV-Update Bridges and Token Validation (`Vane.Proofs.Elf.LlmPrefill`)

Pure surface and prefill KV-update memory bridges, plus the token-bounds
validation loop: `writeKVPrefillBlock_canonicalize`,
`llmSlotMatchesMem_after_writeKVPrefill`, and `prefill_val_tok_loop_run`.
-/

namespace Vane.Proofs.Elf.LlmPrefill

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
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore

theorem writeKVPrefillBlock_canonicalize (cache newKV : Machine.Surface UInt16)
    (p0 prefillLen numKVHeads cacheSlots headDim : Nat) :
    writeKVPrefillBlock cache (canonicalizeNegZeroSurface newKV) p0 prefillLen numKVHeads cacheSlots headDim =
      writeKVPrefillBlock cache newKV p0 prefillLen numKVHeads cacheSlots headDim := by
  unfold writeKVPrefillBlock
  split
  · rfl
  · dsimp only
    congr 1
    funext h r col
    split
    · split
      · unfold elem canonicalizeNegZeroSurface
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
        cases newKV[surfOffset { c := numKVHeads, h := prefillLen, w := headDim } h.val (r.val - p0) col.val / 2]? with
        | none => rfl
        | some o =>
          cases o with
          | none => rfl
          | some u =>
            dsimp only [Option.map_some, Option.getD_some, canonicalizeNegZeroU16]
            split <;> rfl
      · rfl
    · rfl

set_option maxHeartbeats 500000 in
theorem llmSlotMatchesMem_after_writeKVPrefill {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m0 m1 : Arm64.Memory} {slotIdx p0 layerStart layerCount : Nat}
    {kCache vCache outs : Array (Machine.Surface UInt16)}
    (hs : slotIdx < spec.maxSlots)
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hP0Fit : p0 + spec.prefillLen ≤ spec.ctxLen)
    (hLayerBnd : layerStart + layerCount ≤ spec.numLayers)
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers)
    (hkDims : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl)))
    (hvDims : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl)))
    (hkClean : ∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl)))
    (hvClean : ∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl)))
    (hkMem0 : ∀ l (hl : l < spec.numLayers),
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)))
    (hvMem0 : ∀ l (hl : l < spec.numLayers),
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)))
    (hOutsSz : outs.size = 1 + 2 * layerCount)
    (hOutsDims : ∀ si (hsi : si < 2 * layerCount),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim } (outs[1 + si]'(by omega)))
    (hOutsNN : ∀ si (hsi : si < 2 * layerCount), firstNaNInSurface (outs[1 + si]'(by omega)) = none)
    (hKvNewMem : ∀ si (hsi : si < 2 * layerCount),
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
        P.L.bundle.bss.kvNewPreBytes =
        surfaceToBytes (canonicalizeNegZeroSurface (outs[1 + si]'(by omega))))
    (hWrite :
      let kvSlotBase := llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
      let persistPlaneBytes := (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes
      let prefillNewPlaneBytes := spec.prefillLen * P.L.bundle.bss.kvRowBytes
      if p0 < spec.ctxLen - 1 then
        let copyBytes := min spec.prefillLen ((spec.ctxLen - 1) - p0) * P.L.bundle.bss.kvRowBytes
        (∀ si < 2 * layerCount, ∀ h < spec.numKVHeads, ∀ b < copyBytes,
          m1.read8 (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * P.L.bundle.bss.kvPersistBytes) +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes + h * persistPlaneBytes + b)) =
          m0.read8 (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvNewPreBytes + h * prefillNewPlaneBytes + b))) ∧
        (∀ a, (∀ si < 2 * layerCount, ∀ h < spec.numKVHeads, ∀ b < copyBytes,
          a ≠ kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * P.L.bundle.bss.kvPersistBytes) +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes + h * persistPlaneBytes + b)) →
          m1.read8 a = m0.read8 a)
      else m1 = m0) :
    let res := applyPrefillKVUpdatesAux spec outs p0 layerStart 0 layerCount kCache vCache
    res.1.size = spec.numLayers ∧ res.2.size = spec.numLayers ∧
    (∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
        (res.1[l]'(by rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz).1]; exact hl)) ∧
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
        (res.2[l]'(by rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz).2]; exact hl)) ∧
      SurfaceClean
        (res.1[l]'(by rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz).1]; exact hl)) ∧
      SurfaceClean
        (res.2[l]'(by rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz).2]; exact hl)) ∧
      m1.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (res.1[l]'(by rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz).1]; exact hl)) ∧
      m1.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (res.2[l]'(by rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz).2]; exact hl))) := by
  have hPrePos : 0 < spec.prefillLen := by
    have hPre := specValid_prefillCond P.specValid
    have hEmp : spec.prefillChunks.isEmpty = false := by revert hHasPre; cases spec.prefillChunks.isEmpty <;> decide
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hPre; omega
  have hSz := applyPrefillKVUpdatesAux_size spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz
  have hProps := applyPrefillKVUpdatesAux_props spec outs p0 layerStart 0 layerCount kCache vCache hkSz hvSz
  have hRowEq : P.L.bundle.bss.kvRowBytes = llmSurfRow spec.headDim := P.hBssFields.1
  have hPersEq : P.L.bundle.bss.kvPersistBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim := P.hBssFields.2.1
  have hNewEq : P.L.bundle.bss.kvNewPreBytes = llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim := by
    rw [P.hBssFields.2.2.2.2.1, hHasPre]; rfl
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hPersPlaneEq : (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes = llmSurfPlane (spec.ctxLen - 1) spec.headDim := by
    rw [hRowEq]; rfl
  have hPrePlaneEq : spec.prefillLen * P.L.bundle.bss.kvRowBytes = llmSurfPlane spec.prefillLen spec.headDim := by
    rw [hRowEq]; rfl
  have hOneSurf : ∀ (l : Nat) (hl : l < spec.numLayers) (isV : Bool) (oldSf : Machine.Surface UInt16),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } oldSf →
      SurfaceClean oldSf →
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + if isV then 1 else 0) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes oldSf →
      let newSf := if layerStart ≤ l ∧ l < layerStart + layerCount then
          writeKVPrefillBlock oldSf (outs.getD (1 + (2 * (l - layerStart) + if isV then 1 else 0)) #[]) p0
            spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim
        else oldSf
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } newSf ∧
      SurfaceClean newSf ∧
      m1.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + if isV then 1 else 0) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes newSf := by
    intro l hl isV oldSf hOldD hOldC hOldM
    dsimp only
    let idx := 2 * l + if isV then 1 else 0
    have hInSlot := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl isV
    dsimp only at hInSlot
    by_cases hIn : layerStart ≤ l ∧ l < layerStart + layerCount
    · simp only [hIn]
      let si := 2 * (l - layerStart) + if isV then 1 else 0
      have hsi : si < 2 * layerCount := by cases isV <;> simp [si] <;> omega
      have hGetD : outs.getD (1 + si) #[] = outs[1 + si]'(by omega) := by
        simp [Array.getD, show 1 + si < outs.size by omega]
      have hDNew := hOutsDims si hsi
      have hNNNew := hOutsNN si hsi
      have hIdxEq : idx = 2 * layerStart + si := by
        cases isV <;> simp [idx, si] <;> omega
      have hNewD : SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
          (writeKVPrefillBlock oldSf (outs.getD (1 + si) #[]) p0 spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim) := by
        unfold writeKVPrefillBlock; split
        · exact hOldD
        · exact ⟨_, rfl⟩
      have hNewC : SurfaceClean
          (writeKVPrefillBlock oldSf (outs.getD (1 + si) #[]) p0 spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim) := by
        rw [hGetD]; exact LlmTopKProps.surfaceClean_writeKVPrefillBlock hOldC hNNNew p0 spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim
      refine ⟨hNewD, hNewC, ?_⟩
      rw [hGetD]
      by_cases hPLt : p0 < spec.ctxLen - 1
      · dsimp only at hWrite; simp only [hPLt, ↓reduceIte] at hWrite
        rcases hWrite with ⟨hWrEq, hWrOut⟩
        have hOldM' : m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
            idx * P.L.bundle.bss.kvPersistBytes)) (llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim) =
            surfaceToBytes oldSf := by rwa [← hPersEq]
        have hKvNewS' : m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
            (llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim) =
            surfaceToBytes (canonicalizeNegZeroSurface (outs[1 + si]'(by omega))) := by
          rw [← hNewEq]; exact hKvNewMem si hsi
        have hPersAddr : ∀ h r b,
            llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + idx * P.L.bundle.bss.kvPersistBytes) +
              BitVec.ofNat 64 (p0 * llmSurfRow spec.headDim + h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + (r * llmSurfRow spec.headDim + b)) =
            llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) +
              BitVec.ofNat 64 (2 * layerStart * P.L.bundle.bss.kvPersistBytes) +
              BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes +
                h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + (r * P.L.bundle.bss.kvRowBytes + b)) := fun h r b => by
          rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; congr 1
          rw [hIdxEq, Nat.add_mul, hPersPlaneEq, hRowEq]; omega
        have hNewAddr : ∀ h r b,
            llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes) +
              BitVec.ofNat 64 (h * llmSurfPlane spec.prefillLen spec.headDim + (r * llmSurfRow spec.headDim + b)) =
            llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff +
              BitVec.ofNat 64 (si * P.L.bundle.bss.kvNewPreBytes + h * (spec.prefillLen * P.L.bundle.bss.kvRowBytes) +
                (r * P.L.bundle.bss.kvRowBytes + b)) := fun h r b => by
          rw [llmBssAddr_add, llmBssAddr_add]; congr 1; rw [hPrePlaneEq, hRowEq]; omega
        conv => lhs; arg 3; rw [hPersEq]
        rw [← writeKVPrefillBlock_canonicalize]
        refine writeKVPrefillBlock_mem_eq (specValid_numKVHeadsPos P.specValid)
          (by have := specValid_ctxGe2 P.specValid; omega) (specValid_headDimPos P.specValid) hPrePos
          hOldD (surfaceHasDims_canonicalize hDNew) (surfaceClean_canonicalizeNegZeroSurface hNNNew)
          hOldM' hKvNewS' (fun h hh r hr b hb => ?_) (fun h hh r hr hOut b hb => ?_)
        · rw [hPersAddr h r b, hNewAddr h r b]
          have hRbLt : r * P.L.bundle.bss.kvRowBytes + b < min spec.prefillLen (spec.ctxLen - 1 - p0) * P.L.bundle.bss.kvRowBytes := by
            have h1 : (r + 1) * P.L.bundle.bss.kvRowBytes ≤ min spec.prefillLen (spec.ctxLen - 1 - p0) * P.L.bundle.bss.kvRowBytes :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; rw [hRowEq] at h1 ⊢; omega
          exact hWrEq si hsi h hh (r * P.L.bundle.bss.kvRowBytes + b) hRbLt
        · rw [llmBssAddr_add]
          refine hWrOut _ fun si' hsi' h' hh' b' hb' heq => ?_
          rw [llmBssAddr_add, llmBssAddr_add] at heq
          have hIdx'In := P.L.bssBounds.kvLayerSurface_in_slot slotIdx (layerStart + si' / 2) (by omega) (si' % 2 == 1)
          have hSi'Eq : 2 * (layerStart + si' / 2) + (if (si' % 2 == 1) = true then 1 else 0) = 2 * layerStart + si' := by
            by_cases hodd : si' % 2 = 1
            · simp [hodd]; omega
            · have hev : si' % 2 = 0 := by omega
              simp [hev]; omega
          dsimp only at hIdx'In; rw [hSi'Eq] at hIdx'In
          have hRowPos : 0 < llmSurfRow spec.headDim := by
            have h1 := alignUp64_ge (2 * spec.headDim); have h2 := specValid_headDimPos P.specValid
            unfold llmSurfRow; exact Nat.lt_of_lt_of_le (by omega) h1
          have hCopyRowsLe : p0 + min spec.prefillLen (spec.ctxLen - 1 - p0) ≤ spec.ctxLen - 1 := by omega
          have hOffL : h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + r * llmSurfRow spec.headDim + b <
              P.L.bundle.bss.kvPersistBytes := by
            rw [hPersEq]; unfold llmSurfSpan llmSurfPlane
            have h1 : (r + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - 1) * llmSurfRow spec.headDim :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (h + 1) * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) ≤
                spec.numKVHeads * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
          have hInPlR : p0 * llmSurfRow spec.headDim + b' < (spec.ctxLen - 1) * llmSurfRow spec.headDim := by
            have h1 : (p0 + min spec.prefillLen (spec.ctxLen - 1 - p0)) * llmSurfRow spec.headDim ≤
                (spec.ctxLen - 1) * llmSurfRow spec.headDim := Nat.mul_le_mul_right _ hCopyRowsLe
            rw [Nat.add_mul] at h1; rw [hRowEq] at hb'; omega
          have hOffR : p0 * P.L.bundle.bss.kvRowBytes + h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b' <
              P.L.bundle.bss.kvPersistBytes := by
            rw [hPersEq, hRowEq]; unfold llmSurfSpan llmSurfPlane
            have h2 : (h' + 1) * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) ≤
                spec.numKVHeads * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have hOffNe : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              idx * P.L.bundle.bss.kvPersistBytes +
              (h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + r * llmSurfRow spec.headDim + b) ≠
              P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              2 * layerStart * P.L.bundle.bss.kvPersistBytes +
              (si' * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes +
                h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b') := by
            intro hNat
            have hNat' : idx * P.L.bundle.bss.kvPersistBytes +
                (h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + r * llmSurfRow spec.headDim + b) =
                (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes +
                (h' * llmSurfPlane (spec.ctxLen - 1) spec.headDim + (p0 * llmSurfRow spec.headDim + b')) := by
              rw [hPersPlaneEq, hRowEq] at hNat; rw [Nat.add_mul (2 * layerStart) si' P.L.bundle.bss.kvPersistBytes]; omega
            have hSurfEq : idx = 2 * layerStart + si' := by
              by_cases hS : idx = 2 * layerStart + si'
              · exact hS
              · rcases Nat.lt_or_gt_of_ne hS with hlt | hgt
                · have hM : (idx + 1) * P.L.bundle.bss.kvPersistBytes ≤ (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM; omega
                · have hM : (2 * layerStart + si' + 1) * P.L.bundle.bss.kvPersistBytes ≤ idx * P.L.bundle.bss.kvPersistBytes :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM; rw [hPersPlaneEq, hRowEq] at hOffR; omega
            have hInSurf : h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + (r * llmSurfRow spec.headDim + b) =
                h' * llmSurfPlane (spec.ctxLen - 1) spec.headDim + (p0 * llmSurfRow spec.headDim + b') := by
              rw [hSurfEq] at hNat'; omega
            have hRLt : r * llmSurfRow spec.headDim + b < llmSurfPlane (spec.ctxLen - 1) spec.headDim := by
              unfold llmSurfPlane
              have h1 : (r + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - 1) * llmSurfRow spec.headDim :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1; omega
            have hHEq : h = h' := by
              by_cases hH : h = h'
              · exact hH
              · rcases Nat.lt_or_gt_of_ne hH with hlt | hgt
                · have hM : (h + 1) * llmSurfPlane (spec.ctxLen - 1) spec.headDim ≤ h' * llmSurfPlane (spec.ctxLen - 1) spec.headDim :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM; omega
                · have hM : (h' + 1) * llmSurfPlane (spec.ctxLen - 1) spec.headDim ≤ h * llmSurfPlane (spec.ctxLen - 1) spec.headDim :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM
                  have hInPlR' : p0 * llmSurfRow spec.headDim + b' < llmSurfPlane (spec.ctxLen - 1) spec.headDim := hInPlR
                  omega
            have hRowEq' : r * llmSurfRow spec.headDim + b = p0 * llmSurfRow spec.headDim + b' := by
              rw [hHEq] at hInSurf; omega
            rw [hRowEq] at hb'
            rcases hOut with hrLt | hrGe
            · have hM : (r + 1) * llmSurfRow spec.headDim ≤ p0 * llmSurfRow spec.headDim :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hM; omega
            · have hM : (p0 + min spec.prefillLen (spec.ctxLen - 1 - p0)) * llmSurfRow spec.headDim ≤
                  r * llmSurfRow spec.headDim := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul] at hM; omega
          exact llmBss_addr_ne_of_ne P.L (by dsimp only [idx]; omega) (by rw [Nat.add_mul] at hIdx'In; omega) hOffNe heq
      · dsimp only at hWrite; simp only [hPLt, ↓reduceIte] at hWrite
        rw [hWrite]; unfold writeKVPrefillBlock
        simp only [show p0 ≥ spec.ctxLen - 1 by omega, ↓reduceIte]; exact hOldM
    · simp only [hIn]
      refine ⟨hOldD, hOldC, ?_⟩
      change m1.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        idx * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes oldSf
      rw [← hOldM]
      by_cases hPLt : p0 < spec.ctxLen - 1
      · dsimp only at hWrite; simp only [hPLt, ↓reduceIte] at hWrite
        rcases hWrite with ⟨_, hWrOut⟩
        apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
        intro k hk1 _
        have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
        rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
        refine hWrOut _ fun si' hsi' h' hh' b' hb' heq => ?_
        rw [llmBssAddr_add, llmBssAddr_add] at heq
        have hIdx'In := P.L.bssBounds.kvLayerSurface_in_slot slotIdx (layerStart + si' / 2) (by omega) (si' % 2 == 1)
        have hSi'Eq : 2 * (layerStart + si' / 2) + (if (si' % 2 == 1) = true then 1 else 0) = 2 * layerStart + si' := by
          by_cases hodd : si' % 2 = 1
          · simp [hodd]; omega
          · have hev : si' % 2 = 0 := by omega
            simp [hev]; omega
        dsimp only at hIdx'In; rw [hSi'Eq] at hIdx'In
        have hCopyRowsLe : p0 + min spec.prefillLen (spec.ctxLen - 1 - p0) ≤ spec.ctxLen - 1 := by omega
        have hInPlR : p0 * llmSurfRow spec.headDim + b' < (spec.ctxLen - 1) * llmSurfRow spec.headDim := by
          have h1 : (p0 + min spec.prefillLen (spec.ctxLen - 1 - p0)) * llmSurfRow spec.headDim ≤
              (spec.ctxLen - 1) * llmSurfRow spec.headDim := Nat.mul_le_mul_right _ hCopyRowsLe
          rw [Nat.add_mul] at h1; rw [hRowEq] at hb'; omega
        have hOffR : p0 * P.L.bundle.bss.kvRowBytes + h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b' <
            P.L.bundle.bss.kvPersistBytes := by
          rw [hPersEq, hRowEq]; unfold llmSurfSpan llmSurfPlane
          have h2 : (h' + 1) * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) ≤
              spec.numKVHeads * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hIdxNe : idx ≠ 2 * layerStart + si' := by cases isV <;> simp [idx] <;> omega
        have hOffNe : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + idx * P.L.bundle.bss.kvPersistBytes + k ≠
            P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + 2 * layerStart * P.L.bundle.bss.kvPersistBytes +
            (si' * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes +
              h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b') := by
          intro hNat
          have hNat' : idx * P.L.bundle.bss.kvPersistBytes + k =
              (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes +
              (p0 * P.L.bundle.bss.kvRowBytes + h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b') := by
            rw [Nat.add_mul (2 * layerStart) si' P.L.bundle.bss.kvPersistBytes]; omega
          rcases Nat.lt_or_gt_of_ne hIdxNe with hlt | hgt
          · have hM : (idx + 1) * P.L.bundle.bss.kvPersistBytes ≤ (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hM; omega
          · have hM : (2 * layerStart + si' + 1) * P.L.bundle.bss.kvPersistBytes ≤ idx * P.L.bundle.bss.kvPersistBytes :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hM; omega
        exact llmBss_addr_ne_of_ne P.L (by dsimp only [idx]; omega) (by rw [Nat.add_mul] at hIdx'In; omega) hOffNe heq
      · dsimp only at hWrite; simp only [hPLt, ↓reduceIte] at hWrite; rw [hWrite]
  refine ⟨hSz.1, hSz.2, fun l hl => ?_⟩
  have hP := hProps l hl
  have hK := hOneSurf l hl false (kCache[l]'(hkSz.symm ▸ hl)) (hkDims l hl) (hkClean l hl) (by simpa using hkMem0 l hl)
  have hV := hOneSurf l hl true (vCache[l]'(hvSz.symm ▸ hl)) (hvDims l hl) (hvClean l hl) (by simpa using hvMem0 l hl)
  have hKeq : (applyPrefillKVUpdatesAux spec outs p0 layerStart 0 layerCount kCache vCache).1[l]'(by rw [hSz.1]; exact hl) =
      if layerStart ≤ l ∧ l < layerStart + layerCount then
        writeKVPrefillBlock (kCache[l]'(hkSz.symm ▸ hl)) (outs.getD (1 + (2 * (l - layerStart) + 0)) #[]) p0
          spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim
      else kCache[l]'(hkSz.symm ▸ hl) := by simpa using hP.1
  have hVeq : (applyPrefillKVUpdatesAux spec outs p0 layerStart 0 layerCount kCache vCache).2[l]'(by rw [hSz.2]; exact hl) =
      if layerStart ≤ l ∧ l < layerStart + layerCount then
        writeKVPrefillBlock (vCache[l]'(hvSz.symm ▸ hl)) (outs.getD (1 + (2 * (l - layerStart) + 1)) #[]) p0
          spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim
      else vCache[l]'(hvSz.symm ▸ hl) := by
    have h2 : ∀ n, 1 + (2 * n + 1) = 2 + 2 * n := fun n => by omega
    simpa [h2] using hP.2
  rw [hKeq, hVeq]
  exact ⟨hK.1, hV.1, hK.2.1, hV.2.1, by simpa using hK.2.2, by simpa using hV.2.2⟩

theorem prefill_val_tok_loop_run {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {vocabSize : Nat} (hVocabLt : vocabSize < 2 ^ 64)
    (toks : List UInt32) :
    ∀ {s : VaneState} {tr : List VaneEffect} {ptr : BitVec 64},
      toks.length < 2 ^ 64 →
      4 * toks.length < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 176 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 (.gpr 13#5) = ptr →
      s.cpu.readReg64 (.gpr 14#5) = BitVec.ofNat 64 toks.length →
      s.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 vocabSize →
      s.cpu.mem.canRead ptr (4 * toks.length) = true →
      (∀ i (hi : i < toks.length), s.cpu.mem.read32 (ptr + BitVec.ofNat 64 (4 * i)) = (toks[i]'hi).toBitVec) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 13#5 → r ≠ 14#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (if toks.any (fun t => decide (t.toNat ≥ vocabSize)) then
          s'.cpu.pc = pcAt 491
         else
          s'.cpu.pc = pcAt 183) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction toks with
  | nil =>
    intro s tr ptr _ _ hrun hpc hcode _ hx14 _ _ _ hcont
    refine ls_cbz_true 176 183 (.gpr 14#5) 0x1c#64 hrun hpc hcode (by simpa using hx14) ?_
    exact hcont _ (by simp [hrun]) rfl rfl rfl (fun _ _ _ _ => rfl) (by simp)
  | cons tok rest ih =>
    intro s tr ptr hLenLt h4Lt hrun hpc hcode hx13 hx14 hx15 hcr hMem hcont
    have hne0 : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hLenLt)] at this; simp at this
    have hcrSp := canRead_split_add (a := 4) (b := 4 * rest.length)
      (by rw [show 4 + 4 * rest.length = 4 * (tok :: rest).length by simp; omega]; exact hcr)
    have hTok0 : s.cpu.mem.read32 ptr = tok.toBitVec := by
      have h := hMem 0 (by simp); simpa using h
    have hTokZE : (tok.toBitVec.zeroExtend 64).toNat = tok.toNat := by
      have hlt : tok.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans tok.toBitVec.isLt (by decide)
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]; rfl
    refine ls_cbz_false 176 (.gpr 14#5) 0x1c#64 hrun hpc hcode (by rw [hx14]; simpa using hne0) ?_
    refine ls_ldr32 177 .x0 (.gpr 13#5) 0#64 ptr tok.toBitVec (by simp [hrun]) rfl hcode
      (by simp [hx13]) hcrSp.1 hTok0 ?_
    refine ls_cmpReg 178 .x0 (.gpr 15#5) (by simp [hrun]) rfl hcode ?_
    by_cases hBad : vocabSize ≤ tok.toNat
    · have hCondT : ConditionHolds .CS
          (AddWithCarry64 (tok.toBitVec.zeroExtend 64) (~~~(BitVec.ofNat 64 vocabSize)) true).2 = true := by
        rw [condHolds_hs_after_cmp64, hTokZE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVocabLt, decide_eq_true_eq]
        exact hBad
      refine ls_bCond_true 179 491 .CS 0x4e0#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (15#5 == 31#5) = false by decide,
              show (15#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx15]
            exact hCondT) ?_
      refine hcont _ (by simp [hrun]) rfl rfl rfl ?_ (by simp [show tok.toNat ≥ vocabSize by omega])
      intro r h0 _ _
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0]
    · have hCondF : ConditionHolds .CS
          (AddWithCarry64 (tok.toBitVec.zeroExtend 64) (~~~(BitVec.ofNat 64 vocabSize)) true).2 = false := by
        rw [condHolds_hs_after_cmp64, hTokZE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVocabLt, decide_eq_false_iff_not]
        exact hBad
      refine ls_bCond_false 179 .CS 0x4e0#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (15#5 == 31#5) = false by decide,
              show (15#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx15]
            exact hCondF) ?_
      refine ls_addImm 180 (.gpr 13#5) (.gpr 13#5) 4#12 false (ptr + 4#64) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hx13]) ?_
      refine ls_subImm 181 (.gpr 14#5) (.gpr 14#5) 1#12 false (BitVec.ofNat 64 rest.length) (by simp [hrun]) rfl hcode
        (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, setPState_readReg64,
              show (14#5 == 31#5) = false by decide, show (14#5 == 13#5) = false by decide,
              show (14#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx14,
              List.length_cons, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
            rw [bv64_sub_ofNat (by omega) (by simpa using hLenLt)]; congr 1) ?_
      refine ls_b 182 176 0xffffffffffffffe8#64 (by simp [hrun]) rfl hcode ?_
      apply srv_with_state; intro s1 hs1
      refine ih (s := s1) (ptr := ptr + 4#64) (by simp at hLenLt; omega) (by simp at h4Lt; omega)
        (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (by rw [hs1]; exact hcode)
        (by rw [hs1]; simp [readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15])
        (by rw [hs1]; exact hcrSp.2)
        (fun i hi => by
          rw [hs1]; change s.cpu.mem.read32 (ptr + 4#64 + BitVec.ofNat 64 (4 * i)) = _
          rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
          have h := hMem (i + 1) (by simp; omega)
          simpa [show 4 * (i + 1) = 4 + 4 * i by omega] using h) ?_
      intro s' hrun' hmem' hos' hdev' hreg' hpc'
      refine hcont s' hrun' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl))
        (hdev'.trans (by rw [hs1])) ?_ (by simpa [show ¬(tok.toNat ≥ vocabSize) by omega] using hpc')
      intro r h0 h13 h14
      rw [hreg' r h0 h13 h14, hs1]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h14,
          beq_false_of_ne h13, beq_false_of_ne h0]

end Vane.Proofs.Elf.LlmPrefill
