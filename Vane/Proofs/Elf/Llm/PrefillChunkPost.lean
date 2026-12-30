module


import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Llm.PrefillHelpers
public import Vane.Proofs.Elf.Llm.Loader
import all Vane.Proofs.Elf.Llm.Loader
public import Vane.Proofs.Elf.Llm.TopKProps
public import Vane.Proofs.Elf.Llm.LeafLoopsMem
public import Vane.Proofs.Elf.Llm.PlanRodata
import Vane.Proofs.Elf.Llm.DecodeCoreHelpers
import Vane.Proofs.Elf.Llm.HostOpsKv
import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.LeafLoops
import Vane.Proofs.Elf.Llm.SurfaceBridgeBase

public section

/-!
# Prefill Chunk Post-Execution Half (`Vane.Proofs.Elf.LlmPrefill`)

Post-exec half of the prefill chunk loop: NaN check, `-0.0` canonicalization,
KV write-back, and the branch back to the chunk loop or to the NaN handler:
`prefill_chunk_post_214`.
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
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmHostOps
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore

private theorem outSurfs_toList_cons {outSurfs : Array (Machine.Surface UInt16)} (hPos : 0 < outSurfs.size) :
    outSurfs.toList = (outSurfs[0]'hPos) :: outSurfs.toList.drop 1 := by
  cases hl : outSurfs.toList with
  | nil =>
    have hLen := Array.length_toList (xs := outSurfs)
    rw [hl] at hLen; simp at hLen; omega
  | cons a rest =>
    simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]
    have : outSurfs[0]'hPos = outSurfs.toList[0]'(by rw [Array.length_toList]; exact hPos) := rfl
    rw [this]; simp [hl]

private theorem firstNaNInSurfaces_head_some {outSurfs : Array (Machine.Surface UInt16)}
    (hPos : 0 < outSurfs.size) {badX : Nat} (hFX : firstNaNInSurface (outSurfs[0]'hPos) = some badX) :
    firstNaNInSurfaces outSurfs = some badX := by
  unfold firstNaNInSurfaces
  rw [outSurfs_toList_cons hPos]; unfold firstNaNInSurfacesAux; rw [hFX]; simp

private theorem firstNaNInSurfaces_head_none {outSurfs : Array (Machine.Surface UInt16)}
    (hPos : 0 < outSurfs.size) (hFX : firstNaNInSurface (outSurfs[0]'hPos) = none) :
    firstNaNInSurfaces outSurfs =
      (firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0).map (fun k => (outSurfs[0]'hPos).size + k) := by
  unfold firstNaNInSurfaces
  rw [outSurfs_toList_cons hPos]; conv => lhs; unfold firstNaNInSurfacesAux
  rw [hFX, Nat.zero_add]
  have hShift : ∀ (xs : List (Machine.Surface UInt16)) (a b : Nat),
      firstNaNInSurfacesAux xs (a + b) = (firstNaNInSurfacesAux xs b).map (fun k => a + k) := by
    intro xs; induction xs with
    | nil => intro a b; rfl
    | cons sf rest ihx =>
      intro a b; unfold firstNaNInSurfacesAux
      cases firstNaNInSurface sf with
      | some idx => simp [Nat.add_assoc]
      | none => rw [show a + b + sf.size = a + (b + sf.size) by omega, ihx a (b + sf.size)]
  simpa using hShift (outSurfs.toList.drop 1) (outSurfs[0]'hPos).size 0

private theorem firstNaNInSurfacesAux_all_none : ∀ (xs : List (Machine.Surface UInt16)) (base : Nat),
    firstNaNInSurfacesAux xs base = none → ∀ j (hj : j < xs.length), firstNaNInSurface (xs[j]'hj) = none := by
  intro xs; induction xs with
  | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons sf rest ihx =>
    intro base hN j hj; unfold firstNaNInSurfacesAux at hN
    cases hsf : firstNaNInSurface sf with
    | some _ => rw [hsf] at hN; cases hN
    | none =>
      rw [hsf] at hN
      cases j with
      | zero => exact hsf
      | succ j' => exact ihx (base + sf.size) hN j' (by simp at hj; omega)

/-- Phase 1 (`pcAt 214..217`): check NaN & canonicalize `-0.0` on `xOutOff`. -/
private theorem prefill_post_canon_x_214 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {ci : Nat} {outSurfs : Array (Machine.Surface UInt16)}
    {s s1 : VaneState} {tr1 : List VaneEffect}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hci : ci < spec.prefillChunks.size)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.preTableOff + 64 * ci))
    (h1r : s1.cpu.status = .Running) (h1pc : s1.cpu.pc = pcAt 214)
    (hf01 : MemFramePreserved s.cpu.mem s1.cpu.mem)
    (h1_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s1.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (h1_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hOutSz : outSurfs.size = 1 + 2 * (spec.prefillChunks[ci]'hci).layerCount)
    (hOut0Dim : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := spec.prefillLen } (outSurfs[0]'(by omega)))
    (hOut0Mem1 : s1.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
      P.L.bundle.bss.xPreBytes = surfaceToBytes (outSurfs[0]'(by omega)))
    (hOutKvMem1 : ∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
      s1.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
        P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)))
    (hNanCont : ∀ badX s2,
      firstNaNInSurface (outSurfs[0]'(by omega)) = some badX →
      s2.cpu.status = .Running → s2.cpu.pc = pcAt 247 →
      MemFramePreserved s1.cpu.mem s2.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s2.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s2.cpu.os = s1.cpu.os → s2.dev = s1.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s2 tr1)
    (hOkCont : ∀ s2,
      firstNaNInSurface (outSurfs[0]'(by omega)) = none →
      s2.cpu.status = .Running → s2.cpu.pc = pcAt 217 →
      s2.cpu.readReg64 .x0 = 0#64 →
      MemFramePreserved s1.cpu.mem s2.cpu.mem →
      (∀ a, (∀ j < 2 * (P.L.bundle.bss.xPreBytes / 2),
          a ≠ llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff) + BitVec.ofNat 64 j) →
        s2.cpu.mem.read8 a = s1.cpu.mem.read8 a) →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s2.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s2.cpu.os = s1.cpu.os → s2.dev = s1.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      s2.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
        P.L.bundle.bss.xPreBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[0]'(by omega))) →
      (∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
        s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
          P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (outSurfs[1 + si]'(by omega))) →
      VaneServerStepReachesTrace .h17 done s2 tr1) :
    VaneServerStepReachesTrace .h17 done s1 tr1 := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hXPreEq : P.L.bundle.bss.xPreBytes = llmSurfSpan spec.hiddenSize 1 spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.1, hHasPre]; simp
  let c := spec.prefillChunks[ci]'hci
  let B := P.preChunksBound ci hci
  let xOutOff := if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff
  have hMaxP : 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes ≤ P.L.bssBounds.kvNewScratchBytes ∧
      2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes ≤ P.L.bssBounds.prefillKvScratchBytes :=
    P.hMaxPreLayers ci hci
  have hOutSzC : outSurfs.size = 1 + 2 * c.layerCount := hOutSz
  have hDescTail := llmChunkDesc_tail_read64s hmem (P.L.preChunkTable_at ci (P.preChunksLen.symm ▸ hci))
  have hRdXOut : (P.L.preChunks[ci]'(P.preChunksLen.symm ▸ hci)).xOutBssOff = xOutOff := by
    rw [B.hRodata.2.2.2.2.1, B.hXOut]
  have h1mem := llmMemOk_of_frame hmem hf01
  have h1code := h1mem.codeLoaded
  have hDescTail1 := hDescTail.1.of_frame hf01
  have hCfg45 := llmCfg_at h1mem 45 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hXPreMod2 : P.L.bundle.bss.xPreBytes % 2 = 0 := by
    have := llmSurfSpan_mod64 spec.hiddenSize 1 spec.prefillLen; rw [hXPreEq]; omega
  have hXPreFit : xOutOff + P.L.bundle.bss.xPreBytes ≤ P.L.seg1MemSz := by
    have := P.L.bssBounds.xPre_le_xBuf; dsimp only [xOutOff]; split <;> omega
  refine ls_ldr64 214 .x0 (.gpr 25#5) 32#64 (llmRodataAddr (P.L.preTableOff + 64 * ci) + 32#64)
    (llmBssAddr P.L xOutOff) h1r h1pc h1code
    (by rw [h1_reg 25#5 (by decide) (by decide), hx25]) hDescTail1.1 (by rw [hDescTail1.2.1, hRdXOut]) ?_
  refine ls_ldr64 215 .x1 (.gpr 19#5) 0x168#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x168#64)
    (BitVec.ofNat 64 P.L.bundle.bss.xPreBytes) (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr, h1_reg 19#5 (by decide) (by decide), hx19]) hCfg45.1 hCfg45.2.1 ?_
  refine ls_bl 216 589 0x5d4#64 (by simp [h1r]) rfl h1code ?_
  apply srv_with_state; intro s1b hs1b
  have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
  have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
  have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
  refine fn_check_nan_canon_spec (ptr := llmBssAddr P.L xOutOff) (retPc := pcAt 217)
    (n := P.L.bundle.bss.xPreBytes / 2) (by omega) (by rw [hs1b]; simp [h1r]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr, show 2 * (P.L.bundle.bss.xPreBytes / 2) = P.L.bundle.bss.xPreBytes by omega])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (h1b_mem ▸ llmBss_canRead h1mem (by omega)) (h1b_mem ▸ llmBss_canWrite h1mem (by omega)) ?_
  intro s2 h2r h2pc hf2' hOutUnch2' h2os' h2dev' h2reg hNanX
  have hf2 : MemFramePreserved s1.cpu.mem s2.cpu.mem := h1b_mem ▸ hf2'
  have hOutUnch2 : ∀ a, (∀ j < 2 * (P.L.bundle.bss.xPreBytes / 2), a ≠ llmBssAddr P.L xOutOff + BitVec.ofNat 64 j) →
      s2.cpu.mem.read8 a = s1.cpu.mem.read8 a := fun a ha => (hOutUnch2' a ha).trans (by rw [h1b_mem])
  have h2os : s2.cpu.os = s1.cpu.os := h2os'.trans h1b_os
  have h2dev : s2.dev = s1.dev := h2dev'.trans h1b_dev
  rw [h1b_mem] at hNanX
  have h2code := (llmMemOk_of_frame h1mem hf2).codeLoaded
  have h2_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    have hne := reg_ne_of_range hr1 hr2
    rw [h2reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
          (hne 3 (Or.inl (by omega)) (by omega)) (hne 4 (Or.inl (by omega)) (by omega))
          (hne 9 (Or.inl (by omega)) (by omega)) (hne 10 (Or.inl (by omega)) (by omega))
          (hne 11 (Or.inl (by omega)) (by omega)) (hne 12 (Or.inl (by omega)) (by omega))
          (hne 13 (Or.inl (by omega)) (by omega)) (hne 14 (Or.inl (by omega)) (by omega)), hs1b]
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    exact h1_reg r hr1 hr2
  have h2_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s2.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr => by
    rw [hOutUnch2 a fun j hj => by
      rw [llmBssAddr_add]; have := P.L.bssBounds.xPre_le_xBuf
      exact haScr (xOutOff + j) (by dsimp only [xOutOff]; split <;> omega) (by dsimp only [xOutOff]; split <;> omega)]
    exact h1_unch a haLA haScr
  have hOut0Sz : (outSurfs[0]'(by omega)).size = P.L.bundle.bss.xPreBytes / 2 := by
    rw [surfaceHasDims_size hOut0Dim]; dsimp only; rw [← hXPreEq]
  have hXOutBytesEq : s1.cpu.mem.readBytes (llmBssAddr P.L xOutOff) (2 * (P.L.bundle.bss.xPreBytes / 2)) =
      surfaceToBytes (outSurfs[0]'(by omega)) := by
    rwa [show 2 * (P.L.bundle.bss.xPreBytes / 2) = P.L.bundle.bss.xPreBytes by omega]
  have hNanXEq : firstNaNInSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xPreBytes / 2)) =
      firstNaNInSurface (outSurfs[0]'(by omega)) := by
    rw [← hOut0Sz]; exact firstNaNInSurface_memRead_eq (hOut0Sz ▸ hXOutBytesEq)
  change (match firstNaNInSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xPreBytes / 2)) with
    | none => s2.cpu.readReg64 .x0 = 0#64 ∧
        s2.cpu.readReg64 .x1 = BitVec.ofNat 64 (P.L.bundle.bss.xPreBytes / 2) ∧
        memReadU16Surface s2.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xPreBytes / 2) =
          canonicalizeNegZeroSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xPreBytes / 2))
    | some badIdx => s2.cpu.readReg64 .x0 = 1#64 ∧ s2.cpu.readReg64 .x1 = BitVec.ofNat 64 badIdx) at hNanX
  cases hFX : firstNaNInSurface (outSurfs[0]'(by omega)) with
  | some badX =>
    rw [hNanXEq, hFX] at hNanX
    refine ls_cbnz_true 217 247 .x0 0x78#64 h2r h2pc h2code (by rw [hNanX.1]; decide) ?_
    exact hNanCont badX _ hFX (by simp [h2r]) rfl hf2 h2_unch h2os h2dev h2_reg
  | none =>
    rw [hNanXEq, hFX] at hNanX
    rcases hNanX with ⟨h2_x0, _, h2_xCanon⟩
    have h2_xNextMem : s2.cpu.mem.readBytes (llmBssAddr P.L xOutOff) P.L.bundle.bss.xPreBytes =
        surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[0]'(by omega))) := by
      have h1 := readBytes_canonicalize_of_memRead (hOut0Sz ▸ hXOutBytesEq) (hOut0Sz ▸ h2_xCanon)
      rwa [hOut0Sz, show 2 * (P.L.bundle.bss.xPreBytes / 2) = P.L.bundle.bss.xPreBytes by omega] at h1
    have hOutKvMem2 : ∀ si (hsi : si < 2 * c.layerCount),
        s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
          P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)) := by
      intro si hsi; rw [← hOutKvMem1 si hsi]
      apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro k hk1 _; have hk : k < P.L.bundle.bss.kvNewPreBytes := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
      refine hOutUnch2 _ fun j hj => ?_
      rw [llmBssAddr_add]; have := P.L.bssBounds.xPre_le_xBuf
      have hSiEnd : (si + 1) * P.L.bundle.bss.kvNewPreBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hSiEnd
      exact llmBss_addr_ne_of_lt P.L (by omega) (by dsimp only [xOutOff]; split <;> omega)
        (by dsimp only [xOutOff]; split <;> omega)
    exact hOkCont s2 hFX h2r h2pc h2_x0 hf2 hOutUnch2 h2_unch h2os h2dev h2_reg h2_xNextMem hOutKvMem2

/-- Phase 2 (`pcAt 217..224`): check NaN & canonicalize `-0.0` on `kvNewScratch`. -/
private theorem prefill_post_canon_kv_217 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {ci : Nat} {outSurfs : Array (Machine.Surface UInt16)}
    {s s2 : VaneState} {tr1 : List VaneEffect}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hci : ci < spec.prefillChunks.size)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.preTableOff + 64 * ci))
    (h2r : s2.cpu.status = .Running) (h2pc : s2.cpu.pc = pcAt 217)
    (h2_x0 : s2.cpu.readReg64 .x0 = 0#64)
    (hf02 : MemFramePreserved s.cpu.mem s2.cpu.mem)
    (h2_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s2.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (h2_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hOutSz : outSurfs.size = 1 + 2 * (spec.prefillChunks[ci]'hci).layerCount)
    (hOutKvDim : ∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim } (outSurfs[1 + si]'(by omega)))
    (hOutKvMem2 : ∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
      s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
        P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)))
    (hNanCont : ∀ badKv s3,
      firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 = some badKv →
      s3.cpu.status = .Running → s3.cpu.pc = pcAt 247 →
      MemFramePreserved s2.cpu.mem s3.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s3.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s3.cpu.os = s2.cpu.os → s3.dev = s2.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s3 tr1)
    (hOkCont : ∀ s3,
      firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 = none →
      s3.cpu.status = .Running → s3.cpu.pc = pcAt 224 →
      s3.cpu.readReg64 .x0 = 0#64 →
      MemFramePreserved s2.cpu.mem s3.cpu.mem →
      (∀ a, (∀ j < 2 * (2 * (spec.prefillChunks[ci]'hci).layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)),
          a ≠ llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff + BitVec.ofNat 64 j) →
        s3.cpu.mem.read8 a = s2.cpu.mem.read8 a) →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s3.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s3.cpu.os = s2.cpu.os → s3.dev = s2.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
        firstNaNInSurface (outSurfs[1 + si]'(by omega)) = none) →
      (∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
        s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
          P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[1 + si]'(by omega)))) →
      VaneServerStepReachesTrace .h17 done s3 tr1) :
    VaneServerStepReachesTrace .h17 done s2 tr1 := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hNewPreEq : P.L.bundle.bss.kvNewPreBytes = llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim := by
    rw [P.hBssFields.2.2.2.2.1, hHasPre]; simp
  let c := spec.prefillChunks[ci]'hci
  let B := P.preChunksBound ci hci
  have hMaxP : 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes ≤ P.L.bssBounds.kvNewScratchBytes ∧
      2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes ≤ P.L.bssBounds.prefillKvScratchBytes :=
    P.hMaxPreLayers ci hci
  have hOutSzC : outSurfs.size = 1 + 2 * c.layerCount := hOutSz
  have hDescTail := llmChunkDesc_tail_read64s hmem (P.L.preChunkTable_at ci (P.preChunksLen.symm ▸ hci))
  have hRdCnt : (P.L.preChunks[ci]'(P.preChunksLen.symm ▸ hci)).count = c.layerCount := by
    rw [B.hRodata.2.2.2.2.2.2.1, B.hCount]
  have h2mem := llmMemOk_of_frame hmem hf02
  have h2code := h2mem.codeLoaded
  have hCfg34 := llmCfg_bss_at h2mem 34 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg42 := llmCfg_at h2mem 42 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hDescTail2 := hDescTail.2.2.of_frame hf02
  have hKvNewMod2 : P.L.bundle.bss.kvNewPreBytes % 2 = 0 := by
    have := llmSurfSpan_mod64 spec.numKVHeads spec.prefillLen spec.headDim; rw [hNewPreEq]; omega
  have hKvNewFit : P.L.bundle.bss.kvNewScratchOff + 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes ≤ P.L.seg1MemSz := by
    have := hMaxP.1; omega
  have hKvNewN : 2 * (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)) =
      2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * c.layerCount), Nat.mul_assoc]; congr 1; omega
  refine ls_cbnz_false 217 .x0 0x78#64 h2r h2pc h2code h2_x0 ?_
  refine ls_ldr64 218 .x0 (.gpr 19#5) 0x110#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x110#64)
    (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff) (by simp [h2r]) rfl h2code
    (by simp [h2_reg 19#5 (by decide) (by decide), hx19]) hCfg34.1 hCfg34.2.1 ?_
  refine ls_ldr64 219 .x1 (.gpr 25#5) 48#64 (llmRodataAddr (P.L.preTableOff + 64 * ci) + 48#64)
    (BitVec.ofNat 64 c.layerCount) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_reg 25#5 (by decide) (by decide), hx25])
    hDescTail2.1 (by change s2.cpu.mem.read64 _ = _; rw [hDescTail2.2.1, hRdCnt]) ?_
  refine ls_addRegLsl 220 .x1 .x1 .x1 0 (BitVec.ofNat 64 (2 * c.layerCount)) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, bv64_add_self_ofNat]) ?_
  refine ls_ldr64 221 .x2 (.gpr 19#5) 0x150#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x150#64)
    (BitVec.ofNat 64 P.L.bundle.bss.kvNewPreBytes) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_reg 19#5 (by decide) (by decide), hx19]) hCfg42.1 hCfg42.2.1 ?_
  refine ls_mul 222 .x1 .x1 .x2 (BitVec.ofNat 64 (2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes))
    (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, bv64_mul_nat (a := 2 * c.layerCount) (b := P.L.bundle.bss.kvNewPreBytes) (by omega)]) ?_
  refine ls_bl 223 589 0x5b8#64 (by simp [h2r]) rfl h2code ?_
  apply srv_with_state; intro s2b hs2b
  have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
  have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
  have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
  refine fn_check_nan_canon_spec (ptr := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
    (retPc := pcAt 224) (n := 2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2))
    (by omega) (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr, hKvNewN])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (h2b_mem ▸ llmBss_canRead h2mem (by rw [hKvNewN]; exact hKvNewFit))
    (h2b_mem ▸ llmBss_canWrite h2mem (by rw [hKvNewN]; exact hKvNewFit)) ?_
  intro s3 h3r h3pc hf3' hOutUnch3' h3os' h3dev' h3reg hNanKv
  have hf3 : MemFramePreserved s2.cpu.mem s3.cpu.mem := h2b_mem ▸ hf3'
  have hOutUnch3 : ∀ a, (∀ j < 2 * (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)),
        a ≠ llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff + BitVec.ofNat 64 j) →
      s3.cpu.mem.read8 a = s2.cpu.mem.read8 a := fun a ha => (hOutUnch3' a ha).trans (by rw [h2b_mem])
  have h3os : s3.cpu.os = s2.cpu.os := h3os'.trans h2b_os
  have h3dev : s3.dev = s2.dev := h3dev'.trans h2b_dev
  rw [h2b_mem] at hNanKv
  have h3code := (llmMemOk_of_frame h2mem hf3).codeLoaded
  have h3_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    have hne := reg_ne_of_range hr1 hr2
    rw [h3reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
          (hne 3 (Or.inl (by omega)) (by omega)) (hne 4 (Or.inl (by omega)) (by omega))
          (hne 9 (Or.inl (by omega)) (by omega)) (hne 10 (Or.inl (by omega)) (by omega))
          (hne 11 (Or.inl (by omega)) (by omega)) (hne 12 (Or.inl (by omega)) (by omega))
          (hne 13 (Or.inl (by omega)) (by omega)) (hne 14 (Or.inl (by omega)) (by omega)), hs2b]
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 2 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    exact h2_reg r hr1 hr2
  have h3_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s3.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr => by
    rw [hOutUnch3 a fun j hj => by
      rw [llmBssAddr_add]; have := hMaxP.1
      exact haScr (P.L.bundle.bss.kvNewScratchOff + j) (by omega) (by omega)]
    exact h2_unch a haLA haScr
  have hTailLen : (outSurfs.toList.drop 1).length = 2 * c.layerCount := by simp [hOutSz, c]
  have hKvHalfEq : ∀ si (hsi : si < 2 * c.layerCount),
      (outSurfs[1 + si]'(by omega)).size = P.L.bundle.bss.kvNewPreBytes / 2 := fun si hsi => by
    rw [surfaceHasDims_size (hOutKvDim si hsi)]; dsimp only; rw [← hNewPreEq]
  have hNanKvEq : firstNaNInSurface
        (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
          (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2))) =
      firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 := by
    have h1 := firstNaNInSurfacesAux_eq_memRead s2.cpu.mem
      (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
      (P.L.bundle.bss.kvNewPreBytes / 2) 0 (outSurfs.toList.drop 1)
      (fun sf hsf => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsf
        have hj' : j < 2 * c.layerCount := hTailLen ▸ hj
        simpa [List.getElem_drop, Nat.add_comm] using hKvHalfEq j hj')
      (fun j hj => by
        have hj' : j < 2 * c.layerCount := hTailLen ▸ hj
        rw [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewPreBytes / 2) = P.L.bundle.bss.kvNewPreBytes by omega]
        simpa [List.getElem_drop, Nat.add_comm] using hOutKvMem2 j hj')
    rw [hTailLen] at h1; simpa using h1.symm
  change (match firstNaNInSurface (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
      (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2))) with
    | none => s3.cpu.readReg64 .x0 = 0#64 ∧
        s3.cpu.readReg64 .x1 = BitVec.ofNat 64 (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)) ∧
        memReadU16Surface s3.cpu.mem (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff) (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)) =
          canonicalizeNegZeroSurface (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
            (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)))
    | some badIdx => s3.cpu.readReg64 .x0 = 1#64 ∧ s3.cpu.readReg64 .x1 = BitVec.ofNat 64 badIdx) at hNanKv
  cases hFKv : firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 with
  | some badKv =>
    rw [hNanKvEq, hFKv] at hNanKv
    refine ls_cbnz_true 224 247 .x0 0x5c#64 h3r h3pc h3code (by rw [hNanKv.1]; decide) ?_
    exact hNanCont badKv _ hFKv (by simp [h3r]) rfl hf3 h3_unch h3os h3dev h3_reg
  | none =>
    rw [hNanKvEq, hFKv] at hNanKv
    rcases hNanKv with ⟨h3_x0, _, h3_kvCanon⟩
    have hOutKvNN : ∀ si (hsi : si < 2 * c.layerCount), firstNaNInSurface (outSurfs[1 + si]'(by omega)) = none := by
      intro si hsi
      have hDrop := firstNaNInSurfacesAux_all_none (outSurfs.toList.drop 1) 0 hFKv si (by rw [hTailLen]; exact hsi)
      rw [List.getElem_drop] at hDrop; exact hDrop
    have h3_kvCanonMem : ∀ si (hsi : si < 2 * c.layerCount),
        s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
          P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[1 + si]'(by omega))) := by
      intro si hsi
      have h1 := readBytes_canonicalize_slice (m := s2.cpu.mem) (m' := s3.cpu.mem)
        (kvBase := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
        (kvHalf := P.L.bundle.bss.kvNewPreBytes / 2) (cnt := 2 * c.layerCount)
        (j := si) (sf := outSurfs[1 + si]'(by omega))
        hsi (hKvHalfEq si hsi)
        (by rw [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewPreBytes / 2) = P.L.bundle.bss.kvNewPreBytes by omega]
            exact hOutKvMem2 si hsi)
        h3_kvCanon
      rwa [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewPreBytes / 2) = P.L.bundle.bss.kvNewPreBytes by omega] at h1
    exact hOkCont s3 hFKv h3r h3pc h3_x0 hf3 hOutUnch3 h3_unch h3os h3dev h3_reg hOutKvNN h3_kvCanonMem

/-- Phase 3 (`pcAt 224..232`): write new KV via `fn_write_kv_prefill`, increment `x24`/`x25`, branch to `204`. -/
private theorem prefill_post_write_kv_224 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {slotIdx p0 ci : Nat} {s s3 : VaneState} {tr1 : List VaneEffect}
    (hs : slotIdx < spec.maxSlots)
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hP0Fit : p0 + spec.prefillLen ≤ spec.ctxLen)
    (hci : ci < spec.prefillChunks.size)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ci)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.preTableOff + 64 * ci))
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (h3r : s3.cpu.status = .Running) (h3pc : s3.cpu.pc = pcAt 224)
    (h3_x0 : s3.cpu.readReg64 .x0 = 0#64)
    (hf03 : MemFramePreserved s.cpu.mem s3.cpu.mem)
    (h3_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s3.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (h3_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hCont : ∀ s5,
      s5.cpu.status = .Running → s5.cpu.pc = pcAt 204 →
      MemFramePreserved s3.cpu.mem s5.cpu.mem →
      (let c := spec.prefillChunks[ci]'hci
       let kvSlotBase := llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
       let persistPlaneBytes := (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes
       let prefillNewPlaneBytes := spec.prefillLen * P.L.bundle.bss.kvRowBytes
       if p0 < spec.ctxLen - 1 then
         let copyBytes := min spec.prefillLen ((spec.ctxLen - 1) - p0) * P.L.bundle.bss.kvRowBytes
         (∀ si < 2 * c.layerCount, ∀ h < spec.numKVHeads, ∀ b < copyBytes,
           s5.cpu.mem.read8 (kvSlotBase + BitVec.ofNat 64 ((2 * c.layerStart) * P.L.bundle.bss.kvPersistBytes) +
             BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes + h * persistPlaneBytes + b)) =
           s3.cpu.mem.read8 (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff +
             BitVec.ofNat 64 (si * P.L.bundle.bss.kvNewPreBytes + h * prefillNewPlaneBytes + b))) ∧
         (∀ a, (∀ si < 2 * c.layerCount, ∀ h < spec.numKVHeads, ∀ b < copyBytes,
           a ≠ kvSlotBase + BitVec.ofNat 64 ((2 * c.layerStart) * P.L.bundle.bss.kvPersistBytes) +
             BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes + h * persistPlaneBytes + b)) →
           s5.cpu.mem.read8 a = s3.cpu.mem.read8 a)
       else s5.cpu.mem = s3.cpu.mem) →
      (∀ a,
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        s5.cpu.mem.read8 a = s3.cpu.mem.read8 a) →
      s5.cpu.os = s3.cpu.os → s5.dev = s3.dev →
      s5.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (ci + 1) →
      s5.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.preTableOff + 64 * (ci + 1)) →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 24#5 → r ≠ 25#5 →
        s5.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s5 tr1) :
    VaneServerStepReachesTrace .h17 done s3 tr1 := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hCtxLt := specValid_ctxLt P.specValid
  have hCtxGe2 := specValid_ctxGe2 P.specValid
  have hPreCond : 0 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen := by
    have hPre := specValid_prefillCond P.specValid
    have hEmpF : spec.prefillChunks.isEmpty = false := by revert hHasPre; cases spec.prefillChunks.isEmpty <;> decide
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hPre; exact ⟨by omega, hPre.2.1⟩
  have hNewPreEq : P.L.bundle.bss.kvNewPreBytes = llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim := by
    rw [P.hBssFields.2.2.2.2.1, hHasPre]; simp
  have hPersEq : P.L.bundle.bss.kvPersistBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim :=
    P.hBssFields.2.1
  have hRowEq : P.L.bundle.bss.kvRowBytes = llmSurfRow spec.headDim := P.hBssFields.1
  have hRowMod8 : P.L.bundle.bss.kvRowBytes % 8 = 0 := by
    rw [hRowEq]; have := alignUp64_mod (2 * spec.headDim); unfold llmSurfRow; omega
  have hPersPlaneLe : spec.numKVHeads * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes := by
    rw [hPersEq, hRowEq]; unfold llmSurfSpan llmSurfPlane; exact Nat.le_refl _
  have hNewPrePlaneLe : spec.numKVHeads * (spec.prefillLen * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvNewPreBytes := by
    rw [hNewPreEq, hRowEq]; unfold llmSurfSpan llmSurfPlane; exact Nat.le_refl _
  have hNumHLt : spec.numKVHeads < 2 ^ 64 := by
    have := specValid_numLayersPos P.specValid; have := P.L.bssBounds.kvSlotStride_eq
    have h2 : spec.numKVHeads ≤ P.L.bundle.bss.kvPersistBytes := by
      rw [hPersEq]; unfold llmSurfSpan llmSurfPlane llmSurfRow
      have hge := alignUp64_ge (2 * spec.headDim); have hd := specValid_headDimPos P.specValid
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have h3 : P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
      rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hP0ZE : (BitVec.ofNat 32 p0).zeroExtend 64 = BitVec.ofNat 64 p0 := by
    apply BitVec.eq_of_toNat_eq
    have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64)]
  let c := spec.prefillChunks[ci]'hci
  let B := P.preChunksBound ci hci
  have hCBnd : 0 < c.layerCount ∧ c.layerStart + c.layerCount ≤ spec.numLayers :=
    specValid_prefillChunk_bounds P.specValid ci hci
  have hMaxP : 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes ≤ P.L.bssBounds.kvNewScratchBytes ∧
      2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes ≤ P.L.bssBounds.prefillKvScratchBytes :=
    P.hMaxPreLayers ci hci
  have hDescTail := llmChunkDesc_tail_read64s hmem (P.L.preChunkTable_at ci (P.preChunksLen.symm ▸ hci))
  have hRdStart : (P.L.preChunks[ci]'(P.preChunksLen.symm ▸ hci)).startIdx = c.layerStart := by
    rw [B.hRodata.2.2.2.2.2.1, B.hStart]
  have hRdCnt : (P.L.preChunks[ci]'(P.preChunksLen.symm ▸ hci)).count = c.layerCount := by
    rw [B.hRodata.2.2.2.2.2.2.1, B.hCount]
  have h3mem := llmMemOk_of_frame hmem hf03
  have h3code := h3mem.codeLoaded
  have h3_reqPos : s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0 := by
    rw [← hReqPos]; refine read32_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add]
    exact h3_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  have hDesc3_1 := hDescTail.2.1.of_frame hf03
  have hDesc3_2 := hDescTail.2.2.of_frame hf03
  have hCfg6_3 := llmCfg_bss_at h3mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg18_3 := llmCfg_at h3mem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg19_3 := llmCfg_at h3mem 19 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg43_3 := llmCfg_at h3mem 43 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg60_3 := llmCfg_at h3mem 60 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg62_3 := llmCfg_at h3mem 62 (by decide) (by rw [P.L.cfg_fields_eq, hHasPre]; rfl)
  have hCfg34_3 := llmCfg_bss_at h3mem 34 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg39_3 := llmCfg_at h3mem 39 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg42_3 := llmCfg_at h3mem 42 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg23_3 := llmCfg_at h3mem 23 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_cbnz_false 224 .x0 0x5c#64 h3r h3pc h3code h3_x0 ?_
  refine ls_ldr64 225 .x0 (.gpr 25#5) 40#64 (llmRodataAddr (P.L.preTableOff + 64 * ci) + 40#64)
    (BitVec.ofNat 64 c.layerStart) (by simp [h3r]) rfl h3code
    (by simp [h3_reg 25#5 (by decide) (by decide), hx25]) hDesc3_1.1 (by change s3.cpu.mem.read64 _ = _; rw [hDesc3_1.2.1, hRdStart]) ?_
  refine ls_ldr64 226 .x1 (.gpr 25#5) 48#64 (llmRodataAddr (P.L.preTableOff + 64 * ci) + 48#64)
    (BitVec.ofNat 64 c.layerCount) (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_reg 25#5 (by decide) (by decide), hx25])
    hDesc3_2.1 (by change s3.cpu.mem.read64 _ = _; rw [hDesc3_2.2.1, hRdCnt]) ?_
  refine ls_ldr64 227 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_reg 19#5 (by decide) (by decide), hx19]) hCfg6_3.1 hCfg6_3.2.1 ?_
  refine ls_ldr32 228 .x2 .x9 0x14#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) (BitVec.ofNat 32 p0)
    (by simp [h3r]) rfl h3code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead h3mem (by omega)) h3_reqPos ?_
  refine ls_bl 229 970 0xb94#64 (by simp [h3r]) rfl h3code ?_
  apply srv_with_state; intro s3b hs3b
  have h3b_mem : s3b.cpu.mem = s3.cpu.mem := by rw [hs3b]; rfl
  have h3b_os : s3b.cpu.os = s3.cpu.os := by rw [hs3b]; rfl
  have h3b_dev : s3b.dev = s3.dev := by rw [hs3b]
  have hPersBnd : ∀ (si' : Nat) (_ : si' < 2 * c.layerCount) (h' : Nat) (_ : h' < spec.numKVHeads),
      (2 * c.layerStart + si' + 1) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride ∧
      (h' + 1) * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes := fun si' hsi' h' hh' =>
    ⟨by rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega),
     Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hPersPlaneLe⟩
  have hNewBnd : ∀ (si' : Nat) (_ : si' < 2 * c.layerCount) (h' : Nat) (_ : h' < spec.numKVHeads),
      (si' + 1) * P.L.bundle.bss.kvNewPreBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes ∧
      (h' + 1) * (spec.prefillLen * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvNewPreBytes := fun si' hsi' h' hh' =>
    ⟨Nat.mul_le_mul_right _ (by omega), Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hNewPrePlaneLe⟩
  have hCpFit : p0 < spec.ctxLen - 1 →
      p0 * P.L.bundle.bss.kvRowBytes + min spec.prefillLen (spec.ctxLen - 1 - p0) * P.L.bundle.bss.kvRowBytes ≤
        (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes := fun hp => by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hCpLe : min spec.prefillLen (spec.ctxLen - 1 - p0) * P.L.bundle.bss.kvRowBytes ≤
      spec.prefillLen * P.L.bundle.bss.kvRowBytes := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  refine fn_write_kv_prefill_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (kvSlotBase := llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (kvNewScratch := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
    (retPc := pcAt 230) (layerStart := c.layerStart) (layerCount := c.layerCount) (p0 := p0)
    (ctxLen := spec.ctxLen) (prefillLen := spec.prefillLen)
    (kvRowBytes := P.L.bundle.bss.kvRowBytes)
    (persistPlaneBytes := (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes)
    (prefillNewPlaneBytes := spec.prefillLen * P.L.bundle.bss.kvRowBytes)
    (kvPersistBytes := P.L.bundle.bss.kvPersistBytes)
    (kvNewPreBytes := P.L.bundle.bss.kvNewPreBytes)
    (numKVHeads := spec.numKVHeads)
    (by omega) (by have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl; omega)
    (by have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl; omega)
    (by have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl; omega)
    hNumHLt
    (by have h1 : 0 < P.L.bundle.bss.kvPersistBytes := by
          rw [hPersEq]; unfold llmSurfSpan llmSurfPlane llmSurfRow
          have hK := specValid_numKVHeadsPos P.specValid; have hH := specValid_headDimPos P.specValid
          have hA := alignUp64_ge (2 * spec.headDim)
          exact Nat.mul_pos hK (Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le (by omega) hA))
        have h2 : 2 * c.layerCount ≤ (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ h1)
        have h3 : (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
          rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega)
        omega)
    hRowMod8
    (by have hK := specValid_numKVHeadsPos P.specValid
        have h1 : (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes ≤ P.L.bundle.bss.kvPersistBytes :=
          Nat.le_trans (Nat.le_mul_of_pos_left _ hK) hPersPlaneLe
        have h2 := P.L.bssBounds.kvLayerSurface_in_slot slotIdx 0 (specValid_numLayersPos P.specValid) false
        dsimp only at h2; omega)
    hCpFit hPersPlaneLe
    (by have h3 : (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
          rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega)
        omega)
    (fun hp s1' hs1' h1' hh1' i hi s2' hs2' h2' hh2' j hj => by
      rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]
      have h1 := hCpFit hp; obtain ⟨h3, h2⟩ := hPersBnd s1' hs1' h1' hh1'
      obtain ⟨h5, h4⟩ := hNewBnd s2' hs2' h2' hh2'
      rw [Nat.add_mul, Nat.one_mul] at h2 h4 h5; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h3
      exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
    (by rw [hs3b]; simp [h3r]) (by rw [hs3b]; rfl) (h3b_mem ▸ h3code)
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr, hP0ZE])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr, h3_reg 19#5 (by decide) (by decide), hx19])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr, h3_reg 26#5 (by decide) (by decide), hx26])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
    (h3b_mem ▸ hCfg18_3) (h3b_mem ▸ hCfg19_3) (h3b_mem ▸ hCfg43_3) (h3b_mem ▸ hCfg60_3)
    (h3b_mem ▸ hCfg62_3) (h3b_mem ▸ hCfg34_3) (h3b_mem ▸ hCfg39_3) (h3b_mem ▸ hCfg42_3) (h3b_mem ▸ hCfg23_3)
    (fun hp si' hsi' h' hh' => by
      rw [h3b_mem, llmBssAddr_add]; obtain ⟨h5, h4⟩ := hNewBnd si' hsi' h' hh'
      rw [Nat.add_mul, Nat.one_mul] at h4 h5; exact llmBss_canRead h3mem (by omega))
    (fun hp si' hsi' h' hh' => by
      rw [h3b_mem, llmBssAddr_add, llmBssAddr_add]
      have h1 := hCpFit hp; obtain ⟨h3, h2⟩ := hPersBnd si' hsi' h' hh'
      rw [Nat.add_mul, Nat.one_mul] at h2; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h3
      exact llmBss_canWrite h3mem (by omega)) ?_
  intro s4 h4r h4pc hf4' hWriteRes h4os' h4dev' h4reg
  have hf4 : MemFramePreserved s3.cpu.mem s4.cpu.mem := h3b_mem ▸ hf4'
  have h4os : s4.cpu.os = s3.cpu.os := h4os'.trans h3b_os
  have h4dev : s4.dev = s3.dev := h4dev'.trans h3b_dev
  rw [h3b_mem] at hWriteRes
  have h4code := (llmMemOk_of_frame h3mem hf4).codeLoaded
  have h4_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s4.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    rw [h4reg r hr1 hr2, hs3b]
    have hne := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 2 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    exact h3_reg r hr1 hr2
  have h4_unch_slot : ∀ a,
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
      s4.cpu.mem.read8 a = s3.cpu.mem.read8 a := fun a ha => by
    by_cases hp : p0 < spec.ctxLen - 1
    · dsimp only at hWriteRes; simp only [hp, ↓reduceIte] at hWriteRes
      refine hWriteRes.2 a fun si' hsi' h' hh' b' hb' heq => ?_
      rw [llmBssAddr_add, llmBssAddr_add] at heq
      have h1 := hCpFit hp; obtain ⟨h3, h2⟩ := hPersBnd si' hsi' h' hh'
      rw [Nat.add_mul, Nat.one_mul] at h2; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h3
      exact ha (2 * c.layerStart * P.L.bundle.bss.kvPersistBytes +
        (si' * P.L.bundle.bss.kvPersistBytes + p0 * P.L.bundle.bss.kvRowBytes +
          h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b')) (by omega) (by rw [← Nat.add_assoc]; exact heq)
    · dsimp only at hWriteRes; simp only [hp, ↓reduceIte] at hWriteRes; rw [hWriteRes]
  -- Steps 230..232: increment `x24`, advance `x25` by 64, branch back to 204
  refine ls_addImm 230 (.gpr 24#5) (.gpr 24#5) 1#12 false (BitVec.ofNat 64 (ci + 1)) h4r h4pc h4code
    (by simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h4_reg 24#5 (by decide) (by decide), hx24,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
  refine ls_addImm 231 (.gpr 25#5) (.gpr 25#5) 64#12 false (llmRodataAddr (P.L.preTableOff + 64 * (ci + 1)))
    (by simp [h4r]) rfl h4code
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (25#5 == 31#5) = false by decide, show (25#5 == 24#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, h4_reg 25#5 (by decide) (by decide), hx25, llmRodataAddr,
          show BitVec.zeroExtend 64 64#12 = BitVec.ofNat 64 64 from rfl]
        rw [bv64_add_ofNat_pack]; exact congrArg (BitVec.ofNat 64) (by omega)) ?_
  refine ls_b 232 204 0xffffffffffffff90#64 (by simp [h4r]) rfl h4code ?_
  apply srv_with_state; intro s5 hs5
  have h5_mem : s5.cpu.mem = s4.cpu.mem := by rw [hs5]; rfl
  have h5_os : s5.cpu.os = s3.cpu.os := by rw [hs5]; exact h4os
  have h5_dev : s5.dev = s3.dev := by rw [hs5]; exact h4dev
  have h5_reg_hi : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 24#5 → r ≠ 25#5 →
      s5.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr24 hr25 => by
    rw [hs5]; have hne := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne hr25, beq_false_of_ne hr24, Bool.false_eq_true, ↓reduceIte]
    exact h4_reg r hr1 hr2
  exact hCont s5 (by rw [hs5]; simp [h4r]) (by rw [hs5]; rfl) (h5_mem ▸ hf4)
    (h5_mem ▸ hWriteRes) (fun a ha => by rw [h5_mem]; exact h4_unch_slot a ha) h5_os h5_dev
    (by rw [hs5]; simp [readReg64_writeReg64_gpr])
    (by rw [hs5]; simp [readReg64_writeReg64_gpr]) h5_reg_hi

/-- Pure memory-preservation bridge from `s, s1, s2, s3` to `s5` at `pcAt 204`. -/
private theorem prefill_post_mem_preserve {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {slotIdx p0 ci : Nat} {cos sin mask : Machine.Surface UInt16}
    {outSurfs : Array (Machine.Surface UInt16)}
    {m0 m1 m2 m3 m5 : Arm64.Memory}
    (hs : slotIdx < spec.maxSlots)
    (hci : ci < spec.prefillChunks.size)
    (hOutSz : outSurfs.size = 1 + 2 * (spec.prefillChunks[ci]'hci).layerCount)
    (hSlotFds : ∀ j < P.L.bundle.numProgs, m0.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j))
    (hReqPos : m0.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0)
    (hCosMem : m0.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes cos)
    (hSinMem : m0.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes sin)
    (hMaskMem : m0.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskPreBytes = surfaceToBytes mask)
    (h1_presRM : ∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
      m1.read8 (llmBssAddr P.L off) = m0.read8 (llmBssAddr P.L off))
    (hOutUnch2 : ∀ a, (∀ j < 2 * (P.L.bundle.bss.xPreBytes / 2),
        a ≠ llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff) + BitVec.ofNat 64 j) →
      m2.read8 a = m1.read8 a)
    (h2_xNextMem : m2.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
      P.L.bundle.bss.xPreBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[0]'(by omega))))
    (hOutUnch3 : ∀ a, (∀ j < 2 * (2 * (spec.prefillChunks[ci]'hci).layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)),
        a ≠ llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff + BitVec.ofNat 64 j) →
      m3.read8 a = m2.read8 a)
    (h3_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      m3.read8 a = m0.read8 a)
    (h5_unch_slot : ∀ a,
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
      m5.read8 a = m3.read8 a) :
    (∀ j < P.L.bundle.numProgs, m5.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j)) ∧
    m5.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0 ∧
    m5.readBytes (llmBssAddr P.L (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
      P.L.bundle.bss.xPreBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs.getD 0 #[])) ∧
    m5.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes cos ∧
    m5.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes sin ∧
    m5.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskPreBytes = surfaceToBytes mask := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hMaxP := P.hMaxPreLayers ci hci
  let c := spec.prefillChunks[ci]'hci
  let xOutOff := if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff
  have hKvHalf : 2 * (2 * c.layerCount * (P.L.bundle.bss.kvNewPreBytes / 2)) ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * c.layerCount), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hPres35 : ∀ off len, off + len ≤ P.L.bundle.bss.kvBaseOff →
      m5.readBytes (llmBssAddr P.L off) len = m3.readBytes (llmBssAddr P.L off) len := fun off len hle => by
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < len := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact h5_unch_slot _ fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have hXOutNext : (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff) = xOutOff := by
    dsimp only [xOutOff]; by_cases h : ci % 2 = 0
    · have h1 : (ci + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : ci % 2 = 1 := by omega
      have h1 : (ci + 1) % 2 = 0 := by omega
      simp [h0, h1]
  have hOut0GetD : outSurfs.getD 0 #[] = outSurfs[0]'(by omega) := by
    simp [Array.getD, show 0 < outSurfs.size by omega]
  have h5_xMem : m5.readBytes (llmBssAddr P.L (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
      P.L.bundle.bss.xPreBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs.getD 0 #[])) := by
    rw [hXOutNext, hOut0GetD, ← h2_xNextMem]
    rw [hPres35 xOutOff P.L.bundle.bss.xPreBytes (by have := P.L.bssBounds.xPre_le_xBuf; dsimp only [xOutOff]; split <;> omega)]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.xPreBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact hOutUnch3 _ fun j hj => by
      rw [llmBssAddr_add]; have := P.L.bssBounds.xPre_le_xBuf; have hmp1 := hMaxP.1
      dsimp only [c] at hj hmp1 hKvHalf
      exact llmBss_addr_ne_of_lt P.L (by dsimp only [xOutOff]; split <;> omega) (by omega) (by dsimp only [xOutOff]; split <;> omega)
  have hPres05 : ∀ off len, P.L.bundle.bss.cosScratchOff ≤ off → off + len ≤ P.L.bundle.bss.kvNewScratchOff →
      m5.readBytes (llmBssAddr P.L off) len = m0.readBytes (llmBssAddr P.L off) len := fun off len h1 h2 => by
    rw [hPres35 off len (by omega)]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < len := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    rw [hOutUnch3 _ (fun j hj => by
          rw [llmBssAddr_add]; have hmp1 := hMaxP.1; dsimp only [c] at hj hmp1 hKvHalf
          exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        hOutUnch2 _ (fun j hj => by
          rw [llmBssAddr_add]; have := P.L.bssBounds.xPre_le_xBuf
          exact (llmBss_addr_ne_of_lt P.L (by split <;> omega) (by omega) (by split <;> omega)).symm),
        h1_presRM _ (by omega) (by omega)]
  have hRP := P.L.bssBounds.ropePre_le_ropeBuf; have hMP := P.L.bssBounds.maskPre_le_maskBuf
  refine ⟨?_, ?_, h5_xMem,
    by rw [hPres05 _ _ (by omega) (by omega)]; exact hCosMem,
    by rw [hPres05 _ _ (by omega) (by omega)]; exact hSinMem,
    by rw [hPres05 _ _ (by omega) (by omega)]; exact hMaskMem⟩
  · intro j hj; rw [← hSlotFds j hj]
    refine read64_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add, h5_unch_slot _ (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
    exact h3_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  · rw [← hReqPos]; refine read32_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add, h5_unch_slot _ (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
    exact h3_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))

/-- Post-exec half of `prefill_chunk_loop_run` (`pcAt 214..232`): checks NaN & canonicalizes `-0.0`
    on `xOut` and `kvNewScratch`, writes new KV via `fn_write_kv_prefill`, increments `x24`/`x25`,
    and jumps back to `pcAt 204` (or short-circuits to `pcAt 247` on any NaN fault). -/
theorem prefill_chunk_post_214 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx p0 ci execsAcc stageSteps : Nat}
    {cos sin mask xCur : Machine.Surface UInt16}
    {kCache vCache : Array (Machine.Surface UInt16)}
    {outSurfs : Array (Machine.Surface UInt16)}
    {s s1 : VaneState} {tr tr1 : List VaneEffect}
    (hs : slotIdx < spec.maxSlots)
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hP0Fit : p0 + spec.prefillLen ≤ spec.ctxLen)
    (hci : ci < spec.prefillChunks.size)
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers)
    (hkD : ∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl)))
    (hvD : ∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl)))
    (hkC : ∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl)))
    (hvC : ∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl)))
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hwt : WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size)
    (hAneOpen : ∀ j < P.L.bundle.numProgs, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true)
    (hSlotFds : ∀ j < P.L.bundle.numProgs, s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j))
    (hAneSlots : ∀ j (hj : j < P.L.bundle.numProgs),
      let vh := P.progVh j (P.progsLen.symm ▸ hj)
      ∃ prog : AneLoadedProg,
        s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
        prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
        verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps))
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0)
    (hCosMem : s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes cos)
    (hSinMem : s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes sin)
    (hMaskMem : s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskPreBytes = surfaceToBytes mask)
    (hkMem : ∀ l (hl : l < spec.numLayers),
      s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)))
    (hvMem : ∀ l (hl : l < spec.numLayers),
      s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)))
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ci)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.preTableOff + 64 * ci))
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (h1r : s1.cpu.status = .Running) (h1pc : s1.cpu.pc = pcAt 214)
    (hf01 : MemFramePreserved s.cpu.mem s1.cpu.mem)
    (h1_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s1.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (h1_presRM : ∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
      s1.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off))
    (h1osTot : s1.cpu.os = s.cpu.os) (h1devTot : s1.dev = s.dev)
    (hEx1 : accelExecCount tr1 = accelExecCount tr + stageSteps)
    (hOp1 : aneOpenCount tr1 = aneOpenCount tr)
    (hLd1 : aneLoadCount tr1 = aneLoadCount tr)
    (hCl1 : aneCloseCount tr1 = aneCloseCount tr)
    (h1_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hOutSz : outSurfs.size = 1 + 2 * (spec.prefillChunks[ci]'hci).layerCount)
    (hOut0Dim : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := spec.prefillLen } (outSurfs[0]'(by omega)))
    (hOutKvDim : ∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim } (outSurfs[1 + si]'(by omega)))
    (hOut0Mem1 : s1.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
      P.L.bundle.bss.xPreBytes = surfaceToBytes (outSurfs[0]'(by omega)))
    (hOutKvMem1 : ∀ si (hsi : si < 2 * (spec.prefillChunks[ci]'hci).layerCount),
      s1.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
        P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)))
    (hRunUnfold : runPrefillChunksAux spec srv.execCounts cos sin mask p0 ci xCur kCache vCache execsAcc =
      match firstNaNInSurfaces outSurfs with
      | some _ => some (.nanFault (execsAcc + stageSteps))
      | none =>
        let xNext := canonicalizeNegZeroSurface (outSurfs.getD 0 #[])
        let (kCache', vCache') := applyPrefillKVUpdatesAux spec outSurfs p0 (spec.prefillChunks[ci]'hci).layerStart 0 (spec.prefillChunks[ci]'hci).layerCount kCache vCache
        runPrefillChunksAux spec srv.execCounts cos sin mask p0 (ci + 1) xNext kCache' vCache' (execsAcc + stageSteps))
    (hcont : ∀ outcome s' tr',
      runPrefillChunksAux spec srv.execCounts cos sin mask p0 ci xCur kCache vCache execsAcc = some outcome →
      s'.cpu.status = .Running →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      aneOpenCount tr' = aneOpenCount tr →
      aneLoadCount tr' = aneLoadCount tr →
      aneCloseCount tr' = aneCloseCount tr →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (match outcome with
       | .ok kFin vFin execsFin =>
         s'.cpu.pc = pcAt 256 ∧
         accelExecCount tr' + execsAcc = accelExecCount tr + execsFin ∧
         ∃ (hkFin : kFin.size = spec.numLayers) (hvFin : vFin.size = spec.numLayers),
         (∀ l (hl : l < spec.numLayers),
           SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kFin[l]'(hkFin.symm ▸ hl)) ∧
           SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vFin[l]'(hvFin.symm ▸ hl)) ∧
           SurfaceClean (kFin[l]'(hkFin.symm ▸ hl)) ∧ SurfaceClean (vFin[l]'(hvFin.symm ▸ hl)) ∧
           s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
             (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
             surfaceToBytes (kFin[l]'(hkFin.symm ▸ hl)) ∧
           s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
             (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
             surfaceToBytes (vFin[l]'(hvFin.symm ▸ hl)))
       | .nanFault execsFin =>
         s'.cpu.pc = pcAt 247 ∧
         accelExecCount tr' + execsAcc = accelExecCount tr + execsFin) →
      VaneServerStepReachesTrace .h17 done s' tr')
    (hNext : ∀ {xNext : Machine.Surface UInt16} {kNext vNext : Array (Machine.Surface UInt16)}
      {s5 : VaneState} {tr5 : List VaneEffect},
      SurfaceHasDims { c := spec.hiddenSize, h := 1, w := spec.prefillLen } xNext →
      SurfaceClean xNext →
      (hkSz5 : kNext.size = spec.numLayers) → (hvSz5 : vNext.size = spec.numLayers) →
      (∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kNext[l]'(hkSz5.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vNext[l]'(hvSz5.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (kNext[l]'(hkSz5.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (vNext[l]'(hvSz5.symm ▸ hl))) →
      s5.cpu.status = .Running → s5.cpu.pc = pcAt 204 →
      LlmMemOk P.L ctx s5.cpu.mem → WeightsMappedOk P.L s5.cpu.mem wBase srv.bundleBytes.size →
      (∀ j < P.L.bundle.numProgs, isAneFd s5.cpu.os (BitVec.ofNat 64 (5 + j)) = true) →
      (∀ j < P.L.bundle.numProgs, s5.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j)) →
      (∀ j (hj : j < P.L.bundle.numProgs),
        let vh := P.progVh j (P.progsLen.symm ▸ hj)
        ∃ prog : AneLoadedProg,
          s5.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
          prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
          verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps)) →
      s5.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0 →
      s5.cpu.mem.readBytes (llmBssAddr P.L (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
        P.L.bundle.bss.xPreBytes = surfaceToBytes xNext →
      s5.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes cos →
      s5.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes sin →
      s5.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskPreBytes = surfaceToBytes mask →
      (∀ l (hl : l < spec.numLayers),
        s5.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kNext[l]'(hkSz5.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        s5.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vNext[l]'(hvSz5.symm ▸ hl))) →
      s5.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR →
      s5.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff →
      s5.cpu.readReg64 (.gpr 22#5) = wBase →
      s5.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s5.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (ci + 1) →
      s5.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.preTableOff + 64 * (ci + 1)) →
      s5.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      (∀ outcome s' tr',
        runPrefillChunksAux spec srv.execCounts cos sin mask p0 (ci + 1) xNext kNext vNext (execsAcc + stageSteps) = some outcome →
        s'.cpu.status = .Running → MemFramePreserved s5.cpu.mem s'.cpu.mem →
        (∀ a,
          (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
          (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
          (∀ off < P.L.bundle.bss.kvSlotStride,
            a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
          s'.cpu.mem.read8 a = s5.cpu.mem.read8 a) →
        s'.cpu.os = s5.cpu.os → s'.dev = s5.dev →
        aneOpenCount tr' = aneOpenCount tr5 → aneLoadCount tr' = aneLoadCount tr5 → aneCloseCount tr' = aneCloseCount tr5 →
        (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s'.cpu.readReg64 (.gpr r) = s5.cpu.readReg64 (.gpr r)) →
        (match outcome with
         | .ok kFin vFin execsFin =>
           s'.cpu.pc = pcAt 256 ∧
           accelExecCount tr' + (execsAcc + stageSteps) = accelExecCount tr5 + execsFin ∧
           ∃ (hkFin : kFin.size = spec.numLayers) (hvFin : vFin.size = spec.numLayers),
           (∀ l (hl : l < spec.numLayers),
             SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kFin[l]'(hkFin.symm ▸ hl)) ∧
             SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vFin[l]'(hvFin.symm ▸ hl)) ∧
             SurfaceClean (kFin[l]'(hkFin.symm ▸ hl)) ∧ SurfaceClean (vFin[l]'(hvFin.symm ▸ hl)) ∧
             s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
               (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
               surfaceToBytes (kFin[l]'(hkFin.symm ▸ hl)) ∧
             s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
               (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
               surfaceToBytes (vFin[l]'(hvFin.symm ▸ hl)))
         | .nanFault execsFin =>
           s'.cpu.pc = pcAt 247 ∧
           accelExecCount tr' + (execsAcc + stageSteps) = accelExecCount tr5 + execsFin) →
        VaneServerStepReachesTrace .h17 done s' tr') →
      VaneServerStepReachesTrace .h17 done s5 tr5) :
    VaneServerStepReachesTrace .h17 done s1 tr1 := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  let c := spec.prefillChunks[ci]'hci
  have hCBnd := specValid_prefillChunk_bounds P.specValid ci hci
  refine prefill_post_canon_x_214 hHasPre hci hmem hx19 hx25 h1r h1pc hf01 h1_unch h1_reg
    hOutSz hOut0Dim hOut0Mem1 hOutKvMem1 ?_ ?_
  · intro badX s2 hFX h2r h2pc hf2 h2_unch h2os h2dev h2_reg
    have hNanTot := firstNaNInSurfaces_head_some (by omega) hFX
    refine hcont (.nanFault (execsAcc + stageSteps)) s2 tr1 (by rw [hRunUnfold, hNanTot]) h2r
      (hf01.trans hf2) (fun a haLA haScr _ => h2_unch a haLA haScr)
      (h2os.trans h1osTot) (h2dev.trans h1devTot) hOp1 hLd1 hCl1
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h2_reg _ (by decide) (by decide))
      ⟨h2pc, by omega⟩
  · intro s2 hFX h2r h2pc h2_x0 hf2 hOutUnch2 h2_unch h2os h2dev h2_reg h2_xNextMem hOutKvMem2
    have hSurfsSplit := firstNaNInSurfaces_head_none (by omega) hFX
    refine prefill_post_canon_kv_217 hHasPre hci hmem hx19 hx25 h2r h2pc h2_x0 (hf01.trans hf2)
      h2_unch h2_reg hOutSz hOutKvDim hOutKvMem2 ?_ ?_
    · intro badKv s3 hFKv h3r h3pc hf3 h3_unch h3os h3dev h3_reg
      have hNanTot : firstNaNInSurfaces outSurfs = some ((outSurfs[0]'(by omega)).size + badKv) := by
        rw [hSurfsSplit, hFKv]; rfl
      refine hcont (.nanFault (execsAcc + stageSteps)) s3 tr1 (by rw [hRunUnfold, hNanTot]) h3r
        ((hf01.trans hf2).trans hf3) (fun a haLA haScr _ => h3_unch a haLA haScr)
        (h3os.trans (h2os.trans h1osTot)) (h3dev.trans (h2dev.trans h1devTot)) hOp1 hLd1 hCl1
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h3_reg _ (by decide) (by decide))
        ⟨h3pc, by omega⟩
    · intro s3 hFKv h3r h3pc h3_x0 hf3 hOutUnch3 h3_unch h3os h3dev h3_reg hOutKvNN h3_kvCanonMem
      have hNanTot : firstNaNInSurfaces outSurfs = none := by rw [hSurfsSplit, hFKv]; rfl
      have hf03 := (hf01.trans hf2).trans hf3
      refine prefill_post_write_kv_224 hs hHasPre hP0Fit hci hmem hReqPos hx19 hx24 hx25 hx26
        h3r h3pc h3_x0 hf03 h3_unch h3_reg ?_
      intro s5 h5r h5pc hf35 hWriteRes h5_unch_slot h5os h5dev h5_x24 h5_x25 h5_reg_hi
      have hf05 := hf03.trans hf35
      have h5osTot : s5.cpu.os = s.cpu.os := h5os.trans (h3os.trans (h2os.trans h1osTot))
      have h5devTot : s5.dev = s.dev := h5dev.trans (h3dev.trans (h2dev.trans h1devTot))
      have h5_kv3 := llmSlotMatchesMem_after_writeKVPrefill P hs hHasPre hP0Fit hCBnd.2 hkSz hvSz hkD hvD hkC hvC
        (fun l hl => by
          rw [← hkMem l hl]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hInS := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hInS
          exact h3_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
        (fun l hl => by
          rw [← hvMem l hl]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hInS := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
          simp only [↓reduceIte] at hInS
          exact h3_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
        hOutSz hOutKvDim hOutKvNN h3_kvCanonMem hWriteRes
      obtain ⟨h5_slotFds, h5_reqPos, h5_xMem, h5_cos, h5_sin, h5_mask⟩ :=
        prefill_post_mem_preserve P hs hci hOutSz hSlotFds hReqPos hCosMem hSinMem hMaskMem
          h1_presRM hOutUnch2 h2_xNextMem hOutUnch3 h3_unch h5_unch_slot
      have hOut0GetD : outSurfs.getD 0 #[] = outSurfs[0]'(by omega) := by
        simp [Array.getD, show 0 < outSurfs.size by omega]
      let kvRes := applyPrefillKVUpdatesAux spec outSurfs p0 c.layerStart 0 c.layerCount kCache vCache
      refine hNext (xNext := canonicalizeNegZeroSurface (outSurfs.getD 0 #[]))
        (kNext := kvRes.1) (vNext := kvRes.2) (s5 := s5) (tr5 := tr1)
        (hOut0GetD ▸ surfaceHasDims_canonicalize hOut0Dim)
        (hOut0GetD ▸ surfaceClean_canonicalizeNegZeroSurface hFX)
        h5_kv3.1 h5_kv3.2.1
        (fun l hl => (h5_kv3.2.2 l hl).1) (fun l hl => (h5_kv3.2.2 l hl).2.1)
        (fun l hl => (h5_kv3.2.2 l hl).2.2.1) (fun l hl => (h5_kv3.2.2 l hl).2.2.2.1)
        h5r h5pc (llmMemOk_of_frame hmem hf05) (weightsMappedOk_of_frame hwt hf05)
        (by rw [h5osTot]; exact hAneOpen) h5_slotFds (by rw [h5devTot]; exact hAneSlots)
        h5_reqPos h5_xMem h5_cos h5_sin h5_mask
        (fun l hl => (h5_kv3.2.2 l hl).2.2.2.2.1) (fun l hl => (h5_kv3.2.2 l hl).2.2.2.2.2)
        (by rw [h5_reg_hi 19#5 (by decide) (by decide) (by decide) (by decide), hx19])
        (by rw [h5_reg_hi 20#5 (by decide) (by decide) (by decide) (by decide), hx20])
        (by rw [h5_reg_hi 22#5 (by decide) (by decide) (by decide) (by decide), hx22])
        (by rw [h5_reg_hi 23#5 (by decide) (by decide) (by decide) (by decide), hx23])
        h5_x24 h5_x25
        (by rw [h5_reg_hi 26#5 (by decide) (by decide) (by decide) (by decide), hx26]) ?_
      intro outcome s' tr' hRun' hrun' hf' hUnch' hos' hdev' hOp' hLd' hCl' hreg' hOut'
      refine hcont outcome s' tr' (by rw [hRunUnfold, hNanTot]; exact hRun') hrun'
        (hf05.trans hf')
        (fun a haLA haScr haKv => by rw [hUnch' a haLA haScr haKv, h5_unch_slot a haKv, h3_unch a haLA haScr])
        (hos'.trans h5osTot) (hdev'.trans h5devTot) (hOp'.trans hOp1) (hLd'.trans hLd1) (hCl'.trans hCl1)
        (fun r hr => by
          rw [hreg' r hr]
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact h5_reg_hi _ (by decide) (by decide) (by decide) (by decide)) ?_
      cases outcome with
      | ok kFin vFin execsFin =>
        rcases hOut' with ⟨hpc', hEx', h1, h2, h3⟩
        exact ⟨hpc', by omega, h1, h2, h3⟩
      | nanFault execsFin =>
        rcases hOut' with ⟨hpc', hEx'⟩
        exact ⟨hpc', by omega⟩

end Vane.Proofs.Elf.LlmPrefill
