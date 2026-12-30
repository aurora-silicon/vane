module

public import Vane.Proofs.Elf.Server.Loader
public import Vane.Spec.FrozenVerifyChain
public import Vane.Proofs.Elf.Core.Padding

import all Vane.Hwx
import all Vane.Backend.Partition
import all Vane.Proofs.Elf.Core.Plan
import all Vane.Proofs.Elf.Core.Padding
import Vane.Proofs.Elf.Server.Rodata
import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.OutputPadding
import Vane.Proofs.Elf.OutputPadding.Core
import Vane.Proofs.ConcurrentSync.Core.Deadlock

public section

/-!
# `VaneServer` Stage Memory Bridge (`Vane.Proofs.Elf.ServerExecBridge`)

Proves `SrvBssStageInv`, `srvStage_exec_buffers_ok`, `srvStage_write_outputs_ok`, and whole-graph
output collection (`single` zero-copy and multi-output `gather`) for `CompiledServerPlan` and
`ServerMemOk`, reusing all generic `Surface`/`Padding`/`OutputPadding` proofs directly.
-/

namespace Vane.Proofs.Elf.ServerExecBridge

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Ane
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.OutputPadding
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerRodata

-- ============================================================================
-- 0. Complete Concurrent Schedule Existence & Surface Byte-Slice Helpers
-- ============================================================================

private def taskDoneCount (st : ConcState) (i : Nat) : Nat :=
  (if st.s1Done i then 1 else 0) + (if st.s2Done i then 1 else 0) +
  (if st.cDone i then 1 else 0) + (if st.rDone i then 1 else 0)

private def totalDoneCount : Nat → ConcState → Nat
  | 0, _ => 0
  | n + 1, st => totalDoneCount n st + taskDoneCount st n

private theorem totalDoneCount_le (n : Nat) (st : ConcState) :
    totalDoneCount n st ≤ 4 * n := by
  induction n with
  | zero => simp [totalDoneCount]
  | succ k ih =>
    unfold totalDoneCount taskDoneCount
    cases st.s1Done k <;> cases st.s2Done k <;> cases st.cDone k <;> cases st.rDone k <;> simp <;> omega

private def microOpTaskIdx : MicroOp → Nat
  | .s1 t | .s2 t | .c t | .r t => t

private theorem totalDoneCount_step_succ {fps : Array VerifiedTaskFootprint} {st : ConcState}
    {m : MicroOp} (hen : canStartOp fps st m) :
    totalDoneCount fps.size (setMicroOpDone st m) = totalDoneCount fps.size st + 1 := by
  have hTask : ∀ j, j ≠ microOpTaskIdx m → taskDoneCount (setMicroOpDone st m) j = taskDoneCount st j := by
    intro j hj
    cases m with
    | s1 t | s2 t | c t | r t =>
      simp only [microOpTaskIdx] at hj
      simp [taskDoneCount, setMicroOpDone, hj]
  have hSelf : taskDoneCount (setMicroOpDone st m) (microOpTaskIdx m) = taskDoneCount st (microOpTaskIdx m) + 1 := by
    cases m with
    | s1 t =>
      have hf : st.s1Done t = false := hen.2.1
      unfold taskDoneCount setMicroOpDone microOpTaskIdx
      cases st.s2Done t <;> cases st.cDone t <;> cases st.rDone t <;> simp [hf]
    | s2 t =>
      have hf : st.s2Done t = false := hen.2.1
      unfold taskDoneCount setMicroOpDone microOpTaskIdx
      cases st.s1Done t <;> cases st.cDone t <;> cases st.rDone t <;> simp [hf]
    | c t =>
      have hf : st.cDone t = false := hen.2.1
      unfold taskDoneCount setMicroOpDone microOpTaskIdx
      cases st.s1Done t <;> cases st.s2Done t <;> cases st.rDone t <;> simp [hf]
    | r t =>
      have hf : st.rDone t = false := hen.2.1
      unfold taskDoneCount setMicroOpDone microOpTaskIdx
      cases st.s1Done t <;> cases st.s2Done t <;> cases st.cDone t <;> simp [hf]
  have hgen : ∀ n,
      (microOpTaskIdx m < n → totalDoneCount n (setMicroOpDone st m) = totalDoneCount n st + 1) ∧
      (n ≤ microOpTaskIdx m → totalDoneCount n (setMicroOpDone st m) = totalDoneCount n st) := by
    intro n
    induction n with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ih =>
      rcases ih with ⟨ihLt, ihGe⟩
      constructor
      · intro hlt
        unfold totalDoneCount
        by_cases heq : microOpTaskIdx m = k
        · rw [ihGe (by omega), ← heq, hSelf, Nat.add_assoc]
        · rw [ihLt (by omega), hTask k (by omega)]; omega
      · intro hge
        unfold totalDoneCount
        rw [ihGe (by omega), hTask k (by omega)]
  have hmLt : microOpTaskIdx m < fps.size := by cases m <;> exact hen.1
  exact (hgen fps.size).1 hmLt

private theorem concTrace_snoc_local {fps : Array VerifiedTaskFootprint} {st0 st1 : ConcState}
    {tr : List MicroOp} {m : MicroOp}
    (htr : ConcTrace fps st0 tr st1) (hen : canStartOp fps st1 m) :
    ConcTrace fps st0 (tr ++ [m]) (setMicroOpDone st1 m) := by
  induction htr with
  | nil => exact .cons (.step hen) (.nil _)
  | cons hstep _ ih => exact .cons hstep (ih hen)

/-- Every verified footprint array with valid forward extended-header producers admits a complete
    concurrent micro-op schedule reaching `allDone`. -/
theorem exists_complete_concTrace {fps : Array VerifiedTaskFootprint} (hExt : ExtProducersValid fps) :
    ∃ (microTr : List MicroOp) (stEnd : ConcState),
      ConcTrace fps initConcState microTr stEnd ∧ allDone fps.size stEnd := by
  have hgo : ∀ (rem : Nat) (tr : List MicroOp) (st : ConcState),
      4 * fps.size - totalDoneCount fps.size st ≤ rem →
      ConcTrace fps initConcState tr st →
      ∃ (trEnd : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState trEnd stEnd ∧ allDone fps.size stEnd := by
    intro rem
    induction rem with
    | zero =>
      intro tr st hrem htr
      rcases Vane.Proofs.concurrent_deadlock_free fps hExt tr st htr with hdone | ⟨m, hen⟩
      · exact ⟨tr, st, htr, hdone⟩
      · have hle := totalDoneCount_le fps.size (setMicroOpDone st m)
        have hinc := totalDoneCount_step_succ hen
        omega
    | succ r ih =>
      intro tr st hrem htr
      rcases Vane.Proofs.concurrent_deadlock_free fps hExt tr st htr with hdone | ⟨m, hen⟩
      · exact ⟨tr, st, htr, hdone⟩
      · have hle := totalDoneCount_le fps.size st
        have hinc := totalDoneCount_step_succ hen
        exact ih (tr ++ [m]) (setMicroOpDone st m) (by omega) (concTrace_snoc_local htr hen)
  exact hgo (4 * fps.size) [] initConcState (by omega) (.nil _)

theorem alignedSurfaceBytes4D_eq_surfSpan {sh : Vane.View.Shape4D} (hn : sh.n = 1) :
    alignedSurfaceBytes4D sh = surfSpan (shape4DToDims sh) := by
  unfold alignedSurfaceBytes4D surfSpan surfPlane surfRow shape4DToDims Vane.Program.dmaLineBytes
  rw [hn, Nat.one_mul, Nat.mul_assoc]

private theorem alignedSurfaceBytes4D_mod64 (sh : Vane.View.Shape4D) :
    alignedSurfaceBytes4D sh % 64 = 0 := by
  unfold alignedSurfaceBytes4D Vane.Program.dmaLineBytes
  have h64 : Vane.Binary.alignUp (2 * sh.w) 64 % 64 = 0 := by
    have := surfSpan_dvd64 { c := 1, h := 1, w := sh.w }
    simpa [surfSpan, surfPlane, surfRow] using this
  rw [Nat.mul_mod, h64, Nat.mul_zero]

theorem surfaceOfBytes_eq_decodeBytesToSurface {ba : ByteArray} (heven : ba.size % 2 = 0) :
    surfaceOfBytes (α := UInt16) ba = .ok (decodeBytesToSurface ba) := by
  unfold surfaceOfBytes
  have hne : (ba.size % 2 != 0) = false := by simp [heven]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  apply Array.ext
  · simp [decodeBytesToSurface]
  · intro i hi1 hi2
    have hi : i < ba.size / 2 := by simpa [decodeBytesToSurface] using hi2
    simp only [Array.getElem_ofFn, decodeBytesToSurface, Fp16Codec.ofF16, id]
    have hsz : ba.data.size = ba.size := rfl
    have hlo : ba.get! (2 * i) = ba[2 * i]'(by omega) := by
      unfold ByteArray.get!; exact getElem!_pos _ _ (by omega)
    have hhi : ba.get! (2 * i + 1) = ba[2 * i + 1]'(by omega) := by
      unfold ByteArray.get!; exact getElem!_pos _ _ (by omega)
    rw [hlo, hhi]

private theorem bytesToByteArray_getElem (bs : List (BitVec 8)) (k : Nat)
    (hk : k < (bytesToByteArray bs).size) :
    (bytesToByteArray bs)[k]'hk = (bs[k]'(by simpa [bytesToByteArray_size] using hk)).toNat.toUInt8 := by
  have hk' : k < bs.length := by simpa [bytesToByteArray_size] using hk
  have hdata : (bytesToByteArray bs)[k]'hk =
      (bs.map (fun b : BitVec 8 => b.toNat.toUInt8)).toArray[k]'(by simp [hk']) := rfl
  rw [hdata, List.getElem_toArray, List.getElem_map]

private theorem decodeBytesToSurface_getD_of_zero {m : Arm64.Memory} {base : BitVec 64} {len j : Nat}
    (hlen : len % 2 = 0) (hj : j < len / 2)
    (h0 : m.read8 (base + BitVec.ofNat 64 (2 * j)) = 0#8)
    (h1 : m.read8 (base + BitVec.ofNat 64 (2 * j + 1)) = 0#8) :
    (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).getD j none = some 0x0000 := by
  have hSzBA : (bytesToByteArray (m.readBytes base len)).size = len := by
    rw [bytesToByteArray_size, readBytes_len]
  have hSzSurf : (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).size = len / 2 := by
    unfold decodeBytesToSurface; rw [Array.size_ofFn, hSzBA]
  have hAt : ∀ k (hk : k < len),
      (bytesToByteArray (m.readBytes base len))[k]'(hSzBA.symm ▸ hk) =
        (m.read8 (base + BitVec.ofNat 64 k)).toNat.toUInt8 := by
    intro k hk
    rw [bytesToByteArray_getElem, readBytes_getElem m base len k hk]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSzSurf.symm ▸ hj), Option.getD_some]
  unfold decodeBytesToSurface; rw [Array.getElem_ofFn]; dsimp only []
  have hba0 : (bytesToByteArray (m.readBytes base len))[2 * j]'(by rw [hSzBA]; omega) = 0 := by
    rw [hAt (2 * j) (by omega), h0]; rfl
  have hba1 : (bytesToByteArray (m.readBytes base len))[2 * j + 1]'(by rw [hSzBA]; omega) = 0 := by
    rw [hAt (2 * j + 1) (by omega), h1]; rfl
  simp [hba0, hba1]

private theorem decodeBytesToSurface_getD_of_slice {m : Arm64.Memory} {base : BitVec 64}
    {len off sz j : Nat} {srcSurf : Surface UInt16}
    (hoffEv : off % 2 = 0) (hszEv : sz % 2 = 0) (hfit : off + sz ≤ len)
    (hjLo : off / 2 ≤ j) (hjHi : j < off / 2 + sz / 2)
    (hslice : m.readBytes (base + BitVec.ofNat 64 off) sz = surfaceToBytes srcSurf) :
    (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).getD j none =
      (roundTripSurface srcSurf).getD (j - off / 2) none := by
  have hSzBA : (bytesToByteArray (m.readBytes base len)).size = len := by
    rw [bytesToByteArray_size, readBytes_len]
  have hSzSurf : (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).size = len / 2 := by
    unfold decodeBytesToSurface; rw [Array.size_ofFn, hSzBA]
  have hSrcSz : srcSurf.size = sz / 2 := by
    have h := congrArg List.length hslice
    rw [readBytes_len, surfaceToBytes_length] at h; omega
  have hSubIdx : j - off / 2 < srcSurf.size := by omega
  have hSubIdxRT : j - off / 2 < (roundTripSurface srcSurf).size := by rw [roundTripSurface_size]; exact hSubIdx
  have hByteEq : ∀ (d : Nat) (hd : d < sz),
      (bytesToByteArray (m.readBytes base len))[off + d]'(by rw [hSzBA]; omega) =
        (bytesOfSurface srcSurf)[d]'(by rw [bytesOfSurface_size]; omega) := by
    intro d hd
    have h1 : (bytesToByteArray (m.readBytes base len))[off + d]'(by rw [hSzBA]; omega) =
        (m.read8 (base + BitVec.ofNat 64 (off + d))).toNat.toUInt8 := by
      rw [bytesToByteArray_getElem, readBytes_getElem m base len (off + d) (by omega)]
    have h2 : m.read8 (base + BitVec.ofNat 64 (off + d)) =
        (surfaceToBytes srcSurf)[d]'(by rw [surfaceToBytes_length]; omega) := by
      have hadd : base + BitVec.ofNat 64 (off + d) = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 d := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hadd, ← readBytes_getElem m (base + BitVec.ofNat 64 off) sz d hd]
      have hcongr : ∀ {l1 l2 : List (BitVec 8)} (heq : l1 = l2) (k : Nat) (h1 : k < l1.length) (h2 : k < l2.length),
          l1[k]'h1 = l2[k]'h2 := by intro l1 l2 heq; subst heq; intros; rfl
      exact hcongr hslice d (by rw [readBytes_len]; exact hd) (by rw [surfaceToBytes_length]; omega)
    rw [h1, h2]
    have h3 : (surfaceToBytes srcSurf)[d]'(by rw [surfaceToBytes_length]; omega) =
        BitVec.ofNat 8 ((bytesOfSurface srcSurf)[d]'(by rw [bytesOfSurface_size]; omega)).toNat := by
      simp only [surfaceToBytes, byteArrayToBytes, List.getElem_map, Array.getElem_toList]; rfl
    rw [h3, BitVec.toNat_ofNat]
    have hlt : ((bytesOfSurface srcSurf)[d]'(by rw [bytesOfSurface_size]; omega)).toNat < 256 := UInt8.toNat_lt _
    rw [Nat.mod_eq_of_lt (show _ < 2 ^ 8 by omega)]
    exact UInt8.ofNat_toNat
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSzSurf.symm ▸ by omega), Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hSubIdxRT, Option.getD_some,
      roundTripSurface_getElem srcSurf (j - off / 2) hSubIdx]
  unfold decodeBytesToSurface; rw [Array.getElem_ofFn]; dsimp only []
  have h2j0 : 2 * j = off + 2 * (j - off / 2) := by omega
  have h2j1 : 2 * j + 1 = off + (2 * (j - off / 2) + 1) := by omega
  have hcongrBA : ∀ (a b : Nat) (heq : a = b)
      (ha : a < (bytesToByteArray (m.readBytes base len)).size)
      (hb' : b < (bytesToByteArray (m.readBytes base len)).size),
      (bytesToByteArray (m.readBytes base len))[a]'ha = (bytesToByteArray (m.readBytes base len))[b]'hb' := by
    intro a b heq; subst heq; intros; rfl
  have hlo : (bytesToByteArray (m.readBytes base len))[2 * j]'(by rw [hSzBA]; omega) =
      ((srcSurf[j - off / 2]'hSubIdx).getD 0x0000).toUInt8 := by
    rw [hcongrBA _ _ h2j0 _ (by rw [hSzBA]; omega), hByteEq (2 * (j - off / 2)) (by omega)]
    unfold bytesOfSurface; change (Array.ofFn _)[2 * (j - off / 2)]'_ = _
    rw [Array.getElem_ofFn]; dsimp only []
    have hmod : (2 * (j - off / 2) % 2 == 0) = true := by simp [Nat.mul_mod_right]
    have hdiv : 2 * (j - off / 2) / 2 = j - off / 2 := Nat.mul_div_cancel_left _ (by omega)
    simp only [hmod, ↓reduceIte, hdiv, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hSubIdx, Option.getD_some]
    cases srcSurf[j - off / 2]'hSubIdx <;> rfl
  have hhi : (bytesToByteArray (m.readBytes base len))[2 * j + 1]'(by rw [hSzBA]; omega) =
      (((srcSurf[j - off / 2]'hSubIdx).getD 0x0000) >>> 8).toUInt8 := by
    rw [hcongrBA _ _ h2j1 _ (by rw [hSzBA]; omega), hByteEq (2 * (j - off / 2) + 1) (by omega)]
    unfold bytesOfSurface; change (Array.ofFn _)[2 * (j - off / 2) + 1]'_ = _
    rw [Array.getElem_ofFn]; dsimp only []
    have hmod : ((2 * (j - off / 2) + 1) % 2 == 0) = false := by
      have : (2 * (j - off / 2) + 1) % 2 = 1 := by omega
      simp [this]
    have hdiv : (2 * (j - off / 2) + 1) / 2 = j - off / 2 := by omega
    simp only [hmod, Bool.false_eq_true, ↓reduceIte, hdiv, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hSubIdx, Option.getD_some]
    cases srcSurf[j - off / 2]'hSubIdx <;> rfl
  rw [hlo, hhi, u16_lo_hi_reconstruct]

private theorem resolveStageInputs_go_mono {blob : ByteArray}
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))}
    {inRefs : Array StageInputRef} {stageInSurfs : Array (Surface UInt16)}
    (j : Nat) (a : Array (Surface UInt16))
    (hgo : resolveStageInputs.go blob frame prevStageOuts inRefs j a = .ok stageInSurfs)
    (p : Nat) (hp : p < a.size) :
    ∃ hp' : p < stageInSurfs.size, stageInSurfs[p]'hp' = a[p]'hp := by
  induction hrm : inRefs.size - j generalizing j a with
  | zero =>
    rw [resolveStageInputs.go.eq_def] at hgo
    simp only [show ¬ j < inRefs.size by omega, ↓reduceDIte, Except.ok.injEq] at hgo
    subst hgo; exact ⟨hp, rfl⟩
  | succ r ihr =>
    rw [resolveStageInputs.go.eq_def] at hgo
    have hjlt : j < inRefs.size := by omega
    simp only [hjlt, ↓reduceDIte] at hgo
    cases hRef : inRefs[j]'hjlt with
    | graphInput gi' =>
      rw [hRef] at hgo
      cases hq : frame[gi']? with
      | none => simp [hq] at hgo
      | some s =>
        simp only [hq] at hgo
        rcases ihr (j + 1) (a.push s) hgo (by simp; omega) (by omega) with ⟨hp', heq⟩
        exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩
    | stageOutput ss' so' =>
      rw [hRef] at hgo
      cases hq : prevStageOuts[ss']?.bind (·[so']?) with
      | none => simp [hq] at hgo
      | some s =>
        simp only [hq] at hgo
        rcases ihr (j + 1) (a.push s) hgo (by simp; omega) (by omega) with ⟨hp', heq⟩
        exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩
    | staticConst o' b' =>
      rw [hRef] at hgo
      by_cases hfit : o' + b' ≤ blob.size
      · simp only [hfit, ↓reduceIte] at hgo
        rcases ihr (j + 1) _ hgo (by simp; omega) (by omega) with ⟨hp', heq⟩
        exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩
      · simp [hfit] at hgo
    | packed pb' sl' =>
      rw [hRef] at hgo
      cases hq : resolvePackedInputSlots frame prevStageOuts pb' sl' with
      | error e => simp [hq] at hgo
      | ok s =>
        simp only [hq] at hgo
        rcases ihr (j + 1) (a.push s) hgo (by simp; omega) (by omega) with ⟨hp', heq⟩
        exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩

-- ============================================================================
-- 1. `SrvBssStageInv` & Leaf Byte Readout
-- ============================================================================

structure SrvBssStageInv {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (frame : Array (Surface UInt16))
    (prevStageOuts : Array (Array (Surface UInt16)))
    (i : Nat) (m : Arm64.Memory) : Prop where
  frameSz : frame.size = P.vc.part.inputs.size
  inputsInBss : ∀ gi (hgi : gi < P.vc.part.inputs.size),
    let p := P.inLayout[gi]'(P.inLayout_len ▸ hgi)
    m.readBytes (srvBssAddr P.L p.1) p.2 = surfaceToBytes (frame[gi]'(frameSz.symm ▸ hgi))
  prevSz : prevStageOuts.size = i
  prevStages : ∀ k (hk : k < i) (hkS : k < P.L.numSlots),
    let st := P.vc.part.stages[k]'(P.stages_size ▸ hkS)
    let (outOff, outSpan) := P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)
    ∃ yHwx : Surface UInt16,
      prevStageOuts[k]'(prevSz.symm ▸ hk) = unpackStageOutputs st yHwx ∧
      m.readBytes (srvBssAddr P.L outOff) outSpan = surfaceToBytes yHwx ∧
      (∀ oi (hoi : oi < st.outputs.size),
        (st.outputs[oi]'hoi).shape.n = 1 ∧
        let d := shape4DToDims (st.outputs[oi]'hoi).shape
        let off := stagePackedOutOffset st.outputs oi
        ∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < Vane.Binary.alignUp (2 * d.w) 64 → xb % 2 = 0 →
          yHwx.getD ((off + ch * surfPlane d + r * surfRow d + xb) / 2) none = none)

theorem srvLeaf_readBytes_eq {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))}
    {i : Nat} {m : Arm64.Memory} (hinv : SrvBssStageInv P frame prevStageOuts i m)
    {leaf : StageInputLeafRef} {bssOff sz : Nat} {srcSurf : Surface UInt16}
    (hl : LeafBssResolved P.inLayout P.vc.part.stages P.stageOutBss i leaf bssOff sz)
    (hres : resolveStageInputLeaf frame prevStageOuts leaf = .ok srcSurf) :
    m.readBytes (srvBssAddr P.L bssOff) sz = surfaceToBytes srcSurf := by
  cases leaf with
  | graphInput gi =>
    rcases hl with ⟨hgi, hEq⟩
    have hgi' : gi < P.vc.part.inputs.size := P.inLayout_len ▸ hgi
    have hgiF : gi < frame.size := hinv.frameSz.symm ▸ hgi'
    simp only [resolveStageInputLeaf, Array.getElem?_eq_getElem hgiF, Except.ok.injEq] at hres
    subst hres; simpa [hEq] using hinv.inputsInBss gi hgi'
  | stageOutput srcStage srcOut =>
    rcases hl with ⟨hSrcLt, hs, hb, ho, hRelMod, _, _, hFit, hOffEq, hSzEq⟩
    have hSrcP : srcStage < prevStageOuts.size := hinv.prevSz.symm ▸ hSrcLt
    rcases hinv.prevStages srcStage hSrcLt (P.stages_size ▸ hs) with ⟨yHwx, hUnpEq, hReadY, hClean⟩
    have hOutSz : (prevStageOuts[srcStage]'hSrcP).size = (P.vc.part.stages[srcStage]'hs).outputs.size := by
      rw [hUnpEq]; unfold unpackStageOutputs; simp
    have hoP : srcOut < (prevStageOuts[srcStage]'hSrcP).size := hOutSz.symm ▸ ho
    simp only [resolveStageInputLeaf, Array.getElem?_eq_getElem hSrcP, Option.bind_some,
      Array.getElem?_eq_getElem hoP, Except.ok.injEq] at hres
    subst hres
    rw [hOffEq, hSzEq, srvReadBytes_subrange_bss m hFit, hReadY]
    have hSpanEq : alignedSurfaceBytes4D ((P.vc.part.stages[srcStage]'hs).outputs[srcOut]'ho).shape =
        surfSpan (shape4DToDims ((P.vc.part.stages[srcStage]'hs).outputs[srcOut]'ho).shape) :=
      alignedSurfaceBytes4D_eq_surfSpan (hClean srcOut ho).1
    have hLenY : 2 * yHwx.size = (P.stageOutBss[srcStage]'hb).2 := by
      have h := congrArg List.length hReadY
      rw [readBytes_len, surfaceToBytes_length] at h
      simp only [List.get_eq_getElem] at h ⊢; omega
    rw [hSpanEq, surfaceToBytes_slice_eq_unpackOutputSurface
      (d := shape4DToDims ((P.vc.part.stages[srcStage]'hs).outputs[srcOut]'ho).shape)
      (byteOff := stagePackedOutOffset (P.vc.part.stages[srcStage]'hs).outputs srcOut)
      (yHwx := yHwx) hRelMod (by simp only [List.get_eq_getElem] at hFit ⊢; omega) (hClean srcOut ho).2]
    congr 1
    have hcongr : ∀ {a b : Array (Surface UInt16)} (heq : a = b) (j : Nat) (hj1 : j < a.size) (hj2 : j < b.size),
        a[j]'hj1 = b[j]'hj2 := by intro a b heq; subst heq; intros; rfl
    exact ((hcongr hUnpEq srcOut hoP (by unfold unpackStageOutputs; simp; exact ho)).trans
      (by unfold unpackStageOutputs; rw [Array.getElem_ofFn]; rfl)).symm

-- ============================================================================
-- 2. Packed Input Refinement & Exec Buffer Bridge
-- ============================================================================

private theorem srvResolvePackedSlots_refines {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))}
    {i packOff physBytes : Nat} {slots : Array StageInputSlot} {slotCopies : List ElfCopyOp}
    {m0 m1 : Arm64.Memory} {res : Surface UInt16}
    (_hPhysPos : 0 < physBytes) (hPhysMod : physBytes % 64 = 0)
    (hInv0 : SrvBssStageInv P frame prevStageOuts i m0)
    (hPk : PackedSlotsMatched P.inLayout P.vc.part.stages P.stageOutBss i packOff physBytes 0 slots.toList slotCopies)
    (hCopied : ∀ cp ∈ slotCopies,
      m1.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen = m0.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen)
    (hGaps : ∀ off, packOff ≤ off → off < packOff + physBytes →
      (∀ cp ∈ slotCopies, off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
      m1.read8 (srvBssAddr P.L off) = 0#8)
    (hRes : resolvePackedInputSlots frame prevStageOuts physBytes slots = .ok res) :
    SurfaceRefines res (decodeBytesToSurface (bytesToByteArray (m1.readBytes (srvBssAddr P.L packOff) physBytes))) := by
  let rawSurf := decodeBytesToSurface (bytesToByteArray (m1.readBytes (srvBssAddr P.L packOff) physBytes))
  have hRawSz : rawSurf.size = physBytes / 2 := by
    unfold rawSurf decodeBytesToSurface; rw [Array.size_ofFn, bytesToByteArray_size, readBytes_len]
  unfold resolvePackedInputSlots at hRes
  have hGuardF : (physBytes == 0 || physBytes % 64 != 0 || slots.isEmpty) = false := by
    cases h : (physBytes == 0 || physBytes % 64 != 0 || slots.isEmpty)
    · rfl
    · simp [h] at hRes
  simp only [hGuardF, Bool.false_eq_true, ↓reduceIte] at hRes
  have hGo : ∀ (k prevEnd : Nat) (acc : Surface UInt16) (remCps : List ElfCopyOp),
      prevEnd % 2 = 0 → prevEnd ≤ physBytes →
      PackedSlotsMatched P.inLayout P.vc.part.stages P.stageOutBss i packOff physBytes prevEnd
        (slots.toList.drop k) remCps →
      (∀ cp ∈ remCps, cp ∈ slotCopies) →
      (∀ off, packOff + prevEnd ≤ off → off < packOff + physBytes →
        (∀ cp ∈ remCps, off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
        m1.read8 (srvBssAddr P.L off) = 0#8) →
      acc.size = physBytes / 2 →
      (∀ j, j < prevEnd / 2 → ∀ u, acc.getD j none = some u → rawSurf.getD j none = some u) →
      (∀ j, prevEnd / 2 ≤ j → j < physBytes / 2 → acc.getD j none = some 0x0000) →
      resolvePackedInputSlots.go frame prevStageOuts physBytes slots k prevEnd acc = .ok res →
      SurfaceRefines res rawSurf := by
    intro k
    induction hrem : slots.size - k generalizing k with
    | zero =>
      intro prevEnd acc remCps hPrevEv hPrevLe hPkRem _ hGapRem hAccSz hRefLo hZeroHi hGoEq
      rw [resolvePackedInputSlots.go.eq_def] at hGoEq
      simp only [show ¬ k < slots.size by omega, ↓reduceDIte, Except.ok.injEq] at hGoEq
      subst hGoEq
      have hDropNil : slots.toList.drop k = [] := by simp [List.drop_eq_nil_iff, show slots.size ≤ k by omega]
      rw [hDropNil] at hPkRem
      cases remCps with
      | cons _ _ => exact False.elim hPkRem
      | nil =>
        refine ⟨hAccSz.trans hRawSz.symm, fun j u hju => ?_⟩
        have hjLt : j < physBytes / 2 := by
          rw [Array.getD_eq_getD_getElem?] at hju
          by_cases hlt : j < acc.size
          · omega
          · rw [Array.getElem?_eq_none (by omega)] at hju; cases hju
        by_cases hlo : j < prevEnd / 2
        · exact hRefLo j hlo u hju
        · have hz := hZeroHi j (by omega) hjLt
          rw [hz, Option.some.injEq] at hju; subst hju
          exact decodeBytesToSurface_getD_of_zero (by omega) hjLt
            (by rw [srvBssAddr_add]; exact hGapRem (packOff + 2 * j) (by omega) (by omega) (fun _ h => by cases h))
            (by rw [srvBssAddr_add]; exact hGapRem (packOff + (2 * j + 1)) (by omega) (by omega) (fun _ h => by cases h))
    | succ r ih =>
      intro prevEnd acc remCps hPrevEv hPrevLe hPkRem hSubCps hGapRem hAccSz hRefLo hZeroHi hGoEq
      have hkLt : k < slots.size := by omega
      let sl := slots[k]'hkLt
      have hDropCons : slots.toList.drop k = sl :: slots.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hkLt]), Array.getElem_toList]
      rw [hDropCons] at hPkRem
      cases remCps with
      | nil => exact False.elim hPkRem
      | cons cp restCps =>
        rcases hPkRem with ⟨hOff64, hSzPos, hSz8, hPrevLeOff, hFit, hLeaf, hDstEq, hLenEq, hPkRest⟩
        rw [resolvePackedInputSlots.go.eq_def] at hGoEq
        simp only [hkLt, ↓reduceDIte] at hGoEq
        change (if sl.offsetBytes % 64 != 0 || prevEnd > sl.offsetBytes || sl.offsetBytes + sl.byteSize > physBytes then _ else _) = _ at hGoEq
        have hBadF : (sl.offsetBytes % 64 != 0 || prevEnd > sl.offsetBytes || sl.offsetBytes + sl.byteSize > physBytes) = false := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; exact ⟨⟨hOff64, by omega⟩, by omega⟩
        simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hGoEq
        change (match resolveStageInputLeaf frame prevStageOuts sl.src with | .error _ => _ | .ok _ => _) = _ at hGoEq
        cases hLeafRes : resolveStageInputLeaf frame prevStageOuts sl.src with
        | error e => simp [hLeafRes] at hGoEq
        | ok srcSurf =>
          simp only [hLeafRes] at hGoEq
          by_cases hSrcSz : srcSurf.size * 2 = sl.byteSize
          · change (if (srcSurf.size * 2 != sl.byteSize) = true then _ else _) = _ at hGoEq
            simp only [hSrcSz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hGoEq
            have hReadCp : m1.readBytes (srvBssAddr P.L packOff + BitVec.ofNat 64 sl.offsetBytes) sl.byteSize = surfaceToBytes srcSurf := by
              rw [srvBssAddr_add, ← hDstEq, ← hLenEq, hCopied cp (hSubCps cp List.mem_cons_self), hLenEq]
              exact srvLeaf_readBytes_eq hInv0 hLeaf hLeafRes
            have hRestDstGe : ∀ c ∈ restCps, packOff + (sl.offsetBytes + sl.byteSize) ≤ c.dstBssOff := by
              clear hGoEq hSubCps hGapRem hReadCp
              generalize slots.toList.drop (k + 1) = remSl at hPkRest
              generalize sl.offsetBytes + sl.byteSize = pe at hPkRest ⊢
              induction remSl generalizing pe restCps with
              | nil => cases restCps with | nil => intro c hc; cases hc | cons _ _ => exact False.elim hPkRest
              | cons s' r' ihs =>
                cases restCps with
                | nil => exact False.elim hPkRest
                | cons c' rc' =>
                  rcases hPkRest with ⟨_, _, _, hpe', _, _, hd', _, hrr⟩
                  intro c hc; rcases List.mem_cons.mp hc with rfl | hIn
                  · omega
                  · have := ihs _ _ hrr c hIn; omega
            let acc' := writeSurfaceSlice acc (sl.offsetBytes / 2) srcSurf
            refine ih (k + 1) (by omega) (sl.offsetBytes + sl.byteSize) acc' restCps
              (by omega) (by omega) hPkRest
              (fun c hc => hSubCps c (List.mem_cons_of_mem _ hc))
              (fun off hlo hhi hout => hGapRem off (by omega) hhi (fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hIn
                · exact Or.inr (by omega)
                · exact hout c hIn))
              (by unfold acc' writeSurfaceSlice; rw [Array.size_ofFn]; exact hAccSz)
              ?_ ?_ hGoEq
            · intro j hj u hju
              have hjLt : j < physBytes / 2 := by omega
              have hAcc'At : acc'.getD j none =
                  if sl.offsetBytes / 2 ≤ j ∧ j < sl.offsetBytes / 2 + srcSurf.size then
                    srcSurf.getD (j - sl.offsetBytes / 2) none
                  else acc.getD j none := by
                rw [Array.getD_eq_getD_getElem?,
                    Array.getElem?_eq_getElem (by unfold acc' writeSurfaceSlice; rw [Array.size_ofFn, hAccSz]; exact hjLt),
                    Option.getD_some]
                unfold acc' writeSurfaceSlice; rw [Array.getElem_ofFn]
                split
                · rfl
                · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]; rfl
              rw [hAcc'At] at hju
              by_cases hInSl : sl.offsetBytes / 2 ≤ j ∧ j < sl.offsetBytes / 2 + srcSurf.size
              · simp only [hInSl, and_self, ↓reduceIte] at hju
                have hRawSl := decodeBytesToSurface_getD_of_slice (m := m1) (base := srvBssAddr P.L packOff)
                  (len := physBytes) (off := sl.offsetBytes) (sz := sl.byteSize) (j := j)
                  (by omega) (by omega) hFit hInSl.1 (by omega) hReadCp
                rw [hRawSl]
                exact (surfaceRefines_roundTripSurface srcSurf).2 (j - sl.offsetBytes / 2) u hju
              · simp only [hInSl, ↓reduceIte] at hju
                by_cases hPre : j < prevEnd / 2
                · exact hRefLo j hPre u hju
                · have hz := hZeroHi j (by omega) hjLt
                  rw [hz, Option.some.injEq] at hju; subst hju
                  have hOutCp : ∀ c ∈ cp :: restCps,
                      (packOff + 2 * j < c.dstBssOff ∨ c.dstBssOff + c.byteLen ≤ packOff + 2 * j) ∧
                      (packOff + (2 * j + 1) < c.dstBssOff ∨ c.dstBssOff + c.byteLen ≤ packOff + (2 * j + 1)) := by
                    intro c hc; rcases List.mem_cons.mp hc with rfl | hIn
                    · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
                    · have := hRestDstGe c hIn; exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
                  exact decodeBytesToSurface_getD_of_zero (by omega) hjLt
                    (by rw [srvBssAddr_add]; exact hGapRem (packOff + 2 * j) (by omega) (by omega) (fun c hc => (hOutCp c hc).1))
                    (by rw [srvBssAddr_add]; exact hGapRem (packOff + (2 * j + 1)) (by omega) (by omega) (fun c hc => (hOutCp c hc).2))
            · intro j hjLo hjHi
              rw [Array.getD_eq_getD_getElem?,
                  Array.getElem?_eq_getElem (by unfold acc' writeSurfaceSlice; rw [Array.size_ofFn, hAccSz]; exact hjHi),
                  Option.getD_some]
              unfold acc' writeSurfaceSlice; rw [Array.getElem_ofFn]
              simp only [show ¬ (sl.offsetBytes / 2 ≤ j ∧ j < sl.offsetBytes / 2 + srcSurf.size) by omega, ↓reduceIte]
              have hz := hZeroHi j (by omega) hjHi
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at hz
              exact hz
          · change (if (srcSurf.size * 2 != sl.byteSize) = true then _ else _) = _ at hGoEq
            simp [hSrcSz] at hGoEq
  exact hGo 0 0 (zeroSurface physBytes) slotCopies (by omega) (Nat.zero_le _)
    (by simpa using hPk) (fun _ h => h) (fun off hlo hhi hout => hGaps off (by omega) hhi hout)
    (by unfold zeroSurface; simp) (fun _ h => by omega)
    (fun j _ hj => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by unfold zeroSurface; simp [hj]),
          Option.getD_some]; unfold zeroSurface; simp)
    hRes

private theorem srvResolveStageInputs_go_spec {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {frame : Array (Surface UInt16)}
    {prevStageOuts : Array (Array (Surface UInt16))} {i : Nat} (hi : i < P.L.numSlots)
    {m0 m1 : Arm64.Memory} (hMem1 : ServerMemOk P ctx m1)
    (hInv0 : SrvBssStageInv P frame prevStageOuts i m0)
    (hPresBelow : ∀ off < (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1,
      m1.read8 (srvBssAddr P.L off) = m0.read8 (srvBssAddr P.L off))
    (hCopied : ∀ cp ∈ (P.L.steps[i]'(P.steps_len ▸ hi)).copies,
      m1.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen = m0.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen) :
    let outOff := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1
    let outSpan := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2
    let endOff := P.stageEndBss[i]'(P.stageEndBss_len ▸ hi)
    let inRefs := (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs
    ∀ (surfs : List ValidatedSurface) (inIdx outCount curBss : Nat)
      (bufs : List ElfBufSpec) (copies : List ElfCopyOp)
      (acc stageInSurfs : Array (Surface UInt16)),
      outOff + outSpan ≤ curBss →
      (∀ cp ∈ copies, cp ∈ (P.L.steps[i]'(P.steps_len ▸ hi)).copies) →
      (∀ off, curBss ≤ off → off < endOff →
        (∀ cp ∈ copies, off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
        m1.read8 (srvBssAddr P.L off) = 0#8) →
      StageSurfsMatched P.L.constRodataOff P.vc.part.constantsBlob.size P.inLayout
        P.vc.part.stages P.stageOutBss i outOff outSpan inRefs surfs inIdx outCount curBss endOff bufs copies →
      acc.size = inIdx →
      resolveStageInputs.go P.vc.part.constantsBlob frame prevStageOuts inRefs inIdx acc = .ok stageInSurfs →
      checkExecBuffers m1 (surfs.zip (bufs.map (srvBufSpecToH16Buffer P.L))) = .ok ∧
      ∃ (inList : List (Surface UInt16)) (_ : inIdx + inList.length = stageInSurfs.size),
        readExecInputSurfaces m1 (surfs.zip (bufs.map (srvBufSpecToH16Buffer P.L))) = .ok inList ∧
        ∀ k (hk : k < inList.length),
          SurfaceRefines (stageInSurfs[inIdx + k]'(by omega)) (inList[k]'hk) := by
  intro outOff outSpan endOff inRefs surfs
  have hB := srvBss_bounds P
  have hBnd := (srvStageBounds_mono P).1 i hi
  have hPresRead : ∀ {bssOff sz : Nat}, bssOff + sz ≤ outOff →
      m1.readBytes (srvBssAddr P.L bssOff) sz = m0.readBytes (srvBssAddr P.L bssOff) sz := by
    intro bssOff sz hle
    apply readBytes_eq_of_read8; intro k hk
    rw [srvBssAddr_add]; exact hPresBelow (bssOff + k) (by dsimp only [outOff] at hle; omega)
  induction surfs with
  | nil =>
    intro inIdx outCount curBss bufs copies acc stageInSurfs _ _ _ hMatch hAccSz hGo
    cases bufs <;> cases copies <;> try exact False.elim hMatch
    rcases hMatch with ⟨hInEq, _, _⟩
    rw [resolveStageInputs.go.eq_def] at hGo
    simp only [show ¬ inIdx < inRefs.size by omega, ↓reduceDIte, Except.ok.injEq] at hGo
    subst hGo; exact ⟨rfl, [], by simp [hAccSz], rfl, fun _ hk => by simp at hk⟩
  | cons sf rest ih =>
    intro inIdx outCount curBss bufs copies acc stageInSurfs hCurGe hSubCp hGapCur hMatch hAccSz hGo
    cases bufs with
    | nil => exact False.elim hMatch
    | cons buf restBufs =>
      rcases hMatch with ⟨hSpanPos, hSpan64, hDir⟩
      have hBufSzToNat : (BitVec.ofNat 64 sf.span.toNat).toNat = sf.span.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt_size sf.span)]
      cases hsd : sf.direction with
      | output =>
        rw [hsd] at hDir; rcases hDir with ⟨_, hSpanEq, hBufEq, hRec⟩
        rcases ih inIdx 1 curBss restBufs copies acc stageInSurfs hCurGe hSubCp hGapCur hRec hAccSz hGo with
          ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
        have hRange : userRangeOk (srvBssAddr P.L outOff) sf.span.toNat = true := srvBss_userRangeOk P.L (by omega)
        have hWr : m1.canWrite (srvBssAddr P.L outOff) sf.span.toNat = true := hMem1.canWrite_bss (by omega)
        refine ⟨?_, inList, hLenR, ?_, hRefR⟩
        · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, srvBufSpecToH16Buffer, hBufEq,
            Bool.false_eq_true, ↓reduceIte, hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hWr, hChkR]
        · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, hsd, hRdR]
      | input =>
        rw [hsd] at hDir; rcases hDir with ⟨hInLt, hRef⟩
        rw [resolveStageInputs.go.eq_def] at hGo; simp only [hInLt, ↓reduceDIte] at hGo
        cases hInRef : inRefs[inIdx]'hInLt with
        | graphInput gi =>
          rw [hInRef] at hRef hGo; rcases hRef with ⟨bssOff, hLeaf, hBufEq, hRec⟩
          have hLeafBnd := srvLeafBss_lt_stageOut P hi hLeaf
          rcases hLeaf with ⟨hgi, hLayEq⟩
          have hgiF : gi < frame.size := hInv0.frameSz.symm ▸ (P.inLayout_len ▸ hgi)
          simp only [Array.getElem?_eq_getElem hgiF] at hGo
          rcases ih (inIdx + 1) outCount curBss restBufs copies (acc.push (frame[gi]'hgiF)) stageInSurfs
              hCurGe hSubCp hGapCur hRec (by simp [hAccSz]) hGo with ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
          have hStageAt : stageInSurfs[inIdx]'(by omega) = frame[gi]'hgiF := by
            rcases resolveStageInputs_go_mono (inIdx + 1) (acc.push (frame[gi]'hgiF)) hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
            simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
          have hReadIn : m1.readBytes (srvBssAddr P.L bssOff) sf.span.toNat = surfaceToBytes (frame[gi]'hgiF) := by
            rw [hPresRead (by dsimp only [outOff]; omega)]; simpa [hLayEq] using hInv0.inputsInBss gi (P.inLayout_len ▸ hgi)
          have hSurfOk : surfaceOfBytes (α := UInt16) (bytesToByteArray (m1.readBytes (srvBssAddr P.L bssOff) sf.span.toNat)) =
              .ok (roundTripSurface (frame[gi]'hgiF)) := by rw [hReadIn]; exact bytesToSurface_surfaceToBytes _
          have hRange : userRangeOk (srvBssAddr P.L bssOff) sf.span.toNat = true := srvBss_userRangeOk P.L (by omega)
          have hRd : m1.canRead (srvBssAddr P.L bssOff) sf.span.toNat = true := hMem1.canRead_bss (by omega)
          refine ⟨?_, roundTripSurface (frame[gi]'hgiF) :: inList, by simp; omega, ?_, fun k hk => ?_⟩
          · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, srvBufSpecToH16Buffer, hBufEq,
              Bool.false_eq_true, ↓reduceIte, hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hRd, hChkR]
          · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, srvBufSpecToH16Buffer, hBufEq,
              Bool.false_eq_true, ↓reduceIte, hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
          · cases k with
            | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact surfaceRefines_roundTripSurface _
            | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)
        | stageOutput srcStage srcOut =>
          rw [hInRef] at hRef hGo; rcases hRef with ⟨bssOff, hLeaf, hBufEq, hRec⟩
          have hLeafBnd := srvLeafBss_lt_stageOut P hi hLeaf
          cases hLookup : prevStageOuts[srcStage]?.bind (·[srcOut]?) with
          | none => simp [hLookup] at hGo
          | some srcSurf =>
            simp only [hLookup] at hGo
            rcases ih (inIdx + 1) outCount curBss restBufs copies (acc.push srcSurf) stageInSurfs
                hCurGe hSubCp hGapCur hRec (by simp [hAccSz]) hGo with ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
            have hStageAt : stageInSurfs[inIdx]'(by omega) = srcSurf := by
              rcases resolveStageInputs_go_mono (inIdx + 1) (acc.push srcSurf) hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
              simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
            have hReadIn : m1.readBytes (srvBssAddr P.L bssOff) sf.span.toNat = surfaceToBytes srcSurf := by
              rw [hPresRead (by dsimp only [outOff]; omega)]
              exact srvLeaf_readBytes_eq hInv0 hLeaf (by simp [resolveStageInputLeaf, hLookup])
            have hSurfOk : surfaceOfBytes (α := UInt16) (bytesToByteArray (m1.readBytes (srvBssAddr P.L bssOff) sf.span.toNat)) =
                .ok (roundTripSurface srcSurf) := by rw [hReadIn]; exact bytesToSurface_surfaceToBytes _
            have hRange : userRangeOk (srvBssAddr P.L bssOff) sf.span.toNat = true := srvBss_userRangeOk P.L (by omega)
            have hRd : m1.canRead (srvBssAddr P.L bssOff) sf.span.toNat = true := hMem1.canRead_bss (by omega)
            refine ⟨?_, roundTripSurface srcSurf :: inList, by simp; omega, ?_, fun k hk => ?_⟩
            · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, srvBufSpecToH16Buffer, hBufEq,
                Bool.false_eq_true, ↓reduceIte, hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hRd, hChkR]
            · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, srvBufSpecToH16Buffer, hBufEq,
                Bool.false_eq_true, ↓reduceIte, hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
            · cases k with
              | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact surfaceRefines_roundTripSurface _
              | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)
        | staticConst off bytes =>
          rw [hInRef] at hRef hGo; rcases hRef with ⟨_, hBytesEq, hFitConst, hBufEq, hRec⟩
          simp only [hFitConst, ↓reduceIte] at hGo
          let constSurf := decodeBytesToSurface (P.vc.part.constantsBlob.extract off (off + bytes))
          rcases ih (inIdx + 1) outCount curBss restBufs copies (acc.push constSurf) stageInSurfs
              hCurGe hSubCp hGapCur hRec (by simp [hAccSz]) hGo with ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
          have hStageAt : stageInSurfs[inIdx]'(by omega) = constSurf := by
            rcases resolveStageInputs_go_mono (inIdx + 1) (acc.push constSurf) hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
            simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
          rcases srvRodata_readBytes_constSlice hMem1 hFitConst with ⟨hRange, hRd, hBAEq⟩
          have hSurfOk : surfaceOfBytes (α := UInt16)
              (bytesToByteArray (m1.readBytes (rodataAddr (P.L.constRodataOff + off)) sf.span.toNat)) = .ok constSurf := by
            rw [← hBytesEq, hBAEq]; exact surfaceOfBytes_eq_decodeBytesToSurface (by rw [ByteArray.size_extract]; omega)
          refine ⟨?_, constSurf :: inList, by simp; omega, ?_, fun k hk => ?_⟩
          · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, srvBufSpecToH16Buffer, hBufEq,
              ↓reduceIte, hBufSzToNat, bne_self_eq_false, hsd, hChkR]
            rw [← hBytesEq, hRange, hRd]; rfl
          · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, srvBufSpecToH16Buffer, hBufEq,
              ↓reduceIte, hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
          · cases k with
            | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact surfaceRefines_refl _
            | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)
        | packed physBytes slots =>
          rw [hInRef] at hRef hGo; rcases hRef with ⟨hPhysEq, _, hBufEq, sc, rc, hCpsEq, hPk, hRec⟩
          cases hPkRes : resolvePackedInputSlots frame prevStageOuts physBytes slots with
          | error e => simp [hPkRes] at hGo
          | ok pkSurf =>
            simp only [hPkRes] at hGo
            let packOff := alignUp curBss 64
            have hAlGe : curBss ≤ packOff := alignUp_ge curBss 64
            have hPackEndLe : packOff + physBytes ≤ endOff := stageSurfs_curBss_le_end hRec
            rcases srvStageSurfs_copies_props P hi rfl (by dsimp only [endOff] at *; omega)
              (by dsimp only [outOff, outSpan, packOff] at *; simp only [List.get_eq_getElem]; omega) hRec with ⟨_, hBndRc⟩
            rcases srvPackedSlots_copies_props P hi (by dsimp only [outOff, outSpan, packOff] at *; omega)
              (by dsimp only [endOff, packOff] at *; omega) hPk with ⟨_, hBndSc⟩
            have hGapRc : ∀ off, packOff + physBytes ≤ off → off < endOff →
                (∀ cp ∈ rc, off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
                m1.read8 (srvBssAddr P.L off) = 0#8 := fun off hlo hhi hout =>
              hGapCur off (by omega) hhi (fun c hc => by
                rw [hCpsEq] at hc; rcases List.mem_append.mp hc with h1 | h2
                · exact hout c h1
                · have := hBndSc c (List.mem_reverse.mp h2); omega)
            have hGapPk : ∀ off, packOff ≤ off → off < packOff + physBytes →
                (∀ cp ∈ sc, off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
                m1.read8 (srvBssAddr P.L off) = 0#8 := fun off hlo hhi hout =>
              hGapCur off (by omega) (by omega) (fun c hc => by
                rw [hCpsEq] at hc; rcases List.mem_append.mp hc with h1 | h2
                · have := hBndRc c h1; omega
                · exact hout c (List.mem_reverse.mp h2))
            rcases ih (inIdx + 1) outCount (packOff + physBytes) restBufs rc (acc.push pkSurf) stageInSurfs
                (by omega) (fun c hc => hSubCp c (hCpsEq ▸ List.mem_append_left _ hc)) hGapRc hRec (by simp [hAccSz]) hGo with
              ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
            have hStageAt : stageInSurfs[inIdx]'(by omega) = pkSurf := by
              rcases resolveStageInputs_go_mono (inIdx + 1) (acc.push pkSurf) hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
              simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
            let rawPk := decodeBytesToSurface (bytesToByteArray (m1.readBytes (srvBssAddr P.L packOff) physBytes))
            have hPkRef : SurfaceRefines pkSurf rawPk :=
              srvResolvePackedSlots_refines (by omega) (by omega) hInv0 hPk
                (fun c hc => hCopied c (hSubCp c (hCpsEq ▸ List.mem_append_right _ (List.mem_reverse.mpr hc))))
                hGapPk hPkRes
            have hSurfOk : surfaceOfBytes (α := UInt16)
                (bytesToByteArray (m1.readBytes (srvBssAddr P.L (alignUp curBss 64)) sf.span.toNat)) = .ok rawPk := by
              rw [← hPhysEq]; exact surfaceOfBytes_eq_decodeBytesToSurface (by rw [bytesToByteArray_size, readBytes_len]; omega)
            have hRange : userRangeOk (srvBssAddr P.L (alignUp curBss 64)) sf.span.toNat = true :=
              srvBss_userRangeOk P.L (by dsimp only [endOff, packOff] at *; omega)
            have hRd : m1.canRead (srvBssAddr P.L (alignUp curBss 64)) sf.span.toNat = true :=
              hMem1.canRead_bss (by dsimp only [endOff, packOff] at *; omega)
            refine ⟨?_, rawPk :: inList, by simp; omega, ?_, fun k hk => ?_⟩
            · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, srvBufSpecToH16Buffer, hBufEq,
                Bool.false_eq_true, ↓reduceIte, hBufSzToNat, bne_self_eq_false, hsd, hChkR]
              rw [hRange, hRd]; rfl
            · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, srvBufSpecToH16Buffer, hBufEq,
                Bool.false_eq_true, ↓reduceIte, hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
            · cases k with
              | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact hPkRef
              | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)

theorem srvStage_exec_buffers_ok {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {frame : Array (Surface UInt16)}
    {prevStageOuts : Array (Array (Surface UInt16))} {i : Nat} (hi : i < P.L.numSlots)
    {m0 m1 : Arm64.Memory} {stageInSurfs : Array (Surface UInt16)}
    (hMem1 : ServerMemOk P ctx m1)
    (hInv0 : SrvBssStageInv P frame prevStageOuts i m0)
    (hPresBelow : ∀ off < (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1,
      m1.read8 (srvBssAddr P.L off) = m0.read8 (srvBssAddr P.L off))
    (hCopied : ∀ cp ∈ (P.L.steps[i]'(P.steps_len ▸ hi)).copies,
      m1.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen = m0.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen)
    (hGaps1 : SrvPackedGapsZero P m1)
    (hResolve : resolveStageInputs P.vc.part.constantsBlob frame prevStageOuts
      (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs = .ok stageInSurfs) :
    let vh := chain.stageHwx[i]'(P.L.numSlots_eq ▸ hi)
    let lay := P.L.steps[i]'(P.steps_len ▸ hi)
    let pairs := vh.info.surfaces.toList.zip (readH16Buffers m1 (rodataAddr lay.bufTableOff) vh.info.surfaces.size)
    checkExecBuffers m1 pairs = .ok ∧
    ∃ inList,
      readExecInputSurfaces m1 pairs = .ok inList ∧
      ArrayRefines stageInSurfs inList.toArray := by
  intro vh lay pairs
  have hMatch := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hBufsLen : lay.bufs.length = vh.info.surfaces.size := by
    simpa [Array.length_toList] using stageSurfs_bufs_length hMatch
  have hRdBufs := (srvRodata_read_h16Buffers hMem1 (P.steps_len.symm ▸ hi)).2.2
  have hPairsEq : pairs = vh.info.surfaces.toList.zip (lay.bufs.map (srvBufSpecToH16Buffer P.L)) := by
    dsimp only [pairs]; rw [← hBufsLen, hRdBufs]
  rw [hPairsEq]
  rcases srvResolveStageInputs_go_spec hi hMem1 hInv0 hPresBelow hCopied
      vh.info.surfaces.toList 0 0 ((P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 + (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2)
      lay.bufs lay.copies (Array.mkEmpty _) stageInSurfs (Nat.le_refl _) (fun _ h => h)
      (hGaps1 i hi) hMatch (by simp) hResolve with ⟨hChk, inList, hLen, hRd, hRef⟩
  refine ⟨hChk, inList, hRd, ⟨by simp at hLen ⊢; omega, fun k hk => ?_⟩⟩
  simpa using hRef k (by omega)

theorem srvStage_write_outputs_ok {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {i : Nat} (hi : i < P.L.numSlots)
    {m1 : Arm64.Memory} {yHwx : Surface UInt16}
    (hMem1 : ServerMemOk P ctx m1)
    (hYLen : (surfaceToBytes yHwx).length = (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2) :
    let vh := chain.stageHwx[i]'(P.L.numSlots_eq ▸ hi)
    let lay := P.L.steps[i]'(P.steps_len ▸ hi)
    let pairs := vh.info.surfaces.toList.zip (readH16Buffers m1 (rodataAddr lay.bufTableOff) vh.info.surfaces.size)
    writeExecOutputSurfaces m1 pairs [yHwx] =
      some (m1.writeBytes (srvBssAddr P.L (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1) (surfaceToBytes yHwx)) := by
  intro vh lay pairs
  have hMatch := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWrAux : ∀ {surfs : List ValidatedSurface} {ii oc cb eb : Nat}
      {bufs : List ElfBufSpec} {cps : List ElfCopyOp}
      (m : Arm64.Memory) (outs : List (Surface UInt16)),
      StageSurfsMatched P.L.constRodataOff P.vc.part.constantsBlob.size P.inLayout
        P.vc.part.stages P.stageOutBss i (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1
        (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2
        (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs surfs ii oc cb eb bufs cps →
      (oc = 0 ∧ outs = [yHwx] →
        writeExecOutputSurfaces m (surfs.zip (bufs.map (srvBufSpecToH16Buffer P.L))) outs =
          some (m.writeBytes (srvBssAddr P.L (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1) (surfaceToBytes yHwx))) ∧
      (oc = 1 ∧ outs = [] →
        writeExecOutputSurfaces m (surfs.zip (bufs.map (srvBufSpecToH16Buffer P.L))) outs = some m) := by
    intro surfs
    induction surfs with
    | nil =>
      intro ii oc cb eb bufs cps m outs hm
      cases bufs <;> cases cps <;> try exact False.elim hm
      rcases hm with ⟨_, hoc, _⟩
      exact ⟨fun h => by omega, fun h => by rcases h with ⟨_, rfl⟩; rfl⟩
    | cons sf rest ih =>
      intro ii oc cb eb bufs cps m outs hm
      cases bufs with
      | nil => exact False.elim hm
      | cons b restBufs =>
        rcases hm with ⟨_, _, hdir⟩
        cases hsd : sf.direction with
        | output =>
          rw [hsd] at hdir; rcases hdir with ⟨hoc0, hspEq, hBufEq, hrec⟩
          refine ⟨fun h => ?_, fun h => by omega⟩
          rcases h with ⟨_, rfl⟩
          simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd,
            srvBufSpecToH16Buffer, hBufEq, Bool.false_eq_true, ↓reduceIte]
          have hSzEq : (byteArrayToBytes (bytesOfSurface yHwx)).length = (BitVec.ofNat 64 sf.span.toNat).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt_size sf.span), hspEq]; exact hYLen
          simp only [hSzEq, beq_self_eq_true, ↓reduceIte]
          exact (ih _ [] hrec).2 ⟨rfl, rfl⟩
        | input =>
          rw [hsd] at hdir; rcases hdir with ⟨hIn, hrf⟩
          have hrec_all := by
            cases hg : (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs[ii]'hIn with
            | graphInput _ => rw [hg] at hrf; exact ih m outs hrf.choose_spec.2.2
            | stageOutput _ _ => rw [hg] at hrf; exact ih m outs hrf.choose_spec.2.2
            | staticConst _ _ => rw [hg] at hrf; exact ih m outs hrf.2.2.2.2
            | packed _ _ => rw [hg] at hrf; rcases hrf with ⟨_, _, _, _, _, _, _, hr⟩; exact ih m outs hr
          exact ⟨fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact hrec_all.1 h,
                 fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact hrec_all.2 h⟩
  have hBufsLen : lay.bufs.length = vh.info.surfaces.size := by
    simpa [Array.length_toList] using stageSurfs_bufs_length hMatch
  have hRdBufs := (srvRodata_read_h16Buffers hMem1 (P.steps_len.symm ▸ hi)).2.2
  have hPairsEq : pairs = vh.info.surfaces.toList.zip (lay.bufs.map (srvBufSpecToH16Buffer P.L)) := by
    dsimp only [pairs]; rw [← hBufsLen, hRdBufs]
  rw [hPairsEq]
  exact (hWrAux m1 [yHwx] hMatch).1 ⟨rfl, rfl⟩

-- ============================================================================
-- 3. Whole-Graph Output Collection & Stage Invariant Helpers
-- ============================================================================

theorem srvCollectChainOutputs_single_readBytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {frame : Array (Surface UInt16)} {stageOuts : Array (Array (Surface UInt16))}
    {m : Arm64.Memory} {outSurfs : Array (Surface UInt16)} {o : ChainOutputRef}
    (hInv : SrvBssStageInv P frame stageOuts P.L.numSlots m)
    (hOuts : P.vc.part.outputs.toList = [o])
    (hs : o.stageIdx < P.vc.part.stages.size) (hb : o.stageIdx < P.stageOutBss.length)
    (ho : o.outputIdx < (P.vc.part.stages[o.stageIdx]'hs).outputs.size)
    (hRelMod : stagePackedOutOffset (P.vc.part.stages[o.stageIdx]'hs).outputs o.outputIdx % 64 = 0)
    (hFit : stagePackedOutOffset (P.vc.part.stages[o.stageIdx]'hs).outputs o.outputIdx +
      alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape ≤
      (P.stageOutBss[o.stageIdx]'hb).2)
    (hBase : P.L.outBaseBssOff = (P.stageOutBss[o.stageIdx]'hb).1 +
      stagePackedOutOffset (P.vc.part.stages[o.stageIdx]'hs).outputs o.outputIdx)
    (hTot : P.L.totalOutputBytes = alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape)
    (hCol : collectChainOutputs stageOuts P.vc.part.outputs = .ok outSurfs) :
    m.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes = surfacesToBytes outSurfs := by
  have hSz1 : P.vc.part.outputs.size = 1 := by have := congrArg List.length hOuts; simpa using this
  have hO0 : P.vc.part.outputs[0]'(by omega) = o := by
    have := congrArg (·[0]?) hOuts; simpa [Array.getElem?_eq_getElem (by omega : 0 < P.vc.part.outputs.size)] using this
  unfold collectChainOutputs at hCol; rw [collectChainOutputs.go.eq_def] at hCol
  simp only [show 0 < P.vc.part.outputs.size by omega, ↓reduceDIte, hO0] at hCol
  cases hLu : stageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with
  | none => simp [hLu] at hCol
  | some s0 =>
    simp only [hLu] at hCol; rw [collectChainOutputs.go.eq_def] at hCol
    simp only [show ¬ 1 < P.vc.part.outputs.size by omega, ↓reduceDIte, Except.ok.injEq] at hCol
    subst hCol
    have hSurfEq : surfacesToBytes ((Array.mkEmpty P.vc.part.outputs.size).push s0) = surfaceToBytes s0 := by simp [surfacesToBytes]
    rw [hSurfEq, hBase, hTot]
    have hLeaf : LeafBssResolved P.inLayout P.vc.part.stages P.stageOutBss P.L.numSlots
        (.stageOutput o.stageIdx o.outputIdx)
        ((P.stageOutBss[o.stageIdx]'hb).1 + stagePackedOutOffset (P.vc.part.stages[o.stageIdx]'hs).outputs o.outputIdx)
        (alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape) :=
      ⟨P.stages_size ▸ hs, hs, hb, ho, hRelMod, by have := P.L.totalOutputBytes_pos; omega,
       alignedSurfaceBytes4D_mod64 _, hFit, rfl, rfl⟩
    exact srvLeaf_readBytes_eq hInv hLeaf (by simp [resolveStageInputLeaf, hLu])

theorem srvCollectChainOutputs_gather_readBytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {frame : Array (Surface UInt16)} {stageOuts : Array (Array (Surface UInt16))}
    {m0 m1 : Arm64.Memory} {outSurfs : Array (Surface UInt16)}
    (hInv0 : SrvBssStageInv P frame stageOuts P.L.numSlots m0)
    (hMatch : GatherOutputsMatched P.vc.part.stages P.stageOutBss P.L.outBaseBssOff 0
      P.vc.part.outputs.toList P.L.outCopies P.L.totalOutputBytes)
    (hCopied : ∀ cp ∈ P.L.outCopies,
      m1.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen = m0.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen)
    (hCol : collectChainOutputs stageOuts P.vc.part.outputs = .ok outSurfs) :
    m1.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes = surfacesToBytes outSurfs := by
  have hGo : ∀ (j accBytes : Nat) (acc : Array (Surface UInt16)) (remCps : List ElfCopyOp),
      GatherOutputsMatched P.vc.part.stages P.stageOutBss P.L.outBaseBssOff accBytes
        (P.vc.part.outputs.toList.drop j) remCps P.L.totalOutputBytes →
      (∀ cp ∈ remCps, cp ∈ P.L.outCopies) →
      collectChainOutputs.go stageOuts P.vc.part.outputs j acc = .ok outSurfs →
      m1.readBytes (srvBssAddr P.L (P.L.outBaseBssOff + accBytes)) (P.L.totalOutputBytes - accBytes) =
        (outSurfs.toList.drop acc.size).flatMap surfaceToBytes := by
    intro j
    induction hrem : P.vc.part.outputs.size - j generalizing j with
    | zero =>
      intro accBytes acc remCps hm _ hgo
      rw [collectChainOutputs.go.eq_def] at hgo
      simp only [show ¬ j < P.vc.part.outputs.size by omega, ↓reduceDIte, Except.ok.injEq] at hgo
      subst hgo
      have hDropNil : P.vc.part.outputs.toList.drop j = [] := by
        simp [List.drop_eq_nil_iff, show P.vc.part.outputs.size ≤ j by omega]
      rw [hDropNil] at hm
      cases remCps with
      | cons _ _ => exact False.elim hm
      | nil =>
        have hEq : accBytes = P.L.totalOutputBytes := hm
        have hDropAcc : acc.toList.drop acc.size = [] := by simp [List.drop_eq_nil_iff]
        rw [hEq, hDropAcc]; simp [Mem.readBytes]
    | succ r ih =>
      intro accBytes acc remCps hm hsub hgo
      have hjLt : j < P.vc.part.outputs.size := by omega
      let o := P.vc.part.outputs[j]'hjLt
      have hDropCons : P.vc.part.outputs.toList.drop j = o :: P.vc.part.outputs.toList.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hjLt]), Array.getElem_toList]
      rw [hDropCons] at hm
      cases remCps with
      | nil => exact False.elim hm
      | cons cp restCps =>
        rcases hm with ⟨hs, hb, ho, hRelMod, hSzPos, hSzMod, hFit, hCpEq, hRec⟩
        rw [collectChainOutputs.go.eq_def] at hgo; simp only [hjLt, ↓reduceDIte] at hgo
        change (match stageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with | some _ => _ | none => _) = _ at hgo
        cases hLu : stageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with
        | none => simp [hLu] at hgo
        | some sJ =>
          simp only [hLu] at hgo
          have hSubTot : accBytes + cp.byteLen ≤ P.L.totalOutputBytes := by
            rw [hCpEq]; exact gatherOutputs_acc_le hRec
          have hNext := ih (j + 1) (by omega)
            (accBytes + alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape)
            (acc.push sJ) restCps hRec (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) hgo
          have hOutAt : outSurfs.toList.drop acc.size = sJ :: outSurfs.toList.drop (acc.size + 1) := by
            have hPushPres : ∀ (k : Nat) (a : Array (Surface UInt16)),
                collectChainOutputs.go stageOuts P.vc.part.outputs k a = .ok outSurfs →
                ∃ hle : a.size ≤ outSurfs.size, ∀ p (hp : p < a.size), outSurfs[p]'(by omega) = a[p]'hp := by
              intro k
              induction hrm : P.vc.part.outputs.size - k generalizing k with
              | zero =>
                intro a hga; rw [collectChainOutputs.go.eq_def] at hga
                simp only [show ¬ k < P.vc.part.outputs.size by omega, ↓reduceDIte, Except.ok.injEq] at hga
                subst hga; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
              | succ r' ihr =>
                intro a hga; rw [collectChainOutputs.go.eq_def] at hga
                have hk' : k < P.vc.part.outputs.size := by omega
                simp only [hk', ↓reduceDIte] at hga
                cases hq : stageOuts[(P.vc.part.outputs[k]'hk').stageIdx]?.bind (·[(P.vc.part.outputs[k]'hk').outputIdx]?) <;>
                  simp [hq] at hga
                rcases ihr (k + 1) (by omega) _ hga with ⟨hle, hat⟩
                exact ⟨by simp at hle; omega, fun p hp => (hat p (by simp; omega)).trans (Array.getElem_push_lt hp)⟩
            rcases hPushPres (j + 1) (acc.push sJ) hgo with ⟨hle, hat⟩
            have hLt : acc.size < outSurfs.size := by simp at hle; omega
            rw [List.drop_eq_getElem_cons (by simp [hLt]), Array.getElem_toList]
            congr 1; simpa [Array.getElem_push_eq] using hat acc.size (by simp)
          have hCpBytes : m1.readBytes (srvBssAddr P.L (P.L.outBaseBssOff + accBytes))
              (alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape) = surfaceToBytes sJ := by
            have h1 := hCopied cp (hsub cp List.mem_cons_self); rw [hCpEq] at h1; rw [h1]
            have hLeaf : LeafBssResolved P.inLayout P.vc.part.stages P.stageOutBss P.L.numSlots
                (.stageOutput o.stageIdx o.outputIdx)
                ((P.stageOutBss[o.stageIdx]'hb).1 + stagePackedOutOffset (P.vc.part.stages[o.stageIdx]'hs).outputs o.outputIdx)
                (alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape) :=
              ⟨P.stages_size ▸ hs, hs, hb, ho, hRelMod, hSzPos, hSzMod, hFit, rfl, rfl⟩
            exact srvLeaf_readBytes_eq hInv0 hLeaf (by simp [resolveStageInputLeaf, hLu])
          have hSplitLen : P.L.totalOutputBytes - accBytes =
              alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape +
              (P.L.totalOutputBytes - (accBytes + alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape)) := by
            rw [hCpEq] at hSubTot; dsimp only at hSubTot; omega
          rw [hSplitLen, srvReadBytes_append_bss m1, Nat.add_assoc, hCpBytes, hOutAt, List.flatMap_cons]
          congr 1; simpa using hNext
  simpa [surfacesToBytes] using hGo 0 0 (Array.mkEmpty P.vc.part.outputs.size) P.L.outCopies
    (by simpa using hMatch) (fun _ h => h) hCol

theorem srvStage_single_output_surface {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {i : Nat} (hi : i < P.L.numSlots) :
    let vh := chain.stageHwx[i]'(P.L.numSlots_eq ▸ hi)
    ∃ out0, vh.info.surfaces.filter (·.direction == .output) = #[out0] ∧
      out0.span.toNat = (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2 := by
  intro vh
  have hMatch := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAux : ∀ {sfs : List ValidatedSurface} {ii oc cb eb : Nat} {bfs : List ElfBufSpec} {cps : List ElfCopyOp},
      StageSurfsMatched P.L.constRodataOff P.vc.part.constantsBlob.size P.inLayout
        P.vc.part.stages P.stageOutBss i (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1
        (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2
        (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs sfs ii oc cb eb bfs cps →
      (oc = 0 → ∃ out0, sfs.filter (·.direction == .output) = [out0] ∧
        out0.span.toNat = (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2) ∧
      (oc = 1 → sfs.filter (·.direction == .output) = []) := by
    intro sfs
    induction sfs with
    | nil =>
      intro ii oc cb eb bfs cps hm
      cases bfs <;> cases cps <;> try exact False.elim hm
      rcases hm with ⟨_, hoc, _⟩; exact ⟨fun h0 => by omega, fun _ => rfl⟩
    | cons sf rest ih =>
      intro ii oc cb eb bfs cps hm
      cases bfs with
      | nil => exact False.elim hm
      | cons b restBufs =>
        rcases hm with ⟨_, _, hdir⟩
        cases hsd : sf.direction with
        | output =>
          rw [hsd] at hdir; rcases hdir with ⟨hoc0, hspEq, _, hrec⟩
          have hRestNil := (ih hrec).2 rfl
          refine ⟨fun _ => ⟨sf, ?_, hspEq⟩, fun h1 => by omega⟩
          simp only [List.filter_cons, hsd, hRestNil]; rfl
        | input =>
          rw [hsd] at hdir; rcases hdir with ⟨hIn, hrf⟩
          have hrec_all := by
            cases hg : (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs[ii]'hIn with
            | graphInput _ => rw [hg] at hrf; exact ih hrf.choose_spec.2.2
            | stageOutput _ _ => rw [hg] at hrf; exact ih hrf.choose_spec.2.2
            | staticConst _ _ => rw [hg] at hrf; exact ih hrf.2.2.2.2
            | packed _ _ => rw [hg] at hrf; rcases hrf with ⟨_, _, _, _, _, _, _, hr⟩; exact ih hr
          have hnf : (sf.direction == .output) = false := by rw [hsd]; rfl
          refine ⟨fun h0 => ?_, fun h1 => ?_⟩
          · rcases hrec_all.1 h0 with ⟨o0, hf, hsp⟩
            exact ⟨o0, by simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte, hf], hsp⟩
          · simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte, hrec_all.2 h1]
  rcases (hAux hMatch).1 rfl with ⟨out0, hFilt, hSpan⟩
  exact ⟨out0, Array.ext' (by simpa [Array.toList_filter] using hFilt), hSpan⟩

theorem srvBssStageInv_of_agree_ge_inBase {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))}
    {i : Nat} {m1 m2 : Arm64.Memory}
    (hInv : SrvBssStageInv P frame prevStageOuts i m1)
    (hAgree : ∀ off, P.L.inBaseBssOff ≤ off → off < P.afterStagesBss →
      m2.read8 (srvBssAddr P.L off) = m1.read8 (srvBssAddr P.L off)) :
    SrvBssStageInv P frame prevStageOuts i m2 where
  frameSz := hInv.frameSz
  inputsInBss := fun gi hgi => by
    dsimp only
    have hInB := srvInLayout_bounds_bss P hgi
    have hEq : m2.readBytes (srvBssAddr P.L (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).1)
        (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 =
        m1.readBytes (srvBssAddr P.L (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).1)
        (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 := by
      apply readBytes_eq_of_read8; intro k hk
      rw [srvBssAddr_add]; exact hAgree _ (by omega) (by omega)
    rw [hEq]; exact hInv.inputsInBss gi hgi
  prevSz := hInv.prevSz
  prevStages := fun k hk hkS => by
    rcases hInv.prevStages k hk hkS with ⟨yHwx, hUnp, hRd, hCl⟩
    have hBnd := (srvStageBounds_mono P).1 k hkS
    have hEq : m2.readBytes (srvBssAddr P.L (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).1)
        (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).2 =
        m1.readBytes (srvBssAddr P.L (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).1)
        (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).2 := by
      apply readBytes_eq_of_read8; intro d hd
      rw [srvBssAddr_add]; exact hAgree _ (by omega) (by omega)
    exact ⟨yHwx, hUnp, hEq.trans hRd, hCl⟩

end Vane.Proofs.Elf.ServerExecBridge
