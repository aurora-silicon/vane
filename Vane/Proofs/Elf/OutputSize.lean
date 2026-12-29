module

public import Vane.Spec.Machine
import all Vane.Hwx
import all Vane.Verify
import Vane.Proofs.WordLayout
import Vane.Proofs.MachineFootprint.StepEquiv
import Vane.Proofs.MachineFootprint.VerifyPhases
import Vane.Proofs.MachineFootprint.VerifyPeReduceExtract
import Vane.Proofs.MachineFootprint.VerifyConvPool
import Vane.Proofs.MachineFootprint.VerifyViewMatmul
import Vane.Proofs.ProofHelpers
import Vane.Proofs.MachinePortHelpers.Arith
import Vane.Proofs.MachinePortHelpers.NeMatmul

public section

/-!
# HWX Output Surface Size Preservation (`Vane.Proofs.Elf.OutputSize`)

Proves `runProgram_singleton_output_size`: whenever `Machine.runProgram hwx info inputs = .ok #[yHwx]`
and `info.surfaces.filter (·.direction == .output) = #[out0]`, the produced output surface satisfies
`yHwx.size = out0.span.toNat / 2`.
-/

namespace Vane.Proofs.Elf.OutputSize

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.TaskStream
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers

private theorem ex_ite_err_os {α : Type} {c : Bool} {msg : String} {k : Except String α} {r : α}
    (h : (if c = true then Except.error msg else k) = .ok r) : c = false ∧ k = .ok r := by
  cases hc : c with
  | true => simp [hc] at h
  | false => simp [hc] at h; exact ⟨rfl, h⟩

private theorem ex_ite_prop_os {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Except String α} {r : α}
    (h : (if P then Except.error msg else k) = .ok r) : ¬ P ∧ k = .ok r := by
  by_cases hp : P
  · simp [hp] at h
  · simp [hp] at h; exact ⟨hp, h⟩

private theorem resolveBarTarget_surface_mem {info : HwxInfo} {slot : UInt8} {s : ValidatedSurface}
    (h : resolveBarTarget info slot = .ok (.surface s)) : s ∈ info.surfaces.toList := by
  unfold resolveBarTarget at h
  obtain ⟨vm, _, h1⟩ := except_bind_ok h
  by_cases hvm : (vm == 0) = true
  · simp [hvm, pure, Except.pure] at h1
  · have hvmF : (vm == 0) = false := Bool.eq_false_iff.mpr hvm
    simp only [hvmF, Bool.false_eq_true, ↓reduceIte] at h1
    cases hfind : info.surfaces.find? (fun x => x.sect.addr == vm) with
    | some s' =>
      simp only [hfind, pure, Except.pure, Except.ok.injEq, BarTarget.surface.injEq] at h1
      subst h1
      exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hfind)
    | none =>
      simp only [hfind] at h1
      cases hks : info.kernelSection with
      | some kSec =>
        simp only [hks] at h1
        by_cases hk : (kSec.addr == vm) = true
        · simp [hk, pure, Except.pure] at h1
        · have hkF : (kSec.addr == vm) = false := Bool.eq_false_iff.mpr hk
          simp only [hkF, Bool.false_eq_true, ↓reduceIte] at h1
          cases hss : info.scratchSection with
          | some sSec =>
            simp only [hss] at h1
            by_cases hs : (sSec.addr == vm) = true
            · simp [hs, pure, Except.pure] at h1
            · simp [hs, throw, MonadExcept.throw] at h1
          | none => simp [hss, throw, MonadExcept.throw] at h1
      | none =>
        simp only [hks] at h1
        cases hss : info.scratchSection with
        | some sSec =>
          simp only [hss] at h1
          by_cases hs : (sSec.addr == vm) = true
          · simp [hs, pure, Except.pure] at h1
          · simp [hs, throw, MonadExcept.throw] at h1
        | none => simp [hss, throw, MonadExcept.throw] at h1

private theorem decodeDmaMemPort_outBound {info : HwxInfo} {ws : Array DecodedWrite}
    {lo hi rA pA c h w : Nat} {dir : SurfaceDirection} {label : String} {reg : MemRegion}
    (hOk : decodeDmaMemPort info ws lo hi rA pA dir c h w label = .ok reg) :
    ∀ addr sp, reg.target = .outputSurf addr sp →
      reg.port.base + reg.port.extent c h w ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp := by
  unfold decodeDmaMemPort at hOk
  obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair hOk
  have hOk := (ex_ite_err hOk).2; dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames jpRow at hOk
  obtain ⟨row, hOk⟩ : ∃ row, jpRow row = .ok reg := by
    generalize ws.find? (fun x => x.byteAddr == rA) = oRow at hOk
    cases oRow with | some wr => exact ⟨wr.value.toNat, hOk⟩ | none => exact ⟨alignUp (2 * w) 64, (except_ite_fail_ok hOk).2⟩
  dsimp -zeta only [jpRow] at hOk
  extract_lets -underBinder +onlyGivenNames jpPlane at hOk
  obtain ⟨plane, hOk⟩ : ∃ plane, jpPlane plane = .ok reg := by
    generalize ws.find? (fun x => x.byteAddr == pA) = oPl at hOk
    cases oPl with | some wp => exact ⟨wp.value.toNat, hOk⟩ | none => exact ⟨h * row, (except_ite_fail_ok hOk).2⟩
  dsimp -zeta only [jpPlane] at hOk
  obtain ⟨⟨⟩, tgt, _, hTgt, hOk⟩ := except_bind_2 hOk
  cases tgt with
  | surface s =>
    have ⟨hDir, h9⟩ := ex_ite_err_os hOk
    have ⟨hBnd, h10⟩ := ex_ite_prop_os h9
    cases h10
    intro addr sp hEq
    cases dir with
    | input => cases hEq
    | output =>
      cases hEq
      have hDirOut : s.direction = .output := by
        cases hs : s.direction with | output => rfl | input => rw [hs] at hDir; cases hDir
      exact ⟨by dsimp only at *; omega, s, resolveBarTarget_surface_mem hTgt, hDirOut, rfl, rfl⟩
  | scratch _ =>
    have h10 := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases h10
    intro _ _ hc; cases hc
  | kernel _ | configZero => cases hOk

private theorem decodeResMemPort_outBound {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {reg : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok reg) :
    ∀ addr sp, reg.target = .outputSurf addr sp →
      reg.port.base + reg.port.extent c h w ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp := by
  unfold decodeResMemPort at hOk
  obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
  · obtain ⟨_, _, _, ⟨⟩, _, _, _, _, hOk⟩ := except_bind_4 hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    intro _ _ hc; cases hc
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    exact decodeDmaMemPort_outBound (ex_ite_err hOk).2

private theorem decodePeRedDstPort_outBound {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    ∀ addr sp, p.target = .outputSurf addr sp →
      p.base + p.extent sN sC ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    have hOk := (ex_ite_err (ex_ite_err hOk).2).2; dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames jpC at hOk; dsimp only at hOk
    obtain ⟨_, _, _, hOk⟩ := ex_axis_stride_jp (fun s => s != 16) hOk
    dsimp -zeta only [jpC] at hOk
    extract_lets -underBinder +onlyGivenNames jpN at hOk; dsimp only at hOk
    obtain ⟨_, _, _, hOk⟩ := ex_axis_stride_jp (fun s => s != sC * 16) hOk
    dsimp -zeta only [jpN] at hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    intro _ _ hc; cases hc
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    have hOk := (ex_ite_err hOk).2
    obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair (ex_ite_err hOk).2
    obtain ⟨_, hOk⟩ := ex_ite_err (ex_ite_err hOk).2
    have hOk := (ex_ite_err hOk).2; dsimp -zeta only at hOk
    let bad64 := fun s => decide (s < 64) || s % 64 != 0
    extract_lets -underBinder +onlyGivenNames jpC at hOk; dsimp only at hOk
    obtain ⟨_, _, _, hOk⟩ := ex_axis_stride_jp bad64 hOk
    dsimp -zeta only [jpC] at hOk
    extract_lets -underBinder +onlyGivenNames jpN at hOk; dsimp only at hOk
    obtain ⟨_, _, _, hOk⟩ := ex_axis_stride_jp bad64 hOk
    dsimp -zeta only [jpN] at hOk
    have hOk := (ex_ite_err hOk).2
    obtain ⟨tgt, hTgt, hOk⟩ := except_bind_ok hOk
    cases tgt with
    | surface s =>
      have ⟨hDir, h1⟩ := ex_ite_err_os hOk
      have ⟨hBnd, h2⟩ := ex_ite_prop_os h1
      cases h2
      intro addr sp hEq; cases hEq
      have hDirOut : s.direction = .output := by
        cases hs : s.direction with | output => rfl | input => rw [hs] at hDir; cases hDir
      exact ⟨by unfold PeRedDstPort.extent at hBnd ⊢; dsimp only at hBnd ⊢; omega,
        s, resolveBarTarget_surface_mem hTgt, hDirOut, rfl, rfl⟩
    | scratch _ =>
      have h2 := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases h2
      intro _ _ hc; cases hc
    | kernel _ | configZero => cases hOk

private theorem decodeNeViewDstPort_outBound {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {p : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok p) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    ∀ addr sp, p.target = .outputSurf addr sp →
      p.base + p.extent batchN outC h outW ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp := by
  unfold decodeNeViewDstPort at hOk
  dsimp only
  generalize hOWC : (if transposeCW = true then (c, w) else (w, c)) = outWC at hOk
  obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
  · obtain ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok (ex_ite_err hOk).2
    obtain ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨_, _, _, _, hOk⟩ := except_bind_2 hOk
    obtain ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨_, hOk⟩ := ex_ite_err hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    intro _ _ hc; cases hc
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair (ex_ite_err hOk).2
    obtain ⟨hb64, hOk⟩ := ex_ite_err (ex_ite_err hOk).2
    obtain ⟨hS, cS, _, nS, _, _, _, _, hOk⟩ := except_bind_4 hOk
    extract_lets -underBinder +onlyGivenNames rowW at hOk
    generalize neViewFindAxisOrder rowW batchN nS outWC.2 cS h hS = oOrd at hOk
    cases oOrd with
    | none => cases hOk
    | some ord =>
      dsimp -zeta only at hOk
      obtain ⟨tgt, hTgt, hOk⟩ := except_bind_ok hOk
      cases tgt with
      | surface s =>
        have ⟨hDir, h1⟩ := ex_ite_err_os hOk
        have ⟨_, h2⟩ := ex_ite_prop_os h1
        have ⟨hBnd, h3⟩ := ex_ite_prop_os h2
        cases h3
        intro addr sp hEq; cases hEq
        have hDirOut : s.direction = .output := by
          cases hs : s.direction with | output => rfl | input => rw [hs] at hDir; cases hDir
        have hB64 : ((_ <<< 32) ||| _) % 64 = 0 := bne_eq_false_iff_eq.mp hb64
        have hOutC : outWC.2 = if transposeCW = true then w else c := by rw [← hOWC]; cases transposeCW <;> rfl
        have hOutW : outWC.1 = if transposeCW = true then c else w := by rw [← hOWC]; cases transposeCW <;> rfl
        have hAdd : ∀ (base : Nat), base % 64 = 0 →
            base + (NeViewDstPort.mk (MemTarget.outputSurf s.sect.addr s.span.toNat) base nS cS hS false ord).extent
              batchN (if transposeCW = true then (w, c) else (c, w)).fst h
              (if transposeCW = true then (w, c) else (c, w)).snd =
            alignUp (base + (2 * outWC.1 + (h - 1) * hS + (outWC.2 - 1) * cS + (batchN - 1) * nS)) 64 := by
          intro base hb
          unfold NeViewDstPort.extent
          cases transposeCW <;> simp only [Bool.false_eq_true, ↓reduceIte] at hOWC ⊢ <;>
            cases hOWC <;> exact (alignUp64_add_left hb).symm
        dsimp only at hBnd ⊢
        rw [hAdd _ hB64]
        exact ⟨by omega, s, resolveBarTarget_surface_mem hTgt, hDirOut, rfl, rfl⟩
      | scratch _ =>
        have h3 := (ex_ite_prop_err (ex_ite_prop_err (ex_ite_err hOk).2).2).2; cases h3
        intro _ _ hc; cases hc
      | kernel _ | configZero => cases hOk

private theorem decodeNeMatmulDstPort_outBound {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {p : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok p) :
    ∀ addr sp, p.target = .outputSurf addr sp →
      p.base + p.extent b m n ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp := by
  unfold decodeNeMatmulDstPort at hOk
  obtain ⟨_, hOk | hOk⟩ := ex_port_mode_split hOk
  · obtain ⟨_, _, hOk⟩ := except_bind_ok (ex_ite_prop_err hOk).2
    obtain ⟨_, hOk⟩ := ex_ite_err hOk; dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames _expChs _expBatch _l2Bytes jpChs at hOk
    have hOk1 := ex_opt_reg_guard2 hOk; dsimp -zeta only [jpChs] at hOk1
    extract_lets -underBinder +onlyGivenNames jpRow at hOk1
    have hOk2 := ex_opt_reg_guard hOk1; dsimp -zeta only [jpRow] at hOk2
    have hOk2 := (ex_ite_prop_err (ex_ite_err (ex_ite_err hOk2).2).2).2; cases hOk2
    intro _ _ hc; cases hc
  · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair (ex_ite_err hOk).2
    obtain ⟨_, hOk⟩ := ex_ite_err (ex_ite_err hOk).2; dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames _rowBN jpRow at hOk
    have hOk := ex_opt_reg_guard hOk; dsimp -zeta only [jpRow] at hOk
    extract_lets -underBinder +onlyGivenNames jpPl at hOk
    obtain ⟨plSt, _, hPl64, hOk⟩ := ex_neMatmul_dma_optStride hOk rfl (alignUp_dvd_64 (2 * n))
    dsimp -zeta only [jpPl] at hOk
    extract_lets -underBinder +onlyGivenNames jpNs at hOk
    obtain ⟨_, _, _, hOk⟩ := ex_neMatmul_dma_optStride hOk (alignUp_dvd_64 (2 * n)) (mul_mod_zero_of_right hPl64)
    dsimp -zeta only [jpNs] at hOk
    obtain ⟨tgt, hTgt, hOk⟩ := except_bind_ok hOk
    cases tgt with
    | surface s =>
      have ⟨hDir, h1⟩ := ex_ite_err_os hOk
      have ⟨_, h2⟩ := ex_ite_err_os h1
      have ⟨hBnd, h3⟩ := ex_ite_prop_os h2
      cases h3
      intro addr sp hEq; cases hEq
      have hDirOut : s.direction = .output := by
        cases hs : s.direction with | output => rfl | input => rw [hs] at hDir; cases hDir
      exact ⟨by unfold NeMatmulDstPort.extent; simp only [Bool.false_eq_true, ↓reduceIte]; omega,
        s, resolveBarTarget_surface_mem hTgt, hDirOut, rfl, rfl⟩
    | scratch _ =>
      have h3 := (ex_ite_prop_err (ex_ite_err hOk).2).2; cases h3
      intro _ _ hc; cases hc
    | kernel _ | configZero => cases hOk

private def OpOutBound (info : HwxInfo) : DecodedTaskOp → Prop
  | .oneSrc c h w _ dst _ _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.port.base + dst.port.extent c h w ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .twoSrc c h w _ _ _ _ _ _ _ _ dst _ _ _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.port.base + dst.port.extent c h w ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .neConv _ _ _ cout hout wout _ _ _ _ _ _ _ _ _ dst _ _ _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.port.base + dst.port.extent cout hout wout ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .pePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.port.base + dst.port.extent cout hout wout ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .nePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.port.base + dst.port.extent cout hout wout ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .peReduce sN sC _ _ _ _ _ dst _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.base + dst.extent sN sC ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .neChannelReduce _ h w _ _ dst _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.port.base + dst.port.extent 1 h w ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .neView batchN c h w transposeCW _ dst _ _ =>
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.base + dst.extent batchN outC h outW ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp
  | .neMatmul b m _ n _ _ _ dst _ _ =>
    ∀ addr sp, dst.target = .outputSurf addr sp →
      dst.base + dst.extent b m n ≤ sp ∧
      ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp

private theorem decodeTaskOp_outBound {hwx : ByteArray} {info : HwxInfo}
    {totalTasks taskId : Nat} {task : DecodedTask} {op : DecodedTaskOp}
    (h : decodeTaskOp hwx info totalTasks taskId task = .ok op) :
    OpOutBound info op := by
  have hOne : ∀ {known isNeAct f}, decodeOneSrcOp info task.writes known isNeAct f = .ok op → OpOutBound info op := by
    intro known isNeAct f h1
    rcases decodeOneSrcOp_extract h1 with ⟨_, c, h', w, _, _, dst, _, _, _, _, _, hDst, _, _, rfl⟩
    exact decodeResMemPort_outBound hDst
  unfold decodeTaskOp at h
  have ⟨_, h1⟩ := ex_ite_err_os h
  cases hCl : classifyTask task with
  | peOp =>
    rw [hCl] at h1
    obtain ⟨_, _, h2⟩ := except_bind_ok h1
    obtain ⟨mode, _, h3⟩ := except_bind_ok h2
    cases h2s : (mode == peCommonTwoSrcValue) with
    | true =>
      simp only [h2s, ↓reduceIte] at h3
      rcases decodeTwoSrcOp_extract h3 with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dst, _, _, _, _, _, _, _, _, _, _, hDst, _, _, _, rfl⟩
      exact decodeResMemPort_outBound hDst
    | false =>
      simp only [h2s, Bool.false_eq_true, ↓reduceIte] at h3
      split at h3
      · cases h3
      · cases hOp : task.writes.find? (·.byteAddr == regPeOp) with
        | none =>
          rw [hOp] at h3; dsimp only at h3
          obtain ⟨_, _, h5⟩ := except_bind_ok h3
          obtain ⟨_, _, h6⟩ := except_bind_ok h5
          obtain ⟨_, _, h7⟩ := except_bind_ok h6
          have ⟨_, h8⟩ := ex_ite_err_os h7
          exact hOne h8
        | some w =>
          rw [hOp] at h3; dsimp only at h3
          split at h3
          · exact hOne h3
          · split at h3
            · exact hOne h3
            · cases h3
  | neAct =>
    rw [hCl] at h1
    obtain ⟨_, _, h2⟩ := except_bind_ok h1
    obtain ⟨_, _, h3⟩ := except_bind_ok h2
    have ⟨_, h4⟩ := ex_ite_err_os h3
    obtain ⟨_, _, h5⟩ := except_bind_ok h4
    obtain ⟨_, _, h6⟩ := except_bind_ok h5
    obtain ⟨_, _, h7⟩ := except_bind_ok h6
    have ⟨_, h8⟩ := ex_ite_err_os h7
    obtain ⟨_, _, h9⟩ := except_bind_ok h8
    obtain ⟨_, _, h10⟩ := except_bind_ok h9
    have ⟨_, h11⟩ := ex_ite_err_os h10
    obtain ⟨_, _, h12⟩ := except_bind_ok h11
    obtain ⟨_, _, h13⟩ := except_bind_ok h12
    obtain ⟨_, _, h14⟩ := except_bind_ok h13
    obtain ⟨_, _, h15⟩ := except_bind_ok h14
    have ⟨_, h16⟩ := ex_ite_err_os h15
    obtain ⟨_, _, h17⟩ := except_bind_ok h16
    obtain ⟨_, _, h18⟩ := except_bind_ok h17
    split at h18
    · exact hOne (ex_ite_err_os (ex_ite_err_os h18).2).2
    · split at h18
      · exact hOne (ex_ite_err_os (ex_ite_err_os h18).2).2
      · split at h18
        · have ⟨_, h19⟩ := ex_ite_err_os h18
          obtain ⟨_, _, h20⟩ := except_bind_ok h19
          split at h20
          · exact hOne h20
          · obtain ⟨_, _, h21⟩ := except_bind_ok h20
            obtain ⟨_, _, h22⟩ := except_bind_ok h21
            have ⟨_, h23⟩ := ex_ite_err_os h22
            obtain ⟨_, _, h24⟩ := except_bind_ok h23
            obtain ⟨_, _, h25⟩ := except_bind_ok h24
            have ⟨_, h26⟩ := ex_ite_err_os h25
            exact hOne h26
        · cases h18
  | neConv =>
    rw [hCl] at h1
    rcases decodeNeConvOp_extract h1 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dst, _, _,
        _, _, _, _, _, _, _, _, _, _, hDst, _, _, rfl⟩
    exact decodeResMemPort_outBound hDst
  | pePool =>
    rw [hCl] at h1
    rcases decodePePoolOp_extract h1 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dst, _, _, _, _, _, _, hDst, _, _, rfl⟩
    exact decodeResMemPort_outBound hDst
  | nePool =>
    rw [hCl] at h1
    rcases decodeNePoolOp_extract h1 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dst, _, _, _, _, _, _, hDst, _, _, rfl⟩
    exact decodeResMemPort_outBound hDst
  | peReduce =>
    rw [hCl] at h1
    rcases decodePeReduceOp_extract h1 with
      ⟨_, _, _, _, _, _, _, _, _, dst, _, _, _, _, _, hDst, _, _, _, _, rfl⟩
    exact decodePeRedDstPort_outBound hDst
  | neChannelReduce =>
    rw [hCl] at h1
    rcases decodeNeChannelReduceOp_extract h1 with
      ⟨_, _, _, _, _, _, _, dst, _, _, _, _, _, hDst, _, _, rfl⟩
    exact decodeResMemPort_outBound hDst
  | neView =>
    rw [hCl] at h1
    rcases decodeNeViewOp_extract h1 with
      ⟨_, _, _, _, _, _, _, dst, _, _, _, _, _, _, hDst, _, _, rfl⟩
    exact decodeNeViewDstPort_outBound hDst
  | neMatmul =>
    rw [hCl] at h1
    rcases decodeNeMatmulOp_extract h1 with
      ⟨_, _, _, _, _, _, _, dst, _, _, _, _, _, _, hDst, _, _, rfl⟩
    exact decodeNeMatmulDstPort_outBound hDst
  | unknown => rw [hCl] at h1; cases h1

private theorem singleton_out_of_mem {info : HwxInfo} {out0 s : ValidatedSurface}
    (hOuts : info.surfaces.filter (·.direction == .output) = #[out0])
    (hMem : s ∈ info.surfaces.toList) (hDir : s.direction = .output) :
    s = out0 := by
  have hFilt : s ∈ (info.surfaces.filter (·.direction == .output)).toList := by
    rw [Array.toList_filter, List.mem_filter]
    exact ⟨hMem, by rw [hDir]; rfl⟩
  rw [hOuts] at hFilt
  simpa using hFilt

private theorem any_singleton_self {α : Type} (a : α) (p : α → Bool) (hp : p a = true) :
    #[a].any p = true := by
  rw [Array.any_eq_true]; exact ⟨0, by simp, by simpa using hp⟩

private theorem machineMicroStep_preserves_outSize {info : HwxInfo} {out0 : ValidatedSurface}
    (hOuts : info.surfaces.filter (·.direction == .output) = #[out0])
    {ops : Array DecodedTaskOp} (hBnd : ∀ i (hi : i < ops.size), OpOutBound info (ops[i]'hi))
    {op : MicroOp} {mst mst' : MicroProgState}
    (hStep : machineMicroStep ops op mst = .ok mst')
    (hPre : ∃ y, mst.prog.outputs = #[(out0, y)] ∧ y.size = out0.span.toNat / 2) :
    ∃ y', mst'.prog.outputs = #[(out0, y')] ∧ y'.size = out0.span.toNat / 2 := by
  rcases hPre with ⟨y, hyEq, hySz⟩
  have hWriteBuf : ∀ {c h w : Nat} {dst : MemRegion} {val : Nat → Nat → Nat → Option UInt16} {p' : ProgState},
      (∀ addr sp, dst.target = .outputSurf addr sp →
        dst.port.base + dst.port.extent c h w ≤ sp ∧
        ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp) →
      mst.prog.writeBuf dst.target dst.port c h w val = .ok p' →
      ∃ y', p'.outputs = #[(out0, y')] ∧ y'.size = out0.span.toNat / 2 := by
    intro c h w dst val p' hOB hW
    unfold ProgState.writeBuf at hW
    cases hTgt : dst.target with
    | inputSurf _ _ => rw [hTgt] at hW; cases hW
    | l2 => rw [hTgt] at hW; cases hW; exact ⟨y, hyEq, hySz⟩
    | scratch _ => rw [hTgt] at hW; cases hW; exact ⟨y, hyEq, hySz⟩
    | outputSurf addr sp =>
      rw [hTgt] at hW
      obtain ⟨hLe, s, hMem, hDir, rfl, rfl⟩ := hOB addr sp hTgt
      have hsEq : s = out0 := singleton_out_of_mem hOuts hMem hDir
      subst hsEq
      rw [hyEq] at hW
      have hany : (#[(s, y)].any (fun q => q.1.sect.addr == s.sect.addr)) = true :=
        any_singleton_self (s, y) _ (beq_self_eq_true _)
      simp only [hany, ↓reduceIte, Except.ok.injEq] at hW
      subst hW
      refine ⟨writeRegion y dst.port c h w (dst.port.extent c h w) val, by simp, ?_⟩
      unfold writeRegion; rw [Array.size_ofFn, hySz]; omega
  have hRetireBuf : ∀ {c h w : Nat} {dst : MemRegion} {t : Nat},
      (∀ addr sp, dst.target = .outputSurf addr sp →
        dst.port.base + dst.port.extent c h w ≤ sp ∧
        ∃ s ∈ info.surfaces.toList, s.direction = .output ∧ s.sect.addr = addr ∧ s.span.toNat = sp) →
      (match dst.target with
        | .l2 => Except.ok mst
        | tgt => match mst.resBuf t with
          | none => Except.error microOpErr
          | some outVal => match mst.prog.writeBuf tgt dst.port c h w outVal with
            | .error _ => Except.error microOpErr
            | .ok prog' => Except.ok { mst with prog := prog' }) = .ok mst' →
      ∃ y', mst'.prog.outputs = #[(out0, y')] ∧ y'.size = out0.span.toNat / 2 := by
    intro c h w dst t hOB hS
    cases hTgt : dst.target with
    | l2 => rw [hTgt] at hS; cases hS; exact ⟨y, hyEq, hySz⟩
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      rw [hTgt] at hS; dsimp only at hS
      cases hRes : mst.resBuf t with
      | none => rw [hRes] at hS; cases hS
      | some outVal =>
        rw [hRes] at hS; dsimp only at hS
        split at hS
        · cases hS
        · rename_i prog' hw
          cases hS; rw [← hTgt] at hw; exact hWriteBuf hOB hw
  unfold machineMicroStep at hStep
  cases hGet : ops[op.task]? with
  | none => rw [hGet] at hStep; dsimp only at hStep; cases hStep; exact ⟨y, hyEq, hySz⟩
  | some dop =>
    rw [hGet] at hStep; dsimp only at hStep
    cases op with
    | s1 t =>
      cases dop with
      | neMatmul _ _ _ _ _ _ _ _ _ _ =>
        dsimp only at hStep
        split at hStep
        · cases hStep
        · split at hStep
          · cases hStep
          · split at hStep
            · cases hStep
            · split at hStep
              · cases hStep
              · cases hStep; exact ⟨y, hyEq, hySz⟩
      | _ =>
        dsimp only at hStep
        split at hStep
        · cases hStep
        · split at hStep
          · cases hStep
          · cases hStep; exact ⟨y, hyEq, hySz⟩
    | s2 t =>
      cases dop with
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        dsimp only at hStep
        split at hStep
        · cases hStep
        · split at hStep
          · cases hStep
          · cases hStep; exact ⟨y, hyEq, hySz⟩
      | _ =>
        dsimp only at hStep; cases hStep; exact ⟨y, hyEq, hySz⟩
    | c t =>
      cases dop with
      | oneSrc _ _ _ _ dst _ _ _
      | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _
      | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _
      | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _
      | peReduce _ _ _ _ _ _ _ dst _ _
      | neChannelReduce _ _ _ _ _ dst _ _
      | neView _ _ _ _ _ _ dst _ _ =>
        dsimp only at hStep
        cases hb : mst.src1Buf t with
        | none => rw [hb] at hStep; cases hStep
        | some _ =>
          rw [hb] at hStep
          cases hd : dst.target <;> rw [hd] at hStep <;> (cases hStep; exact ⟨y, hyEq, hySz⟩)
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _
      | neMatmul _ _ _ _ _ _ _ dst _ _ =>
        dsimp only at hStep
        cases hb1 : mst.src1Buf t <;> cases hb2 : mst.src2Buf t <;> rw [hb1, hb2] at hStep
        · cases hStep
        · cases hStep
        · cases hStep
        · cases hd : dst.target <;> rw [hd] at hStep <;> (cases hStep; exact ⟨y, hyEq, hySz⟩)
    | r t =>
      have ht : t < ops.size := (Array.getElem?_eq_some_iff.mp hGet).1
      have hDopEq : ops[t]'ht = dop := Option.some.inj ((Array.getElem?_eq_getElem ht).symm.trans hGet)
      have hOB := hDopEq ▸ hBnd t ht
      cases dop with
      | oneSrc c h w _ dst _ _ _ =>
        dsimp only at hStep; exact hRetireBuf hOB hStep
      | twoSrc c h w _ _ _ _ _ _ _ _ dst _ _ _ _ =>
        dsimp only at hStep; exact hRetireBuf hOB hStep
      | neConv _ _ _ cout hout wout _ _ _ _ _ _ _ _ _ dst _ _ _ _ =>
        dsimp only at hStep; exact hRetireBuf hOB hStep
      | pePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
        dsimp only at hStep; exact hRetireBuf hOB hStep
      | nePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
        dsimp only at hStep; exact hRetireBuf hOB hStep
      | neChannelReduce _ h w _ _ dst _ _ =>
        dsimp only at hStep; exact hRetireBuf hOB hStep
      | peReduce sN sC _ _ _ _ _ dst _ _ =>
        dsimp only at hStep
        cases hT : dst.target with
        | l2 => rw [hT] at hStep; cases hStep; exact ⟨y, hyEq, hySz⟩
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          rw [hT] at hStep; dsimp only at hStep
          cases hRes : mst.resBuf t with
          | none => rw [hRes] at hStep; cases hStep
          | some outVal =>
            rw [hRes] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · rename_i p' hW; cases hStep
              unfold ProgState.writePeRedBuf at hW; rw [hT] at hW; dsimp only at hW
              first
              | (cases hW; done)
              | (cases hW; exact ⟨y, hyEq, hySz⟩)
              | (obtain ⟨hLe, s, hMem, hDir, rfl, rfl⟩ := hOB _ _ hT
                 have hsEq : s = out0 := singleton_out_of_mem hOuts hMem hDir
                 subst hsEq; rw [hyEq] at hW
                 have hany := any_singleton_self (s, y) (fun q => q.1.sect.addr == s.sect.addr) (beq_self_eq_true _)
                 simp only [hany, ↓reduceIte, Except.ok.injEq] at hW; subst hW
                 refine ⟨writePeRedDstRegion y dst sN sC (dst.extent sN sC) (fun n c => outVal n c 0), by simp, ?_⟩
                 unfold writePeRedDstRegion; rw [Array.size_ofFn, hySz]; omega)
      | neView batchN c h w transposeCW _ dst _ _ =>
        dsimp only at hStep
        cases hT : dst.target with
        | l2 => rw [hT] at hStep; cases hStep; exact ⟨y, hyEq, hySz⟩
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          rw [hT] at hStep; dsimp only at hStep
          cases hRes : mst.resBuf t with
          | none => rw [hRes] at hStep; cases hStep
          | some outVal =>
            rw [hRes] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · rename_i p' hW; cases hStep
              unfold ProgState.writeNeViewBuf at hW; rw [hT] at hW; dsimp only at hW
              first
              | (cases hW; done)
              | (cases hW; exact ⟨y, hyEq, hySz⟩)
              | (obtain ⟨hLe, s, hMem, hDir, rfl, rfl⟩ := hOB _ _ hT
                 have hsEq : s = out0 := singleton_out_of_mem hOuts hMem hDir
                 subst hsEq; rw [hyEq] at hW
                 have hany := any_singleton_self (s, y) (fun q => q.1.sect.addr == s.sect.addr) (beq_self_eq_true _)
                 simp only [hany, ↓reduceIte, Except.ok.injEq] at hW; subst hW
                 refine ⟨writeNeViewDstRegion y dst batchN (if transposeCW = true then (w, c) else (c, w)).fst h
                   (if transposeCW = true then (w, c) else (c, w)).snd
                   (dst.extent batchN (if transposeCW = true then (w, c) else (c, w)).fst h
                     (if transposeCW = true then (w, c) else (c, w)).snd)
                   (fun ni oc yy ox => outVal (ni * (if transposeCW = true then (w, c) else (c, w)).fst + oc) yy ox), by simp, ?_⟩
                 unfold writeNeViewDstRegion; rw [Array.size_ofFn, hySz]
                 cases transposeCW
                 · change dst.base + dst.extent batchN c h w ≤ s.span.toNat at hLe
                   simp only [Bool.false_eq_true, ↓reduceIte]; omega
                 · change dst.base + dst.extent batchN w h c ≤ s.span.toNat at hLe
                   simp only [↓reduceIte]; omega)
      | neMatmul b m _ n _ _ _ dst _ _ =>
        dsimp only at hStep
        cases hT : dst.target with
        | l2 => rw [hT] at hStep; cases hStep; exact ⟨y, hyEq, hySz⟩
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          rw [hT] at hStep; dsimp only at hStep
          cases hRes : mst.resBuf t with
          | none => rw [hRes] at hStep; cases hStep
          | some outVal =>
            rw [hRes] at hStep; dsimp only at hStep
            split at hStep
            · cases hStep
            · rename_i p' hW; cases hStep
              unfold ProgState.writeNeMatmulBuf at hW; rw [hT] at hW; dsimp only at hW
              first
              | (cases hW; done)
              | (cases hW; exact ⟨y, hyEq, hySz⟩)
              | (obtain ⟨hLe, s, hMem, hDir, rfl, rfl⟩ := hOB _ _ hT
                 have hsEq : s = out0 := singleton_out_of_mem hOuts hMem hDir
                 subst hsEq; rw [hyEq] at hW
                 have hany := any_singleton_self (s, y) (fun q => q.1.sect.addr == s.sect.addr) (beq_self_eq_true _)
                 simp only [hany, ↓reduceIte, Except.ok.injEq] at hW; subst hW
                 refine ⟨writeNeMatmulDstRegion y dst b m n (dst.extent b m n) outVal, by simp, ?_⟩
                 unfold writeNeMatmulDstRegion; rw [Array.size_ofFn, hySz]; omega)

theorem runProgram_singleton_output_size {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {inputs : Array (Surface UInt16)} {yHwx : Surface UInt16}
    (hOuts : info.surfaces.filter (·.direction == .output) = #[out0])
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx]) :
    yHwx.size = out0.span.toNat / 2 := by
  obtain ⟨text, tasks, ops, hOpsSz, hText, hTasks, hDecOps, hEach, hSeqRun⟩ :=
    evalMicroTrace_seqTrace_eq_runProgram hRun
  have hBnd : ∀ i (hi : i < ops.size), OpOutBound info (ops[i]'hi) := fun i hi => by
    have hi' : i < tasks.size := hOpsSz ▸ hi
    exact decodeTaskOp_outBound (hEach i hi').1
  unfold runProgramConcurrent at hSeqRun
  rw [hText] at hSeqRun; dsimp only [bind, Except.bind] at hSeqRun
  rw [hTasks] at hSeqRun; dsimp only [bind, Except.bind] at hSeqRun
  have ⟨_, hSeqRun⟩ := ex_ite_prop_os hSeqRun
  have ⟨_, hSeqRun⟩ := ex_ite_err_os hSeqRun
  have ⟨_, hSeqRun⟩ := ex_ite_err_os hSeqRun
  have ⟨_, hSeqRun⟩ := ex_ite_err_os hSeqRun
  have ⟨_, hSeqRun⟩ := ex_ite_err_os hSeqRun
  rw [hDecOps] at hSeqRun; dsimp only [bind, Except.bind] at hSeqRun
  obtain ⟨mstFinal, hEvalTr, hPure⟩ := except_bind_ok hSeqRun
  have hTrPres : ∀ (tr : List MicroOp) (m0 m1 : MicroProgState),
      evalMicroTrace (machineMicroStep ops) tr m0 = .ok m1 →
      (∃ y, m0.prog.outputs = #[(out0, y)] ∧ y.size = out0.span.toNat / 2) →
      ∃ y', m1.prog.outputs = #[(out0, y')] ∧ y'.size = out0.span.toNat / 2 := by
    intro tr; induction tr with
    | nil => intro m0 m1 he h0; cases he; exact h0
    | cons u rest ih =>
      intro m0 m1 he h0
      unfold evalMicroTrace at he
      obtain ⟨mMid, hStep, hRest⟩ := except_bind_ok he
      exact ih mMid m1 hRest (machineMicroStep_preserves_outSize hOuts hBnd hStep h0)
  have hInit : ∃ y, (initMicroProgState {
      inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[] }).prog.outputs = #[(out0, y)] ∧ y.size = out0.span.toNat / 2 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [initMicroProgState, hOuts], by simp⟩
  obtain ⟨y', hy'Eq, hy'Sz⟩ := hTrPres _ _ _ hEvalTr hInit
  simp only [pure, Except.pure, Except.ok.injEq, hy'Eq, Array.map_singleton] at hPure
  have hYEq : y' = yHwx := by
    have := congrArg Array.toList hPure
    simpa using this
  exact hYEq ▸ hy'Sz

end Vane.Proofs.Elf.OutputSize
