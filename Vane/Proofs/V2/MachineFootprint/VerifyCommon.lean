module

public import Vane.Proofs.V2.MachineFootprint.Common
import all Vane.Verify
import Vane.Proofs.V2.BackendDag.Core

public section

/-!
# Verifier Extraction Helpers

Shared helpers matching `Vane.Verify` by definitional equality and decoder extraction lemmas
for the per-op-family footprint containment proofs.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 4. Verifier Extraction Helpers (Matching `Vane.Verify` by Definitional Equality)
-- ============================================================================

/-- Definitional mirror of `Vane.Verify`'s private `findSurfaceIndex`. -/
@[expose] def myFindSurfaceIndex (info : HwxInfo) (surf : ValidatedSurface) : Nat := Id.run do
  for i in [:info.surfaces.size] do
    if info.surfaces[i]!.sect.addr == surf.sect.addr then
      return i
  return 0

/-- Surface-to-`BarResource` map definitionally matching `Vane.Verify`. -/
@[expose] def mySurfRes (info : HwxInfo) (s : ValidatedSurface) : BarResource :=
  BarResource.surface (myFindSurfaceIndex info s) s.shortName

theorem ex_throw_ite {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

private theorem ex_throw_prop_ite {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (throw msg >>= k) else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r := by
  by_cases hP : P
  · simp [hP, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

theorem reg_eq_find {ws : Array DecodedWrite} {addr : Nat} {name : String} {v : UInt32}
    (h : reg ws addr name = .ok v) :
    ∃ w, ws.find? (fun w => w.byteAddr == addr) = some w ∧ w.value = v := by
  unfold reg at h
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => simp [hf] at h
  | some w => simp [hf] at h; exact ⟨w, rfl, h⟩

theorem myRequireDecodedWrite_ok {ws : Array DecodedWrite} {addr : Nat} {lbl : String}
    {w : DecodedWrite}
    (h : (match ws.find? (fun w => w.byteAddr == addr) with
          | some w => pure w
          | none => (throw s!"missing required register {lbl} ({toHex addr})" : Except String DecodedWrite)) = .ok w) :
    ws.find? (fun w => w.byteAddr == addr) = some w := by
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some w0 => simp [hf, pure, Except.pure] at h; subst h; rfl

theorem find_eq_none_of_known_regs {ws : Array DecodedWrite} {known : List Nat} {addr : Nat}
    (hAll : ws.find? (fun w => !known.contains w.byteAddr) = none)
    (hNotIn : known.contains addr = false) :
    ws.find? (fun w => w.byteAddr == addr) = none := by
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => rfl
  | some w =>
    have hMem : w ∈ ws := Array.mem_of_find?_eq_some hf
    have hAddr : w.byteAddr = addr := by
      have hp := Array.find?_some hf; simpa using hp
    have hNone := Array.find?_eq_none.mp hAll w hMem
    rw [hAddr, hNotIn] at hNone
    exact False.elim (hNone rfl)

private theorem array_find?_eq_some_of_mem_addr {arr : Array ValidatedSurface} {vm : UInt64} {s : ValidatedSurface}
    (hf : arr.find? (fun x => x.sect.addr == vm) = some s) :
    arr.find? (fun x => x.sect.addr == s.sect.addr) = some s := by
  have hp := Array.find?_some hf
  have heq : s.sect.addr = vm := by simpa using hp
  rw [heq]; exact hf

theorem resolveBarTarget_surface_find {info : HwxInfo} {slot : UInt8} {s : ValidatedSurface}
    (h : resolveBarTarget info slot = .ok (.surface s)) :
    info.surfaces.find? (fun x => x.sect.addr == s.sect.addr) = some s := by
  unfold resolveBarTarget at h
  obtain ⟨vm, _, h⟩ := ex_bind_mf h
  cases h0 : (vm == 0) with
  | true => simp [h0, pure, Except.pure] at h
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : info.surfaces.find? (fun x => x.sect.addr == vm) with
    | some surf =>
      simp only [hf, pure, Except.pure] at h
      cases h
      exact array_find?_eq_some_of_mem_addr hf
    | none =>
      simp only [hf] at h
      cases hk : info.kernelSection with
      | some kSec =>
        cases hkEq : (kSec.addr == vm) <;> cases hs : info.scratchSection with
        | none => simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        | some sSec =>
          cases hsEq : (sSec.addr == vm) <;>
            simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | none =>
        cases hs : info.scratchSection with
        | none => simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        | some sSec =>
          cases hsEq : (sSec.addr == vm) <;>
            simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

@[expose] def myRequireDecodedWrite (writes : Array DecodedWrite) (addr : Nat) (label : String) :
    Except String DecodedWrite :=
  match writes.find? (fun w => w.byteAddr == addr) with
  | some w => pure w
  | none => throw s!"missing required register {label} ({toHex addr})"

@[expose] def myResolveBasePair (info : HwxInfo) (writes : Array DecodedWrite)
    (loAddr hiAddr : Nat) (loName hiName prefixMsg : String) :
    Except String (UInt8 × BarTarget × Nat × Nat) := do
  let wLo ← myRequireDecodedWrite writes loAddr loName
  let wHi ← myRequireDecodedWrite writes hiAddr hiName
  let some loSlot := wLo.barSlot
    | throw s!"{prefixMsg}: {loName} ({toHex loAddr}) must carry a BAR slot"
  let some hiSlot := wHi.barSlot
    | throw s!"{prefixMsg}: {hiName} ({toHex hiAddr}) must carry a BAR slot"
  if loSlot != hiSlot then
    throw s!"{prefixMsg}: {loName}/{hiName} BAR slot mismatch ({loSlot} != {hiSlot})"
  let target ← resolveBarTarget info loSlot
  let fullOff : Nat := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  pure (loSlot, target, fullOff, wLo.payloadOffset)

theorem myResolveBasePair_ok {info : HwxInfo} {ws : Array DecodedWrite}
    {loAddr hiAddr : Nat} {loName hiName prefixMsg : String}
    {slot : UInt8} {tgt : BarTarget} {off pOff : Nat}
    (h : myResolveBasePair info ws loAddr hiAddr loName hiName prefixMsg = .ok (slot, tgt, off, pOff)) :
    ∃ wLo wHi,
      ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
      ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      off = (wHi.value.toNat <<< 32) ||| wLo.value.toNat := by
  unfold myResolveBasePair at h
  obtain ⟨wLo, hLo, h⟩ := ex_bind_mf h
  obtain ⟨wHi, hHi, h⟩ := ex_bind_mf h
  have hfLo := myRequireDecodedWrite_ok hLo
  have hfHi := myRequireDecodedWrite_ok hHi
  cases hSLo : wLo.barSlot with
  | none => simp [hSLo, throw, throwThe, MonadExceptOf.throw] at h
  | some loS =>
    simp only [hSLo] at h
    cases hSHi : wHi.barSlot with
    | none => simp [hSHi, throw, throwThe, MonadExceptOf.throw] at h
    | some hiS =>
      simp only [hSHi] at h
      have ⟨hNe, h⟩ := ex_throw_ite h
      have hSEq : loS = hiS := by simpa using hNe
      obtain ⟨tgt0, hRes, hPure⟩ := ex_bind_mf h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨rfl, rfl, rfl, _⟩
      exact ⟨wLo, wHi, hfLo, hfHi, hSLo, by rw [hSHi, ← hSEq], hRes, rfl⟩

@[expose] def myDecodeResPortCfg (word : UInt32) (isFirst isLast : Bool) (prefixMsg : String) :
    Except String (Bool × Bool) := do
  let mode ← decodeFieldChecked resCfgMultiLayout word "mode"
  let direct ← decodeFieldChecked resCfgMultiLayout word "direct"
  let waitNe4 ← decodeFieldChecked resCfgMultiLayout word "waitNe4"
  let waitNe5 ← decodeFieldChecked resCfgMultiLayout word "waitNe5"
  let dmaFlag ← decodeFieldChecked resCfgMultiLayout word "dmaFlag"
  let p ← decodeFieldChecked resCfgMultiLayout word "P"
  let waitPe20 ← decodeFieldChecked resCfgMultiLayout word "waitPe20"
  let waitPe22 ← decodeFieldChecked resCfgMultiLayout word "waitPe22"
  if p != 1 then
    throw s!"{prefixMsg}: resCfg P={p} must be 1"
  if dmaFlag != 1 then
    throw s!"{prefixMsg}: resCfg dmaFlag must be 1 ({toHex word.toNat})"
  if mode != portModeL2 && mode != portModeDma then
    throw s!"{prefixMsg}: resCfg mode={mode} must be 0 (L2) or 2 (DMA)"
  let isL2 := mode == portModeL2
  if isLast && isL2 then
    throw s!"{prefixMsg}: final task resCfg must use DMA mode=2 (cannot leave output L2-resident)"
  if isL2 && direct != 0 then
    throw s!"{prefixMsg}: resCfg in L2-resident mode=0 must have direct=0"
  if isFirst then
    if waitNe4 != 1 || waitNe5 != 1 || waitPe20 != 1 || waitPe22 != 1 then
      throw s!"{prefixMsg}: first-task resCfg {toHex word.toNat} missing first-task mask bits"
  else
    if waitNe4 != 0 || waitNe5 != 0 || waitPe20 != 0 || waitPe22 != 0 then
      throw s!"{prefixMsg}: resCfg on taskId > 0 must clear wait bits ({toHex word.toNat})"
  pure (isL2, direct == 1)

theorem myDecodeResPortCfg_ok {word : UInt32} {isFirst isLast : Bool} {prefixMsg : String}
    {resIsL2 direct : Bool}
    (h : myDecodeResPortCfg word isFirst isLast prefixMsg = .ok (resIsL2, direct)) :
    ∃ mode directU,
      decodeFieldChecked resCfgMultiLayout word "mode" = .ok mode ∧
      decodeFieldChecked resCfgMultiLayout word "direct" = .ok directU ∧
      resIsL2 = (mode == portModeL2) ∧ direct = (directU == 1) := by
  unfold myDecodeResPortCfg at h
  obtain ⟨mode, hMode, h⟩ := ex_bind_mf h
  obtain ⟨directU, hDir, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  cases isFirst with
  | true =>
    simp only [↓reduceIte] at h
    have ⟨_, h⟩ := ex_throw_ite h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨mode, directU, hMode, hDir, h.1.symm, h.2.symm⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := ex_throw_ite h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨mode, directU, hMode, hDir, h.1.symm, h.2.symm⟩

@[expose] def myVerifyDmaStridesAndBounds
    (writes : Array DecodedWrite) (c h w baseOff cap : Nat) (isSurface : Bool)
    (rowAddr planeAddr : Nat) (rowName planeName dirLabel targetLabel prefixMsg : String) :
    Except String (Nat × WriteCoverage) := do
  if baseOff % 64 != 0 then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} base offset {toHex baseOff} is not {64}-byte aligned"
  let rowStride ← match writes.find? (fun w => w.byteAddr == rowAddr) with
    | some wr =>
      let rs := wr.value.toNat
      if rs < 2 * w || rs % 64 != 0 then
        throw s!"{prefixMsg}: {dirLabel} row stride {rowName} ({rs}) must be >= {2 * w} and {64}-byte aligned"
      pure rs
    | none =>
      if h == 1 then pure (alignUp (2 * w) 64)
      else throw s!"{prefixMsg}: missing required register {rowName} ({toHex rowAddr}) for H={h} > 1"
  let planeStride ← match writes.find? (fun w => w.byteAddr == planeAddr) with
    | some wp =>
      let ps := wp.value.toNat
      if ps < h * rowStride then
        throw s!"{prefixMsg}: {dirLabel} plane stride ({planeName}={ps}) < H * rowStride ({h * rowStride})"
      pure ps
    | none =>
      if c == 1 then pure (h * rowStride)
      else throw s!"{prefixMsg}: missing required register {planeName} ({toHex planeAddr}) for C={c} > 1"
  let extent := if c == 0 || h == 0 then 0 else (c - 1) * planeStride + h * rowStride
  if extent == 0 || baseOff + extent > cap then
    throw s!"{prefixMsg}: {dirLabel} range [{toHex baseOff}, {toHex (baseOff + extent)}) exceeds {targetLabel} capacity {cap}"
  if isSurface && c > 1 && planeStride > 0 && (baseOff % planeStride) + h * rowStride > planeStride then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} plane bleed: (baseOff % planeStride) ({toHex (baseOff % planeStride)}) + H * rowStride ({h * rowStride}) > planeStride ({planeStride})"
  let cov := classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 planeStride rowStride
  pure (extent, cov)

theorem ex_throw_ite_prop {α : Type} {p : Prop} [Decidable p]
    {e : String} {k : Unit → Except String α} {r : α}
    (h : (if p then throw e >>= k else k ()) = .ok r) :
    ¬ p ∧ k () = .ok r := by
  by_cases hp : p
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · exact ⟨hp, by simpa [hp] using h⟩

/-- Spec matching `decodeDmaMemPort`'s row/plane stride semantics (explicit register or `h = 1` / `c = 1` default). -/
@[expose] def DmaPortSpec (ws : Array DecodedWrite) (rowAddr planeAddr c h w : Nat) (p : MemPort) : Prop :=
  p.layout = .chw ∧
  (match ws.find? (fun x => x.byteAddr == rowAddr) with
   | some wr => p.rowStride = wr.value.toNat
   | none => h = 1 ∧ p.rowStride = alignUp (2 * w) 64) ∧
  (match ws.find? (fun x => x.byteAddr == planeAddr) with
   | some wp => p.chanStride = wp.value.toNat
   | none => c = 1 ∧ p.chanStride = h * p.rowStride)

theorem myVerifyDmaStridesAndBounds_extent_ge
    {ws : Array DecodedWrite} {c h w cV hV wV baseOff cap : Nat} {isSurface : Bool}
    {rowAddr planeAddr : Nat} {rowName planeName dirLabel targetLabel prefixMsg : String}
    {ext : Nat} {cov : WriteCoverage} {p : MemPort}
    (hVer : myVerifyDmaStridesAndBounds ws cV hV wV baseOff cap isSurface
      rowAddr planeAddr rowName planeName dirLabel targetLabel prefixMsg = .ok (ext, cov))
    (hPort : DmaPortSpec ws rowAddr planeAddr c h w p)
    (hStr : mfPortStridesOk p c h w)
    (hc0 : 0 < c) (hh0 : 0 < h)
    (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV) :
    p.extent c h w ≤ ext := by
  rcases hPort with ⟨hLay, hRowSpec, hPlaneSpec⟩
  unfold mfPortStridesOk at hStr
  rw [hLay] at hStr
  rcases hStr with ⟨_, hRowDvd, hPlaneDvd, hRowGe, _⟩
  unfold myVerifyDmaStridesAndBounds at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  dsimp -zeta only at hVer
  extract_lets -underBinder +onlyGivenNames jpRow at hVer
  have hRowStep : ∃ rs : Nat,
      rs % 64 = 0 ∧ 2 * w + (h - 1) * p.rowStride ≤ hV * rs ∧ jpRow rs = .ok (ext, cov) := by
    cases hRow : ws.find? (fun x => x.byteAddr == rowAddr) with
    | some wr =>
      rw [hRow] at hRowSpec hVer
      have ⟨hRowOk, hVer1⟩ := ex_throw_ite hVer
      obtain ⟨rs, hRsEq, hVer1⟩ := ex_bind_mf hVer1
      cases hRsEq
      have h1 : 2 * w + (h - 1) * p.rowStride ≤ h * p.rowStride := by
        have : h * p.rowStride = p.rowStride + (h - 1) * p.rowStride := by
          cases h with
          | zero => omega
          | succ h' => simp [Nat.succ_mul, Nat.add_comm]
        omega
      have h2 : h * p.rowStride ≤ hV * p.rowStride := Nat.mul_le_mul_right _ hhLe
      exact ⟨wr.value.toNat, by rw [← hRowSpec]; exact hRowDvd, by rw [← hRowSpec]; omega, hVer1⟩
    | none =>
      rw [hRow] at hRowSpec hVer
      rcases hRowSpec with ⟨hh1, _⟩
      dsimp -zeta only at hVer
      by_cases hhV1 : (hV == 1) = true
      · simp only [hhV1, ↓reduceIte] at hVer
        obtain ⟨rs, hRsEq, hVer1⟩ := ex_bind_mf hVer
        cases hRsEq
        have hhV : hV = 1 := beq_iff_eq.mp hhV1
        have hGe : 2 * wV ≤ alignUp (2 * wV) 64 := alignUp64_ge (2 * wV)
        refine ⟨alignUp (2 * wV) 64, alignUp64_dvd _, ?_, hVer1⟩
        rw [hh1, hhV]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]; omega
      · simp [hhV1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
  obtain ⟨rs, hRs64, hRowBound, hVer1⟩ := hRowStep
  dsimp -zeta only [jpRow] at hVer1
  extract_lets -underBinder +onlyGivenNames jpPlane at hVer1
  have hPlaneStep : ∃ ps : Nat,
      ps % 64 = 0 ∧ (c - 1) * p.chanStride ≤ (cV - 1) * ps ∧ jpPlane ps = .ok (ext, cov) := by
    cases hPlane : ws.find? (fun x => x.byteAddr == planeAddr) with
    | some wp =>
      rw [hPlane] at hPlaneSpec hVer1
      by_cases hPsLt : wp.value.toNat < hV * rs
      · simp [hPsLt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer1
      · simp only [hPsLt, ↓reduceIte] at hVer1
        obtain ⟨ps, hPsEq, hVer2⟩ := ex_bind_mf hVer1
        cases hPsEq
        have h3 : (c - 1) * p.chanStride ≤ (cV - 1) * p.chanStride := Nat.mul_le_mul_right _ (by omega)
        exact ⟨wp.value.toNat, by rw [← hPlaneSpec]; exact hPlaneDvd, by rw [← hPlaneSpec]; exact h3, hVer2⟩
    | none =>
      rw [hPlane] at hPlaneSpec hVer1
      rcases hPlaneSpec with ⟨hc1, _⟩
      dsimp -zeta only at hVer1
      by_cases hcV1 : (cV == 1) = true
      · simp only [hcV1, ↓reduceIte] at hVer1
        obtain ⟨ps, hPsEq, hVer2⟩ := ex_bind_mf hVer1
        cases hPsEq
        refine ⟨hV * rs, by rw [Nat.mul_mod, hRs64]; simp, ?_, hVer2⟩
        rw [hc1]; simp
      · simp [hcV1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer1
  obtain ⟨ps, hPs64, hPlaneBound, hVer2⟩ := hPlaneStep
  dsimp -zeta only [jpPlane] at hVer2
  have ⟨_, hVer2⟩ := ex_throw_ite hVer2
  have ⟨_, hVer2⟩ := ex_throw_ite hVer2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hVer2
  have hExtEq : ext = (cV - 1) * ps + hV * rs := by
    have h0 : (cV == 0 || hV == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
    rw [h0] at hVer2; exact hVer2.1.symm
  have hRawLe : 2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride ≤
      (cV - 1) * ps + hV * rs := by omega
  have hDvd : ((cV - 1) * ps + hV * rs) % 64 = 0 := by
    have h1 : (cV - 1) * ps % 64 = 0 := by rw [Nat.mul_mod, hPs64]; simp
    have h2 : hV * rs % 64 = 0 := by rw [Nat.mul_mod, hRs64]; simp
    omega
  rw [MemPort.extent, hLay, hExtEq]
  exact alignUp64_le_of_le_dvd hRawLe hDvd

@[expose] def myVerifyConvGeometry
    (fullH fullW kh kw sy sx hout wout pt pl : Nat) : Except String (Nat × Nat) := do
  if hout == 0 || wout == 0 then
    throw s!"{kh}x{kw} spatial geometry mismatch: Hout={hout}, Wout={wout} must be >= 1"
  if pt >= kh || pl >= kw then
    throw s!"{kh}x{kw} spatial geometry mismatch: pad (pt={pt}, pl={pl}) must satisfy pt < {kh}, pl < {kw}"
  if kh == 2 && pt == 0 && (hout - 1) * sy + 2 > fullH then
    throw s!"{kh}x{kw} spatial geometry mismatch: kh=2 with pt=0 and bottom overhang ((Hout-1)*sy+2={(hout - 1) * sy + 2} > H={fullH}) is forbidden"
  if kw == 2 && pl == 0 && (wout - 1) * sx + 2 > fullW then
    throw s!"{kh}x{kw} spatial geometry mismatch: kw=2 with pl=0 and right overhang ((Wout-1)*sx+2={(wout - 1) * sx + 2} > W={fullW}) is forbidden"
  let mut hOk := false
  for pb in [:kh] do
    if fullH + pt + pb >= kh && (fullH + pt + pb - kh) / sy + 1 == hout then
      hOk := true
  let mut wOk := false
  for pr in [:kw] do
    if fullW + pl + pr >= kw && (fullW + pl + pr - kw) / sx + 1 == wout then
      wOk := true
  if !hOk || !wOk then
    throw s!"{kh}x{kw} spatial geometry mismatch: input=({fullH}x{fullW}), stride=({sy}x{sx}), output=({hout}x{wout}), pad=(pt={pt}, pl={pl}) has no valid pb < {kh}, pr < {kw}"
  let rkW := alignUp kw sx
  let rkH := alignUp kh sy
  let expWin := if sx == 1 then fullW else min fullW ((wout - 1) * sx + rkW - pl)
  let expHin := if sy == 1 then fullH else min fullH ((hout - 1) * sy + rkH - pt)
  pure (expWin, expHin)

theorem myVerifyConvGeometry_le
    {fullH fullW kh kw sy sx hout wout pt pl expWin expHin : Nat}
    (h : myVerifyConvGeometry fullH fullW kh kw sy sx hout wout pt pl = .ok (expWin, expHin)) :
    expWin ≤ fullW ∧ expHin ≤ fullH := by
  unfold myVerifyConvGeometry at h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  have ⟨_, h⟩ := ex_throw_ite h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hW, hH⟩
  constructor
  · rw [← hW]; split <;> omega
  · rw [← hH]; split <;> omega

private theorem forIn_list_mono_max {α : Type} (f1 f2 : α → Nat)
    (hf : ∀ x, f1 x ≤ f2 x) :
    ∀ (l : List α) (b1 b2 : Nat), b1 ≤ b2 →
      (Id.run (forIn l b1 (fun x b => pure (ForInStep.yield (if f1 x > b then f1 x else b))))) ≤
      (Id.run (forIn l b2 (fun x b => pure (ForInStep.yield (if f2 x > b then f2 x else b)))))
  | [], b1, b2, hle => by simpa [Id.run, pure] using hle
  | x :: xs, b1, b2, hle => by
    simp only [Id.run, List.forIn_cons, pure, bind]
    have hx := hf x
    apply forIn_list_mono_max f1 f2 hf xs
    split <;> split <;> omega

theorem convInRows_mono {kh kw h1 h2 sy sx pt hout th : Nat} (hle : h1 ≤ h2) :
    convInRows kh kw h1 sy sx pt hout th ≤ convInRows kh kw h2 sy sx pt hout th := by
  unfold convInRows
  simp only [Id.run]
  cases h0 : (th == 0 || hout == 0) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h11 : (kh == 1 && kw == 1 && sx == 1 && sy == 1) with
    | true => simp only [↓reduceIte, pure]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hStepEq : ∀ h,
          forIn [:convCeilDiv hout th] (0 : Nat)
            (fun i r =>
              let y0 := i * th
              let y1 := min hout (y0 + th)
              if y1 > y0 then
                let hi := min h ((y1 - 1) * sy + alignUp kh sy - pt)
                let lo := y0 * sy - pt
                let rows := hi - lo
                if rows > r then (pure (ForInStep.yield rows) : Id _) else pure (ForInStep.yield r)
              else pure (ForInStep.yield r)) =
          forIn (List.range' 0 (convCeilDiv hout th) 1) (0 : Nat)
            (fun i b =>
              let v := if min hout (i * th + th) > i * th then
                  min h ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt)
                else 0
              pure (ForInStep.yield (if v > b then v else b))) := by
        intro h
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        have hSz : [:convCeilDiv hout th].size = convCeilDiv hout th := by
          simp [Std.Legacy.Range.size]
        rw [hSz]
        congr 1; funext i b
        dsimp only
        by_cases hgt : min hout (i * th + th) > i * th
        · simp only [hgt, ↓reduceIte]; split <;> rfl
        · simp only [hgt, ↓reduceIte, show ¬(0 > b) by omega]
      change (Id.run (forIn [:convCeilDiv hout th] (0 : Nat) _)) ≤
             (Id.run (forIn [:convCeilDiv hout th] (0 : Nat) _))
      rw [hStepEq h1, hStepEq h2]
      exact forIn_list_mono_max
        (fun i => if min hout (i * th + th) > i * th then
          min h1 ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt) else 0)
        (fun i => if min hout (i * th + th) > i * th then
          min h2 ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt) else 0)
        (fun i => by split <;> omega)
        _ 0 0 (Nat.le_refl 0)

@[expose] def myVPoolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat := Id.run do
  if th == 0 || oh == 0 then
    return 0
  let ke := if isNe then alignUp kh sh else max kh sh
  let nTiles := convCeilDiv oh th
  let mut best := 0
  for i in [:nTiles] do
    let o0 := i * th
    let o1 := min oh (o0 + th)
    if o1 > o0 then
      let lo := o0 * sh - pt
      let hi := min usedH ((o1 - 1) * sh + ke - pt)
      let rows := hi - lo
      if rows > best then
        best := rows
  return best

private theorem forIn_id_append {α β : Type} (l1 l2 : List α) (b : β)
    (f : α → β → Id (ForInStep β)) (hYield : ∀ x y, ∃ y', f x y = pure (.yield y')) :
    Id.run (forIn (l1 ++ l2) b f) = Id.run (forIn l2 (Id.run (forIn l1 b f)) f) := by
  induction l1 generalizing b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b', hb'⟩ := hYield x b
    simp only [List.cons_append, Id.run, List.forIn_cons, hb', pure, bind]
    exact ih b'

private theorem poolInRowsAux_eq_forIn_range' (usedH kh sh pt oh th : Nat) (isNe : Bool) (n : Nat) :
    poolInRowsAux usedH kh sh pt oh th isNe n =
    Id.run (forIn (List.range' 0 n 1) (0 : Nat) (fun i b =>
      let v := poolTileRows usedH kh sh pt oh th isNe i
      pure (ForInStep.yield (if v > b then v else b)))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold poolInRowsAux
    rw [ih, List.range'_concat, forIn_id_append _ _ _ _ (fun _ _ => ⟨_, rfl⟩)]
    simp only [Id.run, List.forIn_cons, List.forIn_nil, pure, bind, Nat.zero_add, Nat.one_mul]
    split <;> omega

theorem poolInRows_eq_myVPoolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) :
    poolInRows usedH kh sh pt oh th isNe = myVPoolInRows usedH kh sh pt oh th isNe := by
  unfold poolInRows myVPoolInRows
  simp only [Id.run]
  cases h0 : (th == 0 || oh == 0) with
  | true => simp [pure]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hStepEq :
        forIn [:convCeilDiv oh th] (0 : Nat)
          (fun i r =>
            let o0 := i * th
            let o1 := min oh (o0 + th)
            if o1 > o0 then
              let lo := o0 * sh - pt
              let hi := min usedH ((o1 - 1) * sh + (if isNe then alignUp kh sh else max kh sh) - pt)
              let rows := hi - lo
              if rows > r then (pure (ForInStep.yield rows) : Id _) else pure (ForInStep.yield r)
            else pure (ForInStep.yield r)) =
        forIn (List.range' 0 (convCeilDiv oh th) 1) (0 : Nat)
          (fun i b =>
            let v := poolTileRows usedH kh sh pt oh th isNe i
            pure (ForInStep.yield (if v > b then v else b))) := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have hSz : [:convCeilDiv oh th].size = convCeilDiv oh th := by
        simp [Std.Legacy.Range.size]
      rw [hSz]
      congr 1; funext i b
      dsimp only [poolTileRows]
      by_cases hgt : min oh (i * th + th) > i * th
      · have hNotLe : ¬ (min oh (i * th + th) ≤ i * th) := by omega
        simp only [hgt, hNotLe, ↓reduceIte]
        cases isNe
        · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
        · simp only [↓reduceIte]; split <;> rfl
      · have hLe : min oh (i * th + th) ≤ i * th := by omega
        simp only [hgt, hLe, ↓reduceIte, show ¬(0 > b) by omega]
    change poolInRowsAux usedH kh sh pt oh th isNe (convCeilDiv oh th) =
      Id.run (forIn [:convCeilDiv oh th] (0 : Nat) _)
    rw [hStepEq]
    exact poolInRowsAux_eq_forIn_range' usedH kh sh pt oh th isNe (convCeilDiv oh th)

@[expose] def myVerifyPoolAxisGeom
    (fullExt k s padBefore usedExt outExt : Nat) (hasExactFull : Bool)
    (axisLabel prefixMsg : String) : Except String Unit := do
  if k == 0 then
    throw s!"{prefixMsg}: pool {axisLabel} kernel size must be >= 1"
  if s != 1 && s != 2 then
    throw s!"{prefixMsg}: pool {axisLabel} stride {s} must be 1 or 2"
  if padBefore >= k then
    throw s!"{prefixMsg}: pool {axisLabel} padBefore ({padBefore}) >= kernel ({k})"
  if usedExt == 0 || outExt == 0 then
    throw s!"{prefixMsg}: pool {axisLabel} used={usedExt}, out={outExt} must be >= 1"
  if hasExactFull then
    if usedExt > fullExt then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} exceeds input extent {fullExt}"
    if (outExt - 1) * s >= fullExt + padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} output extent {outExt} out of bounds for input {fullExt}, stride {s}, pad {padBefore}"
    let expUsed := min fullExt ((outExt - 1) * s + k - padBefore)
    if usedExt != expUsed then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} != expected {expUsed}"
  else
    if usedExt > (outExt - 1) * s + k - padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} exceeds window reach {(outExt - 1) * s + k - padBefore}"
    if (outExt - 1) * s >= usedExt + padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} output extent {outExt} out of bounds for used={usedExt}, stride={s}, pad={padBefore}"
  pure ()

theorem myVerifyPoolAxisGeom_le
    {fullExt k s padBefore usedExt outExt : Nat} {hasExactFull : Bool}
    {axisLabel prefixMsg : String}
    (h : myVerifyPoolAxisGeom fullExt k s padBefore usedExt outExt hasExactFull axisLabel prefixMsg = .ok ()) :
    hasExactFull = true → usedExt ≤ fullExt := by
  intro hEx
  subst hEx
  unfold myVerifyPoolAxisGeom at h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite_prop h
  have ⟨_, h⟩ := ex_throw_ite h
  simp only [↓reduceIte] at h
  have ⟨hNotGt, _⟩ := ex_throw_ite_prop h
  omega

theorem neCommonLayout_implies_neViewCommon {w : UInt32} {f : UInt32}
    (hF : decodeFieldChecked neCommonLayout w "F" = .ok f)
    (hWide : decodeFieldChecked neCommonLayout w "wide3x3" = .ok 0) :
    decodeFieldChecked neViewCommonLayout w "transposeOut" = .ok 0 ∧
    decodeFieldChecked neViewCommonLayout w "F" = .ok f := by
  have hValC : validateWordLayout neCommonLayout = .ok 0x083f77ff := rfl
  have hValV : validateWordLayout neViewCommonLayout = .ok 0x303f77ff := rfl
  unfold decodeFieldChecked at hF hWide ⊢
  obtain ⟨⟨⟩, hVC, hF⟩ := ex_bind_mf hF
  obtain ⟨⟨⟩, _, hWide⟩ := ex_bind_mf hWide
  unfold validateWordBits at hVC ⊢
  rw [hValC] at hVC
  rw [hValV]
  dsimp only [bind, Except.bind] at hVC ⊢
  have hUnused : ((w &&& ~~~(0x083f77ff : UInt32)) != 0) = false := by
    split at hVC
    · cases hVC
    · split at hVC
      · cases hVC
      · rename_i hU; simpa using hU
  have hNotC : (~~~(0x083f77ff : UInt32)) = 0xf7c08800 := by decide
  have hNotV : (~~~(0x303f77ff : UInt32)) = 0xcfc08800 := by decide
  rw [hNotC] at hUnused
  rw [hNotV]
  simp only [bne_eq_false_iff_eq] at hUnused
  have hBit27 : ((w >>> 27) &&& 1) = 0 := by
    have hff : findBitField? neCommonLayout.fields.toList "wide3x3" =
        some { name := "wide3x3", lo := 27, width := 1 } := by decide
    rw [hff] at hWide
    simpa [decodeField] using hWide
  have hUnusedV : (w &&& (0xcfc08800 : UInt32)) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (w &&& (0xcfc08800 : UInt32)).toNat = (0 : UInt32).toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hu := congrArg (fun x : UInt32 => x.toNat.testBit i) hUnused
    have h27 := congrArg (fun x : UInt32 => x.toNat.testBit 0) hBit27
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight] at hu h27 ⊢
    by_cases hlt : i < 32
    · by_cases h27eq : i = 27
      · subst h27eq
        have h1 : (1 : Nat).testBit 0 = true := by decide
        have h27z : (27 : Nat) % 32 = 27 := by decide
        rw [show (27 : UInt32).toNat = 27 from rfl, h27z, Nat.add_zero,
          show (1 : UInt32).toNat = 1 from rfl, show (0 : UInt32).toNat = 0 from rfl,
          h1, Bool.and_true, Nat.zero_testBit] at h27
        rw [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit, h27, Bool.false_and]
      · have hMaskImp : (0xcfc08800 : Nat).testBit i = true → (0xf7c08800 : Nat).testBit i = true := by
          have : ∀ (j : Fin 32), j.val ≠ 27 → (0xcfc08800 : Nat).testBit j.val = true →
              (0xf7c08800 : Nat).testBit j.val = true := by decide
          exact this ⟨i, hlt⟩ h27eq
        cases hm : (0xcfc08800 : Nat).testBit i
        · simp [show (0xcfc08800 : UInt32).toNat = 0xcfc08800 from rfl, show (0 : UInt32).toNat = 0 from rfl, hm]
        · have hm2 := hMaskImp hm
          rw [show (0xf7c08800 : UInt32).toNat = 0xf7c08800 from rfl, show (0 : UInt32).toNat = 0 from rfl,
            hm2, Bool.and_true, Nat.zero_testBit] at hu
          simp [show (0xcfc08800 : UInt32).toNat = 0xcfc08800 from rfl, show (0 : UInt32).toNat = 0 from rfl, hu]
    · have hGe : (0xcfc08800 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
        have h32 : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [show (0xcfc08800 : UInt32).toNat = 0xcfc08800 from rfl, show (0 : UInt32).toNat = 0 from rfl, hGe]
  have hBit28 : ((w >>> 28) &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((w >>> 28) &&& (1 : UInt32)).toNat = (0 : UInt32).toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hu28 := congrArg (fun x : UInt32 => x.toNat.testBit 28) hUnused
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight] at hu28 ⊢
    have hM28 : (0xf7c08800 : Nat).testBit 28 = true := by decide
    rw [show (0xf7c08800 : UInt32).toNat = 0xf7c08800 from rfl, show (0 : UInt32).toNat = 0 from rfl,
      hM28, Bool.and_true, Nat.zero_testBit] at hu28
    cases i with
    | zero =>
      have h28z : (28 : Nat) % 32 = 28 := by decide
      rw [show (28 : UInt32).toNat = 28 from rfl, h28z, Nat.add_zero, hu28, Bool.false_and,
        show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit]
    | succ k =>
      have h1z : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      rw [show (1 : UInt32).toNat = 1 from rfl, show (0 : UInt32).toNat = 0 from rfl, h1z, Bool.and_false, Nat.zero_testBit]
  have hFixV : ((w &&& neViewCommonLayout.fixedMask) != neViewCommonLayout.fixedValue) = false := by
    change ((w &&& 0) != 0) = false
    simp
  have hUnV : ((w &&& 0xcfc08800) != 0) = false := by simp [hUnusedV]
  have hffF1 : findBitField? neCommonLayout.fields.toList "F" =
      some { name := "F", lo := 19, width := 3 } := by decide
  have hffF2 : findBitField? neViewCommonLayout.fields.toList "F" =
      some { name := "F", lo := 19, width := 3 } := by decide
  have hffT : findBitField? neViewCommonLayout.fields.toList "transposeOut" =
      some { name := "transposeOut", lo := 28, width := 1 } := by decide
  rw [hffF1] at hF
  simp only [hFixV, hUnV, Bool.false_eq_true, ↓reduceIte, hffT, hffF2]
  exact ⟨by simpa [decodeField] using hBit28, hF⟩

private theorem decodeDmaMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w : Nat} {dir : SurfaceDirection} {label : String} {r : MemRegion}
    (hOk : decodeDmaMemPort info ws loAddr hiAddr dmaRowAddr dmaPlaneAddr dir c h w label = .ok r) :
    r.target ≠ .l2 ∧ DmaPortSpec ws dmaRowAddr dmaPlaneAddr c h w r.port ∧
    ∃ wLo wHi slot tgt,
      ws.find? (fun x => x.byteAddr == loAddr) = some wLo ∧
      ws.find? (fun x => x.byteAddr == hiAddr) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
      match tgt with
      | .surface s => r.target = (match dir with | .input => .inputSurf s.sect.addr s.span.toNat | .output => .outputSurf s.sect.addr s.span.toNat)
      | .scratch sc => r.target = .scratch sc.size.toNat
      | _ => False := by
  unfold decodeDmaMemPort at hOk
  cases hfLo : ws.find? (fun x => x.byteAddr == loAddr) with
  | none => simp [hfLo] at hOk
  | some wLo =>
    simp only [hfLo] at hOk
    cases hfHi : ws.find? (fun x => x.byteAddr == hiAddr) with
    | none => simp [hfHi] at hOk
    | some wHi =>
      simp only [hfHi] at hOk
      cases hSLo : wLo.barSlot with
      | none => simp [hSLo] at hOk
      | some slot =>
        simp only [hSLo] at hOk
        have ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
        have hSHi : wHi.barSlot = some slot := by simpa using hSHiNe
        cases hRw : ws.find? (fun x => x.byteAddr == dmaRowAddr) with
        | none =>
          simp only [hRw] at hOk
          split at hOk
          · rename_i hh1
            obtain ⟨row, hRowVal, hOk⟩ := ex_bind_mf hOk
            simp only [pure, Except.pure, Except.ok.injEq] at hRowVal; subst hRowVal
            cases hPl : ws.find? (fun x => x.byteAddr == dmaPlaneAddr) with
            | none =>
              simp only [hPl] at hOk
              split at hOk
              · rename_i hc1
                obtain ⟨plane, hPlVal, hOk⟩ := ex_bind_mf hOk
                simp only [pure, Except.pure, Except.ok.injEq] at hPlVal; subst hPlVal
                obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
                obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                cases tgt with
                | surface s =>
                  simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                  simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
                  exact ⟨(by cases dir <;> simp), ⟨rfl, by rw [hRw]; exact ⟨beq_iff_eq.mp hh1, rfl⟩, by rw [hPl]; exact ⟨beq_iff_eq.mp hc1, rfl⟩⟩,
                    wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, by cases dir <;> rfl⟩
                | scratch sc =>
                  simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                  simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
                  exact ⟨(fun hc => by cases hc), ⟨rfl, by rw [hRw]; exact ⟨beq_iff_eq.mp hh1, rfl⟩, by rw [hPl]; exact ⟨beq_iff_eq.mp hc1, rfl⟩⟩,
                    wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                | kernel _ => cases hOk
                | configZero => cases hOk
              · cases hOk
            | some wp =>
              simp only [hPl] at hOk
              obtain ⟨plane, hPlVal, hOk⟩ := ex_bind_mf hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hPlVal; subst hPlVal
              obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
              obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
              cases tgt with
              | surface s =>
                simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
                exact ⟨(by cases dir <;> simp), ⟨rfl, by rw [hRw]; exact ⟨beq_iff_eq.mp hh1, rfl⟩, by rw [hPl]⟩,
                  wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, by cases dir <;> rfl⟩
              | scratch sc =>
                simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
                exact ⟨(fun hc => by cases hc), ⟨rfl, by rw [hRw]; exact ⟨beq_iff_eq.mp hh1, rfl⟩, by rw [hPl]⟩,
                  wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
              | kernel _ => cases hOk
              | configZero => cases hOk
          · cases hOk
        | some wr =>
          simp only [hRw] at hOk
          obtain ⟨row, hRowVal, hOk⟩ := ex_bind_mf hOk
          simp only [pure, Except.pure, Except.ok.injEq] at hRowVal; subst hRowVal
          cases hPl : ws.find? (fun x => x.byteAddr == dmaPlaneAddr) with
          | none =>
            simp only [hPl] at hOk
            split at hOk
            · rename_i hc1
              obtain ⟨plane, hPlVal, hOk⟩ := ex_bind_mf hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hPlVal; subst hPlVal
              obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
              obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
              cases tgt with
              | surface s =>
                simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
                exact ⟨(by cases dir <;> simp), ⟨rfl, by rw [hRw], by rw [hPl]; exact ⟨beq_iff_eq.mp hc1, rfl⟩⟩,
                  wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, by cases dir <;> rfl⟩
              | scratch sc =>
                simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
                exact ⟨(fun hc => by cases hc), ⟨rfl, by rw [hRw], by rw [hPl]; exact ⟨beq_iff_eq.mp hc1, rfl⟩⟩,
                  wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
              | kernel _ => cases hOk
              | configZero => cases hOk
            · cases hOk
          | some wp =>
            simp only [hPl] at hOk
            obtain ⟨plane, hPlVal, hOk⟩ := ex_bind_mf hOk
            simp only [pure, Except.pure, Except.ok.injEq] at hPlVal; subst hPlVal
            obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
            obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
            cases tgt with
            | surface s =>
              simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
              exact ⟨(by cases dir <;> simp), ⟨rfl, by rw [hRw], by rw [hPl]⟩,
                wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, by cases dir <;> rfl⟩
            | scratch sc =>
              simp only at hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk; subst hOk
              exact ⟨(fun hc => by cases hc), ⟨rfl, by rw [hRw], by rw [hPl]⟩,
                wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
            | kernel _ => cases hOk
            | configZero => cases hOk

theorem decodeSrcMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgAddr : Nat} {cfgName : String}
    {l2BaseAddr l2ChanAddr l2RowAddr fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr : Nat}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeSrcMemPort info ws cfgAddr cfgName l2BaseAddr l2ChanAddr l2RowAddr
      fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == cfgAddr) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout cfgName) cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
          ws.find? (fun w => w.byteAddr == l2ChanAddr) = some wC ∧
          ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ DmaPortSpec ws dmaRowAddr dmaPlaneAddr c h w r.port ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
          ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => r.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeSrcMemPort at hOk
  obtain ⟨cfgVal, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2
    subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨cV, hC, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    simp only [pure, Except.pure, Except.ok.injEq] at hOk
    subst hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wC, hfC, rfl⟩ := reg_eq_find hC
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨rfl, rfl, wB, wC, wR, hfB, hfC, hfR, rfl, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      exact ⟨rfl, decodeDmaMemPort_extract hOk⟩
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

theorem decodeResMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
          ws.find? (fun w => w.byteAddr == regResChanStride) = some wC ∧
          ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ DmaPortSpec ws regResDmaRowStride regResDmaPlaneStride c h w r.port ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => r.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeResMemPort at hOk
  obtain ⟨cfgVal, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2
    subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨cV, hC, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    simp only [pure, Except.pure, Except.ok.injEq] at hOk
    subst hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wC, hfC, rfl⟩ := reg_eq_find hC
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨rfl, rfl, wB, wC, wR, hfB, hfC, hfR, rfl, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      exact ⟨rfl, decodeDmaMemPort_extract hOk⟩
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

private theorem checkStageRange_ok {lo size : Nat} {label : String} {r : L2Range}
    (h : checkStageRange lo size label = .ok r) : r = { lo := lo, hi := lo + size } := by
  unfold checkStageRange at h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_prop_err h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

theorem decodeSrcStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {src : MemRegion} {sh th l2BaseAddr l2RowAddr : Nat} {label : String} {r : L2Range}
    (hOk : decodeSrcStage ws isNeAct src sh th l2BaseAddr l2RowAddr label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
      ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + (if isNeAct then th else if sh > 1 then th else 1) * wR.value.toNat := by
  unfold decodeSrcStage at hOk
  cases ht : src.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
    cases hEq
    have hR0 := checkStageRange_ok hChk; subst hR0
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨(by intro hc; cases hc), wB, wR, hfB, hfR, rfl, rfl⟩

theorem decodeResStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {dst : MemRegion} {c w th : Nat} {label : String} {r : L2Range}
    (hOk : decodeResStage ws isNeAct dst c w th label = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg directU wB,
      ws.find? (fun w => w.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok directU ∧
      ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (directU = 1 →
        if isNeAct then
          ∃ wNC fU wNT fatU,
            ws.find? (fun w => w.byteAddr == regNeCommon) = some wNC ∧
            decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧
            ws.find? (fun w => w.byteAddr == regNeTile) = some wNT ∧
            decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
            r.hi = wB.value.toNat + ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512
        else
          ∃ wPT kU,
            ws.find? (fun w => w.byteAddr == regPeTile) = some wPT ∧
            decodeFieldChecked peTileLayout wPT.value "k" = .ok kU ∧
            let stripW := (1 : Nat) <<< kU.toNat
            let expDrow := 2 * min (alignUp w 8) (max stripW 32)
            r.hi = wB.value.toNat + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64) ∧
      (directU ≠ 1 →
        ∃ wR, ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.hi = wB.value.toNat + th * wR.value.toNat) := by
  unfold decodeResStage at hOk
  cases ht : dst.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨cfgV, hCfg, hOk⟩ := ex_bind_mf hOk
    obtain ⟨dirU, hDir, hOk⟩ := ex_bind_mf hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hD : (dirU == 1) with
    | true =>
      have hD1 : dirU = 1 := by simpa using hD
      simp only [hD, ↓reduceIte] at hOk
      cases isNeAct with
      | true =>
        simp only [↓reduceIte] at hOk
        obtain ⟨ncV, hNC, hOk⟩ := ex_bind_mf hOk
        obtain ⟨fU, hF, hOk⟩ := ex_bind_mf hOk
        obtain ⟨ntV, hNT, hOk⟩ := ex_bind_mf hOk
        obtain ⟨fatU, hFat, hOk⟩ := ex_bind_mf hOk
        obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
        cases hEq
        have hR0 := checkStageRange_ok hChk; subst hR0
        obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
        obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
        exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
          fun _ => ⟨wNC, fU, wNT, fatU, hfNC, hF, hfNT, hFat, rfl⟩, fun hNe => absurd hD1 hNe⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨ptV, hPT, hOk⟩ := ex_bind_mf hOk
        obtain ⟨kU, hK, hOk⟩ := ex_bind_mf hOk
        obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
        cases hEq
        have hR0 := checkStageRange_ok hChk; subst hR0
        obtain ⟨wPT, hfPT, rfl⟩ := reg_eq_find hPT
        exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
          fun _ => ⟨wPT, kU, hfPT, hK, rfl⟩, fun hNe => absurd hD1 hNe⟩
    | false =>
      have hDNe : dirU ≠ 1 := by simpa using hD
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
      cases hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun hEq1 => absurd hEq1 hDNe, fun _ => ⟨wR, hfR, rfl⟩⟩

theorem decodeNeConvSrcStage_some_extract {ws : Array DecodedWrite} {src : MemRegion}
    {kh kw hin sy sx pt hout th : Nat} {label : String} {r : L2Range}
    (hOk : decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun w => w.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + convInRows kh kw hin sy sx pt hout th * wR.value.toNat := by
  unfold decodeNeConvSrcStage at hOk
  cases ht : src.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
    cases hEq
    have hR0 := checkStageRange_ok hChk; subst hR0
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨(by intro hc; cases hc), wB, wR, hfB, hfR, rfl, rfl⟩

theorem decodeNeConvResStage_some_extract {ws : Array DecodedWrite} {dst : MemRegion}
    {f effOcg fat th : Nat} {label : String} {r : L2Range}
    (hOk : decodeNeConvResStage ws dst f effOcg fat th label = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg directU wB,
      ws.find? (fun w => w.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok directU ∧
      ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (directU = 1 → r.hi = wB.value.toNat + ((1 : Nat) <<< (f + effOcg + fat)) * 512) ∧
      (directU ≠ 1 → ∃ wR, ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
        r.hi = wB.value.toNat + th * wR.value.toNat) := by
  unfold decodeNeConvResStage at hOk
  cases ht : dst.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨cfgV, hCfg, hOk⟩ := ex_bind_mf hOk
    obtain ⟨dirU, hDir, hOk⟩ := ex_bind_mf hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hD : (dirU == 1) with
    | true =>
      have hD1 : dirU = 1 := by simpa using hD
      simp only [hD, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hOk
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
      cases hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun _ => rfl, fun hNe => absurd hD1 hNe⟩
    | false =>
      have hDNe : dirU ≠ 1 := by simpa using hD
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
      cases hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun hEq1 => absurd hEq1 hDNe, fun _ => ⟨wR, hfR, rfl⟩⟩

theorem decodePoolSrcStage_some_extract {ws : Array DecodedWrite} {isNe : Bool}
    {src : MemRegion} {hin kh sy pt hout th : Nat} {label : String} {r : L2Range}
    (hOk : decodePoolSrcStage ws isNe src hin kh sy pt hout th label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun w => w.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + poolInRows hin kh sy pt hout th isNe * wR.value.toNat := by
  unfold decodePoolSrcStage at hOk
  cases ht : src.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
    cases hEq
    have hR0 := checkStageRange_ok hChk; subst hR0
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨(by intro hc; cases hc), wB, wR, hfB, hfR, rfl, rfl⟩

theorem decodeDims_extract {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧
      h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      c = wCin.value.toNat ∧
      (∀ wb, ws.find? (fun x => x.byteAddr == regBatchN) = some wb → wb.value = 1) := by
  unfold decodeDims at hOk
  obtain ⟨wW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cV, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
      fun _ hEq => by cases hEq⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨hB1, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    have hVal1 : wb.value = 1 := by simpa using hB1
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
      fun wb' hEq => by cases hEq; exact hVal1⟩

theorem decodeTh_extract {ws : Array DecodedWrite} {h th : Nat}
    (hOk : decodeTh ws h = .ok th) :
    ∃ wTh thU,
      ws.find? (fun x => x.byteAddr == regTH) = some wTh ∧
      decodeFieldChecked (dim16Layout "TH") wTh.value "val" = .ok thU ∧
      th = thU.toNat := by
  unfold decodeTh at hOk
  obtain ⟨tV, hT, hOk1⟩ := ex_bind_mf hOk
  obtain ⟨thU, hTh, hOk2⟩ := ex_bind_mf hOk1
  obtain ⟨wTh, hfTh, rfl⟩ := reg_eq_find hT
  have hEq : th = thU.toNat := by
    cases hCond : (thU.toNat == 0 || decide (thU.toNat > h)) with
    | true => simp [hCond, bind, Except.bind] at hOk2
    | false =>
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hOk2
      exact hOk2.symm
  exact ⟨wTh, thU, hfTh, hTh, hEq⟩

theorem decodeNeConvDims_extract {ws : Array DecodedWrite}
    {cin hin win cout hout wout : Nat}
    (hOk : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    ∃ wWin winU wHin hinU wCin wWout woutU wHout houtU wCout,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ win = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ hin = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ cin = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regWout) = some wWout ∧
      decodeFieldChecked (dim16Layout "Wout") wWout.value "val" = .ok woutU ∧ wout = woutU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHout) = some wHout ∧
      decodeFieldChecked (dim16Layout "Hout") wHout.value "val" = .ok houtU ∧ hout = houtU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCout) = some wCout ∧ cout = wCout.value.toNat := by
  unfold decodeNeConvDims at hOk
  obtain ⟨vW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vC, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vWo, hWo, hOk⟩ := ex_bind_mf hOk
  obtain ⟨woutU, hWout, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vHo, hHo, hOk⟩ := ex_bind_mf hOk
  obtain ⟨houtU, hHout, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vCo, hCo, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wWout, hfWout, rfl⟩ := reg_eq_find hWo
  obtain ⟨wHout, hfHout, rfl⟩ := reg_eq_find hHo
  obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
      hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
      hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩

theorem decodeNeConvCfg_extract {ws : Array DecodedWrite}
    {hin win hout wout kh kw sy sx pt pl : Nat}
    (hOk : decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl)) :
    ∃ wCfg kwU khU sxU syU plU ptU,
      ws.find? (fun x => x.byteAddr == regConvCfg) = some wCfg ∧
      decodeFieldChecked convCfgLayout wCfg.value "kw" = .ok kwU ∧ kw = kwU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "kh" = .ok khU ∧ kh = khU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sx" = .ok sxU ∧ sx = sxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sy" = .ok syU ∧ sy = syU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pl" = .ok plU ∧ pl = plU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pt" = .ok ptU ∧ pt = ptU.toNat := by
  unfold decodeNeConvCfg at hOk
  obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨kwU, hKw, hOk⟩ := ex_bind_mf hOk
  obtain ⟨khU, hKh, hOk⟩ := ex_bind_mf hOk
  obtain ⟨sxU, hSx, hOk⟩ := ex_bind_mf hOk
  obtain ⟨syU, hSy, hOk⟩ := ex_bind_mf hOk
  obtain ⟨plU, hPl, hOk⟩ := ex_bind_mf hOk
  obtain ⟨ptU, hPt, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
  rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  exact ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hfCfg, hKw, rfl, hKh, rfl, hSx, rfl, hSy, rfl, hPl, rfl, hPt, rfl⟩

theorem decodePePoolDims_extract {ws : Array DecodedWrite}
    {cin hin win cout hout wout : Nat}
    (hOk : decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    ∃ wWin winU wHin hinU wCin wWout woutU wHout houtU wCout,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ win = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ hin = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ cin = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regWout) = some wWout ∧
      decodeFieldChecked (dim16Layout "Wout") wWout.value "val" = .ok woutU ∧ wout = woutU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHout) = some wHout ∧
      decodeFieldChecked (dim16Layout "Hout") wHout.value "val" = .ok houtU ∧ hout = houtU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCout) = some wCout ∧ cout = wCout.value.toNat := by
  unfold decodePePoolDims at hOk
  obtain ⟨vW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vC, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vWo, hWo, hOk⟩ := ex_bind_mf hOk
  obtain ⟨woutU, hWout, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vHo, hHo, hOk⟩ := ex_bind_mf hOk
  obtain ⟨houtU, hHout, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vCo, hCo, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wWout, hfWout, rfl⟩ := reg_eq_find hWo
  obtain ⟨wHout, hfHout, rfl⟩ := reg_eq_find hHo
  obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
      hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
      hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩

theorem decodePoolConvCfg_extract {ws : Array DecodedWrite}
    {maxKh maxKw : Nat} {label : String} {kh kw sy sx pt pl : Nat}
    (hOk : decodePoolConvCfg ws maxKh maxKw label = .ok (kh, kw, sy, sx, pt, pl)) :
    ∃ wCfg kwU khU sxU syU plU ptU,
      ws.find? (fun x => x.byteAddr == regConvCfg) = some wCfg ∧
      decodeFieldChecked convCfgLayout wCfg.value "kw" = .ok kwU ∧ kw = kwU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "kh" = .ok khU ∧ kh = khU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sx" = .ok sxU ∧ sx = sxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sy" = .ok syU ∧ sy = syU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pl" = .ok plU ∧ pl = plU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pt" = .ok ptU ∧ pt = ptU.toNat := by
  unfold decodePoolConvCfg at hOk
  obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨kwU, hKw, hOk⟩ := ex_bind_mf hOk
  obtain ⟨khU, hKh, hOk⟩ := ex_bind_mf hOk
  obtain ⟨sxU, hSx, hOk⟩ := ex_bind_mf hOk
  obtain ⟨syU, hSy, hOk⟩ := ex_bind_mf hOk
  obtain ⟨plU, hPl, hOk⟩ := ex_bind_mf hOk
  obtain ⟨ptU, hPt, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
  rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  exact ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hfCfg, hKw, rfl, hKh, rfl, hSx, rfl, hSy, rfl, hPl, rfl, hPt, rfl⟩

theorem decodeOneSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {f : UInt16 → UInt16} {op : DecodedTaskOp}
    (hOk : decodeOneSrcOp info ws known isNeAct f = .ok op) :
    ws.find? (fun w => !known.contains w.byteAddr) = none ∧
    ∃ c h w th src dst srcStage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c h w "source port" = .ok src ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage? ∧
      decodeResStage ws isNeAct dst c w th "result port" = .ok dstStage? ∧
      op = .oneSrc c h w src dst srcStage? dstStage? f := by
  unfold decodeOneSrcOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnNone : ws.find? (fun w => !known.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !known.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnNone
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨c, h, w⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  have hAfterS2 :
      (do
        let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
          regSrc1Base regSrc1ChanStride regSrc1RowStride
          regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
          c h w "source port"
        let dst ← decodeResMemPort info ws c h w "result port"
        checkSrcDstDisjoint src c h w dst c h w "one-source task"
        let srcStage? ← decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
        let dstStage? ← decodeResStage ws isNeAct dst c w th "result port"
        checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?)
        pure (DecodedTaskOp.oneSrc c h w src dst srcStage? dstStage? f)) = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  obtain ⟨src, hSrc, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨dst, hDst, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨⟨⟩, _, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨srcStage?, hSS, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨dstStage?, hDS, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hAfterS2
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, hPure.symm⟩

theorem decodeTwoSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeTwoSrcOp info ws = .ok op) :
    ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none ∧
    ∃ bop c h w th bcast c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      reg ws regPeBcast "peBcast" = .ok bcast ∧
      srcDims bcast "src1" c h w = .ok (c1, h1, w1) ∧
      srcDims bcast "src2" c h w = .ok (c2, h2, w2) ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c1 h1 w1 "source 1 port" = .ok src1 ∧
      decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
        regSrc2Base regSrc2ChanStride regSrc2RowStride
        regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
        c2 h2 w2 "source 2 port" = .ok src2 ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port" = .ok src1Stage? ∧
      decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port" = .ok src2Stage? ∧
      decodeResStage ws false dst c w th "result port" = .ok dstStage? ∧
      op = .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop := by
  unfold decodeTwoSrcOp at hOk
  extract_lets -underBinder +onlyGivenNames jpOp at hOk
  have hOpEx : ∃ bop, jpOp bop = .ok op := by
    cases hf : ws.find? (fun x => x.byteAddr == regPeOp) with
    | none => simp [hf, bind, Except.bind] at hOk
    | some w =>
      simp only [hf] at hOk
      cases hb : BinaryOp.ofWord? w.value with
      | none => simp [hb, unsupported, bind, Except.bind] at hOk
      | some bop =>
        simp only [hb] at hOk
        obtain ⟨b, hbEq, hOk⟩ := ex_bind_mf hOk
        cases hbEq; exact ⟨bop, hOk⟩
  obtain ⟨bop, hOk⟩ := hOpEx
  dsimp -zeta only [jpOp] at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !binaryRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨c, h, w⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  obtain ⟨bcast, hBcast, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨c1, h1, w1⟩, hD1, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨c2, h2, w2⟩, hD2, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src1, hSrc1, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src2, hSrc2, hOk⟩ := ex_bind_mf hOk
  obtain ⟨dst, hDst, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src1Stage?, hSS1, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src2Stage?, hSS2, hOk⟩ := ex_bind_mf hOk
  obtain ⟨dstStage?, hDS, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
    hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, hPure.symm⟩

theorem decodeNeConvOp_extract {hwx : ByteArray} {info : HwxInfo}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeConvOp hwx info totalTasks taskId ws = .ok op) :
    ws.find? (fun w => !neConvRegs.contains w.byteAddr) = none ∧
    ∃ cin hin win cout hout wout kh kw sy sx pt pl th neCom fU neTile ocgU fatU isDw kern src dst srcStage? dstStage?,
      decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl) ∧
      decodeTh ws hout = .ok th ∧
      reg ws regNeCommon "neCommon" = .ok neCom ∧
      decodeFieldChecked neCommonLayout neCom "F" = .ok fU ∧
      reg ws regNeTile "neTile" = .ok neTile ∧
      decodeFieldChecked neTileLayout neTile "ocg" = .ok ocgU ∧
      decodeFieldChecked neTileLayout neTile "fat" = .ok fatU ∧
      (isDw = true ↔ (ws.find? (fun w => w.byteAddr == regDwGroups)).isSome = true) ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port" = .ok src ∧
      decodeResMemPort info ws cout hout wout "result port" = .ok dst ∧
      decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port" = .ok srcStage? ∧
      decodeNeConvResStage ws dst fU.toNat (if isDw then 0 else ocgU.toNat) fatU.toNat th "result port" = .ok dstStage? ∧
      op = .neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? := by
  unfold decodeNeConvOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !neConvRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neConvRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨neCom, hNeCom, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  have ⟨_, hOk1⟩ := ex_ite_err hOk1
  obtain ⟨fU, hFU, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨neTile, hNeTile, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨ocgU, hOcgU, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨fatU, hFatU, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨wuU, _, hOk1⟩ := ex_bind_mf hOk1
  extract_lets -underBinder +onlyGivenNames wuV jpDw at hOk1
  have hDwEx : ∃ isDw, (isDw = true ↔ (ws.find? (fun w => w.byteAddr == regDwGroups)).isSome = true) ∧ jpDw isDw = .ok op := by
    cases hdw : ws.find? (fun w => w.byteAddr == regDwGroups) with
    | none =>
      simp only [hdw] at hOk1
      obtain ⟨b, hb, hOk1⟩ := ex_bind_mf hOk1
      cases hb
      exact ⟨false, by simp, hOk1⟩
    | some wDw =>
      simp only [hdw] at hOk1
      obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      obtain ⟨b, hb, hOk1⟩ := ex_bind_mf hOk1
      cases hb
      exact ⟨true, by simp, hOk1⟩
  obtain ⟨isDw, hDwIff, hOk1⟩ := hDwEx
  dsimp -zeta only [jpDw] at hOk1
  obtain ⟨kern, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨src, hSrc, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dst, hDst, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨srcStage?, hSS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dstStage?, hDS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, neCom, fU, neTile, ocgU, fatU,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU, hNeTile, hOcgU, hFatU,
    hDwIff, hSrc, hDst, hSS, hDS, hPure.symm⟩

theorem decodePePoolOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodePePoolOp info ws = .ok op) :
    ws.find? (fun w => !pePoolRegs.contains w.byteAddr) = none ∧
    ∃ cin hin win cout hout wout kh kw sy sx pt pl th kind src dst srcStage? dstStage?,
      decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodePoolConvCfg ws 5 5 "PE pool" = .ok (kh, kw, sy, sx, pt, pl) ∧
      decodeTh ws hout = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port" = .ok src ∧
      decodeResMemPort info ws cout hout wout "result port" = .ok dst ∧
      decodePoolSrcStage ws false src hin kh sy pt hout th "source port" = .ok srcStage? ∧
      decodeResStage ws false dst cout wout th "result port" = .ok dstStage? ∧
      op = .pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? := by
  unfold decodePePoolOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !pePoolRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !pePoolRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨kind, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨src, hSrc, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dst, hDst, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨srcStage?, hSS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dstStage?, hDS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, hPure.symm⟩

theorem decodeNePoolOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNePoolOp info ws = .ok op) :
    ws.find? (fun w => !nePoolRegs.contains w.byteAddr) = none ∧
    ∃ cin hin win cout hout wout kh kw sy sx pt pl th kind src dst srcStage? dstStage?,
      decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodePoolConvCfg ws 15 8 "NE pool" = .ok (kh, kw, sy, sx, pt, pl) ∧
      decodeTh ws hout = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port" = .ok src ∧
      decodeResMemPort info ws cout hout wout "result port" = .ok dst ∧
      decodePoolSrcStage ws true src hin kh sy pt hout th "source port" = .ok srcStage? ∧
      decodeResStage ws true dst cout wout th "result port" = .ok dstStage? ∧
      op = .nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? := by
  unfold decodeNePoolOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !nePoolRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !nePoolRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨kind, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨src, hSrc, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dst, hDst, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨srcStage?, hSS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dstStage?, hDS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, hPure.symm⟩

theorem decodePeReduceDims_extract {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat}
    (hOk : decodePeReduceDims ws = .ok (sN, sC, sH, sD, w)) :
    ∃ wWin winU wHin hinU wCin wDin dinU wBatchN batchNU,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ sH = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ sC = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regDin) = some wDin ∧
      decodeFieldChecked (dim16Layout "Din") wDin.value "val" = .ok dinU ∧ sD = dinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regBatchN) = some wBatchN ∧
      decodeFieldChecked (dim16Layout "BatchN") wBatchN.value "val" = .ok batchNU ∧ sN = batchNU.toNat := by
  unfold decodePeReduceDims at hOk
  obtain ⟨vW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vC, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vD, hD, hOk⟩ := ex_bind_mf hOk
  obtain ⟨dinU, hDin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vN, hN, hOk⟩ := ex_bind_mf hOk
  obtain ⟨batchNU, hBatchN, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
  rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wDin, hfDin, rfl⟩ := reg_eq_find hD
  obtain ⟨wBatchN, hfBatchN, rfl⟩ := reg_eq_find hN
  exact ⟨wWin, winU, wHin, hinU, wCin, wDin, dinU, wBatchN, batchNU,
    hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfDin, hDin, rfl, hfBatchN, hBatchN, rfl⟩

theorem decodePeRedSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat} {p : PeRedSrcPort}
    (hOk : decodePeRedSrcPort info ws sN sC sH sD w = .ok p) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        p.target = .l2 ∧ p.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧ p.base = wB.value.toNat ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regSrc1ChanStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sH > 1 → ∃ wH, ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wH ∧ p.hStride = wH.value.toNat) ∧
        (sH ≤ 1 → p.hStride = 0) ∧
        (sD > 1 → ∃ wD, ws.find? (fun x => x.byteAddr == regSrc1RowBytesA) = some wD ∧ p.dStride = wD.value.toNat) ∧
        (sD ≤ 1 → p.dStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regSrc1RowBytesB) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0)) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ p.target ≠ .l2 ∧ p.isL2 = false ∧
        (sH > 1 → ∃ wH, ws.find? (fun x => x.byteAddr == regSrc1DmaRowStride) = some wH ∧ p.hStride = wH.value.toNat) ∧
        (sH ≤ 1 → p.hStride = 0) ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sD > 1 → ∃ wD, ws.find? (fun x => x.byteAddr == regSrc1DmaDStride) = some wD ∧ p.dStride = wD.value.toNat) ∧
        (sD ≤ 1 → p.dStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0) ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          p.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => p.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => p.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodePeRedSrcPort at hOk
  obtain ⟨cfgVal, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have hAxis : ∀ {ext addr : Nat} {nm : String} {sv : Nat},
        (if ext > 1 then do
            let sv := (← reg ws addr nm).toNat
            if sv < 2 * alignUp w 8 || sv % 16 != 0 then
              .error s!"PE reduce source port: L2 {nm} ({sv}) must be >= {2 * alignUp w 8} and multiple of 16"
            else pure sv
          else
            if (ws.find? (·.byteAddr == addr)).isSome then
              .error s!"PE reduce source port: L2 axis with extent=1 must omit {nm} ({toHex addr})"
            else pure 0) = .ok sv →
        (ext > 1 → ∃ wx, ws.find? (fun x => x.byteAddr == addr) = some wx ∧ sv = wx.value.toNat) ∧
        (ext ≤ 1 → sv = 0) := by
      intro ext addr nm sv hA
      by_cases hgt : ext > 1
      · simp only [hgt, ↓reduceIte] at hA
        obtain ⟨v, hv, hA⟩ := ex_bind_mf hA
        obtain ⟨wx, hfw, rfl⟩ := reg_eq_find hv
        split at hA
        · cases hA
        · cases hA; exact ⟨fun _ => ⟨wx, hfw, rfl⟩, fun hle => by omega⟩
      · simp only [hgt, ↓reduceIte] at hA
        split at hA
        · cases hA
        · cases hA; exact ⟨fun h => absurd h hgt, fun _ => rfl⟩
    obtain ⟨cS, hCS, hOk⟩ := ex_bind_mf hOk
    obtain ⟨hS, hHS, hOk⟩ := ex_bind_mf hOk
    obtain ⟨dS, hDS, hOk⟩ := ex_bind_mf hOk
    obtain ⟨nS, hNS, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have hC := hAxis hCS; have hH := hAxis hHS; have hD := hAxis hDS; have hN := hAxis hNS
    exact ⟨rfl, rfl, wB, hfB, rfl, hC.1, hC.2, hH.1, hH.2, hD.1, hD.2, hN.1, hN.2⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hfLo : ws.find? (fun x => x.byteAddr == regSrc1BaseLo) with
      | none => simp [hfLo] at hOk
      | some wLo =>
        simp only [hfLo] at hOk
        cases hfHi : ws.find? (fun x => x.byteAddr == regSrc1BaseHi) with
        | none => simp [hfHi] at hOk
        | some wHi =>
          simp only [hfHi] at hOk
          cases hSLo : wLo.barSlot with
          | none => simp [hSLo] at hOk
          | some slot =>
            simp only [hSLo] at hOk
            have ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
            have hSHi : wHi.barSlot = some slot := by simpa using hSHiNe
            have ⟨_, hOk⟩ := ex_ite_err hOk
            have hAxis : ∀ {ext addr : Nat} {nm : String} {sv : Nat},
                (if ext > 1 then do
                    let sv := (← reg ws addr nm).toNat
                    if sv < alignUp (2 * w) 64 || sv % 64 != 0 then
                      .error s!"PE reduce source port: DMA {nm} ({sv}) must be >= {alignUp (2 * w) 64} and 64-byte aligned"
                    else pure sv
                  else
                    if (ws.find? (·.byteAddr == addr)).isSome then
                      .error s!"PE reduce source port: DMA axis with extent=1 must omit {nm} ({toHex addr})"
                    else pure 0) = .ok sv →
                (ext > 1 → ∃ wx, ws.find? (fun x => x.byteAddr == addr) = some wx ∧ sv = wx.value.toNat) ∧
                (ext ≤ 1 → sv = 0) := by
              intro ext addr nm sv hA
              by_cases hgt : ext > 1
              · simp only [hgt, ↓reduceIte] at hA
                obtain ⟨v, hv, hA⟩ := ex_bind_mf hA
                obtain ⟨wx, hfw, rfl⟩ := reg_eq_find hv
                split at hA
                · cases hA
                · cases hA; exact ⟨fun _ => ⟨wx, hfw, rfl⟩, fun hle => by omega⟩
              · simp only [hgt, ↓reduceIte] at hA
                split at hA
                · cases hA
                · cases hA; exact ⟨fun h => absurd h hgt, fun _ => rfl⟩
            obtain ⟨hS, hHS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨cS, hCS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨dS, hDS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨nS, hNS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
            have hH := hAxis hHS; have hC := hAxis hCS; have hD := hAxis hDS; have hN := hAxis hNS
            cases tgt with
            | surface s =>
              have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
              exact ⟨rfl, (fun hc => by cases hc), rfl, hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2,
                wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
            | scratch sc =>
              have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
              exact ⟨rfl, (fun hc => by cases hc), rfl, hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2,
                wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
            | kernel _ => cases hOk
            | configZero => cases hOk
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

theorem decodePeRedDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        p.target = .l2 ∧ p.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧ p.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ p.target ≠ .l2 ∧ p.isL2 = false ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regResDmaNStride) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0) ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          p.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => p.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => p.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨cfgVal, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    by_cases hCgt : sC > 1 <;> simp only [hCgt, ↓reduceIte] at hOk
    · obtain ⟨vC, _, hOk⟩ := ex_bind_mf hOk
      cases hCc : (vC.toNat != 16)
      · simp only [hCc, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
        by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
        · obtain ⟨vN, _, hOk⟩ := ex_bind_mf hOk
          cases hNc : (vN.toNat != sC * 16)
          · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk; exact ⟨rfl, rfl, wB, hfB, rfl⟩
          · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
        · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResRowBytesB)).isSome
          · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk; exact ⟨rfl, rfl, wB, hfB, rfl⟩
          · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
      · simp only [hCc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
    · cases hCf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResChanStride)).isSome
      · simp only [hCf, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
        by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
        · obtain ⟨vN, _, hOk⟩ := ex_bind_mf hOk
          cases hNc : (vN.toNat != sC * 16)
          · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk; exact ⟨rfl, rfl, wB, hfB, rfl⟩
          · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
        · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResRowBytesB)).isSome
          · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk; exact ⟨rfl, rfl, wB, hfB, rfl⟩
          · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
      · simp only [hCf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hfLo : ws.find? (fun x => x.byteAddr == regResBaseLo) with
      | none => simp [hfLo] at hOk
      | some wLo =>
        simp only [hfLo] at hOk
        cases hfHi : ws.find? (fun x => x.byteAddr == regResBaseHi) with
        | none => simp [hfHi] at hOk
        | some wHi =>
          simp only [hfHi] at hOk
          cases hSLo : wLo.barSlot with
          | none => simp [hSLo] at hOk
          | some slot =>
            simp only [hSLo] at hOk
            have ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
            have hSHi : wHi.barSlot = some slot := by simpa using hSHiNe
            have ⟨_, hOk⟩ := ex_ite_err hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            by_cases hCgt : sC > 1 <;> simp only [hCgt, ↓reduceIte] at hOk
            · obtain ⟨vC, hvC, hOk⟩ := ex_bind_mf hOk
              obtain ⟨wC, hfwC, rfl⟩ := reg_eq_find hvC
              cases hCc : (wC.value.toNat < 64 || wC.value.toNat % 64 != 0)
              · simp only [hCc, Bool.false_eq_true, ↓reduceIte] at hOk
                obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
                have hC1 : sC > 1 → ∃ wC', ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) = some wC' ∧ wC.value.toNat = wC'.value.toNat := fun _ => ⟨wC, hfwC, rfl⟩
                have hC0 : sC ≤ 1 → wC.value.toNat = 0 := fun h => by omega
                by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
                · obtain ⟨vN, hvN, hOk⟩ := ex_bind_mf hOk
                  obtain ⟨wN, hfwN, rfl⟩ := reg_eq_find hvN
                  cases hNc : (wN.value.toNat < 64 || wN.value.toNat % 64 != 0)
                  · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun _ => ⟨wN, hfwN, rfl⟩), (fun h => by omega),
                        wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun _ => ⟨wN, hfwN, rfl⟩), (fun h => by omega),
                        wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
                · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResDmaNStride)).isSome
                  · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun h => absurd h hNgt), (fun _ => rfl),
                        wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun h => absurd h hNgt), (fun _ => rfl),
                        wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
              · simp only [hCc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
            · cases hCf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResDmaPlaneStride)).isSome
              · simp only [hCf, Bool.false_eq_true, ↓reduceIte] at hOk
                obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
                have hC1 : sC > 1 → ∃ wC', ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) = some wC' ∧ (0 : Nat) = wC'.value.toNat := fun h => absurd h hCgt
                have hC0 : sC ≤ 1 → (0 : Nat) = 0 := fun _ => rfl
                by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
                · obtain ⟨vN, hvN, hOk⟩ := ex_bind_mf hOk
                  obtain ⟨wN, hfwN, rfl⟩ := reg_eq_find hvN
                  cases hNc : (wN.value.toNat < 64 || wN.value.toNat % 64 != 0)
                  · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun _ => ⟨wN, hfwN, rfl⟩), (fun h => by omega),
                        wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun _ => ⟨wN, hfwN, rfl⟩), (fun h => by omega),
                        wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
                · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResDmaNStride)).isSome
                  · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun h => absurd h hNgt), (fun _ => rfl),
                        wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨rfl, (fun hc => by cases hc), rfl, hC1, hC0, (fun h => absurd h hNgt), (fun _ => rfl),
                        wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
              · simp only [hCf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

theorem decodePeReduceOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodePeReduceOp info ws = .ok op) :
    ws.find? (fun w => !peReduceRegs.contains w.byteAddr) = none ∧
    ∃ sN sC sH sD w th kind src dst srcStage? dstStage?,
      decodePeReduceDims ws = .ok (sN, sC, sH, sD, w) ∧
      decodeTh ws sH = .ok th ∧
      decodePeRedSrcPort info ws sN sC sH sD w = .ok src ∧
      decodePeRedDstPort info ws sN sC = .ok dst ∧
      (src.target = .l2 → srcStage? = none) ∧
      (∀ r, srcStage? = some r →
        src.target ≠ .l2 ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          r.lo = wB.value.toNat ∧
          r.hi = wB.value.toNat + alignUp (th * wR.value.toNat) 64) ∧
      (dst.target = .l2 → dstStage? = none) ∧
      (∀ r, dstStage? = some r →
        dst.target ≠ .l2 ∧
        ∃ wB,
          ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          r.lo = wB.value.toNat ∧
          r.hi = wB.value.toNat + 2048) ∧
      op = .peReduce sN sC sH sD w kind src dst srcStage? dstStage? := by
  unfold decodePeReduceOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !peReduceRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !peReduceRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨sN, sC, sH, sD, w⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  obtain ⟨peK, _, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨kind, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨src, hSrc, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dst, hDst, hOk1⟩ := ex_bind_mf hOk1
  extract_lets -underBinder +onlyGivenNames jpDisj at hOk1
  have hOk2 : jpDisj () = .ok op := by
    split at hOk1
    · exact (ex_ite_err hOk1).2
    · exact hOk1
  dsimp -zeta only [jpDisj] at hOk2
  obtain ⟨srcStage?, hSS, hOk2⟩ := ex_bind_mf hOk2
  have hSSProps :
      (src.target = .l2 → srcStage? = none) ∧
      (∀ r : L2Range, srcStage? = some r → src.target ≠ .l2 ∧
        ∃ wB wR, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          r.lo = wB.value.toNat ∧ r.hi = wB.value.toNat + alignUp (th * wR.value.toNat) 64) := by
    unfold decodePeRedSrcStage at hSS
    cases ht : src.target with
    | l2 =>
      rw [ht] at hSS
      simp only [pure, Except.pure, Except.ok.injEq] at hSS
      subst hSS
      exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      rw [ht] at hSS; dsimp only at hSS
      obtain ⟨bV, hB, hSS⟩ := ex_bind_mf hSS
      obtain ⟨_, _, hSS⟩ := ex_bind_mf hSS
      obtain ⟨rV, hR, hSS⟩ := ex_bind_mf hSS
      obtain ⟨_, _, hSS⟩ := ex_bind_mf hSS
      obtain ⟨_, _, hSS⟩ := ex_bind_mf hSS
      have ⟨_, hSS⟩ := ex_ite_err hSS
      have ⟨hRowNe, hSS⟩ := ex_ite_err hSS
      have ⟨_, hSS⟩ := ex_ite_err hSS
      have ⟨_, hSS⟩ := ex_ite_err hSS
      have hRowEq : rV.toNat = sC * sD * (2 * min (alignUp w 8) (max ((1 : Nat) <<< peK) 32)) :=
        bne_eq_false_iff_eq.mp hRowNe
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hSS
      subst hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨(fun hc => by cases hc), (fun r hr => by
        cases hr
        refine ⟨(fun hc => by cases hc), wB, wR, hfB, hfR, rfl, ?_⟩
        rw [← hRowEq])⟩
  obtain ⟨hSSL2, hSSSome⟩ := hSSProps
  extract_lets -underBinder +onlyGivenNames jpDS at hOk2
  have hDSEx : ∃ dstStage?,
      (dst.target = .l2 → dstStage? = none) ∧
      (∀ r : L2Range, dstStage? = some r → dst.target ≠ .l2 ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          r.lo = wB.value.toNat ∧ r.hi = wB.value.toNat + 2048) ∧
      jpDS dstStage? = .ok op := by
    cases ht : dst.target with
    | l2 =>
      rw [ht] at hOk2; dsimp only at hOk2
      obtain ⟨ds, hEq, hOk2⟩ := ex_bind_mf hOk2; cases hEq
      exact ⟨none, (fun _ => rfl), (fun _ hc => by cases hc), hOk2⟩
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      rw [ht] at hOk2; dsimp only at hOk2
      obtain ⟨bV, hB, hOk2⟩ := ex_bind_mf hOk2; try dsimp only at hOk2
      obtain ⟨ds, hMap, hOk2⟩ := ex_bind_mf hOk2
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hMap; subst hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
      exact ⟨some ⟨wB.value.toNat, wB.value.toNat + 2048⟩,
        (fun hc => by cases hc),
        (fun r hr => by
          cases hr
          exact ⟨(fun hc => by cases hc), wB, hfB, rfl, rfl⟩),
        hOk2⟩
  obtain ⟨dstStage?, hDSL2, hDSSome, hOk2⟩ := hDSEx
  dsimp -zeta only [jpDS] at hOk2
  try dsimp only at hOk2
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk2
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, sN, sC, sH, sD, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSSL2, hSSSome, hDSL2, hDSSome, hPure.symm⟩

theorem decodeNeChannelReduceDims_extract {ws : Array DecodedWrite}
    {cin h w : Nat}
    (hOk : decodeNeChannelReduceDims ws = .ok (cin, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ cin = wCin.value.toNat := by
  unfold decodeNeChannelReduceDims at hOk
  obtain ⟨vW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vC, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩

theorem decodeNeChannelReduceOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeChannelReduceOp info ws = .ok op) :
    ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) = none ∧
    ∃ cin h w th kind src dst srcStage? dstStage?,
      decodeNeChannelReduceDims ws = .ok (cin, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin h w "source port" = .ok src ∧
      decodeResMemPort info ws 1 h w "result port" = .ok dst ∧
      decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage? ∧
      decodeResStage ws true dst 1 w th "result port" = .ok dstStage? ∧
      op = .neChannelReduce cin h w kind src dst srcStage? dstStage? := by
  unfold decodeNeChannelReduceOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨cin, h, w⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨kind, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨src, hSrc, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dst, hDst, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨srcStage?, hSS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dstStage?, hDS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, cin, h, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSS, hDS, hPure.symm⟩

-- ============================================================================
-- 5. Per-Task Footprint Containment (`decodeTaskOp_footprint_sound`)
-- ============================================================================

theorem mem_toList_push_right {α : Type} (arr : Array α) (x : α) :
    x ∈ (arr.push x).toList := by
  simp [Array.toList_push]

theorem mem_toList_push_left {α : Type} {arr : Array α} {x y : α}
    (h : x ∈ arr.toList) : x ∈ (arr.push y).toList := by
  simp [Array.toList_push, h]

private theorem ex_ite_throw_skip {α : Type} {c : Bool} {a : Except String Unit} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (a >>= k) else k ()) = .ok r) :
    k () = .ok r := by
  cases c with
  | false => exact h
  | true =>
    obtain ⟨⟨⟩, _, h⟩ := ex_bind_mf h
    exact h

private theorem ex_opt_some_skip {α β : Type} {o : Option β} {f : β → Except String Unit}
    {k : Unit → Except String α} {r : α}
    (h : ((match o with | some x => f x | none => pure ()) >>= k) = .ok r) :
    k () = .ok r := by
  cases o with
  | none => exact h
  | some x =>
    obtain ⟨⟨⟩, _, h⟩ := ex_bind_mf h
    exact h

private theorem ex_opt_some_skip_direct {α β : Type} {o : Option β} {f : β → Except String Unit}
    {k : Unit → Except String α} {r : α}
    (h : (match o with | some x => f x >>= k | none => k ()) = .ok r) :
    k () = .ok r := by
  cases o with
  | none => exact h
  | some x =>
    obtain ⟨⟨⟩, _, h⟩ := ex_bind_mf h
    exact h

private theorem ex_letFun_apply {α β : Type} {v : α} {f : α → Except String β} {r : β}
    {Q : α → Prop}
    (h : (have x := v; f x) = .ok r)
    (hStep : ∀ (jp : α), f jp = .ok r → Q jp) : Q v :=
  hStep v h

private theorem ex_letFun_unit_skip {α : Type} {v : Unit → Except String α}
    {f : (Unit → Except String α) → Except String α} {r : α}
    (h : (have jp := v; f jp) = .ok r)
    (hStep : ∀ (jp : Unit → Except String α), f jp = .ok r → jp () = .ok r) :
    v () = .ok r :=
  hStep v h

theorem ex_ite_infer_cond {α : Type} {c b : Bool} {t e : Except String α} {r : α}
    (h : (if c = true then t else e) = .ok r)
    (hc : c = b) :
    c = b ∧ (if b = true then t else e) = .ok r :=
  ⟨hc, by rw [← hc]; exact h⟩

private theorem ex_letFun_ite_infer_cond {α β : Type} {c b : Bool} {v : α}
    {t e : α → Except String β} {r : β}
    (h : (have jp := v; if c = true then t jp else e jp) = .ok r)
    (hc : c = b) :
    c = b ∧ (have jp := v; if b = true then t jp else e jp) = .ok r :=
  ⟨hc, by rw [← hc]; exact h⟩

private theorem dram_covered_surface {info : HwxInfo} {fp : VerifiedTaskFootprint}
    {t : Nat} {m : MicroOp} {isW : Bool} {p : DramAccessPort} {s : ValidatedSurface}
    {slot : UInt8} {off ext lo hi : Nat} {cov : WriteCoverage} {tgt : MemTarget}
    (hMem : { resource := BarResource.surface (myFindSurfaceIndex info s) s.shortName
              lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov } ∈ fp.dramAccesses.toList)
    (hOp : m = dramAccessOp t { resource := BarResource.surface (myFindSurfaceIndex info s) s.shortName
                                lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov })
    (hRes : resolveBarTarget info slot = .ok (.surface s))
    (hTgt : tgt = .inputSurf s.sect.addr s.span.toNat ∨ tgt = .outputSurf s.sect.addr s.span.toNat)
    (hLo : off ≤ lo) (hHi : hi ≤ off + ext) :
    DramCovered info (mySurfRes info) fp t m isW tgt lo hi := by
  refine ⟨_, hMem, hOp, ?_, rfl, hLo, hHi⟩
  have hf := resolveBarTarget_surface_find hRes
  rcases hTgt with rfl | rfl <;> exact ⟨s, hf, rfl⟩

private theorem dram_covered_scratch {info : HwxInfo} {fp : VerifiedTaskFootprint}
    {t : Nat} {m : MicroOp} {isW : Bool} {p : DramAccessPort} {sz : Nat}
    {off ext lo hi : Nat} {cov : WriteCoverage}
    (hMem : { resource := BarResource.scratch
              lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov } ∈ fp.dramAccesses.toList)
    (hOp : m = dramAccessOp t { resource := BarResource.scratch
                                lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov })
    (hLo : off ≤ lo) (hHi : hi ≤ off + ext) :
    DramCovered info (mySurfRes info) fp t m isW (.scratch sz) lo hi := by
  exact ⟨_, hMem, hOp, rfl, rfl, hLo, hHi⟩

private theorem l2_covered_of_mem {fp : VerifiedTaskFootprint} {m : MicroOp} {isW : Bool}
    {role : L2AccessRole} {lo0 hi0 lo hi : Nat}
    (hMem : { lo := lo0, hi := hi0, isWrite := isW, role := role } ∈ fp.l2Accesses.toList)
    (hTouch : l2OpTouches m { lo := lo0, hi := hi0, isWrite := isW, role := role })
    (hLo : lo0 ≤ lo) (hHi : hi ≤ hi0) :
    L2Covered fp m isW lo hi := by
  refine ⟨_, hMem, hTouch, ?_, hLo, hHi⟩
  cases isW <;> simp

-- ============================================================================
-- 6. NE View & NE MatMul Extraction Helpers
-- ============================================================================

private theorem ex_ite_prop_err_vc {α : Type} {P : Prop} [Decidable P] {e : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then Except.error e >>= k else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r := by
  by_cases hP : P
  · simp [hP, bind, Except.bind] at h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

private theorem ex_ite_err_else_vc {α β : Type} {c : Bool} {msg : String} {e : Except String α}
    {k : α → Except String β} {r : β}
    (h : (if c = true then (Except.error msg >>= k) else (e >>= k)) = .ok r) :
    c = false ∧ (e >>= k) = .ok r := by
  cases c with
  | true => simp [bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

private theorem ex_ite_prop_err_else_vc {α β : Type} {P : Prop} [Decidable P] {msg : String}
    {e : Except String α} {k : α → Except String β} {r : β}
    (h : (if P then (Except.error msg >>= k) else (e >>= k)) = .ok r) :
    ¬ P ∧ (e >>= k) = .ok r := by
  by_cases hP : P
  · simp [hP, bind, Except.bind] at h
  · exact ⟨hP, by simpa [hP] using h⟩

private theorem checkStageRange_lo_hi {lo sz : Nat} {lbl : String} {r : L2Range}
    (hOk : checkStageRange lo sz lbl = .ok r) : r.lo = lo ∧ r.hi = r.lo + sz := by
  unfold checkStageRange at hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
  cases hOk; exact ⟨rfl, rfl⟩

private theorem forIn_list_push_ok {α : Type} (f : Nat → α) :
    ∀ (l : List Nat) (d0 d1 : Array α),
      (forIn l d0 fun bIdx acc =>
        (pure (ForInStep.yield (acc.push (f bIdx))) : Except String (ForInStep (Array α)))) = .ok d1 →
      (∀ x ∈ d0.toList, x ∈ d1.toList) ∧ (∀ j ∈ l, f j ∈ d1.toList)
  | [], d0, d1, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ hx => hx, fun _ hj => by cases hj⟩
  | i :: rest, d0, d1, h => by
    simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind] at h
    obtain ⟨hOld, hNew⟩ := forIn_list_push_ok f rest (d0.push (f i)) d1 h
    refine ⟨fun x hx => hOld x (mem_toList_push_left hx), fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hOld (f j) (mem_toList_push_right d0 (f j))
    · exact hNew j hj'

theorem forIn_range_push_ok {α : Type} {b : Nat} {d0 d1 : Array α} {f : Nat → α}
    (h : (forIn ([:b] : Std.Legacy.Range) d0 fun bIdx acc =>
      (pure (ForInStep.yield (acc.push (f bIdx))) : Except String (ForInStep (Array α)))) = .ok d1) :
    (∀ x ∈ d0.toList, x ∈ d1.toList) ∧ (∀ bIdx < b, f bIdx ∈ d1.toList) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨hOld, hNew⟩ := forIn_list_push_ok f _ d0 d1 h
  refine ⟨hOld, fun bIdx hlt => hNew bIdx ?_⟩
  rw [List.mem_range']
  refine ⟨bIdx, ?_, by simp⟩
  have hSz : ([:b] : Std.Legacy.Range).size = b := by
    simp [Std.Legacy.Range.size]
  omega

theorem decodeNeViewDims_extract {ws : Array DecodedWrite} {batchN c h w : Nat}
    (hOk : decodeNeViewDims ws = .ok (batchN, c, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧
      h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      c = wCin.value.toNat ∧
      (∀ wd, ws.find? (fun x => x.byteAddr == regDin) = some wd →
        ∃ u, decodeFieldChecked (dim16Layout "Din") wd.value "val" = .ok u ∧ u.toNat = 1) ∧
      (∀ wd, ws.find? (fun x => x.byteAddr == regDout) = some wd →
        ∃ u, decodeFieldChecked (dim16Layout "Dout") wd.value "val" = .ok u ∧ u.toNat = 1) ∧
      (ws.find? (fun x => x.byteAddr == regBatchN) = none → batchN = 1) ∧
      (∀ wn, ws.find? (fun x => x.byteAddr == regBatchN) = some wn →
        ∃ bnU, decodeFieldChecked (dim16Layout "BatchN") wn.value "val" = .ok bnU ∧ batchN = bnU.toNat) := by
  unfold decodeNeViewDims at hOk
  obtain ⟨vW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vC, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨woutU, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨houtU, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vCout, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  have hTail : ∀ (dIn dOut bn : Nat),
      ((do
        if dIn != 1 || dOut != 1 then
          unsupported s!"NE view D > 1 (Din={dIn}, Dout={dOut})"
        if winU.toNat == 0 || hinU.toNat == 0 || wCin.value.toNat == 0 || bn == 0 then
          .error s!"NE view: invalid dims (N={bn}, C={wCin.value.toNat}, H={hinU.toNat}, W={winU.toNat})"
        if woutU.toNat != winU.toNat || houtU.toNat != hinU.toNat || vCout.toNat != wCin.value.toNat then
          .error s!"NE view: output dims ({vCout.toNat}x{houtU.toNat}x{woutU.toNat}) != input dims ({wCin.value.toNat}x{hinU.toNat}x{winU.toNat})"
        pure (bn, wCin.value.toNat, hinU.toNat, winU.toNat)) : Except String (Nat × Nat × Nat × Nat)) =
        .ok (batchN, c, h, w) →
      dIn = 1 ∧ dOut = 1 ∧ batchN = bn ∧ c = wCin.value.toNat ∧ h = hinU.toNat ∧ w = winU.toNat := by
    intro dIn dOut bn hRest
    have ⟨hD1, hRest⟩ := ex_ite_err hRest
    have ⟨_, hRest⟩ := ex_ite_err hRest
    have ⟨_, hRest⟩ := ex_ite_err hRest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRest
    rcases hRest with ⟨rfl, rfl, rfl, rfl⟩
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hD1
    exact ⟨hD1.1, hD1.2, rfl, rfl, rfl, rfl⟩
  cases hfd1 : ws.find? (fun x => x.byteAddr == regDin) <;>
    (rw [hfd1] at hOk; dsimp only at hOk)
  · obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
    cases hfd2 : ws.find? (fun x => x.byteAddr == regDout) <;> (rw [hfd2] at hOk; dsimp only at hOk)
    · obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
      cases hfn : ws.find? (fun x => x.byteAddr == regBatchN) <;> (rw [hfn] at hOk; dsimp only at hOk)
      · obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := hTail 1 1 1 hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf), (fun _ hf => by cases hf), (fun _ => rfl), (fun _ hf => by cases hf)⟩
      · obtain ⟨u3, hu3, hOk⟩ := ex_bind_mf hOk; obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨_, _, rfl, rfl, rfl, rfl⟩ := hTail 1 1 u3.toNat hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf), (fun _ hf => by cases hf), (fun hf => by cases hf),
          (fun _ hf => by cases hf; exact ⟨u3, hu3, rfl⟩)⟩
    · obtain ⟨u2, hu2, hOk⟩ := ex_bind_mf hOk; obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
      cases hfn : ws.find? (fun x => x.byteAddr == regBatchN) <;> (rw [hfn] at hOk; dsimp only at hOk)
      · obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨_, hd2, rfl, rfl, rfl, rfl⟩ := hTail 1 u2.toNat 1 hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf), (fun _ hf => by cases hf; exact ⟨u2, hu2, hd2⟩),
          (fun _ => rfl), (fun _ hf => by cases hf)⟩
      · obtain ⟨u3, hu3, hOk⟩ := ex_bind_mf hOk; obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨_, hd2, rfl, rfl, rfl, rfl⟩ := hTail 1 u2.toNat u3.toNat hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf), (fun _ hf => by cases hf; exact ⟨u2, hu2, hd2⟩),
          (fun hf => by cases hf), (fun _ hf => by cases hf; exact ⟨u3, hu3, rfl⟩)⟩
  · obtain ⟨u1, hu1, hOk⟩ := ex_bind_mf hOk; obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
    cases hfd2 : ws.find? (fun x => x.byteAddr == regDout) <;> (rw [hfd2] at hOk; dsimp only at hOk)
    · obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
      cases hfn : ws.find? (fun x => x.byteAddr == regBatchN) <;> (rw [hfn] at hOk; dsimp only at hOk)
      · obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨hd1, _, rfl, rfl, rfl, rfl⟩ := hTail u1.toNat 1 1 hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf; exact ⟨u1, hu1, hd1⟩), (fun _ hf => by cases hf),
          (fun _ => rfl), (fun _ hf => by cases hf)⟩
      · obtain ⟨u3, hu3, hOk⟩ := ex_bind_mf hOk; obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨hd1, _, rfl, rfl, rfl, rfl⟩ := hTail u1.toNat 1 u3.toNat hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf; exact ⟨u1, hu1, hd1⟩), (fun _ hf => by cases hf),
          (fun hf => by cases hf), (fun _ hf => by cases hf; exact ⟨u3, hu3, rfl⟩)⟩
    · obtain ⟨u2, hu2, hOk⟩ := ex_bind_mf hOk; obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
      cases hfn : ws.find? (fun x => x.byteAddr == regBatchN) <;> (rw [hfn] at hOk; dsimp only at hOk)
      · obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨hd1, hd2, rfl, rfl, rfl, rfl⟩ := hTail u1.toNat u2.toNat 1 hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf; exact ⟨u1, hu1, hd1⟩),
          (fun _ hf => by cases hf; exact ⟨u2, hu2, hd2⟩),
          (fun _ => rfl), (fun _ hf => by cases hf)⟩
      · obtain ⟨u3, hu3, hOk⟩ := ex_bind_mf hOk; obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
        obtain ⟨hd1, hd2, rfl, rfl, rfl, rfl⟩ := hTail u1.toNat u2.toNat u3.toNat hOk
        exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
          (fun _ hf => by cases hf; exact ⟨u1, hu1, hd1⟩),
          (fun _ hf => by cases hf; exact ⟨u2, hu2, hd2⟩),
          (fun hf => by cases hf), (fun _ hf => by cases hf; exact ⟨u3, hu3, rfl⟩)⟩

theorem decodeNeViewCtrl_extract {target : Target} {ws : Array DecodedWrite} {c w : Nat}
    {ctrl : NeViewCtrl} (hOk : decodeNeViewCtrl target ws c w = .ok ctrl) :
    ∃ wNC wNT fU tOutU ocgU fatU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neViewCommonLayout wNC.value "F" = .ok fU ∧
      ctrl.f = fU.toNat ∧
      decodeFieldChecked neViewCommonLayout wNC.value "transposeOut" = .ok tOutU ∧
      ctrl.transposeCW = (tOutU.toNat == 1) ∧
      ws.find? (fun x => x.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "ocg" = .ok ocgU ∧
      ctrl.ocg = ocgU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
      ctrl.fat = fatU.toNat := by
  unfold decodeNeViewCtrl at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨vNC, hNC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- kind
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- shPref
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- shMin
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- shMax
  obtain ⟨fU, hFU, hOk⟩ := ex_bind_mf hOk -- F
  obtain ⟨tOutU, hTOutU, hOk⟩ := ex_bind_mf hOk -- transposeOut
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- transposeWideGroup
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- regDwGroups
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- gotCode
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨vNT, hNT, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
  obtain ⟨ocgU, hOcgU, hOk⟩ := ex_bind_mf hOk -- ocg
  obtain ⟨fatU, hFatU, hOk⟩ := ex_bind_mf hOk -- fat
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- wu
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames jpT at hOk
  have hOk1 : jpT () = .ok ctrl := by
    split at hOk
    · split at hOk
      · simp [bind, Except.bind] at hOk
      · dsimp only at hOk
        split at hOk
        · simp [bind, Except.bind] at hOk
        · split at hOk
          · simp [bind, Except.bind] at hOk
          · exact hOk
    · exact hOk
  dsimp -zeta only [jpT] at hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  have ⟨_, hOk1⟩ := ex_ite_err hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  have ⟨_, hOk1⟩ := ex_ite_err hOk1
  simp only [pure, Except.pure, Except.ok.injEq] at hOk1
  subst hOk1
  exact ⟨wNC, wNT, fU, tOutU, ocgU, fatU, hfNC, hFU, rfl, hTOutU, rfl, hfNT, hOcgU, rfl, hFatU, rfl⟩

theorem decodeNeViewDmaStride_extract {ws : Array DecodedWrite} {dim addr sv : Nat}
    {nm dirLbl : String}
    (hOk : decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv) :
    sv % 64 = 0 ∧
    (∀ wr, ws.find? (fun x => x.byteAddr == addr) = some wr → sv = wr.value.toNat) ∧
    (ws.find? (fun x => x.byteAddr == addr) = none → sv = 0) := by
  unfold decodeNeViewDmaStride at hOk
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at hOk; dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hOk
      exact ⟨rfl, (fun _ h => by cases h), fun _ => rfl⟩
  | some wr =>
    rw [hf] at hOk; dsimp only at hOk
    split at hOk
    · cases hOk
    · rename_i hMod
      split at hOk
      · cases hOk
      · cases hOk
        exact ⟨by simpa [bne_iff_ne] using hMod, (fun wr' h => by cases h; rfl), (fun h => by cases h)⟩

theorem decodeNeViewSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {src : NeViewSrcPort}
    (hOk : decodeNeViewSrcPort info ws batchN c h w = .ok src) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        src.target = .l2 ∧ src.isL2 = true ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          src.base = wB.value.toNat ∧ src.hStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ src.target ≠ .l2 ∧ src.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          decodeNeViewDmaStride ws h regSrc1DmaRowStride "src1DmaRowStride" "input DMA" = .ok src.hStride ∧
          decodeNeViewDmaStride ws c regSrc1DmaPlaneStride "src1DmaPlaneStride" "input DMA" = .ok src.cStride ∧
          decodeNeViewDmaStride ws batchN regSrc1DmaNStride "src1DmaNStride" "input DMA" = .ok src.nStride ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeNeViewSrcPort at hOk
  obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp only [hL2B, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨vR, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
    cases hOk
    exact ⟨rfl, rfl, wB, wR, hfB, hfR, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regSrc1BaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regSrc1BaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp only at hOk
            have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            have ⟨_, hOk⟩ := ex_ite_err hOk
            obtain ⟨hSt, hHSt, hOk⟩ := ex_bind_mf hOk
            obtain ⟨cSt, hCSt, hOk⟩ := ex_bind_mf hOk
            obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
            obtain ⟨nSt, hNSt, hOk⟩ := ex_bind_mf hOk
            obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
            cases tgt with
            | surface s =>
              dsimp only [unsupported] at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
              cases hOk
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .surface s,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
            | scratch sc =>
              dsimp only [unsupported] at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
              cases hOk
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .scratch sc,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
            | kernel _ => dsimp only [unsupported] at hOk; cases hOk
            | configZero => cases hOk

theorem decodeNeViewDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {dst : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst) :
    let outC := if transposeCW then w else c
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        dst.target = .l2 ∧ dst.isL2 = true ∧ transposeCW = false ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
          dst.base = wB.value.toNat ∧ dst.hStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ dst.target ≠ .l2 ∧ dst.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          decodeNeViewDmaStride ws h regResDmaRowStride "resDmaRowStride" "output DMA" = .ok dst.hStride ∧
          decodeNeViewDmaStride ws outC regResDmaPlaneStride "resDmaPlaneStride" "output DMA" = .ok dst.cStride ∧
          decodeNeViewDmaStride ws batchN regResDmaNStride "resDmaNStride" "output DMA" = .ok dst.nStride ∧
          match tgt with
          | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => dst.target = .scratch sc.size.toNat
          | _ => False) := by
  intro outC
  unfold decodeNeViewDstPort at hOk
  obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp only [hL2B, ↓reduceIte] at hOk
    have ⟨hTcwOrBn, hOk⟩ := ex_ite_err hOk
    have hTcwF : transposeCW = false := (Bool.or_eq_false_iff.mp hTcwOrBn).1
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨vR, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
    cases hOk
    exact ⟨rfl, rfl, hTcwF, wB, wR, hfB, hfR, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regResBaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regResBaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp only at hOk
            have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            have ⟨_, hOk⟩ := ex_ite_err hOk
            obtain ⟨hSt, hHSt, hOk⟩ := ex_bind_mf hOk
            obtain ⟨cSt, hCSt, hOk⟩ := ex_bind_mf hOk
            obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
            obtain ⟨nSt, hNSt, hOk⟩ := ex_bind_mf hOk
            have hOutCEq : (if transposeCW = true then (c, w) else (w, c)).2 = outC := by
              cases transposeCW <;> rfl
            rw [hOutCEq] at hCSt
            cases hOrd : neViewFindAxisOrder (alignUp (2 * (if transposeCW = true then (c, w) else (w, c)).1) 64)
                batchN nSt (if transposeCW = true then (c, w) else (w, c)).2 cSt h hSt with
            | none => rw [hOrd] at hOk; cases hOk
            | some ord =>
              rw [hOrd] at hOk; dsimp only at hOk
              obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
              cases tgt with
              | surface s =>
                dsimp only [unsupported] at hOk
                have ⟨_, hOk⟩ := ex_ite_err hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
                cases hOk
                exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .surface s,
                  rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
              | scratch sc =>
                dsimp only [unsupported] at hOk
                have ⟨_, hOk⟩ := ex_ite_err hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
                cases hOk
                exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .scratch sc,
                  rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
              | kernel _ => dsimp only [unsupported] at hOk; cases hOk
              | configZero => cases hOk

theorem decodeNeViewSrcStage_some_extract {ws : Array DecodedWrite} {src : NeViewSrcPort}
    {c w th : Nat} {ctrl : NeViewCtrl} {r : L2Range}
    (hOk : decodeNeViewSrcStage ws src c w th ctrl = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧ r.hi = r.lo + th * wR.value.toNat := by
  unfold decodeNeViewSrcStage at hOk
  cases ht : src.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨vR, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
    cases hMap
    have ⟨hLo, hHi⟩ := checkStageRange_lo_hi hSr
    exact ⟨(by intro h; cases h), wB, wR, hfB, hfR, hLo, hHi⟩

theorem decodeNeViewDstStage_some_extract {target : Target} {ws : Array DecodedWrite}
    {dst : NeViewDstPort} {c w th : Nat} {ctrl : NeViewCtrl} {r : L2Range}
    (hOk : decodeNeViewDstStage target ws dst c w th ctrl = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg dirU wB,
      ws.find? (fun x => x.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok dirU ∧
      ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (dirU = 1 → r.hi = r.lo + ((1 : Nat) <<< (ctrl.f + ctrl.ocg + ctrl.fat)) * 512) ∧
      (dirU ≠ 1 → ∃ wR, ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
        r.hi = r.lo + th * wR.value.toNat) := by
  unfold decodeNeViewDstStage at hOk
  cases ht : dst.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    obtain ⟨dirU, hDir, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hD : (dirU == 1) with
    | true =>
      simp only [hD, ↓reduceIte] at hOk
      obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
      cases hMap
      have ⟨hLo, hHi⟩ := checkStageRange_lo_hi hSr
      exact ⟨(by intro h; cases h), wCfg, dirU, wB, hfCfg, hDir, hfB, hLo, fun _ => hHi,
        fun hne => absurd (beq_iff_eq.mp hD) hne⟩
    | false =>
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      obtain ⟨vR, hR, hOk⟩ := ex_bind_mf hOk
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
      cases hMap
      have ⟨hLo, hHi⟩ := checkStageRange_lo_hi hSr
      exact ⟨(by intro h; cases h), wCfg, dirU, wB, hfCfg, hDir, hfB, hLo,
        fun h1 => absurd (beq_iff_eq.mpr h1) (by rw [hD]; decide),
        fun _ => ⟨wR, hfR, hHi⟩⟩

theorem decodeNeViewOp_extract {info : HwxInfo} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeViewOp info ws = .ok op) :
    ∃ batchN c h w th ctrl src dst srcStage? dstStage?,
      decodeNeViewDims ws = .ok (batchN, c, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeNeViewCtrl info.target ws c w = .ok ctrl ∧
      decodeNeViewSrcPort info ws batchN c h w = .ok src ∧
      decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst ∧
      decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? ∧
      decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? ∧
      op = .neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage? := by
  unfold decodeNeViewOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hOk0 : jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neViewRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact hOk
  dsimp -zeta only [jpKn] at hOk0
  obtain ⟨⟨batchN, c, h, w⟩, hDims, hOk0⟩ := ex_bind_mf hOk0
  obtain ⟨th, hTh, hOk0⟩ := ex_bind_mf hOk0
  obtain ⟨ctrl, hCtrl, hOk0⟩ := ex_bind_mf hOk0
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk0
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk0
    | some s2 =>
      simp only [hs2] at hOk0
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk0
      | false => simpa [hne] using hOk0
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨src, hSrc, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dst, hDst, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨srcStage?, hSS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dstStage?, hDS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨batchN, c, h, w, th, ctrl, src, dst, srcStage?, dstStage?,
    hDims, hTh, hCtrl, hSrc, hDst, hSS, hDS, hPure.symm⟩

theorem decodeNeMatmulDims_extract {ws : Array DecodedWrite} {b m k n : Nat}
    (hOk : decodeNeMatmulDims ws = .ok (b, m, k, n)) :
    ∃ wWin winU wCin wCout,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      n = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      k = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regCout) = some wCout ∧
      m = wCout.value.toNat ∧
      (ws.find? (fun x => x.byteAddr == regBatchN) = none → b = 1) ∧
      (∀ wB, ws.find? (fun x => x.byteAddr == regBatchN) = some wB →
        ∃ bU, decodeFieldChecked (dim16Layout "BatchN") wB.value "val" = .ok bU ∧ b = bU.toNat) := by
  unfold decodeNeMatmulDims at hOk
  obtain ⟨vW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vC, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vCo, hCo, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  cases hfb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    rw [hfb] at hOk; dsimp only at hOk
    obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wCin, wCout, hfWin, hWin, rfl, hfCin, rfl, hfCout, rfl,
      (fun _ => rfl), (fun _ hf => by cases hf)⟩
  | some wB =>
    rw [hfb] at hOk; dsimp only at hOk
    obtain ⟨u, hu, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wCin, wCout, hfWin, hWin, rfl, hfCin, rfl, hfCout, rfl,
      (fun hf => by cases hf), (fun _ hf => by cases hf; exact ⟨u, hu, rfl⟩)⟩

theorem decodeNeMatmulCtrl_extract {target : Target} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m n : Nat} {ctrl : NeMatmulCtrl}
    (hOk : decodeNeMatmulCtrl target ws taskId isLast b m n = .ok ctrl) :
    ∃ wNC fU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neMatmulCommonLayout wNC.value "F" = .ok fU ∧
      ctrl.f = fU.toNat := by
  unfold decodeNeMatmulCtrl at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- convCfg
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- targetCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨vNC, hNC, hOk⟩ := ex_bind_mf hOk -- neCommon
  obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- lo2
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- shPref
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- shMin
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- shMax
  obtain ⟨fU, hFU, hOk⟩ := ex_bind_mf hOk -- F
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- dynBit
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- neTile
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- neCfg
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- neOp
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- neScale
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk -- ksWord
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hOk
  subst hOk
  exact ⟨wNC, fU, hfNC, hFU, rfl⟩

theorem decodeNeMatmulKernPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m k : Nat} {kern : NeMatmulKernPort}
    (hOk : decodeNeMatmulKernPort info ws taskId isLast b m k = .ok kern) :
    neMatmulKernStridesOk kern b m k ∧
    ∃ wLo wHi slot tgt,
      ws.find? (fun x => x.byteAddr == regKernelBaseLo) = some wLo ∧
      ws.find? (fun x => x.byteAddr == regKernelBaseHi) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      kern.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
      kern.chunkSize = alignUp (2 * k) 64 ∧
      (b > 1 → ∃ wBs, ws.find? (fun x => x.byteAddr == regKernelBatchStride) = some wBs ∧
        kern.batchStride = wBs.value.toNat) ∧
      (¬(b > 1) → kern.batchStride = m * kern.chunkSize) ∧
      match tgt with
      | .surface s => kern.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => kern.target = .scratch sc.size.toNat
      | _ => False := by
  have hStr := (decodeNeMatmulKernPort_props hOk).1
  refine ⟨hStr, ?_⟩
  unfold decodeNeMatmulKernPort at hOk
  cases hLo : ws.find? (fun x => x.byteAddr == regKernelBaseLo) with
  | none => rw [hLo] at hOk; cases hOk
  | some wLo =>
    rw [hLo] at hOk; dsimp only at hOk
    cases hHi : ws.find? (fun x => x.byteAddr == regKernelBaseHi) with
    | none => rw [hHi] at hOk; cases hOk
    | some wHi =>
      rw [hHi] at hOk; dsimp only at hOk
      cases hSl : wLo.barSlot with
      | none => rw [hSl] at hOk; cases hOk
      | some slot =>
        rw [hSl] at hOk; dsimp only at hOk
        have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
        have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
        have ⟨_, hOk⟩ := ex_ite_err hOk
        obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
        have hFinish : ∀ (produced : Bool) (kTgt : MemTarget) (kCap : Nat),
            (match tgt with
             | .surface s => kTgt = .inputSurf s.sect.addr s.span.toNat
             | .scratch sc => kTgt = .scratch sc.size.toNat
             | _ => False) →
            ((do
              let chunkSize := alignUp (2 * k) 64
              if chunkSize == 0 || chunkSize > 0x10000 then
                .error s!"neMatmul: chunkSize={chunkSize} exceeds 64 KiB"
              let kBatchSt ←
                if b > 1 then
                  let bs := (← reg ws regKernelBatchStride "kernelBatchStride").toNat
                  if bs < m * chunkSize || bs % chunkSize != 0 then
                    .error s!"neMatmul: kernelBatchStride={bs} invalid for M={m}, chunkSize={chunkSize}"
                  pure bs
                else
                  if (ws.find? (fun x => x.byteAddr == regKernelBatchStride)).isSome then
                    .error "neMatmul: B=1 must omit kernelBatchStride"
                  pure (m * chunkSize)
              if m * b > 1 then
                let rs := (← reg ws regKernelRoundStride "kernelRoundStride").toNat
                let expRs := (if m > 1 then m else b) * chunkSize
                if rs != expRs then
                  .error s!"neMatmul: kernelRoundStride={rs} != expected {expRs}"
              else
                if (ws.find? (fun x => x.byteAddr == regKernelRoundStride)).isSome then
                  .error "neMatmul: M*B=1 must omit kernelRoundStride"
              checkNeMatmulChunkSlots ws taskId isLast m chunkSize produced 0
              let kEnd := ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + (b - 1) * kBatchSt + m * chunkSize
              if kEnd > kCap then
                .error s!"neMatmul: kernel range [{((wHi.value.toNat <<< 32) ||| wLo.value.toNat)}, {kEnd}) exceeds capacity {kCap}"
              pure { target := kTgt, base := ((wHi.value.toNat <<< 32) ||| wLo.value.toNat),
                     batchStride := kBatchSt, chunkSize := chunkSize }) : Except String NeMatmulKernPort) = .ok kern →
            ∃ wLo' wHi' slot' tgt',
              some wLo = some wLo' ∧ some wHi = some wHi' ∧
              wLo'.barSlot = some slot' ∧ wHi'.barSlot = some slot' ∧
              resolveBarTarget info slot' = .ok tgt' ∧
              kern.base = ((wHi'.value.toNat <<< 32) ||| wLo'.value.toNat) ∧
              kern.chunkSize = alignUp (2 * k) 64 ∧
              (b > 1 → ∃ wBs, ws.find? (fun x => x.byteAddr == regKernelBatchStride) = some wBs ∧
                kern.batchStride = wBs.value.toNat) ∧
              (¬(b > 1) → kern.batchStride = m * kern.chunkSize) ∧
              match tgt' with
              | .surface s => kern.target = .inputSurf s.sect.addr s.span.toNat
              | .scratch sc => kern.target = .scratch sc.size.toNat
              | _ => False := by
          intro produced kTgt kCap hTgtM hRest
          have ⟨_, hRest⟩ := ex_ite_err hRest
          by_cases hbGt : b > 1
          · simp only [hbGt, ↓reduceIte] at hRest
            obtain ⟨vBs, hBs, hRest⟩ := ex_bind_mf hRest
            obtain ⟨wBs, hfBs, rfl⟩ := reg_eq_find hBs
            have ⟨_, hRest⟩ := ex_ite_err hRest
            obtain ⟨_, hP, hRest⟩ := ex_bind_mf hRest; cases hP
            by_cases hmb : m * b > 1 <;> simp only [hmb, ↓reduceIte] at hRest
            · obtain ⟨_, _, hRest⟩ := ex_bind_mf hRest
              have ⟨_, hRest⟩ := ex_ite_err hRest
              obtain ⟨⟨⟩, _, hRest⟩ := ex_bind_mf hRest
              have ⟨_, hRest⟩ := ex_ite_prop_err_vc hRest; cases hRest
              exact ⟨wLo, wHi, slot, tgt, rfl, rfl, hSl, hHiSlEq, hRes, rfl, rfl,
                fun _ => ⟨wBs, hfBs, rfl⟩, fun h => absurd hbGt h, by cases tgt <;> exact hTgtM⟩
            · have ⟨_, hRest⟩ := ex_ite_err hRest
              obtain ⟨⟨⟩, _, hRest⟩ := ex_bind_mf hRest
              have ⟨_, hRest⟩ := ex_ite_prop_err_vc hRest; cases hRest
              exact ⟨wLo, wHi, slot, tgt, rfl, rfl, hSl, hHiSlEq, hRes, rfl, rfl,
                fun _ => ⟨wBs, hfBs, rfl⟩, fun h => absurd hbGt h, by cases tgt <;> exact hTgtM⟩
          · simp only [hbGt, ↓reduceIte] at hRest
            have ⟨_, hRest⟩ := ex_ite_err hRest
            obtain ⟨_, hP, hRest⟩ := ex_bind_mf hRest; cases hP
            by_cases hmb : m * b > 1 <;> simp only [hmb, ↓reduceIte] at hRest
            · obtain ⟨_, _, hRest⟩ := ex_bind_mf hRest
              have ⟨_, hRest⟩ := ex_ite_err hRest
              obtain ⟨⟨⟩, _, hRest⟩ := ex_bind_mf hRest
              have ⟨_, hRest⟩ := ex_ite_prop_err_vc hRest; cases hRest
              exact ⟨wLo, wHi, slot, tgt, rfl, rfl, hSl, hHiSlEq, hRes, rfl, rfl,
                fun h => absurd h hbGt, fun _ => rfl, by cases tgt <;> exact hTgtM⟩
            · have ⟨_, hRest⟩ := ex_ite_err hRest
              obtain ⟨⟨⟩, _, hRest⟩ := ex_bind_mf hRest
              have ⟨_, hRest⟩ := ex_ite_prop_err_vc hRest; cases hRest
              exact ⟨wLo, wHi, slot, tgt, rfl, rfl, hSl, hHiSlEq, hRes, rfl, rfl,
                fun h => absurd h hbGt, fun _ => rfl, by cases tgt <;> exact hTgtM⟩
        cases tgt with
        | surface s =>
          have ⟨_, hOk⟩ := ex_ite_err hOk
          obtain ⟨⟨_, _, _⟩, hP, hOk⟩ := ex_bind_mf hOk; cases hP
          exact hFinish false (.inputSurf s.sect.addr s.span.toNat) (min s.span.toNat s.sect.size.toNat) rfl hOk
        | scratch sc =>
          have ⟨_, hOk⟩ := ex_ite_err hOk
          obtain ⟨⟨_, _, _⟩, hP, hOk⟩ := ex_bind_mf hOk; cases hP
          exact hFinish true (.scratch sc.size.toNat) sc.size.toNat rfl hOk
        | kernel _ => obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
        | configZero => obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE

theorem decodeNeMatmulSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {src : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok src) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        src.target = .l2 ∧ src.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧ src.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ src.target ≠ .l2 ∧ src.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          (match ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
           | some wp => src.kStride = wp.value.toNat
           | none => src.kStride = alignUp (2 * n) 64) ∧
          (match ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
           | some wn => src.nStride = wn.value.toNat
           | none => src.nStride = k * src.kStride) ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeNeMatmulSrcPort at hOk
  obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp -zeta only [hL2B, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hOk
    have hOk1 : jpChs () = .ok src := by
      cases hC : ws.find? (fun x => x.byteAddr == regSrc1ChanStride) with
      | some wChs => rw [hC] at hOk; exact (ex_ite_err hOk).2
      | none => rw [hC] at hOk; exact (ex_ite_prop_err_vc hOk).2
    dsimp -zeta only [jpChs] at hOk1
    extract_lets -underBinder +onlyGivenNames jpRow at hOk1
    have hOk2 : jpRow () = .ok src := by
      cases hR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) with
      | some wR => rw [hR] at hOk1; exact (ex_ite_err hOk1).2
      | none => rw [hR] at hOk1; exact hOk1
    dsimp -zeta only [jpRow] at hOk2
    have ⟨_, hOk2⟩ := ex_ite_err hOk2
    have ⟨_, hOk2⟩ := ex_ite_err hOk2
    have ⟨_, hOk2⟩ := ex_ite_prop_err_vc hOk2
    cases hOk2
    exact ⟨rfl, rfl, wB, hfB, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regSrc1BaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regSrc1BaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp only at hOk
            have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            have ⟨_, hOk⟩ := ex_ite_err hOk
            cases hWr : ws.find? (fun x => x.byteAddr == regSrc1DmaRowStride) <;>
              (rw [hWr] at hOk; dsimp only at hOk; try have ⟨_, hOk⟩ := ex_ite_err hOk)
            all_goals
              (have hPlStep : ∃ inPlaneSt,
                  (match ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
                   | some wp => inPlaneSt = wp.value.toNat
                   | none => inPlaneSt = alignUp (2 * n) 64) ∧
                  (∃ inNSt,
                    (match ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
                     | some wn => inNSt = wn.value.toNat
                     | none => inNSt = k * inPlaneSt) ∧
                    ∃ tgt, resolveBarTarget info slot = .ok tgt ∧
                      src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
                      src.kStride = inPlaneSt ∧ src.nStride = inNSt ∧ src.isL2 = false ∧ src.target ≠ .l2 ∧
                      match tgt with
                      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
                      | .scratch sc => src.target = .scratch sc.size.toNat
                      | _ => False) := by
                cases hWp : ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) <;>
                  (rw [hWp] at hOk; dsimp only at hOk)
                · have ⟨_, hOk⟩ := ex_ite_prop_err_else_vc hOk
                  obtain ⟨inPl, hPlEq, hOk⟩ := ex_bind_mf hOk; cases hPlEq
                  refine ⟨alignUp (2 * n) 64, rfl, ?_⟩
                  cases hWn : ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) <;>
                    (rw [hWn] at hOk; dsimp only at hOk)
                  · have ⟨_, hOk⟩ := ex_ite_prop_err_else_vc hOk
                    obtain ⟨inN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · have ⟨_, hOk⟩ := ex_ite_err_else_vc hOk
                    obtain ⟨inN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                · have ⟨_, hOk⟩ := ex_ite_err_else_vc hOk
                  obtain ⟨inPl, hPlEq, hOk⟩ := ex_bind_mf hOk; cases hPlEq
                  refine ⟨_, rfl, ?_⟩
                  cases hWn : ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) <;>
                    (rw [hWn] at hOk; dsimp only at hOk)
                  · have ⟨_, hOk⟩ := ex_ite_prop_err_else_vc hOk
                    obtain ⟨inN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · have ⟨_, hOk⟩ := ex_ite_err_else_vc hOk
                    obtain ⟨inN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
               obtain ⟨inPl, hPlEq, inN, hNEq, tgt, hRes, hBase, hKSt, hNSt, hIsL2, hNeL2, hTgtM⟩ := hPlStep
               exact ⟨hDmaEq, hNeL2, hIsL2, wLo, wHi, slot, tgt, rfl, rfl, hSl, hHiSlEq, hRes, hBase,
                 by rw [hKSt]; exact hPlEq, by rw [hNSt, hKSt]; exact hNEq, hTgtM⟩)

theorem decodeNeMatmulDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {dst : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok dst) :
    neMatmulDstStridesOk dst b m n ∧
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        dst.target = .l2 ∧ dst.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧ dst.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ dst.target ≠ .l2 ∧ dst.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          (match ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
           | some wp => dst.mStride = wp.value.toNat
           | none => dst.mStride = alignUp (2 * n) 64) ∧
          (match ws.find? (fun x => x.byteAddr == regResDmaNStride) with
           | some wn => dst.nStride = wn.value.toNat
           | none => dst.nStride = m * dst.mStride) ∧
          match tgt with
          | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => dst.target = .scratch sc.size.toNat
          | _ => False) := by
  have hStr := (decodeNeMatmulDstPort_props hOk).1
  refine ⟨hStr, ?_⟩
  unfold decodeNeMatmulDstPort at hOk
  obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp -zeta only [hL2B, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hOk
    have hOk1 : jpChs () = .ok dst := by
      cases hC : ws.find? (fun x => x.byteAddr == regResChanStride) with
      | some wChs => rw [hC] at hOk; exact (ex_ite_err hOk).2
      | none => rw [hC] at hOk; exact (ex_ite_prop_err_vc hOk).2
    dsimp -zeta only [jpChs] at hOk1
    extract_lets -underBinder +onlyGivenNames jpRow at hOk1
    have hOk2 : jpRow () = .ok dst := by
      cases hR : ws.find? (fun x => x.byteAddr == regResRowStride) with
      | some wR => rw [hR] at hOk1; exact (ex_ite_err hOk1).2
      | none => rw [hR] at hOk1; exact hOk1
    dsimp -zeta only [jpRow] at hOk2
    have ⟨_, hOk2⟩ := ex_ite_err hOk2
    have ⟨_, hOk2⟩ := ex_ite_err hOk2
    have ⟨_, hOk2⟩ := ex_ite_prop_err_vc hOk2
    cases hOk2
    exact ⟨rfl, rfl, wB, hfB, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regResBaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regResBaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp only at hOk
            have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            have ⟨_, hOk⟩ := ex_ite_err hOk
            cases hWr : ws.find? (fun x => x.byteAddr == regResDmaRowStride) <;>
              (rw [hWr] at hOk; dsimp only at hOk; try have ⟨_, hOk⟩ := ex_ite_err hOk)
            all_goals
              (have hPlStep : ∃ outPlaneSt,
                  (match ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
                   | some wp => outPlaneSt = wp.value.toNat
                   | none => outPlaneSt = alignUp (2 * n) 64) ∧
                  (∃ outNSt,
                    (match ws.find? (fun x => x.byteAddr == regResDmaNStride) with
                     | some wn => outNSt = wn.value.toNat
                     | none => outNSt = m * outPlaneSt) ∧
                    ∃ tgt, resolveBarTarget info slot = .ok tgt ∧
                      dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
                      dst.mStride = outPlaneSt ∧ dst.nStride = outNSt ∧ dst.isL2 = false ∧ dst.target ≠ .l2 ∧
                      match tgt with
                      | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
                      | .scratch sc => dst.target = .scratch sc.size.toNat
                      | _ => False) := by
                cases hWp : ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) <;>
                  (rw [hWp] at hOk; dsimp only at hOk)
                · have ⟨_, hOk⟩ := ex_ite_prop_err_else_vc hOk
                  obtain ⟨outPl, hPlEq, hOk⟩ := ex_bind_mf hOk; cases hPlEq
                  refine ⟨alignUp (2 * n) 64, rfl, ?_⟩
                  cases hWn : ws.find? (fun x => x.byteAddr == regResDmaNStride) <;>
                    (rw [hWn] at hOk; dsimp only at hOk)
                  · have ⟨_, hOk⟩ := ex_ite_prop_err_else_vc hOk
                    obtain ⟨outN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · have ⟨_, hOk⟩ := ex_ite_err_else_vc hOk
                    obtain ⟨outN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                · have ⟨_, hOk⟩ := ex_ite_err_else_vc hOk
                  obtain ⟨outPl, hPlEq, hOk⟩ := ex_bind_mf hOk; cases hPlEq
                  refine ⟨_, rfl, ?_⟩
                  cases hWn : ws.find? (fun x => x.byteAddr == regResDmaNStride) <;>
                    (rw [hWn] at hOk; dsimp only at hOk)
                  · have ⟨_, hOk⟩ := ex_ite_prop_err_else_vc hOk
                    obtain ⟨outN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · have ⟨_, hOk⟩ := ex_ite_err_else_vc hOk
                    obtain ⟨outN, hNEq, hOk⟩ := ex_bind_mf hOk; cases hNEq
                    obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err_vc hOk; cases hOk
                      exact ⟨_, rfl, _, hRes, rfl, rfl, rfl, rfl, (by intro h; cases h), rfl⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
               obtain ⟨outPl, hPlEq, outN, hNEq, tgt, hRes, hBase, hMSt, hNSt, hIsL2, hNeL2, hTgtM⟩ := hPlStep
               exact ⟨hDmaEq, hNeL2, hIsL2, wLo, wHi, slot, tgt, rfl, rfl, hSl, hHiSlEq, hRes, hBase,
                 by rw [hMSt]; exact hPlEq, by rw [hNSt, hMSt]; exact hNEq, hTgtM⟩)

theorem decodeNeMatmulSrcStage_some_extract {ws : Array DecodedWrite} {src : NeMatmulSrcPort}
    {k n stripW : Nat} {r : L2Range}
    (hOk : decodeNeMatmulSrcStage ws src k n stripW = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧ r.hi = r.lo + wR.value.toNat := by
  unfold decodeNeMatmulSrcStage at hOk
  cases ht : src.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨vR, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
    cases hMap
    have ⟨hLo, hHi⟩ := checkStageRange_lo_hi hSr
    exact ⟨(by intro h; cases h), wB, wR, hfB, hfR, hLo, hHi⟩

theorem decodeNeMatmulDstStage_some_extract {target : Target} {ws : Array DecodedWrite}
    {dst : NeMatmulDstPort} {m n : Nat} {ctrl : NeMatmulCtrl} {r : L2Range}
    (hOk : decodeNeMatmulDstStage target ws dst m n ctrl = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg dirU wB,
      ws.find? (fun x => x.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok dirU ∧
      ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (dirU = 1 → r.hi = r.lo + ((1 : Nat) <<< ctrl.f) * 512) ∧
      (dirU ≠ 1 → ∃ wR, ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
        r.hi = r.lo + wR.value.toNat) := by
  unfold decodeNeMatmulDstStage at hOk
  cases ht : dst.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    obtain ⟨dirU, hDir, hOk⟩ := ex_bind_mf hOk
    have ⟨hNotDirF, hOk⟩ := ex_ite_err hOk
    have hD : (dirU == 1) = true := by
      cases hc : (dirU == 1) <;> simp [hc] at hNotDirF ⊢
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
    cases hMap
    have ⟨hLo, hHi⟩ := checkStageRange_lo_hi hSr
    exact ⟨(by intro h; cases h), wCfg, dirU, wB, hfCfg, hDir, hfB, hLo, fun _ => hHi,
      fun hne => absurd (beq_iff_eq.mp hD) hne⟩

theorem decodeNeMatmulOp_extract {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeMatmulOp info totalTasks taskId ws = .ok op) :
    let isLast := taskId + 1 == totalTasks
    ∃ b m k n ctrl kern src dst srcStage? dstStage?,
      decodeNeMatmulDims ws = .ok (b, m, k, n) ∧
      decodeNeMatmulCtrl info.target ws taskId isLast b m n = .ok ctrl ∧
      decodeNeMatmulKernPort info ws taskId isLast b m k = .ok kern ∧
      decodeNeMatmulSrcPort info ws b k n = .ok src ∧
      decodeNeMatmulDstPort info ws b m n = .ok dst ∧
      decodeNeMatmulSrcStage ws src k n ctrl.stripW = .ok srcStage? ∧
      decodeNeMatmulDstStage info.target ws dst m n ctrl = .ok dstStage? ∧
      op = .neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage? := by
  intro isLast
  unfold decodeNeMatmulOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hOk0 : jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neMatmulRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact hOk
  dsimp -zeta only [jpKn] at hOk0
  extract_lets -underBinder +onlyGivenNames jpRel at hOk0
  have hOk1 : jpRel () = .ok op := by
    cases hrel : ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) with
    | some w => rw [hrel] at hOk0; simp [bind, Except.bind] at hOk0
    | none => rw [hrel] at hOk0; exact hOk0
  dsimp -zeta only [jpRel] at hOk1
  obtain ⟨⟨b, m, k, n⟩, hDims, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨ctrl, hCtrl, hOk1⟩ := ex_bind_mf hOk1
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk1
  have hOk2 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk1
    | some s2 =>
      simp only [hs2] at hOk1
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk1
      | false => simpa [hne] using hOk1
  dsimp -zeta only [jpS2] at hOk2
  obtain ⟨kern, hKern, hOk2⟩ := ex_bind_mf hOk2
  obtain ⟨src, hSrc, hOk2⟩ := ex_bind_mf hOk2
  obtain ⟨dst, hDst, hOk2⟩ := ex_bind_mf hOk2
  obtain ⟨⟨⟩, _, hOk2⟩ := ex_bind_mf hOk2
  obtain ⟨srcStage?, hSS, hOk2⟩ := ex_bind_mf hOk2
  obtain ⟨dstStage?, hDS, hOk2⟩ := ex_bind_mf hOk2
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk2
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨b, m, k, n, ctrl, kern, src, dst, srcStage?, dstStage?,
    hDims, hCtrl, hKern, hSrc, hDst, hSS, hDS, hPure.symm⟩

-- ============================================================================
-- 5. Shared Phase-Extraction Helpers for Op-Family Footprint Proofs
-- ============================================================================

/-- Definitional mirror of `Vane.Verify`'s private `vDecodeSrcPortCfg`, polymorphic in the
    private `DecodedSrcPortCfg` record constructor. -/
@[expose] def myDecodeSrcPortCfgGen {α : Type}
    (mkCfg : Bool → Bool → Bool → Bool → Bool → α)
    (regName : String) (word : UInt32)
    (isFirst hasPriorNe hasPriorPe : Bool)
    (prefixMsg : String) : Except String α := do
  let layout := portCfgMultiLayout regName
  let mode ← decodeFieldChecked layout word "mode"
  let handoffNe ← decodeFieldChecked layout word "handoffNe"
  let handoffPe ← decodeFieldChecked layout word "handoffPe"
  let waitNe4 ← decodeFieldChecked layout word "waitNe4"
  let waitNe5 ← decodeFieldChecked layout word "waitNe5"
  let dmaFlag ← decodeFieldChecked layout word "dmaFlag"
  let p ← decodeFieldChecked layout word "P"
  let waitPe20 ← decodeFieldChecked layout word "waitPe20"
  let waitPe22 ← decodeFieldChecked layout word "waitPe22"
  if p != 1 then
    throw s!"{prefixMsg}: {regName} P={p} must be 1"
  if mode != portModeL2 && mode != portModeDma then
    throw s!"{prefixMsg}: {regName} mode={mode} must be 0 (L2) or 2 (DMA)"
  let isL2 := mode == portModeL2
  if isFirst then
    if isL2 then
      throw s!"{prefixMsg}: {regName} on first task cannot use L2-resident mode=0"
    if dmaFlag != 1 || waitNe4 != 1 || waitNe5 != 1 || waitPe20 != 1 || waitPe22 != 1 ||
       handoffNe != 0 || handoffPe != 0 then
      throw s!"{prefixMsg}: {regName} {toHex word.toNat} violates first-task DMA flags"
    pure (mkCfg false false false false false)
  else
    if waitNe4 != 0 || waitPe20 != 0 then
      throw s!"{prefixMsg}: {regName} on taskId > 0 must not set weak wait bits 4/20 ({toHex word.toNat})"
    if isL2 then
      if dmaFlag != 0 then
        throw s!"{prefixMsg}: {regName} in L2 mode=0 must have dmaFlag=0 ({toHex word.toNat})"
    else
      if dmaFlag != 1 then
        throw s!"{prefixMsg}: {regName} in DMA mode=2 must have dmaFlag=1 ({toHex word.toNat})"
      if handoffNe != 0 || handoffPe != 0 then
        throw s!"{prefixMsg}: {regName} in DMA mode=2 must not set L2 handoff bits ({toHex word.toNat})"
    if waitNe5 == 1 && !hasPriorNe then
      throw s!"{prefixMsg}: {regName} sets dangling wait bit 5 with no prior NE task"
    if waitPe22 == 1 && !hasPriorPe then
      throw s!"{prefixMsg}: {regName} sets dangling wait bit 22 with no prior PE task"
    if handoffNe == 1 && !hasPriorNe then
      throw s!"{prefixMsg}: {regName} sets dangling L2 handoff bit 2 with no prior NE task"
    if handoffPe == 1 && !hasPriorPe then
      throw s!"{prefixMsg}: {regName} sets dangling L2 handoff bit 3 with no prior PE task"
    pure (mkCfg isL2 (waitNe5 == 1) (waitPe22 == 1) (handoffNe == 1) (handoffPe == 1))

theorem myDecodeSrcPortCfgGen_eq {α : Type}
    {mkCfg : Bool → Bool → Bool → Bool → Bool → α}
    {regName : String} {word : UInt32}
    {isFirst hasPriorNe hasPriorPe : Bool} {prefixMsg : String} {cfg : α}
    (h : myDecodeSrcPortCfgGen mkCfg regName word isFirst hasPriorNe hasPriorPe prefixMsg = .ok cfg) :
    ∃ mode b2 b3 b4 b5,
      decodeFieldChecked (portCfgMultiLayout regName) word "mode" = .ok mode ∧
      cfg = mkCfg (mode == portModeL2) b2 b3 b4 b5 := by
  unfold myDecodeSrcPortCfgGen at h
  obtain ⟨mode, hMode, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  cases isFirst with
  | true =>
    simp only [↓reduceIte] at h
    have ⟨hNotL2, h⟩ := ex_throw_ite h
    have ⟨_, h⟩ := ex_throw_ite h
    cases h; exact ⟨mode, _, _, _, _, hMode, by rw [hNotL2]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := ex_throw_ite h
    cases hm : (mode == portModeL2) with
    | true =>
      simp only [hm, ↓reduceIte] at h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      cases h; exact ⟨mode, _, _, _, _, hMode, by rw [hm]⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      have ⟨_, h⟩ := ex_throw_ite h
      cases h; exact ⟨mode, _, _, _, _, hMode, by rw [hm]⟩

/-- Peel a 3-guard surface / 2-guard scratch DMA target resolver (used by `src1DmaTarget?` and
    `resDmaTarget?` across op-family verifiers) against an opaque continuation `k`. -/
theorem vResolveDmaTarget32_step
    {info : HwxInfo} {ws : Array DecodedWrite} {loAddr hiAddr : Nat}
    {isL2 : Bool} {mV : UInt32}
    {portBase : Nat} {portTgt : MemTarget} {isOut : Bool}
    {mOmit : Except String Unit}
    {mBp : Except String (UInt8 × BarTarget × Nat × Nat)}
    {sC1 sC2 sC3 : ValidatedSurface → Bool}
    {sE1 sE2 sE3 : (UInt8 × BarTarget × Nat × Nat) → ValidatedSurface → String}
    {scC1 scC2 : (UInt8 × BarTarget × Nat × Nat) → Bool}
    {scE1 scE2 : (UInt8 × BarTarget × Nat × Nat) → String}
    {eOther : (UInt8 × BarTarget × Nat × Nat) → String}
    {k : Option (UInt8 × BarTarget × Nat) → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hIsL2 : isL2 = (mV == portModeL2))
    (hDmaEx : mV ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
        ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        portBase = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s =>
          if isOut then portTgt = .outputSurf s.sect.addr s.span.toNat
          else portTgt = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => portTgt = .scratch sc.size.toNat
        | _ => False)
    (hVer :
      (if isL2 = true then do
          let _ ← mOmit
          let r ← (pure none : Except String (Option (UInt8 × BarTarget × Nat)))
          k r
        else do
          let x ← mBp
          match x.2.1 with
          | .surface s =>
            if sC1 s then throw (sE1 x s)
            if sC2 s then throw (sE2 x s)
            if sC3 s then throw (sE3 x s)
            let r ← (pure (some (x.1, x.2.1, x.2.2.1)) : Except String (Option (UInt8 × BarTarget × Nat)))
            k r
          | .scratch _ =>
            if scC1 x then throw (scE1 x)
            if scC2 x then throw (scE2 x)
            let r ← (pure (some (x.1, x.2.1, x.2.2.1)) : Except String (Option (UInt8 × BarTarget × Nat)))
            k r
          | _ =>
            let r ← (throw (eOther x) : Except String (Option (UInt8 × BarTarget × Nat)))
            k r) = .ok fp)
    (hBpOk : ∀ slot tgt off r, mBp = .ok (slot, tgt, off, r) →
      ∃ wLo wHi,
        ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
        ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        off = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)) :
    ∃ rTgt,
      (isL2 = true → rTgt = none) ∧
      (isL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        portBase = off ∧
        match tgt with
        | .surface s =>
          if isOut then portTgt = .outputSurf s.sect.addr s.span.toNat
          else portTgt = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => portTgt = .scratch sc.size.toNat
        | _ => False) ∧
      k rTgt = .ok fp := by
  cases hL : isL2 with
  | true =>
    simp only [hL, ↓reduceIte] at hVer
    obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
    exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer⟩
  | false =>
    simp only [hL, Bool.false_eq_true, ↓reduceIte] at hVer
    obtain ⟨⟨slot, tgt, off, r⟩, hBp, hVer⟩ := ex_bind_mf hVer
    obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := hBpOk slot tgt off r hBp
    have hNe : mV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hIsL2.symm.trans hL)
    obtain ⟨wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', _, hResT', hB, hTgtMatch⟩ := hDmaEx hNe
    rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
    rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
    cases tgt with
    | surface s =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .surface s, off, rfl, hResT, hB.trans hOff.symm, hTgtMatch⟩, hVer⟩
    | scratch sc =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB.trans hOff.symm, hTgtMatch⟩, hVer⟩
    | kernel _ => exact False.elim hTgtMatch
    | configZero => exact False.elim hTgtMatch

/-- Peel a standard `src1Dma` `vVerifyDmaStridesAndBounds` block against an opaque continuation `k`. -/
theorem vDramSrc1MemPort_step
    {info : HwxInfo} {t c h w : Nat}
    {mV : UInt32} {src : MemRegion} {d0 : Array VerifiedDramAccess} {sy0 : TaskSyncInfo}
    {src1DmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {mDep : Except String (Nat × Nat)}
    {mFmt : Except String DecodedWrite}
    {fmtCond : DecodedWrite → Bool} {fmtErr : DecodedWrite → String}
    {resOf : BarTarget → BarResource}
    {mExt : BarTarget → Nat → Except String (Nat × WriteCoverage)}
    {mkSy : Nat × Nat → TaskSyncInfo}
    {k : Unit → Array VerifiedDramAccess → TaskSyncInfo → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hL2Ex : mV = portModeL2 → src.target = .l2)
    (hTgtL2 : mV = portModeL2 → src1DmaTgt? = none)
    (hTgtDma : mV ≠ portModeL2 → ∃ slot tgt off, src1DmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ src.port.base = off ∧
      match tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hVer :
      (if let some (_, tgt, off) := src1DmaTgt? then do
         let dep ← mDep
         let sy1 := mkSy dep
         let wFmt ← mFmt
         if fmtCond wFmt then throw (fmtErr wFmt)
         let extPair ← mExt tgt off
         k () (d0.push { resource := resOf tgt, lo := off, hi := off + extPair.1, isWrite := false, port := .src1Dma })
           sy1
       else k () d0 sy0) = .ok fp)
    (hExtOk : mV ≠ portModeL2 → ∀ tgt off ext cov,
      mExt tgt off = .ok (ext, cov) → src.port.extent c h w ≤ ext)
    (hResSurf : ∀ s, resOf (.surface s) = mySurfRes info s := by intro _; rfl)
    (hResSc : ∀ sc, resOf (.scratch sc) = .scratch := by intro _; rfl) :
    ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (∀ x ∈ d0.toList, x ∈ d1.toList) ∧
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent c h w ≤ a.hi) ∧
      k () d1 sy1 = .ok fp := by
  by_cases hMode : mV = portModeL2
  · have hNone := hTgtL2 hMode
    cases src1DmaTgt? with
    | none => exact ⟨d0, sy0, fun _ hx => hx, fun hne => absurd (hL2Ex hMode) hne, hVer⟩
    | some _ => cases hNone
  · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hTgtDma hMode
    cases src1DmaTgt? with
    | none => cases hSome
    | some v =>
      cases hSome; dsimp -zeta only at hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨⟨ext, cov⟩, hExt, hVer⟩ := ex_bind_mf hVer
      have hExtGe := hExtOk hMode tgt off ext cov hExt
      cases tgt with
      | surface s =>
        refine ⟨_, _, fun _ hx => mem_toList_push_left hx, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by dsimp only; rw [hTgtMatch, hResSurf s]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | scratch sc =>
        refine ⟨_, _, fun _ hx => mem_toList_push_left hx, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch, hResSc sc]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch

/-- Peel a standard `resDma` block (with `czTgt`, 5 checked register reads, and `vVerifyDmaStridesAndBounds`)
against an opaque continuation `k`. -/
theorem vDramResMemPort5_step
    {info : HwxInfo} {t c h w : Nat}
    {resIsL2 : Bool} {mResV : UInt32} {dst : MemRegion} {d1 : Array VerifiedDramAccess}
    {resDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {α1 α2 α3 α4 α5 : Type}
    {mCz : Except String BarTarget} {eCz : String}
    {m1 : Except String α1} {c1 : α1 → Bool} {e1 : α1 → String}
    {m2 : α1 → Except String α2} {c2 : BarTarget → α1 → α2 → Bool} {e2 : BarTarget → α1 → α2 → String}
    {m3 : α1 → α2 → Except String α3} {c3 : α1 → α2 → α3 → Bool} {e3 : α1 → α2 → α3 → String}
    {m4 : α1 → α2 → α3 → Except String α4} {c4 : α1 → α2 → α3 → α4 → Bool} {e4 : α1 → α2 → α3 → α4 → String}
    {m5 : α1 → α2 → α3 → α4 → Except String α5} {c5 : α1 → α2 → α3 → α4 → α5 → Bool} {e5 : α1 → α2 → α3 → α4 → α5 → String}
    {resOf : BarTarget → BarResource}
    {mExt : BarTarget → Nat → Except String (Nat × WriteCoverage)}
    {k : Unit → Array VerifiedDramAccess → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hL2Ex : mResV = portModeL2 → dst.target = .l2)
    (hTgtL2 : resIsL2 = true → resDmaTgt? = none)
    (hTgtDma : resIsL2 = false → ∃ slot tgt off, resDmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ dst.port.base = off ∧
      match tgt with
      | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
      | .scratch sc => dst.target = .scratch sc.size.toNat
      | _ => False)
    (hVer :
      (if let some (_, tgt, off) := resDmaTgt? then do
         match ← mCz with
         | .configZero => pure ()
         | _ => throw eCz
         let x1 ← m1
         if c1 x1 then throw (e1 x1)
         let x2 ← m2 x1
         if c2 tgt x1 x2 then throw (e2 tgt x1 x2)
         let x3 ← m3 x1 x2
         if c3 x1 x2 x3 then throw (e3 x1 x2 x3)
         let x4 ← m4 x1 x2 x3
         if c4 x1 x2 x3 x4 then throw (e4 x1 x2 x3 x4)
         let x5 ← m5 x1 x2 x3 x4
         if c5 x1 x2 x3 x4 x5 then throw (e5 x1 x2 x3 x4 x5)
         let extPair ← mExt tgt off
         k () (d1.push { resource := resOf tgt, lo := off, hi := off + extPair.1, isWrite := true, port := .resDma, coverage := extPair.2 })
       else k () d1) = .ok fp)
    (hExtOk : mResV ≠ portModeL2 → ∀ tgt off ext cov,
      mExt tgt off = .ok (ext, cov) → dst.port.extent c h w ≤ ext)
    (hResSurf : ∀ s, resOf (.surface s) = mySurfRes info s := by intro _; rfl)
    (hResSc : ∀ sc, resOf (.scratch sc) = .scratch := by intro _; rfl) :
    ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent c h w ≤ a.hi) ∧
      k () d2 = .ok fp := by
  cases hRL2 : resIsL2 with
  | true =>
    have hNone := hTgtL2 hRL2
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
    cases resDmaTgt? with
    | none => exact ⟨d1, fun _ hx => hx, fun hne => absurd (hL2Ex hModeL2) hne, hVer⟩
    | some _ => cases hNone
  | false =>
    obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hTgtDma hRL2
    cases resDmaTgt? with
    | none => cases hSome
    | some v =>
      cases hSome; dsimp -zeta only at hVer
      obtain ⟨czTgt, _, hVer⟩ := ex_bind_mf hVer
      extract_lets -underBinder +onlyGivenNames jpCz at hVer
      have hVerCz : jpCz () = .ok fp := by
        cases czTgt <;> first | exact hVer | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
      dsimp -zeta only [jpCz] at hVerCz; clear hVer; try clear jpCz
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVerCz
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨⟨ext, cov⟩, hExt, hVer⟩ := ex_bind_mf hVer
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      have hExtGe := hExtOk hModeNe tgt off ext cov hExt
      cases tgt with
      | surface s =>
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by dsimp only; rw [hTgtMatch, hResSurf s]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | scratch sc =>
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch, hResSc sc]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch

/-- Stage-range bound for `decodeSrcStage` (unaligned staging extent). -/
theorem decodeSrcStage_l2_bounds {ws : Array DecodedWrite} {src : MemRegion} {h th : Nat}
    {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r → r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + th * wR.value.toNat := by
  intro r hr
  obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
  rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Stage-range bound for `decodeSrcStage` (64-byte aligned staging extent). -/
theorem decodeSrcStage_l2_bounds_align64 {ws : Array DecodedWrite} {src : MemRegion} {h th : Nat}
    {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r → r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + alignUp (th * wR.value.toNat) 64 := by
  intro r hr
  obtain ⟨hLo, hHi⟩ := decodeSrcStage_l2_bounds hfB hfR hSS r hr
  exact ⟨hLo, Nat.le_trans hHi (Nat.add_le_add_left (alignUp64_ge_mf _) _)⟩

/-- Stage-range bound for `decodePoolSrcStage` (64-byte aligned staging extent). -/
theorem decodePoolSrcStage_l2_bounds {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {hin kh sy pt hout th : Nat} {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodePoolSrcStage ws isNe src hin kh sy pt hout th "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r →
      r.lo = wB.value.toNat ∧
      r.hi ≤ wB.value.toNat + alignUp (myVPoolInRows hin kh sy pt hout th isNe * wR.value.toNat) 64 := by
  intro r hr
  obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodePoolSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
  rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
  exact ⟨hLo, by rw [hHi, poolInRows_eq_myVPoolInRows]; exact Nat.add_le_add_left (alignUp64_ge_mf _) _⟩

/-- Direct-mode result stage-range bound for NE `decodeResStage`. -/
theorem decodeResStage_l2_ne_dir_bounds {ws : Array DecodedWrite} {dst : MemRegion} {c w th : Nat}
    {dstStage? : Option L2Range} {wResCfg wResBase wNC wNT : DecodedWrite} {dirU fU fatU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hfNC : ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC)
    (hFU : decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU)
    (hfNT : ws.find? (fun x => x.byteAddr == regNeTile) = some wNT)
    (hFatU : decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU)
    (hDS : decodeResStage ws true dst c w th "result port" = .ok dstStage?) :
    dirU = 1 → ∀ r, dstStage? = some r →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512 := by
  intro hDir1 r hr
  obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
    decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
  rw [hfResB] at hfB'; cases hfB'
  obtain ⟨wNC', fU', wNT', fatU', hfNC', hF', hfNT', hFat', hHi⟩ := hD1 hDir1
  rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hF'; cases hF'
  rw [hfNT] at hfNT'; cases hfNT'; rw [hFatU] at hFat'; cases hFat'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Direct-mode result stage-range bound for PE `decodeResStage`. -/
theorem decodeResStage_l2_pe_dir_bounds {ws : Array DecodedWrite} {dst : MemRegion} {c w th : Nat}
    {dstStage? : Option L2Range} {wResCfg wResBase wPT : DecodedWrite} {dirU kU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hfPT : ws.find? (fun x => x.byteAddr == regPeTile) = some wPT)
    (hKU : decodeFieldChecked peTileLayout wPT.value "k" = .ok kU)
    (hDS : decodeResStage ws false dst c w th "result port" = .ok dstStage?) :
    dirU = 1 → ∀ r, dstStage? = some r →
      let expDrow := 2 * min (alignUp w 8) (max ((1 : Nat) <<< kU.toNat) 32)
      r.lo = wResBase.value.toNat ∧
      r.hi ≤ wResBase.value.toNat + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64 := by
  intro hDir1 r hr
  obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
    decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
  rw [hfResB] at hfB'; cases hfB'
  obtain ⟨wPT', kU', hfPT', hK', hHi⟩ := hD1 hDir1
  rw [hfPT] at hfPT'; cases hfPT'; rw [hKU] at hK'; cases hK'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Non-direct result stage-range bound for `decodeResStage` (unaligned staging extent). -/
theorem decodeResStage_l2_nondir_bounds {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {dstStage? : Option L2Range} {wResCfg wResBase : DecodedWrite} {dirU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hDS : decodeResStage ws isNe dst c w th "result port" = .ok dstStage?) :
    dirU ≠ 1 → ∀ r wResRow, dstStage? = some r →
      ws.find? (fun w => w.byteAddr == regResRowStride) = some wResRow →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + th * wResRow.value.toNat := by
  intro hDirNe1 r wResRow hr hfRR
  obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
    decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
  rw [hfResB] at hfB'; cases hfB'
  obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
  rw [hfRR] at hfR'; cases hfR'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Non-direct result stage-range bound for `decodeResStage` (64-byte aligned staging extent). -/
theorem decodeResStage_l2_nondir_bounds_align64 {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {dstStage? : Option L2Range} {wResCfg wResBase : DecodedWrite} {dirU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hDS : decodeResStage ws isNe dst c w th "result port" = .ok dstStage?) :
    dirU ≠ 1 → ∀ r wResRow, dstStage? = some r →
      ws.find? (fun w => w.byteAddr == regResRowStride) = some wResRow →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + alignUp (th * wResRow.value.toNat) 64 := by
  intro hDirNe1 r wResRow hr hfRR
  obtain ⟨hLo, hHi⟩ := decodeResStage_l2_nondir_bounds hfResCfg hDirU hfResB hDS hDirNe1 r wResRow hr hfRR
  exact ⟨hLo, Nat.le_trans hHi (Nat.add_le_add_left (alignUp64_ge_mf _) _)⟩

/-- Peel a standard `src1` L2/staging access block against an opaque continuation `k`,
parameterized over the verified L2 row stride (`l2RowBytes`) and staging byte extent (`stgBytes`). -/
theorem vL2Src1_step
    {ws : Array DecodedWrite} {t c h w l2RowBytes stgBytes : Nat}
    {m1V : UInt32} {src : MemRegion} {srcStage? : Option L2Range}
    {wSrc1Base wSrc1Chs wSrc1Row : DecodedWrite}
    {l2Accs0 : Array VerifiedL2Access}
    {mL2B : Except String Unit} {mStage1 mStage2 : Except String DecodedWrite}
    {cL2_1 : Bool} {eL2_1 eL2_2 eStg1 eStg2 eStg3 : String}
    {cStg1 cStg2 cStg3 : DecodedWrite → DecodedWrite → Bool}
    {k : Unit → Array VerifiedL2Access → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hfS1B : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wSrc1Base)
    (hfS1C : ws.find? (fun x => x.byteAddr == regSrc1ChanStride) = some wSrc1Chs)
    (hfS1R : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wSrc1Row)
    (hS1L2Ex : m1V = portModeL2 →
      src.target = .l2 ∧ src.port.layout = .hcw ∧
      ∃ wB wC wR,
        ws.find? (fun w => w.byteAddr == regSrc1Base) = some wB ∧
        ws.find? (fun w => w.byteAddr == regSrc1ChanStride) = some wC ∧
        ws.find? (fun w => w.byteAddr == regSrc1RowStride) = some wR ∧
        src.port.base = wB.value.toNat ∧
        src.port.chanStride = wC.value.toNat ∧
        src.port.rowStride = wR.value.toNat)
    (hS1DmaNe : m1V ≠ portModeL2 → src.target ≠ .l2)
    (hStgNone : src.target = .l2 → srcStage? = none)
    (hStgSome : ∀ r, srcStage? = some r →
      r.lo = wSrc1Base.value.toNat ∧ r.hi ≤ wSrc1Base.value.toNat + stgBytes)
    (hVer :
      (let s1L2B := wSrc1Base.value.toNat
       if (m1V == portModeL2) = true then
         mL2B >>= fun _ =>
         let tail1 :=
           let tail2 :=
             k () (l2Accs0.push
               { lo := s1L2B
                 hi := s1L2B + alignUp (h * l2RowBytes) 64
                 isWrite := false, role := .src1L2 })
           if (wSrc1Row.value.toNat != l2RowBytes) = true then
             (throw eL2_2 : Except String Unit) >>= fun _ => tail2
           else tail2
         if cL2_1 = true then (throw eL2_1 : Except String Unit) >>= fun _ => tail1 else tail1
       else
         mStage1 >>= fun w1 =>
         mStage2 >>= fun w2 =>
         let tail1 :=
           let tail2 :=
             let tail3 :=
               k () (l2Accs0.push
                 { lo := s1L2B
                   hi := s1L2B + stgBytes
                   isWrite := true, role := .src1Stage })
             if cStg3 w1 w2 = true then (throw eStg3 : Except String Unit) >>= fun _ => tail3 else tail3
           if cStg2 w1 w2 = true then (throw eStg2 : Except String Unit) >>= fun _ => tail2 else tail2
         if cStg1 w1 w2 = true then (throw eStg1 : Except String Unit) >>= fun _ => tail1 else tail1) = .ok fp) :
    ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent c h w ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      k () l2_1 = .ok fp := by
  cases hL2 : (m1V == portModeL2) with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨hRowEq, hVer⟩ := ex_throw_ite hVer
    have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
    rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
    have hRowVal : wSrc1Row.value.toNat = l2RowBytes := bne_eq_false_iff_eq.mp hRowEq
    refine ⟨_, ?_, ?_, hVer⟩
    · intro _
      refine ⟨_, mem_toList_push_right _ _, trivial, by simp [hB], ?_⟩
      rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp
    · intro r hr
      have hNone := hStgNone hTgtL2
      rw [hNone] at hr; cases hr
  | false =>
    simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer
    obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
    have hTgtNe := hS1DmaNe hModeNe
    refine ⟨_, ?_, ?_, hVer⟩
    · intro hEq; exact absurd hEq hTgtNe
    · intro r hr
      obtain ⟨hLo, hHi⟩ := hStgSome r hr
      refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hLo], hHi⟩

/-- Peel a standard `res` L2/direct-stage/non-direct-stage access block against an opaque
continuation `k`, parameterized over direct and non-direct staging byte extents. -/
theorem vL2Res_step
    {ws : Array DecodedWrite} {t c h w directBytes : Nat}
    {nonDirectBytes : DecodedWrite → Nat}
    {resIsL2 direct : Bool} {mResV dirU : UInt32}
    {dst : MemRegion} {dstStage? : Option L2Range}
    {wResBase : DecodedWrite}
    {l2_1 : Array VerifiedL2Access}
    {mL2B : Except String Unit} {mResChs mResRow : Except String DecodedWrite}
    {cL2_1 : DecodedWrite → DecodedWrite → Bool} {eL2_1 eL2_2 : DecodedWrite → DecodedWrite → String}
    {cDma0 : Bool} {eDma0 : String}
    {mDirB : Except String Unit}
    {mND1 mND2 mND3 mND4 : Except String DecodedWrite}
    {cND1 cND2 cND3 : DecodedWrite → DecodedWrite → DecodedWrite → DecodedWrite → Bool}
    {eND1 eND2 eND3 : DecodedWrite → DecodedWrite → DecodedWrite → DecodedWrite → String}
    {k : Unit → Array VerifiedL2Access → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hDirectEq : direct = (dirU == 1))
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hResL2Ex : mResV = portModeL2 →
      dst.target = .l2 ∧ dst.port.layout = .hcw ∧
      ∃ wB wC wR,
        ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
        ws.find? (fun w => w.byteAddr == regResChanStride) = some wC ∧
        ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
        dst.port.base = wB.value.toNat ∧
        dst.port.chanStride = wC.value.toNat ∧
        dst.port.rowStride = wR.value.toNat)
    (hResDmaNe : mResV ≠ portModeL2 → dst.target ≠ .l2)
    (hStgNone : dst.target = .l2 → dstStage? = none)
    (hStgDir : dirU = 1 → ∀ r, dstStage? = some r →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + directBytes)
    (hStgNonDir : dirU ≠ 1 → ∀ r wResRow, dstStage? = some r →
      ws.find? (fun w => w.byteAddr == regResRowStride) = some wResRow →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + nonDirectBytes wResRow)
    (hVer :
      (let resL2B := wResBase.value.toNat
       if resIsL2 = true then do
         let _ ← mL2B
         let wResChs ← mResChs
         let wResRow ← mResRow
         if cL2_1 wResChs wResRow then throw (eL2_1 wResChs wResRow)
         if wResRow.value.toNat != c * (2 * alignUp w 8) then throw (eL2_2 wResChs wResRow)
         k () (l2_1.push
           { lo := resL2B
             hi := resL2B + alignUp (h * (c * (2 * alignUp w 8))) 64
             isWrite := true, role := .resL2 })
       else do
         if cDma0 then throw eDma0
         if direct = true then do
           let _ ← mDirB
           k () (l2_1.push
             { lo := resL2B
               hi := resL2B + directBytes
               isWrite := true, role := .resStage })
         else do
           let w1 ← mND1
           let wResRow ← mND2
           let w3 ← mND3
           let w4 ← mND4
           if cND1 w1 wResRow w3 w4 then throw (eND1 w1 wResRow w3 w4)
           if cND2 w1 wResRow w3 w4 then throw (eND2 w1 wResRow w3 w4)
           if cND3 w1 wResRow w3 w4 then throw (eND3 w1 wResRow w3 w4)
           k () (l2_1.push
             { lo := resL2B
               hi := resL2B + nonDirectBytes wResRow
               isWrite := true, role := .resStage })) = .ok fp)
    (hmResChs : ∀ x, mResChs = .ok x → ws.find? (fun w => w.byteAddr == regResChanStride) = some x)
    (hmResRow : ∀ x, mResRow = .ok x → ws.find? (fun w => w.byteAddr == regResRowStride) = some x)
    (hmND2 : ∀ x, mND2 = .ok x → ws.find? (fun w => w.byteAddr == regResRowStride) = some x) :
    ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent c h w ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      k () l2_2 = .ok fp := by
  cases hL2 : resIsL2 with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨wResChs, hRCW, hVer⟩ := ex_bind_mf hVer
    obtain ⟨wResRow, hRRW, hVer⟩ := ex_bind_mf hVer
    have hfRC := hmResChs _ hRCW
    have hfRR := hmResRow _ hRRW
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨hRowEq, hVer⟩ := ex_throw_ite hVer
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
    rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
    have hRowVal : wResRow.value.toNat = c * (2 * alignUp w 8) := bne_eq_false_iff_eq.mp hRowEq
    refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
    · intro _
      refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hB], ?_⟩
      rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp
    · intro r hr
      have hNone := hStgNone hTgtL2
      rw [hNone] at hr; cases hr
  | false =>
    simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
    have hTgtNe := hResDmaNe hModeNe
    cases hDir : direct with
    | true =>
      simp -zeta only [hDir, ↓reduceIte] at hVer
      obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
      have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨hLo, hHi⟩ := hStgDir hDir1 r hr
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hLo], hHi⟩
    | false =>
      simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨wResRow, hRRW, hVer⟩ := ex_bind_mf hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have hfRR := hmND2 _ hRRW
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨hLo, hHi⟩ := hStgNonDir hDirNe1 r wResRow hr hfRR
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hLo], hHi⟩

/-- Batch-peel 2 sequential `Except String` binds against an opaque continuation `k`. -/
theorem ex_bind_2 {α1 α2 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {k : α1 → α2 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; k x1 x2) = .ok b) :
    ∃ x1 x2, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ k x1 x2 = .ok b := by
  obtain ⟨x1, h1, h⟩ := ex_bind_mf h
  obtain ⟨x2, h2, h⟩ := ex_bind_mf h
  exact ⟨x1, x2, h1, h2, h⟩

/-- Batch-peel 3 sequential `Except String` binds against an opaque continuation `k`,
avoiding quadratic proof-term duplication of the remaining verifier body. -/
theorem ex_bind_3 {α1 α2 α3 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {k : α1 → α2 → α3 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; k x1 x2 x3) = .ok b) :
    ∃ x1 x2 x3, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ k x1 x2 x3 = .ok b := by
  obtain ⟨x1, h1, h⟩ := ex_bind_mf h
  obtain ⟨x2, h2, h⟩ := ex_bind_mf h
  obtain ⟨x3, h3, h⟩ := ex_bind_mf h
  exact ⟨x1, x2, x3, h1, h2, h3, h⟩

/-- Batch-peel 4 sequential `Except String` binds against an opaque continuation `k`. -/
theorem ex_bind_4 {α1 α2 α3 α4 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4}
    {k : α1 → α2 → α3 → α4 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; k x1 x2 x3 x4) = .ok b) :
    ∃ x1 x2 x3 x4, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ k x1 x2 x3 x4 = .ok b := by
  obtain ⟨x1, h1, h⟩ := ex_bind_mf h
  obtain ⟨x2, h2, h⟩ := ex_bind_mf h
  obtain ⟨x3, h3, h⟩ := ex_bind_mf h
  obtain ⟨x4, h4, h⟩ := ex_bind_mf h
  exact ⟨x1, x2, x3, x4, h1, h2, h3, h4, h⟩

/-- Batch-peel 5 sequential `Except String` binds against an opaque continuation `k`. -/
theorem ex_bind_5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4}
    {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; k x1 x2 x3 x4 x5) = .ok b) :
    ∃ x1 x2 x3 x4 x5, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ k x1 x2 x3 x4 x5 = .ok b := by
  obtain ⟨x1, h1, h⟩ := ex_bind_mf h
  obtain ⟨x2, h2, h⟩ := ex_bind_mf h
  obtain ⟨x3, h3, h⟩ := ex_bind_mf h
  obtain ⟨x4, h4, h⟩ := ex_bind_mf h
  obtain ⟨x5, h5, h⟩ := ex_bind_mf h
  exact ⟨x1, x2, x3, x4, x5, h1, h2, h3, h4, h5, h⟩

/-- Batch-peel 6 sequential `Except String` binds against an opaque continuation `k`. -/
theorem ex_bind_6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4}
    {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {k : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; let x6 ← m6 x1 x2 x3 x4 x5; k x1 x2 x3 x4 x5 x6) = .ok b) :
    ∃ x1 x2 x3 x4 x5 x6, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ m6 x1 x2 x3 x4 x5 = .ok x6 ∧ k x1 x2 x3 x4 x5 x6 = .ok b := by
  obtain ⟨x1, h1, h⟩ := ex_bind_mf h
  obtain ⟨x2, h2, h⟩ := ex_bind_mf h
  obtain ⟨x3, h3, h⟩ := ex_bind_mf h
  obtain ⟨x4, h4, h⟩ := ex_bind_mf h
  obtain ⟨x5, h5, h⟩ := ex_bind_mf h
  obtain ⟨x6, h6, h⟩ := ex_bind_mf h
  exact ⟨x1, x2, x3, x4, x5, x6, h1, h2, h3, h4, h5, h6, h⟩

/-- Batch-peel 2 sequential `if c then throw e` guards against an opaque continuation `k`. -/
theorem ex_throw_ite_2 {β : Type} {c1 c2 : Bool} {e1 e2 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := ex_throw_ite h
  have ⟨h2, h⟩ := ex_throw_ite h
  exact ⟨h1, h2, h⟩

/-- Batch-peel 3 sequential `if c then throw e` guards against an opaque continuation `k`. -/
theorem ex_throw_ite_3 {β : Type} {c1 c2 c3 : Bool} {e1 e2 e3 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := ex_throw_ite h
  have ⟨h2, h⟩ := ex_throw_ite h
  have ⟨h3, h⟩ := ex_throw_ite h
  exact ⟨h1, h2, h3, h⟩

/-- Batch-peel 4 sequential `if c then throw e` guards against an opaque continuation `k`. -/
theorem ex_throw_ite_4 {β : Type} {c1 c2 c3 c4 : Bool} {e1 e2 e3 e4 : String} {k : Except String β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      if c4 then throw e4
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false ∧ k = .ok b := by
  have ⟨h1, h⟩ := ex_throw_ite h
  have ⟨h2, h⟩ := ex_throw_ite h
  have ⟨h3, h⟩ := ex_throw_ite h
  have ⟨h4, h⟩ := ex_throw_ite h
  exact ⟨h1, h2, h3, h4, h⟩

end Vane.Proofs.V2
