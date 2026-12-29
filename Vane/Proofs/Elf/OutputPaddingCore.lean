module

import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
public import Vane.Backend.ValidateDag
public import Vane.Proofs.BackendDag.Core.MemPort
import Vane.Proofs.MachinePortHelpers.Arith

public section

/-!
# HWX Output Row-Padding Cleanliness — Core Lemmas (`Vane.Proofs.Elf.OutputPaddingCore`)

Proves that every HWX task validated by `Vane.Backend.ValidateDag` / `ValidateStripDag` /
`Validate2DStripDag` / `ValidateWStripDag` writes `none` into all row-padding cells
`xb ∈ [2 * w, alignUp (2 * w) 64)` of its own destination region and never writes `some _`
into any cell outside its active coordinates, plus all preservation and zero-copy view
transfer lemmas.
-/

namespace Vane.Proofs.Elf.OutputPadding

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.TaskStream
open Vane.Verify
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Proofs
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Core Predicates
-- ============================================================================

/-- `st.outputs` contains exactly one output surface matching `out0`. -/
@[expose] def OutSingle (out0 : ValidatedSurface) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)]

/-- Every row-padding cell `xb ∈ [2 * d.w, alignUp (2 * d.w) 64)` of `(reg, d)` inside
    `out0` holds `none` in `st.outputs`. Vacuously true when `reg` does not target `out0`. -/
@[expose] def CleanRowPadding (out0 : ValidatedSurface) (reg : MemRegion) (d : TensorDims)
    (st : ProgState) : Prop :=
  ∀ sp, reg.target = .outputSurf out0.sect.addr sp →
    reg.port.layout = .chw →
    ∀ y, st.outputs = #[(out0, y)] →
      ∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < alignUp (2 * d.w) 64 → xb % 2 = 0 →
        y.getD ((reg.port.base + ch * reg.port.chanStride + r * reg.port.rowStride + xb) / 2) none = none

/-- Single-task output-surface write contract for `st ↦ st'` writing `(dst, d)`. -/
@[expose] def OutWriteStep (out0 : ValidatedSurface) (dst : MemRegion) (d : TensorDims)
    (st st' : ProgState) : Prop :=
  RegionValid dst d ∧
  ((∀ sp, dst.target ≠ .outputSurf out0.sect.addr sp) → st'.outputs = st.outputs) ∧
  (∀ sp, dst.target = .outputSurf out0.sect.addr sp →
    dst.port.layout = .chw ∧
    ∀ y, st.outputs = #[(out0, y)] →
      ∃ y', st'.outputs = #[(out0, y')] ∧
        (∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < alignUp (2 * d.w) 64 → xb % 2 = 0 →
          y'.getD ((dst.port.base + ch * dst.port.chanStride + r * dst.port.rowStride + xb) / 2) none = none) ∧
        (∀ b, b % 2 = 0 → dst.port.coordOf d.c d.h d.w b = none →
          y'.getD (b / 2) none = none ∨ y'.getD (b / 2) none = y.getD (b / 2) none))

/-- Live-map cleanliness invariant for `validateMultiDagHwx`. -/
@[expose] def LiveCleanPad (out0 : ValidatedSurface) (loc : LiveLocMap) (st : ProgState) : Prop :=
  OutSingle out0 st ∧
  ∀ v reg d n, (v, reg, d, n) ∈ loc → RegionValid reg d ∧ CleanRowPadding out0 reg d st

/-- All packed output slots in `allOuts` have clean row padding in `st.outputs`. -/
@[expose] def AllSlotsCleanPad (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (st : ProgState) : Prop :=
  OutSingle out0 st ∧
  ∀ oi (hoi : oi < allOuts.size),
    let d := allOuts[oi].dims
    CleanRowPadding out0 (outputSurfRegionAt out0 d (packedOutOffset allOuts oi)) d st

-- ============================================================================
-- 2. Arithmetic & Geometry Helpers
-- ============================================================================

theorem surfRow_eq (d : TensorDims) : surfRow d = alignUp (2 * d.w) 64 := rfl

theorem surfRow_dvd64 (d : TensorDims) : surfRow d % 64 = 0 := alignUp64_dvd (2 * d.w)

theorem surfPlane_dvd64 (d : TensorDims) : surfPlane d % 64 = 0 := by
  unfold surfPlane; rw [Nat.mul_mod, surfRow_dvd64 d]; simp

theorem surfSpan_dvd64 (d : TensorDims) : surfSpan d % 64 = 0 := by
  unfold surfSpan; rw [Nat.mul_mod, surfPlane_dvd64 d]; simp

theorem alignUp64_add_left {a b : Nat} (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  unfold alignUp
  have h64 : (64 == 0) = false := rfl
  simp only [h64, Bool.false_eq_true, ↓reduceIte]
  have hmod : (a + b) % 64 = b % 64 := by omega
  rw [hmod]
  split <;> omega

theorem packedOutOffset_go_dvd64 (allOuts : Array DagAneOutput) (oi : Nat) :
    ∀ (j acc : Nat), acc % 64 = 0 → packedOutOffset.go allOuts oi j acc % 64 = 0 := by
  intro j
  induction hrem : min oi allOuts.size - j generalizing j with
  | zero =>
    intro acc hacc
    unfold packedOutOffset.go
    have hge : ¬ (j < min oi allOuts.size) := by omega
    simp [hge, hacc]
  | succ k ih =>
    intro acc hacc
    unfold packedOutOffset.go
    have hlt : j < min oi allOuts.size := by omega
    simp only [hlt, ↓reduceDIte]
    apply ih (j + 1) (by omega)
    have hs := surfSpan_dvd64 (allOuts[j]'(Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _))).dims
    omega

theorem packedOutOffset_dvd64 (allOuts : Array DagAneOutput) (oi : Nat) :
    packedOutOffset allOuts oi % 64 = 0 :=
  packedOutOffset_go_dvd64 allOuts oi 0 0 rfl

theorem packedOutOffset_step (allOuts : Array DagAneOutput) {oi : Nat} (hoi : oi < allOuts.size) :
    packedOutOffset allOuts (oi + 1) =
      packedOutOffset allOuts oi + surfSpan allOuts[oi].dims := by
  unfold packedOutOffset
  suffices h : ∀ (j acc : Nat), j ≤ oi →
      packedOutOffset.go allOuts (oi + 1) j acc =
        packedOutOffset.go allOuts oi j acc + surfSpan allOuts[oi].dims from
    h 0 0 (Nat.zero_le _)
  intro j
  induction hrem : oi - j generalizing j with
  | zero =>
    intro acc hle
    have hjEq : j = oi := by omega
    subst hjEq
    unfold packedOutOffset.go
    have hlt1 : j < min (j + 1) allOuts.size := by omega
    have hge0 : ¬ (j < min j allOuts.size) := by omega
    simp only [hlt1, hge0, ↓reduceDIte]
    unfold packedOutOffset.go
    have hge1 : ¬ (j + 1 < min (j + 1) allOuts.size) := by omega
    simp [hge1]
  | succ k ih =>
    intro acc hle
    have hlt0 : j < min oi allOuts.size := by omega
    have hlt1 : j < min (oi + 1) allOuts.size := by omega
    rw [packedOutOffset.go, packedOutOffset.go]
    simp only [hlt0, hlt1, ↓reduceDIte]
    exact ih (j + 1) (by omega) _ (by omega)

theorem packedOutOffset_mono (allOuts : Array DagAneOutput) {i j : Nat}
    (hij : i < j) (hj : j ≤ allOuts.size) :
    packedOutOffset allOuts i + surfSpan (allOuts[i]'(by omega)).dims ≤
      packedOutOffset allOuts j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hk : k < allOuts.size := by omega
    rw [packedOutOffset_step allOuts hk]
    by_cases heq : i = k
    · subst heq; omega
    · have hlt : i < k := by omega
      have h1 := ih hlt (by omega)
      omega

theorem regionValid_canonChw (tgt : MemTarget) (base : Nat) (d : TensorDims)
    (hb64 : base % 64 = 0) (hc : 0 < d.c) (hh : 0 < d.h) (hw : 0 < d.w) :
    RegionValid ({ target := tgt, port := { layout := .chw, base := base, chanStride := surfPlane d, rowStride := surfRow d } } : MemRegion) d := by
  refine ⟨hc, hh, hw, ?_⟩
  unfold memPortStridesOk
  dsimp only []
  exact ⟨hb64, surfRow_dvd64 d, surfPlane_dvd64 d, alignUp64_ge (2 * d.w), Nat.le_refl _⟩

theorem memPort_chw_pad_lt_extent {p : MemPort} {c h w ch r xb : Nat}
    (hs : memPortStridesOk p c h w) (hlay : p.layout = .chw)
    (hch : ch < c) (hr : r < h) (hxb : xb < alignUp (2 * w) 64) :
    ch * p.chanStride + r * p.rowStride + xb < p.extent c h w := by
  unfold MemPort.extent memPortStridesOk at *
  rw [hlay] at hs ⊢; dsimp only [] at hs ⊢
  rcases hs with ⟨_, hrow64, hch64, _, _⟩
  have hA64 : ((h - 1) * p.rowStride + (c - 1) * p.chanStride) % 64 = 0 := by
    have h1 : ((h - 1) * p.rowStride) % 64 = 0 := by
      rw [Nat.mul_mod, hrow64, Nat.mul_zero, Nat.zero_mod]
    have h2 : ((c - 1) * p.chanStride) % 64 = 0 := by
      rw [Nat.mul_mod, hch64, Nat.mul_zero, Nat.zero_mod]
    omega
  have heq : alignUp (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride) 64 =
      (h - 1) * p.rowStride + (c - 1) * p.chanStride + alignUp (2 * w) 64 := by
    rw [show 2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride =
        ((h - 1) * p.rowStride + (c - 1) * p.chanStride) + 2 * w by omega]
    exact alignUp64_add_left hA64
  rw [heq]
  have h1 : ch * p.chanStride ≤ (c - 1) * p.chanStride := Nat.mul_le_mul_right _ (by omega)
  have h2 : r * p.rowStride ≤ (h - 1) * p.rowStride := Nat.mul_le_mul_right _ (by omega)
  omega

theorem memPort_chw_pad_coordOf_none {p : MemPort} {c h w ch r xb : Nat}
    (hs : memPortStridesOk p c h w) (hlay : p.layout = .chw)
    (_hch : ch < c) (hr : r < h) (hxbLo : 2 * w ≤ xb) (hxbHi : xb < alignUp (2 * w) 64) :
    p.coordOf c h w (p.base + ch * p.chanStride + r * p.rowStride + xb) = none := by
  unfold MemPort.coordOf memPortStridesOk at *
  rw [hlay] at hs ⊢; dsimp only [] at hs ⊢
  rcases hs with ⟨_, hrow64, _, hrow, hchan⟩
  have hrow64Ge : alignUp (2 * w) 64 ≤ p.rowStride := alignUp64_le_of_le_dvd hrow hrow64
  have hxbR : xb < p.rowStride := Nat.lt_of_lt_of_le hxbHi hrow64Ge
  have hge : ¬ (p.base + ch * p.chanStride + r * p.rowStride + xb < p.base) := by omega
  have hsub : p.base + ch * p.chanStride + r * p.rowStride + xb - p.base =
      ch * p.chanStride + (r * p.rowStride + xb) := by omega
  simp only [hge, ↓reduceIte, hsub]
  have hinner : r * p.rowStride + xb < p.chanStride :=
    Nat.lt_of_lt_of_le (mul_add_lt_mul hr hxbR) hchan
  rcases div_mod_linear (a := ch) hinner with ⟨_, hmC⟩
  rcases div_mod_linear (a := r) hxbR with ⟨_, hmR⟩
  rw [hmC, hmR]
  have hnot : ¬ (xb / 2 < w) := by omega
  simp [hnot]

theorem memPort_chw_pad_inWrittenRow {p : MemPort} {c h w ch r xb : Nat}
    (hs : memPortStridesOk p c h w) (hlay : p.layout = .chw)
    (hch : ch < c) (hr : r < h) (hxbHi : xb < alignUp (2 * w) 64) :
    p.inWrittenRow c h w (p.extent c h w)
      (p.base + ch * p.chanStride + r * p.rowStride + xb) = true := by
  have hlt := memPort_chw_pad_lt_extent hs hlay hch hr hxbHi
  unfold MemPort.inWrittenRow memPortStridesOk at *
  rw [hlay] at hs ⊢; dsimp only [] at hs ⊢
  rcases hs with ⟨_, hrow64, _, hrow, hchan⟩
  have hrow64Ge : alignUp (2 * w) 64 ≤ p.rowStride := alignUp64_le_of_le_dvd hrow hrow64
  have hxbR : xb < p.rowStride := Nat.lt_of_lt_of_le hxbHi hrow64Ge
  have hnot1 : (p.base + ch * p.chanStride + r * p.rowStride + xb < p.base) = false := by
    simp; omega
  have hnot2 : (p.base + ch * p.chanStride + r * p.rowStride + xb >= p.base + p.extent c h w) = false := by
    simp; omega
  have hsub : p.base + ch * p.chanStride + r * p.rowStride + xb - p.base =
      ch * p.chanStride + (r * p.rowStride + xb) := by omega
  simp only [hnot1, hnot2, Bool.false_eq_true, hsub]
  dsimp only [Bool.or]
  have hinner : r * p.rowStride + xb < p.chanStride :=
    Nat.lt_of_lt_of_le (mul_add_lt_mul hr hxbR) hchan
  rcases div_mod_linear (a := ch) hinner with ⟨hdC, hmC⟩
  rcases div_mod_linear (a := r) hxbR with ⟨hdR, hmR⟩
  rw [hdC, hmC, hdR, hmR]
  simp [hch, hr, hxbHi]

-- ============================================================================
-- 3. All 4 Hardware Writers → `OutWriteStep`
-- ============================================================================

-- 3a. `writeRegion` / `ProgState.writeBuf`

theorem writeRegion_pad_none (buf : Surface UInt16) {p : MemPort} {c h w ch r xb : Nat}
    (hs : memPortStridesOk p c h w) (hlay : p.layout = .chw)
    (hch : ch < c) (hr : r < h) (hxbLo : 2 * w ≤ xb) (hxbHi : xb < alignUp (2 * w) 64)
    (hxbEv : xb % 2 = 0) (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD
      ((p.base + ch * p.chanStride + r * p.rowStride + xb) / 2) none = none := by
  have hbEv : (p.base + ch * p.chanStride + r * p.rowStride + xb) % 2 = 0 := by
    unfold memPortStridesOk at hs; rw [hlay] at hs
    rcases hs with ⟨hb64, hr64, hc64, _, _⟩
    have h1 : (ch * p.chanStride) % 2 = 0 := by rw [Nat.mul_mod, show p.chanStride % 2 = 0 by omega]; simp
    have h2 : (r * p.rowStride) % 2 = 0 := by rw [Nat.mul_mod, show p.rowStride % 2 = 0 by omega]; simp
    omega
  rw [Array.getD_eq_getD_getElem?]
  unfold writeRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv,
      memPort_chw_pad_coordOf_none hs hlay hch hr hxbLo hxbHi,
      memPort_chw_pad_inWrittenRow hs hlay hch hr hxbHi, ↓reduceIte]
  · rfl

theorem writeRegion_coordOf_none (buf : Surface UInt16) {p : MemPort} {c h w ext b : Nat}
    (hbEv : b % 2 = 0) (hCoord : p.coordOf c h w b = none)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w ext val).getD (b / 2) none = none ∨
    (writeRegion buf p c h w ext val).getD (b / 2) none = buf.getD (b / 2) none := by
  rw [Array.getD_eq_getD_getElem?]
  unfold writeRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv, hCoord]
    cases p.inWrittenRow c h w ext b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem writeBuf_outWriteStep {out0 : ValidatedSurface} {dst : MemRegion} {d : TensorDims}
    {st st' : ProgState} {val : Nat → Nat → Nat → Option UInt16}
    (hValid : RegionValid dst d)
    (hOut0 : ∀ addr sp, dst.target = .outputSurf addr sp → addr = out0.sect.addr)
    (hChw : ∀ sp, dst.target = .outputSurf out0.sect.addr sp → dst.port.layout = .chw)
    (hEq : st.writeBuf dst.target dst.port d.c d.h d.w val = .ok st') :
    OutWriteStep out0 dst d st st' := by
  refine ⟨hValid, ?_, ?_⟩
  · intro hNe
    unfold ProgState.writeBuf at hEq
    cases ht : dst.target with
    | inputSurf _ _ => rw [ht] at hEq; cases hEq
    | l2 => rw [ht] at hEq; cases hEq; rfl
    | scratch _ => rw [ht] at hEq; cases hEq; rfl
    | outputSurf addr sp =>
      have ha := hOut0 addr sp ht
      exact absurd (ha ▸ ht) (hNe sp)
  · intro sp ht
    refine ⟨hChw sp ht, fun y hy => ?_⟩
    unfold ProgState.writeBuf at hEq
    rw [ht, hy] at hEq
    have hany : (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
        (fun q => q.1.sect.addr == out0.sect.addr) = true := by simp
    simp only [hany, ↓reduceIte, Except.ok.injEq] at hEq
    have hst' : st'.outputs = #[(out0, writeRegion y dst.port d.c d.h d.w
        (dst.port.extent d.c d.h d.w) val)] := by
      rw [← hEq]; simp
    refine ⟨_, hst', ?_, ?_⟩
    · intro ch r xb hch hr hxbLo hxbHi hxbEv
      exact writeRegion_pad_none y hValid.2.2.2 (hChw sp ht) hch hr hxbLo hxbHi hxbEv val
    · intro b hbEv hCoord
      exact writeRegion_coordOf_none y hbEv hCoord val

theorem outWriteStep_with_l2 {out0 : ValidatedSurface} {dst : MemRegion} {d : TensorDims}
    {st st' : ProgState} {l2' : Surface UInt16}
    (h : OutWriteStep out0 dst d st st') :
    OutWriteStep out0 dst d st { st' with l2 := l2' } := h

-- 3b. `writePeRedDstRegion` / `ProgState.writePeRedBuf`

theorem writePeRedDstRegion_coordOf_none (buf : Surface UInt16) {p : PeRedDstPort} {sN sC ext b : Nat}
    (hbEv : b % 2 = 0) (hCoord : p.coordOf sN sC b = none)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC ext val).getD (b / 2) none = none ∨
    (writePeRedDstRegion buf p sN sC ext val).getD (b / 2) none = buf.getD (b / 2) none := by
  rw [Array.getD_eq_getD_getElem?]
  unfold writePeRedDstRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv, hCoord]
    cases p.inWrittenRow sN sC b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem writePeRedDstRegion_pad_none (buf : Surface UInt16) {p : PeRedDstPort} {sN sC ext b : Nat}
    (hbEv : b % 2 = 0) (hCoord : p.coordOf sN sC b = none) (hRow : p.inWrittenRow sN sC b = true)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC ext val).getD (b / 2) none = none := by
  rw [Array.getD_eq_getD_getElem?]
  unfold writePeRedDstRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv, hCoord, hRow, ↓reduceIte]
  · rfl

theorem peRed_dma_coordOf_and_pad {p : PeRedDstPort} {d : TensorDims} {sN sC : Nat}
    (hDma : p.isL2 = false) (hb64 : p.base % 64 = 0)
    (hc : 0 < d.c) (hh : 0 < d.h) (hw : d.w = 1)
    (hCase : (sN = 1 ∧ sC = 1 ∧ d.c = 1 ∧ d.h = 1) ∨
             (sN = 1 ∧ sC = d.c ∧ d.h = 1 ∧ (sC = 1 ∨ p.cStride = 64)) ∨
             (sN = 1 ∧ sC = d.h ∧ d.c = 1 ∧ (sC = 1 ∨ p.cStride = 64)) ∨
             (sN = d.h ∧ sC = d.c ∧ 1 < d.c ∧ (sN = 1 ∨ p.nStride = 64) ∧ p.cStride = d.h * 64)) :
    let dstReg : MemRegion := { target := p.target, port := { layout := .chw, base := p.base, chanStride := surfPlane d, rowStride := surfRow d } }
    (∀ ch r xb, ch < d.c → r < d.h → 2 ≤ xb → xb < 64 →
      let b := dstReg.port.base + ch * dstReg.port.chanStride + r * dstReg.port.rowStride + xb
      p.coordOf sN sC b = none ∧ p.inWrittenRow sN sC b = true) ∧
    (∀ b, dstReg.port.coordOf d.c d.h d.w b = none → p.coordOf sN sC b = none) := by
  have hsr : surfRow d = 64 := by rw [surfRow_eq, hw]; rfl
  have hsp : surfPlane d = d.h * 64 := by unfold surfPlane; rw [hsr]
  dsimp only []
  have hvalid := regionValid_canonChw p.target p.base d hb64 hc hh (by omega)
  constructor
  · intro ch r xb hch hr hxbLo hxbHi
    rw [hsr, hsp]
    have hge : ¬ (p.base + ch * (d.h * 64) + r * 64 + xb < p.base) := by omega
    have hsub : p.base + ch * (d.h * 64) + r * 64 + xb - p.base = ch * (d.h * 64) + r * 64 + xb := by omega
    rcases hCase with ⟨rfl, rfl, hdc, hdh⟩ | ⟨rfl, rfl, hdh, hcs⟩ | ⟨rfl, rfl, hdc, hcs⟩ | ⟨rfl, rfl, hdc1, hns, hcs⟩
    · have hch0 : ch = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hch0; subst hr0
      unfold PeRedDstPort.coordOf PeRedDstPort.inWrittenRow
      simp [hDma]; omega
    · have hr0 : r = 0 := by omega
      subst hr0
      by_cases h1 : d.c = 1
      · have hch0 : ch = 0 := by omega
        subst hch0
        unfold PeRedDstPort.coordOf PeRedDstPort.inWrittenRow
        simp [h1, hDma]; omega
      · have hcs' : p.cStride = 64 := hcs.resolve_left h1
        have hsc1 : (d.c == 1) = false := by simp [h1]
        have hge' : ¬ (p.base + ch * 64 + xb < p.base) := by omega
        have hsub' : p.base + ch * 64 + xb - p.base = ch * 64 + xb := by omega
        rw [hdh, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        unfold PeRedDstPort.coordOf PeRedDstPort.inWrittenRow
        simp only [hDma, hge', ↓reduceIte, beq_self_eq_true, hsc1, Bool.true_and,
          Bool.false_eq_true, hcs', hsub']
        rcases div_mod_linear (a := ch) hxbHi with ⟨hdC, hmC⟩
        rw [hdC, hmC]
        simp [hch, hxbHi]; omega
    · have hch0 : ch = 0 := by omega
      subst hch0
      by_cases h1 : d.h = 1
      · have hr0 : r = 0 := by omega
        subst hr0
        unfold PeRedDstPort.coordOf PeRedDstPort.inWrittenRow
        simp [h1, hDma]; omega
      · have hcs' : p.cStride = 64 := hcs.resolve_left h1
        have hsc1 : (d.h == 1) = false := by simp [h1]
        have hge' : ¬ (p.base + r * 64 + xb < p.base) := by omega
        have hsub' : p.base + r * 64 + xb - p.base = r * 64 + xb := by omega
        rw [Nat.zero_mul, Nat.add_zero]
        unfold PeRedDstPort.coordOf PeRedDstPort.inWrittenRow
        simp only [hDma, hge', ↓reduceIte, beq_self_eq_true, hsc1, Bool.true_and,
          Bool.false_eq_true, hcs', hsub']
        rcases div_mod_linear (a := r) hxbHi with ⟨hdR, hmR⟩
        rw [hdR, hmR]
        simp [hr, hxbHi]; omega
    · have hsc1 : (d.c == 1) = false := by simp; omega
      by_cases hh1 : d.h = 1
      · have hr0 : r = 0 := by omega
        subst hr0
        have hge' : ¬ (p.base + ch * 64 + xb < p.base) := by omega
        have hsub' : p.base + ch * 64 + xb - p.base = ch * 64 + xb := by omega
        rw [hh1, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        unfold PeRedDstPort.coordOf PeRedDstPort.inWrittenRow
        simp only [hDma, hge', ↓reduceIte, hh1, hsc1, Bool.and_false, Bool.false_eq_true,
          beq_self_eq_true, hcs, Nat.one_mul, hsub']
        rcases div_mod_linear (a := ch) hxbHi with ⟨hdC, hmC⟩
        rw [hdC, hmC]
        simp [hch, hxbHi]; omega
      · have hns' : p.nStride = 64 := hns.resolve_left hh1
        have hsn1 : (d.h == 1) = false := by simp [hh1]
        have hgeSt : (d.h * 64 ≥ d.h * 64) := Nat.le_refl _
        unfold PeRedDstPort.coordOf PeRedDstPort.inWrittenRow
        simp only [hDma, hge, ↓reduceIte, hsn1, hsc1, Bool.and_false, Bool.false_eq_true,
          hcs, hns', hgeSt, hsub]
        have hinner : r * 64 + xb < d.h * 64 := mul_add_lt_mul hr hxbHi
        rw [Nat.add_assoc (ch * (d.h * 64))]
        rcases div_mod_linear (a := ch) hinner with ⟨hdC, hmC⟩
        rcases div_mod_linear (a := r) hxbHi with ⟨hdR, hmR⟩
        rw [hdC, hmC, hdR, hmR]
        simp [hch, hr, hxbHi]; omega
  · intro b hNone
    cases hEq : p.coordOf sN sC b with
    | none => rfl
    | some nc =>
      rcases nc with ⟨ni, ci⟩
      -- Show `b` equals `dstReg.port.offset ch r 0` for valid `(ch, r)`, contradicting `hNone`
      exfalso
      have hHit : ∃ ch r, ch < d.c ∧ r < d.h ∧
          b = p.base + ch * surfPlane d + r * surfRow d + 2 * 0 := by
        rw [hsr, hsp]
        unfold PeRedDstPort.coordOf at hEq
        split at hEq
        · cases hEq
        · rename_i hge
          rcases hCase with ⟨rfl, rfl, hdc, hdh⟩ | ⟨rfl, rfl, hdh, hcs⟩ | ⟨rfl, rfl, hdc, hcs⟩ | ⟨rfl, rfl, hdc1, hns, hcs⟩
          · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hEq
            split at hEq
            · rename_i hbEq; have := beq_iff_eq.mp hbEq; exact ⟨0, 0, by omega, by omega, by omega⟩
            · cases hEq
          · by_cases h1 : d.c = 1
            · simp only [h1, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hEq
              split at hEq
              · rename_i hbEq; have := beq_iff_eq.mp hbEq; exact ⟨0, 0, by omega, by omega, by omega⟩
              · cases hEq
            · have hcs' : p.cStride = 64 := hcs.resolve_left h1
              have hsc1 : (d.c == 1) = false := by simp [h1]
              simp only [beq_self_eq_true, hsc1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcs'] at hEq
              split at hEq
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                refine ⟨(b - p.base) / 64, 0, hcond.1, by omega, ?_⟩
                rw [hdh, Nat.one_mul]; omega
              · cases hEq
          · by_cases h1 : d.h = 1
            · simp only [h1, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hEq
              split at hEq
              · rename_i hbEq; have := beq_iff_eq.mp hbEq; exact ⟨0, 0, by omega, by omega, by omega⟩
              · cases hEq
            · have hcs' : p.cStride = 64 := hcs.resolve_left h1
              have hsc1 : (d.h == 1) = false := by simp [h1]
              simp only [beq_self_eq_true, hsc1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcs'] at hEq
              split at hEq
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                refine ⟨0, (b - p.base) / 64, by omega, hcond.1, ?_⟩
                omega
              · cases hEq
          · have hsc1 : (d.c == 1) = false := by simp; omega
            by_cases hh1 : d.h = 1
            · simp only [hh1, beq_self_eq_true, hsc1, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, hcs, Nat.one_mul] at hEq
              split at hEq
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                refine ⟨(b - p.base) / 64, 0, hcond.1, by omega, ?_⟩
                rw [hh1, Nat.one_mul]; omega
              · cases hEq
            · have hns' : p.nStride = 64 := hns.resolve_left hh1
              have hsn1 : (d.h == 1) = false := by simp [hh1]
              have hgeSt : (d.h * 64 ≥ d.h * 64) := Nat.le_refl _
              simp only [hsn1, hsc1, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                hcs, hns', hgeSt] at hEq
              split at hEq
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨hnLt, hcLt⟩, hrem0⟩
                refine ⟨(b - p.base) / (d.h * 64), (b - p.base) % (d.h * 64) / 64, hcLt, hnLt, ?_⟩
                have hdiv1 : (b - p.base) / (d.h * 64) * (d.h * 64) + (b - p.base) % (d.h * 64) = b - p.base := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
                have hdiv2 : (b - p.base) % (d.h * 64) / 64 * 64 + (b - p.base) % (d.h * 64) % 64 =
                    (b - p.base) % (d.h * 64) := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
                omega
              · cases hEq
      rcases hHit with ⟨ch, r, hch, hr, hbEq⟩
      have hOff := memPort_coordOf_offset hvalid.2.2.2 hch hr (by omega : 0 < d.w)
      have hEqOff : ({ layout := .chw, base := p.base, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset ch r 0 = b := by
        unfold MemPort.offset; dsimp only []; omega
      rw [hEqOff, hNone] at hOff
      cases hOff

-- 3c. `writeNeViewDstRegion` / `ProgState.writeNeViewBuf`

private theorem decodeAxis_mul_add {d s v rem : Nat} (hv : v < d) (hrem : rem < s) :
    decodeAxis d s (v * s + rem) = (v, rem) := by
  unfold decodeAxis
  by_cases h : d > 1
  · simp only [h, ↓reduceIte]
    rcases div_mod_linear (a := v) hrem with ⟨hd, hm⟩
    exact Prod.ext hd hm
  · have hv0 : v = 0 := by omega
    subst hv0; simp [h]

private theorem decodeAxis_of_le1 {d s rem : Nat} (hd : d ≤ 1) :
    decodeAxis d s rem = (0, rem) := by
  unfold decodeAxis
  have h : ¬ (d > 1) := by omega
  simp [h]

private theorem decode3Axes_inv {rowW da sa db sb dc sc vc vb va xb : Nat}
    (hok : neViewAxisOrderOk rowW da sa db sb dc sc = true)
    (hvc : vc < dc) (hvb : vb < db) (hva : va < da) (hxb : xb < rowW) :
    decode3Axes da sa db sb dc sc (vc * sc + vb * sb + va * sa + xb) = (vc, vb, va, xb) := by
  unfold neViewAxisOrderOk at hok
  dsimp only [] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hokA, hokB⟩, hokC⟩
  have h1 : va * sa + xb < (if da > 1 then da * sa else rowW) := by
    by_cases ha : da > 1
    · simp only [ha, ↓reduceIte]
      have hsa : rowW ≤ sa := hokA.resolve_left (by omega)
      exact mul_add_lt_mul hva (Nat.lt_of_lt_of_le hxb hsa)
    · simp only [ha, ↓reduceIte]
      have hva0 : va = 0 := by omega
      subst hva0; simpa using hxb
  have h2 : vb * sb + (va * sa + xb) < (if db > 1 then db * sb else if da > 1 then da * sa else rowW) := by
    by_cases hb : db > 1
    · simp only [hb, ↓reduceIte]
      have hsb : (if da > 1 then da * sa else rowW) ≤ sb := hokB.resolve_left (by omega)
      exact mul_add_lt_mul hvb (Nat.lt_of_lt_of_le h1 hsb)
    · simp only [hb, ↓reduceIte]
      have hvb0 : vb = 0 := by omega
      subst hvb0; simpa using h1
  unfold decode3Axes
  have hstepC : decodeAxis dc sc (vc * sc + vb * sb + va * sa + xb) =
      (vc, vb * sb + (va * sa + xb)) := by
    by_cases hc : dc > 1
    · have hsc : (if db > 1 then db * sb else if da > 1 then da * sa else rowW) ≤ sc :=
        hokC.resolve_left (by omega)
      rw [show vc * sc + vb * sb + va * sa + xb = vc * sc + (vb * sb + (va * sa + xb)) by omega]
      exact decodeAxis_mul_add hvc (Nat.lt_of_lt_of_le h2 hsc)
    · have hvc0 : vc = 0 := by omega
      subst hvc0
      rw [decodeAxis_of_le1 (by omega)]
      simp only [Nat.zero_mul, Nat.zero_add, Prod.mk.injEq, true_and]; omega
  have hstepB : decodeAxis db sb (vb * sb + (va * sa + xb)) = (vb, va * sa + xb) := by
    by_cases hb : db > 1
    · have hsb : (if da > 1 then da * sa else rowW) ≤ sb := hokB.resolve_left (by omega)
      exact decodeAxis_mul_add hvb (Nat.lt_of_lt_of_le h1 hsb)
    · have hvb0 : vb = 0 := by omega
      subst hvb0
      rw [decodeAxis_of_le1 (by omega)]
      simp
  have hstepA : decodeAxis da sa (va * sa + xb) = (va, xb) := by
    by_cases ha : da > 1
    · have hsa : rowW ≤ sa := hokA.resolve_left (by omega)
      exact decodeAxis_mul_add hva (Nat.lt_of_lt_of_le hxb hsa)
    · have hva0 : va = 0 := by omega
      subst hva0
      rw [decodeAxis_of_le1 (by omega)]
      simp
  dsimp only []
  rw [hstepC, hstepB, hstepA]

private theorem decode3Axes_sum {da sa db sb dc sc j vc vb va xb : Nat}
    (h : decode3Axes da sa db sb dc sc j = (vc, vb, va, xb)) :
    vc * sc + vb * sb + va * sa + xb = j := by
  unfold decode3Axes at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  have h1 : ∀ (d s rem : Nat), (decodeAxis d s rem).1 * s + (decodeAxis d s rem).2 = rem := by
    intro d s rem; unfold decodeAxis
    by_cases hd : d > 1
    · simp only [hd, ↓reduceIte]; rw [Nat.mul_comm]; exact Nat.div_add_mod rem s
    · simp [hd]
  have hC := h1 dc sc j
  have hB := h1 db sb (decodeAxis dc sc j).2
  have hA := h1 da sa (decodeAxis db sb (decodeAxis dc sc j).2).2
  omega

private theorem neViewAxisOrder_pack_unpack (ao : NeViewAxisOrder) (ni oc y : Nat) :
    ∃ vc vb va, ao.unpack vc vb va = (ni, oc, y) ∧
      ∀ (p : NeViewDstPort) (batchN outC h : Nat), p.axisOrder = ao →
        let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
        (ni < batchN → oc < outC → y < h → vc < dc ∧ vb < db ∧ va < da) ∧
        vc * sc + vb * sb + va * sa = ni * p.nStride + oc * p.cStride + y * p.hStride := by
  cases ao with
  | hcn => exact ⟨ni, oc, y, rfl, fun p b c h hao => by simp only [NeViewDstPort.orderedAxes, hao]; exact ⟨fun h1 h2 h3 => ⟨h1, h2, h3⟩, trivial⟩⟩
  | chn => exact ⟨ni, y, oc, rfl, fun p b c h hao => by simp only [NeViewDstPort.orderedAxes, hao]; exact ⟨fun h1 h2 h3 => ⟨h1, h3, h2⟩, by ac_rfl⟩⟩
  | hnc => exact ⟨oc, ni, y, rfl, fun p b c h hao => by simp only [NeViewDstPort.orderedAxes, hao]; exact ⟨fun h1 h2 h3 => ⟨h2, h1, h3⟩, by ac_rfl⟩⟩
  | nhc => exact ⟨oc, y, ni, rfl, fun p b c h hao => by simp only [NeViewDstPort.orderedAxes, hao]; exact ⟨fun h1 h2 h3 => ⟨h2, h3, h1⟩, by ac_rfl⟩⟩
  | cnh => exact ⟨y, ni, oc, rfl, fun p b c h hao => by simp only [NeViewDstPort.orderedAxes, hao]; exact ⟨fun h1 h2 h3 => ⟨h3, h1, h2⟩, by ac_rfl⟩⟩
  | nch => exact ⟨y, oc, ni, rfl, fun p b c h hao => by simp only [NeViewDstPort.orderedAxes, hao]; exact ⟨fun h1 h2 h3 => ⟨h3, h2, h1⟩, by ac_rfl⟩⟩

private theorem neViewAxisOrder_unpack_sum (p : NeViewDstPort) (batchN outC h vc vb va : Nat) :
    let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
    let (ni, oc, y) := p.axisOrder.unpack vc vb va
    (vc < dc → vb < db → va < da → ni < batchN ∧ oc < outC ∧ y < h) ∧
    ni * p.nStride + oc * p.cStride + y * p.hStride = vc * sc + vb * sb + va * sa := by
  cases hao : p.axisOrder <;> simp only [NeViewDstPort.orderedAxes, NeViewAxisOrder.unpack, hao] <;>
    exact ⟨fun h1 h2 h3 => ⟨by assumption, by assumption, by assumption⟩, by first | trivial | ac_rfl⟩

theorem writeNeViewDstRegion_coordOf_none (buf : Surface UInt16) {p : NeViewDstPort}
    {batchN outC h outW ext b : Nat} (hbEv : b % 2 = 0)
    (hCoord : p.coordOf batchN outC h outW b = none)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf p batchN outC h outW ext val).getD (b / 2) none = none ∨
    (writeNeViewDstRegion buf p batchN outC h outW ext val).getD (b / 2) none = buf.getD (b / 2) none := by
  rw [Array.getD_eq_getD_getElem?]
  unfold writeNeViewDstRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv, hCoord]
    cases p.inWrittenRow batchN outC h outW b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem writeNeViewDstRegion_pad_none (buf : Surface UInt16) {p : NeViewDstPort}
    {batchN outC h outW ext b : Nat} (hbEv : b % 2 = 0)
    (hCoord : p.coordOf batchN outC h outW b = none)
    (hRow : p.inWrittenRow batchN outC h outW b = true)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf p batchN outC h outW ext val).getD (b / 2) none = none := by
  rw [Array.getD_eq_getD_getElem?]
  unfold writeNeViewDstRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv, hCoord, hRow, ↓reduceIte]
  · rfl

/-- Universal `OutWriteStep` builder for DMA `writeNeViewBuf` whenever `(batchN, outC, h)`
    row offsets biject with `(dstReg, d)` row offsets and `outW = d.w`. -/
theorem writeNeViewBuf_outWriteStep_of_rowBij {out0 : ValidatedSurface}
    {p : NeViewDstPort} {dstReg : MemRegion} {d : TensorDims}
    {batchN outC h outW : Nat} {st st' : ProgState}
    {val : Nat → Nat → Nat → Nat → Option UInt16}
    (hValid : RegionValid dstReg d)
    (hTgt : dstReg.target = p.target) (hBase : dstReg.port.base = p.base)
    (hLay : dstReg.port.layout = .chw)
    (hDma : p.isL2 = false) (hOutW : outW = d.w)
    (hOut0 : ∀ addr sp, p.target = .outputSurf addr sp → addr = out0.sect.addr)
    (hOrdOk : let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
              neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hFwd : ∀ ch r, ch < d.c → r < d.h →
      ∃ ni oc y, ni < batchN ∧ oc < outC ∧ y < h ∧
        p.base + ni * p.nStride + oc * p.cStride + y * p.hStride =
          dstReg.port.base + ch * dstReg.port.chanStride + r * dstReg.port.rowStride)
    (hBwd : ∀ ni oc y, ni < batchN → oc < outC → y < h →
      ∃ ch r, ch < d.c ∧ r < d.h ∧
        p.base + ni * p.nStride + oc * p.cStride + y * p.hStride =
          dstReg.port.base + ch * dstReg.port.chanStride + r * dstReg.port.rowStride)
    (hEq : st.writeNeViewBuf p batchN outC h outW val = .ok st') :
    OutWriteStep out0 dstReg d st st' := by
  refine ⟨hValid, ?_, ?_⟩
  · intro hNe
    unfold ProgState.writeNeViewBuf at hEq
    cases ht : p.target with
    | inputSurf _ _ => rw [ht] at hEq; cases hEq
    | l2 => rw [ht] at hEq; cases hEq; rfl
    | scratch _ => rw [ht] at hEq; cases hEq; rfl
    | outputSurf addr sp =>
      have ha := hOut0 addr sp ht
      exact absurd (hTgt.trans (ha ▸ ht)) (hNe sp)
  · intro sp ht
    refine ⟨hLay, fun y hy => ?_⟩
    have hpt : p.target = .outputSurf out0.sect.addr sp := hTgt.symm.trans ht
    unfold ProgState.writeNeViewBuf at hEq
    rw [hpt, hy] at hEq
    have hany : (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
        (fun q => q.1.sect.addr == out0.sect.addr) = true := by simp
    simp only [hany, ↓reduceIte, Except.ok.injEq] at hEq
    have hst' : st'.outputs = #[(out0, writeNeViewDstRegion y p batchN outC h outW
        (p.extent batchN outC h outW) val)] := by rw [← hEq]; simp
    refine ⟨_, hst', ?_, ?_⟩
    · intro ch r xb hch hr hxbLo hxbHi hxbEv
      rcases hFwd ch r hch hr with ⟨ni, oc, yi, hni, hoc, hyi, hrowEq⟩
      rcases neViewAxisOrder_pack_unpack p.axisOrder ni oc yi with ⟨vc, vb, va, _, hpack⟩
      rcases hpack p batchN outC h rfl with ⟨hbounds, hsum⟩
      rcases hbounds hni hoc hyi with ⟨hvc, hvb, hva⟩
      let b := dstReg.port.base + ch * dstReg.port.chanStride + r * dstReg.port.rowStride + xb
      have hbEv : b % 2 = 0 := by
        have hs := hValid.2.2.2; unfold memPortStridesOk at hs; rw [hLay] at hs
        rcases hs with ⟨hb64, hr64, hc64, _, _⟩
        have : (ch * dstReg.port.chanStride) % 2 = 0 := by rw [Nat.mul_mod, show dstReg.port.chanStride % 2 = 0 by omega]; simp
        have : (r * dstReg.port.rowStride) % 2 = 0 := by rw [Nat.mul_mod, show dstReg.port.rowStride % 2 = 0 by omega]; simp
        omega
      have hsum' : vc * (p.orderedAxes batchN outC h).2.2.2.2.2 +
          vb * (p.orderedAxes batchN outC h).2.2.2.1 +
          va * (p.orderedAxes batchN outC h).2.1 =
          ni * p.nStride + oc * p.cStride + yi * p.hStride := hsum
      have hbEq : b = p.base + (vc * (p.orderedAxes batchN outC h).2.2.2.2.2 +
          vb * (p.orderedAxes batchN outC h).2.2.2.1 +
          va * (p.orderedAxes batchN outC h).2.1 + xb) := by
        dsimp only [b]; rw [← hrowEq, hsum']; omega
      have hdec : decode3Axes (p.orderedAxes batchN outC h).1 (p.orderedAxes batchN outC h).2.1
          (p.orderedAxes batchN outC h).2.2.1 (p.orderedAxes batchN outC h).2.2.2.1
          (p.orderedAxes batchN outC h).2.2.2.2.1 (p.orderedAxes batchN outC h).2.2.2.2.2
          (vc * (p.orderedAxes batchN outC h).2.2.2.2.2 +
           vb * (p.orderedAxes batchN outC h).2.2.2.1 +
           va * (p.orderedAxes batchN outC h).2.1 + xb) = (vc, vb, va, xb) :=
        decode3Axes_inv hOrdOk hvc hvb hva (hOutW ▸ hxbHi)
      have hge : ¬ (b < p.base) := by omega
      have hsub : b - p.base = vc * (p.orderedAxes batchN outC h).2.2.2.2.2 +
          vb * (p.orderedAxes batchN outC h).2.2.2.1 +
          va * (p.orderedAxes batchN outC h).2.1 + xb := by omega
      have hCoordNone : p.coordOf batchN outC h outW b = none := by
        unfold NeViewDstPort.coordOf
        simp only [hge, ↓reduceIte, hsub]
        rw [hdec]
        have hnot : ¬ (xb / 2 < outW) := by omega
        simp [hnot]
      have hInRow : p.inWrittenRow batchN outC h outW b = true := by
        unfold NeViewDstPort.inWrittenRow
        simp only [hge, hDma, Bool.false_eq_true, ↓reduceIte, hsub]
        rw [hdec]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hvc, hvb⟩, hva⟩, hOutW ▸ hxbHi⟩
      exact writeNeViewDstRegion_pad_none y hbEv hCoordNone hInRow val
    · intro b hbEv hCoord
      have hPCoordNone : p.coordOf batchN outC h outW b = none := by
        cases hEqC : p.coordOf batchN outC h outW b with
        | none => rfl
        | some q =>
          exfalso
          unfold NeViewDstPort.coordOf at hEqC
          split at hEqC
          · cases hEqC
          · rename_i hge
            dsimp only [] at hEqC
            split at hEqC
            · rename_i hcond
              rcases hcond with ⟨hvc, hvb, hva, hxbEv', hxbLt⟩
              let dec := decode3Axes (p.orderedAxes batchN outC h).1
                (p.orderedAxes batchN outC h).2.1
                (p.orderedAxes batchN outC h).2.2.1
                (p.orderedAxes batchN outC h).2.2.2.1
                (p.orderedAxes batchN outC h).2.2.2.2.1
                (p.orderedAxes batchN outC h).2.2.2.2.2 (b - p.base)
              have hsum1 := decode3Axes_sum (show decode3Axes _ _ _ _ _ _ (b - p.base) =
                (dec.1, dec.2.1, dec.2.2.1, dec.2.2.2) from rfl)
              have hup := neViewAxisOrder_unpack_sum p batchN outC h dec.1 dec.2.1 dec.2.2.1
              rcases hup.1 hvc hvb hva with ⟨hni, hoc, hyi⟩
              let up := p.axisOrder.unpack dec.1 dec.2.1 dec.2.2.1
              rcases hBwd up.1 up.2.1 up.2.2 hni hoc hyi with ⟨ch, r, hch, hr, hrowEq⟩
              have hbEq : dstReg.port.offset ch r (dec.2.2.2 / 2) = b := by
                unfold MemPort.offset
                have h2x : 2 * (dec.2.2.2 / 2) = dec.2.2.2 := two_mul_div_two hxbEv'
                have hupSum : up.1 * p.nStride + up.2.1 * p.cStride + up.2.2 * p.hStride =
                    dec.1 * (p.orderedAxes batchN outC h).2.2.2.2.2 +
                    dec.2.1 * (p.orderedAxes batchN outC h).2.2.2.1 +
                    dec.2.2.1 * (p.orderedAxes batchN outC h).2.1 := hup.2
                omega
              have hOff := memPort_coordOf_offset hValid.2.2.2 hch hr (hOutW ▸ hxbLt)
              rw [hbEq, hCoord] at hOff; cases hOff
            · cases hEqC
      exact writeNeViewDstRegion_coordOf_none y hbEv hPCoordNone val

-- 3d. `writeNeMatmulDstRegion` / `ProgState.writeNeMatmulBuf`

theorem writeNeMatmulDstRegion_coordOf_none (buf : Surface UInt16) {p : NeMatmulDstPort}
    {b m n ext byteOff : Nat} (hbEv : byteOff % 2 = 0)
    (hCoord : p.coordOf b m n byteOff = none)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf p b m n ext val).getD (byteOff / 2) none = none ∨
    (writeNeMatmulDstRegion buf p b m n ext val).getD (byteOff / 2) none = buf.getD (byteOff / 2) none := by
  rw [Array.getD_eq_getD_getElem?]
  unfold writeNeMatmulDstRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv, hCoord]
    cases p.inWrittenRow b m n byteOff
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem writeNeMatmulDstRegion_pad_none (buf : Surface UInt16) {p : NeMatmulDstPort}
    {b m n ext byteOff : Nat} (hbEv : byteOff % 2 = 0)
    (hCoord : p.coordOf b m n byteOff = none) (hRow : p.inWrittenRow b m n byteOff = true)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf p b m n ext val).getD (byteOff / 2) none = none := by
  rw [Array.getD_eq_getD_getElem?]
  unfold writeNeMatmulDstRegion
  rw [Array.getElem?_ofFn]
  split
  · simp only [Option.getD_some, two_mul_div_two hbEv, hCoord, hRow, ↓reduceIte]
  · rfl

/-- Multi-slice / single-slice DMA `NeMatmulDstPort` row-padding and coordinate behavior. -/
theorem neMatmul_dma_slice_props {p : NeMatmulDstPort} {heads m totalM m0 n parentBase : Nat}
    (hDma : p.isL2 = false) (hh : 0 < heads) (hm : 0 < m) (hn : 0 < n) (hm0 : m0 + m ≤ totalM)
    (hBase : p.base = parentBase + m0 * alignUp (2 * n) 64)
    (hmSt : m = 1 ∨ p.mStride = alignUp (2 * n) 64)
    (hnSt : heads = 1 ∨ p.nStride = totalM * alignUp (2 * n) 64)
    (hmStGe : alignUp (2 * n) 64 ≤ p.mStride)
    (hnStGe : m * p.mStride ≤ p.nStride) :
    let rowBN := alignUp (2 * n) 64
    (∀ bi r xb, bi < heads → r < m → 2 * n ≤ xb → xb < rowBN →
      let off := parentBase + (bi * totalM + (m0 + r)) * rowBN + xb
      p.coordOf heads m n off = none ∧ p.inWrittenRow heads m n off = true) ∧
    (∀ off, p.coordOf heads m n off ≠ none →
      ∃ bi r x, bi < heads ∧ r < m ∧ x < n ∧
        off = parentBase + (bi * totalM + (m0 + r)) * rowBN + 2 * x) := by
  intro rowBN
  have hRowPos : 0 < rowBN := by have := alignUp64_ge (2 * n); omega
  constructor
  · intro bi r xb hbi hr hxbLo hxbHi
    dsimp only []
    have hOffEq : parentBase + (bi * totalM + (m0 + r)) * rowBN + xb =
        p.base + (bi * p.nStride + (r * p.mStride + xb)) := by
      have h1 : bi * totalM * rowBN = bi * p.nStride := by
        rcases hnSt with rfl | hns
        · have hbi0 : bi = 0 := by omega
          subst hbi0; simp
        · rw [hns, Nat.mul_assoc]
      have h2 : r * rowBN = r * p.mStride := by
        rcases hmSt with rfl | hms
        · have hr0 : r = 0 := by omega
          subst hr0; simp
        · rw [hms]
      have hBase' : p.base = parentBase + m0 * rowBN := hBase
      rw [hBase']
      have : (bi * totalM + (m0 + r)) * rowBN = bi * totalM * rowBN + m0 * rowBN + r * rowBN := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
      omega
    have hge : ¬ (parentBase + (bi * totalM + (m0 + r)) * rowBN + xb < p.base) := by omega
    have hsub : parentBase + (bi * totalM + (m0 + r)) * rowBN + xb - p.base =
        bi * p.nStride + (r * p.mStride + xb) := by omega
    have hxbM : xb < p.mStride := Nat.lt_of_lt_of_le hxbHi hmStGe
    have hinner : r * p.mStride + xb < p.nStride :=
      Nat.lt_of_lt_of_le (mul_add_lt_mul hr hxbM) hnStGe
    rcases div_mod_linear (a := bi) hinner with ⟨hdB, hmB⟩
    rcases div_mod_linear (a := r) hxbM with ⟨hdM, hmM⟩
    constructor
    · unfold NeMatmulDstPort.coordOf
      simp only [hge, ↓reduceIte, hsub, hdB, hmB, hdM, hmM]
      have hnot : ¬ (xb / 2 < n) := by omega
      simp [hnot]
    · unfold NeMatmulDstPort.inWrittenRow
      simp only [hge, hDma, Bool.false_eq_true, ↓reduceIte, hsub, hdB, hmB, hdM, hmM]
      simp [hbi, hr, show xb < alignUp (2 * n) 64 from hxbHi]
  · intro off hne
    unfold NeMatmulDstPort.coordOf at hne
    split at hne
    · exact absurd rfl hne
    · rename_i hge
      dsimp only [] at hne
      split at hne
      · rename_i hcond
        rcases hcond with ⟨hbi, hmi, hxbEv, hxbLt⟩
        let j := off - p.base
        let bi := j / p.nStride
        let rem1 := j % p.nStride
        let mi := rem1 / p.mStride
        let xb := rem1 % p.mStride
        have hdiv1 : j / p.nStride * p.nStride + j % p.nStride = j := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod j p.nStride
        have hdiv2 : rem1 / p.mStride * p.mStride + rem1 % p.mStride = rem1 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod rem1 p.mStride
        have h1 : bi * p.nStride = bi * totalM * rowBN := by
          rcases hnSt with rfl | hns
          · have hbi0 : bi = 0 := Nat.lt_one_iff.mp hbi
            simp [hbi0]
          · rw [hns, Nat.mul_assoc]
        have h2 : mi * p.mStride = mi * rowBN := by
          rcases hmSt with rfl | hms
          · have hmi0 : mi = 0 := Nat.lt_one_iff.mp hmi
            simp [hmi0]
          · rw [hms]
        have h2x : 2 * (xb / 2) = xb := two_mul_div_two hxbEv
        refine ⟨bi, mi, xb / 2, hbi, hmi, hxbLt, ?_⟩
        have h3 : (bi * totalM + (m0 + mi)) * rowBN =
            bi * totalM * rowBN + m0 * rowBN + mi * rowBN := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
        have h4 : bi * p.nStride + mi * p.mStride + xb = j := by
          dsimp only [bi, mi, xb] at hdiv1 hdiv2 ⊢; omega
        have hBase' : p.base = parentBase + m0 * rowBN := hBase
        dsimp only [j] at h4
        omega
      · exact absurd rfl hne


end Vane.Proofs.Elf.OutputPadding
