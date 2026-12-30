module

public import Vane.Proofs.Elf.OutputPadding.Core
import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Core.NeNorm

public section

/-!
# HWX Output Row-Padding Cleanliness — Preservation & View Transfers (`Vane.Proofs.Elf.OutputPaddingPres`)

Proves `CleanRowPadding`, `LiveCleanPad`, and `AllSlotsCleanPad` preservation across single
`OutWriteStep` transitions, zero-copy view transfers (`cSlice`, `hSlice`, `reshape`, `cConcat`,
`wConcat`), and strip / 2D-strip / W-strip output writes.
-/

namespace Vane.Proofs.Elf.OutputPadding

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidateDag
open Vane.Proofs
open Vane.Proofs.ProofHelpers

private theorem mod_mod_of_dvd {a m d : Nat} (hd : m % d = 0) : a % m % d = a % d := by
  have hdiv : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hmul : (m * (a / m)) % d = 0 := by rw [Nat.mul_mod, hd, Nat.zero_mul, Nat.zero_mod]
  have h1 : a % d = (m * (a / m) + a % m) % d := by rw [hdiv]
  rw [h1, Nat.add_mod, hmul, Nat.zero_add, Nat.mod_mod]

theorem singleton_out_snd_eq {out0 : ValidatedSurface} {y1 y2 : Surface UInt16}
    (h : (#[(out0, y1)] : Array (ValidatedSurface × Surface UInt16)) = #[(out0, y2)]) :
    y1 = y2 := by
  have h1 := congrArg Array.toList h
  simpa using h1

-- ============================================================================
-- 1. `CleanRowPadding` & `LiveCleanPad` Preservation Lemmas
-- ============================================================================

theorem outSingle_of_outWriteStep {out0 : ValidatedSurface} {dst : MemRegion} {d : TensorDims}
    {st st' : ProgState} (hStep : OutWriteStep out0 dst d st st') (hSing : OutSingle out0 st) :
    OutSingle out0 st' := by
  by_cases hHit : ∃ sp, dst.target = .outputSurf out0.sect.addr sp
  · rcases hHit with ⟨sp, ht⟩
    rcases hSing with ⟨y, hy⟩
    rcases (hStep.2.2 sp ht).2 y hy with ⟨y', hy', _, _⟩
    exact ⟨y', hy'⟩
  · have hNe : ∀ sp, dst.target ≠ .outputSurf out0.sect.addr sp := fun sp h => hHit ⟨sp, h⟩
    rcases hSing with ⟨y, hy⟩
    exact ⟨y, (hStep.2.1 hNe).trans hy⟩

theorem cleanRowPadding_of_outWriteStep_self {out0 : ValidatedSurface} {dst : MemRegion}
    {d : TensorDims} {st st' : ProgState}
    (hStep : OutWriteStep out0 dst d st st') (hSing : OutSingle out0 st) :
    CleanRowPadding out0 dst d st' := by
  intro sp ht hlay y' hy' ch r xb hch hr hxbLo hxbHi hxbEv
  rcases hSing with ⟨y, hy⟩
  rcases (hStep.2.2 sp ht).2 y hy with ⟨y'', hy'', hpad, _⟩
  rw [hy''] at hy'
  have hyEq : y'' = y' := singleton_out_snd_eq hy'
  subst hyEq
  exact hpad ch r xb hch hr hxbLo hxbHi hxbEv

theorem cleanRowPadding_of_outWriteStep_disjoint {out0 : ValidatedSurface}
    {dst live : MemRegion} {d dl : TensorDims} {st st' : ProgState}
    (hStep : OutWriteStep out0 dst d st st') (hSing : OutSingle out0 st)
    (hLiveVal : RegionValid live dl)
    (hLiveClean : CleanRowPadding out0 live dl st)
    (hDisj : regionDisjointFromWrite dst d live dl = true) :
    CleanRowPadding out0 live dl st' := by
  intro spL htL hlayL y' hy' ch r xb hch hr hxbLo hxbHi hxbEv
  by_cases hHit : ∃ spD, dst.target = .outputSurf out0.sect.addr spD
  · rcases hHit with ⟨spD, htD⟩
    rcases hSing with ⟨y, hy⟩
    rcases (hStep.2.2 spD htD).2 y hy with ⟨y'', hy'', _, hPres⟩
    rw [hy''] at hy'
    have hyEq : y'' = y' := singleton_out_snd_eq hy'
    subst hyEq
    have hAlias : targetsAlias dst.target live.target = true := by
      rw [htD, htL]; simp [targetsAlias]
    unfold regionDisjointFromWrite at hDisj
    simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true, decide_eq_true_eq] at hDisj
    let b := live.port.base + ch * live.port.chanStride + r * live.port.rowStride + xb
    have hbEv : b % 2 = 0 := by
      have hs := hLiveVal.2.2.2; unfold memPortStridesOk at hs; rw [hlayL] at hs
      rcases hs with ⟨hb64, hr64, hc64, _, _⟩
      have : (ch * live.port.chanStride) % 2 = 0 := by rw [Nat.mul_mod, show live.port.chanStride % 2 = 0 by omega]; simp
      have : (r * live.port.rowStride) % 2 = 0 := by rw [Nat.mul_mod, show live.port.rowStride % 2 = 0 by omega]; simp
      omega
    have hbLt := memPort_chw_pad_lt_extent hLiveVal.2.2.2 hlayL hch hr hxbHi
    have hOutRange : b < dst.port.base ∨ dst.port.base + dst.port.extent d.c d.h d.w ≤ b := by
      rcases hDisj with h1 | h2
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hCoordNone := memPort_coordOf_disjoint hStep.1.2.2.2 hStep.1.1 hStep.1.2.1 hStep.1.2.2.1 hOutRange
    rcases hPres b hbEv hCoordNone with hNone | hEqOld
    · exact hNone
    · rw [hEqOld]
      exact hLiveClean spL htL hlayL y hy ch r xb hch hr hxbLo hxbHi hxbEv
  · have hNe : ∀ sp, dst.target ≠ .outputSurf out0.sect.addr sp := fun sp h => hHit ⟨sp, h⟩
    rw [hStep.2.1 hNe] at hy'
    exact hLiveClean spL htL hlayL y' hy' ch r xb hch hr hxbLo hxbHi hxbEv

theorem cleanRowPadding_of_outWriteStep_stridedDisjoint {out0 : ValidatedSurface}
    {dst live : MemRegion} {d dl : TensorDims} {st st' : ProgState}
    (hStep : OutWriteStep out0 dst d st st') (hSing : OutSingle out0 st)
    (hLiveVal : RegionValid live dl)
    (hLiveClean : CleanRowPadding out0 live dl st)
    (hDisj : regionDisjointFromStridedWrite dst d live dl = true) :
    CleanRowPadding out0 live dl st' := by
  unfold regionDisjointFromStridedWrite at hDisj
  by_cases hPlain : regionDisjointFromWrite dst d live dl = true
  · exact cleanRowPadding_of_outWriteStep_disjoint hStep hSing hLiveVal hLiveClean hPlain
  · simp only [hPlain, Bool.false_eq_true, ↓reduceIte] at hDisj
    intro spL htL hlayL y' hy' ch r xb hch hr hxbLo hxbHi hxbEv
    by_cases hHit : ∃ spD, dst.target = .outputSurf out0.sect.addr spD
    · rcases hHit with ⟨spD, htD⟩
      rcases hSing with ⟨y, hy⟩
      rcases (hStep.2.2 spD htD).2 y hy with ⟨y'', hy'', _, hPres⟩
      rw [hy''] at hy'
      have hyEq : y'' = y' := singleton_out_snd_eq hy'
      subst hyEq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj
      rcases hDisj with ⟨⟨⟨⟨⟨⟨hLayD, _⟩, hRPos⟩, hLiveR⟩, hResC⟩, hLiveC⟩, hCyc⟩
      have hLayD' : dst.port.layout = .chw := (hStep.2.2 spD htD).1
      have hsD := hStep.1.2.2.2; unfold memPortStridesOk at hsD; rw [hLayD'] at hsD
      rcases hsD with ⟨hBaseD64, hR64, _, _, _⟩
      have hsL := hLiveVal.2.2.2; unfold memPortStridesOk at hsL; rw [hlayL] at hsL
      rcases hsL with ⟨hBaseL64, _, _, _, _⟩
      let R := dst.port.rowStride
      let b := live.port.base + ch * live.port.chanStride + r * live.port.rowStride + xb
      have hbEv : b % 2 = 0 := by
        have hsL' := hLiveVal.2.2.2; unfold memPortStridesOk at hsL'; rw [hlayL] at hsL'
        rcases hsL' with ⟨hb64, hr64, hc64, _, _⟩
        have : (ch * live.port.chanStride) % 2 = 0 := by rw [Nat.mul_mod, show live.port.chanStride % 2 = 0 by omega]; simp
        have : (r * live.port.rowStride) % 2 = 0 := by rw [Nat.mul_mod, show live.port.rowStride % 2 = 0 by omega]; simp
        omega
      have hLiveOffModR : (ch * live.port.chanStride + r * live.port.rowStride) % R = 0 := by
        have h1 : (ch * live.port.chanStride) % R = 0 := by
          rcases hLiveC with hc1 | hcdvd
          · have hch0 : ch = 0 := by omega
            simp [hch0]
          · rw [Nat.mul_mod, hcdvd, Nat.mul_zero, Nat.zero_mod]
        have h2 : (r * live.port.rowStride) % R = 0 := by
          rcases hLiveR with hr1 | hreq
          · have hr0 : r = 0 := by omega
            simp [hr0]
          · rw [hreq, Nat.mul_mod_left]
        rw [Nat.add_mod, h1, h2]; simp
      have hCoordNone : dst.port.coordOf d.c d.h d.w b = none := by
        unfold MemPort.coordOf
        rw [hLayD']
        split
        · rfl
        · rename_i hge
          dsimp only []
          have hge' : dst.port.base ≤ b := Nat.not_lt.mp hge
          have hRemEq : (b - dst.port.base) % dst.port.chanStride % R = (b - dst.port.base) % R ∨
              ¬ ((b - dst.port.base) / dst.port.chanStride < d.c) := by
            rcases hResC with hdc1 | hcdvd
            · by_cases hlt : (b - dst.port.base) / dst.port.chanStride < d.c
              · left
                have hq0 : (b - dst.port.base) / dst.port.chanStride = 0 :=
                  Nat.lt_one_iff.mp (hdc1 ▸ hlt)
                have hdiv := Nat.div_add_mod (b - dst.port.base) dst.port.chanStride
                rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
                rw [hdiv]
              · right; exact hlt
            · left
              exact mod_mod_of_dvd hcdvd
          rcases hRemEq with hRem | hChGe
          · have hNotLt : ¬ ((b - dst.port.base) % R / 2 < d.w) := by
              have hResWGe : 2 * d.w ≤ alignUp (2 * d.w) 64 := alignUp64_ge (2 * d.w)
              split at hCyc
              · rename_i hLe
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCyc
                rcases hCyc with ⟨hDeltaGe, hDeltaEnd⟩
                let delta := (dst.port.base - live.port.base) % R
                have hDelta64 : delta % 64 = 0 := by
                  have hsub64 : (dst.port.base - live.port.base) % 64 = 0 := by omega
                  have hdiv := Nat.div_add_mod (dst.port.base - live.port.base) R
                  have hmul64 : (R * ((dst.port.base - live.port.base) / R)) % 64 = 0 := by
                    rw [Nat.mul_mod, hR64, Nat.zero_mul, Nat.zero_mod]
                  dsimp only [delta]; omega
                have hAlignLe : alignUp (2 * dl.w) 64 ≤ delta :=
                  alignUp64_le_of_le_dvd hDeltaGe hDelta64
                have hxbLtDelta : xb < delta := Nat.lt_of_lt_of_le hxbHi hAlignLe
                have hSumMod : ((b - dst.port.base) + (dst.port.base - live.port.base)) % R = xb % R := by
                  have hSumEq : (b - dst.port.base) + (dst.port.base - live.port.base) =
                      (ch * live.port.chanStride + r * live.port.rowStride) + xb := by omega
                  rw [hSumEq, Nat.add_mod, hLiveOffModR, Nat.zero_add, Nat.mod_mod]
                have hxbLtR : xb < R := by dsimp only [R, delta] at *; omega
                rw [Nat.mod_eq_of_lt hxbLtR] at hSumMod
                have hModAdd : ((b - dst.port.base) % R + delta) % R = xb := by
                  rw [← hSumMod, Nat.add_mod]
                  dsimp only [delta]
                  rw [Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
                have hModPos : (b - dst.port.base) % R ≥ R - delta := by
                  have hltR : (b - dst.port.base) % R < R := Nat.mod_lt _ hRPos
                  by_cases hsum : (b - dst.port.base) % R + delta < R
                  · rw [Nat.mod_eq_of_lt hsum] at hModAdd; omega
                  · omega
                dsimp only [R, delta] at *; omega
              · rename_i hGt
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCyc
                rcases hCyc with ⟨hDeltaGe, hDeltaEnd⟩
                let delta := (live.port.base - dst.port.base) % R
                have hDelta64 : delta % 64 = 0 := by
                  have hsub64 : (live.port.base - dst.port.base) % 64 = 0 := by omega
                  have hdiv := Nat.div_add_mod (live.port.base - dst.port.base) R
                  have hmul64 : (R * ((live.port.base - dst.port.base) / R)) % 64 = 0 := by
                    rw [Nat.mul_mod, hR64, Nat.zero_mul, Nat.zero_mod]
                  dsimp only [delta]; omega
                have hRem64 : (R - delta) % 64 = 0 := by
                  have hdl : delta < R := Nat.mod_lt _ hRPos
                  omega
                have hAlignLe : alignUp (2 * dl.w) 64 ≤ R - delta :=
                  alignUp64_le_of_le_dvd (by dsimp only [R, delta] at *; omega) hRem64
                have hDiffEq : b - dst.port.base =
                    (live.port.base - dst.port.base) + (ch * live.port.chanStride + r * live.port.rowStride) + xb := by
                  omega
                have hModEq : (b - dst.port.base) % R = delta + xb := by
                  rw [hDiffEq, Nat.add_mod, Nat.add_mod (live.port.base - dst.port.base),
                    hLiveOffModR, Nat.add_zero, Nat.mod_mod]
                  have hlt : delta + xb < R := by omega
                  have h1 : (delta + xb % R) % R = delta + xb := by
                    rw [Nat.mod_eq_of_lt (by omega : xb < R), Nat.mod_eq_of_lt hlt]
                  exact h1
                rw [hModEq]; dsimp only [R, delta] at *; omega
            rw [hRem]
            simp [hNotLt]
          · simp [hChGe]
      rcases hPres b hbEv hCoordNone with hNone | hEqOld
      · exact hNone
      · rw [hEqOld]
        exact hLiveClean spL htL hlayL y hy ch r xb hch hr hxbLo hxbHi hxbEv
    · have hNe : ∀ sp, dst.target ≠ .outputSurf out0.sect.addr sp := fun sp h => hHit ⟨sp, h⟩
      rw [hStep.2.1 hNe] at hy'
      exact hLiveClean spL htL hlayL y' hy' ch r xb hch hr hxbLo hxbHi hxbEv

theorem cleanRowPadding_of_memRegionEquiv {out0 : ValidatedSurface} {a b : MemRegion}
    {d : TensorDims} {st : ProgState}
    (hEquiv : memRegionEquiv d a b = true)
    (hClean : CleanRowPadding out0 a d st) :
    CleanRowPadding out0 b d st := by
  rcases memRegionEquiv_elim hEquiv with ⟨hTgt, hLay, hBase, hRow, hChan⟩
  intro sp ht hlay y hy ch r xb hch hr hxbLo hxbHi hxbEv
  have h1 : ch * a.port.chanStride = ch * b.port.chanStride := by
    rcases hChan with hc1 | heq
    · have hch0 : ch = 0 := by omega
      simp [hch0]
    · rw [heq]
  have h2 : r * a.port.rowStride = r * b.port.rowStride := by
    rcases hRow with hr1 | heq
    · have hr0 : r = 0 := by omega
      simp [hr0]
    · rw [heq]
  have hEqOff : b.port.base + ch * b.port.chanStride + r * b.port.rowStride + xb =
      a.port.base + ch * a.port.chanStride + r * a.port.rowStride + xb := by
    rw [hBase, h1, h2]
  rw [hEqOff]
  exact hClean sp (hTgt.trans ht) (hLay.trans hlay) y hy ch r xb hch hr hxbLo hxbHi hxbEv

theorem liveCleanPad_after_step {out0 : ValidatedSurface} {dst : MemRegion} {d : TensorDims}
    {st st' : ProgState} {loc : LiveLocMap} {outId : ValueId} {p : ValueId → Bool} {norm : Bool}
    (hLive : LiveCleanPad out0 loc st)
    (hStep : OutWriteStep out0 dst d st st')
    (hDisj : checkDisjointAll dst d tid loc = .ok ()) :
    LiveCleanPad out0 ((outId, dst, d, norm) :: loc.filter fun e => p e.1) st' := by
  refine ⟨outSingle_of_outWriteStep hStep hLive.1, fun v reg dr n hMem => ?_⟩
  rcases List.mem_cons.mp hMem with hEq | hTail
  · rcases Prod.mk.inj hEq with ⟨_, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
    rcases Prod.mk.inj hEq3 with ⟨rfl, _⟩
    exact ⟨hStep.1, cleanRowPadding_of_outWriteStep_self hStep hLive.1⟩
  · have hInLoc : (v, reg, dr, n) ∈ loc := (List.mem_filter.mp hTail).1
    rcases hLive.2 v reg dr n hInLoc with ⟨hRv, hCl⟩
    exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep hLive.1 hRv hCl
      (checkDisjointAll_elim hDisj v reg dr n hInLoc)⟩

theorem checkStridedDisjointAll_elim {dst : MemRegion} {d : TensorDims} {tid : Nat}
    {loc : LiveLocMap} (hOk : checkStridedDisjointAll dst d tid loc = .ok ()) :
    ∀ {v reg dl n}, (v, reg, dl, n) ∈ loc →
      regionDisjointFromStridedWrite dst d reg dl = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨v0, r0, d0, n0⟩
    unfold checkStridedDisjointAll at hOk
    obtain ⟨_, hGuard, hRest⟩ := except_bind_ok_dag hOk
    have hD0 := guardOk_ok_dag hGuard
    intro v reg dl n hm
    rcases List.mem_cons.mp hm with hEq | hIn
    · rcases Prod.mk.inj hEq with ⟨_, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact hD0
    · exact ih hRest hIn

theorem liveCleanPad_after_stridedStep {out0 : ValidatedSurface} {dst : MemRegion} {d : TensorDims}
    {st st' : ProgState} {loc : LiveLocMap} {outId : ValueId} {p : ValueId → Bool} {norm : Bool}
    (hLive : LiveCleanPad out0 loc st)
    (hStep : OutWriteStep out0 dst d st st')
    (hDisj : checkStridedDisjointAll dst d tid loc = .ok ()) :
    LiveCleanPad out0 ((outId, dst, d, norm) :: loc.filter fun e => p e.1) st' := by
  refine ⟨outSingle_of_outWriteStep hStep hLive.1, fun v reg dr n hMem => ?_⟩
  rcases List.mem_cons.mp hMem with hEq | hTail
  · rcases Prod.mk.inj hEq with ⟨_, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨rfl, hEq3⟩
    rcases Prod.mk.inj hEq3 with ⟨rfl, _⟩
    exact ⟨hStep.1, cleanRowPadding_of_outWriteStep_self hStep hLive.1⟩
  · have hInLoc : (v, reg, dr, n) ∈ loc := (List.mem_filter.mp hTail).1
    rcases hLive.2 v reg dr n hInLoc with ⟨hRv, hCl⟩
    exact ⟨hRv, cleanRowPadding_of_outWriteStep_stridedDisjoint hStep hLive.1 hRv hCl
      (checkStridedDisjointAll_elim hDisj hInLoc)⟩

-- ============================================================================
-- 2. Zero-Copy View Transfer Lemmas (`cSlice`, `hSlice`, `reshape`, `cConcat`, `wConcat`)
-- ============================================================================

theorem cleanRowPadding_cSlice {out0 : ValidatedSurface} {srcReg : MemRegion}
    {inDims outDims : TensorDims} {cStart : Nat} {st : ProgState}
    (hSrcClean : CleanRowPadding out0 srcReg inDims st)
    (hEquiv : memRegionEquiv inDims srcReg { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base, chanStride := surfPlane inDims, rowStride := surfRow inDims } } = true)
    (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w)
    (hC : cStart + outDims.c ≤ inDims.c) :
    CleanRowPadding out0 { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane inDims, chanStride := surfPlane inDims, rowStride := surfRow inDims } } outDims st := by
  have hCanon := cleanRowPadding_of_memRegionEquiv hEquiv hSrcClean
  intro sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv
  have hOff : srcReg.port.base + cStart * surfPlane inDims + ch * surfPlane inDims +
      r * surfRow inDims + xb =
      srcReg.port.base + (cStart + ch) * surfPlane inDims + r * surfRow inDims + xb := by
    rw [Nat.add_mul]; omega
  dsimp only []
  rw [hOff]
  exact hCanon sp ht rfl y hy (cStart + ch) r xb (by omega) (hH ▸ hr) (hW ▸ hxbLo) (hW ▸ hxbHi) hxbEv

theorem cleanRowPadding_hSlice {out0 : ValidatedSurface} {srcReg : MemRegion}
    {inDims outDims : TensorDims} {h0 : Nat} {st : ProgState}
    (hSrcClean : CleanRowPadding out0 srcReg inDims st)
    (hEquiv : memRegionEquiv inDims srcReg { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base, chanStride := surfPlane inDims, rowStride := surfRow inDims } } = true)
    (hInC : inDims.c = 1) (hOutC : outDims.c = 1) (hW : outDims.w = inDims.w)
    (hH : h0 + outDims.h ≤ inDims.h) :
    CleanRowPadding out0 { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base + h0 * surfRow inDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st := by
  have hCanon := cleanRowPadding_of_memRegionEquiv hEquiv hSrcClean
  intro sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv
  have hch0 : ch = 0 := by omega
  subst hch0
  have hsr : surfRow outDims = surfRow inDims := by simp [surfRow, hW]
  dsimp only []
  rw [hsr]
  have hOff : srcReg.port.base + h0 * surfRow inDims + 0 * surfPlane outDims + r * surfRow inDims + xb =
      srcReg.port.base + 0 * surfPlane inDims + (h0 + r) * surfRow inDims + xb := by
    rw [Nat.add_mul]; omega
  rw [hOff]
  exact hCanon sp ht rfl y hy 0 (h0 + r) xb (by omega) (by omega) (hW ▸ hxbLo) (hW ▸ hxbHi) hxbEv

theorem cleanRowPadding_zeroCopyReshape {out0 : ValidatedSurface} {srcReg : MemRegion}
    {inDims outDims : TensorDims} {st : ProgState}
    (hSrcClean : CleanRowPadding out0 srcReg inDims st)
    (hEquiv : memRegionEquiv inDims srcReg { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base, chanStride := surfPlane inDims, rowStride := surfRow inDims } } = true)
    (hInHPos : 0 < inDims.h)
    (hW : inDims.w = outDims.w) (hCH : inDims.c * inDims.h = outDims.c * outDims.h) :
    CleanRowPadding out0 { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st := by
  have hCanon := cleanRowPadding_of_memRegionEquiv hEquiv hSrcClean
  intro sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv
  have hsr : surfRow outDims = surfRow inDims := by simp [surfRow, hW]
  let flat := ch * outDims.h + r
  have hFlatLt : flat < inDims.c * inDims.h := by
    rw [hCH]; exact mul_add_lt_mul hch hr
  let inCh := flat / inDims.h
  let inR := flat % inDims.h
  have hInCh : inCh < inDims.c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hFlatLt)
  have hInR : inR < inDims.h := Nat.mod_lt flat hInHPos
  have hFlatEq : inCh * inDims.h + inR = ch * outDims.h + r := by
    dsimp only [inCh, inR, flat]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hOff : srcReg.port.base + ch * surfPlane outDims + r * surfRow outDims + xb =
      srcReg.port.base + inCh * surfPlane inDims + inR * surfRow inDims + xb := by
    unfold surfPlane; rw [hsr]
    have h1 : ch * (outDims.h * surfRow inDims) + r * surfRow inDims =
        (ch * outDims.h + r) * surfRow inDims := by rw [Nat.add_mul, Nat.mul_assoc]
    have h2 : inCh * (inDims.h * surfRow inDims) + inR * surfRow inDims =
        (inCh * inDims.h + inR) * surfRow inDims := by rw [Nat.add_mul, Nat.mul_assoc]
    have h3 : srcReg.port.base + ch * (outDims.h * surfRow inDims) + r * surfRow inDims + xb =
        srcReg.port.base + (ch * (outDims.h * surfRow inDims) + r * surfRow inDims) + xb := by omega
    have h4 : srcReg.port.base + inCh * (inDims.h * surfRow inDims) + inR * surfRow inDims + xb =
        srcReg.port.base + (inCh * (inDims.h * surfRow inDims) + inR * surfRow inDims) + xb := by omega
    rw [h3, h4, h1, h2, hFlatEq]
  dsimp only []
  rw [hOff]
  exact hCanon sp ht rfl y hy inCh inR xb hInCh hInR (hW ▸ hxbLo) (hW ▸ hxbHi) hxbEv

theorem cleanRowPadding_zeroCopyWConcat {out0 : ValidatedSurface}
    {parentTgt : MemTarget} {parentBase wOff : Nat} {dLast outDims : TensorDims} {st : ProgState}
    (hLastBase64 : (parentBase + 2 * wOff) % 64 = 0)
    (hParentBase64 : parentBase % 64 = 0)
    (hLastH : dLast.h = outDims.h) (hLastC : dLast.c = outDims.c)
    (hSumW : wOff + dLast.w = outDims.w)
    (hLastClean : CleanRowPadding out0 { target := parentTgt, port := { layout := .chw, base := parentBase + 2 * wOff, chanStride := surfPlane outDims, rowStride := surfRow outDims } } dLast st) :
    CleanRowPadding out0 { target := parentTgt, port := { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st := by
  intro sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv
  have h2wOff64 : (2 * wOff) % 64 = 0 := by omega
  have hAlignEq : alignUp (2 * outDims.w) 64 = 2 * wOff + alignUp (2 * dLast.w) 64 := by
    rw [show 2 * outDims.w = 2 * wOff + 2 * dLast.w by omega]
    exact alignUp64_add_left h2wOff64
  let xb' := xb - 2 * wOff
  have hxb'Lo : 2 * dLast.w ≤ xb' := by omega
  have hxb'Hi : xb' < alignUp (2 * dLast.w) 64 := by omega
  have hxb'Ev : xb' % 2 = 0 := by omega
  have hOff : parentBase + ch * surfPlane outDims + r * surfRow outDims + xb =
      (parentBase + 2 * wOff) + ch * surfPlane outDims + r * surfRow outDims + xb' := by
    dsimp only [xb']; omega
  dsimp only []
  rw [hOff]
  exact hLastClean sp ht rfl y hy ch r xb' (hLastC ▸ hch) (hLastH ▸ hr) hxb'Lo hxb'Hi hxb'Ev

-- ============================================================================
-- 3. Strip / 2D-Strip / W-Strip `AllSlotsCleanPad` Preservation Lemmas
-- ============================================================================

theorem allSlotsCleanPad_init (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (st : ProgState) (hInit : st.outputs = #[(out0, Array.replicate (out0.span.toNat / 2) none)]) :
    AllSlotsCleanPad out0 allOuts st := by
  refine ⟨⟨_, hInit⟩, fun oi hoi sp _ _ y hy ch r xb _ _ _ _ _ => ?_⟩
  rw [hInit] at hy
  have hyEq : Array.replicate (out0.span.toNat / 2) none = y := singleton_out_snd_eq hy
  subst hyEq
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : ((outputSurfRegionAt out0 allOuts[oi].dims (packedOutOffset allOuts oi)).port.base +
      ch * (outputSurfRegionAt out0 allOuts[oi].dims (packedOutOffset allOuts oi)).port.chanStride +
      r * (outputSurfRegionAt out0 allOuts[oi].dims (packedOutOffset allOuts oi)).port.rowStride + xb) / 2 <
      (Array.replicate (out0.span.toNat / 2) (none : Option UInt16)).size
  · rw [Array.getElem?_eq_getElem hlt, Option.getD_some]; simp
  · rw [Array.getElem?_eq_none (by omega)]; rfl

theorem allSlotsCleanPad_of_nonOutputWrite {out0 : ValidatedSurface} {allOuts : Array DagAneOutput}
    {dst : MemRegion} {d : TensorDims} {st st' : ProgState}
    (hSlots : AllSlotsCleanPad out0 allOuts st)
    (hStep : OutWriteStep out0 dst d st st')
    (hNoOut : ∀ addr sp, dst.target ≠ .outputSurf addr sp) :
    AllSlotsCleanPad out0 allOuts st' := by
  have hEq : st'.outputs = st.outputs := hStep.2.1 (fun sp => hNoOut out0.sect.addr sp)
  refine ⟨outSingle_of_outWriteStep hStep hSlots.1, fun oi hoi sp ht hlay y' hy' => ?_⟩
  rw [hEq] at hy'
  exact hSlots.2 oi hoi sp ht hlay y' hy'

/-- Preserves `AllSlotsCleanPad` across an H-strip write into slot `oi` rows `[y0, y1)`! -/
theorem allSlotsCleanPad_of_hStripWrite {out0 : ValidatedSurface} {allOuts : Array DagAneOutput}
    {oi y0 y1 : Nat} {dst : MemRegion} {st st' : ProgState}
    (hoi : oi < allOuts.size) (hy0 : y0 < y1) (hy1 : y1 ≤ allOuts[oi].dims.h)
    (hSlots : AllSlotsCleanPad out0 allOuts st)
    (hStep : OutWriteStep out0 dst { allOuts[oi].dims with h := y1 - y0 } st st')
    (hEquiv : memRegionEquiv { allOuts[oi].dims with h := y1 - y0 } dst
      ({ target := .outputSurf out0.sect.addr out0.span.toNat, port := { layout := .chw, base := packedOutOffset allOuts oi + y0 * surfRow allOuts[oi].dims, chanStride := surfPlane allOuts[oi].dims, rowStride := surfRow allOuts[oi].dims } } : MemRegion) = true) :
    AllSlotsCleanPad out0 allOuts st' := by
  let di := allOuts[oi].dims
  let dStrip : TensorDims := { di with h := y1 - y0 }
  rcases memRegionEquiv_elim hEquiv with ⟨hTgt, hLay, hBase, hRow, hChan⟩
  refine ⟨outSingle_of_outWriteStep hStep hSlots.1, fun oj hoj spJ htJ hlayJ y' hy' ch r xb hch hr hxbLo hxbHi hxbEv => ?_⟩
  rcases hSlots.1 with ⟨y, hy⟩
  have htD : dst.target = .outputSurf out0.sect.addr out0.span.toNat := hTgt
  rcases (hStep.2.2 out0.span.toNat htD).2 y hy with ⟨y'', hy'', _, hPres⟩
  rw [hy''] at hy'
  have hyEq : y'' = y' := singleton_out_snd_eq hy'
  subst hyEq
  let dj := allOuts[oj].dims
  let offJ := packedOutOffset allOuts oj
  let b := offJ + ch * surfPlane dj + r * surfRow dj + xb
  have hbEv : b % 2 = 0 := by
    have h1 := packedOutOffset_dvd64 allOuts oj
    have h2 : (ch * surfPlane dj) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64 dj]; simp
    have h3 : (r * surfRow dj) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64 dj]; simp
    omega
  have hCoordNone : dst.port.coordOf dStrip.c dStrip.h dStrip.w b = none := by
    have hxbHi' : xb < surfRow dj := hxbHi
    by_cases hEqIdx : oj = oi
    · subst hEqIdx
      unfold MemPort.coordOf
      rw [hLay]
      split
      · rfl
      · rename_i hge
        dsimp only []
        have hge' : dst.port.base ≤ b := Nat.not_lt.mp hge
        have hBaseEq : dst.port.base = offJ + y0 * surfRow dj := hBase
        by_cases hchLt : (b - dst.port.base) / dst.port.chanStride < dStrip.c
        · have hSubMod : (b - dst.port.base) % surfRow dj = xb := by
            have hSubAdd : (b - dst.port.base) + y0 * surfRow dj = ch * (dj.h * surfRow dj) + r * surfRow dj + xb := by
              have hbDef : b = offJ + ch * (dj.h * surfRow dj) + r * surfRow dj + xb := rfl
              omega
            have hModAdd : ((b - dst.port.base) + y0 * surfRow dj) % surfRow dj = xb := by
              rw [hSubAdd]
              have h1 : (ch * (dj.h * surfRow dj)) % surfRow dj = 0 := by
                rw [← Nat.mul_assoc, Nat.mul_mod_left]
              have h2 : (r * surfRow dj) % surfRow dj = 0 := Nat.mul_mod_left r (surfRow dj)
              rw [Nat.add_mod, Nat.add_mod (ch * _), h1, h2, Nat.zero_add, Nat.zero_mod, Nat.zero_add,
                Nat.mod_mod, Nat.mod_eq_of_lt hxbHi']
            rw [Nat.add_mul_mod_self_right] at hModAdd
            exact hModAdd
          rcases hRow with hr1 | hrEq
          · by_cases hrl : (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride < dStrip.h
            · have hq0 : (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride = 0 :=
                Nat.lt_one_iff.mp (hr1 ▸ hrl)
              have hdiv := Nat.div_add_mod ((b - dst.port.base) % dst.port.chanStride) dst.port.rowStride
              rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
              have hModEq : (b - dst.port.base) % dst.port.chanStride % surfRow dj = xb := by
                rcases hChan with hc1 | hcEq
                · have hqc0 : (b - dst.port.base) / dst.port.chanStride = 0 :=
                    Nat.lt_one_iff.mp (hc1 ▸ hchLt)
                  have hdivC := Nat.div_add_mod (b - dst.port.base) dst.port.chanStride
                  rw [hqc0, Nat.mul_zero, Nat.zero_add] at hdivC; rw [hdivC]; exact hSubMod
                · have hcEq' : dst.port.chanStride = dj.h * surfRow dj := hcEq
                  rw [hcEq', mod_mod_of_dvd (Nat.mul_mod_left dj.h (surfRow dj)), hSubMod]
              have hRemGe : (b - dst.port.base) % dst.port.chanStride ≥ xb := by
                have := Nat.mod_le ((b - dst.port.base) % dst.port.chanStride) (surfRow dj)
                omega
              have hNotLt : ¬ ((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < dStrip.w) := by
                rw [hdiv]; have hwEq : dStrip.w = allOuts[oj].dims.w := rfl; omega
              simp [hNotLt]
            · simp [hrl]
          · have hModEq : (b - dst.port.base) % dst.port.chanStride % dst.port.rowStride = xb := by
              rw [hrEq]
              rcases hChan with hc1 | hcEq
              · have hqc0 : (b - dst.port.base) / dst.port.chanStride = 0 :=
                  Nat.lt_one_iff.mp (hc1 ▸ hchLt)
                have hdivC := Nat.div_add_mod (b - dst.port.base) dst.port.chanStride
                rw [hqc0, Nat.mul_zero, Nat.zero_add] at hdivC; rw [hdivC]; exact hSubMod
              · have hcEq' : dst.port.chanStride = dj.h * surfRow dj := hcEq
                rw [hcEq', mod_mod_of_dvd (Nat.mul_mod_left dj.h (surfRow dj)), hSubMod]
            have hNotLt : ¬ ((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < dStrip.w) := by
              rw [hModEq]; have hwEq : dStrip.w = allOuts[oj].dims.w := rfl; omega
            simp [hNotLt]
        · simp [hchLt]
    · have hbLtJ : b < offJ + surfSpan dj := by
        have h1 : ch * (dj.h * surfRow dj) + r * surfRow dj + xb < dj.c * (dj.h * surfRow dj) := by
          rw [Nat.add_assoc]; exact mul_add_lt_mul hch (mul_add_lt_mul hr hxbHi')
        have hbDef : b = offJ + ch * (dj.h * surfRow dj) + r * surfRow dj + xb := rfl
        have hsDef : surfSpan dj = dj.c * (dj.h * surfRow dj) := rfl
        omega
      have hExtLe : dst.port.base + dst.port.extent dStrip.c dStrip.h dStrip.w ≤
          packedOutOffset allOuts oi + surfSpan di := by
        have hsD := hStep.1.2.2.2; unfold memPortStridesOk at hsD; rw [hLay] at hsD
        rcases hsD with ⟨_, hrow64, hch64, _, _⟩
        unfold MemPort.extent; rw [hLay]; dsimp only []
        have hA64 : ((dStrip.h - 1) * dst.port.rowStride + (dStrip.c - 1) * dst.port.chanStride) % 64 = 0 := by
          have h1 : ((dStrip.h - 1) * dst.port.rowStride) % 64 = 0 := by rw [Nat.mul_mod, hrow64]; simp
          have h2 : ((dStrip.c - 1) * dst.port.chanStride) % 64 = 0 := by rw [Nat.mul_mod, hch64]; simp
          omega
        rw [show 2 * dStrip.w + (dStrip.h - 1) * dst.port.rowStride + (dStrip.c - 1) * dst.port.chanStride =
            ((dStrip.h - 1) * dst.port.rowStride + (dStrip.c - 1) * dst.port.chanStride) + 2 * dStrip.w by omega,
          alignUp64_add_left hA64]
        have h1 : (dStrip.h - 1) * dst.port.rowStride = (y1 - y0 - 1) * surfRow di := by
          rcases hRow with hr1 | hrEq
          · have hr1' : dStrip.h = 1 := hr1
            have h0 : dStrip.h - 1 = 0 := by omega
            have h0' : y1 - y0 - 1 = 0 := by omega
            simp [h0, h0']
          · rw [hrEq]
        have h2 : (dStrip.c - 1) * dst.port.chanStride = (di.c - 1) * surfPlane di := by
          rcases hChan with hc1 | hcEq
          · have hc1' : dStrip.c = 1 := hc1
            have h0 : dStrip.c - 1 = 0 := by omega
            have h0' : di.c - 1 = 0 := by omega
            simp [h0, h0']
          · rw [hcEq]
        rw [hBase, h1, h2]
        have hsrEq : alignUp (2 * dStrip.w) 64 = surfRow di := rfl
        rw [hsrEq]
        have hsp : surfSpan di = (di.c - 1) * surfPlane di + di.h * surfRow di := by
          have hcPos : 0 < di.c := hStep.1.1
          unfold surfSpan surfPlane
          cases hC : di.c with
          | zero => omega
          | succ k => simp [Nat.add_mul]
        have hyLe : y0 + (y1 - y0 - 1) + 1 ≤ di.h := by have hy1' : y1 ≤ di.h := hy1; omega
        have hyMul : (y0 + (y1 - y0 - 1) + 1) * surfRow di ≤ di.h * surfRow di :=
          Nat.mul_le_mul_right _ hyLe
        have hExpand : y0 * surfRow di + (y1 - y0 - 1) * surfRow di + surfRow di =
            (y0 + (y1 - y0 - 1) + 1) * surfRow di := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hBaseGoal : ({ target := .outputSurf out0.sect.addr out0.span.toNat, port := { layout := .chw, base := packedOutOffset allOuts oi + y0 * surfRow allOuts[oi].dims, chanStride := surfPlane allOuts[oi].dims, rowStride := surfRow allOuts[oi].dims } } : MemRegion).port.base =
            packedOutOffset allOuts oi + y0 * surfRow di := rfl
        rw [hBaseGoal]
        omega
      have hDisjB : b < dst.port.base ∨ dst.port.base + dst.port.extent dStrip.c dStrip.h dStrip.w ≤ b := by
        have hBaseGoal : dst.port.base = packedOutOffset allOuts oi + y0 * surfRow di := hBase
        have hExtLe' : dst.port.base + dst.port.extent dStrip.c dStrip.h dStrip.w ≤
            packedOutOffset allOuts oi + surfSpan (allOuts[oi]'(by omega)).dims := hExtLe
        by_cases hlt : oj < oi
        · left
          have hm := packedOutOffset_mono allOuts hlt (Nat.le_of_lt hoi)
          have hbLtJ' : b < packedOutOffset allOuts oj + surfSpan (allOuts[oj]'(by omega)).dims := hbLtJ
          omega
        · right
          have hgt : oi < oj := by omega
          have hm := packedOutOffset_mono allOuts hgt (Nat.le_of_lt hoj)
          have hbGe : packedOutOffset allOuts oj ≤ b := by dsimp only [b, offJ]; omega
          omega
      exact memPort_coordOf_disjoint hStep.1.2.2.2 hStep.1.1 hStep.1.2.1 hStep.1.2.2.1 hDisjB
  change y''.getD (b / 2) none = none
  rcases hPres b hbEv hCoordNone with hNone | hEqOld
  · exact hNone
  · rw [hEqOld]
    exact hSlots.2 oj hoj spJ htJ hlayJ y hy ch r xb hch hr hxbLo hxbHi hxbEv

/-- Preserves `AllSlotsCleanPad` across a W-strip write into slot `oi` columns `[w0, w0 + curW)`
    (`d.h = 1`, `w0 + curW ≤ d.w`)! -/
theorem allSlotsCleanPad_of_wStripWrite {out0 : ValidatedSurface} {allOuts : Array DagAneOutput}
    {oi w0 curW : Nat} {dst : MemRegion} {st st' : ProgState}
    (hoi : oi < allOuts.size) (hH1 : allOuts[oi].dims.h = 1) (hwEnd : w0 + curW ≤ allOuts[oi].dims.w)
    (hSlots : AllSlotsCleanPad out0 allOuts st)
    (hStep : OutWriteStep out0 dst { allOuts[oi].dims with w := curW } st st')
    (hEquiv : memRegionEquiv { allOuts[oi].dims with w := curW } dst
      { target := .outputSurf out0.sect.addr out0.span.toNat, port := { layout := .chw, base := packedOutOffset allOuts oi + 2 * w0, chanStride := surfPlane allOuts[oi].dims, rowStride := surfRow allOuts[oi].dims } } = true) :
    AllSlotsCleanPad out0 allOuts st' := by
  let di := allOuts[oi].dims
  let dStrip : TensorDims := { di with w := curW }
  rcases memRegionEquiv_elim hEquiv with ⟨hTgt, hLay, hBase, _, hChan⟩
  refine ⟨outSingle_of_outWriteStep hStep hSlots.1, fun oj hoj spJ htJ hlayJ y' hy' ch r xb hch hr hxbLo hxbHi hxbEv => ?_⟩
  rcases hSlots.1 with ⟨y, hy⟩
  rcases (hStep.2.2 out0.span.toNat hTgt).2 y hy with ⟨y'', hy'', _, hPres⟩
  rw [hy''] at hy'
  have hyEq : y'' = y' := singleton_out_snd_eq hy'
  subst hyEq
  let dj := allOuts[oj].dims
  let offJ := packedOutOffset allOuts oj
  let b := offJ + ch * surfPlane dj + r * surfRow dj + xb
  have hbEv : b % 2 = 0 := by
    have h1 := packedOutOffset_dvd64 allOuts oj
    have h2 : (ch * surfPlane dj) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64 dj]; simp
    have h3 : (r * surfRow dj) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64 dj]; simp
    omega
  have hCoordNone : dst.port.coordOf dStrip.c dStrip.h dStrip.w b = none := by
    have hxbHi' : xb < surfRow dj := hxbHi
    by_cases hEqIdx : oj = oi
    · subst hEqIdx
      have hr0 : r = 0 := by omega
      subst hr0
      unfold MemPort.coordOf
      rw [hLay]
      split
      · rfl
      · rename_i hge
        dsimp only []
        have hge' : dst.port.base ≤ b := Nat.not_lt.mp hge
        have hBaseEq : dst.port.base = offJ + 2 * w0 := hBase
        have hspEq : surfPlane dj = surfRow dj := by unfold surfPlane; rw [hH1, Nat.one_mul]
        by_cases hchLt : (b - dst.port.base) / dst.port.chanStride < dStrip.c
        · by_cases hrLt : (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride < dStrip.h
          · have hrq0 : (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride = 0 :=
              Nat.lt_one_iff.mp (hH1 ▸ hrLt)
            have hdivR := Nat.div_add_mod ((b - dst.port.base) % dst.port.chanStride) dst.port.rowStride
            rw [hrq0, Nat.mul_zero, Nat.zero_add] at hdivR
            have hSubEq : b - dst.port.base = ch * surfRow dj + (xb - 2 * w0) := by
              have hbDef : b = offJ + ch * surfPlane dj + 0 * surfRow dj + xb := rfl
              rw [hspEq] at hbDef
              omega
            have hRemGe : (b - dst.port.base) % dst.port.chanStride ≥ xb - 2 * w0 := by
              rcases hChan with hc1 | hcEq
              · have hcq0 : (b - dst.port.base) / dst.port.chanStride = 0 :=
                  Nat.lt_one_iff.mp (hc1 ▸ hchLt)
                have hdivC := Nat.div_add_mod (b - dst.port.base) dst.port.chanStride
                rw [hcq0, Nat.mul_zero, Nat.zero_add] at hdivC
                rw [hdivC, hSubEq]; omega
              · rw [hcEq, hspEq, hSubEq]
                have hlt : xb - 2 * w0 < surfRow dj := by omega
                rw [(div_mod_linear (a := ch) hlt).2]
                exact Nat.le_refl _
            have hNotLt : ¬ ((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < dStrip.w) := by
              rw [hdivR]; have hwEq : dStrip.w = curW := rfl; omega
            simp [hNotLt]
          · simp [hrLt]
        · simp [hchLt]
    · have hbLtJ : b < offJ + surfSpan dj := by
        have h1 : ch * (dj.h * surfRow dj) + r * surfRow dj + xb < dj.c * (dj.h * surfRow dj) := by
          rw [Nat.add_assoc]; exact mul_add_lt_mul hch (mul_add_lt_mul hr hxbHi')
        have hbDef : b = offJ + ch * (dj.h * surfRow dj) + r * surfRow dj + xb := rfl
        have hsDef : surfSpan dj = dj.c * (dj.h * surfRow dj) := rfl
        omega
      have hExtLe : dst.port.base + dst.port.extent dStrip.c dStrip.h dStrip.w ≤
          packedOutOffset allOuts oi + surfSpan di := by
        have hsD := hStep.1.2.2.2; unfold memPortStridesOk at hsD; rw [hLay] at hsD
        rcases hsD with ⟨hb64, _, hch64, _, _⟩
        have hBaseGoal : dst.port.base = packedOutOffset allOuts oi + 2 * w0 := hBase
        have h2w0_64 : (2 * w0) % 64 = 0 := by
          have := packedOutOffset_dvd64 allOuts oi; rw [hBaseGoal] at hb64; omega
        unfold MemPort.extent; rw [hLay]; dsimp only []
        have hdh1 : dStrip.h - 1 = 0 := by have : dStrip.h = 1 := hH1; omega
        rw [hdh1, Nat.zero_mul, Nat.add_zero]
        have hC64 : ((dStrip.c - 1) * dst.port.chanStride) % 64 = 0 := by
          rw [Nat.mul_mod, hch64]; simp
        rw [show 2 * dStrip.w + (dStrip.c - 1) * dst.port.chanStride =
            (dStrip.c - 1) * dst.port.chanStride + 2 * dStrip.w by omega,
          alignUp64_add_left hC64]
        have hCeq : (dStrip.c - 1) * dst.port.chanStride = (di.c - 1) * surfPlane di := by
          rcases hChan with hc1 | hcEq
          · have hc1' : dStrip.c = 1 := hc1
            have h0 : dStrip.c - 1 = 0 := by omega
            have h0' : di.c - 1 = 0 := by omega
            simp [h0, h0']
          · rw [hcEq]
        rw [hBaseGoal, hCeq]
        have hAlignW : 2 * w0 + alignUp (2 * curW) 64 ≤ surfRow di := by
          rw [← alignUp64_add_left h2w0_64]
          have hw2 : 2 * w0 + 2 * curW ≤ surfRow di := by
            have := alignUp64_ge (2 * di.w)
            have hsr : surfRow di = alignUp (2 * di.w) 64 := rfl
            have hwEnd' : w0 + curW ≤ di.w := hwEnd
            omega
          exact alignUp64_le_of_le_dvd hw2 (surfRow_dvd64 di)
        have hsp : surfSpan di = (di.c - 1) * surfPlane di + surfRow di := by
          have hcPos : 0 < di.c := hStep.1.1
          unfold surfSpan surfPlane
          rw [hH1, Nat.one_mul]
          cases hC : di.c with
          | zero => omega
          | succ k => simp [Nat.add_mul]
        have hdw : dStrip.w = curW := rfl
        rw [hdw]
        omega
      have hDisjB : b < dst.port.base ∨ dst.port.base + dst.port.extent dStrip.c dStrip.h dStrip.w ≤ b := by
        have hBaseGoal : dst.port.base = packedOutOffset allOuts oi + 2 * w0 := hBase
        have hExtLe' : dst.port.base + dst.port.extent dStrip.c dStrip.h dStrip.w ≤
            packedOutOffset allOuts oi + surfSpan (allOuts[oi]'(by omega)).dims := hExtLe
        by_cases hlt : oj < oi
        · left
          have hm := packedOutOffset_mono allOuts hlt (Nat.le_of_lt hoi)
          have hbLtJ' : b < packedOutOffset allOuts oj + surfSpan (allOuts[oj]'(by omega)).dims := hbLtJ
          omega
        · right
          have hgt : oi < oj := by omega
          have hm := packedOutOffset_mono allOuts hgt (Nat.le_of_lt hoj)
          have hbGe : packedOutOffset allOuts oj ≤ b := by dsimp only [b, offJ]; omega
          omega
      exact memPort_coordOf_disjoint hStep.1.2.2.2 hStep.1.1 hStep.1.2.1 hStep.1.2.2.1 hDisjB
  change y''.getD (b / 2) none = none
  rcases hPres b hbEv hCoordNone with hNone | hEqOld
  · exact hNone
  · rw [hEqOld]
    exact hSlots.2 oj hoj spJ htJ hlayJ y hy ch r xb hch hr hxbLo hxbHi hxbEv

/-- Preserves single-output `CleanRowPadding` across a 2D-strip tile write into `[y0, y1) × [x0, x1)`! -/
theorem cleanRowPadding_of_2dStripWrite {out0 : ValidatedSurface} {fullDims : TensorDims}
    {y0 y1 x0 x1 : Nat} {dst : MemRegion} {st st' : ProgState}
    (hx0 : x0 ≤ x1) (hx1 : x1 ≤ fullDims.w)
    (hSing : OutSingle out0 st)
    (hClean : CleanRowPadding out0 (outputSurfRegionAt out0 fullDims 0) fullDims st)
    (hStep : OutWriteStep out0 dst { fullDims with h := y1 - y0, w := x1 - x0 } st st')
    (hDstEq : dst = { target := .outputSurf out0.sect.addr out0.span.toNat, port := { layout := .chw, base := y0 * surfRow fullDims + 2 * x0, chanStride := surfPlane fullDims, rowStride := surfRow fullDims } }) :
    CleanRowPadding out0 (outputSurfRegionAt out0 fullDims 0) fullDims st' := by
  intro sp ht hlay y' hy' ch r xb hch hr hxbLo hxbHi hxbEv
  rcases hSing with ⟨y, hy⟩
  have htD : dst.target = .outputSurf out0.sect.addr out0.span.toNat := by rw [hDstEq]
  rcases (hStep.2.2 out0.span.toNat htD).2 y hy with ⟨y'', hy'', _, hPres⟩
  rw [hy''] at hy'
  have hyEq : y'' = y' := singleton_out_snd_eq hy'
  subst hyEq
  let b := 0 + ch * surfPlane fullDims + r * surfRow fullDims + xb
  have hbEv : b % 2 = 0 := by
    have h1 : (ch * surfPlane fullDims) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64 fullDims]; simp
    have h2 : (r * surfRow fullDims) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64 fullDims]; simp
    omega
  have hxbHi' : xb < surfRow fullDims := hxbHi
  have hCoordNone : dst.port.coordOf fullDims.c (y1 - y0) (x1 - x0) b = none := by
    rw [hDstEq]
    unfold MemPort.coordOf
    dsimp only []
    split
    · rfl
    · rename_i hge
      have hge' : y0 * surfRow fullDims + 2 * x0 ≤ b := Nat.not_lt.mp hge
      have hSubAdd : (b - (y0 * surfRow fullDims + 2 * x0)) + y0 * surfRow fullDims =
          ch * (fullDims.h * surfRow fullDims) + r * surfRow fullDims + (xb - 2 * x0) := by
        have hbDef : b = 0 + ch * (fullDims.h * surfRow fullDims) + r * surfRow fullDims + xb := rfl
        omega
      have hModSub : (b - (y0 * surfRow fullDims + 2 * x0)) % surfRow fullDims = xb - 2 * x0 := by
        have hModAdd : ((b - (y0 * surfRow fullDims + 2 * x0)) + y0 * surfRow fullDims) % surfRow fullDims =
            xb - 2 * x0 := by
          rw [hSubAdd]
          have h1 : (ch * (fullDims.h * surfRow fullDims)) % surfRow fullDims = 0 := by
            rw [← Nat.mul_assoc, Nat.mul_mod_left]
          have h2 : (r * surfRow fullDims) % surfRow fullDims = 0 := Nat.mul_mod_left r _
          rw [Nat.add_mod, Nat.add_mod (ch * _), h1, h2, Nat.zero_add, Nat.zero_mod, Nat.zero_add,
            Nat.mod_mod, Nat.mod_eq_of_lt (by omega : xb - 2 * x0 < surfRow fullDims)]
        rw [Nat.add_mul_mod_self_right] at hModAdd
        exact hModAdd
      have hModPlane : (b - (y0 * surfRow fullDims + 2 * x0)) % surfPlane fullDims % surfRow fullDims =
          xb - 2 * x0 := by
        unfold surfPlane
        rw [mod_mod_of_dvd (Nat.mul_mod_left fullDims.h (surfRow fullDims)), hModSub]
      rw [hModPlane]
      have hNotLt : ¬ ((xb - 2 * x0) / 2 < x1 - x0) := by omega
      simp [hNotLt]
  change y''.getD (b / 2) none = none
  rcases hPres b hbEv hCoordNone with hNone | hEqOld
  · exact hNone
  · rw [hEqOld]
    exact hClean sp ht hlay y hy ch r xb hch hr hxbLo hxbHi hxbEv

end Vane.Proofs.Elf.OutputPadding

