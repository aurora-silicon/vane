module

public import Vane.Proofs.Elf.OutputPadding.Core
import all Vane.Backend.ValidateDag
import Vane.Proofs.Elf.OutputPadding.Pres
import Vane.Proofs.Elf.OutputPadding.Ops
import Vane.Proofs.Elf.OutputPadding.Tasks
import Vane.Proofs.Elf.OutputPadding.Dag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.PackedInput
import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.MachinePortHelpers.Arith

public section

/-!
# HWX Output Row-Padding Cleanliness — Multi-DAG Helper Lemmas (`Vane.Proofs.Elf.OutputPaddingMultiDagHelpers`)

Proves per-construct `LiveCleanPad` / `CleanRowPadding` preservation lemmas for `initDagLoc`,
`validateUnpackInputs`, materialized/zero-copy `concat`, SOK slice chains, and tiled `matmul`
slices, composed in `Vane.Proofs.Elf.OutputPaddingMultiDag`.
-/

namespace Vane.Proofs.Elf.OutputPadding

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.TaskStream
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 1. `initDagLoc` and `validateUnpackInputs`
-- ============================================================================

theorem regionValid_base64 {r : MemRegion} {d : TensorDims} (h : RegionValid r d) :
    r.port.base % 64 = 0 := by
  have hs := h.2.2.2; unfold memPortStridesOk at hs
  cases hl : r.port.layout <;> rw [hl] at hs <;> exact hs.1

theorem regionValid_chw_strides {r : MemRegion} {d : TensorDims} (h : RegionValid r d)
    (hLay : r.port.layout = .chw) :
    r.port.base % 64 = 0 ∧ r.port.rowStride % 64 = 0 ∧ r.port.chanStride % 64 = 0 := by
  have hs := h.2.2.2; unfold memPortStridesOk at hs; rw [hLay] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

private theorem memPort_coordOf_some_chw {p : MemPort} {c h w b cq rq xq : Nat}
    (hLay : p.layout = .chw)
    (hEq : p.coordOf c h w b = some (cq, rq, xq)) :
    cq < c ∧ rq < h ∧ xq < w ∧ b = p.base + cq * p.chanStride + rq * p.rowStride + 2 * xq := by
  unfold MemPort.coordOf at hEq; rw [hLay] at hEq
  split at hEq
  · cases hEq
  · rename_i hge; simp only [Nat.not_lt] at hge
    dsimp only at hEq
    split at hEq
    · rename_i hCond; cases hEq
      rcases hCond with ⟨hcq, hrq, hev, hxq⟩
      have h1 : (b - p.base) / p.chanStride * p.chanStride + (b - p.base) % p.chanStride = b - p.base := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have h2 : (b - p.base) % p.chanStride / p.rowStride * p.rowStride +
          (b - p.base) % p.chanStride % p.rowStride = (b - p.base) % p.chanStride := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have h3 : 2 * ((b - p.base) % p.chanStride % p.rowStride / 2) =
          (b - p.base) % p.chanStride % p.rowStride := by omega
      exact ⟨hcq, hrq, hxq, by omega⟩
    · cases hEq

private theorem cleanRowPadding_inputSurf {out0 : ValidatedSurface} {s : ValidatedSurface}
    {d : TensorDims} {off : Nat} {st : ProgState} :
    CleanRowPadding out0 (inputSurfRegionAt s d off) d st := by
  intro _ ht; cases ht

private theorem initRuntimeDagLoc_ok {out0 : ValidatedSurface} {inputsNormed : Bool} {st : ProgState} :
    ∀ {ins : List ValidatedSurface} {inps : List DagAneInput} {loc : LiveLocMap},
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) →
      initRuntimeDagLoc inputsNormed ins inps = .ok loc →
      ∀ v reg d n, (v, reg, d, n) ∈ loc → RegionValid reg d ∧ CleanRowPadding out0 reg d st
  | [], [], loc, _, hVal => by cases hVal; intro _ _ _ _ hm; cases hm
  | s :: ss, inp :: inps, loc, hPos, hVal => by
    unfold initRuntimeDagLoc at hVal
    (try dsimp only [] at hVal); have ⟨_hSt, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨rest, hRest, hVal⟩ := except_bind_ok hVal; cases hVal
    intro v reg d n hm
    rcases List.mem_cons.mp hm with hEq | hIn
    · rcases Prod.mk.inj hEq with ⟨_, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      rcases hPos inp List.mem_cons_self with ⟨hc, hh, hw⟩
      exact ⟨regionValid_canonChw (.inputSurf s.sect.addr s.span.toNat) 0 inp.dims (by simp) hc hh hw,
        fun _ ht => by cases ht⟩
    · exact initRuntimeDagLoc_ok (fun x hx => hPos x (List.mem_cons_of_mem _ hx)) hRest v reg d n hIn
  | [], _ :: _, _, _, hVal => by cases hVal
  | _ :: _, [], _, _, hVal => by cases hVal

private theorem initStaticDagLoc_ok {out0 : ValidatedSurface} {constSurf : ValidatedSurface}
    {slots : List (DagAneInput × Nat)} {st : ProgState} :
    ∀ {inps : List DagAneInput} {loc : LiveLocMap},
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) →
      initStaticDagLoc constSurf slots inps = .ok loc →
      ∀ v reg d n, (v, reg, d, n) ∈ loc → RegionValid reg d ∧ CleanRowPadding out0 reg d st
  | [], loc, _, hVal => by cases hVal; intro _ _ _ _ hm; cases hm
  | inp :: inps, loc, hPos, hVal => by
    unfold initStaticDagLoc at hVal
    (try dsimp only [] at hVal); have ⟨_hSt, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨p, _hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨_, off⟩
    (try dsimp only [] at hVal); have ⟨hOff, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨rest, hRest, hVal⟩ := except_bind_ok hVal; cases hVal
    simp only [Bool.and_eq_true, beq_iff_eq] at hOff
    intro v reg d n hm
    rcases List.mem_cons.mp hm with hEq | hIn
    · rcases Prod.mk.inj hEq with ⟨_, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      rcases hPos inp List.mem_cons_self with ⟨hc, hh, hw⟩
      exact ⟨regionValid_canonChw (.inputSurf constSurf.sect.addr constSurf.span.toNat) off inp.dims
        hOff.1.1 hc hh hw, cleanRowPadding_inputSurf⟩
    · exact initStaticDagLoc_ok (fun x hx => hPos x (List.mem_cons_of_mem _ hx)) hRest v reg d n hIn

private theorem initDedicatedRuntimeDagLoc_ok {out0 : ValidatedSurface} {inputsNormed : Bool}
    {rtArr : Array DagAneInput} {st : ProgState}
    (hPos : ∀ inp ∈ rtArr.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ {surfs : List ValidatedSurface} {idxs : List Nat} {loc : LiveLocMap},
      initDedicatedRuntimeDagLoc inputsNormed rtArr surfs idxs = .ok loc →
      ∀ v reg d n, (v, reg, d, n) ∈ loc → RegionValid reg d ∧ CleanRowPadding out0 reg d st
  | [], [], loc, hVal => by cases hVal; intro _ _ _ _ hm; cases hm
  | s :: ss, idx :: idxs, loc, hVal => by
    unfold initDedicatedRuntimeDagLoc at hVal
    (try dsimp only [] at hVal); have ⟨inp, hInp, hVal⟩ := ex_reqSome_ok hVal; (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨rest, hRest, hVal⟩ := except_bind_ok hVal; cases hVal
    intro v reg d n hm
    rcases List.mem_cons.mp hm with hEq | hIn
    · rcases Prod.mk.inj hEq with ⟨_, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      have hMem : inp ∈ rtArr.toList := by
        have hLt : idx < rtArr.size := by
          cases h : rtArr[idx]? with
          | none => rw [h] at hInp; cases hInp
          | some x =>
            exact (Array.getElem?_eq_some_iff.mp h).1
        have hEqI : rtArr[idx]'hLt = inp := by
          rw [Array.getElem?_eq_getElem hLt] at hInp; cases hInp; rfl
        rw [← hEqI]; exact Array.getElem_mem_toList hLt
      rcases hPos inp hMem with ⟨hc, hh, hw⟩
      exact ⟨regionValid_canonChw (.inputSurf s.sect.addr s.span.toNat) 0 inp.dims (by simp) hc hh hw,
        fun _ ht => by cases ht⟩
    · exact initDedicatedRuntimeDagLoc_ok hPos hRest v reg d n hIn
  | [], _ :: _, _, hVal => by cases hVal
  | _ :: _, [], _, hVal => by cases hVal

private theorem initPackedRuntimeDagLoc_ok {out0 : ValidatedSurface} {inputsNormed : Bool}
    {packedSurf : ValidatedSurface} {st : ProgState} :
    ∀ {slots : List PackedRuntimeSlot} {loc : LiveLocMap},
      (∀ sl ∈ slots, 0 < sl.inp.dims.c ∧ 0 < sl.inp.dims.h ∧ 0 < sl.inp.dims.w) →
      initPackedRuntimeDagLoc inputsNormed packedSurf slots = .ok loc →
      ∀ v reg d n, (v, reg, d, n) ∈ loc → RegionValid reg d ∧ CleanRowPadding out0 reg d st
  | [], loc, _, hVal => by cases hVal; intro _ _ _ _ hm; cases hm
  | sl :: rest, loc, hPos, hVal => by
    unfold initPackedRuntimeDagLoc at hVal
    (try dsimp only [] at hVal); have ⟨hOff, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨restLoc, hRest, hVal⟩ := except_bind_ok hVal; cases hVal
    simp only [Bool.and_eq_true, beq_iff_eq] at hOff
    intro v reg d n hm
    rcases List.mem_cons.mp hm with hEq | hIn
    · rcases Prod.mk.inj hEq with ⟨_, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      rcases hPos sl List.mem_cons_self with ⟨hc, hh, hw⟩
      exact ⟨regionValid_canonChw (.inputSurf packedSurf.sect.addr packedSurf.span.toNat) sl.byteOff
        sl.inp.dims hOff.1.1 hc hh hw, cleanRowPadding_inputSurf⟩
    · exact initPackedRuntimeDagLoc_ok (fun x hx => hPos x (List.mem_cons_of_mem _ hx)) hRest v reg d n hIn

theorem initDagLoc_liveCleanPad {out0 : ValidatedSurface} {inputsNormed : Bool}
    {ins : List ValidatedSurface} {inps : List DagAneInput} {nodes : List DagAneNode}
    {loc : LiveLocMap} {st : ProgState}
    (hSing : OutSingle out0 st)
    (hPos : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hVal : initDagLoc inputsNormed ins inps nodes = .ok loc) :
    LiveCleanPad out0 loc st := by
  refine ⟨hSing, ?_⟩
  unfold initDagLoc at hVal
  (try dsimp only [] at hVal); have ⟨_hOrd, hVal⟩ := ex_guard_ok hVal
  have hRtPos : ∀ inp ∈ inps.filter (!·.isStatic), 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w :=
    fun inp hm => hPos inp (List.mem_filter.mp hm).1
  have hStPos : ∀ inp ∈ inps.filter (·.isStatic), 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w :=
    fun inp hm => hPos inp (List.mem_filter.mp hm).1
  split at hVal
  · split at hVal
    · exact initRuntimeDagLoc_ok hRtPos hVal
    · (try dsimp only [] at hVal); have ⟨_hLen, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨cS, _hcS, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal
      (try dsimp only [] at hVal); have ⟨rtLoc, hRt, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨stLoc, hSt, hVal⟩ := except_bind_ok hVal; cases hVal
      intro v reg d n hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact initRuntimeDagLoc_ok hRtPos hRt v reg d n h1
      · exact initStaticDagLoc_ok hStPos hSt v reg d n h2
  · (try dsimp only [] at hVal); have ⟨_hLen, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨pS, _hpS, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨dedLoc, hDed, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨packLoc, hPack, hVal⟩ := except_bind_ok hVal
    have hSlotPos : ∀ sl ∈ (packRuntimeInputPlan inps nodes).packedSlots,
        0 < sl.inp.dims.c ∧ 0 < sl.inp.dims.h ∧ 0 < sl.inp.dims.w := by
      intro sl hsl
      rcases Vane.Proofs.packRuntimeInputPlan_slot_rtIdx hsl with ⟨hlt, hEq⟩
      rw [← hEq]; exact hRtPos _ (List.getElem_mem hlt)
    split at hVal
    · cases hVal
      intro v reg d n hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact initDedicatedRuntimeDagLoc_ok (by simpa using hRtPos) hDed v reg d n h1
      · exact initPackedRuntimeDagLoc_ok hSlotPos hPack v reg d n h2
    · (try dsimp only [] at hVal); have ⟨cS, _hcS, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨stLoc, hSt, hVal⟩ := except_bind_ok hVal; cases hVal
      intro v reg d n hm
      rcases List.mem_append.mp hm with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact initDedicatedRuntimeDagLoc_ok (by simpa using hRtPos) hDed v reg d n h1
        · exact initPackedRuntimeDagLoc_ok hSlotPos hPack v reg d n h2
      · exact initStaticDagLoc_ok hStPos hSt v reg d n h3

theorem validateUnpackInputs_cleanPad {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {tot : Nat} :
    ∀ {vids : List ValueId} {tid tid' : Nat} {tasks rem : List DecodedTask} {loc loc' : LiveLocMap}
      {st stEnd : ProgState},
      validateUnpackInputs info out0 vids tid tasks loc = .ok (tid', rem, loc') →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ LiveCleanPad out0 loc' st'
  | [], tid, tid', tasks, rem, loc, loc', st, stEnd, hVal, hRun, hLive => by
    simp only [validateUnpackInputs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl, rfl⟩; exact ⟨st, hRun, hLive⟩
  | vid :: restVids, tid, tid', tasks, rem, loc, loc', st, stEnd, hVal, hRun, hLive => by
    unfold validateUnpackInputs at hVal
    (try dsimp only [] at hVal); have ⟨pSrc, _hSrc, hVal⟩ := except_bind_ok hVal; rcases pSrc with ⟨curReg, d, curNorm⟩
    (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal
    cases tasks with
    | nil => cases hVal
    | cons task restTasks =>
      dsimp only at hVal
      (try dsimp only [] at hVal); have ⟨pDst, hCopy, hVal⟩ := except_bind_ok hVal; rcases pDst with ⟨dst, stages⟩
      (try dsimp only [] at hVal); have ⟨_u1, hDisj, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      have hStep := stepTask_validateDagViewCopy hSt1 hCopy
      have hLive1 := liveCleanPad_after_step (outId := vid) (p := fun k => k != vid) (norm := true)
        hLive hStep hDisj
      exact validateUnpackInputs_cleanPad hVal hRun1 hLive1

-- ============================================================================
-- 2. Multi-Task Node Helpers (CConcat, HwConcat, SOK Conv, Multi-Slice Matmul)
-- ============================================================================

private theorem outWriteStep_preserves_beforeBase {out0 : ValidatedSurface} {dst : MemRegion}
    {d : TensorDims} {st st' : ProgState} {sp b : Nat} {y : Surface UInt16}
    (hStep : OutWriteStep out0 dst d st st')
    (ht : dst.target = .outputSurf out0.sect.addr sp)
    (hLay : dst.port.layout = .chw)
    (hy : st.outputs = #[(out0, y)])
    (hbEv : b % 2 = 0) (hbLt : b < dst.port.base) :
    ∃ y', st'.outputs = #[(out0, y')] ∧ (y'.getD (b / 2) none = none ∨ y'.getD (b / 2) none = y.getD (b / 2) none) := by
  rcases (hStep.2.2 sp ht).2 y hy with ⟨y', hy', _, hPres⟩
  have hCoord : dst.port.coordOf d.c d.h d.w b = none := by
    unfold MemPort.coordOf
    rw [hLay]
    simp [Nat.not_le.mpr hbLt]
  exact ⟨y', hy', hPres b hbEv hCoord⟩

theorem cleanRowPadding_cPrefix_step {out0 : ValidatedSurface} {parentTgt : MemTarget}
    {parentBase cOff : Nat} {d outDims : TensorDims} {dst : MemRegion} {st st' : ProgState}
    (hSing : OutSingle out0 st)
    (hStep : OutWriteStep out0 dst d st st')
    (hEquiv : memRegionEquiv d dst { target := parentTgt, port := { layout := .chw, base := parentBase + cOff * surfPlane outDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } } = true)
    (hH : d.h = outDims.h) (hW : d.w = outDims.w)
    (hPrev : ∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
      ∀ ch r xb, ch < cOff → r < outDims.h → 2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
        y.getD ((parentBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none) :
    ∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y', st'.outputs = #[(out0, y')] →
      ∀ ch r xb, ch < cOff + d.c → r < outDims.h → 2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
        y'.getD ((parentBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none := by
  intro sp ht y' hy' ch r xb hch hr hxbLo hxbHi hxbEv
  rcases memRegionEquiv_elim hEquiv with ⟨hTgt, hLay, hBase, _, _⟩
  dsimp only at hTgt hLay hBase
  by_cases hlt : ch < cOff
  · rcases hSing with ⟨y, hy⟩
    have hbEv : (parentBase + ch * surfPlane outDims + r * surfRow outDims + xb) % 2 = 0 := by
      have h1 : (parentBase + cOff * surfPlane outDims) % 64 = 0 := hBase ▸ regionValid_base64 hStep.1
      have h2 : (cOff * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64]; simp
      have h3 : (ch * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64]; simp
      have h4 : (r * surfRow outDims) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64]; simp
      omega
    have hbLt : parentBase + ch * surfPlane outDims + r * surfRow outDims + xb < dst.port.base := by
      rw [hBase]
      have hrxb : r * surfRow outDims + xb < surfPlane outDims := by
        unfold surfPlane
        have h1 : r * surfRow outDims + xb < (r + 1) * surfRow outDims := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hxbHi _
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hr)
      have hch1 : (ch + 1) * surfPlane outDims ≤ cOff * surfPlane outDims :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hch1
      omega
    rcases outWriteStep_preserves_beforeBase hStep (hTgt.trans ht) hLay hy hbEv hbLt with ⟨y'', hy'', hEqY⟩
    rw [hy''] at hy'; have hY := singleton_out_snd_eq hy'; subst hY
    rcases hEqY with hNone | hOld
    · exact hNone
    · rw [hOld]; exact hPrev sp ht y hy ch r xb hlt hr hxbLo hxbHi hxbEv
  · have hCl := cleanRowPadding_of_memRegionEquiv hEquiv (cleanRowPadding_of_outWriteStep_self hStep hSing)
    have hOff : parentBase + ch * surfPlane outDims + r * surfRow outDims + xb =
        parentBase + cOff * surfPlane outDims + (ch - cOff) * surfPlane outDims + r * surfRow outDims + xb := by
      have h1 : cOff * surfPlane outDims + (ch - cOff) * surfPlane outDims = ch * surfPlane outDims := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
      omega
    rw [hOff]
    exact hCl sp ht rfl y' hy' (ch - cOff) r xb (by omega) (hH.symm ▸ hr) (hW.symm ▸ hxbLo) (hW.symm ▸ hxbHi) hxbEv

theorem validateDagMatCConcatRest_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat} :
    ∀ {tid cOff tid' : Nat} {vs : List ValueId} {ds : List TensorDims}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      (∀ d ∈ ds, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      cOff + cConcatSumC ds = outDims.c →
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase tid cOff vs ds tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      (∀ sp, dstTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
        ∀ ch r xb, ch < cOff → r < outDims.h → 2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
          y.getD ((dstBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none) →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
        LiveCleanPad out0 loc st' ∧
        CleanRowPadding out0 { target := dstTgt, port := { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st'
  | tid, cOff, tid', [], [], tasks, rem, st, stEnd, _, hSum, hVal, hRun, hLive, hPrev => by
    simp only [validateDagMatCConcatRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩
    simp only [cConcatSumC, Nat.add_zero] at hSum
    refine ⟨st, hRun, hLive, fun sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv =>
      hPrev sp ht y hy ch r xb (hSum.symm ▸ hch) hr hxbLo hxbHi hxbEv⟩
  | tid, cOff, tid', v :: vs, d :: ds, task :: tasks, rem, st, stEnd, hDs, hSum, hVal, hRun, hLive, hPrev => by
    unfold validateDagMatCConcatRest at hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_u1, hDisj, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    have hStep := stepTask_validateDagViewCopy hSt1 hp
    rcases hDs d List.mem_cons_self with ⟨_, hdH, hdW⟩
    have hLive1 : LiveCleanPad out0 loc st1 := by
      refine ⟨outSingle_of_outWriteStep hStep hLive.1, fun v' reg' dr' n' hm => ?_⟩
      rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
      exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep hLive.1 hRv hCl
        (checkDisjointAll_elim hDisj v' reg' dr' n' hm)⟩
    have hPrev1 := cleanRowPadding_cPrefix_step hLive.1 hStep hEq hdH hdW hPrev
    simp only [cConcatSumC] at hSum
    exact validateDagMatCConcatRest_cleanPad
      (fun x hx => hDs x (List.mem_cons_of_mem _ hx)) (by omega) hVal hRun1 hLive1 hPrev1
  | _, _, _, _ :: _, [], _, _, _, _, _, _, hVal, _, _, _ => by cases hVal
  | _, _, _, [], _ :: _, _, _, _, _, _, _, hVal, _, _, _ => by cases hVal
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, hVal, _, _, _ => by cases hVal

theorem cleanRowPadding_hPrefix_step {out0 : ValidatedSurface} {parentTgt : MemTarget}
    {parentBase hOff : Nat} {d outDims : TensorDims} {dst : MemRegion} {st st' : ProgState}
    (hSing : OutSingle out0 st)
    (hStep : OutWriteStep out0 dst d st st')
    (hEquiv : memRegionEquiv d dst { target := parentTgt, port := { layout := .chw, base := parentBase + hOff * surfRow outDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } } = true)
    (hC : d.c = outDims.c) (hW : d.w = outDims.w) (hEnd : hOff + d.h ≤ outDims.h)
    (hPrev : ∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
      ∀ ch r xb, ch < outDims.c → r < hOff → 2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
        y.getD ((parentBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none) :
    ∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y', st'.outputs = #[(out0, y')] →
      ∀ ch r xb, ch < outDims.c → r < hOff + d.h → 2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
        y'.getD ((parentBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none := by
  intro sp ht y' hy' ch r xb hch hr hxbLo hxbHi hxbEv
  rcases memRegionEquiv_elim hEquiv with ⟨hTgt, hLay, hBase, hRow, hChan⟩
  dsimp only at hTgt hLay hBase hRow hChan
  by_cases hlt : r < hOff
  · rcases hSing with ⟨y, hy⟩
    rcases (hStep.2.2 sp (hTgt.trans ht)).2 y hy with ⟨y'', hy'', _, hPres⟩
    rw [hy''] at hy'; have hY := singleton_out_snd_eq hy'; subst hY
    let b := parentBase + ch * surfPlane outDims + r * surfRow outDims + xb
    have hbEv : b % 2 = 0 := by
      have h1 : (parentBase + hOff * surfRow outDims) % 64 = 0 := hBase ▸ regionValid_base64 hStep.1
      have h2 : (hOff * surfRow outDims) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64]; simp
      have h3 : (ch * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64]; simp
      have h4 : (r * surfRow outDims) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64]; simp
      dsimp only [b]; omega
    have hCoord : dst.port.coordOf d.c d.h d.w b = none := by
      cases hEq : dst.port.coordOf d.c d.h d.w b with
      | none => rfl
      | some q =>
        exfalso
        rcases q with ⟨cq, rq, xq⟩
        rcases memPort_coordOf_some_chw hLay hEq with ⟨hcq, hrq, hxq, hbEq⟩
        have hcSt : cq * dst.port.chanStride = cq * surfPlane outDims := by
          rcases hChan with hc1 | heq
          · have : cq = 0 := by omega
            simp [this]
          · rw [heq]
        have hrSt : rq * dst.port.rowStride = rq * surfRow outDims := by
          rcases hRow with hr1 | heq
          · have : rq = 0 := by omega
            simp [this]
          · rw [heq]
        rw [hBase, hcSt, hrSt] at hbEq
        have hEq2 : ch * surfPlane outDims + r * surfRow outDims + xb =
            cq * surfPlane outDims + (hOff + rq) * surfRow outDims + 2 * xq := by
          rw [Nat.add_mul]; dsimp only [b] at hbEq; omega
        have hsrPos : 0 < surfRow outDims := by unfold surfRow; have := alignUp64_ge (2 * outDims.w); omega
        have hxbHi' : xb < surfRow outDims := hxbHi
        have hdivR : (ch * surfPlane outDims + r * surfRow outDims + xb) / surfRow outDims =
            ch * outDims.h + r := by
          unfold surfPlane
          have h1 : ch * (outDims.h * surfRow outDims) + r * surfRow outDims =
              surfRow outDims * (ch * outDims.h + r) := by
            rw [Nat.mul_comm (surfRow outDims), Nat.add_mul, Nat.mul_assoc]
          rw [h1, Nat.mul_add_div hsrPos, Nat.div_eq_of_lt hxbHi', Nat.add_zero]
        have hdivQ : (cq * surfPlane outDims + (hOff + rq) * surfRow outDims + 2 * xq) / surfRow outDims =
            cq * outDims.h + (hOff + rq) := by
          unfold surfPlane
          have h2xLt : 2 * xq < surfRow outDims := by
            unfold surfRow; have := alignUp64_ge (2 * outDims.w); omega
          have h1 : cq * (outDims.h * surfRow outDims) + (hOff + rq) * surfRow outDims =
              surfRow outDims * (cq * outDims.h + (hOff + rq)) := by
            rw [Nat.mul_comm (surfRow outDims), Nat.add_mul (cq * outDims.h), Nat.mul_assoc]
          rw [h1, Nat.mul_add_div hsrPos, Nat.div_eq_of_lt h2xLt, Nat.add_zero]
        have hRowEq : ch * outDims.h + r = cq * outDims.h + (hOff + rq) := by
          rw [← hdivR, ← hdivQ, hEq2]
        have hModEq : (ch * outDims.h + r) % outDims.h = (cq * outDims.h + (hOff + rq)) % outDims.h :=
          congrArg (· % outDims.h) hRowEq
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hModEq
        omega
    rcases hPres b hbEv hCoord with hNone | hOld
    · exact hNone
    · rw [hOld]; exact hPrev sp ht y hy ch r xb hch hlt hxbLo hxbHi hxbEv
  · have hCl := cleanRowPadding_of_memRegionEquiv hEquiv (cleanRowPadding_of_outWriteStep_self hStep hSing)
    have hOffEq : parentBase + ch * surfPlane outDims + r * surfRow outDims + xb =
        parentBase + hOff * surfRow outDims + ch * surfPlane outDims + (r - hOff) * surfRow outDims + xb := by
      have h1 : hOff * surfRow outDims + (r - hOff) * surfRow outDims = r * surfRow outDims := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
      omega
    rw [hOffEq]
    exact hCl sp ht rfl y' hy' ch (r - hOff) xb (hC.symm ▸ hch) (by omega) (hW.symm ▸ hxbLo) (hW.symm ▸ hxbHi) hxbEv

theorem validateDagMatHwConcatRest_h_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat} :
    ∀ {tid hOff tid' : Nat} {vs : List ValueId} {ds : List TensorDims}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      (∀ d ∈ ds, 0 < d.h ∧ d.c = outDims.c ∧ d.w = outDims.w) →
      hOff + hwConcatSumAxis 2 ds = outDims.h →
      validateDagMatHwConcatRest info out0 loc outDims 2 dstTgt dstBase tid hOff vs ds tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      (∀ sp, dstTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
        ∀ ch r xb, ch < outDims.c → r < hOff → 2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
          y.getD ((dstBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none) →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
        LiveCleanPad out0 loc st' ∧
        CleanRowPadding out0 { target := dstTgt, port := { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st'
  | tid, hOff, tid', [], [], tasks, rem, st, stEnd, _, hSum, hVal, hRun, hLive, hPrev => by
    simp only [validateDagMatHwConcatRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩
    simp only [hwConcatSumAxis, Nat.add_zero] at hSum
    refine ⟨st, hRun, hLive, fun sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv =>
      hPrev sp ht y hy ch r xb hch (hSum.symm ▸ hr) hxbLo hxbHi hxbEv⟩
  | tid, hOff, tid', v :: vs, d :: ds, task :: tasks, rem, st, stEnd, hDs, hSum, hVal, hRun, hLive, hPrev => by
    unfold validateDagMatHwConcatRest at hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_u1, hDisj, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
    have hStep := stepNeViewCopy_outWriteStep hSt1 hp
    rcases hDs d List.mem_cons_self with ⟨_, hdC, hdW⟩
    have hLive1 : LiveCleanPad out0 loc st1 := by
      refine ⟨outSingle_of_outWriteStep hStep hLive.1, fun v' reg' dr' n' hm => ?_⟩
      rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
      exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep hLive.1 hRv hCl
        (checkDisjointAll_elim hDisj v' reg' dr' n' hm)⟩
    change hOff + (d.h + hwConcatSumAxis 2 ds) = outDims.h at hSum
    have hPrev1 := cleanRowPadding_hPrefix_step hLive.1 hStep hEq hdC hdW (by omega) hPrev
    exact validateDagMatHwConcatRest_h_cleanPad
      (fun x hx => hDs x (List.mem_cons_of_mem _ hx)) (by simp only [beq_self_eq_true, ↓reduceIte]; omega) hVal hRun1 hLive1 hPrev1
  | _, _, _, _ :: _, [], _, _, _, _, _, _, hVal, _, _, _ => by cases hVal
  | _, _, _, [], _ :: _, _, _, _, _, _, _, hVal, _, _, _ => by cases hVal
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, hVal, _, _, _ => by cases hVal

theorem validateDagMatHwConcatRest_w_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat} (hBase64 : dstBase % 64 = 0) :
    ∀ {tid wOff tid' : Nat} {vs : List ValueId} {ds : List TensorDims}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      ds ≠ [] →
      (∀ d ∈ ds, 0 < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h) →
      wConcatPrefixAligned wOff ds = true →
      wOff + hwConcatSumAxis 3 ds = outDims.w →
      validateDagMatHwConcatRest info out0 loc outDims 3 dstTgt dstBase tid wOff vs ds tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
        LiveCleanPad out0 loc st' ∧
        CleanRowPadding out0 { target := dstTgt, port := { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st'
  | _, _, _, [], [], _, _, _, _, hNe, _, _, _, _, _, _ => absurd rfl hNe
  | tid, wOff, tid', v :: vs, d :: ds, task :: tasks, rem, st, stEnd, _, hDs, hAl, hSum, hVal, hRun, hLive => by
    unfold validateDagMatHwConcatRest at hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_u1, hDisj, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
    have hStep := stepNeViewCopy_outWriteStep hSt1 hp
    rcases hDs d List.mem_cons_self with ⟨_, hdC, hdH⟩
    have hLive1 : LiveCleanPad out0 loc st1 := by
      refine ⟨outSingle_of_outWriteStep hStep hLive.1, fun v' reg' dr' n' hm => ?_⟩
      rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
      exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep hLive.1 hRv hCl
        (checkDisjointAll_elim hDisj v' reg' dr' n' hm)⟩
    simp only [wConcatPrefixAligned, Bool.and_eq_true, beq_iff_eq] at hAl
    simp only [hwConcatSumAxis, show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hSum
    cases ds with
    | nil =>
      cases vs with
      | cons _ _ => cases hVal
      | nil =>
        simp only [validateDagMatHwConcatRest, Except.ok.injEq, Prod.mk.injEq] at hVal
        rcases hVal with ⟨rfl, rfl⟩
        have hLastClean := cleanRowPadding_of_memRegionEquiv hEq (cleanRowPadding_of_outWriteStep_self hStep hLive.1)
        have hB64 : (dstBase + 2 * wOff) % 64 = 0 := by omega
        exact ⟨st1, hRun1, hLive1,
          cleanRowPadding_zeroCopyWConcat hB64 hBase64 hdH hdC (by simpa [hwConcatSumAxis] using hSum) hLastClean⟩
    | cons d2 ds2 =>
      exact validateDagMatHwConcatRest_w_cleanPad hBase64 (by simp)
        (fun x hx => hDs x (List.mem_cons_of_mem _ hx)) hAl.2 (by omega) hVal hRun1 hLive1
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal, _, _ => by cases hVal
  | _, _, _, [], _ :: _, _, _, _, _, _, _, _, _, hVal, _, _ => by cases hVal
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, hVal, _, _ => by cases hVal

theorem checkZeroCopyCConcatSlices_cleanPad {out0 : ValidatedSurface} {loc : LiveLocMap}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase tid : Nat} {st : ProgState}
    (hLive : LiveCleanPad out0 loc st) :
    ∀ {cOff : Nat} {vs : List ValueId} {ds : List TensorDims} {allN : Bool},
      (∀ d ∈ ds, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      checkZeroCopyCConcatSlices loc outDims parentTgt parentBase tid cOff vs ds = .ok allN →
      ∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
        ∀ ch r xb, cOff ≤ ch → ch < cOff + cConcatSumC ds → r < outDims.h →
          2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
          y.getD ((parentBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none
  | cOff, [], [], _, _, _, _, _, _, _, ch, _, _, hGe, hLt, _, _, _, _ => by
    simp only [cConcatSumC, Nat.add_zero] at hLt; omega
  | cOff, v :: vs, d :: ds, allN, hDs, hVal, sp, ht, y, hy, ch, r, xb, hGe, hLt, hr, hxbLo, hxbHi, hxbEv => by
    unfold checkZeroCopyCConcatSlices at hVal
    (try dsimp only [] at hVal); have ⟨pSrc, hLook, hVal⟩ := ex_reqSome_ok hVal; rcases pSrc with ⟨reg, d', normed⟩
    (try dsimp only [] at hVal); have ⟨hdEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_rn, hRest, hVal⟩ := except_bind_ok hVal; cases hVal
    have hD : d' = d := of_decide_eq_true hdEq; subst hD
    rcases hDs d' List.mem_cons_self with ⟨_, hdH, hdW⟩
    by_cases hInD : ch < cOff + d'.c
    · have hCl := cleanRowPadding_of_memRegionEquiv hEq (hLive.2 v reg d' normed (lookupLoc_mem hLook)).2
      have hOff : parentBase + ch * surfPlane outDims + r * surfRow outDims + xb =
          parentBase + cOff * surfPlane outDims + (ch - cOff) * surfPlane outDims + r * surfRow outDims + xb := by
        have h1 : cOff * surfPlane outDims + (ch - cOff) * surfPlane outDims = ch * surfPlane outDims := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hGe]
        omega
      rw [hOff]
      exact hCl sp ht rfl y hy (ch - cOff) r xb (by omega) (hdH.symm ▸ hr) (hdW.symm ▸ hxbLo) (hdW.symm ▸ hxbHi) hxbEv
    · simp only [cConcatSumC] at hLt
      exact checkZeroCopyCConcatSlices_cleanPad hLive (fun x hx => hDs x (List.mem_cons_of_mem _ hx)) hRest
        sp ht y hy ch r xb (by omega) (by omega) hr hxbLo hxbHi hxbEv
  | _, _ :: _, [], _, _, hVal, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hVal
  | _, [], _ :: _, _, _, hVal, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hVal

theorem checkZeroCopyWConcatSlices_lastClean {out0 : ValidatedSurface} {loc : LiveLocMap}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase tid : Nat} {st : ProgState}
    (hLive : LiveCleanPad out0 loc st) (hBase64 : parentBase % 64 = 0) :
    ∀ {wOff : Nat} {vs : List ValueId} {ds : List TensorDims} {allN : Bool},
      ds ≠ [] →
      (∀ d ∈ ds, 0 < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h) →
      wConcatPrefixAligned wOff ds = true →
      wOff + hwConcatSumAxis 3 ds = outDims.w →
      checkZeroCopyWConcatSlices loc outDims parentTgt parentBase tid wOff vs ds = .ok allN →
      CleanRowPadding out0 { target := parentTgt, port := { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st
  | _, [], [], _, hNe, _, _, _, _ => absurd rfl hNe
  | wOff, v :: vs, d :: ds, allN, _, hDs, hAl, hSum, hVal => by
    unfold checkZeroCopyWConcatSlices at hVal
    (try dsimp only [] at hVal); have ⟨pSrc, hLook, hVal⟩ := ex_reqSome_ok hVal; rcases pSrc with ⟨reg, d', normed⟩
    (try dsimp only [] at hVal); have ⟨hdEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_rn, hRest, hVal⟩ := except_bind_ok hVal; cases hVal
    have hD : d' = d := of_decide_eq_true hdEq; subst hD
    rcases hDs d' List.mem_cons_self with ⟨_, hdC, hdH⟩
    simp only [wConcatPrefixAligned, Bool.and_eq_true, beq_iff_eq] at hAl
    simp only [hwConcatSumAxis, show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hSum
    cases ds with
    | nil =>
      have hLastCl := cleanRowPadding_of_memRegionEquiv hEq (hLive.2 v reg d' normed (lookupLoc_mem hLook)).2
      exact cleanRowPadding_zeroCopyWConcat (by omega) hBase64 hdH hdC (by simpa [hwConcatSumAxis] using hSum) hLastCl
    | cons d2 ds2 =>
      exact checkZeroCopyWConcatSlices_lastClean hLive hBase64 (by simp)
        (fun x hx => hDs x (List.mem_cons_of_mem _ hx)) hAl.2 (by omega) hRest
  | _, _ :: _, [], _, _, _, _, _, hVal => by cases hVal
  | _, [], _ :: _, _, _, _, _, _, hVal => by cases hVal

@[expose] def SokSliceChain (outDims : TensorDims) : Nat → Nat → List (MemRegion × TensorDims × Nat) → Prop
  | c0, cEnd, [] => c0 = cEnd
  | c0, cEnd, (_, d, sc) :: rest =>
    sc = c0 ∧ d.h = outDims.h ∧ d.w = outDims.w ∧ SokSliceChain outDims (c0 + d.c) cEnd rest

theorem sokSliceChain_append {outDims : TensorDims} {a b c : Nat} {l1 l2 : List (MemRegion × TensorDims × Nat)}
    (h1 : SokSliceChain outDims a b l1) (h2 : SokSliceChain outDims b c l2) :
    SokSliceChain outDims a c (l1 ++ l2) := by
  induction l1 generalizing a with
  | nil => rw [h1]; exact h2
  | cons hd tl ih =>
    rcases hd with ⟨r, d, sc⟩
    rcases h1 with ⟨rfl, hh, hw, htl⟩
    exact ⟨rfl, hh, hw, ih htl⟩

theorem sokSliceChain_cov {outDims : TensorDims} {a b : Nat} {l : List (MemRegion × TensorDims × Nat)}
    (h : SokSliceChain outDims a b l) :
    ∀ ch, a ≤ ch → ch < b → ∃ sl ∈ l, sl.2.2 ≤ ch ∧ ch < sl.2.2 + sl.2.1.c := by
  induction l generalizing a with
  | nil => intro ch h1 h2; rw [h] at h1; omega
  | cons hd tl ih =>
    rcases hd with ⟨r, d, sc⟩
    rcases h with ⟨rfl, _, _, htl⟩
    intro ch h1 h2
    by_cases hlt : ch < sc + d.c
    · exact ⟨(r, d, sc), List.mem_cons_self, h1, hlt⟩
    · rcases ih htl ch (by omega) h2 with ⟨sl, hsl, ha, hb⟩
      exact ⟨sl, List.mem_cons_of_mem _ hsl, ha, hb⟩

theorem sokSliceChain_hw {outDims : TensorDims} {a b : Nat} {l : List (MemRegion × TensorDims × Nat)}
    (h : SokSliceChain outDims a b l) : ∀ sl ∈ l, sl.2.1.h = outDims.h ∧ sl.2.1.w = outDims.w := by
  induction l generalizing a with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨r, d, sc⟩
    rcases h with ⟨_, hh, hw, htl⟩
    intro sl hsl
    rcases List.mem_cons.mp hsl with rfl | h'
    · exact ⟨hh, hw⟩
    · exact ih htl sl h'

theorem collectSokConvSlices_chain {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {inDims outDims : TensorDims}
    {kh kw sy sx pt pl : Nat} {weights : Array UInt16} {bias? : Option (Array UInt16)}
    {act : ConvActDesc} {srcReg : MemRegion} {baseLoc : LiveLocMap} {forbid : Bool} :
    ∀ {tasks : List DecodedTask} {cOff tid tid' : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap}
      {rem : List DecodedTask} {st stEnd : ProgState},
      SokSliceChain outDims 0 cOff acc.reverse →
      (∀ sl ∈ acc, ∃ n, (0, sl.1, sl.2.1, n) ∈ sliceLoc) →
      collectSokConvSlices hwx info out0 tot inDims outDims kh kw sy sx pt pl weights bias? act
        srcReg baseLoc cOff tid tasks acc sliceLoc forbid = .ok (slices, tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 (sliceLoc ++ baseLoc) st →
      ∃ st' sliceLoc', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
        LiveCleanPad out0 (sliceLoc' ++ baseLoc) st' ∧
        SokSliceChain outDims 0 outDims.c slices ∧
        (∀ sl ∈ slices, ∃ n, (0, sl.1, sl.2.1, n) ∈ sliceLoc')
  | tasks, cOff, tid, tid', acc, slices, sliceLoc, rem, st, stEnd, hCh, hAccIn, hVal, hRun, hLive => by
    unfold collectSokConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · simp only [hge, ↓reduceIte] at hVal
      split at hVal
      · rename_i hCond; cases hVal
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        exact ⟨st, sliceLoc, hRun, hLive, hCond.1 ▸ hCh, fun sl hsl => hAccIn sl (List.mem_reverse.mp hsl)⟩
      · cases hVal
    · simp only [hge, ↓reduceIte] at hVal
      cases tasks with
      | nil => cases hVal
      | cons task rest =>
        dsimp only at hVal
        (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨dims, _hDims, hVal⟩ := except_bind_ok hVal; rcases dims with ⟨_, _, _, dc, _, _⟩
        (try dsimp only [] at hVal); have ⟨_hDc, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
        have hVal' : (do
            checkDisjointAll dst { outDims with c := dc } tid (sliceLoc ++ baseLoc)
            checkStageDisjointAll stages tid (sliceLoc ++ baseLoc)
            collectSokConvSlices hwx info out0 tot inDims outDims kh kw sy sx pt pl
              weights bias? act srcReg baseLoc (cOff + dc) (tid + 1) rest
              ((dst, { outDims with c := dc }, cOff) :: acc)
              ((0, dst, { outDims with c := dc }, true) :: sliceLoc) forbid) = .ok (slices, tid', rem) := by
          cases forbid
          · exact hVal
          · (try dsimp only [] at hVal); have ⟨_hNo, hVal⟩ := ex_guard_ok hVal; exact hVal
        (try dsimp only [] at hVal'); have ⟨_u1, hDisj, hVal'⟩ := except_bind_ok hVal'; (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
        have hStep := stepNeConv_outWriteStep hSt1 hp
        have hLive1 : LiveCleanPad out0 (((0, dst, { outDims with c := dc }, true) :: sliceLoc) ++ baseLoc) st1 := by
          have hStepL := liveCleanPad_after_step (outId := 0) (p := fun _ => true) (norm := true) hLive hStep hDisj
          have hFilt : (sliceLoc ++ baseLoc).filter (fun _ => true) = sliceLoc ++ baseLoc := by
            induction (sliceLoc ++ baseLoc) with | nil => rfl | cons x xs ih => simp [ih]
          simpa [hFilt] using hStepL
        have hCh1 : SokSliceChain outDims 0 (cOff + dc) (((dst, { outDims with c := dc }, cOff) :: acc).reverse) := by
          rw [List.reverse_cons]
          exact sokSliceChain_append hCh ⟨rfl, rfl, rfl, rfl⟩
        exact collectSokConvSlices_chain hCh1
          (fun sl hsl => by
            rcases List.mem_cons.mp hsl with rfl | h'
            · exact ⟨true, List.mem_cons_self⟩
            · rcases hAccIn sl h' with ⟨n, hm⟩; exact ⟨n, List.mem_cons_of_mem _ hm⟩)
          hVal' hRun1 hLive1
termination_by tasks => tasks.length

theorem collectSokQuantConvSlices_chain {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {inDims outDims : TensorDims}
    {kh kw pt pl : Nat} {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)}
    {forcedBShift? : Option Nat} {act : ConvActDesc} {srcReg : MemRegion} {baseLoc : LiveLocMap}
    {forbid : Bool} :
    ∀ {tasks : List DecodedTask} {cOff tid tid' : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap}
      {rem : List DecodedTask} {st stEnd : ProgState},
      SokSliceChain outDims 0 cOff acc.reverse →
      (∀ sl ∈ acc, ∃ n, (0, sl.1, sl.2.1, n) ∈ sliceLoc) →
      collectSokQuantConvSlices hwx info out0 tot inDims outDims kh kw pt pl qWeights bias? forcedBShift? act
        srcReg baseLoc cOff tid tasks acc sliceLoc forbid = .ok (slices, tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 (sliceLoc ++ baseLoc) st →
      ∃ st' sliceLoc', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
        LiveCleanPad out0 (sliceLoc' ++ baseLoc) st' ∧
        SokSliceChain outDims 0 outDims.c slices ∧
        (∀ sl ∈ slices, ∃ n, (0, sl.1, sl.2.1, n) ∈ sliceLoc')
  | tasks, cOff, tid, tid', acc, slices, sliceLoc, rem, st, stEnd, hCh, hAccIn, hVal, hRun, hLive => by
    unfold collectSokQuantConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · simp only [hge, ↓reduceIte] at hVal
      split at hVal
      · rename_i hCond; cases hVal
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        exact ⟨st, sliceLoc, hRun, hLive, hCond.1 ▸ hCh, fun sl hsl => hAccIn sl (List.mem_reverse.mp hsl)⟩
      · cases hVal
    · simp only [hge, ↓reduceIte] at hVal
      cases tasks with
      | nil => cases hVal
      | cons task rest =>
        dsimp only at hVal
        (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨dims, _hDims, hVal⟩ := except_bind_ok hVal; rcases dims with ⟨_, _, _, dc, _, _⟩
        (try dsimp only [] at hVal); have ⟨_hDc, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
        have hVal' : (do
            checkDisjointAll dst { outDims with c := dc } tid (sliceLoc ++ baseLoc)
            checkStageDisjointAll stages tid (sliceLoc ++ baseLoc)
            collectSokQuantConvSlices hwx info out0 tot inDims outDims kh kw pt pl
              qWeights bias? forcedBShift? act srcReg baseLoc (cOff + dc) (tid + 1) rest
              ((dst, { outDims with c := dc }, cOff) :: acc)
              ((0, dst, { outDims with c := dc }, true) :: sliceLoc) forbid) = .ok (slices, tid', rem) := by
          cases forbid
          · exact hVal
          · (try dsimp only [] at hVal); have ⟨_hNo, hVal⟩ := ex_guard_ok hVal; exact hVal
        (try dsimp only [] at hVal'); have ⟨_u1, hDisj, hVal'⟩ := except_bind_ok hVal'; (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
        have hStep := stepNeConvQuant_outWriteStep hSt1 hp
        have hLive1 : LiveCleanPad out0 (((0, dst, { outDims with c := dc }, true) :: sliceLoc) ++ baseLoc) st1 := by
          have hStepL := liveCleanPad_after_step (outId := 0) (p := fun _ => true) (norm := true) hLive hStep hDisj
          have hFilt : (sliceLoc ++ baseLoc).filter (fun _ => true) = sliceLoc ++ baseLoc := by
            induction (sliceLoc ++ baseLoc) with | nil => rfl | cons x xs ih => simp [ih]
          simpa [hFilt] using hStepL
        have hCh1 : SokSliceChain outDims 0 (cOff + dc) (((dst, { outDims with c := dc }, cOff) :: acc).reverse) := by
          rw [List.reverse_cons]
          exact sokSliceChain_append hCh ⟨rfl, rfl, rfl, rfl⟩
        exact collectSokQuantConvSlices_chain hCh1
          (fun sl hsl => by
            rcases List.mem_cons.mp hsl with rfl | h'
            · exact ⟨true, List.mem_cons_self⟩
            · rcases hAccIn sl h' with ⟨n, hm⟩; exact ⟨n, List.mem_cons_of_mem _ hm⟩)
          hVal' hRun1 hLive1
termination_by tasks => tasks.length

theorem checkSokZeroCopy_cleanPad {out0 : ValidatedSurface} {outDims : TensorDims}
    {tid : Nat} {slices : List (MemRegion × TensorDims × Nat)} {parentReg : MemRegion}
    {sliceLoc : LiveLocMap} {st : ProgState}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hLive : LiveCleanPad out0 sliceLoc st)
    (hSlIn : ∀ sl ∈ slices, sl.2.1.h = outDims.h ∧ sl.2.1.w = outDims.w ∧
      ∃ n, (0, sl.1, sl.2.1, n) ∈ sliceLoc)
    (hCov : ∀ ch, ch < outDims.c → ∃ sl ∈ slices, sl.2.2 ≤ ch ∧ ch < sl.2.2 + sl.2.1.c)
    (hVal : checkSokZeroCopy outDims tid slices = .ok parentReg) :
    RegionValid parentReg outDims ∧ CleanRowPadding out0 parentReg outDims st := by
  unfold checkSokZeroCopy at hVal
  cases slices with
  | nil => cases hVal
  | cons sl0 rest =>
    rcases sl0 with ⟨dst0, d0, c0⟩
    dsimp only at hVal
    (try dsimp only [] at hVal); have ⟨hc0, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hLay, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hL2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hEq0, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨_u, hFor, hVal⟩ := except_bind_ok hVal; cases hVal
    have hBase64 : dst0.port.base % 64 = 0 := by
      rcases (hSlIn (dst0, d0, c0) List.mem_cons_self).2.2 with ⟨n, hm⟩
      exact regionValid_base64 (hLive.2 0 dst0 d0 n hm).1
    refine ⟨regionValid_canonChw dst0.target dst0.port.base outDims hBase64 hOutPos.1 hOutPos.2.1 hOutPos.2.2, ?_⟩
    have hRestEq : ∀ sl ∈ rest, memRegionEquiv sl.2.1 sl.1
        { target := dst0.target, port := { layout := .chw, base := dst0.port.base + sl.2.2 * surfPlane outDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } } = true := by
      have hGo : ∀ (l : List (MemRegion × TensorDims × Nat)) (u : PUnit),
          (forIn l PUnit.unit fun (x : MemRegion × TensorDims × Nat) _ => do
            guardOk (memRegionEquiv x.2.1 x.1 { target := dst0.target, port := { layout := .chw, base := dst0.port.base + x.2.2 * surfPlane outDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } })
              s!"DAG validator (task {tid}): SOK zero-copy slice at c={x.2.2} region mismatch"
            pure (ForInStep.yield PUnit.unit)) = .ok u →
          ∀ sl ∈ l, memRegionEquiv sl.2.1 sl.1
            { target := dst0.target, port := { layout := .chw, base := dst0.port.base + sl.2.2 * surfPlane outDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } } = true := by
        intro l
        induction l with
        | nil => intro _ _ _ hm; cases hm
        | cons x xs ih =>
          intro u hF sl hsl
          rw [List.forIn_cons] at hF
          (try dsimp only [] at hF); have ⟨stp, hStepF, hF⟩ := except_bind_ok hF
          (try dsimp only [] at hStepF); have ⟨hGx, hStepF⟩ := ex_guard_ok hStepF
          cases hStepF
          rcases List.mem_cons.mp hsl with rfl | hIn
          · exact hGx
          · exact ih u hF sl hIn
      exact hGo rest _ hFor
    intro sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv
    rcases hCov ch hch with ⟨sl, hsl, hGe, hLt⟩
    rcases hSlIn sl hsl with ⟨hSlH, hSlW, n, hm⟩
    have hSlCl := (hLive.2 0 sl.1 sl.2.1 n hm).2
    have hEqSl : memRegionEquiv sl.2.1 sl.1
        { target := dst0.target, port := { layout := .chw, base := dst0.port.base + sl.2.2 * surfPlane outDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } } = true := by
      rcases List.mem_cons.mp hsl with rfl | hIn
      · simp [beq_iff_eq.mp hc0]; exact hEq0
      · exact hRestEq sl hIn
    have hCl := cleanRowPadding_of_memRegionEquiv hEqSl hSlCl
    have hOff : dst0.port.base + ch * surfPlane outDims + r * surfRow outDims + xb =
        dst0.port.base + sl.2.2 * surfPlane outDims + (ch - sl.2.2) * surfPlane outDims + r * surfRow outDims + xb := by
      have h1 : sl.2.2 * surfPlane outDims + (ch - sl.2.2) * surfPlane outDims = ch * surfPlane outDims := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hGe]
      omega
    dsimp only []
    rw [hOff]
    exact hCl sp ht rfl y hy (ch - sl.2.2) r xb (by omega) (hSlH.symm ▸ hr) (hSlW.symm ▸ hxbLo) (hSlW.symm ▸ hxbHi) hxbEv

theorem validateSokMatCopiesRest_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {parentTgt : MemTarget} {parentBase : Nat} {forbid : Bool} :
    ∀ {tid tid' cOff : Nat} {slices : List (MemRegion × TensorDims × Nat)}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      SokSliceChain outDims cOff outDims.c slices →
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase tid slices tasks forbid = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 baseLoc st →
      (∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
        ∀ ch r xb, ch < cOff → r < outDims.h → 2 * outDims.w ≤ xb → xb < alignUp (2 * outDims.w) 64 → xb % 2 = 0 →
          y.getD ((parentBase + ch * surfPlane outDims + r * surfRow outDims + xb) / 2) none = none) →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
        LiveCleanPad out0 baseLoc st' ∧
        CleanRowPadding out0 { target := parentTgt, port := { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st'
  | tid, tid', cOff, [], tasks, rem, st, stEnd, hCh, hVal, hRun, hLive, hPrev => by
    simp only [validateSokMatCopiesRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩
    have hcEq : cOff = outDims.c := hCh
    refine ⟨st, hRun, hLive, fun sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv =>
      hPrev sp ht y hy ch r xb (hcEq.symm ▸ hch) hr hxbLo hxbHi hxbEv⟩
  | tid, tid', cOff, (srcReg, d, c0) :: restSl, task :: restTasks, rem, st, stEnd,
      hCh, hVal, hRun, hLive, hPrev => by
    dsimp only [SokSliceChain] at hCh
    rcases hCh with ⟨hc0Eq, hdH, hdW, hRestCh⟩
    subst hc0Eq
    unfold validateSokMatCopiesRest at hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    have hVal' : (do
        let expDst : MemRegion := { target := parentTgt, port := { layout := .chw, base := parentBase + c0 * surfPlane outDims, chanStride := surfPlane outDims, rowStride := surfRow outDims } }
        guardOk (memRegionEquiv d dst expDst) s!"DAG validator (task {tid}): SOK materialized copy destination mismatch at c={c0}"
        let unreadLoc : LiveLocMap := restSl.map fun (p : MemRegion × TensorDims × Nat) => (0, p.1, p.2.1, true)
        checkDisjointAll dst d tid (unreadLoc ++ baseLoc)
        checkStageDisjointAll stages tid (unreadLoc ++ baseLoc)
        validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase (tid + 1) restSl restTasks forbid) = .ok (tid', rem) := by
      cases forbid
      · exact hVal
      · (try dsimp only [] at hVal); have ⟨_hNo, hVal⟩ := ex_guard_ok hVal; exact hVal
    (try dsimp only [] at hVal'); have ⟨hEq, hVal'⟩ := ex_guard_ok hVal'; (try dsimp only [] at hVal'); have ⟨_u1, hDisj, hVal'⟩ := except_bind_ok hVal'; (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    have hStep := stepTask_validateDagViewCopy hSt1 hp
    have hLive1 : LiveCleanPad out0 baseLoc st1 := by
      refine ⟨outSingle_of_outWriteStep hStep hLive.1, fun v' reg' dr' n' hm => ?_⟩
      rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
      exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep hLive.1 hRv hCl
        (checkDisjointAll_elim hDisj v' reg' dr' n' (List.mem_append_right _ hm))⟩
    have hPrev1 := cleanRowPadding_cPrefix_step hLive.1 hStep hEq hdH hdW hPrev
    exact validateSokMatCopiesRest_cleanPad hRestCh hVal' hRun1 hLive1 hPrev1
  | _, _, _, _ :: _, [], _, _, _, _, hVal, _, _, _ => by cases hVal

theorem matmulSlice_preserves_disjoint_cleanPad {out0 : ValidatedSurface}
    {parentTgt : MemTarget} {parentBase heads totalM m0 mi n : Nat}
    {reg : MemRegion} {dr : TensorDims} {st st1 : ProgState}
    (hSing : OutSingle out0 st)
    (hRv : RegionValid reg dr) (hCl : CleanRowPadding out0 reg dr st)
    (hDisj : regionDisjointFromWrite { target := parentTgt, port := { layout := .chw, base := parentBase, chanStride := alignUp (2 * n) 64, rowStride := alignUp (2 * n) 64 } } { c := heads * totalM, h := 1, w := n } reg dr = true)
    (hNoOut : (∀ sp, parentTgt ≠ .outputSurf out0.sect.addr sp) → st1.outputs = st.outputs)
    (hOut : ∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
      ∃ y', st1.outputs = #[(out0, y')] ∧
        (∀ b, b % 2 = 0 →
          (∀ bi r x, bi < heads → r < mi → x < n →
            b ≠ parentBase + (bi * totalM + (m0 + r)) * alignUp (2 * n) 64 + 2 * x) →
          y'.getD (b / 2) none = none ∨ y'.getD (b / 2) none = y.getD (b / 2) none))
    (hm0 : m0 + mi ≤ totalM) :
    CleanRowPadding out0 reg dr st1 := by
  intro sp ht hlay y' hy' ch r xb hch hr hxbLo hxbHi hxbEv
  by_cases hPt : ∃ sp', parentTgt = .outputSurf out0.sect.addr sp'
  · rcases hPt with ⟨sp', hPt'⟩
    rcases hSing with ⟨y, hy⟩
    rcases hOut sp' hPt' y hy with ⟨y'', hy'', hPres⟩
    rw [hy''] at hy'; have hY := singleton_out_snd_eq hy'; subst hY
    let b := reg.port.base + ch * reg.port.chanStride + r * reg.port.rowStride + xb
    have hbEv : b % 2 = 0 := by
      rcases regionValid_chw_strides hRv hlay with ⟨hb64, hr64, hc64⟩
      have h1 : reg.port.base % 2 = 0 := mod2_of_mod64 hb64
      have h2 : (ch * reg.port.chanStride) % 2 = 0 := by rw [Nat.mul_mod, mod2_of_mod64 hc64]; simp
      have h3 : (r * reg.port.rowStride) % 2 = 0 := by rw [Nat.mul_mod, mod2_of_mod64 hr64]; simp
      dsimp only [b]; omega
    have hNotIn : ∀ bi r' x, bi < heads → r' < mi → x < n →
        b ≠ parentBase + (bi * totalM + (m0 + r')) * alignUp (2 * n) 64 + 2 * x := by
      intro bi r' x hbi hr' hx hbEq
      have hExt1 := memPort_chw_pad_lt_extent hRv.2.2.2 hlay hch hr hxbHi
      have hbGe1 : reg.port.base ≤ b := by dsimp only [b]; omega
      have hRowLt : bi * totalM + (m0 + r') < heads * totalM := mul_add_lt_mul hbi (by omega)
      have h2xLt : 2 * x < alignUp (2 * n) 64 := by have := alignUp64_ge (2 * n); omega
      have hbLt2 : b < parentBase + (heads * totalM) * alignUp (2 * n) 64 := by
        rw [hbEq]
        have h1 : (bi * totalM + (m0 + r')) * alignUp (2 * n) 64 + 2 * x <
            (bi * totalM + (m0 + r') + 1) * alignUp (2 * n) 64 := by
          rw [Nat.add_mul (bi * totalM + (m0 + r')) 1, Nat.one_mul]; exact Nat.add_lt_add_left h2xLt _
        have h2 : (bi * totalM + (m0 + r') + 1) * alignUp (2 * n) 64 ≤
            (heads * totalM) * alignUp (2 * n) 64 := Nat.mul_le_mul_right _ hRowLt
        omega
      have hExt2 : ({ layout := .chw, base := parentBase, chanStride := alignUp (2 * n) 64, rowStride := alignUp (2 * n) 64 } : MemPort).extent (heads * totalM) 1 n =
          (heads * totalM) * alignUp (2 * n) 64 := by
        unfold MemPort.extent
        have hHPos : 0 < heads := Nat.pos_of_ne_zero (by omega)
        have hMPos : 0 < totalM := Nat.pos_of_ne_zero (by omega)
        have hPos : 0 < heads * totalM := Nat.mul_pos hHPos hMPos
        have hDvd : ((heads * totalM - 1) * alignUp (2 * n) 64) % 64 = 0 := by
          rw [Nat.mul_mod, alignUp64_dvd]; simp
        have hAdd : alignUp ((heads * totalM - 1) * alignUp (2 * n) 64 + 2 * n) 64 =
            (heads * totalM - 1) * alignUp (2 * n) 64 + alignUp (2 * n) 64 :=
          alignUp64_add_left hDvd
        have hSub : (heads * totalM - 1) * alignUp (2 * n) 64 + alignUp (2 * n) 64 =
            (heads * totalM) * alignUp (2 * n) 64 := by
          have := Nat.sub_add_cancel hPos
          rw [← Nat.add_one_mul, this]
        simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_comm (2 * n), hAdd, hSub]
      have hAlias : targetsAlias parentTgt reg.target = true := by rw [hPt', ht]; simp [targetsAlias]
      unfold regionDisjointFromWrite at hDisj
      simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
      rw [hExt2] at hDisj
      rcases hDisj with hL | hR <;> omega
    rcases hPres b hbEv hNotIn with hNone | hEqOld
    · exact hNone
    · rw [hEqOld]; exact hCl sp ht hlay y hy ch r xb hch hr hxbLo hxbHi hxbEv
  · have hEq : st1.outputs = st.outputs := hNoOut (fun sp' h => hPt ⟨sp', h⟩)
    rw [hEq] at hy'
    exact hCl sp ht hlay y' hy' ch r xb hch hr hxbLo hxbHi hxbEv

theorem validateMatmulSlicesRest_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot heads k n totalM tid0 : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {loc : LiveLocMap} {parentTgt : MemTarget} {parentBase : Nat}
    (hBase64 : parentBase % 64 = 0)
    (hDisjParent : checkDisjointAll { target := parentTgt, port := { layout := .chw, base := parentBase, chanStride := alignUp (2 * n) 64, rowStride := alignUp (2 * n) 64 } }
      { c := heads * totalM, h := 1, w := n } tid0 loc = .ok ()) :
    ∀ {tid tid' : Nat} {slices : List (ValueId × Nat × Nat)}
      {tasks rem : List DecodedTask} {st stEnd : ProgState} {covered : Nat → Prop},
      (∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM) →
      (∀ m, m < totalM → covered m ∨ ∃ s ∈ slices, s.2.1 ≤ m ∧ m < s.2.1 + s.2.2) →
      validateMatmulSlicesRest info out0 tot heads k n totalM scaleBits aReg bReg loc parentTgt
        parentBase (alignUp (2 * n) 64) tid slices tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      (∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
        ∀ bi m xb, bi < heads → m < totalM → covered m → 2 * n ≤ xb → xb < alignUp (2 * n) 64 → xb % 2 = 0 →
          y.getD ((parentBase + (bi * totalM + m) * alignUp (2 * n) 64 + xb) / 2) none = none) →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧
        LiveCleanPad out0 loc st' ∧
        CleanRowPadding out0 { target := parentTgt, port := { layout := .chw, base := parentBase, chanStride := alignUp (2 * n) 64, rowStride := alignUp (2 * n) 64 } }
          { c := heads * totalM, h := 1, w := n } st'
  | tid, tid', [], tasks, rem, st, stEnd, covered, _, hCov, hVal, hRun, hLive, hPrev => by
    simp only [validateMatmulSlicesRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩
    refine ⟨st, hRun, hLive, fun sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv => ?_⟩
    dsimp only at hch hr hxbLo hxbHi
    have hr0 : r = 0 := by omega
    subst hr0
    have hMPos : 0 < totalM := Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.mul_zero] at hch; omega)
    have hbi : ch / totalM < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads totalM ▸ hch)
    have hm : ch % totalM < totalM := Nat.mod_lt ch hMPos
    have hCovM : covered (ch % totalM) := by
      rcases hCov (ch % totalM) hm with hc | ⟨_, hm', _, _⟩
      · exact hc
      · cases hm'
    have hDiv : ch / totalM * totalM + ch % totalM = ch := by rw [Nat.mul_comm]; exact Nat.div_add_mod ch totalM
    dsimp only []
    rw [Nat.zero_mul, Nat.add_zero, ← hDiv]
    exact hPrev sp ht y hy (ch / totalM) (ch % totalM) xb hbi hm hCovM hxbLo hxbHi hxbEv
  | tid, tid', (sid, m0, mi) :: restSl, task :: restTasks, rem, st, stEnd, covered,
      hBnd, hCov, hVal, hRun, hLive, hPrev => by
    unfold validateMatmulSlicesRest at hVal
    (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hG, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hG
    rcases hG with ⟨⟨⟨⟨hDma, hTgtB⟩, hBase⟩, hmSt⟩, hnSt⟩
    have hTgt := memTarget_eq_of_beq hTgtB
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
    have hBnd0 := hBnd (sid, m0, mi) List.mem_cons_self
    rcases stepNeMatmul_slice_clean hSt1 hp hBnd0 hDma hTgt hBase hBase64 hmSt hnSt with
      ⟨_, _, _, hNoOut, hOut⟩
    have hSing1 : OutSingle out0 st1 := by
      by_cases hPt : ∃ sp', parentTgt = .outputSurf out0.sect.addr sp'
      · rcases hPt with ⟨sp', hPt'⟩; rcases hLive.1 with ⟨y, hy⟩
        rcases hOut sp' hPt' y hy with ⟨y', hy', _, _⟩; exact ⟨y', hy'⟩
      · rcases hLive.1 with ⟨y, hy⟩; exact ⟨y, (hNoOut (fun sp' h => hPt ⟨sp', h⟩)).trans hy⟩
    have hLive1 : LiveCleanPad out0 loc st1 := by
      refine ⟨hSing1, fun v' reg' dr' n' hm => ?_⟩
      rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
      exact ⟨hRv, matmulSlice_preserves_disjoint_cleanPad hLive.1 hRv hCl
        (checkDisjointAll_elim hDisjParent v' reg' dr' n' hm) hNoOut
        (fun sp ht y hy => by rcases hOut sp ht y hy with ⟨y', hy', _, hP⟩; exact ⟨y', hy', hP⟩)
        hBnd0⟩
    let cov1 : Nat → Prop := fun m => covered m ∨ (m0 ≤ m ∧ m < m0 + mi)
    have hPrev1 : ∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y', st1.outputs = #[(out0, y')] →
        ∀ bi m xb, bi < heads → m < totalM → cov1 m → 2 * n ≤ xb → xb < alignUp (2 * n) 64 → xb % 2 = 0 →
          y'.getD ((parentBase + (bi * totalM + m) * alignUp (2 * n) 64 + xb) / 2) none = none := by
      intro sp ht y' hy' bi m xb hbi hm hcm hxbLo hxbHi hxbEv
      rcases hLive.1 with ⟨y, hy⟩
      rcases hOut sp ht y hy with ⟨y'', hy'', hCleanSlice, hPresSlice⟩
      rw [hy''] at hy'; have hY := singleton_out_snd_eq hy'; subst hY
      rcases hcm with hOld | ⟨hGe, hLt⟩
      · let b := parentBase + (bi * totalM + m) * alignUp (2 * n) 64 + xb
        have hbEv : b % 2 = 0 := by
          have h1 : ((bi * totalM + m) * alignUp (2 * n) 64) % 2 = 0 := by
            rw [Nat.mul_mod, mod2_of_mod64 (alignUp64_dvd _)]; simp
          dsimp only [b]; omega
        have hNotIn : ∀ bi' r' x', bi' < heads → r' < mi → x' < n →
            b ≠ parentBase + (bi' * totalM + (m0 + r')) * alignUp (2 * n) 64 + 2 * x' := by
          intro bi' r' x' _ _ hx' hbEq
          have hMod := congrArg (fun z => (z - parentBase) % alignUp (2 * n) 64) hbEq
          dsimp only [b] at hMod
          rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left,
            Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hxbHi, Nat.mod_eq_of_lt (by have := alignUp64_ge (2 * n); omega)] at hMod
          omega
        rcases hPresSlice b hbEv hNotIn with hNone | hEqOld
        · exact hNone
        · rw [hEqOld]; exact hPrev sp ht y hy bi m xb hbi hm hOld hxbLo hxbHi hxbEv
      · have hEqM : m0 + (m - m0) = m := Nat.add_sub_cancel' hGe
        rw [← hEqM]
        exact hCleanSlice bi (m - m0) xb hbi (by omega) hxbLo hxbHi hxbEv
    exact validateMatmulSlicesRest_cleanPad hBase64 hDisjParent
      (fun s hs => hBnd s (List.mem_cons_of_mem _ hs))
      (fun m hm => by
        rcases hCov m hm with hc | ⟨s, hs, h1, h2⟩
        · exact Or.inl (Or.inl hc)
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr ⟨s, hs', h1, h2⟩)
      hVal hRun1 hLive1 hPrev1
  | _, _, _ :: _, [], _, _, _, _, _, _, hVal, _, _, _ => by cases hVal

end Vane.Proofs.Elf.OutputPadding
