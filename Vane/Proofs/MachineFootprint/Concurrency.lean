module

public import Vane.Proofs.MachineFootprint.Concurrency.Writers
public import Vane.Proofs.MachineFootprint.Concurrency.Actions
import Vane.Proofs.MachineFootprint.StepEquiv.Helpers
import Vane.Proofs.Verify.Basic

public section

/-! # Concrete `FootprintRespecting` Instance

Proves `machineMicroStep_footprintRespecting` over `MicroProgState`s, using `SurfaceWriter` writers (`Vane.Proofs.MachineFootprint.Concurrency.Writers`) and `MicroAction` dispatch (`Vane.Proofs.MachineFootprint.Concurrency.Actions`), re-exported here. -/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

private theorem fun_update_comm {α : Type} {t1 t2 : Nat} (hne : t1 ≠ t2) (v1 v2 : α) (f : Nat → α) :
    (fun k => if k == t2 then v2 else if k == t1 then v1 else f k) =
    (fun k => if k == t1 then v1 else if k == t2 then v2 else f k) := by
  funext k
  by_cases h1 : k = t1
  · subst h1; simp only [BEq.refl, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  · by_cases h2 : k = t2
    · subst h2; simp only [BEq.refl, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]

private theorem load_read_invariant_under_l2
    {c h w : Nat} {tgt : MemTarget} {offAt : Nat → Nat → Nat → Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hL2Eq : tgt = .l2 → ∀ ch < c, ∀ y < h, ∀ x < w,
      l2'.getD (offAt ch y x / 2) none = st.l2.getD (offAt ch y x / 2) none) :
    match st.readBuf tgt, ({ st with l2 := l2' }).readBuf tgt with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b1.getD (offAt ch y x / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b2.getD (offAt ch y x / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases ht : tgt with
  | l2 =>
    simp only [ProgState.readBuf]
    funext ch y x
    by_cases hB : ch < c ∧ y < h ∧ x < w
    · simp only [hB, and_self, ↓reduceIte]
      exact (hL2Eq ht ch hB.1 y hB.2.1 x hB.2.2).symm
    · simp only [hB, ↓reduceIte]
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hEq := readBuf_with_l2 st l2' (tgt := tgt) (by rw [ht]; intro hc; cases hc)
    rw [ht] at hEq; rw [hEq]
    cases st.readBuf _ <;> trivial

private theorem writeProgTarget_readBuf_invariant
    {st st' : ProgState} {dstTgt srcTgt : MemTarget} {wr : SurfaceWriter} {c h w : Nat}
    {offAt : Nat → Nat → Nat → Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hWrWf : WriterWf wr)
    (hDstNeL2 : dstTgt ≠ .l2) (hDstNoIn : ∀ a s, dstTgt ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, srcTgt ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dstTgt = .scratch s1 → srcTgt = .scratch s2 →
      ∀ ch < c, ∀ y < h, ∀ x < w, ¬ wr.touches (offAt ch y x / 2))
    (hWr : writeProgTarget st dstTgt wr outVal = .ok st') :
    match st.readBuf srcTgt, st'.readBuf srcTgt with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b1.getD (offAt ch y x / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b2.getD (offAt ch y x / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases hdt : dstTgt with
  | l2 => exact absurd hdt hDstNeL2
  | inputSurf a sp => exact absurd hdt (hDstNoIn a sp)
  | outputSurf a sp =>
    rw [hdt] at hWr; unfold writeProgTarget at hWr; dsimp only at hWr
    cases hA : st.outputs.any (fun q => q.1.sect.addr == a) with
    | false => rw [hA] at hWr; cases hWr
    | true =>
      rw [hA] at hWr; cases hWr
      cases hst : srcTgt with
      | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
      | inputSurf _ _ => simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> trivial
      | l2 | scratch _ => rfl
  | scratch sp1 =>
    rw [hdt] at hWr; simp only [writeProgTarget, Except.ok.injEq] at hWr; subst hWr
    cases hst : srcTgt with
    | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
    | inputSurf _ _ => simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> trivial
    | l2 => rfl
    | scratch sp2 =>
      simp only [ProgState.readBuf]
      funext ch y x
      by_cases hB : ch < c ∧ y < h ∧ x < w
      · simp only [hB, and_self, ↓reduceIte]
        exact (hWrWf.outsideEq st.scratch outVal (offAt ch y x / 2)
          (hScrDisj sp1 sp2 hdt hst ch hB.1 y hB.2.1 x hB.2.2)).symm
      · simp only [hB, ↓reduceIte]

private def MicroAction.rank : MicroAction → Nat
  | .noop => 0
  | .load _ _ _ _ => 1
  | .computeL2 _ _ _ _ => 2
  | .computeDma _ _ _ _ => 3
  | .drainDma _ _ _ => 4

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hph⟩ | ⟨hne, hcd⟩
  · exact Or.inl ⟨heq.symm, fun hp => hph (Or.elim hp (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩
  · refine Or.inr ⟨hne.symm, ?_⟩
    rcases hcd with ⟨h1, h2, a, ha, b, hb, hta, htb, hw, hov⟩ | ⟨h1, h2, a, ha, b, hb, hoa, hob, hres, hw, hov⟩
    · exact Or.inl ⟨h2, h1, b, hb, a, ha, htb, hta, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩
    · exact Or.inr ⟨h2, h1, b, hb, a, ha, hob, hoa, hres.symm, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩

private theorem readLoad_error_eq {st : ProgState} {c h w : Nat} {tgt : MemTarget}
    {offAt : Nat → Nat → Nat → Nat} {e : String}
    (hErr : readLoad st c h w tgt offAt = .error e) : e = microOpErr := by
  unfold readLoad at hErr
  cases hR : st.readBuf tgt with
  | error _ => rw [hR] at hErr; cases hErr; rfl
  | ok srcBuf =>
    rw [hR] at hErr; dsimp only at hErr
    cases hAll : (!allCoords c h w fun ch y x =>
      (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (offAt ch y x / 2) none else none).isSome) <;>
      rw [hAll] at hErr <;> cases hErr
    rfl

private theorem readLoad_eq_of_inv {st1 st2 : ProgState} {c h w : Nat} {tgt : MemTarget}
    {offAt : Nat → Nat → Nat → Nat}
    (hInv : match st1.readBuf tgt, st2.readBuf tgt with
      | .ok b1, .ok b2 =>
        (fun ch y x => if ch < c ∧ y < h ∧ x < w then b1.getD (offAt ch y x / 2) none else none) =
        (fun ch y x => if ch < c ∧ y < h ∧ x < w then b2.getD (offAt ch y x / 2) none else none)
      | .error _, .error _ => True
      | _, _ => False) :
    readLoad st2 c h w tgt offAt = readLoad st1 c h w tgt offAt := by
  unfold readLoad
  cases h1 : st1.readBuf tgt <;> cases h2 : st2.readBuf tgt
  · rfl
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; dsimp only at hInv ⊢
    exact congrArg (fun rd : Nat → Nat → Nat → Option UInt16 =>
      if !allCoords c h w (fun ch y x => (rd ch y x).isSome) then Except.error microOpErr else Except.ok rd) hInv.symm

private theorem readLoad_with_l2
    {c h w : Nat} {tgt : MemTarget} {offAt : Nat → Nat → Nat → Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hL2Eq : tgt = .l2 → ∀ ch < c, ∀ y < h, ∀ x < w,
      l2'.getD (offAt ch y x / 2) none = st.l2.getD (offAt ch y x / 2) none) :
    readLoad { st with l2 := l2' } c h w tgt offAt = readLoad st c h w tgt offAt :=
  readLoad_eq_of_inv (load_read_invariant_under_l2 hL2Eq)

private theorem readLoad_writeProgTarget
    {st st' : ProgState} {dstTgt srcTgt : MemTarget} {wr : SurfaceWriter} {c h w : Nat}
    {offAt : Nat → Nat → Nat → Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hWrWf : WriterWf wr)
    (hDstNeL2 : dstTgt ≠ .l2) (hDstNoIn : ∀ a s, dstTgt ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, srcTgt ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dstTgt = .scratch s1 → srcTgt = .scratch s2 →
      ∀ ch < c, ∀ y < h, ∀ x < w, ¬ wr.touches (offAt ch y x / 2))
    (hWr : writeProgTarget st dstTgt wr outVal = .ok st') :
    readLoad st' c h w srcTgt offAt = readLoad st c h w srcTgt offAt :=
  readLoad_eq_of_inv (writeProgTarget_readBuf_invariant hWrWf hDstNeL2 hDstNoIn hSrcNoOut hScrDisj hWr)

private theorem readLoad_poison_of_loadPortWf
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {c h w : Nat} {tgt : MemTarget} {offAt : Nat → Nat → Nat → Nat} {stg : Option L2Range}
    (hLP : LoadPortWf info surfRes fps[m1.task]! m1.task m1 c h w tgt offAt)
    (hStg : ∀ r, stg = some r → L2Covered fps[m2.task]! m2 true r.lo r.hi)
    (st : ProgState) :
    readLoad { st with l2 := poisonRanges st.l2 stg.toList } c h w tgt offAt = readLoad st c h w tgt offAt := by
  apply readLoad_with_l2
  intro htL2 ch hch y hy x hx
  apply poisonRanges_getD_outside
  intro r hr
  cases hsr : stg with
  | none => rw [hsr] at hr; cases hr
  | some r0 =>
    rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
    obtain ⟨hev, hl2, _⟩ := hLP.atCoord ch hch y hy x hx
    exact even_disj_range hev (l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2 htL2) (hStg r hsr))

private theorem readLoad_writer_l2_of_loadPortWf
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {c h w : Nat} {tgt : MemTarget} {offAt : Nat → Nat → Nat → Nat} {wr : SurfaceWriter}
    (hLP : LoadPortWf info surfRes fps[m1.task]! m1.task m1 c h w tgt offAt)
    (hWrWf : WriterWf wr)
    (hWrL2 : ∀ i, wr.touches i → L2Covered fps[m2.task]! m2 true (2 * i) (2 * i + 2))
    (st : ProgState) (outVal : Nat → Nat → Nat → Option UInt16) :
    readLoad { st with l2 := wr.apply st.l2 outVal } c h w tgt offAt = readLoad st c h w tgt offAt := by
  apply readLoad_with_l2
  intro htL2 ch hch y hy x hx
  apply hWrWf.outsideEq st.l2 outVal (offAt ch y x / 2)
  intro hT
  obtain ⟨hev, hl2, _⟩ := hLP.atCoord ch hch y hy x hx
  exact even_cell_disj_contra hev
    (l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2 htL2) (hWrL2 _ hT))

private theorem readLoad_drain_of_loadPortWf
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {c h w : Nat} {srcTgt dstTgt : MemTarget} {offAt : Nat → Nat → Nat → Nat} {wr : SurfaceWriter}
    (hLP : LoadPortWf info surfRes fps[m1.task]! m1.task m1 c h w srcTgt offAt)
    (hWrWf : WriterWf wr) (hDstNeL2 : dstTgt ≠ .l2) (hDstNoIn : ∀ a s, dstTgt ≠ .inputSurf a s)
    (hWrDram : ∀ i, wr.touches i → DramCovered info surfRes fps[m2.task]! m2.task m2 true dstTgt (2 * i) (2 * i + 2))
    {st st' : ProgState} {outVal : Nat → Nat → Nat → Option UInt16}
    (hWr : writeProgTarget st dstTgt wr outVal = .ok st') :
    readLoad st' c h w srcTgt offAt = readLoad st c h w srcTgt offAt := by
  apply readLoad_writeProgTarget hWrWf hDstNeL2 hDstNoIn hLP.noOut _ hWr
  intro sp1 sp2 hdt2 hst1 ch hch y hy x hx hT
  have hSrcNeL2 : srcTgt ≠ .l2 := by rw [hst1]; intro hc; cases hc
  obtain ⟨hev, _, hdram⟩ := hLP.atCoord ch hch y hy x hx
  exact even_cell_disj_contra hev
    (dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl)
      (Or.inl ⟨sp2, sp1, hst1, hdt2⟩) (hdram hSrcNeL2) (hWrDram _ hT))

private theorem writer_poison_comm_opt
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {wr : SurfaceWriter} (hwr : WriterWf wr) {stg : Option L2Range}
    (hStg : ∀ r, stg = some r → L2Covered fps[m1.task]! m1 true r.lo r.hi)
    (hWr : ∀ i, wr.touches i → L2Covered fps[m2.task]! m2 true (2 * i) (2 * i + 2))
    (l2 : Surface UInt16) (v : Nat → Nat → Nat → Option UInt16) :
    poisonRanges (wr.apply l2 v) stg.toList = wr.apply (poisonRanges l2 stg.toList) v := by
  apply writer_poisonRanges_comm hwr stg.toList l2
  intro r hr i hT
  cases hsr : stg with
  | none => rw [hsr] at hr; cases hr
  | some r0 =>
    rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
    exact range_disj_of_cell_disj
      (l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) (hStg r hsr) (hWr i hT))

private theorem outputs_map_any_eq (outs : Array (ValidatedSurface × Surface UInt16))
    (a1 a2 : UInt64) (wr : SurfaceWriter) (v : Nat → Nat → Nat → Option UInt16) :
    (outs.map fun q => if q.1.sect.addr == a2 then (q.1, wr.apply q.2 v) else q).any
      (fun q => q.1.sect.addr == a1) = outs.any (fun q => q.1.sect.addr == a1) := by
  have hFst : ∀ q : ValidatedSurface × Surface UInt16,
      (if (q.1.sect.addr == a2) = true then (q.1, wr.apply q.2 v) else q).1 = q.1 := fun q => by
    cases q.1.sect.addr == a2 <;> rfl
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_iff_exists, Array.any_iff_exists]
  simp only [Array.size_map, Array.getElem_map, hFst]

private theorem fetchSrcs_with_prog (s : MicroProgState) (p : ProgState) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p } t need2 mk = fetchSrcs s t need2 mk := rfl

private theorem fetchSrcs_with_res (s : MicroProgState) (p : ProgState)
    (rb : Nat → Option (Nat → Nat → Nat → Option UInt16)) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, resBuf := rb } t need2 mk = fetchSrcs s t need2 mk := rfl

private theorem readOptLoad_error_eq {st : ProgState} {p? : Option LoadSpec} {e : String}
    (h : readOptLoad st p? = .error e) : e = microOpErr := by
  cases p? with
  | none => cases h
  | some p =>
    dsimp only [readOptLoad] at h
    cases hr : readLoad st p.c p.h p.w p.tgt p.offAt with
    | error e' => rw [hr] at h; cases h; exact readLoad_error_eq hr
    | ok _ => rw [hr] at h; cases h

private theorem readLoadPair_error_eq {st : ProgState} {p1? p2? : Option LoadSpec} {e : String}
    (h : readLoadPair st p1? p2? = .error e) : e = microOpErr := by
  unfold readLoadPair at h
  cases h2 : readOptLoad st p2? with
  | error e2 => rw [h2] at h; cases h; exact readOptLoad_error_eq h2
  | ok _ =>
    rw [h2] at h
    cases h1 : readOptLoad st p1? with
    | error e1 => rw [h1] at h; cases h; exact readOptLoad_error_eq h1
    | ok _ => rw [h1] at h; cases h

private theorem readLoadPair_congr {st1 st2 : ProgState} {p1? p2? : Option LoadSpec}
    (h1 : ∀ p, p1? = some p → readLoad st2 p.c p.h p.w p.tgt p.offAt = readLoad st1 p.c p.h p.w p.tgt p.offAt)
    (h2 : ∀ p, p2? = some p → readLoad st2 p.c p.h p.w p.tgt p.offAt = readLoad st1 p.c p.h p.w p.tgt p.offAt) :
    readLoadPair st2 p1? p2? = readLoadPair st1 p1? p2? := by
  cases p2? with
  | none =>
    cases p1? with
    | none => rfl
    | some p1 => simp only [readLoadPair, readOptLoad, h1 p1 rfl]
  | some p2 =>
    simp only [readLoadPair, readOptLoad, h2 p2 rfl]
    cases readLoad st1 p2.c p2.h p2.w p2.tgt p2.offAt with
    | error _ => rfl
    | ok _ =>
      cases p1? with
      | none => rfl
      | some p1 => simp only [h1 p1 rfl]

private theorem readLoadPair_poison_of_wf
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {p1? p2? : Option LoadSpec} {stg : Option L2Range}
    (h1 : OptLoadWf info surfRes fps[m1.task]! m1.task m1 p1?)
    (h2 : OptLoadWf info surfRes fps[m1.task]! m1.task m1 p2?)
    (hStg : ∀ r, stg = some r → L2Covered fps[m2.task]! m2 true r.lo r.hi)
    (st : ProgState) :
    readLoadPair { st with l2 := poisonRanges st.l2 stg.toList } p1? p2? = readLoadPair st p1? p2? :=
  readLoadPair_congr
    (fun _ hp => by rw [hp] at h1; exact readLoad_poison_of_loadPortWf ht1 ht2 hne hNoConf h1 hStg st)
    (fun _ hp => by rw [hp] at h2; exact readLoad_poison_of_loadPortWf ht1 ht2 hne hNoConf h2 hStg st)

private theorem readLoadPair_writer_l2_of_wf
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {p1? p2? : Option LoadSpec} {wr : SurfaceWriter}
    (h1 : OptLoadWf info surfRes fps[m1.task]! m1.task m1 p1?)
    (h2 : OptLoadWf info surfRes fps[m1.task]! m1.task m1 p2?)
    (hWrWf : WriterWf wr)
    (hWrL2 : ∀ i, wr.touches i → L2Covered fps[m2.task]! m2 true (2 * i) (2 * i + 2))
    (st : ProgState) (outVal : Nat → Nat → Nat → Option UInt16) :
    readLoadPair { st with l2 := wr.apply st.l2 outVal } p1? p2? = readLoadPair st p1? p2? :=
  readLoadPair_congr
    (fun _ hp => by rw [hp] at h1; exact readLoad_writer_l2_of_loadPortWf ht1 ht2 hne hNoConf h1 hWrWf hWrL2 st outVal)
    (fun _ hp => by rw [hp] at h2; exact readLoad_writer_l2_of_loadPortWf ht1 ht2 hne hNoConf h2 hWrWf hWrL2 st outVal)

private theorem readLoadPair_drain_of_wf
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {p1? p2? : Option LoadSpec} {dstTgt : MemTarget} {wr : SurfaceWriter}
    (h1 : OptLoadWf info surfRes fps[m1.task]! m1.task m1 p1?)
    (h2 : OptLoadWf info surfRes fps[m1.task]! m1.task m1 p2?)
    (hWrWf : WriterWf wr) (hDstNeL2 : dstTgt ≠ .l2) (hDstNoIn : ∀ a s, dstTgt ≠ .inputSurf a s)
    (hWrDram : ∀ i, wr.touches i → DramCovered info surfRes fps[m2.task]! m2.task m2 true dstTgt (2 * i) (2 * i + 2))
    {st st' : ProgState} {outVal : Nat → Nat → Nat → Option UInt16}
    (hWr : writeProgTarget st dstTgt wr outVal = .ok st') :
    readLoadPair st' p1? p2? = readLoadPair st p1? p2? :=
  readLoadPair_congr
    (fun _ hp => by rw [hp] at h1; exact readLoad_drain_of_loadPortWf ht1 ht2 hne hNoConf h1 hWrWf hDstNeL2 hDstNoIn hWrDram hWr)
    (fun _ hp => by rw [hp] at h2; exact readLoad_drain_of_loadPortWf ht1 ht2 hne hNoConf h2 hWrWf hDstNeL2 hDstNoIn hWrDram hWr)

private theorem setOptBuf_comm {t1 t2 : Nat} (hne : t1 ≠ t2)
    (buf : Nat → Option (Nat → Nat → Nat → Option UInt16))
    (v1? v2? : Option (Nat → Nat → Nat → Option UInt16)) :
    setOptBuf (setOptBuf buf t1 v1?) t2 v2? = setOptBuf (setOptBuf buf t2 v2?) t1 v1? := by
  cases v1? <;> cases v2? <;> simp only [setOptBuf, fun_update_comm hne]

private theorem fetchSrcs_with_optSrcs (s : MicroProgState) (p : ProgState) {t1 t2 : Nat} (hne : t1 ≠ t2)
    (v1? v2? : Option (Nat → Nat → Nat → Option UInt16)) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, src1Buf := setOptBuf s.src1Buf t1 v1?, src2Buf := setOptBuf s.src2Buf t1 v2? } t2 need2 mk =
    fetchSrcs s t2 need2 mk := by
  cases v1? <;> cases v2? <;>
    simp only [fetchSrcs, setOptBuf, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte]

private theorem execAction_comm_distinct_le
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp} {a1 a2 : MicroAction}
    (hrank : a1.rank ≤ a2.rank)
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    (hw1 : ActionWf info surfRes fps[m1.task]! m1 a1)
    (hw2 : ActionWf info surfRes fps[m2.task]! m2 a2)
    (s : MicroProgState) :
    (execAction a1 s >>= execAction a2) = (execAction a2 s >>= execAction a1) := by
  have hNoConfSym : ¬ MicroOpsConflict fps m2 m1 := fun hc => hNoConf (microOpsConflict_symm hc)
  cases a1 with
  | noop =>
    rw [show execAction .noop s = .ok s from rfl]
    dsimp only [bind, Except.bind]
    cases execAction a2 s <;> rfl
  | load t1 p1a? p1b? stg1 =>
    rcases hw1 with ⟨rfl, _, hlp1a, hlp1b, hstg1⟩
    cases a2 with
    | noop => cases hrank
    | load t2 p2a? p2b? stg2 =>
      rcases hw2 with ⟨rfl, _, hlp2a, hlp2b, hstg2⟩
      have hRL12 := readLoadPair_poison_of_wf ht2 ht1 hne.symm hNoConfSym hlp2a hlp2b hstg1 s.prog
      have hRL21 := readLoadPair_poison_of_wf ht1 ht2 hne hNoConf hlp1a hlp1b hstg2 s.prog
      simp only [execAction]
      cases hE1 : readLoadPair s.prog p1a? p1b? <;> cases hE2 : readLoadPair s.prog p2a? p2b?
      · rw [readLoadPair_error_eq hE1, readLoadPair_error_eq hE2]; rfl
      · simp only [execAction, bind, Except.bind, hRL21, hE1]
      · simp only [execAction, bind, Except.bind, hRL12, hE2]
      · simp only [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2,
          poisonRanges_comm, setOptBuf_comm hne]
    | computeL2 t2 wr2 need2 mk2 =>
      rcases hw2 with ⟨rfl, _, hwr2, hl2_2⟩
      simp only [execAction]
      cases hE1 : readLoadPair s.prog p1a? p1b? <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoadPair_error_eq hE1]; rfl
      · rename_i _ outVal
        have hRL := readLoadPair_writer_l2_of_wf ht1 ht2 hne hNoConf hlp1a hlp1b hwr2 hl2_2 s.prog outVal
        simp only [execAction, bind, Except.bind, hRL, hE1]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_optSrcs s _ hne, hE2]
      · rename_i _ outVal
        have hRL := readLoadPair_writer_l2_of_wf ht1 ht2 hne hNoConf hlp1a hlp1b hwr2 hl2_2 s.prog outVal
        have hPW := writer_poison_comm_opt ht1 ht2 hne hNoConf hwr2 hstg1 hl2_2 s.prog.l2 outVal
        simp only [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_optSrcs s _ hne, hE2, hPW]
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, _, hstg2⟩
      have hRL := readLoadPair_poison_of_wf ht1 ht2 hne hNoConf hlp1a hlp1b hstg2 s.prog
      simp only [execAction]
      cases hE1 : readLoadPair s.prog p1a? p1b? <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoadPair_error_eq hE1]; rfl
      · simp only [execAction, bind, Except.bind, hRL, hE1]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_optSrcs s _ hne, hE2]
      · simp only [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_optSrcs s _ hne, hE2, poisonRanges_comm]
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, _, hwr2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hRes : s.resBuf m2.task with
      | none =>
        cases hE1 : readLoadPair s.prog p1a? p1b?
        · rw [readLoadPair_error_eq hE1]; rfl
        · simp only [execAction, bind, Except.bind, hRes]
      | some outVal =>
        have hW2L2 := writeProgTarget_with_l2 s.prog (poisonRanges s.prog.l2 stg1.toList) hNeL2 wr2 outVal
        cases hWr : writeProgTarget s.prog tgt2 wr2 outVal with
        | error _ =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          cases hE1 : readLoadPair s.prog p1a? p1b?
          · rw [readLoadPair_error_eq hE1]; simp only [bind, Except.bind, hWr]
          · simp only [execAction, bind, Except.bind, hRes, hWr, hW2L2]
        | ok prog' =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          have hL2Eq := writeProgTarget_nonL2_l2 hNeL2 hWr
          have hRL := readLoadPair_drain_of_wf ht1 ht2 hne hNoConf hlp1a hlp1b hwr2 hNeL2 hNoIn2 hdram2 hWr
          cases hE1 : readLoadPair s.prog p1a? p1b?
          · simp only [execAction, bind, Except.bind, hWr, hRL, hE1]
          · simp only [execAction, bind, Except.bind, hRes, hWr, hW2L2, hRL, hE1, hL2Eq]
  | computeL2 t1 wr1 need1 mk1 =>
    rcases hw1 with ⟨rfl, _, hwr1, hl2_1⟩
    cases a2 with
    | noop | load _ _ _ _ =>
      exact absurd hrank (Nat.not_le_of_gt (nat_lt_of_ble rfl))
    | computeL2 t2 wr2 need2 mk2 =>
      rcases hw2 with ⟨rfl, _, hwr2, hl2_2⟩
      have hDisj : ∀ i, ¬ (wr1.touches i ∧ wr2.touches i) := fun i ⟨hT1, hT2⟩ =>
        two_mul_cell_disj_contra (l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) (hl2_1 i hT1) (hl2_2 i hT2))
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_prog, hE2]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1, hE2,
          writer_writer_comm hwr1 hwr2 s.prog.l2 hDisj]
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, _, hstg2⟩
      have hPW : ∀ v, poisonRanges (wr1.apply s.prog.l2 v) dstStg2.toList =
          wr1.apply (poisonRanges s.prog.l2 dstStg2.toList) v :=
        writer_poison_comm_opt ht2 ht1 hne.symm hNoConfSym hwr1 hstg2 hl2_1 s.prog.l2
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_res, hE1]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_prog, hE2]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_res, hE1, hE2, hPW]
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, _, hwr2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]; cases writeProgTarget s.prog tgt2 wr2 _ <;> simp only [execAction, fetchSrcs_with_prog, hE1]
      · simp only [execAction, bind, Except.bind, hRes]
      · rename_i v1 outVal
        have hWL2 := writeProgTarget_with_l2 s.prog (wr1.apply s.prog.l2 v1) hNeL2 wr2 outVal
        cases hWr : writeProgTarget s.prog tgt2 wr2 outVal with
        | error _ => rw [hWr] at hWL2; simp only [Except.map] at hWL2; simp only [execAction, bind, Except.bind, hRes, hWr, hWL2]
        | ok _ =>
          have hL2Eq := writeProgTarget_nonL2_l2 hNeL2 hWr
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp only [execAction, bind, Except.bind, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | computeDma t1 dstStg1 need1 mk1 =>
    rcases hw1 with ⟨rfl, _, hstg1⟩
    cases a2 with
    | noop | load _ _ _ _ | computeL2 _ _ _ _ => exact absurd hrank (Nat.not_le_of_gt (nat_lt_of_ble rfl))
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, _, hstg2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_res, hE1]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_res, hE2]
      · simp only [execAction, bind, Except.bind, fetchSrcs_with_res, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, _, hwr2, hNeL2, hNoIn2, hdram2⟩
      have hneB : (m2.task == m1.task) = false := beq_false_of_ne hne.symm
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]; cases writeProgTarget s.prog tgt2 wr2 _ <;> simp only [execAction, fetchSrcs_with_prog, hE1]
      · simp only [execAction, bind, Except.bind, hneB, Bool.false_eq_true, ↓reduceIte, hRes]
      · rename_i v1 outVal
        have hWL2 := writeProgTarget_with_l2 s.prog (poisonRanges s.prog.l2 dstStg1.toList) hNeL2 wr2 outVal
        cases hWr : writeProgTarget s.prog tgt2 wr2 outVal with
        | error _ => rw [hWr] at hWL2; simp only [Except.map] at hWL2; simp only [execAction, bind, Except.bind, hneB, Bool.false_eq_true, ↓reduceIte, hRes, hWr, hWL2]
        | ok _ =>
          have hL2Eq := writeProgTarget_nonL2_l2 hNeL2 hWr
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp only [execAction, bind, Except.bind, hneB, Bool.false_eq_true, ↓reduceIte, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | drainDma t1 tgt1 wr1 =>
    rcases hw1 with ⟨rfl, _, hwr1, hNeL2_1, hNoIn1, hdram1⟩
    cases a2 with
    | noop | load _ _ _ _ | computeL2 _ _ _ _ | computeDma _ _ _ _ =>
      exact absurd hrank (Nat.not_le_of_gt (nat_lt_of_ble rfl))
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, _, hwr2, hNeL2_2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hR1 : s.resBuf m1.task <;> cases hR2 : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases writeProgTarget s.prog tgt2 wr2 _ <;> simp only [execAction, hR1]
      · simp only [bind, Except.bind]
        cases writeProgTarget s.prog tgt1 wr1 _ <;> simp only [execAction, hR2]
      · rename_i v1 v2
        simp only [bind, Except.bind]
        cases hdt1 : tgt1 with
        | l2 => exact absurd hdt1 hNeL2_1
        | inputSurf a sp => exact absurd hdt1 (hNoIn1 a sp)
        | scratch sp1 =>
          cases hdt2 : tgt2 with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            have hDisj : ∀ i, ¬ (wr1.touches i ∧ wr2.touches i) := fun i ⟨hT1, hT2⟩ =>
              two_mul_cell_disj_contra
                (dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl)
                  (Or.inl ⟨sp1, sp2, hdt1, hdt2⟩) (hdram1 i hT1) (hdram2 i hT2))
            simp only [execAction, hR1, hR2, writeProgTarget,
              writer_writer_comm hwr1 hwr2 s.prog.scratch hDisj]
          | outputSurf a2 sp2 =>
            simp only [writeProgTarget]
            cases hA2 : s.prog.outputs.any (fun q => q.1.sect.addr == a2) <;>
              simp only [execAction, hR1, hR2, writeProgTarget, hA2, Bool.false_eq_true, ↓reduceIte]
        | outputSurf a1 sp1 =>
          cases hdt2 : tgt2 with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            simp only [writeProgTarget]
            cases hA1 : s.prog.outputs.any (fun q => q.1.sect.addr == a1) <;>
              simp only [execAction, hR1, hR2, writeProgTarget, hA1, Bool.false_eq_true, ↓reduceIte]
          | outputSurf a2 sp2 =>
            simp only [writeProgTarget]
            have hAny1 := outputs_map_any_eq s.prog.outputs a1 a2 wr2 v2
            have hAny2 := outputs_map_any_eq s.prog.outputs a2 a1 wr1 v1
            cases hA1 : s.prog.outputs.any (fun q => q.1.sect.addr == a1) <;>
            cases hA2 : s.prog.outputs.any (fun q => q.1.sect.addr == a2)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR1, writeProgTarget, hA1, hAny1, Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR2, writeProgTarget, hA2, hAny2, Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR1, hR2, writeProgTarget, hA1, hA2, hAny1, hAny2, ↓reduceIte,
                Except.ok.injEq, MicroProgState.mk.injEq, ProgState.mk.injEq, true_and, and_true]
              rw [Array.map_map, Array.map_map]
              apply Array.map_congr_left
              intro q _
              dsimp only [Function.comp]
              by_cases ha : a1 = a2
              · subst ha
                have hDisj : ∀ i, ¬ (wr1.touches i ∧ wr2.touches i) := fun i ⟨hT1, hT2⟩ =>
                  two_mul_cell_disj_contra
                    (dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl)
                      (Or.inr ⟨a1, sp1, sp2, hdt1, hdt2⟩) (hdram1 i hT1) (hdram2 i hT2))
                by_cases hq : q.1.sect.addr = a1
                · simp only [hq, BEq.refl, ↓reduceIte, writer_writer_comm hwr1 hwr2 q.2 hDisj]
                · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte]
              · by_cases hq1 : q.1.sect.addr = a1
                · simp only [hq1, BEq.refl, ↓reduceIte, beq_false_of_ne ha, Bool.false_eq_true]
                · by_cases hq2 : q.1.sect.addr = a2
                  · simp only [hq2, BEq.refl, ↓reduceIte, beq_false_of_ne (Ne.symm ha), Bool.false_eq_true]
                  · simp only [beq_false_of_ne hq1, beq_false_of_ne hq2, Bool.false_eq_true, ↓reduceIte]

private theorem execAction_comm_distinct
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp} {a1 a2 : MicroAction}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    (hw1 : ActionWf info surfRes fps[m1.task]! m1 a1)
    (hw2 : ActionWf info surfRes fps[m2.task]! m2 a2)
    (s : MicroProgState) :
    (execAction a1 s >>= execAction a2) = (execAction a2 s >>= execAction a1) := by
  by_cases hle : a1.rank ≤ a2.rank
  · exact execAction_comm_distinct_le hle ht1 ht2 hne hNoConf hw1 hw2 s
  · exact (execAction_comm_distinct_le (Nat.le_of_not_ge hle) ht2 ht1 hne.symm
      (fun hc => hNoConf (microOpsConflict_symm hc)) hw2 hw1 s).symm

private theorem readLoad_bcast_poison_of_disj {c h w cs hs ws : Nat} {src : MemRegion} {stg : Option L2Range}
    (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hcS : cs = 1 ∨ cs = c) (hhS : hs = 1 ∨ hs = h) (hwS : ws = 1 ∨ ws = w)
    (hStr : mfPortStridesOk src.port cs hs ws) (st : ProgState)
    (hDisj : src.target = .l2 → ∀ r, stg = some r →
      r.hi ≤ src.port.base ∨ src.port.base + src.port.extent cs hs ws ≤ r.lo) :
    readLoad { st with l2 := poisonRanges st.l2 stg.toList } c h w src.target
      (fun a b d => src.port.offset (bcastIdx cs a) (bcastIdx hs b) (bcastIdx ws d)) =
    readLoad st c h w src.target
      (fun a b d => src.port.offset (bcastIdx cs a) (bcastIdx hs b) (bcastIdx ws d)) :=
  readLoad_with_l2 fun htl2 a ha b hb d hd => by
    apply poisonRanges_getD_outside; intro r hr
    cases hsr : stg with
    | none => rw [hsr] at hr; cases hr
    | some r0 =>
      rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
      obtain ⟨hlo, hhi⟩ := mf_port_offset_in_extent hStr (bcastIdx_lt hc0 hcS ha) (bcastIdx_lt hh0 hhS hb) (bcastIdx_lt hw0 hwS hd)
      exact disj_to_elem_outside (hDisj htl2 r hsr) (mf_port_offset_even hStr _ _ _) hlo hhi

private theorem machineMicroStep_comm_s1_s2
    {ops : Array DecodedTaskOp} {t : Nat} (ht : t < ops.size)
    (hWf : DecodedTaskOpWf ops[t]) (s : MicroProgState) :
    (machineMicroStep ops (.s1 t) s >>= machineMicroStep ops (.s2 t)) =
    (machineMicroStep ops (.s2 t) s >>= machineMicroStep ops (.s1 t)) := by
  have hAt : ops[t]? = some ops[t] := by simp only [Array.getElem?_eq_getElem, ht]
  cases hOp : ops[t] with
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst stg1 stg2 dstStg bop =>
    rw [hOp] at hWf
    rcases hWf with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hs1, hs2, _,
      _, _, _, _, _, _, _, _, _, hL2⟩
    have hRL12 := readLoad_bcast_poison_of_disj (stg := stg1) hc0 hh0 hw0 hc2 hh2 hw2 hs2 s.prog fun ht2l2 r hsr =>
      stage_disj_of_checkIntraTaskL2
        (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
        (l2 := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false } ::
               ((stg2.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                (l2AccessOfRegion dst c h w true).toList ++
                (dstStg.map fun r => { range := r, isWrite := true : L2Access }).toList))
        (by simpa only [twoSrcL2Accesses, l2AccessOfRegion, ht2l2, Option.toList_some, List.cons_append, List.nil_append, List.append_assoc] using hL2)
        (List.mem_cons_self ..) r (by rw [hsr]; exact List.mem_singleton_self _)
    have hRL21 := readLoad_bcast_poison_of_disj (stg := stg2) hc0 hh0 hw0 hc1 hh1 hw1 hs1 s.prog fun ht1l2 r hsr => by
      have hd := checkIntraTaskL2_pairs hL2 (l1 := [])
        (l2 := (stg1.map fun r => { range := r, isWrite := true : L2Access }).toList ++
               (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
               ({ range := r, isWrite := true } ::
                ((l2AccessOfRegion dst c h w true).toList ++
                 (dstStg.map fun r => { range := r, isWrite := true : L2Access }).toList)))
        (a := { range := { lo := src1.port.base, hi := src1.port.base + src1.port.extent c1 h1 w1 }, isWrite := false })
        (b := { range := r, isWrite := true })
        (by simp only [twoSrcL2Accesses, hsr, l2AccessOfRegion, ht1l2, Option.map_some, Option.toList_some,
              List.cons_append, List.nil_append, List.append_assoc])
        (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))) (Or.inr rfl)
      unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
      exact hd.elim Or.inr Or.inl
    have hStep1 : ∀ st, machineMicroStep ops (.s1 t) st =
        execAction (.load t (some ⟨c, h, w, src1.target,
          fun a b d => src1.port.offset (bcastIdx c1 a) (bcastIdx h1 b) (bcastIdx w1 d)⟩) none stg1) st := fun st => by
      unfold machineMicroStep; dsimp only [MicroOp.task]; rw [hAt, hOp]; exact exec_load1_eq ..
    have hStep2 : ∀ st, machineMicroStep ops (.s2 t) st =
        execAction (.load t none (some ⟨c, h, w, src2.target,
          fun a b d => src2.port.offset (bcastIdx c2 a) (bcastIdx h2 b) (bcastIdx w2 d)⟩) stg2) st := fun st => by
      unfold machineMicroStep; dsimp only [MicroOp.task]; rw [hAt, hOp]; exact exec_load2_eq ..
    rw [hStep1 s, hStep2 s]
    simp only [execAction, readLoadPair, readOptLoad, setOptBuf]
    cases hE1 : readLoad s.prog c h w src1.target (fun a b d => src1.port.offset (bcastIdx c1 a) (bcastIdx h1 b) (bcastIdx w1 d)) <;>
    cases hE2 : readLoad s.prog c h w src2.target (fun a b d => src2.port.offset (bcastIdx c2 a) (bcastIdx h2 b) (bcastIdx w2 d))
    · rw [readLoad_error_eq hE1, readLoad_error_eq hE2]; rfl
    · simp only [bind, Except.bind, hStep1, execAction, readLoadPair, readOptLoad, hRL21, hE1]
    · simp only [bind, Except.bind, hStep2, execAction, readLoadPair, readOptLoad, hRL12, hE2]
    · simp only [bind, Except.bind, hStep1, hStep2, execAction, readLoadPair, readOptLoad, setOptBuf,
        hRL12, hRL21, hE1, hE2, poisonRanges_comm]
  | _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      unfold machineMicroStep; dsimp only [MicroOp.task]; rw [hAt, hOp]
    rw [h2 s]
    cases h1 : machineMicroStep ops (.s1 t) s <;> simp only [bind, Except.bind, h2, h1]

private theorem machineMicroStep_comm_of_oob {ops : Array DecodedTaskOp} {m1 m2 : MicroOp}
    (hOob : ¬ m1.task < ops.size) (s : MicroProgState) :
    (machineMicroStep ops m1 s >>= machineMicroStep ops m2) =
    (machineMicroStep ops m2 s >>= machineMicroStep ops m1) := by
  have hNone : ops[m1.task]? = none := Array.getElem?_eq_none (Nat.not_lt.mp hOob)
  have hStep : ∀ st, machineMicroStep ops m1 st = .ok st := fun st => by unfold machineMicroStep; rw [hNone]
  rw [hStep s]; cases hM2 : machineMicroStep ops m2 s <;> simp only [bind, Except.bind, hStep, hM2]

/-- Concrete `FootprintRespecting` instance for `machineMicroStep ops` over all `MicroProgState`s. -/
theorem machineMicroStep_footprintRespecting
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    (hSz : ops.size = fps.size)
    (hWf : ∀ i (hi : i < ops.size), DecodedTaskOpWf ops[i])
    (hFp : ∀ i (hi : i < ops.size), TaskOpWithinFootprint info surfRes i ops[i] (fps[i]'(hSz ▸ hi))) :
    FootprintRespecting fps (machineMicroStep ops) := by
  intro m1 m2 hNoConf s
  by_cases h1 : m1.task < ops.size
  · by_cases h2 : m2.task < ops.size
    · by_cases heq : m1.task = m2.task
      · have hPh : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0) :=
          Classical.byContradiction fun hP => hNoConf (Or.inl ⟨heq, hP⟩)
        rcases hPh with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · cases m1 <;> cases m2 <;> first
            | (cases hp1; done) | (cases hp2; done)
            | (dsimp only [MicroOp.task] at heq h1; subst heq; exact machineMicroStep_comm_s1_s2 h1 (hWf _ h1) s)
        · cases m1 <;> cases m2 <;> first
            | (cases hp1; done) | (cases hp2; done)
            | (dsimp only [MicroOp.task] at heq h1; subst heq; exact (machineMicroStep_comm_s1_s2 h1 (hWf _ h1) s).symm)
      · obtain ⟨a1, hEq1, hAw1⟩ := action_of_microStep hSz hWf hFp m1 h1
        obtain ⟨a2, hEq2, hAw2⟩ := action_of_microStep hSz hWf hFp m2 h2
        have hL : (machineMicroStep ops m1 s >>= machineMicroStep ops m2) = (execAction a1 s >>= execAction a2) := by
          rw [hEq1 s]; cases execAction a1 s <;> simp only [bind, Except.bind, hEq2]
        have hR : (machineMicroStep ops m2 s >>= machineMicroStep ops m1) = (execAction a2 s >>= execAction a1) := by
          rw [hEq2 s]; cases execAction a2 s <;> simp only [bind, Except.bind, hEq1]
        rw [hL, hR]; exact execAction_comm_distinct (hSz ▸ h1) (hSz ▸ h2) heq hNoConf hAw1 hAw2 s
    · exact (machineMicroStep_comm_of_oob h2 s).symm
  · exact machineMicroStep_comm_of_oob h1 s

end Vane.Proofs
