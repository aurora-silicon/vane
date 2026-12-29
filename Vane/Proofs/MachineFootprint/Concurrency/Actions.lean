module

public import Vane.Proofs.MachineFootprint.Concurrency.Writers
import Vane.Proofs.MachineFootprint.StepEquiv.Helpers

public section

/-! # Concrete `FootprintRespecting` Instance — `Actions` (`Vane.Proofs.MachineFootprint.Concurrency.Actions`)

`LoadSpec`, `MicroAction`, `LoadPortWf`, action dispatch, and `action_of_microStep`; second submodule of `Vane.Proofs.MachineFootprint.Concurrency`. -/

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

/-- Helper action descriptors to factor micro-op commutativity and simulation proofs cleanly.
    Every `machineMicroStep ops m` reduces to one of 5 primitive micro-actions. -/
structure LoadSpec where
  c : Nat
  h : Nat
  w : Nat
  tgt : MemTarget
  offAt : Nat → Nat → Nat → Nat

inductive MicroAction where
  | noop
  | load (t : Nat) (p1? p2? : Option LoadSpec) (stage? : Option L2Range)
  | computeL2 (t : Nat) (wr : SurfaceWriter) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | computeDma (t : Nat) (dstStage? : Option L2Range) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | drainDma (t : Nat) (tgt : MemTarget) (wr : SurfaceWriter)

@[expose] def readLoad (st : ProgState) (c h w : Nat) (tgt : MemTarget)
    (offAt : Nat → Nat → Nat → Nat) :
    Except String (Nat → Nat → Nat → Option UInt16) :=
  match st.readBuf tgt with
  | .error _ => .error microOpErr
  | .ok srcBuf =>
    let read (ch y x : Nat) : Option UInt16 :=
      if ch < c ∧ y < h ∧ x < w then
        srcBuf.getD (offAt ch y x / 2) none
      else none
    if !allCoords c h w (fun ch y x => (read ch y x).isSome) then .error microOpErr
    else .ok read

@[expose] def readOptLoad (st : ProgState) (p? : Option LoadSpec) :
    Except String (Option (Nat → Nat → Nat → Option UInt16)) :=
  match p? with
  | none => .ok none
  | some p =>
    match readLoad st p.c p.h p.w p.tgt p.offAt with
    | .error e => .error e
    | .ok rd => .ok (some rd)

@[expose] def readLoadPair (st : ProgState) (p1? p2? : Option LoadSpec) :
    Except String (Option (Nat → Nat → Nat → Option UInt16) × Option (Nat → Nat → Nat → Option UInt16)) :=
  match readOptLoad st p2? with
  | .error e => .error e
  | .ok r2? =>
    match readOptLoad st p1? with
    | .error e => .error e
    | .ok r1? => .ok (r1?, r2?)

@[expose] def setOptBuf (buf : Nat → Option (Nat → Nat → Nat → Option UInt16))
    (t : Nat) (v? : Option (Nat → Nat → Nat → Option UInt16)) :
    Nat → Option (Nat → Nat → Nat → Option UInt16) :=
  match v? with
  | none => buf
  | some v => fun k => if k == t then some v else buf k

@[expose] def fetchSrcs (s : MicroProgState) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    Option (Nat → Nat → Nat → Option UInt16) :=
  if need2 then
    match s.src1Buf t, s.src2Buf t with
    | some r1, some r2 => some (mk r1 r2)
    | _, _ => none
  else
    match s.src1Buf t with
    | some r1 => some (mk r1 (fun _ _ _ => none))
    | none => none

@[expose] def execAction (act : MicroAction) (s : MicroProgState) : Except String MicroProgState :=
  match act with
  | .noop => .ok s
  | .load t p1? p2? stage? =>
    match readLoadPair s.prog p1? p2? with
    | .error e => .error e
    | .ok (r1?, r2?) =>
      .ok { s with
        prog := { s.prog with l2 := poisonRanges s.prog.l2 stage?.toList }
        src1Buf := setOptBuf s.src1Buf t r1?
        src2Buf := setOptBuf s.src2Buf t r2? }
  | .computeL2 t wr need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with prog := { s.prog with l2 := wr.apply s.prog.l2 outVal } }
  | .computeDma t dstStage? need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with
        prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
        resBuf := fun k => if k == t then some outVal else s.resBuf k }
  | .drainDma t tgt wr =>
    match s.resBuf t with
    | none => .error microOpErr
    | some outVal =>
      match writeProgTarget s.prog tgt wr outVal with
      | .error _ => .error microOpErr
      | .ok prog' => .ok { s with prog := prog' }

structure LoadPortWf (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (t : Nat) (m : MicroOp)
    (c h w : Nat) (tgt : MemTarget) (offAt : Nat → Nat → Nat → Nat) : Prop where
  cPos : 0 < c
  hPos : 0 < h
  wPos : 0 < w
  atCoord : ∀ ch < c, ∀ y < h, ∀ x < w,
    offAt ch y x % 2 = 0 ∧
    (tgt = .l2 → L2Covered fp m false (offAt ch y x) (offAt ch y x + 2)) ∧
    (tgt ≠ .l2 → DramCovered info surfRes fp t m false tgt (offAt ch y x) (offAt ch y x + 2))
  noOut : ∀ a s, tgt ≠ .outputSurf a s

@[expose] def OptLoadWf (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (t : Nat) (m : MicroOp) : Option LoadSpec → Prop
  | none => True
  | some p => LoadPortWf info surfRes fp t m p.c p.h p.w p.tgt p.offAt

@[expose] def ActionWf (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (m : MicroOp) : MicroAction → Prop
  | .noop => True
  | .load t p1? p2? stage? =>
    t = m.task ∧ (∀ t', m ≠ .r t') ∧
    OptLoadWf info surfRes fp t m p1? ∧
    OptLoadWf info surfRes fp t m p2? ∧
    (∀ r, stage? = some r → L2Covered fp m true r.lo r.hi)
  | .computeL2 t wr _ _ =>
    t = m.task ∧ m = .c t ∧ WriterWf wr ∧ (∀ i, wr.touches i → L2Covered fp m true (2 * i) (2 * i + 2))
  | .computeDma t dstStage? _ _ =>
    t = m.task ∧ m = .c t ∧ ∀ r, dstStage? = some r → L2Covered fp m true r.lo r.hi
  | .drainDma t tgt wr =>
    t = m.task ∧ m = .r t ∧ WriterWf wr ∧
    tgt ≠ .l2 ∧ (∀ a s, tgt ≠ .inputSurf a s) ∧
    (∀ i, wr.touches i → DramCovered info surfRes fp t m true tgt (2 * i) (2 * i + 2))

private theorem loadPortWf_of_range
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {m : MicroOp}
    {c h w lo hi : Nat} {tgt : MemTarget} {offAt : Nat → Nat → Nat → Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOff : ∀ ch < c, ∀ y < h, ∀ x < w, offAt ch y x % 2 = 0 ∧ lo ≤ offAt ch y x ∧ offAt ch y x + 1 < hi)
    (hNoOut : ∀ a s, tgt ≠ .outputSurf a s)
    (hL2 : tgt = .l2 → L2Covered fp m false lo hi)
    (hDram : tgt ≠ .l2 → DramCovered info surfRes fp t m false tgt lo hi) :
    LoadPortWf info surfRes fp t m c h w tgt offAt := by
  refine ⟨hc, hh, hw, fun ch hch y hy x hx => ?_, hNoOut⟩
  obtain ⟨hev, hlo, hhi⟩ := hOff ch hch y hy x hx
  exact ⟨hev, fun hl2 => l2Covered_sub (hL2 hl2) hlo hhi,
    fun hne => dramCovered_sub (hDram hne) hlo hhi⟩

private theorem touches_l2Covered_of_range {fp : VerifiedTaskFootprint} {m : MicroOp} {lo hi : Nat}
    (hev : hi % 2 = 0) (hc : L2Covered fp m true lo hi) :
    ∀ i, (lo ≤ 2 * i ∧ 2 * i < hi) → L2Covered fp m true (2 * i) (2 * i + 2) :=
  fun _ h => l2Covered_sub hc h.1 (two_mul_add_two_le_of_lt_even hev h.2)

private theorem touches_dramCovered_of_range {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {m : MicroOp} {tgt : MemTarget} {lo hi : Nat}
    (hev : hi % 2 = 0) (hc : DramCovered info surfRes fp t m true tgt lo hi) :
    ∀ i, (lo ≤ 2 * i ∧ 2 * i < hi) → DramCovered info surfRes fp t m true tgt (2 * i) (2 * i + 2) :=
  fun _ h => dramCovered_sub hc h.1 (two_mul_add_two_le_of_lt_even hev h.2)

theorem exec_load1_eq (t c h w : Nat) (tgt : MemTarget)
    (stage? : Option L2Range) (offAt : Nat → Nat → Nat → Nat) (s : MicroProgState) :
    (match s.prog.readBuf tgt with
     | .error _ => Except.error microOpErr
     | .ok srcBuf =>
       let read ch y x := if ch < c ∧ y < h ∧ x < w then srcBuf.getD (offAt ch y x / 2) none else none
       if !allCoords c h w (fun ch y x => (read ch y x).isSome) then .error microOpErr
       else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 stage?.toList }, src1Buf := fun k => if k == t then some read else s.src1Buf k }) =
    execAction (.load t (some ⟨c, h, w, tgt, offAt⟩) none stage?) s := by
  simp only [execAction, readLoadPair, readOptLoad, readLoad, setOptBuf]
  cases s.prog.readBuf tgt with
  | error _ => rfl
  | ok srcBuf => dsimp only; cases (!allCoords c h w fun ch y x => (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (offAt ch y x / 2) none else none).isSome) <;> rfl

theorem exec_load2_eq (t c h w : Nat) (tgt : MemTarget)
    (stage? : Option L2Range) (offAt : Nat → Nat → Nat → Nat) (s : MicroProgState) :
    (match s.prog.readBuf tgt with
     | .error _ => Except.error microOpErr
     | .ok srcBuf =>
       let read ch y x := if ch < c ∧ y < h ∧ x < w then srcBuf.getD (offAt ch y x / 2) none else none
       if !allCoords c h w (fun ch y x => (read ch y x).isSome) then .error microOpErr
       else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 stage?.toList }, src2Buf := fun k => if k == t then some read else s.src2Buf k }) =
    execAction (.load t none (some ⟨c, h, w, tgt, offAt⟩) stage?) s := by
  simp only [execAction, readLoadPair, readOptLoad, readLoad, setOptBuf]
  cases s.prog.readBuf tgt with
  | error _ => rfl
  | ok srcBuf => dsimp only; cases (!allCoords c h w fun ch y x => (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (offAt ch y x / 2) none else none).isSome) <;> rfl

private theorem action_s1_memPort
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t c h w : Nat} {src : MemRegion} {srcStage? : Option L2Range}
    {step : MicroProgState → Except String MicroProgState}
    (hStep : ∀ s, step s = execAction (.load t (some ⟨c, h, w, src.target, fun a b d => src.port.offset a b d⟩) none srcStage?) s)
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hsSrc : mfPortStridesOk src.port c h w)
    (hSrcNoOut : ∀ a s, src.target ≠ .outputSurf a s)
    (hF1 : src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent c h w))
    (hF2 : src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent c h w))
    (hF3 : ∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) :
    ∃ act : MicroAction,
      (∀ s, step s = execAction act s) ∧
      ActionWf info surfRes fp (.s1 t) act :=
  ⟨.load t (some ⟨c, h, w, src.target, fun a b d => src.port.offset a b d⟩) none srcStage?,
    hStep, rfl, (fun _ hc' => by cases hc'),
    loadPortWf_of_range hc hh hw (fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc a b d, mf_port_offset_in_extent hsSrc ha hb hd⟩) hSrcNoOut hF1 hF2,
    trivial, hF3⟩

private theorem action_c_dispatch
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {tgt : MemTarget} {dstStage? : Option L2Range}
    {wr : SurfaceWriter} {need2 : Bool}
    {mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
             (Nat → Nat → Nat → Option UInt16)}
    {step : MicroProgState → Except String MicroProgState}
    (hWrWf : WriterWf wr)
    (hL2 : tgt = .l2 → ∀ i, wr.touches i → L2Covered fp (.c t) true (2 * i) (2 * i + 2))
    (hDma : ∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
    (hL2Step : tgt = .l2 → ∀ s, step s = execAction (.computeL2 t wr need2 mkOut) s)
    (hDmaStep : tgt ≠ .l2 → ∀ s, step s = execAction (.computeDma t dstStage? need2 mkOut) s) :
    ∃ act : MicroAction,
      (∀ s, step s = execAction act s) ∧
      ActionWf info surfRes fp (.c t) act := by
  by_cases hDt : tgt = .l2
  · exact ⟨.computeL2 t wr need2 mkOut, hL2Step hDt, rfl, rfl, hWrWf, hL2 hDt⟩
  · exact ⟨.computeDma t dstStage? need2 mkOut, hDmaStep hDt, rfl, rfl, hDma⟩

private theorem action_r_dispatch
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {tgt : MemTarget} {wr : SurfaceWriter}
    {step : MicroProgState → Except String MicroProgState}
    (hWrWf : WriterWf wr) (hNoIn : ∀ a s, tgt ≠ .inputSurf a s)
    (hDram : tgt ≠ .l2 → ∀ i, wr.touches i → DramCovered info surfRes fp t (.r t) true tgt (2 * i) (2 * i + 2))
    (hL2Step : tgt = .l2 → ∀ s, step s = .ok s)
    (hDmaStep : tgt ≠ .l2 → ∀ s, step s = execAction (.drainDma t tgt wr) s) :
    ∃ act : MicroAction,
      (∀ s, step s = execAction act s) ∧
      ActionWf info surfRes fp (.r t) act := by
  by_cases hDt : tgt = .l2
  · exact ⟨.noop, hL2Step hDt, trivial⟩
  · exact ⟨.drainDma t tgt wr, hDmaStep hDt, rfl, rfl, hWrWf, hDt, hNoIn, hDram hDt⟩

private theorem writeProgTarget_eq_writeBuf (p : ProgState) (tgt : MemTarget) (port : MemPort)
    (c h w : Nat) (v : Nat → Nat → Nat → Option UInt16) :
    writeProgTarget p tgt (memPortWriter port c h w) v = p.writeBuf tgt port c h w v := by
  cases tgt <;> rfl

private theorem action_r_memPort
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t c h w : Nat} {dst : MemRegion}
    {step : MicroProgState → Except String MicroProgState}
    (hStep : ∀ s, step s =
      match dst.target with
      | .l2 => .ok s
      | tgt =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeBuf tgt dst.port c h w outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' })
    (hsDst : mfPortStridesOk dst.port c h w) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hNoIn : ∀ a s, dst.target ≠ .inputSurf a s)
    (hDram : dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)) :
    ∃ act : MicroAction,
      (∀ s, step s = execAction act s) ∧
      ActionWf info surfRes fp (.r t) act :=
  action_r_dispatch (tgt := dst.target) (wr := memPortWriter dst.port c h w)
    (memPortWriter_wf hsDst hc hh hw) hNoIn
    (fun hNe => touches_dramCovered_of_range (mf_port_base_ext_even hsDst) (hDram hNe))
    (fun hDt s => by rw [hStep s, hDt])
    (fun hNe s => by
      rw [hStep s]; simp only [execAction]
      cases hDt : dst.target with
      | l2 => exact absurd hDt hNe
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        cases s.resBuf t with
        | none => rfl
        | some v =>
          rw [← hDt]; dsimp only
          rw [writeProgTarget_eq_writeBuf s.prog dst.target dst.port c h w v])

private theorem action_c_need1
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {tgt : MemTarget} {dstStage? : Option L2Range} {wr : SurfaceWriter}
    {mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)}
    {step : MicroProgState → Except String MicroProgState}
    (hStep : ∀ s, step s = match s.src1Buf t with
      | none => .error microOpErr
      | some r1 => let outVal := mkOut r1; match tgt with
        | .l2 => .ok { s with prog := { s.prog with l2 := wr.apply s.prog.l2 outVal } }
        | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun k => if k == t then some outVal else s.resBuf k })
    (hWrWf : WriterWf wr) (hL2 : tgt = .l2 → ∀ i, wr.touches i → L2Covered fp (.c t) true (2 * i) (2 * i + 2))
    (hDma : ∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi) :
    ∃ act : MicroAction, (∀ s, step s = execAction act s) ∧ ActionWf info surfRes fp (.c t) act :=
  action_c_dispatch (need2 := false) (mkOut := fun r1 _ => mkOut r1) hWrWf hL2 hDma
    (fun hDt s => by rw [hStep s, hDt]; unfold execAction fetchSrcs; dsimp only; cases s.src1Buf t <;> rfl)
    (fun hNe s => by rw [hStep s]; unfold execAction fetchSrcs; dsimp only; cases s.src1Buf t with | none => rfl | some _ => cases hDt : tgt <;> first | exact absurd hDt hNe | rfl)

private theorem action_c_need2
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {tgt : MemTarget} {dstStage? : Option L2Range} {wr : SurfaceWriter}
    {mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)}
    {step : MicroProgState → Except String MicroProgState}
    (hStep : ∀ s, step s = match s.src1Buf t, s.src2Buf t with
      | some r1, some r2 => let outVal := mkOut r1 r2; match tgt with
        | .l2 => .ok { s with prog := { s.prog with l2 := wr.apply s.prog.l2 outVal } }
        | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun k => if k == t then some outVal else s.resBuf k }
      | _, _ => .error microOpErr)
    (hWrWf : WriterWf wr) (hL2 : tgt = .l2 → ∀ i, wr.touches i → L2Covered fp (.c t) true (2 * i) (2 * i + 2))
    (hDma : ∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi) :
    ∃ act : MicroAction, (∀ s, step s = execAction act s) ∧ ActionWf info surfRes fp (.c t) act :=
  action_c_dispatch (need2 := true) (mkOut := mkOut) hWrWf hL2 hDma
    (fun hDt s => by rw [hStep s, hDt]; unfold execAction fetchSrcs; dsimp only; cases s.src1Buf t <;> cases s.src2Buf t <;> rfl)
    (fun hNe s => by rw [hStep s]; unfold execAction fetchSrcs; dsimp only; cases s.src1Buf t <;> cases s.src2Buf t <;> first | rfl | (cases hDt : tgt <;> first | exact absurd hDt hNe | rfl))

private theorem action_r_custom
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fp : VerifiedTaskFootprint} {t : Nat} {tgt : MemTarget} {wr : SurfaceWriter}
    {writeProg : ProgState → (Nat → Nat → Nat → Option UInt16) → Except String ProgState}
    {step : MicroProgState → Except String MicroProgState}
    (hStep : ∀ s, step s = match tgt with
      | .l2 => .ok s
      | _ => match s.resBuf t with | none => .error microOpErr | some v => match writeProg s.prog v with | .error _ => .error microOpErr | .ok prog' => .ok { s with prog := prog' })
    (hEqW : ∀ p v, writeProgTarget p tgt wr v = writeProg p v)
    (hWrWf : WriterWf wr) (hNoIn : ∀ a s, tgt ≠ .inputSurf a s)
    (hDram : tgt ≠ .l2 → ∀ i, wr.touches i → DramCovered info surfRes fp t (.r t) true tgt (2 * i) (2 * i + 2)) :
    ∃ act : MicroAction, (∀ s, step s = execAction act s) ∧ ActionWf info surfRes fp (.r t) act :=
  action_r_dispatch (tgt := tgt) (wr := wr) hWrWf hNoIn hDram (fun hDt s => by rw [hStep s, hDt])
    (fun hNe s => by
      rw [hStep s]; unfold execAction; dsimp only
      cases hDt : tgt with
      | l2 => exact absurd hDt hNe
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        cases s.resBuf t with | none => rfl | some v => have hW := hEqW s.prog v; rw [hDt] at hW; dsimp only; rw [hW])

private theorem action_of_singleSrcStep
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {ops : Array DecodedTaskOp} {fp : VerifiedTaskFootprint} {m : MicroOp}
    {cin hin win cout hout wout : Nat} {src dst : MemRegion} {srcStage? dstStage? : Option L2Range}
    {mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)}
    (hEq : ∀ s, machineMicroStep ops m s = singleSrcStep cin hin win cout hout wout src dst srcStage? dstStage? mkOut m s)
    (hcin0 : 0 < cin) (hhin0 : 0 < hin) (hwin0 : 0 < win)
    (hcout0 : 0 < cout) (hhout0 : 0 < hout) (hwout0 : 0 < wout)
    (hsSrc : mfPortStridesOk src.port cin hin win)
    (hsDst : mfPortStridesOk dst.port cout hout wout)
    (hSrcNoOut : ∀ a s, src.target ≠ .outputSurf a s)
    (hDstNoIn : ∀ a s, dst.target ≠ .inputSurf a s)
    (hF1 : src.target = .l2 → L2Covered fp (.s1 m.task) false src.port.base (src.port.base + src.port.extent cin hin win))
    (hF2 : src.target ≠ .l2 → DramCovered info surfRes fp m.task (.s1 m.task) false src.target src.port.base (src.port.base + src.port.extent cin hin win))
    (hF3 : ∀ r, srcStage? = some r → L2Covered fp (.s1 m.task) true r.lo r.hi)
    (hF4 : dst.target = .l2 → L2Covered fp (.c m.task) true dst.port.base (dst.port.base + dst.port.extent cout hout wout))
    (hF5 : dst.target ≠ .l2 → DramCovered info surfRes fp m.task (.r m.task) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout))
    (hF6 : ∀ r, dstStage? = some r → L2Covered fp (.c m.task) true r.lo r.hi) :
    ∃ act : MicroAction, (∀ s, machineMicroStep ops m s = execAction act s) ∧ ActionWf info surfRes fp m act := by
  cases m with
  | s1 t => exact action_s1_memPort (fun s => (hEq s).trans (exec_load1_eq ..)) hcin0 hhin0 hwin0 hsSrc hSrcNoOut hF1 hF2 hF3
  | s2 t => exact ⟨.noop, hEq, trivial⟩
  | c t =>
    exact action_c_need1 (wr := memPortWriter dst.port cout hout wout) (dstStage? := dstStage?) (mkOut := mkOut)
      hEq (memPortWriter_wf hsDst hcout0 hhout0 hwout0)
      (fun hDt => touches_l2Covered_of_range (mf_port_base_ext_even hsDst) (hF4 hDt)) hF6
  | r t =>
    exact action_r_memPort (t := t) (c := cout) (h := hout) (w := wout) (dst := dst)
      hEq hsDst hcout0 hhout0 hwout0 hDstNoIn hF5

theorem action_of_microStep
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    (hSz : ops.size = fps.size)
    (hWf : ∀ i (hi : i < ops.size), DecodedTaskOpWf ops[i])
    (hFp : ∀ i (hi : i < ops.size), TaskOpWithinFootprint info surfRes i ops[i] (fps[i]'(hSz ▸ hi)))
    (m : MicroOp) (hm : m.task < ops.size) :
    ∃ act : MicroAction,
      (∀ s, machineMicroStep ops m s = execAction act s) ∧
      ActionWf info surfRes fps[m.task]! m act := by
  have hAt : ops[m.task]? = some ops[m.task] := by simp only [Array.getElem?_eq_getElem, hm]
  have hW := hWf m.task hm
  have hF := hFp m.task hm
  have hFpEq : fps[m.task]! = fps[m.task]'(hSz ▸ hm) := getElem!_pos fps m.task (hSz ▸ hm)
  rw [hFpEq]
  cases hSi : asSingleSrcOp? ops[m.task] with
  | some si =>
    obtain ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hsSrc, hsDst, hSrcNoOut, hDstNoIn⟩ := asSingleSrcOp_wf hSi hW
    obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := asSingleSrcOp_footprint hSi hF
    exact action_of_singleSrcStep (machineMicroStep_eq_singleSrcStep_of_asSingleSrcOp hAt hSi)
      hcin0 hhin0 hwin0 hcout0 hhout0 hwout0 hsSrc hsDst hSrcNoOut hDstNoIn hF1 hF2 hF3 hF4 hF5 hF6
  | none =>
  cases hOp : ops[m.task] with
  | oneSrc _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | neChannelReduce _ _ _ _ _ _ _ _ => rw [hOp] at hSi; cases hSi
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
      _, _, _, _, _, _, hS1NoOut, hS2NoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9⟩
    unfold machineMicroStep; rw [hAt]; dsimp only
    cases m with
    | s1 t =>
      exact ⟨.load t (some ⟨c, h, w, src1.target,
          fun a b d => src1.port.offset (bcastIdx c1 a) (bcastIdx h1 b) (bcastIdx w1 d)⟩) none src1Stage?,
        fun s => exec_load1_eq ..,
        rfl, (fun _ hc' => by cases hc'), loadPortWf_of_range hc0 hh0 hw0 (fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc1 _ _ _,
          mf_port_offset_in_extent hsSrc1 (bcastIdx_lt hc0 hc1 ha) (bcastIdx_lt hh0 hh1 hb) (bcastIdx_lt hw0 hw1 hd)⟩)
          hS1NoOut hF1 hF2, trivial, hF3⟩
    | s2 t =>
      exact ⟨.load t none (some ⟨c, h, w, src2.target,
          fun a b d => src2.port.offset (bcastIdx c2 a) (bcastIdx h2 b) (bcastIdx w2 d)⟩) src2Stage?,
        fun s => exec_load2_eq ..,
        rfl, (fun _ hc' => by cases hc'), trivial, loadPortWf_of_range hc0 hh0 hw0 (fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc2 _ _ _,
          mf_port_offset_in_extent hsSrc2 (bcastIdx_lt hc0 hc2 ha) (bcastIdx_lt hh0 hh2 hb) (bcastIdx_lt hw0 hw2 hd)⟩)
          hS2NoOut hF4 hF5, hF6⟩
    | c t =>
      exact action_c_need2 (wr := memPortWriter dst.port c h w) (dstStage? := dstStage?)
        (mkOut := fun r1 r2 ch y x =>
          if ch < c ∧ y < h ∧ x < w then (r1 ch y x).bind fun a => (r2 ch y x).map fun b => peF16Binary bop a b else none)
        (fun _ => rfl) (memPortWriter_wf hsDst hc0 hh0 hw0)
        (fun hDt => touches_l2Covered_of_range (mf_port_base_ext_even hsDst) (hF7 hDt)) hF9
    | r t =>
      exact action_r_memPort (t := t) (c := c) (h := h) (w := w) (dst := dst)
        (fun _ => rfl) hsDst hc0 hh0 hw0 hDstNoIn hF8
  | peReduce sN sC sH sD w kind src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hsN0, hsC0, hsH0, hsD0, hw0, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    unfold machineMicroStep; rw [hAt]; dsimp only
    cases m with
    | s1 t =>
      exact ⟨.load t (some ⟨sN * sC, sH * sD, w, src.target,
          fun nc hd x => src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x⟩) none srcStage?,
        fun s => exec_load1_eq ..,
        rfl, (fun _ hc' => by cases hc'), loadPortWf_of_range (Nat.mul_pos hsN0 hsC0) (Nat.mul_pos hsH0 hsD0) hw0 (fun nc hnc hd hhd x hx =>
          ⟨peRedSrc_offset_even hsSrc _ _ _ _ _,
           peRedSrc_offset_in_extent hsSrc
             (Nat.div_lt_of_lt_mul (Nat.mul_comm sN sC ▸ hnc)) (Nat.mod_lt nc hsC0)
             (Nat.div_lt_of_lt_mul (Nat.mul_comm sH sD ▸ hhd)) (Nat.mod_lt hd hsD0) hx⟩)
          hSrcNoOut hF1 hF2, trivial, hF3⟩
    | s2 t => exact ⟨.noop, fun _ => rfl, trivial⟩
    | c t =>
      exact action_c_need1 (wr := peRedDstWriter dst sN sC) (dstStage? := dstStage?)
        (mkOut := fun readOpt n c _ =>
          if n < sN ∧ c < sC then
            let readIn (h d x : Nat) : UInt16 := (readOpt (n * sC + c) (h * sD + d) x).getD 0x0000
            some (evalPeReduceCell sH sD w kind readIn)
          else none)
        (fun _ => rfl) (peRedDstWriter_wf hsDst hsN0 hsC0)
        (fun hDt => touches_l2Covered_of_range (peRedDst_base_ext_even hsDst) (hF4 hDt)) hF6
    | r t =>
      exact action_r_custom (tgt := dst.target) (wr := peRedDstWriter dst sN sC)
        (writeProg := fun p v => p.writePeRedBuf dst sN sC (fun n c => v n c 0))
        (fun _ => rfl)
        (fun p v => by unfold writeProgTarget ProgState.writePeRedBuf peRedDstWriter; cases dst.target <;> rfl)
        (peRedDstWriter_wf hsDst hsN0 hsC0) hDstNoIn
        (fun hNe => touches_dramCovered_of_range (peRedDst_base_ext_even hsDst) (hF5 hNe))
  | neView batchN c h w transposeCW src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    let outC := (if transposeCW then (w, c) else (c, w)).1
    let outW := (if transposeCW then (w, c) else (c, w)).2
    have hOutC0 : 0 < outC := by
      dsimp only [outC]; rcases hW with ⟨_, hc0, _, hw0, _⟩; cases transposeCW <;> assumption
    have hOutW0 : 0 < outW := by
      dsimp only [outW]; rcases hW with ⟨_, hc0, _, hw0, _⟩; cases transposeCW <;> assumption
    rcases hW with ⟨hb0, hc0, hh0, hw0, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    unfold machineMicroStep; rw [hAt]; dsimp only
    cases m with
    | s1 t =>
      exact ⟨.load t (some ⟨batchN * c, h, w, src.target,
          fun nc y x => src.offset (nc / c) (nc % c) y x⟩) none srcStage?,
        fun s => exec_load1_eq ..,
        rfl, (fun _ hc' => by cases hc'), loadPortWf_of_range (Nat.mul_pos hb0 hc0) hh0 hw0 (fun nc hnc y hy x hx =>
          ⟨neViewSrc_offset_even hsSrc _ _ _ _,
           neViewSrc_offset_in_extent hsSrc
             (Nat.div_lt_of_lt_mul (Nat.mul_comm batchN c ▸ hnc)) (Nat.mod_lt nc hc0) hy hx⟩)
          hSrcNoOut hF1 hF2, trivial, hF3⟩
    | s2 t => exact ⟨.noop, fun _ => rfl, trivial⟩
    | c t =>
      let outValOf (readOpt : Nat → Nat → Nat → Option UInt16) (ni oc y ox : Nat) : Option UInt16 :=
        if ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW then
          let (ic, ix) := if transposeCW then (ox, oc) else (oc, ox)
          (readOpt (ni * c + ic) y ix).map neNorm
        else none
      exact action_c_dispatch (wr := neViewDstWriter dst batchN outC h outW) (dstStage? := dstStage?) (need2 := false)
        (mkOut := fun readOpt _ nc y ox => outValOf readOpt (nc / outC) (nc % outC) y ox)
        (neViewDstWriter_wf hsDst hOutC0 hh0 hOutW0)
        (fun hDt => touches_l2Covered_of_range (neViewDst_base_ext_even hsDst) (hF4 hDt)) hF6
        (fun hDt s => by
          unfold execAction fetchSrcs; dsimp only [neViewDstWriter]
          cases s.src1Buf t with
          | none => rfl
          | some readOpt =>
            rw [hDt]; dsimp only; congr 1; congr 1; congr 1
            apply writeNeViewDstRegion_val_congr
            intro ni _ oc hoc y _ ox _
            have hd : (ni * outC + oc) / outC = ni := by
              rw [Nat.mul_comm ni outC, Nat.mul_add_div hOutC0, Nat.div_eq_of_lt hoc, Nat.add_zero]
            have hm' : (ni * outC + oc) % outC = oc := by
              rw [Nat.mul_comm ni outC, Nat.mul_add_mod, Nat.mod_eq_of_lt hoc]
            dsimp only [outValOf, outC] at hd hm' ⊢; rw [hd, hm'])
        (fun hNe s => by
          unfold execAction fetchSrcs; dsimp only
          cases s.src1Buf t with | none => rfl | some _ => cases hDt : dst.target <;> first | exact absurd hDt hNe | rfl)
    | r t =>
      exact action_r_custom (tgt := dst.target) (wr := neViewDstWriter dst batchN outC h outW)
        (writeProg := fun p v => p.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => v (ni * outC + oc) y ox))
        (fun _ => rfl)
        (fun p v => by unfold writeProgTarget ProgState.writeNeViewBuf neViewDstWriter; cases dst.target <;> rfl)
        (neViewDstWriter_wf hsDst hOutC0 hh0 hOutW0) hDstNoIn
        (fun hNe => touches_dramCovered_of_range (neViewDst_base_ext_even hsDst) (hF5 hNe))
  | neMatmul b mm k n scaleBits kern src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hb0, hm0, hk0, hn0, hsKern, hsSrc, hsDst, _, _, _, _, hKernNoOut, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hFK, hFS1, hFS2, hFS3, hFD1, hFD2, hFD3⟩
    unfold machineMicroStep; rw [hAt]; dsimp only
    cases m with
    | s1 t =>
      refine ⟨.load t (some ⟨b, k, n, src.target, fun bi ki ni => src.offset bi ki ni⟩)
        (some ⟨b, mm, k, kern.target, fun bi mi ki => kern.offset bi mi ki⟩) srcStage?, ?_, ?_⟩
      · intro s
        simp only [execAction, readLoadPair, readOptLoad, readLoad, setOptBuf]
        cases s.prog.readBuf kern.target with
        | error _ => rfl
        | ok kernBuf =>
          dsimp only
          cases (!allCoords b mm k fun bi mi ki =>
              (if bi < b ∧ mi < mm ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).isSome) with
          | true => rfl
          | false =>
            cases s.prog.readBuf src.target with
            | error _ => rfl
            | ok srcBuf =>
              dsimp only
              cases (!allCoords b k n fun bi ki ni =>
                (if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none).isSome) <;> rfl
      · refine ⟨rfl, (fun _ hc' => by cases hc'),
          loadPortWf_of_range hb0 hk0 hn0
            (fun bi hbi ki hki ni hni => ⟨neMatmulSrc_offset_even hsSrc bi ki ni, neMatmulSrc_offset_in_extent hsSrc hbi hki hni⟩)
            hSrcNoOut hFS1 hFS2,
          ⟨hb0, hm0, hk0, fun bi hbi mi hmi ki hki =>
            ⟨neMatmulKern_offset_even hsKern bi mi ki,
             fun hL2 => absurd hL2 hsKern.2.1,
             fun _ => hFK bi hbi mi hmi ki hki⟩, hKernNoOut⟩,
          hFS3⟩
    | s2 t => exact ⟨.noop, fun _ => rfl, trivial⟩
    | c t =>
      exact action_c_need2 (wr := neMatmulDstWriter dst b mm n) (dstStage? := dstStage?)
        (mkOut := fun readBOpt readAOpt bi mi ni =>
          if bi < b ∧ mi < mm ∧ ni < n then
            some (evalNeMatmulCell k scaleBits
              (fun ki => (readAOpt bi mi ki).getD 0x0000)
              (fun ki => (readBOpt bi ki ni).getD 0x0000))
          else none)
        (fun _ => rfl) (neMatmulDstWriter_wf hsDst hb0 hm0 hn0)
        (fun hDt i hT => by
          obtain ⟨hlo, hhi⟩ := neMatmulDst_touches_in_extent hsDst hT
          exact l2Covered_sub (hFD1 hDt) hlo hhi)
        hFD3
    | r t =>
      exact action_r_custom (tgt := dst.target) (wr := neMatmulDstWriter dst b mm n)
        (writeProg := fun p v => p.writeNeMatmulBuf dst b mm n v)
        (fun _ => rfl)
        (fun p v => by unfold writeProgTarget ProgState.writeNeMatmulBuf neMatmulDstWriter; cases dst.target <;> rfl)
        (neMatmulDstWriter_wf hsDst hb0 hm0 hn0) hDstNoIn hFD2


end Vane.Proofs
