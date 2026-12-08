module

public import Vane.Proofs.MachineFootprint.Common
import Vane.Proofs.ProofHelpers

public section

/-!
# Sequential Machine-to-MicroOp Refinement

Proves `evalMicroTrace_seqTrace_eq_runProgram`: `Machine.runProgram` factors into
static `decodeProgramOps` followed by evaluating `seqTrace tasks.size` under `machineMicroStep`.
-/

namespace Vane.Proofs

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
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Goal-Directed Step/Decode Peeling & Micro-Op Execution Helpers
-- ============================================================================

private theorem step_dec_bind {α β γ : Type} {P : β → Prop} {a : γ}
    {m : Except String α} {kS : α → Except String γ} {kD : α → Except String β}
    (hCont : ∀ x, m = .ok x → kS x = .ok a → ∃ op, kD x = .ok op ∧ P op) :
    (m >>= kS) = .ok a → ∃ op, (m >>= kD) = .ok op ∧ P op := fun hStep => by
  obtain ⟨x, hx, hS⟩ := ex_bind_mf hStep
  obtain ⟨op, hD, hP⟩ := hCont x hx hS
  exact ⟨op, by rw [hx]; exact hD, hP⟩

private theorem step_dec_bind_ {α β γ : Type} {P : β → Prop} {a : γ}
    {m : Except String α} {kS : α → Except String γ} {kD : α → Except String β}
    (hCont : ∀ x, kS x = .ok a → ∃ op, kD x = .ok op ∧ P op) :
    (m >>= kS) = .ok a → ∃ op, (m >>= kD) = .ok op ∧ P op :=
  step_dec_bind fun x _ => hCont x

private theorem step_dec_ite_fail {β γ : Type} {P : β → Prop} {a : γ}
    {c : Bool} {e : Except String Unit} (he : ∀ u, e ≠ .ok u)
    {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : c = false → kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (if c = true then e >>= kS else kS ()) = .ok a →
    ∃ op, (if c = true then e >>= kD else kD ()) = .ok op ∧ P op := fun hStep => by
  cases hc : c with
  | true => simp only [hc, ↓reduceIte] at hStep; exact (ex_bind_mf hStep).elim fun u hu => absurd hu.1 (he u)
  | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at hStep ⊢; exact hCont hc hStep

private theorem step_dec_ite_err {β γ : Type} {P : β → Prop} {a : γ}
    {c : Bool} {msg : String} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : c = false → kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (if c = true then Except.error msg >>= kS else kS ()) = .ok a →
    ∃ op, (if c = true then Except.error msg >>= kD else kD ()) = .ok op ∧ P op :=
  step_dec_ite_fail (fun _ h => by cases h) hCont

private theorem step_dec_ite_unsup {β γ : Type} {P : β → Prop} {a : γ}
    {c : Bool} {msg : String} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : c = false → kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (if c = true then unsupported msg >>= kS else kS ()) = .ok a →
    ∃ op, (if c = true then unsupported msg >>= kD else kD ()) = .ok op ∧ P op :=
  step_dec_ite_fail (fun _ h => by cases h) hCont

private theorem step_dec_ite_branch {β γ : Type} {P : β → Prop} {a : γ}
    {c : Prop} [Decidable c] {tS eS : Except String γ} {tD eD : Except String β}
    (hT : c → tS = .ok a → ∃ op, tD = .ok op ∧ P op)
    (hE : ¬c → eS = .ok a → ∃ op, eD = .ok op ∧ P op) :
    (if c then tS else eS) = .ok a → ∃ op, (if c then tD else eD) = .ok op ∧ P op := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]; exact hT hc; exact hE hc

private theorem step_dec_ite2_err {β γ : Type} {P : β → Prop} {a : γ}
    {c1 c2 : Bool} {msg : String} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (have jp := kS; if c1 = true then if c2 = true then (Except.error msg >>= fun r => jp r) else jp () else jp ()) = .ok a →
    ∃ op, (have jp := kD; if c1 = true then if c2 = true then (Except.error msg >>= fun r => jp r) else jp () else jp ()) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases c1 with | false => exact hCont hStep | true => exact step_dec_ite_err (fun _ => hCont) hStep

private theorem step_dec_find_fail {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {p : DecodedWrite → Bool} {err : DecodedWrite → Except String Unit}
    (hErr : ∀ w u, err w ≠ .ok u)
    {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (have jp := kS; match ws.find? p with | some w => (err w >>= fun r => jp r) | _ => jp ()) = .ok a →
    ∃ op, (have jp := kD; match ws.find? p with | some w => (err w >>= fun r => jp r) | _ => jp ()) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases h : ws.find? p with
  | none => simp only [h] at hStep ⊢; exact hCont hStep
  | some w => simp only [h] at hStep; exact (ex_bind_mf hStep).elim fun u hu => absurd hu.1 (hErr w u)

private theorem step_dec_src2Cfg {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (have jp := kS; match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then (unsupported "enabled second source port" >>= fun r => jp r) else jp () | _ => jp ()) = .ok a →
    ∃ op, (have jp := kD; match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then (unsupported "enabled second source port" >>= fun r => jp r) else jp () | _ => jp ()) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases h : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
  | none => simp only [h] at hStep ⊢; exact hCont hStep
  | some _ => simp only [h] at hStep ⊢; exact step_dec_ite_unsup (fun _ => hCont) hStep

private theorem step_dec_peOp_twoSrc {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {kS : BinaryOp → Except String γ} {kD : BinaryOp → Except String β}
    (hCont : ∀ op, kS op = .ok a → ∃ r, kD op = .ok r ∧ P r) :
    (have jp := kS; match ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
        | none => (Except.error "two-source PE task without a peOp register" >>= fun r => jp r)
        | some w => match BinaryOp.ofWord? w.value with
          | some op => (pure op >>= fun r => jp r)
          | none => (unsupported s!"two-source peOp {toHex w.value.toNat}" >>= fun r => jp r)) = .ok a →
    ∃ r, (have jp := kD; match ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
        | none => (Except.error "two-source PE task without a peOp register" >>= fun r => jp r)
        | some w => match BinaryOp.ofWord? w.value with
          | some op => (pure op >>= fun r => jp r)
          | none => (unsupported s!"two-source peOp {toHex w.value.toNat}" >>= fun r => jp r)) = .ok r ∧ P r := by
  intro hStep; dsimp only at hStep ⊢
  cases hpo : ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
  | none => simp only [hpo] at hStep; exact (ex_bind_mf hStep).elim fun _ hu => by cases hu.1
  | some w =>
    simp only [hpo] at hStep ⊢
    cases hbo : BinaryOp.ofWord? w.value with
    | none => simp only [hbo] at hStep; exact (ex_bind_mf hStep).elim fun _ hu => by cases hu.1
    | some op => simp only [hbo] at hStep ⊢; exact hCont op hStep

private theorem step_dec_dwGroups {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {cin cout ocg kh kw sx sy : Nat}
    {kS : Bool → Except String γ} {kD : Bool → Except String β}
    (hCont : ∀ isDw, (isDw = true → cin = cout) → kS isDw = .ok a → ∃ op, kD isDw = .ok op ∧ P op) :
    (do
      let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
        | none => pure false
        | some wDw =>
          if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then unsupported "NE conv dwGroups perGroupIn != 1"
          if cin != cout || cin <= 1 then .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
          if ocg != 0 then .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
          if kh == 1 && kw == 1 && sx == 1 && sy == 1 then .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
          pure true
      kS isDw) = .ok a →
    ∃ op, (do
      let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
        | none => pure false
        | some wDw =>
          if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then unsupported "NE conv dwGroups perGroupIn != 1"
          if cin != cout || cin <= 1 then .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
          if ocg != 0 then .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
          if kh == 1 && kw == 1 && sx == 1 && sy == 1 then .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
          pure true
      kD isDw) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases h : ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
  | none => simp only [h] at hStep ⊢; exact hCont false (fun hc => by cases hc) hStep
  | some wDw =>
    simp only [h] at hStep ⊢; revert hStep
    refine step_dec_bind_ fun _ => step_dec_ite_unsup fun _ => step_dec_ite_err fun hCC =>
      step_dec_ite_err fun _ => step_dec_ite_err fun _ =>
        hCont true (fun _ => by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hCC; exact hCC.1)

private theorem step_dec_peRed_dstStage {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {tgt : MemTarget}
    {kS : Option L2Range → Except String γ} {kD : Option L2Range → Except String β}
    (hCont : ∀ dstStage?, (tgt = .l2 → dstStage? = none) →
        (∀ r : L2Range, dstStage? = some r → r.lo < r.hi) →
        kS dstStage? = .ok a → ∃ op, kD dstStage? = .ok op ∧ P op) :
    (have jp := kS; match tgt with
        | .l2 => (pure none >>= fun r => jp r)
        | _ => (reg ws regResBase "result port L2 staging base" >>= fun lo => (some <$> checkStageRange lo.toNat 2048 "result port") >>= fun r => jp r)) = .ok a →
    ∃ op, (have jp := kD; match tgt with
        | .l2 => (pure none >>= fun r => jp r)
        | _ => (reg ws regResBase "result port L2 staging base" >>= fun lo => (some <$> checkStageRange lo.toNat 2048 "result port") >>= fun r => jp r)) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases tgt with
  | l2 => exact hCont none (fun _ => rfl) (fun _ hc => by cases hc) hStep
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    revert hStep
    refine step_dec_bind_ fun _ => step_dec_bind fun _ hMap => ?_
    obtain ⟨r0, hChk, rfl⟩ := ex_map_ok hMap
    exact hCont (some r0) (fun hc => by cases hc) (fun _ hr => by cases hr; exact checkStageRange_props hChk)

private theorem allCoords_guarded_false {c h w : Nat} {f : Nat → Nat → Nat → Option UInt16}
    (hAll : (!allCoords c h w (fun ch y x => (f ch y x).isSome)) = false) :
    (!allCoords c h w (fun ch y x => (if ch < c ∧ y < h ∧ x < w then f ch y x else none).isSome)) = false := by
  rw [allCoords_congr c h w (f2 := fun ch y x => (f ch y x).isSome)
    (fun ch hch y hy x hx => by simp only [hch, hy, hx, and_self, ↓reduceIte])]
  exact hAll

theorem stage_disj_of_checkIntraTaskL2
    {l1 l2 : List L2Access} {stage? : Option L2Range} {tgtRange : L2Range} {isW : Bool}
    (hL2 : checkIntraTaskL2
      (l1 ++ (stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++ l2) = .ok ())
    (hMem : { range := tgtRange, isWrite := isW } ∈ l2) :
    ∀ r ∈ stage?.toList, r.hi ≤ tgtRange.lo ∨ tgtRange.hi ≤ r.lo := by
  intro r hr
  cases hsr : stage? with
  | none => rw [hsr] at hr; cases hr
  | some r0 =>
    rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
    rw [hsr] at hL2
    have hd := checkIntraTaskL2_pairs hL2 (l1 := l1) (l2 := l2)
      (a := { range := r, isWrite := true }) (b := { range := tgtRange, isWrite := isW })
      (by simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.append_assoc])
      hMem (Or.inl rfl)
    unfold L2Range.disjoint at hd
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hd
    exact hd

private theorem stage_disj_dst_l2 {srcAccs : List L2Access} {srcStage? dstStage? : Option L2Range}
    {dLo dHi : Nat}
    (hL2 : checkIntraTaskL2
      (srcAccs ++ (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
       [{ range := { lo := dLo, hi := dHi }, isWrite := true }] ++
       (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok ()) :
    ∀ r ∈ srcStage?.toList, r.hi ≤ dLo ∨ dHi ≤ r.lo :=
  stage_disj_of_checkIntraTaskL2 (l1 := srcAccs)
    (l2 := { range := { lo := dLo, hi := dHi }, isWrite := true } ::
           (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hL2)
    (List.mem_cons_self ..)

private def microStepC_gen (s : MicroProgState) (t : Nat) (dstTarget : MemTarget)
    (dstStage? : Option L2Range) (writeL2 : Surface UInt16 → Surface UInt16)
    (resVal : Nat → Nat → Nat → Option UInt16) : Except String MicroProgState :=
  match dstTarget with
  | .l2 => .ok { s with prog := { s.prog with l2 := writeL2 s.prog.l2 } }
  | _ =>
    .ok { s with
      prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
      resBuf := fun k => if k == t then some resVal else s.resBuf k }

private theorem writeNonL2_finish {st st1 : ProgState} {preStages : List L2Range}
    {dstStage? : Option L2Range} (wMicro : ProgState → Except String ProgState)
    (hWr : wMicro st = .ok st1)
    (hWithL2 : ∀ l2', wMicro { st with l2 := l2' } = (wMicro st).map fun s => { s with l2 := l2' })
    (hL2Eq : st1.l2 = st.l2) :
    wMicro { st with l2 := poisonRanges (poisonRanges st.l2 preStages) dstStage?.toList } =
      .ok { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) } := by
  rw [hWithL2, hWr]; simp only [Except.map, ← poisonRanges_append, ← hL2Eq]

private theorem evalMicroTrace_four {σ : Type} {sem : MicroOp → σ → Except String σ}
    {m1 m2 m3 m4 : MicroOp} {s0 s1 s2 s3 s4 : σ}
    (h1 : sem m1 s0 = .ok s1) (h2 : sem m2 s1 = .ok s2)
    (h3 : sem m3 s2 = .ok s3) (h4 : sem m4 s3 = .ok s4) :
    evalMicroTrace sem [m1, m2, m3, m4] s0 = .ok s4 := by
  simp only [evalMicroTrace, bind, Except.bind, h1, h2, h3, h4]

private def mkTaskSem (fS1 fS2 fC fR : Nat → MicroProgState → Except String MicroProgState) :
    MicroOp → MicroProgState → Except String MicroProgState
  | .s1 t, s => fS1 t s | .s2 t, s => fS2 t s | .c t, s => fC t s | .r t, s => fR t s

private def microStepROk (s : MicroProgState) (p : ProgState) : MemTarget → Except String MicroProgState
  | .l2 => .ok s
  | _ => .ok { s with prog := p }

private theorem micro_finish_gen {sem : MicroOp → MicroProgState → Except String MicroProgState} {t : Nat}
    {dstTarget : MemTarget} {dstStage? : Option L2Range}
    {preStages : List L2Range} {st st1 : ProgState} {mst mst1 mst2 : MicroProgState}
    {writeL2 : Surface UInt16 → Surface UInt16}
    {resVal : Nat → Nat → Nat → Option UInt16}
    {writeNonL2 : MemTarget → ProgState → (Nat → Nat → Nat → Option UInt16) → Except String ProgState}
    (hS1 : sem (.s1 t) mst = .ok mst1)
    (hS2 : sem (.s2 t) mst1 = .ok mst2)
    (hProg2 : mst2.prog = { st with l2 := poisonRanges st.l2 preStages })
    (hDSl2 : dstTarget = .l2 → dstStage? = none)
    (hC : sem (.c t) mst2 = microStepC_gen mst2 t dstTarget dstStage? writeL2 resVal)
    (hR : ∀ (s : MicroProgState) (p : ProgState),
      (dstTarget ≠ .l2 → s.resBuf t = some resVal ∧ writeNonL2 dstTarget s.prog resVal = .ok p) →
      sem (.r t) s = microStepROk s p dstTarget)
    (hL2 : dstTarget = .l2 →
      { st with l2 := writeL2 (poisonRanges st.l2 preStages) } =
        { st1 with l2 := poisonRanges st1.l2 preStages })
    (hNonL2 : dstTarget ≠ .l2 →
      writeNonL2 dstTarget { st with l2 := poisonRanges (poisonRanges st.l2 preStages) dstStage?.toList } resVal =
        .ok { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) }) :
    ∃ mst', evalMicroTrace sem [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
      mst'.prog = { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) } := by
  cases hDt : dstTarget with
  | l2 =>
    have hDSnone := hDSl2 hDt
    have hR3 := hR { mst2 with prog := { mst2.prog with l2 := writeL2 mst2.prog.l2 } } st
      (fun hNe => absurd hDt hNe)
    rw [hDt] at hR3
    refine ⟨_, evalMicroTrace_four hS1 hS2 (by rw [hC, hDt]; rfl) hR3, ?_⟩
    dsimp only; rw [hProg2, hDSnone, Option.toList_none, List.append_nil]; exact hL2 hDt
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hNe : dstTarget ≠ .l2 := by rw [hDt]; intro hc; cases hc
    have hWr3 := hNonL2 hNe
    let mst3 : MicroProgState := { mst2 with
      prog := { mst2.prog with l2 := poisonRanges mst2.prog.l2 dstStage?.toList }
      resBuf := fun k => if k == t then some resVal else mst2.resBuf k }
    have hR3 := hR mst3 { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) }
      (fun _ => ⟨by simp only [mst3, BEq.refl, ↓reduceIte], by dsimp only [mst3]; rw [hProg2]; exact hWr3⟩)
    rw [hDt] at hR3
    exact ⟨_, evalMicroTrace_four hS1 hS2 (by rw [hC, hDt]; rfl) hR3, rfl⟩

private theorem micro_finish_writeBuf {sem : MicroOp → MicroProgState → Except String MicroProgState} {t : Nat}
    {dst : MemRegion} {outC outH outW : Nat} {dstStage? : Option L2Range}
    {preStages : List L2Range} {st st1 : ProgState}
    {mst mst1 mst2 : MicroProgState} {vMicro vSeq : Nat → Nat → Nat → Option UInt16}
    (hS1 : sem (.s1 t) mst = .ok mst1)
    (hS2 : sem (.s2 t) mst1 = .ok mst2)
    (hProg2 : mst2.prog = { st with l2 := poisonRanges st.l2 preStages })
    (hsDst : mfPortStridesOk dst.port outC outH outW)
    (hc0 : 0 < outC) (hh0 : 0 < outH) (hw0 : 0 < outW)
    (hDSl2 : dst.target = .l2 → dstStage? = none)
    (hPreDisj : dst.target = .l2 → ∀ r ∈ preStages,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent outC outH outW ≤ r.lo)
    (hOutEq : ∀ ch < outC, ∀ y < outH, ∀ x < outW, vMicro ch y x = vSeq ch y x)
    (hWr : st.writeBuf dst.target dst.port outC outH outW vSeq = .ok st1)
    (hC : sem (.c t) mst2 =
      microStepC_gen mst2 t dst.target dstStage?
        (fun l2 => writeRegion l2 dst.port outC outH outW (dst.port.extent outC outH outW) vMicro) vMicro)
    (hR : ∀ (s : MicroProgState) (p : ProgState),
      (dst.target ≠ .l2 → s.resBuf t = some vMicro ∧ s.prog.writeBuf dst.target dst.port outC outH outW vMicro = .ok p) →
      sem (.r t) s = microStepROk s p dst.target) :
    ∃ mst', evalMicroTrace sem [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
      mst'.prog = { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) } :=
  micro_finish_gen (st1 := st1) (writeNonL2 := fun tgt prog outVal => prog.writeBuf tgt dst.port outC outH outW outVal)
    hS1 hS2 hProg2 hDSl2 hC hR
    (fun hDt => by
      rw [hDt] at hWr; simp only [ProgState.writeBuf, Except.ok.injEq] at hWr; subst hWr
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutEq,
          ← writeRegion_poisonRanges_comm preStages st.l2 hsDst hc0 hh0 hw0 (hPreDisj hDt)])
    (fun hNe =>
      writeNonL2_finish (fun prog => prog.writeBuf dst.target dst.port outC outH outW vMicro)
        ((writeBuf_val_congr st dst.target dst.port outC outH outW hOutEq).trans hWr)
        (fun l2' => writeBuf_with_l2 st l2' hNe dst.port outC outH outW vMicro)
        (writeBuf_nonL2_l2 hNe hWr))

/-- Shared 4-micro-op step semantics for single-source `MemRegion`-to-`MemRegion` tasks
    (`oneSrc`, `neConv`, `pePool`, `nePool`, `neChannelReduce`). -/
@[expose] def singleSrcStep (cin hin win cout hout wout : Nat)
    (src dst : MemRegion) (srcStage? dstStage? : Option L2Range)
    (mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)) :
    MicroOp → MicroProgState → Except String MicroProgState
  | .s1 t, s => match s.prog.readBuf src.target with
    | .error _ => .error microOpErr
    | .ok srcBuf =>
      let read (ch y x : Nat) := if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none
      if !allCoords cin hin win (fun ch y x => (read ch y x).isSome) then .error microOpErr
      else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }, src1Buf := fun k => if k == t then some read else s.src1Buf k }
  | .s2 _, s => .ok s
  | .c t, s => match s.src1Buf t with
    | none => .error microOpErr
    | some read => match dst.target with
      | .l2 => .ok { s with prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port cout hout wout (dst.port.extent cout hout wout) (mkOut read) } }
      | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun k => if k == t then some (mkOut read) else s.resBuf k }
  | .r t, s => match dst.target with
    | .l2 => .ok s
    | tgt => match s.resBuf t with
      | none => .error microOpErr
      | some outVal => match s.prog.writeBuf tgt dst.port cout hout wout outVal with
        | .error _ => .error microOpErr | .ok prog' => .ok { s with prog := prog' }

/-- Extracted parameters of any single-source `MemRegion`-to-`MemRegion` decoded task op. -/
structure SingleSrcOpInfo where
  cin : Nat
  hin : Nat
  win : Nat
  cout : Nat
  hout : Nat
  wout : Nat
  src : MemRegion
  dst : MemRegion
  srcStage? : Option L2Range
  dstStage? : Option L2Range
  mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)

@[expose] def asSingleSrcOp? : DecodedTaskOp → Option SingleSrcOpInfo
  | .oneSrc c h w src dst srcStage? dstStage? f =>
    some ⟨c, h, w, c, h, w, src, dst, srcStage?, dstStage?,
      fun r1 ch y x => if ch < c ∧ y < h ∧ x < w then (r1 ch y x).map f else none⟩
  | .neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? hx vy =>
    some ⟨cin, hin, win, cout, hout, wout, src, dst, srcStage?, dstStage?,
      fun readOpt oc oy ox => if oc < cout ∧ oy < hout ∧ ox < wout then
        some (evalNeConvKernelPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw kern
          (fun ch y x => (readOpt ch y x).getD 0x0000) oc oy ox hx vy) else none⟩
  | .pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
    some ⟨cin, hin, win, cout, hout, wout, src, dst, srcStage?, dstStage?,
      fun readOpt ch oy ox => if ch < cout ∧ oy < hout ∧ ox < wout then
        some (evalPePoolPixel hin win kh kw sy sx pt pl kind
          (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox) else none⟩
  | .nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
    some ⟨cin, hin, win, cout, hout, wout, src, dst, srcStage?, dstStage?,
      fun readOpt ch oy ox => if ch < cout ∧ oy < hout ∧ ox < wout then
        some (evalNePoolPixel hin win kh kw sy sx pt pl kind
          (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox) else none⟩
  | .neChannelReduce cin h w kind src dst srcStage? dstStage? =>
    some ⟨cin, h, w, 1, h, w, src, dst, srcStage?, dstStage?,
      fun readOpt ch oy ox => if ch < 1 ∧ oy < h ∧ ox < w then
        some (evalNeChannelReducePixel cin kind
          (fun c y x => (readOpt c y x).getD 0x0000) oy ox) else none⟩
  | .twoSrc .. | .peReduce .. | .neView .. | .neMatmul .. => none

theorem machineMicroStep_eq_singleSrcStep_of_asSingleSrcOp
    {ops : Array DecodedTaskOp} {op : DecodedTaskOp} {si : SingleSrcOpInfo} {m : MicroOp}
    (hAt : ops[m.task]? = some op) (hSi : asSingleSrcOp? op = some si) (s : MicroProgState) :
    machineMicroStep ops m s =
      singleSrcStep si.cin si.hin si.win si.cout si.hout si.wout si.src si.dst si.srcStage? si.dstStage? si.mkOut m s := by
  cases op <;> simp only [asSingleSrcOp?, Option.some.injEq] at hSi
  all_goals (try cases hSi)
  all_goals (unfold machineMicroStep; rw [hAt]; cases m <;> rfl)

theorem asSingleSrcOp_wf {op : DecodedTaskOp} {si : SingleSrcOpInfo}
    (hSi : asSingleSrcOp? op = some si) (hW : DecodedTaskOpWf op) :
    0 < si.cin ∧ 0 < si.hin ∧ 0 < si.win ∧
    0 < si.cout ∧ 0 < si.hout ∧ 0 < si.wout ∧
    mfPortStridesOk si.src.port si.cin si.hin si.win ∧
    mfPortStridesOk si.dst.port si.cout si.hout si.wout ∧
    (∀ a s, si.src.target ≠ .outputSurf a s) ∧
    (∀ a s, si.dst.target ≠ .inputSurf a s) := by
  cases op <;> simp only [asSingleSrcOp?, Option.some.injEq] at hSi
  all_goals (try cases hSi)
  · rcases hW with ⟨hc0, hh0, hw0, hsSrc, hsDst, _, _, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    exact ⟨hc0, hh0, hw0, hc0, hh0, hw0, hsSrc, hsDst, hSrcNoOut, hDstNoIn⟩
  · rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    exact ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hsSrc, hsDst, hSrcNoOut, hDstNoIn⟩
  · rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    exact ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hsSrc, hsDst, hSrcNoOut, hDstNoIn⟩
  · rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    exact ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hsSrc, hsDst, hSrcNoOut, hDstNoIn⟩
  · rcases hW with ⟨hcin0, hh0, hw0, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    exact ⟨hcin0, hh0, hw0, Nat.zero_lt_one, hh0, hw0, hsSrc, hsDst, hSrcNoOut, hDstNoIn⟩

theorem asSingleSrcOp_footprint {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {t : Nat} {op : DecodedTaskOp} {si : SingleSrcOpInfo} {fp : VerifiedTaskFootprint}
    (hSi : asSingleSrcOp? op = some si) (hF : TaskOpWithinFootprint info surfRes t op fp) :
    (si.src.target = .l2 → L2Covered fp (.s1 t) false si.src.port.base (si.src.port.base + si.src.port.extent si.cin si.hin si.win)) ∧
    (si.src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false si.src.target si.src.port.base (si.src.port.base + si.src.port.extent si.cin si.hin si.win)) ∧
    (∀ r, si.srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (si.dst.target = .l2 → L2Covered fp (.c t) true si.dst.port.base (si.dst.port.base + si.dst.port.extent si.cout si.hout si.wout)) ∧
    (si.dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true si.dst.target si.dst.port.base (si.dst.port.base + si.dst.port.extent si.cout si.hout si.wout)) ∧
    (∀ r, si.dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi) := by
  cases op <;> simp only [asSingleSrcOp?, Option.some.injEq] at hSi
  all_goals (try cases hSi)
  all_goals exact hF

private theorem evalMicroTrace_congr_task {sem1 sem2 : MicroOp → MicroProgState → Except String MicroProgState}
    {t : Nat} {mst : MicroProgState}
    (hEq : ∀ m s, m.task = t → sem1 m s = sem2 m s) :
    evalMicroTrace sem1 [.s1 t, .s2 t, .c t, .r t] mst = evalMicroTrace sem2 [.s1 t, .s2 t, .c t, .r t] mst := by
  simp only [evalMicroTrace, bind, Except.bind, hEq (.s1 t) _ rfl]
  cases sem2 (.s1 t) mst with
  | error _ => rfl
  | ok s1 =>
    dsimp only; rw [hEq (.s2 t) s1 rfl]
    cases sem2 (.s2 t) s1 with
    | error _ => rfl
    | ok s2 => dsimp only; rw [hEq (.c t) s2 rfl]; cases sem2 (.c t) s2 with | error _ => rfl | ok s3 => dsimp only; rw [hEq (.r t) s3 rfl]

private theorem micro_finish_singleSrc_step {ops : Array DecodedTaskOp} {t : Nat}
    {cin hin win cout hout wout : Nat} {src dst : MemRegion} {srcStage? dstStage? : Option L2Range}
    {mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)}
    {st1 : ProgState} {mst : MicroProgState} {srcBuf : Surface UInt16} {vSeq : Nat → Nat → Nat → Option UInt16}
    (hSemEq : ∀ m s, m.task = t → machineMicroStep ops m s = singleSrcStep cin hin win cout hout wout src dst srcStage? dstStage? mkOut m s)
    (hRd : mst.prog.readBuf src.target = .ok srcBuf)
    (hAll : (!allCoords cin hin win (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome)) = false)
    (hsDst : mfPortStridesOk dst.port cout hout wout) (hc0 : 0 < cout) (hh0 : 0 < hout) (hw0 : 0 < wout)
    (hDSl2 : dst.target = .l2 → dstStage? = none)
    (hPreDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList, r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent cout hout wout ≤ r.lo)
    (hOutEq : ∀ ch < cout, ∀ y < hout, ∀ x < wout,
      mkOut (fun ch y x => if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none) ch y x = vSeq ch y x)
    (hWr : mst.prog.writeBuf dst.target dst.port cout hout wout vSeq = .ok st1) :
    ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
      mst'.prog = { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) } := by
  rw [evalMicroTrace_congr_task hSemEq]
  let readOpt ch y x := if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none
  let mst1 : MicroProgState := { mst with prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }, src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  exact micro_finish_writeBuf (sem := singleSrcStep cin hin win cout hout wout src dst srcStage? dstStage? mkOut)
    (t := t) (mst1 := mst1) (mst2 := mst1)
    (by dsimp only [singleSrcStep]; rw [hRd]; simp only [allCoords_guarded_false hAll, Bool.false_eq_true, ↓reduceIte]; rfl)
    rfl rfl hsDst hc0 hh0 hw0 hDSl2 hPreDisj hOutEq hWr
    (by dsimp only [singleSrcStep, mst1, microStepC_gen]; simp only [BEq.refl, ↓reduceIte]; cases dst.target <;> rfl)
    (fun s p h => by dsimp only [singleSrcStep]; cases hDt : dst.target with | l2 => rfl | inputSurf _ _ | outputSurf _ _ | scratch _ => obtain ⟨h1, h2⟩ := h (by rw [hDt]; intro h0; cases h0); rw [hDt] at h2; simp only [h1, h2, microStepROk])

theorem two_mul_div2_eq {n : Nat} (h : n % 2 = 0) : 2 * (n / 2) = n := by
  have hd := Nat.div_add_mod n 2
  rwa [h, Nat.add_zero] at hd

theorem disj_to_elem_outside {lo hi base ext off : Nat}
    (hDisj : hi ≤ base ∨ base + ext ≤ lo) (hev : off % 2 = 0)
    (hlo : base ≤ off) (hhi : off + 2 ≤ base + ext) :
    hi ≤ 2 * (off / 2) ∨ 2 * (off / 2) < lo := by
  rw [two_mul_div2_eq hev]
  exact hDisj.imp (fun h => Nat.le_trans h hlo)
    (fun h => Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt (Nat.lt_of_succ_le hhi)) h)

private theorem int_toNat_lt_of_bounds {x : Int} {n : Nat} (h : 0 ≤ x ∧ x < (n : Int)) :
    x.toNat < n :=
  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h.1]; exact h.2)

private theorem evalNeConvQuantIntPixel_read_congr
    {cin hin win cinW kh kw pt pl scalePexp biasShift oc oy ox : Nat}
    {wKind : UInt32} {hasZP biasInKernel relu : Bool}
    {r1 r2 : Nat → Nat → Nat → UInt16}
    {codeAt : Nat → Nat → Nat → UInt8} {zpAt : Nat → UInt8}
    {scaleAt biasAt : Nat → UInt16}
    (hCinW : cinW ≤ cin)
    (heq : ∀ ch < cin, ∀ y < hin, ∀ x < win, r1 ch y x = r2 ch y x) :
    evalNeConvQuantIntPixel hin win cinW kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu r1 codeAt zpAt scaleAt biasAt oc oy ox =
    evalNeConvQuantIntPixel hin win cinW kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu r2 codeAt zpAt scaleAt biasAt oc oy ox := by
  unfold evalNeConvQuantIntPixel
  dsimp only
  apply congrArg (fun acc =>
    let u := extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt (scaleAt oc) scalePexp))
    if relu then neRelu u else u)
  apply list_foldl_congr
  intro _ ci hci
  apply array_foldl_congr
  intro _ tpOpt _
  cases tpOpt with
  | none => rfl
  | some tp =>
    dsimp only
    by_cases hB : 0 ≤ ((oy + tp / kw : Nat) : Int) - (pt : Int) ∧
        ((oy + tp / kw : Nat) : Int) - (pt : Int) < (hin : Int) ∧
        0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
        ((ox + tp % kw : Nat) : Int) - (pl : Int) < (win : Int)
    · simp only [hB, and_self, ↓reduceIte]
      rw [heq ci (Nat.lt_of_lt_of_le (List.mem_range.mp hci) hCinW) _
        (int_toNat_lt_of_bounds ⟨hB.1, hB.2.1⟩) _ (int_toNat_lt_of_bounds hB.2.2)]
    · simp only [hB, ↓reduceIte]

private theorem ex_bind_skip_4 {α1 α2 α3 α4 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {k : α1 → α2 → α3 → α4 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => m4 x1 x2 x3 >>= fun x4 => k x1 x2 x3 x4) = .ok v)
    (hk : ∀ x1 x2 x3 x4, k x1 x2 x3 x4 = .ok v → P) : P :=
  (except_bind_ok h).elim fun x1 h1 => (except_bind_ok h1.2).elim fun x2 h2 =>
    (except_bind_ok h2.2).elim fun x3 h3 => (except_bind_ok h3.2).elim fun x4 h4 => hk x1 x2 x3 x4 h4.2

private theorem ex_bind_skip_5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 =>
          m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 => k x1 x2 x3 x4 x5) = .ok v)
    (hk : ∀ x1 x2 x3 x4 x5, k x1 x2 x3 x4 x5 = .ok v → P) : P :=
  ex_bind_skip_4 h fun x1 x2 x3 x4 h => (except_bind_ok h).elim fun x5 h5 => hk x1 x2 x3 x4 x5 h5.2

private theorem decodeNeConvCfg_hv_pos {ws : Array DecodedWrite}
    {hin win hout wout kh kw sy sx pt pl hx vy : Nat}
    (h : decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl, hx, vy)) :
    0 < hx ∧ 0 < vy := by
  unfold decodeNeConvCfg at h
  refine ex_bind_skip_5 h fun _ _ _ _ _ h => ex_bind_skip_4 h fun _ _ _ _ h => ?_
  obtain ⟨hHv, h⟩ := ex_ite_err (ex_ite_err (ex_ite_err h).2).2
  have h := (ex_ite_err (ex_ite_err (ex_ite_err (ex_ite_err h).2).2).2).2
  cases h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hHv
  have hPos : ∀ n : Nat, n = 1 ∨ n = 2 → 0 < n := by rintro n (rfl | rfl) <;> exact Nat.zero_lt_succ _
  exact ⟨hPos _ hHv.1, hPos _ hHv.2⟩

private theorem tgt_nonL2_split {tgt : MemTarget} {st? : Option L2Range}
    {m : Except String (Option L2Range)} {P : Prop}
    (hOk : (match tgt with | .l2 => pure none | _ => m) = .ok st?)
    (hL2 : tgt = .l2 → st? = none → P) (hOther : tgt ≠ .l2 → m = .ok st? → P) : P := by
  cases tgt with
  | l2 => cases hOk; exact hL2 rfl rfl
  | inputSurf _ _ | outputSurf _ _ | scratch _ => exact hOther (fun h => by cases h) hOk

private theorem decodePeRedSrcStage_props {ws : Array DecodedWrite} {sC sD w th peK : Nat}
    {tgt : MemTarget} {srcStage? : Option L2Range}
    (hOk : decodePeRedSrcStage ws sC sD w th peK tgt = .ok srcStage?) :
    (tgt = .l2 → srcStage? = none) ∧ (∀ r : L2Range, srcStage? = some r → r.lo < r.hi) :=
  tgt_nonL2_split hOk (fun _ h => ⟨fun _ => h, fun _ hc => by rw [h] at hc; cases hc⟩)
    (fun hne hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => by
      obtain ⟨r0, hChk, rfl⟩ := ex_map_ok (ex_ite_err (ex_ite_err (ex_ite_err (ex_ite_err hOk).2).2).2).2
      exact ⟨fun hc => absurd hc hne, fun _ hr => by cases hr; exact checkStageRange_props hChk⟩)

-- ============================================================================
-- 1. Per-Task Step-to-Decode + MicroOp Refinement
-- ============================================================================

private theorem stepOneSrc_eq_decode_and_micro {info : HwxInfo} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {f : UInt16 → UInt16} {st st' : ProgState}
    (hStep : stepOneSrc info ws known isNeAct f st = .ok st') :
    ∃ op, decodeOneSrcOp info ws known isNeAct f = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepOneSrc at hStep; unfold decodeOneSrcOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨c, h, w⟩
  refine step_dec_bind_ fun th => step_dec_src2Cfg <| step_dec_bind fun src hSrc =>
    step_dec_bind fun dst hDst => step_dec_bind_ fun _ =>
    step_dec_bind fun srcStage? hSS => step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  obtain ⟨hSSl2, hSSne, hSSlt⟩ := decodeSrcStage_props hSS
  obtain ⟨hDSl2, hDSne, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.oneSrc c h w src dst srcStage? dstStage? f, rfl,
    ⟨hc0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSSne, hDSne, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  exact micro_finish_singleSrc_step
    (mkOut := fun read ch y x => if ch < c ∧ y < h ∧ x < w then (read ch y x).map f else none)
    (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)
    hRd hAll hsDst hc0 hh0 hw0 hDSl2
    (fun hDt => stage_disj_dst_l2 (by simpa only [oneSrcL2Accesses, l2AccessOfRegion, hDt, Option.toList_some, Option.toList_none] using hL2))
    (fun ch hch y hy x hx => by simp only [hch, hy, hx, and_self, ↓reduceIte]) hWr

private theorem stepTwoSrc_eq_decode_and_micro {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepTwoSrc info ws st = .ok st') :
    ∃ op, decodeTwoSrcOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepTwoSrc at hStep; unfold decodeTwoSrcOp; revert hStep
  refine step_dec_peOp_twoSrc fun op => step_dec_find_fail (fun _ _ h => by cases h) <|
    step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨c, h, w⟩
  refine step_dec_bind_ fun th => step_dec_bind_ fun bcast =>
    step_dec_bind fun pD1 hD1 => ?_; rcases pD1 with ⟨c1, h1, w1⟩
  refine step_dec_bind fun pD2 hD2 => ?_; rcases pD2 with ⟨c2, h2, w2⟩
  refine step_dec_bind fun src1 hSrc1 => step_dec_bind fun src2 hSrc2 => step_dec_bind fun dst hDst =>
    step_dec_bind_ fun _ => step_dec_bind_ fun _ =>
    step_dec_bind fun src1Stage? hSS1 => step_dec_bind fun src2Stage? hSS2 =>
    step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
  obtain ⟨hc1, hh1, hw1⟩ := srcDims_cases hD1
  obtain ⟨hc2, hh2, hw2⟩ := srcDims_cases hD2
  obtain ⟨hsSrc1, hS1NoOut⟩ := decodeSrcMemPort_props hSrc1
  obtain ⟨hsSrc2, hS2NoOut⟩ := decodeSrcMemPort_props hSrc2
  obtain ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  obtain ⟨hS1l2, _, hS1lt⟩ := decodeSrcStage_props hSS1
  obtain ⟨hS2l2, _, hS2lt⟩ := decodeSrcStage_props hSS2
  obtain ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? op, rfl,
    ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
      hS1l2, hS2l2, hDSl2, hS1lt, hS2lt, hDSlt, hS1NoOut, hS2NoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨buf1, hRd1, hStep⟩ := ex_bind_mf hStep
  obtain ⟨buf2, hRd2, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  rw [allCoords_and, Bool.not_eq_false', Bool.and_eq_true] at hAll
  have hAll1 : (!allCoords c h w (fun ch y x =>
      (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome)) = false := by
    rw [hAll.1]; rfl
  have hAll2 : (!allCoords c h w (fun ch y x =>
      (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = false := by
    rw [hAll.2]; rfl
  let buf2' := match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2
  have hRd2After : ({ mst.prog with l2 := poisonRanges mst.prog.l2 src1Stage?.toList }).readBuf src2.target = .ok buf2' := by
    cases ht2 : src2.target with
    | l2 => dsimp only [buf2']; rw [ht2]; rfl
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      dsimp only [buf2']; rw [ht2] at hRd2 ⊢; exact hRd2
  have hBuf2Eq : ∀ ch < c, ∀ y < h, ∀ x < w,
      buf2'.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none =
      buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none := by
    intro ch hch y hy x hx
    cases ht2 : src2.target with
    | l2 =>
      dsimp only [buf2']; rw [ht2] at hRd2 ⊢; simp only [ProgState.readBuf, Except.ok.injEq] at hRd2; subst hRd2
      have hch2 := bcastIdx_lt hc0 hc2 hch
      have hy2 := bcastIdx_lt hh0 hh2 hy
      have hx2 := bcastIdx_lt hw0 hw2 hx
      have hev := mf_port_offset_even hsSrc2 (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x)
      obtain ⟨hlo, hhi⟩ := mf_port_offset_in_extent hsSrc2 hch2 hy2 hx2
      apply poisonRanges_getD_outside
      have hDisj := stage_disj_of_checkIntraTaskL2
        (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
        (l2 := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false } ::
               ((src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                (l2AccessOfRegion dst c h w true).toList ++
                (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
        (by simpa only [twoSrcL2Accesses, l2AccessOfRegion, ht2, Option.toList_some, List.cons_append, List.nil_append, List.append_assoc] using hL2)
        (List.mem_cons_self ..)
      exact fun r hr => disj_to_elem_outside (hDisj r hr) hev hlo hhi
    | inputSurf _ _ | outputSurf _ _ | scratch _ => dsimp only [buf2']; rw [ht2]
  have hAll2' : (!allCoords c h w (fun ch y x =>
      (buf2'.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = false := by
    rw [allCoords_congr c h w (f2 := fun ch y x =>
      (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)
      (fun ch hch y hy x hx => by rw [hBuf2Eq ch hch y hy x hx])]
    exact hAll2
  let read1 (ch y x : Nat) : Option UInt16 :=
    if ch < c ∧ y < h ∧ x < w then
      buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
    else none
  let read2 (ch y x : Nat) : Option UInt16 :=
    if ch < c ∧ y < h ∧ x < w then
      buf2'.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
    else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 src1Stage?.toList }
    src1Buf := fun k => if k == t then some read1 else mst.src1Buf k }
  let mst2 : MicroProgState := { mst1 with
    prog := { mst1.prog with l2 := poisonRanges mst1.prog.l2 src2Stage?.toList }
    src2Buf := fun k => if k == t then some read2 else mst1.src2Buf k }
  have hPreDisj : dst.target = .l2 → ∀ r ∈ src1Stage?.toList ++ src2Stage?.toList,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent c h w ≤ r.lo := by
    intro hDt r hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · exact stage_disj_of_checkIntraTaskL2
        (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
        (l2 := (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
               (src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
               ({ range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
        (by simpa only [twoSrcL2Accesses, l2AccessOfRegion, hDt, Option.toList_some, List.cons_append, List.nil_append, List.append_assoc] using hL2)
        (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))) r hr1
    · exact stage_disj_dst_l2
        (srcAccs := (l2AccessOfRegion src1 c1 h1 w1 false).toList ++
                    (src1Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                    (l2AccessOfRegion src2 c2 h2 w2 false).toList)
        (by simpa only [twoSrcL2Accesses, l2AccessOfRegion, hDt, Option.toList_some, List.append_assoc] using hL2) r hr2
  let sem2 := mkTaskSem
    (fun t' s => match s.prog.readBuf src1.target with | .error _ => .error microOpErr | .ok b1 => (
      let r1 ch y x := if ch < c ∧ y < h ∧ x < w then b1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none else none
      if !allCoords c h w (fun ch y x => (r1 ch y x).isSome) then .error microOpErr
      else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 src1Stage?.toList }, src1Buf := fun k => if k == t' then some r1 else s.src1Buf k }))
    (fun t' s => match s.prog.readBuf src2.target with | .error _ => .error microOpErr | .ok b2 => (
      let r2 ch y x := if ch < c ∧ y < h ∧ x < w then b2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none else none
      if !allCoords c h w (fun ch y x => (r2 ch y x).isSome) then .error microOpErr
      else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 src2Stage?.toList }, src2Buf := fun k => if k == t' then some r2 else s.src2Buf k }))
    (fun t' s => match s.src1Buf t', s.src2Buf t' with
      | some r1, some r2 =>
        let outVal ch y x := if ch < c ∧ y < h ∧ x < w then (r1 ch y x).bind fun a => (r2 ch y x).map fun b => peF16Binary op a b else none
        match dst.target with
        | .l2 => .ok { s with prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port c h w (dst.port.extent c h w) outVal } }
        | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun k => if k == t' then some outVal else s.resBuf k }
      | _, _ => .error microOpErr)
    (fun t' s => match dst.target with | .l2 => .ok s | tgt => match s.resBuf t' with | none => .error microOpErr | some outVal => (
      match s.prog.writeBuf tgt dst.port c h w outVal with | .error _ => .error microOpErr | .ok prog' => .ok { s with prog := prog' }))
  rw [evalMicroTrace_congr_task (sem2 := sem2) (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)]
  obtain ⟨mst', hTr, hP4⟩ := micro_finish_writeBuf (sem := sem2) (t := t) (mst := mst) (mst1 := mst1) (mst2 := mst2)
    (by dsimp only [sem2, mkTaskSem]; rw [hRd1]; simp only [allCoords_guarded_false hAll1, Bool.false_eq_true, ↓reduceIte]; rfl)
    (by dsimp only [sem2, mkTaskSem, mst1]; rw [hRd2After]; simp only [allCoords_guarded_false hAll2', Bool.false_eq_true, ↓reduceIte]; rfl)
    (by simp only [mst2, mst1, poisonRanges_append])
    hsDst hc0 hh0 hw0 hDSl2 hPreDisj
    (vMicro := fun ch y x => if ch < c ∧ y < h ∧ x < w then (read1 ch y x).bind fun a => (read2 ch y x).map fun b => peF16Binary op a b else none)
    (fun ch hch y hy x hx => by simp only [read1, read2, hch, hy, hx, and_self, ↓reduceIte, hBuf2Eq ch hch y hy x hx]) hWr
    (by dsimp only [sem2, mkTaskSem, mst2, mst1, microStepC_gen]; simp only [BEq.refl, ↓reduceIte])
    (fun s p h => by dsimp only [sem2, mkTaskSem]; cases hDt : dst.target with | l2 => rfl | inputSurf _ _ | outputSurf _ _ | scratch _ => obtain ⟨h1, h2⟩ := h (by rw [hDt]; intro h0; cases h0); rw [hDt] at h2; simp only [h1, h2, microStepROk])
  exact ⟨mst', hTr, by rw [hP4, List.append_assoc]⟩

private theorem stepNeConv_eq_decode_and_micro {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeConv hwx info totalTasks taskId ws st = .ok st') :
    ∃ op, decodeNeConvOp hwx info totalTasks taskId ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepNeConv at hStep; unfold decodeNeConvOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨cin, hin, win, cout, hout, wout⟩
  refine step_dec_bind fun pCfg hCfg => ?_; rcases pCfg with ⟨kh, kw, sy, sx, pt, pl, hx, vy⟩
  obtain ⟨hHxPos, hVyPos⟩ := decodeNeConvCfg_hv_pos hCfg
  refine step_dec_bind_ fun th => step_dec_src2Cfg <| step_dec_bind_ fun neCom =>
    step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
    step_dec_bind_ fun fU => step_dec_bind_ fun neTile => step_dec_bind_ fun ocgU =>
    step_dec_bind_ fun fatU => step_dec_bind_ fun wuU =>
    step_dec_dwGroups fun isDw hDwEq => step_dec_bind_ fun kern =>
    step_dec_bind fun src hSrc => step_dec_bind fun dst hDst => step_dec_bind_ fun _ =>
    step_dec_bind fun srcStage? hSS => step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0⟩ := decodeNeConvDims_pos hDims
  have hOutH0 := Nat.mul_pos hhout0 hVyPos
  have hOutW0 := Nat.mul_pos hwout0 hHxPos
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  obtain ⟨hSSl2, hSSlt⟩ := decodeNeConvSrcStage_props hSS
  obtain ⟨hDSl2, hDSlt⟩ := decodeNeConvResStage_props hDS
  refine ⟨.neConv cin hin win cout (hout * vy) (wout * hx) kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? hx vy, rfl,
    ⟨hcin0, hhin0, hwin0, hcout0, hOutH0, hOutW0, hDwEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  have hCinWLe : (if isDw then 1 else cin) ≤ cin := by cases isDw; exact Nat.le_refl _; exact hcin0
  let readOpt (ch y x : Nat) : Option UInt16 :=
    if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none
  let vMicro (oc oy ox : Nat) : Option UInt16 :=
    if oc < cout ∧ oy < hout * vy ∧ ox < wout * hx then
      some (evalNeConvKernelPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw kern
        (fun ch y x => (readOpt ch y x).getD 0x0000) oc oy ox hx vy)
    else none
  have hWrAndEq : ∃ (st1 : ProgState) (pixVal : Nat → Nat → Nat → UInt16),
      st' = { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) } ∧
      mst.prog.writeBuf dst.target dst.port cout (hout * vy) (wout * hx) (fun oc oy ox => some (pixVal oc oy ox)) = .ok st1 ∧
      (∀ oc < cout, ∀ oy < hout * vy, ∀ ox < wout * hx, vMicro oc oy ox = some (pixVal oc oy ox)) := by
    have hRdCongr : ∀ ch < cin, ∀ y < hin, ∀ x < win,
        (readOpt ch y x).getD 0x0000 = (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000 :=
      fun ch hch y hy x hx' => by simp only [readOpt, hch, hy, hx', and_self, ↓reduceIte]
    cases hQuant : kern.quant? with
    | none =>
      simp only [hQuant] at hStep; obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
      exact ⟨st1, _, rfl, hWr, fun oc hoc oy hoy ox hox => by
        dsimp only [vMicro]; simp only [hoc, hoy, hox, and_self, ↓reduceIte]; unfold evalNeConvKernelPixel; rw [hQuant]
        exact congrArg some (congrArg (neConvPostOp kern.relu kern.lut? kern.neScale) (evalNeConvPixel_read_congr (cin := cin) (edgePad := kern.edgePad)
          (fun his => by rw [show cin = cout from hDwEq his]; exact hoc) (fun his => by simp only [his, Bool.false_eq_true, ↓reduceIte]) hRdCongr))⟩
    | some q => cases q with
      | pal _ _ _ =>
        simp only [hQuant] at hStep; obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
        exact ⟨st1, _, rfl, hWr, fun oc hoc oy hoy ox hox => by
          dsimp only [vMicro]; simp only [hoc, hoy, hox, and_self, ↓reduceIte]; unfold evalNeConvKernelPixel; rw [hQuant]
          exact congrArg some (congrArg (neConvPostOp kern.relu kern.lut? kern.neScale) (evalNeConvPixel_read_congr (cin := cin)
            (fun his => by rw [show cin = cout from hDwEq his]; exact hoc) (fun his => by simp only [his, Bool.false_eq_true, ↓reduceIte]) hRdCongr))⟩
      | int _ _ _ _ _ _ _ _ =>
        simp only [hQuant] at hStep; obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
        exact ⟨st1, _, rfl, hWr, fun oc hoc oy hoy ox hox => by
          dsimp only [vMicro]; simp only [hoc, hoy, hox, and_self, ↓reduceIte]; unfold evalNeConvKernelPixel; rw [hQuant]
          exact congrArg some (congrArg (neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16)
            (evalNeConvQuantIntPixel_read_congr hCinWLe hRdCongr))⟩
  obtain ⟨st1, pixVal, rfl, hWr, hOutEq⟩ := hWrAndEq
  exact micro_finish_singleSrc_step
    (mkOut := fun readOpt oc oy ox =>
      if oc < cout ∧ oy < hout * vy ∧ ox < wout * hx then
        some (evalNeConvKernelPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw kern
          (fun ch y x => (readOpt ch y x).getD 0x0000) oc oy ox hx vy)
      else none)
    (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)
    hRd hAll hsDst hcout0 hOutH0 hOutW0 hDSl2
    (fun hDt => stage_disj_dst_l2 (by simpa only [neConvL2Accesses, l2AccessOfRegion, hDt, Option.toList_some, Option.toList_none] using hL2))
    hOutEq hWr

private theorem stepPePool_eq_decode_and_micro {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepPePool info ws st = .ok st') :
    ∃ op, decodePePoolOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepPePool at hStep; unfold decodePePoolOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨cin, hin, win, cout, hout, wout⟩
  refine step_dec_bind_ fun _ => step_dec_ite_unsup fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ =>
    step_dec_ite_unsup fun _ => step_dec_bind_ fun pCfg => ?_; rcases pCfg with ⟨kh, kw, sy, sx, pt, pl⟩
  refine step_dec_bind_ fun th => step_dec_src2Cfg <| step_dec_bind_ fun kind =>
    step_dec_bind fun src hSrc => step_dec_bind fun dst hDst => step_dec_bind_ fun _ =>
    step_dec_bind fun srcStage? hSS => step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq⟩ := decodePePoolDims_pos hDims
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  obtain ⟨hSSl2, hSSlt⟩ := decodePoolSrcStage_props hSS
  obtain ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?, rfl,
    ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  exact micro_finish_singleSrc_step
    (mkOut := fun readOpt ch oy ox =>
      if ch < cout ∧ oy < hout ∧ ox < wout then
        some (evalPePoolPixel hin win kh kw sy sx pt pl kind (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox)
      else none)
    (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)
    hRd hAll hsDst hcout0 hhout0 hwout0 hDSl2
    (fun hDt => stage_disj_dst_l2 (by simpa only [poolL2Accesses, l2AccessOfRegion, hDt, Option.toList_some, Option.toList_none] using hL2))
    (fun ch hch oy hoy ox hox => by
      simp only [hch, hoy, hox, and_self, ↓reduceIte]
      exact congrArg some (evalPePoolPixel_read_congr (cin := cin) (hCoutEq ▸ hch)
        (fun c hc y hy x hx => by simp only [hc, hy, hx, and_self, ↓reduceIte]))) hWr

private theorem stepNePool_eq_decode_and_micro {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNePool info ws st = .ok st') :
    ∃ op, decodeNePoolOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepNePool at hStep; unfold decodeNePoolOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨cin, hin, win, cout, hout, wout⟩
  refine step_dec_bind_ fun pCfg => ?_; rcases pCfg with ⟨kh, kw, sy, sx, pt, pl⟩
  refine step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
    step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
    step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
    step_dec_bind_ fun th => step_dec_src2Cfg <| step_dec_bind_ fun kind =>
    step_dec_bind fun src hSrc => step_dec_bind fun dst hDst => step_dec_bind_ fun _ =>
    step_dec_bind fun srcStage? hSS => step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq⟩ := decodePePoolDims_pos hDims
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  obtain ⟨hSSl2, hSSlt⟩ := decodePoolSrcStage_props hSS
  obtain ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?, rfl,
    ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  exact micro_finish_singleSrc_step
    (mkOut := fun readOpt ch oy ox =>
      if ch < cout ∧ oy < hout ∧ ox < wout then
        some (evalNePoolPixel hin win kh kw sy sx pt pl kind (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox)
      else none)
    (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)
    hRd hAll hsDst hcout0 hhout0 hwout0 hDSl2
    (fun hDt => stage_disj_dst_l2 (by simpa only [poolL2Accesses, l2AccessOfRegion, hDt, Option.toList_some, Option.toList_none] using hL2))
    (fun ch hch oy hoy ox hox => by
      simp only [hch, hoy, hox, and_self, ↓reduceIte]
      exact congrArg some (evalNePoolPixel_read_congr (cin := cin) (hCoutEq ▸ hch)
        (fun c hc y hy x hx => by simp only [hc, hy, hx, and_self, ↓reduceIte]))) hWr

private theorem stepPeReduce_eq_decode_and_micro {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepPeReduce info ws st = .ok st') :
    ∃ op, decodePeReduceOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepPeReduce at hStep; unfold decodePeReduceOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨sN, sC, sH, sD, w⟩
  refine step_dec_bind_ fun _ => step_dec_ite_unsup fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ =>
    step_dec_ite_unsup fun _ => step_dec_bind_ fun th => step_dec_bind_ fun peK => step_dec_src2Cfg <|
    step_dec_bind_ fun kind => step_dec_bind fun src hSrc => step_dec_bind fun dst hDst => step_dec_ite2_err <|
    step_dec_bind fun srcStage? hSS => step_dec_peRed_dstStage fun dstStage? hDSl2 hDSlt =>
    step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hsN0, hsC0, hsH0, hsD0, hw0⟩ := decodePeReduceDims_pos hDims
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodePeRedSrcPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodePeRedDstPort_props hDst
  obtain ⟨hSSl2, hSSlt⟩ := decodePeRedSrcStage_props hSS
  refine ⟨.peReduce sN sC sH sD w kind src dst srcStage? dstStage?, rfl,
    ⟨hsN0, hsC0, hsH0, hsD0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readOpt (nc hd x : Nat) : Option UInt16 :=
    if nc < sN * sC ∧ hd < sH * sD ∧ x < w then
      srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none
    else none
  have hAllEq : (!allCoords (sN * sC) (sH * sD) w (fun nc hd x => (readOpt nc hd x).isSome)) = false := by
    have h5 : (!allCoords (sN * sC) (sH * sD) w (fun nc hd x => (srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none).isSome)) = false := by
      rw [← allCoords_5d_eq (f := fun n c h d x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome)]; exact hAll
    exact allCoords_guarded_false h5
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  let vMicro (n c : Nat) : Option UInt16 :=
    if n < sN ∧ c < sC then
      some (evalPeReduceCell sH sD w kind fun h d x => (readOpt (n * sC + c) (h * sD + d) x).getD 0x0000)
    else none
  have hOutValEq : ∀ n < sN, ∀ c < sC,
      vMicro n c = some (evalPeReduceCell sH sD w kind fun h d x =>
        (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000) := by
    intro n hn c hc
    simp only [vMicro, hn, hc, and_self, ↓reduceIte]
    refine congrArg some (evalPeReduceCell_read_congr fun h hh d hd x hx => ?_)
    have hncLt := mul_add_lt_mul hn hc
    have hhdLt := mul_add_lt_mul hh hd
    simp only [readOpt, hncLt, hhdLt, hx, and_self, ↓reduceIte,
      mul_add_div hc, mul_add_mod hc, mul_add_div hd, mul_add_mod hd]
  let sem2 := mkTaskSem
    (fun t' s => match s.prog.readBuf src.target with | .error _ => .error microOpErr | .ok b => (
      let r nc hd x := if nc < sN * sC ∧ hd < sH * sD ∧ x < w then b.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none else none
      if !allCoords (sN * sC) (sH * sD) w (fun nc hd x => (r nc hd x).isSome) then .error microOpErr
      else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }, src1Buf := fun k => if k == t' then some r else s.src1Buf k }))
    (fun _ s => .ok s)
    (fun t' s => match s.src1Buf t' with | none => .error microOpErr | some r => (
      let outVal n c := if n < sN ∧ c < sC then some (evalPeReduceCell sH sD w kind fun h d x => (r (n * sC + c) (h * sD + d) x).getD 0x0000) else none
      match dst.target with
      | .l2 => .ok { s with prog := { s.prog with l2 := writePeRedDstRegion s.prog.l2 dst sN sC (dst.extent sN sC) outVal } }
      | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun k => if k == t' then some (fun n c _ => outVal n c) else s.resBuf k }))
    (fun t' s => match dst.target with | .l2 => .ok s | _ => match s.resBuf t' with | none => .error microOpErr | some outVal3 => (
      match s.prog.writePeRedBuf dst sN sC (fun n c => outVal3 n c 0) with | .error _ => .error microOpErr | .ok prog' => .ok { s with prog := prog' }))
  rw [evalMicroTrace_congr_task (sem2 := sem2) (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)]
  exact micro_finish_gen (sem := sem2) (t := t) (mst1 := mst1) (mst2 := mst1) (st1 := st1)
    (dstTarget := dst.target) (dstStage? := dstStage?) (preStages := srcStage?.toList)
    (writeL2 := fun l2 => writePeRedDstRegion l2 dst sN sC (dst.extent sN sC) vMicro)
    (resVal := fun n c _ => vMicro n c)
    (writeNonL2 := fun _ prog outVal3 => prog.writePeRedBuf dst sN sC (fun n c => outVal3 n c 0))
    (by dsimp only [sem2, mkTaskSem]; rw [hRd]; dsimp only [readOpt] at hAllEq; simp only [hAllEq, Bool.false_eq_true, ↓reduceIte]; rfl)
    rfl rfl hDSl2
    (by dsimp only [sem2, mkTaskSem, mst1, microStepC_gen]; simp only [BEq.refl, ↓reduceIte]; cases dst.target <;> rfl)
    (fun s p h => by dsimp only [sem2, mkTaskSem]; cases hDt : dst.target with | l2 => rfl | inputSurf _ _ | outputSurf _ _ | scratch _ => obtain ⟨h1, h2⟩ := h (by rw [hDt]; intro h0; cases h0); simp only [h1, h2, microStepROk])
    (fun hDt => by
      unfold ProgState.writePeRedBuf at hWr; rw [hDt] at hWr
      simp only [Except.ok.injEq] at hWr; subst hWr
      rw [writePeRedDstRegion_val_congr _ _ _ _ _ hsN0 hsC0 hOutValEq,
          ← writePeRedDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hsN0 hsC0
            (stage_disj_dst_l2 (by simpa only [hDt] using hL2))])
    (fun hNe =>
      writeNonL2_finish (fun prog => prog.writePeRedBuf dst sN sC vMicro)
        ((writePeRedBuf_val_congr mst.prog dst sN sC hsN0 hsC0 hOutValEq).trans hWr)
        (fun l2' => writePeRedBuf_with_l2 mst.prog l2' hNe sN sC vMicro)
        (writePeRedBuf_nonL2_l2 hNe hWr))

private theorem stepNeChannelReduce_eq_decode_and_micro {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeChannelReduce info ws st = .ok st') :
    ∃ op, decodeNeChannelReduceOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepNeChannelReduce at hStep; unfold decodeNeChannelReduceOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨cin, h, w⟩
  refine step_dec_bind_ fun _ => step_dec_ite_unsup fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ =>
    step_dec_ite_err fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ =>
    step_dec_ite_unsup fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
    step_dec_bind_ fun th => step_dec_src2Cfg <| step_dec_bind_ fun kind =>
    step_dec_bind fun src hSrc => step_dec_bind fun dst hDst => step_dec_bind_ fun _ =>
    step_dec_bind fun srcStage? hSS => step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hcin0, hh0, hw0⟩ := decodeNeChannelReduceDims_pos hDims
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  obtain ⟨hSSl2, _, hSSlt⟩ := decodeSrcStage_props hSS
  obtain ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.neChannelReduce cin h w kind src dst srcStage? dstStage?, rfl,
    ⟨hcin0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  exact micro_finish_singleSrc_step
    (mkOut := fun readOpt ch oy ox =>
      if ch < 1 ∧ oy < h ∧ ox < w then
        some (evalNeChannelReducePixel cin kind (fun c y x => (readOpt c y x).getD 0x0000) oy ox)
      else none)
    (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)
    hRd hAll hsDst Nat.zero_lt_one hh0 hw0 hDSl2
    (fun hDt => stage_disj_dst_l2 (by simpa only [poolL2Accesses, l2AccessOfRegion, hDt, Option.toList_some, Option.toList_none] using hL2))
    (fun ch hch oy hoy ox hox => by
      simp only [hch, hoy, hox, and_self, ↓reduceIte]
      exact congrArg some (evalNeChannelReducePixel_read_congr
        (fun c hc => by simp only [hc, hoy, hox, and_self, ↓reduceIte]))) hWr

private theorem stepNeView_eq_decode_and_micro {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeView info ws st = .ok st') :
    ∃ op, decodeNeViewOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepNeView at hStep; unfold decodeNeViewOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨batchN, c, h, w⟩
  refine step_dec_bind_ fun th => step_dec_bind_ fun ctrl => step_dec_src2Cfg <|
    step_dec_bind fun src hSrc => step_dec_bind fun dst hDst => step_dec_bind_ fun _ =>
    step_dec_bind fun srcStage? hSS => step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hb0, hc0, hh0, hw0⟩ := decodeNeViewDims_pos hDims
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodeNeViewSrcPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodeNeViewDstPort_props hDst
  obtain ⟨hSSl2, hSSlt⟩ := decodeNeViewSrcStage_props hSS
  obtain ⟨hDSl2, hDSlt⟩ := decodeNeViewDstStage_props hDS
  refine ⟨.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?, rfl,
    ⟨hb0, hc0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readOpt (nc y x : Nat) : Option UInt16 :=
    if nc < batchN * c ∧ y < h ∧ x < w then
      srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none
    else none
  have hAllEq : (!allCoords (batchN * c) h w (fun nc y x => (readOpt nc y x).isSome)) = false := by
    have h4 : (!allCoords (batchN * c) h w (fun nc y x => (srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none).isSome)) = false := by
      rw [← allCoords_4d_eq batchN c h w (f := fun ni ch y x => (srcBuf.getD (src.offset ni ch y x / 2) none).isSome)]; exact hAll
    exact allCoords_guarded_false h4
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  let outC := (if ctrl.transposeCW then (w, c) else (c, w)).1
  let outW := (if ctrl.transposeCW then (w, c) else (c, w)).2
  let vMicro (ni oc y ox : Nat) : Option UInt16 :=
    if ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW then
      let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
      (readOpt (ni * c + ic) y ix).map neNorm
    else none
  have hValRead : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW,
      vMicro ni oc y ox =
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) := by
    intro ni hni oc hoc y hy ox hox
    simp only [vMicro, hni, hoc, hy, hox, and_self, ↓reduceIte]
    cases htcw : ctrl.transposeCW <;> simp only [outC, outW, htcw, Bool.false_eq_true, ↓reduceIte] at hoc hox ⊢
    · simp only [readOpt, mul_add_lt_mul hni hoc, hy, hox, and_self, ↓reduceIte, mul_add_div hoc, mul_add_mod hoc]
    · simp only [readOpt, mul_add_lt_mul hni hox, hy, hoc, and_self, ↓reduceIte, mul_add_div hox, mul_add_mod hox]
  let sem2 := mkTaskSem
    (fun t' s => match s.prog.readBuf src.target with | .error _ => .error microOpErr | .ok b => (
      let r nc y x := if nc < batchN * c ∧ y < h ∧ x < w then b.getD (src.offset (nc / c) (nc % c) y x / 2) none else none
      if !allCoords (batchN * c) h w (fun nc y x => (r nc y x).isSome) then .error microOpErr
      else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }, src1Buf := fun k => if k == t' then some r else s.src1Buf k }))
    (fun _ s => .ok s)
    (fun t' s => match s.src1Buf t' with | none => .error microOpErr | some r => (
      let outVal ni oc y ox := if ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW then let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox); (r (ni * c + ic) y ix).map neNorm else none
      match dst.target with
      | .l2 => .ok { s with prog := { s.prog with l2 := writeNeViewDstRegion s.prog.l2 dst batchN outC h outW (dst.extent batchN outC h outW) outVal } }
      | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun k => if k == t' then some (fun noc y ox => outVal (noc / outC) (noc % outC) y ox) else s.resBuf k }))
    (fun t' s => match dst.target with | .l2 => .ok s | _ => match s.resBuf t' with | none => .error microOpErr | some outVal3 => (
      match s.prog.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => outVal3 (ni * outC + oc) y ox) with | .error _ => .error microOpErr | .ok prog' => .ok { s with prog := prog' }))
  rw [evalMicroTrace_congr_task (sem2 := sem2) (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)]
  exact micro_finish_gen (sem := sem2) (t := t) (mst1 := mst1) (mst2 := mst1) (st1 := st1)
    (dstTarget := dst.target) (dstStage? := dstStage?) (preStages := srcStage?.toList)
    (writeL2 := fun l2 => writeNeViewDstRegion l2 dst batchN outC h outW (dst.extent batchN outC h outW) vMicro)
    (resVal := fun noc y ox => vMicro (noc / outC) (noc % outC) y ox)
    (writeNonL2 := fun _ prog outVal3 => prog.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => outVal3 (ni * outC + oc) y ox))
    (by dsimp only [sem2, mkTaskSem]; rw [hRd]; dsimp only [readOpt] at hAllEq; simp only [hAllEq, Bool.false_eq_true, ↓reduceIte]; rfl)
    rfl rfl hDSl2
    (by dsimp only [sem2, mkTaskSem, mst1, outC, outW, microStepC_gen]; simp only [BEq.refl, ↓reduceIte]; cases dst.target <;> rfl)
    (fun s p h => by dsimp only [sem2, mkTaskSem, outC, outW]; cases hDt : dst.target with | l2 => rfl | inputSurf _ _ | outputSurf _ _ | scratch _ => obtain ⟨h1, h2⟩ := h (by rw [hDt]; intro h0; cases h0); dsimp only [outC, outW] at h1 h2; simp only [h1, h2, microStepROk])
    (fun hDt => by
      unfold ProgState.writeNeViewBuf at hWr; rw [hDt] at hWr
      cases hWr
      have hCong := writeNeViewDstRegion_val_congr (poisonRanges mst.prog.l2 srcStage?.toList) dst batchN outC h outW (dst.extent batchN outC h outW) hValRead
      have hComm := writeNeViewDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst
        (val := fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox); (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm)
        (stage_disj_dst_l2 (by simpa only [neViewL2Accesses, outC, outW, hDt] using hL2))
      dsimp only [outC, outW] at hCong hComm
      exact congrArg (fun l => { mst.prog with l2 := l }) (hCong.trans hComm.symm))
    (fun hNe =>
      writeNonL2_finish (fun prog => prog.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => vMicro ((ni * outC + oc) / outC) ((ni * outC + oc) % outC) y ox))
        ((writeNeViewBuf_val_congr mst.prog dst batchN outC h outW fun ni hni oc hoc y hy ox hox => by
          rw [mul_add_div hoc, mul_add_mod hoc]; exact hValRead ni hni oc hoc y hy ox hox).trans hWr)
        (fun l2' => writeNeViewBuf_with_l2 mst.prog l2' hNe batchN outC h outW _)
        (writeNeViewBuf_nonL2_l2 hNe hWr))

private theorem stepNeMatmul_eq_decode_and_micro {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeMatmul info totalTasks taskId ws st = .ok st') :
    ∃ op, decodeNeMatmulOp info totalTasks taskId ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧ mst'.prog = st' := by
  unfold stepNeMatmul at hStep; unfold decodeNeMatmulOp; revert hStep
  refine step_dec_find_fail (fun _ _ h => by cases h) <| step_dec_find_fail (fun _ _ h => by cases h) <|
    step_dec_bind fun pDims hDims => ?_; rcases pDims with ⟨b, m, k, n⟩
  refine step_dec_bind_ fun ctrl => step_dec_src2Cfg <| step_dec_bind fun kern hKern =>
    step_dec_bind fun src hSrc => step_dec_bind fun dst hDst => step_dec_bind_ fun _ =>
    step_dec_bind fun srcStage? hSS => step_dec_bind fun dstStage? hDS => step_dec_bind fun _ hL2 => ?_
  intro hStep
  obtain ⟨hb0, hm0, hk0, hn0⟩ := decodeNeMatmulDims_pos hDims
  obtain ⟨hsKern, hKernNoOut⟩ := decodeNeMatmulKernPort_props hKern
  obtain ⟨hsSrc, hSrcNoOut⟩ := decodeNeMatmulSrcPort_props hSrc
  obtain ⟨hsDst, hDstNoIn⟩ := decodeNeMatmulDstPort_props hDst
  obtain ⟨hSSl2, hSSlt⟩ := decodeNeMatmulSrcStage_props hSS
  obtain ⟨hDSl2, hDSlt⟩ := decodeNeMatmulDstStage_props hDS
  refine ⟨.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?, rfl,
    ⟨hb0, hm0, hk0, hn0, hsKern, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hKernNoOut, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨kernBuf, hRdK, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAllA, hStep⟩ := ex_ite_err hStep
  obtain ⟨srcBuf, hRdS, hStep⟩ := ex_bind_mf hStep
  obtain ⟨hAllB, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readA (bi mi ki : Nat) : Option UInt16 :=
    if bi < b ∧ mi < m ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none
  let readB (bi ki ni : Nat) : Option UInt16 :=
    if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun idx => if idx == t then some readB else mst.src1Buf idx
    src2Buf := fun idx => if idx == t then some readA else mst.src2Buf idx }
  let vMicro (bi mi ni : Nat) : Option UInt16 :=
    if bi < b ∧ mi < m ∧ ni < n then
      some (evalNeMatmulCell k ctrl.scaleBits
        (fun ki => (readA bi mi ki).getD 0x0000) (fun ki => (readB bi ki ni).getD 0x0000))
    else none
  have hOutValEq : ∀ bi < b, ∀ mi < m, ∀ ni < n,
      vMicro bi mi ni =
        some (evalNeMatmulCell k ctrl.scaleBits
          (fun ki => (kernBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
          (fun ki => (srcBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000)) := by
    intro bi hbi mi hmi ni hni
    simp only [vMicro, hbi, hmi, hni, and_self, ↓reduceIte]
    exact congrArg some (evalNeMatmulCell_read_congr
      (fun ki hki => by simp only [readA, hbi, hmi, hki, and_self, ↓reduceIte])
      (fun ki hki => by simp only [readB, hbi, hki, hni, and_self, ↓reduceIte]))
  let sem2 := mkTaskSem
    (fun t' s => match s.prog.readBuf kern.target with | .error _ => .error microOpErr | .ok kb => (
      let rA bi mi ki := if bi < b ∧ mi < m ∧ ki < k then kb.getD (kern.offset bi mi ki / 2) none else none
      if !allCoords b m k (fun bi mi ki => (rA bi mi ki).isSome) then .error microOpErr
      else match s.prog.readBuf src.target with | .error _ => .error microOpErr | .ok sb => (
        let rB bi ki ni := if bi < b ∧ ki < k ∧ ni < n then sb.getD (src.offset bi ki ni / 2) none else none
        if !allCoords b k n (fun bi ki ni => (rB bi ki ni).isSome) then .error microOpErr
        else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }, src1Buf := fun i => if i == t' then some rB else s.src1Buf i, src2Buf := fun i => if i == t' then some rA else s.src2Buf i })))
    (fun _ s => .ok s)
    (fun t' s => match s.src1Buf t', s.src2Buf t' with
      | some rB, some rA =>
        let outVal bi mi ni := if bi < b ∧ mi < m ∧ ni < n then some (evalNeMatmulCell k ctrl.scaleBits (fun ki => (rA bi mi ki).getD 0x0000) (fun ki => (rB bi ki ni).getD 0x0000)) else none
        match dst.target with
        | .l2 => .ok { s with prog := { s.prog with l2 := writeNeMatmulDstRegion s.prog.l2 dst b m n (dst.extent b m n) outVal } }
        | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun i => if i == t' then some outVal else s.resBuf i }
      | _, _ => .error microOpErr)
    (fun t' s => match dst.target with | .l2 => .ok s | _ => match s.resBuf t' with | none => .error microOpErr | some outVal => (
      match s.prog.writeNeMatmulBuf dst b m n outVal with | .error _ => .error microOpErr | .ok prog' => .ok { s with prog := prog' }))
  rw [evalMicroTrace_congr_task (sem2 := sem2) (fun m s hm => by unfold machineMicroStep; rw [hm, hOps]; cases m <;> rfl)]
  exact micro_finish_gen (sem := sem2) (t := t) (mst1 := mst1) (mst2 := mst1) (st1 := st1)
    (dstTarget := dst.target) (dstStage? := dstStage?) (preStages := srcStage?.toList)
    (writeL2 := fun l2 => writeNeMatmulDstRegion l2 dst b m n (dst.extent b m n) vMicro)
    (resVal := vMicro)
    (writeNonL2 := fun _ prog outVal => prog.writeNeMatmulBuf dst b m n outVal)
    (by dsimp only [sem2, mkTaskSem]; rw [hRdK]; simp only [allCoords_guarded_false hAllA, Bool.false_eq_true, ↓reduceIte]; rw [hRdS]; simp only [allCoords_guarded_false hAllB, Bool.false_eq_true, ↓reduceIte]; rfl)
    rfl rfl hDSl2
    (by dsimp only [sem2, mkTaskSem, mst1, microStepC_gen]; simp only [BEq.refl, ↓reduceIte]; cases dst.target <;> rfl)
    (fun s p h => by dsimp only [sem2, mkTaskSem]; cases hDt : dst.target with | l2 => rfl | inputSurf _ _ | outputSurf _ _ | scratch _ => obtain ⟨h1, h2⟩ := h (by rw [hDt]; intro h0; cases h0); simp only [h1, h2, microStepROk])
    (fun hDt => by
      unfold ProgState.writeNeMatmulBuf at hWr; rw [hDt] at hWr; cases hWr
      rw [writeNeMatmulDstRegion_val_congr _ _ _ _ _ _ hOutValEq,
          ← writeNeMatmulDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst
            (stage_disj_dst_l2 (by simpa only [neMatmulL2Accesses, hDt] using hL2))])
    (fun hNe =>
      writeNonL2_finish (fun prog => prog.writeNeMatmulBuf dst b m n vMicro)
        ((writeNeMatmulBuf_val_congr mst.prog dst b m n hOutValEq).trans hWr)
        (fun l2' => writeNeMatmulBuf_with_l2 mst.prog l2' hNe b m n vMicro)
        (writeNeMatmulBuf_nonL2_l2 hNe hWr))

private theorem stepTask_eq_decode_and_micro
    {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st') :
    ∃ op, decodeTaskOp hwx info totalTasks taskId task = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepTask at hStep; unfold decodeTaskOp; revert hStep
  refine step_dec_ite_err fun _ => ?_
  cases hCl : classifyTask task with
  | neConv => intro hStep; exact stepNeConv_eq_decode_and_micro hStep
  | neView => intro hStep; exact stepNeView_eq_decode_and_micro hStep
  | neMatmul => intro hStep; exact stepNeMatmul_eq_decode_and_micro hStep
  | pePool => intro hStep; exact stepPePool_eq_decode_and_micro hStep
  | peReduce => intro hStep; exact stepPeReduce_eq_decode_and_micro hStep
  | nePool => intro hStep; exact stepNePool_eq_decode_and_micro hStep
  | neChannelReduce => intro hStep; exact stepNeChannelReduce_eq_decode_and_micro hStep
  | unknown => intro hStep; cases hStep
  | neAct =>
    refine step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
      step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
      step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
      step_dec_bind_ fun _ => step_dec_bind_ fun noShift => step_dec_bind_ fun relu =>
      step_dec_bind_ fun lut => step_dec_ite_unsup fun _ =>
      step_dec_bind_ fun _ => step_dec_bind_ fun neScaleVal =>
      step_dec_ite_branch (fun _ => step_dec_ite_unsup fun _ => step_dec_ite_unsup fun _ => stepOneSrc_eq_decode_and_micro)
        (fun _ => step_dec_ite_branch (fun _ => step_dec_ite_unsup fun _ => step_dec_ite_unsup fun _ => stepOneSrc_eq_decode_and_micro)
          (fun _ => step_dec_ite_branch
            (fun _ => step_dec_ite_unsup fun _ => step_dec_bind_ fun tbl =>
              step_dec_ite_branch (fun _ => stepOneSrc_eq_decode_and_micro)
                (fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ =>
                  step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_unsup fun _ => stepOneSrc_eq_decode_and_micro))
            (fun _ h => by cases h)))
  | peOp =>
    refine step_dec_bind_ fun _ => step_dec_bind_ fun mode =>
      step_dec_ite_branch (fun _ => stepTwoSrc_eq_decode_and_micro)
        (fun _ => step_dec_ite_branch (fun _ h => by cases h) (fun _ hStep => ?_))
    cases hpo : task.writes.find? (·.byteAddr == regPeOp) with
    | none =>
      simp only [hpo] at hStep ⊢; revert hStep
      exact step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_bind_ fun _ => step_dec_ite_err fun _ => stepOneSrc_eq_decode_and_micro
    | some w =>
      simp only [hpo] at hStep ⊢; revert hStep
      exact step_dec_ite_branch (fun _ => stepOneSrc_eq_decode_and_micro)
        (fun _ => step_dec_ite_branch (fun _ => stepOneSrc_eq_decode_and_micro) (fun _ h => by cases h))

-- ============================================================================
-- 2. Program-Level Sequential Refinement
-- ============================================================================

private theorem evalMicroTrace_append_mf {σ : Type} (sem : MicroOp → σ → Except String σ)
    (tr1 tr2 : List MicroOp) (s : σ) :
    evalMicroTrace sem (tr1 ++ tr2) s = (evalMicroTrace sem tr1 s >>= evalMicroTrace sem tr2) := by
  induction tr1 generalizing s with
  | nil => rfl
  | cons m ms ih => simp only [List.cons_append, evalMicroTrace]; cases sem m s with | error _ => rfl | ok s' => exact ih s'

private theorem add_succ_eq_succ_add (a b : Nat) : a + (b + 1) = (a + 1) + b :=
  (Nat.add_assoc a b 1).symm.trans ((Nat.add_right_comm a b 1).trans rfl)

private theorem runTasksFrom_to_decode_and_micro
    (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (taskId : Nat) (ts : List DecodedTask) (st stFinal : ProgState),
      runTasksFrom hwx info totalTasks taskId ts st = .ok stFinal →
      ∃ (opList : List DecodedTaskOp) (hLen : opList.length = ts.length),
        decodeProgramOpsFrom hwx info totalTasks taskId ts = .ok opList ∧
        (∀ k (hk : k < ts.length),
          decodeTaskOp hwx info totalTasks (taskId + k) ts[k] = .ok (opList[k]'(hLen ▸ hk)) ∧
          DecodedTaskOpWf (opList[k]'(hLen ▸ hk))) ∧
        (∀ (ops : Array DecodedTaskOp) (mst : MicroProgState),
          (∀ k (hk : k < ts.length), ops[taskId + k]? = some (opList[k]'(hLen ▸ hk))) →
          mst.prog = st →
          ∃ mst', evalMicroTrace (machineMicroStep ops)
              ((List.range ts.length).flatMap fun k => [.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)])
              mst = .ok mst' ∧ mst'.prog = stFinal) := by
  intro taskId ts
  induction ts generalizing taskId with
  | nil =>
    intro st stFinal hRun; simp only [runTasksFrom, Except.ok.injEq] at hRun; subst hRun
    exact ⟨[], rfl, rfl, (fun _ hk => by cases hk), (fun _ mst _ hProg => ⟨mst, rfl, hProg⟩)⟩
  | cons t rest ih =>
    intro st stFinal hRun; unfold runTasksFrom at hRun
    obtain ⟨st1, hStep, hRest⟩ := ex_bind_mf hRun
    obtain ⟨op, hDecOp, hWf, hMicro1⟩ := stepTask_eq_decode_and_micro hStep
    obtain ⟨opRest, hLenRest, hDecRest, hEachRest, hMicroRest⟩ := ih (taskId + 1) st1 stFinal hRest
    refine ⟨op :: opRest, congrArg Nat.succ hLenRest, ?_, ?_, ?_⟩
    · unfold decodeProgramOpsFrom; rw [hDecOp]; dsimp only [bind, Except.bind]; rw [hDecRest]; rfl
    · intro k hk; cases k with | zero => exact ⟨hDecOp, hWf⟩ | succ k' => rw [add_succ_eq_succ_add]; exact hEachRest k' (Nat.lt_of_succ_lt_succ hk)
    · intro ops mst hOps hProg
      have hOps0 : ops[taskId]? = some op := by simpa only [Nat.add_zero, List.getElem_cons_zero] using hOps 0 (Nat.zero_lt_succ _)
      obtain ⟨mst1, hM1, hProg1⟩ := hMicro1 ops taskId mst hOps0 hProg
      obtain ⟨mstFinal, hMRest, hProgFinal⟩ := hMicroRest ops mst1 (fun k hk => by rw [← add_succ_eq_succ_add]; exact hOps (k + 1) (Nat.succ_lt_succ hk)) hProg1
      have hRangeSplit : (List.range (rest.length + 1)).flatMap (fun k => ([MicroOp.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)])) =
          [.s1 taskId, .s2 taskId, .c taskId, .r taskId] ++
          (List.range rest.length).flatMap (fun k => ([.s1 ((taskId + 1) + k), .s2 ((taskId + 1) + k), .c ((taskId + 1) + k), .r ((taskId + 1) + k)])) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]; simp only [Nat.add_zero]
        exact congrArg (_ ++ ·) (congrArg (fun f => (List.range rest.length).flatMap f) (funext fun k => by rw [add_succ_eq_succ_add]))
      simp only [List.length_cons, hRangeSplit, evalMicroTrace_append_mf, hM1, bind, Except.bind]
      exact ⟨mstFinal, hMRest, hProgFinal⟩

private theorem seqTrace_eq_flatMap_range (n : Nat) :
    seqTrace n = (List.range n).flatMap (fun k => [.s1 (0 + k), .s2 (0 + k), .c (0 + k), .r (0 + k)]) := by
  unfold seqTrace
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [seqTraceAux, ih, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add]

/-- Sequential refinement: if `Machine.runProgram` succeeds with `outSurfs`, then
    `decodeProgramOps` succeeds with well-formed ops and `runProgramConcurrent` along
    `seqTrace tasks.size` returns `.ok outSurfs`. -/
theorem evalMicroTrace_seqTrace_eq_runProgram
    {hwx : ByteArray} {info : HwxInfo} {inputs outSurfs : Array (Machine.Surface UInt16)}
    (hRun : Machine.runProgram hwx info inputs = .ok outSurfs) :
    ∃ (text : ByteArray) (tasks : Array DecodedTask) (ops : Array DecodedTaskOp) (hSz : ops.size = tasks.size),
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      decodeProgramOps hwx info tasks = .ok ops ∧
      (∀ i (hi : i < tasks.size),
        decodeTaskOp hwx info tasks.size i tasks[i] = .ok (ops[i]'(hSz ▸ hi)) ∧
        DecodedTaskOpWf (ops[i]'(hSz ▸ hi))) ∧
      runProgramConcurrent hwx info inputs (seqTrace tasks.size) = .ok outSurfs := by
  unfold Machine.runProgram at hRun
  obtain ⟨text, hText, hRun⟩ := ex_bind_mf hRun
  obtain ⟨tasks, hTasks, hRun⟩ := ex_bind_mf hRun
  obtain ⟨h1, hRun⟩ := ex_ite_prop_err hRun
  obtain ⟨h2, hRun⟩ := ex_ite_err hRun
  obtain ⟨h3, hRun⟩ := ex_ite_err hRun
  obtain ⟨h4, hRun⟩ := ex_ite_err hRun
  obtain ⟨h5, hRun⟩ := ex_ite_err hRun
  obtain ⟨stFinal, hTasksRun, hPure⟩ := ex_bind_mf hRun; cases hPure
  obtain ⟨opList, hLen, hDecFrom, hEach, hMicro⟩ :=
    runTasksFrom_to_decode_and_micro hwx info tasks.size 0 tasks.toList _ stFinal hTasksRun
  have hDecOps : decodeProgramOps hwx info tasks = .ok opList.toArray := by
    unfold decodeProgramOps; rw [hDecFrom]; rfl
  have hSz : opList.toArray.size = tasks.size := by simpa only [List.size_toArray, Array.length_toList] using hLen
  have hOpsAt : ∀ k (hk : k < tasks.toList.length),
      opList.toArray[0 + k]? = some (opList[k]'(hLen ▸ hk)) := fun k hk => by
    have hk' : k < opList.length := hLen ▸ hk
    simp only [Nat.zero_add, List.getElem?_toArray, List.getElem?_eq_getElem hk']
  obtain ⟨mstFinal, hTraceOk, hProgEq⟩ := hMicro opList.toArray (initMicroProgState _) hOpsAt rfl
  refine ⟨text, tasks, opList.toArray, hSz, hText, hTasks, hDecOps, ?_, ?_⟩
  · intro i hi
    simpa only [Nat.zero_add, List.getElem_toArray, Array.getElem_toList] using hEach i hi
  · unfold runProgramConcurrent
    rw [hText]; dsimp only [bind, Except.bind]
    rw [hTasks]; dsimp only [bind, Except.bind]
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]
    rw [hDecOps]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [seqTrace_eq_flatMap_range]
    change (evalMicroTrace (machineMicroStep opList.toArray)
      ((List.range tasks.toList.length).flatMap fun k => [.s1 (0 + k), .s2 (0 + k), .c (0 + k), .r (0 + k)])
      (initMicroProgState _) >>= fun s => .ok (s.prog.outputs.map Prod.snd)) = .ok _
    rw [hTraceOk]; exact congrArg (fun p : ProgState => Except.ok (p.outputs.map Prod.snd)) hProgEq

end Vane.Proofs
