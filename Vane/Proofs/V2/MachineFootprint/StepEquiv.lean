module

public import Vane.Proofs.V2.MachineFootprint.Common

@[expose] public section

/-!
# Sequential Machine-to-MicroOp Refinement

Proves `evalMicroTrace_seqTrace_eq_runProgram`: `Machine.runProgram` factors into
static `decodeProgramOps` followed by evaluating `seqTrace tasks.size` under `machineMicroStep`.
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

private theorem stepOneSrc_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {known : List Nat} {isNeAct : Bool}
    {f : UInt16 → UInt16} {st st' : ProgState}
    (hStep : stepOneSrc info ws known isNeAct f st = .ok st') :
    ∃ op, decodeOneSrcOp info ws known isNeAct f = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepOneSrc at hStep
  unfold decodeOneSrcOp
  cases hkn : ws.find? (fun w => !known.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨c, h, w⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    have hS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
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
          let srcBuf ← st.readBuf src.target
          let read (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords c h w (fun ch y x => (read ch y x).isSome) then
            .error "input element read by the task holds no value"
          let st' ← st.writeBuf dst.target dst.port c h w fun ch y x => (read ch y x).map f
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hS2
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            c h w "source port"
          let dst ← decodeResMemPort info ws c h w "result port"
          checkSrcDstDisjoint src c h w dst c h w "one-source task"
          let srcStage? ← decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
          let dstStage? ← decodeResStage ws isNeAct dst c w th "result port"
          checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?)
          pure (DecodedTaskOp.oneSrc c h w src dst srcStage? dstStage? f)) =
        .ok (.oneSrc c h w src dst srcStage? dstStage? f) := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none =>
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        erw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        erw [hL2]; rfl
      | some s2 =>
        rw [hs2] at hS2Ok
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Ok
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        erw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        erw [hL2]; rfl
    have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hSSl2, hSSne, hSSlt⟩ := decodeSrcStage_props hSS
    have ⟨hDSl2, hDSne, hDSlt⟩ := decodeResStage_props hDS
    refine ⟨.oneSrc c h w src dst srcStage? dstStage? f, hDecOk,
      ⟨hc0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSSne, hDSne,
        hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) =
        allCoords c h w (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) := by
      apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
    have hAllFalse : (!allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      have hValEq : writeRegion (poisonRanges mst.prog.l2 srcStage?.toList) dst.port c h w
          (dst.port.extent c h w) (fun ch y x =>
            if ch < c ∧ y < h ∧ x < w then
              (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).map f
            else none) =
          writeRegion (poisonRanges mst.prog.l2 srcStage?.toList) dst.port c h w
          (dst.port.extent c h w) (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).map f) := by
        apply writeRegion_val_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
      rw [hValEq, ← writeRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hc0 hh0 hw0]
      intro r hr
      cases hsr : srcStage? with
      | none => rw [hsr] at hr; cases hr
      | some r0 =>
        rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
        have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src c h w false).toList)
          (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                 (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
          (a := { range := r, isWrite := true })
          (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true })
          (by simp [oneSrcL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
          (List.mem_cons_self ..) (Or.inl rfl)
        unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      have hValWr : mst.prog.writeBuf dst.target dst.port c h w (fun ch y x =>
          if ch < c ∧ y < h ∧ x < w then
            (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).map f
          else none) = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port c h w (v2 := fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).map f)
          (fun ch hch y hy x hx => by simp [hch, hy, hx]), hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 dst.port c h w (fun ch y x =>
          if ch < c ∧ y < h ∧ x < w then
            (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).map f
          else none)
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← hl2Eq]

private theorem stepTwoSrc_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepTwoSrc info ws st = .ok st') :
    ∃ op, decodeTwoSrcOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepTwoSrc at hStep
  unfold decodeTwoSrcOp
  cases hpo : ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
  | none =>
    simp only [hpo] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
  | some wOp =>
    simp only [hpo] at hStep ⊢
    cases hbo : BinaryOp.ofWord? wOp.value with
    | none =>
      simp only [hbo, unsupported] at hStep
      obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
    | some op =>
      simp only [hbo] at hStep ⊢
      dsimp only [pure, Except.pure, bind, Except.bind] at hStep ⊢
      cases hkn : ws.find? (fun w => !binaryRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    cases hStep
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨c, h, w⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    obtain ⟨bcast, hBc, hStep⟩ := ex_bind_mf hStep
    rw [hBc]; dsimp only [bind, Except.bind]
    obtain ⟨⟨c1, h1, w1⟩, hD1, hStep⟩ := ex_bind_mf hStep
    rw [hD1]; dsimp only [bind, Except.bind]
    obtain ⟨⟨c2, h2, w2⟩, hD2, hStep⟩ := ex_bind_mf hStep
    rw [hD2]; dsimp only [bind, Except.bind]
    obtain ⟨src1, hSrc1, hStep⟩ := ex_bind_mf hStep
    rw [hSrc1]; dsimp only [bind, Except.bind]
    obtain ⟨src2, hSrc2, hStep⟩ := ex_bind_mf hStep
    rw [hSrc2]; dsimp only [bind, Except.bind]
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    rw [hDst]; dsimp only [bind, Except.bind]
    obtain ⟨⟨⟩, hSD1, hStep⟩ := ex_bind_mf hStep
    rw [hSD1]; dsimp only [bind, Except.bind]
    obtain ⟨⟨⟩, hSD2, hStep⟩ := ex_bind_mf hStep
    rw [hSD2]; dsimp only [bind, Except.bind]
    obtain ⟨src1Stage?, hSS1, hStep⟩ := ex_bind_mf hStep
    rw [hSS1]; dsimp only [bind, Except.bind]
    obtain ⟨src2Stage?, hSS2, hStep⟩ := ex_bind_mf hStep
    rw [hSS2]; dsimp only [bind, Except.bind]
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    rw [hDS]; dsimp only [bind, Except.bind]
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    rw [hL2]; dsimp only [bind, Except.bind]
    have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
    have ⟨hc1, hh1, hw1⟩ := srcDims_cases hD1
    have ⟨hc2, hh2, hw2⟩ := srcDims_cases hD2
    have ⟨hsSrc1, hS1NoOut⟩ := decodeSrcMemPort_props hSrc1
    have ⟨hsSrc2, hS2NoOut⟩ := decodeSrcMemPort_props hSrc2
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hS1l2, _, hS1lt⟩ := decodeSrcStage_props hSS1
    have ⟨hS2l2, _, hS2lt⟩ := decodeSrcStage_props hSS2
    have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
    refine ⟨.twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? op, rfl,
      ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
        hS1l2, hS2l2, hDSl2, hS1lt, hS2lt, hDSlt, hS1NoOut, hS2NoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨buf1, hRd1, hStep⟩ := ex_bind_mf hStep
    obtain ⟨buf2, hRd2, hStep⟩ := ex_bind_mf hStep
    dsimp only at hStep
    have hAll : (!allCoords c h w (fun ch y x =>
        (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome &&
        (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = false := by
      by_cases hA : (!allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome &&
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = true
      · simp only [hA, ↓reduceIte] at hStep; cases hStep
      · cases hB : (!allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome &&
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome))
        · rfl
        · exact absurd hB hA
    simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    rw [allCoords_and] at hAll
    have hAllBoth : allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome) = true ∧
        allCoords c h w (fun ch y x =>
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome) = true := by
      cases hA1 : allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome) <;>
      cases hA2 : allCoords c h w (fun ch y x =>
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome) <;>
      simp_all
    have hA1False : (!allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then
          buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
         else none).isSome)) = false := by
      have hEq : allCoords c h w (fun ch y x =>
          (if ch < c ∧ y < h ∧ x < w then
            buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
           else none).isSome) = true := by
        rw [← hAllBoth.1]; apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
      rw [hEq]; rfl
    have hRd2After : ({ mst.prog with l2 := poisonRanges mst.prog.l2 src1Stage?.toList }).readBuf src2.target =
        .ok (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2) := by
      cases ht2 : src2.target with
      | l2 => rfl
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        simp only [ht2, ProgState.readBuf] at hRd2 ⊢; exact hRd2
    have hBuf2Eq : ∀ ch < c, ∀ y < h, ∀ x < w,
        (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
          (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none =
        buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none := by
      intro ch hch y hy x hx
      cases ht2 : src2.target with
      | l2 =>
        rw [ht2] at hRd2; simp only [ProgState.readBuf, Except.ok.injEq] at hRd2; subst hRd2
        have hch2 := bcastIdx_lt hc0 hc2 hch
        have hy2 := bcastIdx_lt hh0 hh2 hy
        have hx2 := bcastIdx_lt hw0 hw2 hx
        have hev := mf_port_offset_even hsSrc2 (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x)
        have ⟨hlo, hhi⟩ := mf_port_offset_in_extent hsSrc2 hch2 hy2 hx2
        apply poisonRanges_getD_outside
        intro r hr
        cases hsr : src1Stage? with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
            (l2 := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false } ::
                   ((src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                    (l2AccessOfRegion dst c h w true).toList ++
                    (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
            (a := { range := r, isWrite := true })
            (b := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, ht2, List.append_assoc])
            (List.mem_cons_self ..) (Or.inl rfl)
          dsimp only at hd hlo hhi
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          omega
      | inputSurf _ _ | outputSurf _ _ | scratch _ => rfl
    have hA2False : (!allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then
          (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
            (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
         else none).isSome)) = false := by
      have hEq : allCoords c h w (fun ch y x =>
          (if ch < c ∧ y < h ∧ x < w then
            (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
              (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
           else none).isSome) = true := by
        rw [← hAllBoth.2]; apply allCoords_congr; intro ch hch y hy x hx
        simp [hch, hy, hx, hBuf2Eq ch hch y hy x hx]
      rw [hEq]; rfl
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd1,
      hA1False, hRd2After, hA2False, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    have hOutValEq : ∀ ch < c, ∀ y < h, ∀ x < w,
        (if ch < c ∧ y < h ∧ x < w then
          (if ch < c ∧ y < h ∧ x < w then
            buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
           else none).bind fun a =>
          (if ch < c ∧ y < h ∧ x < w then
            (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
              (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
           else none).map fun b => peF16Binary op a b
         else none) =
        (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).bind fun a =>
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).map fun b =>
            peF16Binary op a b := by
      intro ch hch y hy x hx
      simp [hch, hy, hx, hBuf2Eq ch hch y hy x hx]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutValEq, ← poisonRanges_append,
        ← writeRegion_poisonRanges_comm (src1Stage?.toList ++ src2Stage?.toList) mst.prog.l2 hsDst hc0 hh0 hw0]
      intro r hr
      rw [List.mem_append] at hr
      rcases hr with hr1 | hr2
      · cases hsr : src1Stage? with
        | none => rw [hsr] at hr1; cases hr1
        | some r0 =>
          rw [hsr] at hr1; simp only [Option.toList_some, List.mem_singleton] at hr1; subst hr1
          have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
            (l2 := (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
                   (src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                   ({ range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                    (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
            (a := { range := r, isWrite := true })
            (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
            (by simp) (Or.inl rfl)
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          exact hd
      · cases hsr : src2Stage? with
        | none => rw [hsr] at hr2; cases hr2
        | some r0 =>
          rw [hsr] at hr2; simp only [Option.toList_some, List.mem_singleton] at hr2; subst hr2
          have hd := checkIntraTaskL2_pairs hL2
            (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList ++
                   (src1Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                   (l2AccessOfRegion src2 c2 h2 w2 false).toList)
            (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                   (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
            (a := { range := r, isWrite := true })
            (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
            (List.mem_cons_self ..) (Or.inl rfl)
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      let vOut : Nat → Nat → Nat → Option UInt16 := fun ch y x =>
        if ch < c ∧ y < h ∧ x < w then
          (if ch < c ∧ y < h ∧ x < w then
            buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
           else none).bind fun a =>
          (if ch < c ∧ y < h ∧ x < w then
            (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
              (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
           else none).map fun b => peF16Binary op a b
         else none
      have hValWr : mst.prog.writeBuf dst.target dst.port c h w vOut = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port c h w hOutValEq, hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges (poisonRanges mst.prog.l2 src1Stage?.toList) src2Stage?.toList) dstStage?.toList)
        hNeL2 dst.port c h w vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
      rw [hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← poisonRanges_append, ← hl2Eq]
      simp only [List.append_assoc]

private theorem stepNeConv_eq_decode_and_micro
    {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeConv hwx info totalTasks taskId ws st = .ok st') :
    ∃ op, decodeNeConvOp hwx info totalTasks taskId ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeConv at hStep
  unfold decodeNeConvOp
  cases hkn : ws.find? (fun w => !neConvRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hStep⟩ := ex_bind_mf hStep
    rw [hCfg]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    have hStepS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
        (do
          let neCom ← reg ws regNeCommon "neCommon"
          if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
             (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
            unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
          let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
          let neTile ← reg ws regNeTile "neTile"
          let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
          let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
          let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
          let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
            | none => pure false
            | some wDw =>
              if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
                unsupported "NE conv dwGroups perGroupIn != 1"
              if cin != cout || cin <= 1 then
                .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
              if ocg != 0 then
                .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
              if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
                .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
              pure true
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw f ocg fat wu
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocg
          let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
            .error "input element read by the task holds no value"
          let cinW := if isDw then 1 else cin
          let taps := kh * kw
          let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 := kern.bias.getD oc 0x0000
          let st' ← st.writeBuf dst.target dst.port cout hout wout fun oc oy ox =>
            some (neConvPostOp kern.relu kern.lut? kern.neScale
              (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hStepS2
    have hS2Rw : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () := hS2Ok
    -- Peel neCommon through checkIntraTaskL2
    obtain ⟨neCom, hNeCom, hStep⟩ := ex_bind_mf hStep
    obtain ⟨kind, hKind, hStep⟩ := ex_bind_mf hStep
    obtain ⟨wide, hWide, hStep⟩ := ex_bind_mf hStep
    have ⟨hKW, hStep⟩ := ex_ite_err hStep
    obtain ⟨fU, hF, hStep⟩ := ex_bind_mf hStep
    obtain ⟨neTile, hNT, hStep⟩ := ex_bind_mf hStep
    obtain ⟨ocgU, hOcg, hStep⟩ := ex_bind_mf hStep
    obtain ⟨fatU, hFat, hStep⟩ := ex_bind_mf hStep
    obtain ⟨wuU, hWu, hStep⟩ := ex_bind_mf hStep
    have hDwMatch : ∃ (isDw : Bool),
        ((ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) = none ∧ isDw = false) ∨
         (∃ wDw pgi,
           ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) = some wDw ∧
           decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn" = .ok pgi ∧
           (pgi != 1) = false ∧
           (cin != cout || cin <= 1) = false ∧
           (ocgU.toNat != 0) = false ∧
           (kh == 1 && kw == 1 && sx == 1 && sy == 1) = false ∧
           isDw = true)) ∧
        (isDw = true → cin = cout) ∧
        (do
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw fU.toNat ocgU.toNat fatU.toNat wuU.toNat
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocgU.toNat
          let dstStage? ← decodeNeConvResStage ws dst fU.toNat effOcg fatU.toNat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
            .error "input element read by the task holds no value"
          let cinW := if isDw then 1 else cin
          let taps := kh * kw
          let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 := kern.bias.getD oc 0x0000
          let st' ← st.writeBuf dst.target dst.port cout hout wout fun oc oy ox =>
            some (neConvPostOp kern.relu kern.lut? kern.neScale
              (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hwdw : ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
      | none =>
        simp only [hwdw] at hStep
        exact ⟨false, Or.inl ⟨rfl, rfl⟩, (fun h => by cases h), hStep⟩
      | some wDw =>
        simp only [hwdw] at hStep
        obtain ⟨pgi, hPgi, hStep⟩ := ex_bind_mf hStep
        have ⟨hPgi1, hStep⟩ := ex_ite_err hStep
        have ⟨hCC, hStep⟩ := ex_ite_err hStep
        have ⟨hOcg0, hStep⟩ := ex_ite_err hStep
        have ⟨h1x1, hStep⟩ := ex_ite_err hStep
        refine ⟨true, Or.inr ⟨wDw, pgi, rfl, hPgi, hPgi1, hCC, hOcg0, h1x1, rfl⟩, ?_, hStep⟩
        intro _
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hCC
        exact hCC.1
    obtain ⟨isDw, hDw, hDwEq, hStep⟩ := hDwMatch
    obtain ⟨kern, hKern, hStep⟩ := ex_bind_mf hStep
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let neCom ← reg ws regNeCommon "neCommon"
          if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
             (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
            unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
          let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
          let neTile ← reg ws regNeTile "neTile"
          let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
          let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
          let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
          let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
            | none => pure false
            | some wDw =>
              if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
                unsupported "NE conv dwGroups perGroupIn != 1"
              if cin != cout || cin <= 1 then
                .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
              if ocg != 0 then
                .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
              if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
                .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
              pure true
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw f ocg fat wu
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocg
          let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?)) =
        .ok (.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?) := by
      have hRest : (do
          let neCom ← reg ws regNeCommon "neCommon"
          if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
             (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
            unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
          let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
          let neTile ← reg ws regNeTile "neTile"
          let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
          let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
          let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
          let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
            | none => pure false
            | some wDw =>
              if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
                unsupported "NE conv dwGroups perGroupIn != 1"
              if cin != cout || cin <= 1 then
                .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
              if ocg != 0 then
                .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
              if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
                .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
              pure true
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw f ocg fat wu
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocg
          let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?)) =
        .ok (.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?) := by
        rw [hNeCom]; dsimp only [bind, Except.bind]
        rw [hKind]; dsimp only [bind, Except.bind]
        rw [hWide]; dsimp only [bind, Except.bind]
        simp only [hKW, Bool.false_eq_true, ↓reduceIte]
        rw [hF]; dsimp only [bind, Except.bind]
        rw [hNT]; dsimp only [bind, Except.bind]
        rw [hOcg]; dsimp only [bind, Except.bind]
        rw [hFat]; dsimp only [bind, Except.bind]
        rw [hWu]; dsimp only [bind, Except.bind]
        rcases hDw with ⟨hwdw, rfl⟩ | ⟨wDw, pgi, hwdw, hPgi, hPgi1, hCC, hOcg0, h1x1, rfl⟩
        · simp only [hwdw]
          dsimp only [pure, Except.pure, bind, Except.bind]
          rw [hKern]; dsimp only [bind, Except.bind]
          rw [hSrc]; dsimp only [bind, Except.bind]
          rw [hDst]; dsimp only [bind, Except.bind]
          rw [hSD]; dsimp only [bind, Except.bind]
          rw [hSS]; dsimp only [bind, Except.bind]
          rw [hDS]; dsimp only [bind, Except.bind]
          rw [hL2]
        · simp only [hwdw]
          rw [hPgi]; dsimp only [bind, Except.bind]
          simp only [hPgi1, hCC, hOcg0, h1x1, Bool.false_eq_true, ↓reduceIte]
          dsimp only [pure, Except.pure, bind, Except.bind]
          rw [hKern]; dsimp only [bind, Except.bind]
          rw [hSrc]; dsimp only [bind, Except.bind]
          rw [hDst]; dsimp only [bind, Except.bind]
          rw [hSD]; dsimp only [bind, Except.bind]
          rw [hSS]; dsimp only [bind, Except.bind]
          rw [hDS]; dsimp only [bind, Except.bind]
          rw [hL2]
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => exact hRest
      | some s2 =>
        rw [hs2] at hS2Rw
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Rw
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hRest
    have ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0⟩ := decodeNeConvDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hSSl2, hSSlt⟩ := decodeNeConvSrcStage_props hSS
    have ⟨hDSl2, hDSlt⟩ := decodeNeConvResStage_props hDS
    refine ⟨.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?,
      hDecOk,
      ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hDwEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
        hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) =
        allCoords cin hin win (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) := by
      apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
    have hAllFalse : (!allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    have hOutValEq : ∀ oc < cout, ∀ oy < hout, ∀ ox < wout,
        (if oc < cout ∧ oy < hout ∧ ox < wout then
          some (neConvPostOp kern.relu kern.lut? kern.neScale
            (evalNeConvPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw
              (fun ch y x => (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).getD 0x0000)
              (fun oc ci tp => kern.weights.getD ((oc * (if isDw then 1 else cin) + ci) * (kh * kw) + tp) 0x0000)
              (fun oc => kern.bias.getD oc 0x0000) oc oy ox))
         else none) =
        some (neConvPostOp kern.relu kern.lut? kern.neScale
          (evalNeConvPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw
            (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
            (fun oc ci tp => kern.weights.getD ((oc * (if isDw then 1 else cin) + ci) * (kh * kw) + tp) 0x0000)
            (fun oc => kern.bias.getD oc 0x0000) oc oy ox)) := by
      intro oc hoc oy hoy ox hox
      simp only [hoc, hoy, hox, and_self, ↓reduceIte]
      congr 2
      apply evalNeConvPixel_read_congr (cin := cin)
      · intro his; rw [hDwEq his]; exact hoc
      · intro his; simp [his]
      · intro ch hch y hy x hx; simp [hch, hy, hx]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutValEq,
        ← writeRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hcout0 hhout0 hwout0]
      intro r hr
      cases hsr : srcStage? with
      | none => rw [hsr] at hr; cases hr
      | some r0 =>
        rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
        have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src cin hin win false).toList)
          (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true } ::
                 (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
          (a := { range := r, isWrite := true })
          (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true })
          (by simp [neConvL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
          (List.mem_cons_self ..) (Or.inl rfl)
        unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      let vOut : Nat → Nat → Nat → Option UInt16 := fun oc oy ox =>
        if oc < cout ∧ oy < hout ∧ ox < wout then
          some (neConvPostOp kern.relu kern.lut? kern.neScale
            (evalNeConvPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw
              (fun ch y x => (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).getD 0x0000)
              (fun oc ci tp => kern.weights.getD ((oc * (if isDw then 1 else cin) + ci) * (kh * kw) + tp) 0x0000)
              (fun oc => kern.bias.getD oc 0x0000) oc oy ox))
        else none
      have hValWr : mst.prog.writeBuf dst.target dst.port cout hout wout vOut = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port cout hout wout hOutValEq, hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 dst.port cout hout wout vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
      rw [hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← hl2Eq]

private theorem stepPePool_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepPePool info ws st = .ok st') :
    ∃ op, decodePePoolOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepPePool at hStep
  unfold decodePePoolOp
  cases hkn : ws.find? (fun w => !pePoolRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨tCfg, hTCfg, hStep⟩ := ex_bind_mf hStep
    rw [hTCfg]; dsimp only [bind, Except.bind]
    have ⟨hTCfg0, hStep⟩ := ex_ite_err hStep
    simp only [hTCfg0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨peCom, hPeCom, hStep⟩ := ex_bind_mf hStep
    rw [hPeCom]; dsimp only [bind, Except.bind]
    obtain ⟨peMode, hPeMode, hStep⟩ := ex_bind_mf hStep
    rw [hPeMode]; dsimp only [bind, Except.bind]
    have ⟨hPeModeOk, hStep⟩ := ex_ite_err hStep
    simp only [hPeModeOk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hStep⟩ := ex_bind_mf hStep
    rw [hCfg]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    have hS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
        (do
          let kind ← decodePePoolKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "PE pool task"
          let srcStage? ← decodePoolSrcStage ws false src hin kh sy pt hout th "source port"
          let dstStage? ← decodeResStage ws false dst cout wout th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
            .error "input element read by the task holds no value"
          let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
          let st' ← st.writeBuf dst.target dst.port cout hout wout fun ch oy ox =>
            some (evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hS2
    obtain ⟨kind, hKind, hStep⟩ := ex_bind_mf hStep
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let kind ← decodePePoolKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "PE pool task"
          let srcStage? ← decodePoolSrcStage ws false src hin kh sy pt hout th "source port"
          let dstStage? ← decodeResStage ws false dst cout wout th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?)) =
        .ok (.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?) := by
      have hRest : (do
          let kind ← decodePePoolKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "PE pool task"
          let srcStage? ← decodePoolSrcStage ws false src hin kh sy pt hout th "source port"
          let dstStage? ← decodeResStage ws false dst cout wout th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?)) =
        .ok (.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?) := by
        rw [hKind]; dsimp only [bind, Except.bind]
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        erw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        erw [hL2]; rfl
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => exact hRest
      | some s2 =>
        rw [hs2] at hS2Ok
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Ok
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hRest
    have ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq⟩ := decodePePoolDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hSSl2, hSSlt⟩ := decodePoolSrcStage_props hSS
    have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
    refine ⟨.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?,
      hDecOk,
      ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
        hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) =
        allCoords cin hin win (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) := by
      apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
    have hAllFalse : (!allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    have hOutValEq : ∀ ch < cout, ∀ oy < hout, ∀ ox < wout,
        (if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalPePoolPixel hin win kh kw sy sx pt pl kind
            (fun c y x => (if c < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset c y x / 2) none else none).getD 0x0000)
            ch oy ox)
         else none) =
        some (evalPePoolPixel hin win kh kw sy sx pt pl kind
          (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
          ch oy ox) := by
      intro ch hch oy hoy ox hox
      simp only [hch, hoy, hox, and_self, ↓reduceIte]
      congr 1
      apply evalPePoolPixel_read_congr (cin := cin) (by omega)
      intro c hc y hy x hx; simp [hc, hy, hx]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutValEq,
        ← writeRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hcout0 hhout0 hwout0]
      intro r hr
      cases hsr : srcStage? with
      | none => rw [hsr] at hr; cases hr
      | some r0 =>
        rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
        have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src cin hin win false).toList)
          (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true } ::
                 (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
          (a := { range := r, isWrite := true })
          (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true })
          (by simp [poolL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
          (List.mem_cons_self ..) (Or.inl rfl)
        unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      let vOut : Nat → Nat → Nat → Option UInt16 := fun ch oy ox =>
        if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalPePoolPixel hin win kh kw sy sx pt pl kind
            (fun c y x => (if c < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset c y x / 2) none else none).getD 0x0000)
            ch oy ox)
        else none
      have hValWr : mst.prog.writeBuf dst.target dst.port cout hout wout vOut = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port cout hout wout hOutValEq, hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 dst.port cout hout wout vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
      rw [hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← hl2Eq]

private theorem stepNePool_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNePool info ws st = .ok st') :
    ∃ op, decodeNePoolOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNePool at hStep
  unfold decodeNePoolOp
  cases hkn : ws.find? (fun w => !nePoolRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hStep⟩ := ex_bind_mf hStep
    rw [hCfg]; dsimp only [bind, Except.bind]
    obtain ⟨wDw, hDw, hStep⟩ := ex_bind_mf hStep
    rw [hDw]; dsimp only [bind, Except.bind]
    obtain ⟨pgi, hPgi, hStep⟩ := ex_bind_mf hStep
    rw [hPgi]; dsimp only [bind, Except.bind]
    have ⟨hPgi1, hStep⟩ := ex_ite_err hStep
    simp only [hPgi1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨neCom, hNeCom, hStep⟩ := ex_bind_mf hStep
    rw [hNeCom]; dsimp only [bind, Except.bind]
    obtain ⟨kindC, hKindC, hStep⟩ := ex_bind_mf hStep
    rw [hKindC]; dsimp only [bind, Except.bind]
    obtain ⟨wide, hWide, hStep⟩ := ex_bind_mf hStep
    rw [hWide]; dsimp only [bind, Except.bind]
    have ⟨hKW, hStep⟩ := ex_ite_err hStep
    simp only [hKW, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨wNT, hNT, hStep⟩ := ex_bind_mf hStep
    rw [hNT]; dsimp only [bind, Except.bind]
    obtain ⟨ocg, hOcg, hStep⟩ := ex_bind_mf hStep
    rw [hOcg]; dsimp only [bind, Except.bind]
    have ⟨hOcg3, hStep⟩ := ex_ite_err hStep
    simp only [hOcg3, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    have hS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
        (do
          let kind ← decodeNePoolKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE pool task"
          let srcStage? ← decodePoolSrcStage ws true src hin kh sy pt hout th "source port"
          let dstStage? ← decodeResStage ws true dst cout wout th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
            .error "input element read by the task holds no value"
          let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
          let st' ← st.writeBuf dst.target dst.port cout hout wout fun ch oy ox =>
            some (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hS2
    obtain ⟨kind, hKind, hStep⟩ := ex_bind_mf hStep
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let kind ← decodeNePoolKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE pool task"
          let srcStage? ← decodePoolSrcStage ws true src hin kh sy pt hout th "source port"
          let dstStage? ← decodeResStage ws true dst cout wout th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?)) =
        .ok (.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?) := by
      have hRest : (do
          let kind ← decodeNePoolKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE pool task"
          let srcStage? ← decodePoolSrcStage ws true src hin kh sy pt hout th "source port"
          let dstStage? ← decodeResStage ws true dst cout wout th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?)) =
        .ok (.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?) := by
        rw [hKind]; dsimp only [bind, Except.bind]
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        erw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        erw [hL2]; rfl
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => exact hRest
      | some s2 =>
        rw [hs2] at hS2Ok
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Ok
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hRest
    have ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq⟩ := decodePePoolDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hSSl2, hSSlt⟩ := decodePoolSrcStage_props hSS
    have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
    refine ⟨.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?,
      hDecOk,
      ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
        hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) =
        allCoords cin hin win (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) := by
      apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
    have hAllFalse : (!allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    have hOutValEq : ∀ ch < cout, ∀ oy < hout, ∀ ox < wout,
        (if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalNePoolPixel hin win kh kw sy sx pt pl kind
            (fun c y x => (if c < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset c y x / 2) none else none).getD 0x0000)
            ch oy ox)
         else none) =
        some (evalNePoolPixel hin win kh kw sy sx pt pl kind
          (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
          ch oy ox) := by
      intro ch hch oy hoy ox hox
      simp only [hch, hoy, hox, and_self, ↓reduceIte]
      congr 1
      apply evalNePoolPixel_read_congr (cin := cin) (by omega)
      intro c hc y hy x hx; simp [hc, hy, hx]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutValEq,
        ← writeRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hcout0 hhout0 hwout0]
      intro r hr
      cases hsr : srcStage? with
      | none => rw [hsr] at hr; cases hr
      | some r0 =>
        rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
        have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src cin hin win false).toList)
          (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true } ::
                 (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
          (a := { range := r, isWrite := true })
          (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true })
          (by simp [poolL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
          (List.mem_cons_self ..) (Or.inl rfl)
        unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      let vOut : Nat → Nat → Nat → Option UInt16 := fun ch oy ox =>
        if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalNePoolPixel hin win kh kw sy sx pt pl kind
            (fun c y x => (if c < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset c y x / 2) none else none).getD 0x0000)
            ch oy ox)
        else none
      have hValWr : mst.prog.writeBuf dst.target dst.port cout hout wout vOut = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port cout hout wout hOutValEq, hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 dst.port cout hout wout vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
      rw [hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← hl2Eq]

private theorem stepPeReduce_micro_body
    {sN sC sH sD w : Nat} {kind : PeReduceKind}
    {src : PeRedSrcPort} {dst : PeRedDstPort} {srcStage? dstStage? : Option L2Range}
    {st st1 : ProgState} {srcBuf : Surface UInt16}
    (hsN0 : 0 < sN) (hsC0 : 0 < sC) (hsH0 : 0 < sH) (hsD0 : 0 < sD) (hw0 : 0 < w)
    (hsSrc : peRedSrcStridesOk src sN sC sH sD w)
    (hsDst : peRedDstStridesOk dst sN sC)
    (hSSl2 : src.target = .l2 → srcStage? = none)
    (hDSl2 : dst.target = .l2 → dstStage? = none)
    (hSSlt : ∀ r, srcStage? = some r → r.lo < r.hi)
    (hDSlt : ∀ r, dstStage? = some r → r.lo < r.hi)
    (hSrcNoOut : ∀ a s, src.target ≠ .outputSurf a s)
    (hDstNoIn : ∀ a s, dst.target ≠ .inputSurf a s)
    (hL2 : checkIntraTaskL2
      ((match src.target with
        | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
        | _ => []) ++
       (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
       (match dst.target with
        | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
        | _ => []) ++
       (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok ())
    (hRd : st.readBuf src.target = .ok srcBuf)
    (hAll : (!(List.range sN).all fun n => (List.range sC).all fun c =>
        (List.range sH).all fun h => (List.range sD).all fun d =>
        (List.range w).all fun x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome) = false)
    (hWr : st.writePeRedBuf dst sN sC (fun n c =>
        some (evalPeReduceCell sH sD w kind fun h d x =>
          (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000)) = .ok st1) :
    DecodedTaskOpWf (.peReduce sN sC sH sD w kind src dst srcStage? dstStage?) ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some (.peReduce sN sC sH sD w kind src dst srcStage? dstStage?) → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) } := by
  refine ⟨⟨hsN0, hsC0, hsH0, hsD0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
    hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg
  subst hProg
  have hAllEq : allCoords (sN * sC) (sH * sD) w (fun nc hd x =>
      (if nc < sN * sC ∧ hd < sH * sD ∧ x < w then
        srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none
       else none).isSome) =
      ((List.range sN).all fun n => (List.range sC).all fun c =>
        (List.range sH).all fun h => (List.range sD).all fun d =>
        (List.range w).all fun x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome) := by
    rw [allCoords_5d_eq]
    apply allCoords_congr; intro nc hnc hd hhd x hx; simp [hnc, hhd, hx]
  have hAllFalse : (!allCoords (sN * sC) (sH * sD) w (fun nc hd x =>
      (if nc < sN * sC ∧ hd < sH * sD ∧ x < w then
        srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none
       else none).isSome)) = false := by
    rw [hAllEq]; exact hAll
  simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
    hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
  have hOutValEq : ∀ n < sN, ∀ c < sC,
      (if n < sN ∧ c < sC then
        some (evalPeReduceCell sH sD w kind fun h d x =>
          (if n * sC + c < sN * sC ∧ h * sD + d < sH * sD ∧ x < w then
            srcBuf.getD (src.offset ((n * sC + c) / sC) ((n * sC + c) % sC) ((h * sD + d) / sD) ((h * sD + d) % sD) x / 2) none
           else none).getD 0x0000)
       else none) =
      some (evalPeReduceCell sH sD w kind fun h d x =>
        (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000) := by
    intro n hn c hc
    simp only [hn, hc, and_self, ↓reduceIte]
    apply congrArg some
    apply evalPeReduceCell_read_congr
    intro h hh d hd x hx
    have hncLt : n * sC + c < sN * sC := by
      have hm : (n + 1) * sC ≤ sN * sC := Nat.mul_le_mul_right _ hn
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hhdLt : h * sD + d < sH * sD := by
      have hm : (h + 1) * sD ≤ sH * sD := Nat.mul_le_mul_right _ hh
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hdiv1 : (n * sC + c) / sC = n := by
      rw [Nat.mul_comm, Nat.mul_add_div hsC0, Nat.div_eq_of_lt hc, Nat.add_zero]
    have hmod1 : (n * sC + c) % sC = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have hdiv2 : (h * sD + d) / sD = h := by
      rw [Nat.mul_comm, Nat.mul_add_div hsD0, Nat.div_eq_of_lt hd, Nat.add_zero]
    have hmod2 : (h * sD + d) % sD = d := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    simp [hncLt, hhdLt, hx, hdiv1, hmod1, hdiv2, hmod2]
  cases hDt : dst.target with
  | l2 =>
    have hDSnone : dstStage? = none := hDSl2 hDt
    unfold ProgState.writePeRedBuf at hWr
    rw [hDt] at hWr
    simp only [Except.ok.injEq] at hWr
    subst hWr
    refine ⟨_, rfl, ?_⟩
    simp only [hDSnone, Option.toList_none, List.append_nil]
    congr 1
    rw [writePeRedDstRegion_val_congr _ _ _ _ _ hsN0 hsC0 hOutValEq,
      ← writePeRedDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hsN0 hsC0]
    intro r hr
    cases hsr : srcStage? with
    | none => rw [hsr] at hr; cases hr
    | some r0 =>
      rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
      have hd := checkIntraTaskL2_pairs hL2
        (l1 := match src.target with
          | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
          | _ => [])
        (l2 := { range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true } ::
               (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
        (a := { range := r, isWrite := true })
        (b := { range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true })
        (by simp [hsr, hDt, List.append_assoc])
        (List.mem_cons_self ..) (Or.inl rfl)
      unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
      exact hd
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
    let vOut : Nat → Nat → Option UInt16 := fun n c =>
      if n < sN ∧ c < sC then
        some (evalPeReduceCell sH sD w kind fun h d x =>
          (if n * sC + c < sN * sC ∧ h * sD + d < sH * sD ∧ x < w then
            srcBuf.getD (src.offset ((n * sC + c) / sC) ((n * sC + c) % sC) ((h * sD + d) / sD) ((h * sD + d) % sD) x / 2) none
           else none).getD 0x0000)
      else none
    have hValWr : mst.prog.writePeRedBuf dst sN sC vOut = .ok st1 := by
      rw [writePeRedBuf_val_congr mst.prog dst sN sC hsN0 hsC0 hOutValEq, hWr]
    have hW2 := writePeRedBuf_with_l2 mst.prog
      (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
      hNeL2 sN sC vOut
    rw [hValWr] at hW2
    simp only [Except.map] at hW2
    simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
    rw [hW2]
    refine ⟨_, rfl, ?_⟩
    have hl2Eq := writePeRedBuf_nonL2_l2 hNeL2 hWr
    rw [← poisonRanges_append, ← hl2Eq]

private theorem decodePeRedSrcStage_props {ws : Array DecodedWrite} {sC sD w th peK : Nat}
    {tgt : MemTarget} {srcStage? : Option L2Range}
    (hOk : decodePeRedSrcStage ws sC sD w th peK tgt = .ok srcStage?) :
    (tgt = .l2 → srcStage? = none) ∧
    (∀ r : L2Range, srcStage? = some r → r.lo < r.hi) := by
  unfold decodePeRedSrcStage at hOk
  cases ht : tgt with
  | l2 =>
    rw [ht] at hOk
    simp only [pure, Except.pure, Except.ok.injEq] at hOk
    subst hOk
    exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk; dsimp only at hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
    subst hEq
    exact ⟨(fun hc => by cases hc), (fun r hr => by cases hr; exact checkStageRange_props hChk)⟩

private theorem stepPeReduce_after_s2
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    {sN sC sH sD w th peK : Nat}
    (hsN0 : 0 < sN) (hsC0 : 0 < sC) (hsH0 : 0 < sH) (hsD0 : 0 < sD) (hw0 : 0 < w)
    (hStep : ((do
        let kind ← decodePeReduceKind ws
        let src ← decodePeRedSrcPort info ws sN sC sH sD w
        let dst ← decodePeRedDstPort info ws sN sC
        if memTargetsAlias src.target dst.target then
          let sLo := src.base
          let sHi := sLo + src.extent sN sC sH sD w
          let dLo := dst.base
          let dHi := dLo + dst.extent sN sC
          if !(dHi <= sLo || sHi <= dLo) then
            .error s!"PE reduce task: overlapping same-task source [{sLo}, {sHi}) and result [{dLo}, {dHi})"
        let srcStage? ← decodePeRedSrcStage ws sC sD w th peK src.target
        let dstStage? ← match dst.target with
          | .l2 => pure none
          | _ =>
            let lo := (← reg ws regResBase "result port L2 staging base").toNat
            some <$> checkStageRange lo 2048 "result port"
        let l2Accs : List L2Access :=
          (match src.target with
           | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
           | _ => []) ++
          (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
          (match dst.target with
           | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
           | _ => []) ++
          (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
        checkIntraTaskL2 l2Accs
        let srcBuf ← st.readBuf src.target
        let readOpt (n c h d x : Nat) : Option UInt16 := srcBuf.getD (src.offset n c h d x / 2) none
        if !(List.range sN).all (fun n => (List.range sC).all fun c =>
             (List.range sH).all fun h => (List.range sD).all fun d =>
             (List.range w).all fun x => (readOpt n c h d x).isSome) then
          .error "input element read by the task holds no value"
        let st' ← st.writePeRedBuf dst sN sC fun n c =>
          let readIn (h d x : Nat) : UInt16 := (readOpt n c h d x).getD 0x0000
          some (evalPeReduceCell sH sD w kind readIn)
        pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) : Except String ProgState) = .ok st') :
    ∃ op, ((do
        let kind ← decodePeReduceKind ws
        let src ← decodePeRedSrcPort info ws sN sC sH sD w
        let dst ← decodePeRedDstPort info ws sN sC
        if memTargetsAlias src.target dst.target then
          let sLo := src.base
          let sHi := sLo + src.extent sN sC sH sD w
          let dLo := dst.base
          let dHi := dLo + dst.extent sN sC
          if !(dHi <= sLo || sHi <= dLo) then
            .error s!"PE reduce task: overlapping same-task source [{sLo}, {sHi}) and result [{dLo}, {dHi})"
        let srcStage? ← decodePeRedSrcStage ws sC sD w th peK src.target
        let dstStage? ← match dst.target with
          | .l2 => pure none
          | _ =>
            let lo := (← reg ws regResBase "result port L2 staging base").toNat
            some <$> checkStageRange lo 2048 "result port"
        let l2Accs : List L2Access :=
          (match src.target with
           | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
           | _ => []) ++
          (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
          (match dst.target with
           | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
           | _ => []) ++
          (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
        checkIntraTaskL2 l2Accs
        pure (DecodedTaskOp.peReduce sN sC sH sD w kind src dst srcStage? dstStage?)) : Except String DecodedTaskOp) = .ok op ∧
      DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  obtain ⟨kind, hKind, hStep⟩ := ex_bind_mf hStep
  rw [hKind]; dsimp -zeta only [bind, Except.bind]
  obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
  rw [hSrc]; dsimp -zeta only [bind, Except.bind]
  obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
  rw [hDst]; dsimp -zeta only [bind, Except.bind]
  have ⟨hsSrc, hSrcNoOut⟩ := decodePeRedSrcPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodePeRedDstPort_props hDst
  extract_lets -underBinder +onlyGivenNames jpDisj at hStep
  have hDisj : (memTargetsAlias src.target dst.target = true →
      (!(dst.base + dst.extent sN sC ≤ src.base || src.base + src.extent sN sC sH sD w ≤ dst.base)) = false) ∧
      jpDisj () = .ok st' := by
    cases ha : memTargetsAlias src.target dst.target with
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hStep
      exact ⟨(fun hc => by cases hc), hStep⟩
    | true =>
      simp only [ha, ↓reduceIte] at hStep
      have ⟨hnd, hStep'⟩ := ex_ite_err hStep
      exact ⟨(fun _ => hnd), hStep'⟩
  obtain ⟨hDisjCond, hStep⟩ := hDisj
  dsimp -zeta only [jpDisj] at hStep
  obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
  have ⟨hSSl2, hSSlt⟩ := decodePeRedSrcStage_props hSS
  extract_lets -underBinder +onlyGivenNames jpDS at hStep
  have hDS : ∃ dstStage?,
      (dst.target = .l2 → dstStage? = none) ∧
      (∀ r : L2Range, dstStage? = some r → r.lo < r.hi) ∧
      (dst.target ≠ .l2 → ∃ bV,
        reg ws regResBase "result port L2 staging base" = .ok bV ∧
        (some <$> checkStageRange bV.toNat 2048 "result port") = .ok dstStage?) ∧
      jpDS dstStage? = .ok st' := by
    cases hDt : dst.target with
    | l2 =>
      rw [hDt] at hStep; dsimp only at hStep
      obtain ⟨ds, hEq, hStep⟩ := ex_bind_mf hStep; cases hEq
      exact ⟨none, (fun _ => rfl), (fun _ hc => by cases hc), (fun hne => absurd rfl hne), hStep⟩
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      rw [hDt] at hStep; dsimp only at hStep
      obtain ⟨bV, hB, hStep⟩ := ex_bind_mf hStep; try dsimp only at hStep
      obtain ⟨ds, hMap, hStep⟩ := ex_bind_mf hStep
      obtain ⟨r0, hChk, rfl⟩ := ex_map_ok hMap
      exact ⟨some r0, (fun hc => by cases hc), (fun r hr => by cases hr; exact checkStageRange_props hChk),
        (fun _ => ⟨bV, hB, hMap⟩), hStep⟩
  obtain ⟨dstStage?, hDSl2, hDSlt, hDSNonL2, hStep⟩ := hDS
  dsimp -zeta only [jpDS] at hStep
  try dsimp only at hStep
  obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
  cases hPure
  refine ⟨.peReduce sN sC sH sD w kind src dst srcStage? dstStage?, ?_,
    stepPeReduce_micro_body hsN0 hsC0 hsH0 hsD0 hw0 hsSrc hsDst
      hSSl2 hDSl2 hSSlt hDSlt hSrcNoOut hDstNoIn hL2 hRd hAll hWr⟩
  extract_lets -underBinder +onlyGivenNames jpDisjG
  have hG1 : jpDisjG () = .ok (.peReduce sN sC sH sD w kind src dst srcStage? dstStage?) →
      (if memTargetsAlias src.target dst.target = true then
        if (!(dst.base + dst.extent sN sC ≤ src.base || src.base + src.extent sN sC sH sD w ≤ dst.base)) = true then
          (Except.error s!"PE reduce task: overlapping same-task source [{src.base}, {src.base + src.extent sN sC sH sD w}) and result [{dst.base}, {dst.base + dst.extent sN sC})") >>= jpDisjG
        else jpDisjG ()
      else jpDisjG ()) = .ok (.peReduce sN sC sH sD w kind src dst srcStage? dstStage?) := by
    intro h
    cases ha : memTargetsAlias src.target dst.target with
    | false => simpa [ha] using h
    | true => simp only [↓reduceIte, hDisjCond ha, Bool.false_eq_true]; exact h
  apply hG1
  dsimp -zeta only [jpDisjG]
  rw [hSS]; dsimp -zeta only [bind, Except.bind]
  extract_lets -underBinder +onlyGivenNames jpDSG
  suffices hG3 : jpDSG dstStage? = .ok (.peReduce sN sC sH sD w kind src dst srcStage? dstStage?) by
    cases hDt : dst.target with
    | l2 =>
      have hds := hDSl2 hDt; subst hds
      simpa [hDt, pure, Except.pure, bind, Except.bind] using hG3
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      obtain ⟨bV, hB, hMap⟩ := hDSNonL2 (by rw [hDt]; intro hc; cases hc)
      simpa [hDt, bind, Except.bind, hB, hMap] using hG3
  dsimp -zeta only [jpDSG]
  dsimp only; rw [hL2]; rfl

private theorem stepPeReduce_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepPeReduce info ws st = .ok st') :
    ∃ op, decodePeReduceOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepPeReduce at hStep
  unfold decodePeReduceOp
  cases hkn : ws.find? (fun w => !peReduceRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨sN, sC, sH, sD, w⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨tCfg, hTCfg, hStep⟩ := ex_bind_mf hStep
    rw [hTCfg]; dsimp only [bind, Except.bind]
    have ⟨hTCfg0, hStep⟩ := ex_ite_err hStep
    simp only [hTCfg0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨peCom, hPeCom, hStep⟩ := ex_bind_mf hStep
    rw [hPeCom]; dsimp only [bind, Except.bind]
    obtain ⟨peMode, hPeMode, hStep⟩ := ex_bind_mf hStep
    rw [hPeMode]; dsimp only [bind, Except.bind]
    have ⟨hPeModeOk, hStep⟩ := ex_ite_err hStep
    simp only [hPeModeOk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    obtain ⟨peK, hPeTile, hStep⟩ := ex_bind_mf hStep
    rw [hPeTile]; dsimp only [bind, Except.bind]
    have ⟨hsN0, hsC0, hsH0, hsD0, hw0⟩ := decodePeReduceDims_pos hDims
    cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hs2] at hStep ⊢
      exact stepPeReduce_after_s2 hsN0 hsC0 hsH0 hsD0 hw0 hStep
    | some s2 =>
      simp only [hs2] at hStep ⊢
      have ⟨hne, hStep⟩ := ex_ite_err hStep
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact stepPeReduce_after_s2 hsN0 hsC0 hsH0 hsD0 hw0 hStep

private theorem stepNeChannelReduce_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeChannelReduce info ws st = .ok st') :
    ∃ op, decodeNeChannelReduceOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeChannelReduce at hStep
  unfold decodeNeChannelReduceOp
  cases hkn : ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨cin, h, w⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨tCfg, hTCfg, hStep⟩ := ex_bind_mf hStep
    rw [hTCfg]; dsimp only [bind, Except.bind]
    have ⟨hTCfgOk, hStep⟩ := ex_ite_err hStep
    simp only [hTCfgOk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨wDw, hDw, hStep⟩ := ex_bind_mf hStep
    rw [hDw]; dsimp only [bind, Except.bind]
    obtain ⟨cc, hCc, hStep⟩ := ex_bind_mf hStep
    rw [hCc]; dsimp only [bind, Except.bind]
    have ⟨hCcEq, hStep⟩ := ex_ite_err hStep
    simp only [hCcEq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨neCom, hNeCom, hStep⟩ := ex_bind_mf hStep
    rw [hNeCom]; dsimp only [bind, Except.bind]
    obtain ⟨kindC, hKindC, hStep⟩ := ex_bind_mf hStep
    rw [hKindC]; dsimp only [bind, Except.bind]
    obtain ⟨wide, hWide, hStep⟩ := ex_bind_mf hStep
    rw [hWide]; dsimp only [bind, Except.bind]
    have ⟨hKW, hStep⟩ := ex_ite_err hStep
    simp only [hKW, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨wNT, hNT, hStep⟩ := ex_bind_mf hStep
    rw [hNT]; dsimp only [bind, Except.bind]
    obtain ⟨ocg, hOcg, hStep⟩ := ex_bind_mf hStep
    rw [hOcg]; dsimp only [bind, Except.bind]
    have ⟨hOcg3, hStep⟩ := ex_ite_err hStep
    simp only [hOcg3, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    have hS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
        (do
          let kind ← decodeNeChannelReduceKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin h w "source port"
          let dst ← decodeResMemPort info ws 1 h w "result port"
          checkSrcDstDisjoint src cin h w dst 1 h w "NE channel reduce task"
          let srcStage? ← decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port"
          let dstStage? ← decodeResStage ws true dst 1 w th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords cin h w (fun ch y x => (readOpt ch y x).isSome) then
            .error "input element read by the task holds no value"
          let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
          let st' ← st.writeBuf dst.target dst.port 1 h w fun _ oy ox =>
            some (evalNeChannelReducePixel cin kind readIn oy ox)
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hS2
    obtain ⟨kind, hKind, hStep⟩ := ex_bind_mf hStep
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let kind ← decodeNeChannelReduceKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin h w "source port"
          let dst ← decodeResMemPort info ws 1 h w "result port"
          checkSrcDstDisjoint src cin h w dst 1 h w "NE channel reduce task"
          let srcStage? ← decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port"
          let dstStage? ← decodeResStage ws true dst 1 w th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?)
          pure (DecodedTaskOp.neChannelReduce cin h w kind src dst srcStage? dstStage?)) =
        .ok (.neChannelReduce cin h w kind src dst srcStage? dstStage?) := by
      have hRest : (do
          let kind ← decodeNeChannelReduceKind ws
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin h w "source port"
          let dst ← decodeResMemPort info ws 1 h w "result port"
          checkSrcDstDisjoint src cin h w dst 1 h w "NE channel reduce task"
          let srcStage? ← decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port"
          let dstStage? ← decodeResStage ws true dst 1 w th "result port"
          checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?)
          pure (DecodedTaskOp.neChannelReduce cin h w kind src dst srcStage? dstStage?)) =
        .ok (.neChannelReduce cin h w kind src dst srcStage? dstStage?) := by
        rw [hKind]; dsimp only [bind, Except.bind]
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        erw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        erw [hL2]; rfl
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => exact hRest
      | some s2 =>
        rw [hs2] at hS2Ok
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Ok
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hRest
    have ⟨hcin0, hh0, hw0⟩ := decodeNeChannelReduceDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hSSl2, _, hSSlt⟩ := decodeSrcStage_props hSS
    have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
    refine ⟨.neChannelReduce cin h w kind src dst srcStage? dstStage?,
      hDecOk,
      ⟨hcin0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
        hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords cin h w (fun ch y x =>
        (if ch < cin ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) =
        allCoords cin h w (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) := by
      apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
    have hAllFalse : (!allCoords cin h w (fun ch y x =>
        (if ch < cin ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    have hOutValEq : ∀ ch < 1, ∀ oy < h, ∀ ox < w,
        (if ch < 1 ∧ oy < h ∧ ox < w then
          some (evalNeChannelReducePixel cin kind
            (fun c y x => (if c < cin ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset c y x / 2) none else none).getD 0x0000)
            oy ox)
         else none) =
        some (evalNeChannelReducePixel cin kind
          (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000)
          oy ox) := by
      intro ch hch oy hoy ox hox
      simp only [hch, hoy, hox, and_self, ↓reduceIte]
      congr 1
      apply evalNeChannelReducePixel_read_congr
      intro c hc; simp [hc, hoy, hox]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutValEq,
        ← writeRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst (by omega) hh0 hw0]
      intro r hr
      cases hsr : srcStage? with
      | none => rw [hsr] at hr; cases hr
      | some r0 =>
        rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
        have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src cin h w false).toList)
          (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent 1 h w }, isWrite := true } ::
                 (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
          (a := { range := r, isWrite := true })
          (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent 1 h w }, isWrite := true })
          (by simp [poolL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
          (List.mem_cons_self ..) (Or.inl rfl)
        unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      let vOut : Nat → Nat → Nat → Option UInt16 := fun ch oy ox =>
        if ch < 1 ∧ oy < h ∧ ox < w then
          some (evalNeChannelReducePixel cin kind
            (fun c y x => (if c < cin ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset c y x / 2) none else none).getD 0x0000)
            oy ox)
        else none
      have hValWr : mst.prog.writeBuf dst.target dst.port 1 h w vOut = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port 1 h w hOutValEq, hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 dst.port 1 h w vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
      rw [hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← hl2Eq]

private theorem stepNeView_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeView info ws st = .ok st') :
    ∃ op, decodeNeViewOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeView at hStep
  unfold decodeNeViewOp
  cases hkn : ws.find? (fun w => !neViewRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨batchN, c, h, w⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    obtain ⟨ctrl, hCtrl, hStep⟩ := ex_bind_mf hStep
    rw [hCtrl]; dsimp only [bind, Except.bind]
    have hS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
        (do
          let (outC, outW) := if ctrl.transposeCW then (w, c) else (c, w)
          let src ← decodeNeViewSrcPort info ws batchN c h w
          let dst ← decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW
          checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
          let srcStage? ← decodeNeViewSrcStage ws src c w th ctrl
          let dstStage? ← decodeNeViewDstStage info.target ws dst c w th ctrl
          checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ni ch y x : Nat) : Option UInt16 := srcBuf.getD (src.offset ni ch y x / 2) none
          if !(List.range batchN).all (fun ni => (List.range c).all fun ch =>
               (List.range h).all fun y => (List.range w).all fun x => (readOpt ni ch y x).isSome) then
            .error "input element read by the task holds no value"
          let st' ← st.writeNeViewBuf dst batchN outC h outW fun ni oc y ox =>
            let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
            (readOpt ni ic y ix).map neNorm
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hS2
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let (outC, outW) := if ctrl.transposeCW then (w, c) else (c, w)
          let src ← decodeNeViewSrcPort info ws batchN c h w
          let dst ← decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW
          checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
          let srcStage? ← decodeNeViewSrcStage ws src c w th ctrl
          let dstStage? ← decodeNeViewDstStage info.target ws dst c w th ctrl
          checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
          pure (DecodedTaskOp.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?)) =
        .ok (.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?) := by
      have hRest : (do
          let (outC, outW) := if ctrl.transposeCW then (w, c) else (c, w)
          let src ← decodeNeViewSrcPort info ws batchN c h w
          let dst ← decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW
          checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
          let srcStage? ← decodeNeViewSrcStage ws src c w th ctrl
          let dstStage? ← decodeNeViewDstStage info.target ws dst c w th ctrl
          checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
          pure (DecodedTaskOp.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?)) =
        .ok (.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?) := by
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        erw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        erw [hL2]; rfl
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => exact hRest
      | some s2 =>
        rw [hs2] at hS2Ok
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Ok
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hRest
    have ⟨hb0, hc0, hh0, hw0⟩ := decodeNeViewDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeNeViewSrcPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeNeViewDstPort_props hDst
    have ⟨hSSl2, hSSlt⟩ := decodeNeViewSrcStage_props hSS
    have ⟨hDSl2, hDSlt⟩ := decodeNeViewDstStage_props hDS
    refine ⟨.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?, hDecOk,
      ⟨hb0, hc0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords (batchN * c) h w (fun nc y x =>
        (if nc < batchN * c ∧ y < h ∧ x < w then srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none else none).isSome) =
        (List.range batchN).all (fun ni => (List.range c).all fun ch =>
          (List.range h).all fun y => (List.range w).all fun x => (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) := by
      rw [allCoords_4d_eq batchN c h w]
      apply allCoords_congr; intro nc hnc y hy x hx; simp [hnc, hy, hx]
    have hAllFalse : (!allCoords (batchN * c) h w (fun nc y x =>
        (if nc < batchN * c ∧ y < h ∧ x < w then srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    let outC := (if ctrl.transposeCW then (w, c) else (c, w)).1
    let outW := (if ctrl.transposeCW then (w, c) else (c, w)).2
    have houtC0 : 0 < outC := by dsimp only [outC]; cases ctrl.transposeCW <;> simpa
    have hValRead : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW,
        (if ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW then
          let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
          (if ni * c + ic < batchN * c ∧ y < h ∧ ix < w then
            srcBuf.getD (src.offset ((ni * c + ic) / c) ((ni * c + ic) % c) y ix / 2) none
           else none).map neNorm
        else none) =
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) := by
      intro ni hni oc hoc y hy ox hox
      simp only [hni, hoc, hy, hox, and_self, ↓reduceIte]
      cases htcw : ctrl.transposeCW <;> simp only [outC, outW, htcw, Bool.false_eq_true, ↓reduceIte] at hoc hox ⊢
      · have hnc : ni * c + oc < batchN * c := by
          have : (ni + 1) * c ≤ batchN * c := Nat.mul_le_mul_right _ hni
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hdiv : (ni * c + oc) / c = ni := by
          rw [Nat.mul_comm ni c, Nat.mul_add_div hc0, Nat.div_eq_of_lt hoc, Nat.add_zero]
        have hmod : (ni * c + oc) % c = oc := by
          rw [Nat.mul_comm ni c, Nat.mul_add_mod, Nat.mod_eq_of_lt hoc]
        simp [hnc, hox, hdiv, hmod]
      · have hnc : ni * c + ox < batchN * c := by
          have : (ni + 1) * c ≤ batchN * c := Nat.mul_le_mul_right _ hni
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hdiv : (ni * c + ox) / c = ni := by
          rw [Nat.mul_comm ni c, Nat.mul_add_div hc0, Nat.div_eq_of_lt hox, Nat.add_zero]
        have hmod : (ni * c + ox) % c = ox := by
          rw [Nat.mul_comm ni c, Nat.mul_add_mod, Nat.mod_eq_of_lt hox]
        simp [hnc, hoc, hdiv, hmod]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      simp only [ProgState.writeNeViewBuf, hDt, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      have hCong : writeNeViewDstRegion (poisonRanges mst.prog.l2 srcStage?.toList) dst batchN outC h outW
          (dst.extent batchN outC h outW) (fun ni oc y ox =>
            if ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW then
              let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
              (if ni * c + ic < batchN * c ∧ y < h ∧ ix < w then
                srcBuf.getD (src.offset ((ni * c + ic) / c) ((ni * c + ic) % c) y ix / 2) none
               else none).map neNorm
            else none) =
          writeNeViewDstRegion (poisonRanges mst.prog.l2 srcStage?.toList) dst batchN outC h outW
          (dst.extent batchN outC h outW) (fun ni oc y ox =>
            let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
            (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) :=
        writeNeViewDstRegion_val_congr _ _ _ _ _ _ _ hValRead
      have hComm : poisonRanges (writeNeViewDstRegion mst.prog.l2 dst batchN outC h outW
          (dst.extent batchN outC h outW) (fun ni oc y ox =>
            let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
            (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm)) srcStage?.toList =
          writeNeViewDstRegion (poisonRanges mst.prog.l2 srcStage?.toList) dst batchN outC h outW
          (dst.extent batchN outC h outW) (fun ni oc y ox =>
            let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
            (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) := by
        apply writeNeViewDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst
        intro r hr
        cases hsr : srcStage? with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2
            (l1 := match src.target with
              | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent batchN c h w }, isWrite := false }]
              | _ => [])
            (l2 := { range := { lo := dst.base, hi := dst.base + dst.extent batchN outC h outW }, isWrite := true } ::
                   (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
            (a := { range := r, isWrite := true })
            (b := { range := { lo := dst.base, hi := dst.base + dst.extent batchN outC h outW }, isWrite := true })
            (by simp [neViewL2Accesses, outC, outW, hsr, hDt, List.append_assoc]; rfl)
            (List.mem_cons_self ..) (Or.inl rfl)
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          exact hd
      dsimp only [outC, outW] at hCong hComm
      rw [hCong, ← hComm]; rfl
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      have hVal3 : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW,
          (if (ni * outC + oc) / outC < batchN ∧ (ni * outC + oc) % outC < outC ∧ y < h ∧ ox < outW then
            let (ic, ix) := if ctrl.transposeCW then (ox, (ni * outC + oc) % outC) else ((ni * outC + oc) % outC, ox)
            (if (ni * outC + oc) / outC * c + ic < batchN * c ∧ y < h ∧ ix < w then
              srcBuf.getD (src.offset (((ni * outC + oc) / outC * c + ic) / c) (((ni * outC + oc) / outC * c + ic) % c) y ix / 2) none
             else none).map neNorm
          else none) =
          (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
           (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) := by
        intro ni hni oc hoc y hy ox hox
        have hdiv : (ni * outC + oc) / outC = ni := by
          rw [Nat.mul_comm ni outC, Nat.mul_add_div houtC0, Nat.div_eq_of_lt hoc, Nat.add_zero]
        have hmod : (ni * outC + oc) % outC = oc := by
          rw [Nat.mul_comm ni outC, Nat.mul_add_mod, Nat.mod_eq_of_lt hoc]
        rw [hdiv, hmod]
        exact hValRead ni hni oc hoc y hy ox hox
      let vOut : Nat → Nat → Nat → Nat → Option UInt16 := fun ni oc y ox =>
        if (ni * outC + oc) / outC < batchN ∧ (ni * outC + oc) % outC < outC ∧ y < h ∧ ox < outW then
          let (ic, ix) := if ctrl.transposeCW then (ox, (ni * outC + oc) % outC) else ((ni * outC + oc) % outC, ox)
          (if (ni * outC + oc) / outC * c + ic < batchN * c ∧ y < h ∧ ix < w then
            srcBuf.getD (src.offset (((ni * outC + oc) / outC * c + ic) / c) (((ni * outC + oc) / outC * c + ic) % c) y ix / 2) none
           else none).map neNorm
        else none
      have hValWr : mst.prog.writeNeViewBuf dst batchN outC h outW vOut = .ok st1 := by
        rw [writeNeViewBuf_val_congr mst.prog dst batchN outC h outW hVal3]
        exact hWr
      have hW2 := writeNeViewBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 batchN outC h outW vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      have hl2Eq := writeNeViewBuf_nonL2_l2 hNeL2 hWr
      simp only [outC, outW, vOut, BEq.refl, ↓reduceIte] at hW2 ⊢
      rw [hW2]; refine ⟨_, rfl, ?_⟩; rw [← poisonRanges_append, ← hl2Eq]

private theorem stepNeMatmul_eq_decode_and_micro
    {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeMatmul info totalTasks taskId ws st = .ok st') :
    ∃ op, decodeNeMatmulOp info totalTasks taskId ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeMatmul at hStep
  unfold decodeNeMatmulOp
  cases hkn : ws.find? (fun w => !neMatmulRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    cases hrel : ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) with
    | some w =>
      simp only [hrel] at hStep
      obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
    | none =>
      simp only [hrel] at hStep ⊢
      obtain ⟨⟨b, m, k, n⟩, hDims, hStep⟩ := ex_bind_mf hStep
      rw [hDims]; dsimp only [bind, Except.bind]
      obtain ⟨ctrl, hCtrl, hStep⟩ := ex_bind_mf hStep
      rw [hCtrl]; dsimp only [bind, Except.bind]
      have hS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
          | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
          | none => pure ()) = .ok () ∧
          (do
            let kern ← decodeNeMatmulKernPort info ws taskId (taskId + 1 == totalTasks) b m k
            let src ← decodeNeMatmulSrcPort info ws b k n
            let dst ← decodeNeMatmulDstPort info ws b m n
            checkNeMatmulDisjoint kern src dst b m k n
            let srcStage? ← decodeNeMatmulSrcStage ws src k n ctrl.stripW
            let dstStage? ← decodeNeMatmulDstStage info.target ws dst m n ctrl
            checkIntraTaskL2 (neMatmulL2Accesses src dst b m k n srcStage? dstStage?)
            let kernBuf ← st.readBuf kern.target
            let readAOpt (bi mi ki : Nat) : Option UInt16 := kernBuf.getD (kern.offset bi mi ki / 2) none
            if !allCoords b m k (fun bi mi ki => (readAOpt bi mi ki).isSome) then
              .error "kernel element read by the task holds no value"
            let srcBuf ← st.readBuf src.target
            let readBOpt (bi ki ni : Nat) : Option UInt16 := srcBuf.getD (src.offset bi ki ni / 2) none
            if !allCoords b k n (fun bi ki ni => (readBOpt bi ki ni).isSome) then
              .error "input element read by the task holds no value"
            let st' ← st.writeNeMatmulBuf dst b m n fun bi mi ni =>
              some (evalNeMatmulCell k ctrl.scaleBits
                (fun ki => (readAOpt bi mi ki).getD 0x0000)
                (fun ki => (readBOpt bi ki ni).getD 0x0000))
            pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
        cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
        | some s2 =>
          simp only [hs2] at hStep ⊢
          have ⟨hne, hStep'⟩ := ex_ite_err hStep
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, hStep'⟩
      obtain ⟨hS2Ok, hStep⟩ := hS2
      obtain ⟨kern, hKern, hStep⟩ := ex_bind_mf hStep
      obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
      obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
      obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
      obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
      obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
      obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
      have hDecOk : (do
            if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
              if s2.value != src2CfgValue then unsupported "enabled second source port"
            let kern ← decodeNeMatmulKernPort info ws taskId (taskId + 1 == totalTasks) b m k
            let src ← decodeNeMatmulSrcPort info ws b k n
            let dst ← decodeNeMatmulDstPort info ws b m n
            checkNeMatmulDisjoint kern src dst b m k n
            let srcStage? ← decodeNeMatmulSrcStage ws src k n ctrl.stripW
            let dstStage? ← decodeNeMatmulDstStage info.target ws dst m n ctrl
            checkIntraTaskL2 (neMatmulL2Accesses src dst b m k n srcStage? dstStage?)
            pure (DecodedTaskOp.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?)) =
          .ok (.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?) := by
        have hRest : (do
            let kern ← decodeNeMatmulKernPort info ws taskId (taskId + 1 == totalTasks) b m k
            let src ← decodeNeMatmulSrcPort info ws b k n
            let dst ← decodeNeMatmulDstPort info ws b m n
            checkNeMatmulDisjoint kern src dst b m k n
            let srcStage? ← decodeNeMatmulSrcStage ws src k n ctrl.stripW
            let dstStage? ← decodeNeMatmulDstStage info.target ws dst m n ctrl
            checkIntraTaskL2 (neMatmulL2Accesses src dst b m k n srcStage? dstStage?)
            pure (DecodedTaskOp.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?)) =
          .ok (.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?) := by
          rw [hKern]; dsimp only [bind, Except.bind]
          rw [hSrc]; dsimp only [bind, Except.bind]
          rw [hDst]; dsimp only [bind, Except.bind]
          rw [hSD]; dsimp only [bind, Except.bind]
          rw [hSS]; dsimp only [bind, Except.bind]
          rw [hDS]; dsimp only [bind, Except.bind]
          rw [hL2]; rfl
        cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | none => exact hRest
        | some s2 =>
          rw [hs2] at hS2Ok
          have hne : (s2.value != src2CfgValue) = false := by
            cases hb : (s2.value != src2CfgValue) with
            | false => rfl
            | true => simp [hb, unsupported] at hS2Ok
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hRest
      have ⟨hb0, hm0, hk0, hn0⟩ := decodeNeMatmulDims_pos hDims
      have ⟨hsKern, hKernNoOut⟩ := decodeNeMatmulKernPort_props hKern
      have ⟨hsSrc, hSrcNoOut⟩ := decodeNeMatmulSrcPort_props hSrc
      have ⟨hsDst, hDstNoIn⟩ := decodeNeMatmulDstPort_props hDst
      have ⟨hSSl2, hSSlt⟩ := decodeNeMatmulSrcStage_props hSS
      have ⟨hDSl2, hDSlt⟩ := decodeNeMatmulDstStage_props hDS
      refine ⟨.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?, hDecOk,
        ⟨hb0, hm0, hk0, hn0, hsKern, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
          hKernNoOut, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
      intro ops t mst hOps hProg
      subst hProg
      obtain ⟨kernBuf, hRdK, hStep⟩ := ex_bind_mf hStep
      have ⟨hAllA, hStep⟩ := ex_ite_err hStep
      obtain ⟨srcBuf, hRdS, hStep⟩ := ex_bind_mf hStep
      have ⟨hAllB, hStep⟩ := ex_ite_err hStep
      obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
      cases hPure
      have hAllAFalse : (!allCoords b m k (fun bi mi ki =>
          (if bi < b ∧ mi < m ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).isSome)) = false := by
        have hEq : allCoords b m k (fun bi mi ki =>
            (if bi < b ∧ mi < m ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).isSome) =
            allCoords b m k (fun bi mi ki => (kernBuf.getD (kern.offset bi mi ki / 2) none).isSome) := by
          apply allCoords_congr; intro bi hbi mi hmi ki hki; simp [hbi, hmi, hki]
        rw [hEq]; exact hAllA
      have hAllBFalse : (!allCoords b k n (fun bi ki ni =>
          (if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none).isSome)) = false := by
        have hEq : allCoords b k n (fun bi ki ni =>
            (if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none).isSome) =
            allCoords b k n (fun bi ki ni => (srcBuf.getD (src.offset bi ki ni / 2) none).isSome) := by
          apply allCoords_congr; intro bi hbi ki hki ni hni; simp [hbi, hki, hni]
        rw [hEq]; exact hAllB
      simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRdK,
        hAllAFalse, hRdS, hAllBFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
      have hOutValEq : ∀ bi < b, ∀ mi < m, ∀ ni < n,
          (if bi < b ∧ mi < m ∧ ni < n then
            some (evalNeMatmulCell k ctrl.scaleBits
              (fun ki => (if bi < b ∧ mi < m ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).getD 0x0000)
              (fun ki => (if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none).getD 0x0000))
          else none) =
          some (evalNeMatmulCell k ctrl.scaleBits
            (fun ki => (kernBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
            (fun ki => (srcBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000)) := by
        intro bi hbi mi hmi ni hni
        simp only [hbi, hmi, hni, and_self, ↓reduceIte]
        congr 1
        apply evalNeMatmulCell_read_congr
        · intro ki hki; simp [hki]
        · intro ki hki; simp [hki]
      cases hDt : dst.target with
      | l2 =>
        have hDSnone : dstStage? = none := hDSl2 hDt
        simp only [ProgState.writeNeMatmulBuf, hDt, Except.ok.injEq] at hWr
        subst hWr
        refine ⟨_, rfl, ?_⟩
        simp only [hDSnone, Option.toList_none, List.append_nil]
        congr 1
        rw [writeNeMatmulDstRegion_val_congr _ _ _ _ _ _ hOutValEq,
          ← writeNeMatmulDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst]
        intro r hr
        cases hsr : srcStage? with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2
            (l1 := match src.target with
              | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent b k n }, isWrite := false }]
              | _ => [])
            (l2 := { range := { lo := dst.base, hi := dst.base + dst.extent b m n }, isWrite := true } ::
                   (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
            (a := { range := r, isWrite := true })
            (b := { range := { lo := dst.base, hi := dst.base + dst.extent b m n }, isWrite := true })
            (by simp [neMatmulL2Accesses, hsr, hDt, List.append_assoc]; rfl)
            (List.mem_cons_self ..) (Or.inl rfl)
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          exact hd
      | inputSurf a sp | outputSurf a sp | scratch sp =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        let vOut : Nat → Nat → Nat → Option UInt16 := fun bi mi ni =>
          if bi < b ∧ mi < m ∧ ni < n then
            some (evalNeMatmulCell k ctrl.scaleBits
              (fun ki => (if bi < b ∧ mi < m ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).getD 0x0000)
              (fun ki => (if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none).getD 0x0000))
          else none
        have hValWr : mst.prog.writeNeMatmulBuf dst b m n vOut = .ok st1 := by
          rw [writeNeMatmulBuf_val_congr mst.prog dst b m n hOutValEq, hWr]
        have hW2 := writeNeMatmulBuf_with_l2 mst.prog
          (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
          hNeL2 b m n vOut
        rw [hValWr] at hW2
        simp only [Except.map] at hW2
        simp only [vOut, BEq.refl, ↓reduceIte] at hW2 ⊢
        rw [hW2]
        refine ⟨_, rfl, ?_⟩
        have hl2Eq := writeNeMatmulBuf_nonL2_l2 hNeL2 hWr
        rw [← poisonRanges_append, ← hl2Eq]

private theorem stepTask_eq_decode_and_micro
    {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st') :
    ∃ op, decodeTaskOp hwx info totalTasks taskId task = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepTask at hStep
  unfold decodeTaskOp
  have ⟨hNodup, hStep⟩ := ex_ite_err hStep
  simp only [hNodup, Bool.false_eq_true, ↓reduceIte]
  have hNeActHelper : ∀ (hS : (do
      if (← decodeFieldChecked dwGroupsLayout (← reg task.writes regDwGroups "dwGroups") "perGroupIn") != 1 then
        unsupported "NE activation dwGroups perGroupIn != 1"
      let neCom ← reg task.writes regNeCommon "neCommon"
      if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
         (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
        unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
      if (← decodeFieldChecked neTileLayout (← reg task.writes regNeTile "neTile") "ocg") != 0 then
        unsupported "NE activation neTile ocg != 0"
      let neOp ← reg task.writes regNeOp "neOp"
      let noShift ← decodeFieldChecked neActOpLayout neOp "noShift"
      let relu ← decodeFieldChecked neActOpLayout neOp "relu"
      let lut ← decodeFieldChecked neActOpLayout neOp "lut"
      if relu == 1 && lut == 1 then
        unsupported "NE activation with both relu and lut enabled"
      let neScaleVal ← decodeFieldChecked neScaleLayout (← reg task.writes regNeScale "neScale") "val"
      if lut == 0 && relu == 0 then
        if noShift != 1 then unsupported "non-LUT NE activation with input shift enabled"
        if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
        stepOneSrc info task.writes neActRegs true neNorm st
      else if lut == 0 && relu == 1 then
        if noShift != 1 then unsupported "NE relu activation with input shift enabled"
        if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
        stepOneSrc info task.writes neActRegs true neRelu st
      else if lut == 1 && relu == 0 then
        let preScale := neScaleVal.toUInt16
        if !neIsFiniteNorm preScale then
          unsupported s!"NE LUT pre-LUT scale {toHex preScale.toNat} is not finite normalized fp16"
        let tbl ← decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks)
        if noShift == 1 then
          stepOneSrc info task.writes neActLutRegs true (fun u => tbl.eval preScale none u false) st
        else
          if (← decodeFieldChecked neActShiftEnLayout (← reg task.writes regNeActShiftEn "neActShiftEn") "enable") != 1 then
            unsupported "NE LUT input shift enabled without neActShiftEn = 1"
          let shiftVal ← decodeFieldChecked scalarBiasLayout (← reg task.writes regScalarBias "scalarBias") "val"
          let shiftBits := shiftVal.toUInt16
          if !neIsFiniteNorm shiftBits then
            unsupported s!"NE LUT input shift {toHex shiftBits.toNat} is not finite normalized fp16"
          stepOneSrc info task.writes neActLutShiftRegs true (fun u => tbl.eval preScale (some shiftBits) u false) st
      else
        unsupported "NE activation neOp mode") = .ok st'),
      ∃ op, (do
        if (← decodeFieldChecked dwGroupsLayout (← reg task.writes regDwGroups "dwGroups") "perGroupIn") != 1 then
          unsupported "NE activation dwGroups perGroupIn != 1"
        let neCom ← reg task.writes regNeCommon "neCommon"
        if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
           (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
          unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
        if (← decodeFieldChecked neTileLayout (← reg task.writes regNeTile "neTile") "ocg") != 0 then
          unsupported "NE activation neTile ocg != 0"
        let neOp ← reg task.writes regNeOp "neOp"
        let noShift ← decodeFieldChecked neActOpLayout neOp "noShift"
        let relu ← decodeFieldChecked neActOpLayout neOp "relu"
        let lut ← decodeFieldChecked neActOpLayout neOp "lut"
        if relu == 1 && lut == 1 then
          unsupported "NE activation with both relu and lut enabled"
        let neScaleVal ← decodeFieldChecked neScaleLayout (← reg task.writes regNeScale "neScale") "val"
        if lut == 0 && relu == 0 then
          if noShift != 1 then unsupported "non-LUT NE activation with input shift enabled"
          if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
          decodeOneSrcOp info task.writes neActRegs true neNorm
        else if lut == 0 && relu == 1 then
          if noShift != 1 then unsupported "NE relu activation with input shift enabled"
          if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
          decodeOneSrcOp info task.writes neActRegs true neRelu
        else if lut == 1 && relu == 0 then
          let preScale := neScaleVal.toUInt16
          if !neIsFiniteNorm preScale then
            unsupported s!"NE LUT pre-LUT scale {toHex preScale.toNat} is not finite normalized fp16"
          let tbl ← decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks)
          if noShift == 1 then
            decodeOneSrcOp info task.writes neActLutRegs true (fun u => tbl.eval preScale none u false)
          else
            if (← decodeFieldChecked neActShiftEnLayout (← reg task.writes regNeActShiftEn "neActShiftEn") "enable") != 1 then
              unsupported "NE LUT input shift enabled without neActShiftEn = 1"
            let shiftVal ← decodeFieldChecked scalarBiasLayout (← reg task.writes regScalarBias "scalarBias") "val"
            let shiftBits := shiftVal.toUInt16
            if !neIsFiniteNorm shiftBits then
              unsupported s!"NE LUT input shift {toHex shiftBits.toNat} is not finite normalized fp16"
            decodeOneSrcOp info task.writes neActLutShiftRegs true (fun u => tbl.eval preScale (some shiftBits) u false)
        else
          unsupported "NE activation neOp mode") = .ok op ∧ DecodedTaskOpWf op ∧
        ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
          ops[t]? = some op → mst.prog = st →
          ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
            mst'.prog = st' := by
    intro hS
    obtain ⟨wDw, hDw, hS⟩ := ex_bind_mf hS
    obtain ⟨pgi, hPgi, hS⟩ := ex_bind_mf hS
    have ⟨h1, hS⟩ := ex_ite_err hS
    obtain ⟨neCom, hNC, hS⟩ := ex_bind_mf hS
    obtain ⟨kind, hKind, hS⟩ := ex_bind_mf hS
    obtain ⟨wide, hWide, hS⟩ := ex_bind_mf hS
    have ⟨hKW, hS⟩ := ex_ite_err hS
    obtain ⟨wNT, hNT, hS⟩ := ex_bind_mf hS
    obtain ⟨ocg, hOcg, hS⟩ := ex_bind_mf hS
    have ⟨h2, hS⟩ := ex_ite_err hS
    obtain ⟨neOp, hNO, hS⟩ := ex_bind_mf hS
    obtain ⟨ns, hNs, hS⟩ := ex_bind_mf hS
    obtain ⟨relu, hRelu, hS⟩ := ex_bind_mf hS
    obtain ⟨lut, hLut, hS⟩ := ex_bind_mf hS
    have ⟨h4, hS⟩ := ex_ite_err hS
    obtain ⟨wSc, hSc, hS⟩ := ex_bind_mf hS
    obtain ⟨scv, hScv, hS⟩ := ex_bind_mf hS
    rw [hDw]; dsimp only [bind, Except.bind]; rw [hPgi]; dsimp only [bind, Except.bind]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [hNC]; dsimp only [bind, Except.bind]; rw [hKind]; dsimp only [bind, Except.bind]
    rw [hWide]; dsimp only [bind, Except.bind]
    simp only [hKW, Bool.false_eq_true, ↓reduceIte]
    rw [hNT]; dsimp only [bind, Except.bind]; rw [hOcg]; dsimp only [bind, Except.bind]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    rw [hNO]; dsimp only [bind, Except.bind]; rw [hNs]; dsimp only [bind, Except.bind]
    rw [hRelu]; dsimp only [bind, Except.bind]; rw [hLut]; dsimp only [bind, Except.bind]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    rw [hSc]; dsimp only [bind, Except.bind]; rw [hScv]; dsimp only [bind, Except.bind]
    split at hS
    · rename_i h6; simp only [h6, ↓reduceIte]
      have ⟨h6a, hS⟩ := ex_ite_err hS
      have ⟨h6b, hS⟩ := ex_ite_err hS
      simp only [h6a, h6b, Bool.false_eq_true, ↓reduceIte]
      exact stepOneSrc_eq_decode_and_micro hS
    · rename_i h6; simp only [h6]
      split at hS
      · rename_i h7; simp only [h7, ↓reduceIte]
        have ⟨h7a, hS⟩ := ex_ite_err hS
        have ⟨h7b, hS⟩ := ex_ite_err hS
        simp only [h7a, h7b, Bool.false_eq_true, ↓reduceIte]
        exact stepOneSrc_eq_decode_and_micro hS
      · rename_i h7; simp only [h7]
        split at hS
        · rename_i h8; simp only [h8, ↓reduceIte]
          have ⟨h8a, hS⟩ := ex_ite_err hS
          simp only [h8a, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨tbl, hTbl, hS⟩ := ex_bind_mf hS
          rw [hTbl]; dsimp only [bind, Except.bind]
          split at hS
          · rename_i hNs1; simp only [hNs1, ↓reduceIte]
            exact stepOneSrc_eq_decode_and_micro hS
          · rename_i hNs1; simp only [hNs1]
            obtain ⟨wEn, hEn, hS⟩ := ex_bind_mf hS
            obtain ⟨enV, hEnV, hS⟩ := ex_bind_mf hS
            have ⟨hEn1, hS⟩ := ex_ite_err hS
            obtain ⟨wSb, hSb, hS⟩ := ex_bind_mf hS
            obtain ⟨sbV, hSbV, hS⟩ := ex_bind_mf hS
            have ⟨hSbFin, hS⟩ := ex_ite_err hS
            rw [hEn]; dsimp only [bind, Except.bind]; rw [hEnV]; dsimp only [bind, Except.bind]
            simp only [hEn1, Bool.false_eq_true, ↓reduceIte]
            rw [hSb]; dsimp only [bind, Except.bind]; rw [hSbV]; dsimp only [bind, Except.bind]
            simp only [hSbFin, Bool.false_eq_true, ↓reduceIte]
            exact stepOneSrc_eq_decode_and_micro hS
        · cases hS
  cases hCl : classifyTask task <;> rw [hCl] at hStep <;> dsimp only at hStep ⊢
  · exact stepNeConv_eq_decode_and_micro hStep
  · exact hNeActHelper hStep
  · exact stepNeView_eq_decode_and_micro hStep
  · exact stepNeMatmul_eq_decode_and_micro hStep
  · obtain ⟨wPc, hPc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨mode, hMode, hStep⟩ := ex_bind_mf hStep
    rw [hPc]; dsimp only [bind, Except.bind]; rw [hMode]; dsimp only [bind, Except.bind]
    split at hStep
    · rename_i h2; simp only [h2, ↓reduceIte]; exact stepTwoSrc_eq_decode_and_micro hStep
    · rename_i h2; simp only [h2]
      split at hStep
      · cases hStep
      · rename_i h1; simp only [h1]
        cases hpo : task.writes.find? (·.byteAddr == regPeOp) with
        | none =>
          simp only [hpo] at hStep ⊢
          obtain ⟨inS, hInS, hStep⟩ := ex_bind_mf hStep
          obtain ⟨bi, hBi, hStep⟩ := ex_bind_mf hStep
          obtain ⟨sc, hSc, hStep⟩ := ex_bind_mf hStep
          have ⟨hC, hStep⟩ := ex_ite_err hStep
          rw [hInS]; dsimp only [bind, Except.bind]
          rw [hBi]; dsimp only [bind, Except.bind]
          rw [hSc]; dsimp only [bind, Except.bind]
          simp only [hC, Bool.false_eq_true, ↓reduceIte]
          exact stepOneSrc_eq_decode_and_micro hStep
        | some w =>
          simp only [hpo] at hStep ⊢
          split at hStep
          · rename_i ha; simp only [ha, ↓reduceIte]; exact stepOneSrc_eq_decode_and_micro hStep
          · rename_i ha; simp only [ha]
            split at hStep
            · rename_i hsq; simp only [hsq, ↓reduceIte]; exact stepOneSrc_eq_decode_and_micro hStep
            · cases hStep
  · exact stepPePool_eq_decode_and_micro hStep
  · exact stepPeReduce_eq_decode_and_micro hStep
  · exact stepNePool_eq_decode_and_micro hStep
  · exact stepNeChannelReduce_eq_decode_and_micro hStep
  · cases hStep

private theorem evalMicroTrace_append_mf {σ : Type} (sem : MicroOp → σ → Except String σ)
    (tr1 tr2 : List MicroOp) (s : σ) :
    evalMicroTrace sem (tr1 ++ tr2) s = (evalMicroTrace sem tr1 s >>= evalMicroTrace sem tr2) := by
  induction tr1 generalizing s with
  | nil => simp [evalMicroTrace, bind, Except.bind]
  | cons m ms ih =>
    simp only [List.cons_append, evalMicroTrace]
    cases sem m s with
    | error e => rfl
    | ok s' => exact ih s'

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
          ∃ mst',
            evalMicroTrace (machineMicroStep ops)
              ((List.range ts.length).flatMap fun k => [.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)])
              mst = .ok mst' ∧
            mst'.prog = stFinal) := by
  intro taskId ts
  induction ts generalizing taskId with
  | nil =>
    intro st stFinal hRun
    simp only [runTasksFrom, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨[], rfl, rfl, (fun _ hk => by cases hk), (fun _ mst _ hProg => ⟨mst, rfl, hProg⟩)⟩
  | cons t rest ih =>
    intro st stFinal hRun
    unfold runTasksFrom at hRun
    obtain ⟨st1, hStep, hRest⟩ := ex_bind_mf hRun
    obtain ⟨op, hDecOp, hWf, hMicro1⟩ := stepTask_eq_decode_and_micro hStep
    obtain ⟨opRest, hLenRest, hDecRest, hEachRest, hMicroRest⟩ := ih (taskId + 1) st1 stFinal hRest
    refine ⟨op :: opRest, by simp [hLenRest], ?_, ?_, ?_⟩
    · unfold decodeProgramOpsFrom
      rw [hDecOp]; dsimp only [bind, Except.bind]
      rw [hDecRest]; rfl
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        exact ⟨hDecOp, hWf⟩
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < rest.length := by simpa using hk
        have hEqIdx : taskId + (k' + 1) = (taskId + 1) + k' := by omega
        rw [hEqIdx]
        exact hEachRest k' hk'
    · intro ops mst hOps hProg
      have hOps0 : ops[taskId]? = some op := by
        have h := hOps 0 (by simp)
        simpa using h
      obtain ⟨mst1, hM1, hProg1⟩ := hMicro1 ops taskId mst hOps0 hProg
      have hOpsRest : ∀ k (hk : k < rest.length), ops[(taskId + 1) + k]? = some (opRest[k]'(hLenRest ▸ hk)) := by
        intro k hk
        have h := hOps (k + 1) (by simpa using Nat.succ_lt_succ hk)
        have hEqIdx : taskId + (k + 1) = (taskId + 1) + k := by omega
        simpa [hEqIdx] using h
      obtain ⟨mstFinal, hMRest, hProgFinal⟩ := hMicroRest ops mst1 hOpsRest hProg1
      have hRangeSplit : (List.range (rest.length + 1)).flatMap
          (fun k => ([.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)] : List MicroOp)) =
          [.s1 taskId, .s2 taskId, .c taskId, .r taskId] ++
          (List.range rest.length).flatMap
            (fun k => ([.s1 ((taskId + 1) + k), .s2 ((taskId + 1) + k), .c ((taskId + 1) + k), .r ((taskId + 1) + k)] : List MicroOp)) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        congr 1
        congr 1
        funext k
        have hEq : taskId + (k + 1) = (taskId + 1) + k := by omega
        simp [hEq]
      simp only [List.length_cons, hRangeSplit, evalMicroTrace_append_mf, hM1, bind, Except.bind]
      exact ⟨mstFinal, hMRest, hProgFinal⟩

private theorem seqTrace_eq_flatMap_range (n : Nat) :
    seqTrace n = (List.range n).flatMap (fun k => [.s1 (0 + k), .s2 (0 + k), .c (0 + k), .r (0 + k)]) := by
  unfold seqTrace
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [seqTraceAux, ih, List.range_succ, List.flatMap_append]
    simp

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
  have ⟨h1, hRun⟩ := ex_ite_prop_err hRun
  have ⟨h2, hRun⟩ := ex_ite_err hRun
  have ⟨h3, hRun⟩ := ex_ite_err hRun
  have ⟨h4, hRun⟩ := ex_ite_err hRun
  have ⟨h5, hRun⟩ := ex_ite_err hRun
  obtain ⟨stFinal, hTasksRun, hPure⟩ := ex_bind_mf hRun
  cases hPure
  obtain ⟨opList, hLen, hDecFrom, hEach, hMicro⟩ :=
    runTasksFrom_to_decode_and_micro hwx info tasks.size 0 tasks.toList _ stFinal hTasksRun
  have hDecOps : decodeProgramOps hwx info tasks = .ok opList.toArray := by
    unfold decodeProgramOps; rw [hDecFrom]; rfl
  have hSz : opList.toArray.size = tasks.size := by simpa using hLen
  have hOpsAt : ∀ k (hk : k < tasks.toList.length),
      opList.toArray[0 + k]? = some (opList[k]'(hLen ▸ hk)) := by
    intro k hk
    have hk' : k < opList.length := hLen ▸ hk
    simp [Nat.zero_add, hk']
  obtain ⟨mstFinal, hTraceOk, hProgEq⟩ := hMicro opList.toArray (initMicroProgState _) hOpsAt rfl
  refine ⟨text, tasks, opList.toArray, hSz, hText, hTasks, hDecOps, ?_, ?_⟩
  · intro i hi
    have hiL : i < tasks.toList.length := by simpa using hi
    have h := hEach i hiL
    simpa [Nat.zero_add] using h
  · unfold runProgramConcurrent
    rw [hText]; dsimp only [bind, Except.bind]
    rw [hTasks]; dsimp only [bind, Except.bind]
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]
    rw [hDecOps]; dsimp only [bind, Except.bind]
    rw [seqTrace_eq_flatMap_range]
    have hLenEq : tasks.size = tasks.toList.length := rfl
    rw [hLenEq, hTraceOk]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hProgEq]

end Vane.Proofs.V2
