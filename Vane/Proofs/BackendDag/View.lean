module

public import Vane.Proofs.BackendDag.Core
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import all Vane.Backend.ValidateDag

public section

/-!
# Soundness of Verified View Validators (`validateDagReshape`, `validateDagTranspose`, `validateDagMatmulTr`)

Proves single-task soundness of the three new `.neView` translation validators against
`Vane.Spec.Machine.stepNeView`:
- `validateDagReshape_sound` (both `applyNorm = false` requiring `srcNorm = true` and `applyNorm = true`)
- `validateDagTranspose_sound` (all 4D batch-1 permutations, both plain mode and T-mode including
  `planTransposeScratch`)
- `validateDagMatmulTr_sound` (batched `[heads, rows, cols] -> [heads, cols, rows]` in head-stacked CHW)
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Pe Vane.IR
open Vane.Backend.ValidatePe Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Compact Monadic Inversion, Arithmetic & `stepNeView` Helpers
-- ============================================================================

private abbrev canonChwPort (base : Nat) (d : TensorDims) : MemPort :=
  MemPort.mk .chw base (surfPlane d) (surfRow d)

private abbrev stridedChwPort (base : Nat) (d : TensorDims) (rowSt : Nat) : MemPort :=
  MemPort.mk .chw base (d.h * rowSt) rowSt

private theorem except_bind_elim {ε α β : Type} {P : Prop} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) (cont : ∀ a, x = .ok a → f a = .ok b → P) : P := by
  cases hx : x with | error _ => rw [hx] at h; cases h | ok a => rw [hx] at h; exact cont a hx h
private theorem except_bind_2_elim {ε α₁ α₂ β : Type} {P : Prop} {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂}
    {k : α₁ → α₂ → Except ε β} {b : β} (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; k x₁ x₂) = .ok b)
    (cont : ∀ x₁ x₂, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → k x₁ x₂ = .ok b → P) : P :=
  except_bind_elim h fun x₁ h1 h => except_bind_elim h fun x₂ h2 h => cont x₁ x₂ h1 h2 h
private theorem except_bind_4_elim {ε α₁ α₂ α₃ α₄ β : Type} {P : Prop} {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂}
    {m₃ : α₁ → α₂ → Except ε α₃} {m₄ : α₁ → α₂ → α₃ → Except ε α₄} {k : α₁ → α₂ → α₃ → α₄ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; let x₃ ← m₃ x₁ x₂; let x₄ ← m₄ x₁ x₂ x₃; k x₁ x₂ x₃ x₄) = .ok b)
    (cont : ∀ x₁ x₂ x₃ x₄, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → m₃ x₁ x₂ = .ok x₃ → m₄ x₁ x₂ x₃ = .ok x₄ → k x₁ x₂ x₃ x₄ = .ok b → P) : P :=
  except_bind_2_elim h fun x₁ x₂ h1 h2 h => except_bind_2_elim h fun x₃ x₄ h3 h4 h => cont x₁ x₂ x₃ x₄ h1 h2 h3 h4 h
private theorem except_bind_6_elim {ε α₁ α₂ α₃ α₄ α₅ α₆ β : Type} {P : Prop} {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂}
    {m₃ : α₁ → α₂ → Except ε α₃} {m₄ : α₁ → α₂ → α₃ → Except ε α₄} {m₅ : α₁ → α₂ → α₃ → α₄ → Except ε α₅}
    {m₆ : α₁ → α₂ → α₃ → α₄ → α₅ → Except ε α₆} {k : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; let x₃ ← m₃ x₁ x₂; let x₄ ← m₄ x₁ x₂ x₃;
             let x₅ ← m₅ x₁ x₂ x₃ x₄; let x₆ ← m₆ x₁ x₂ x₃ x₄ x₅; k x₁ x₂ x₃ x₄ x₅ x₆) = .ok b)
    (cont : ∀ x₁ x₂ x₃ x₄ x₅ x₆, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → m₃ x₁ x₂ = .ok x₃ → m₄ x₁ x₂ x₃ = .ok x₄ →
      m₅ x₁ x₂ x₃ x₄ = .ok x₅ → m₆ x₁ x₂ x₃ x₄ x₅ = .ok x₆ → k x₁ x₂ x₃ x₄ x₅ x₆ = .ok b → P) : P :=
  except_bind_2_elim h fun x₁ x₂ h1 h2 h => except_bind_4_elim h fun x₃ x₄ x₅ x₆ h3 h4 h5 h6 h =>
    cont x₁ x₂ x₃ x₄ x₅ x₆ h1 h2 h3 h4 h5 h6 h
private theorem requireNone_elim {α β : Type} {P : Prop} {o : Option α} {msg : α → String} {k : Unit → Except String β} {r : β}
    (h : (requireNone o msg >>= k) = .ok r) (cont : o = none → k () = .ok r → P) : P := by
  unfold requireNone at h; cases o with | some _ => cases h | none => exact cont rfl h
private theorem guardOk_elim {β : Type} {P : Prop} {c : Bool} {msg : String} {k : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= k) = .ok r) (cont : c = true → k () = .ok r → P) : P := by
  unfold guardOk at h; cases c with | false => cases h | true => exact cont rfl h
private theorem guardOk_4_elim {β : Type} {P : Prop} {c1 c2 c3 c4 : Bool} {m1 m2 m3 m4 : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => guardOk c4 m4 >>= k) = .ok r)
    (cont : c1 = true → c2 = true → c3 = true → c4 = true → k () = .ok r → P) : P :=
  guardOk_elim h fun h1 h => guardOk_elim h fun h2 h => guardOk_elim h fun h3 h => guardOk_elim h (cont h1 h2 h3)
private theorem guardOk_5_elim {β : Type} {P : Prop} {c1 c2 c3 c4 c5 : Bool} {m1 m2 m3 m4 m5 : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ =>
          guardOk c4 m4 >>= fun _ => guardOk c5 m5 >>= k) = .ok r)
    (cont : c1 = true → c2 = true → c3 = true → c4 = true → c5 = true → k () = .ok r → P) : P :=
  guardOk_elim h fun h1 h => guardOk_4_elim h (cont h1)
private theorem except_bne_eq_ok {α β : Type} [BEq α] [LawfulBEq α] {a b : α}
    {err : Except String Unit} {k : Except String β} {r : β} (h : a = b) (hk : k = .ok r) :
    (if (a != b) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, bne_self_eq_false, ite_eq_right Bool.false_ne_true]; exact hk
private theorem except_not_eq_ok {β : Type} {c : Bool}
    {err : Except String Unit} {k : Except String β} {r : β} (h : c = true) (hk : k = .ok r) :
    (if (!c) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, Bool.not_true, ite_eq_right Bool.false_ne_true]; exact hk

private theorem ite_pair_eq {α β : Type} (b : Bool) (a₁ a₂ : α) (b₁ b₂ : β) :
    (if b = true then (a₁, b₁) else (a₂, b₂)) = (if b = true then a₁ else a₂, if b = true then b₁ else b₂) := by
  cases b <;> rfl

private theorem isSome_of_map_eq_some {α β : Type} {f : α → β} {o : Option α} {b : β}
    (h : o.map f = some b) : o.isSome = true := by
  cases o with | none => cases h | some _ => rfl

private theorem canonSrc_read {st : ProgState} {srcReg : MemRegion} {inDims : TensorDims}
    {t : Tensor UInt16 inDims} {src : NeViewSrcPort} {chanSt rowSt : Nat}
    (hSrcM : RegionMatches st srcReg inDims t)
    (hCanonEq : memRegionEquiv inDims srcReg (MemRegion.mk srcReg.target (MemPort.mk .chw srcReg.port.base chanSt rowSt)) = true)
    (hSrcTB : (src.target == srcReg.target && src.base == srcReg.port.base) = true) :
    src.base = srcReg.port.base ∧ ∃ srcBuf, st.readBuf src.target = .ok srcBuf ∧
      ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        srcBuf.getD ((src.base + ic.val * chanSt + iy.val * rowSt + 2 * ix.val) / 2) none = some (t ic iy ix) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hSrcTB
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hRead, hElem⟩
  exact ⟨hSrcTB.2, srcBuf, memTarget_eq_of_beq hSrcTB.1 ▸ hRead, fun ic iy ix => hSrcTB.2 ▸ hElem ic iy ix⟩

private theorem neView_tail_elim {P : Prop} {info : HwxInfo} {ws : Array DecodedWrite}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {batchN c h w outC outW th : Nat} {ctrl : NeViewCtrl}
    {dstRegExpr dstReg : MemRegion} {stages : List L2Range}
    (hTail : (do
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
      let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
      let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
      pure (dstRegExpr, srcStage?.toList ++ dstStage?.toList)) = .ok (dstReg, stages))
    (cont : ∀ srcStage? dstStage?,
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW = .ok () →
      Machine.decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? →
      Machine.decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? →
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?) = .ok () →
      dstReg = dstRegExpr → stages = srcStage?.toList ++ dstStage?.toList → P) : P := by
  apply except_bind_4_elim hTail; intro _ ss ds _ hDisj hSS hDS hL2 hPure
  cases hPure; exact cont ss ds hDisj hSS hDS hL2 rfl rfl

private theorem mul2_lt_mul2 {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h Nat.two_pos

private theorem stepNeView_eq_ok {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    {batchN c h w th : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hWb : st.writeNeViewBuf dst batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w)
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) = .ok st') :
    Machine.stepNeView info ws st = .ok { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) } := by
  have hAllB : ((List.range batchN).all fun ni => (List.range c).all fun ch => (List.range h).all fun y =>
      (List.range w).all fun x => (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]; exact hAllRead
  unfold Machine.stepNeView
  rw [hKnown]; dsimp only
  apply except_bind_eq_ok hDims; dsimp only
  apply except_bind_eq_ok hTh; apply except_bind_eq_ok hCtrl
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;> (
    try (dsimp only; apply except_bne_eq_ok (checkDisabledSrc2_elim hSrc2 _ hs2))
    rw [ite_pair_eq ctrl.transposeCW w c c w]; dsimp only
    exact except_bind_eq_ok hDecSrc <| except_bind_eq_ok hDecDst <| except_bind_eq_ok hSrcDstDisj <|
      except_bind_eq_ok hDecSrcSt <| except_bind_eq_ok hDecDstSt <| except_bind_eq_ok hL2Ok <|
      except_bind_eq_ok hReadSrc <| except_not_eq_ok hAllB <| except_bind_eq_ok hWb rfl)

-- ============================================================================
-- 1. General 4D DMA `NeViewDstPort` Geometry & Write Lemmas
-- ============================================================================

private theorem decodeNeViewDstPort_dma_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {dst : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst) (hDma : dst.isL2 = false) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
    dst.base % 64 = 0 ∧ dst.hStride % 64 = 0 ∧ dst.cStride % 64 = 0 ∧ dst.nStride % 64 = 0 ∧
    dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
    neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true := by
  rcases decodeNeViewDstPort_props hOk with ⟨⟨hBase, hRest⟩, hNotIn⟩
  simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hRest
  rcases hRest with ⟨hNotL2, hH, hC, hN, hAx⟩
  exact ⟨hBase, hH, hC, hN, hNotL2, hNotIn, hAx⟩

private theorem decodeAxis_encode {d s v rem bound : Nat}
    (hOk : d ≤ 1 ∨ bound ≤ s) (hv : v < d) (hrem : rem < bound) : decodeAxis d s (v * s + rem) = (v, rem) := by
  unfold decodeAxis; by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]
    rcases div_mod_linear (a := v) (Nat.lt_of_lt_of_le hrem (hOk.resolve_left (Nat.not_le_of_gt hd))) with ⟨hdv, hmd⟩
    rw [hdv, hmd]
  · simp only [hd, ↓reduceIte, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hv (Nat.not_lt.mp hd)), Nat.zero_mul, Nat.zero_add]

private theorem axis_bound_lt {d s v rem bound : Nat}
    (hOk : d ≤ 1 ∨ bound ≤ s) (hv : v < d) (hrem : rem < bound) :
    v * s + rem < (if d > 1 then d * s else bound) := by
  by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]
    exact mul_add_lt_mul hv (Nat.lt_of_lt_of_le hrem (hOk.resolve_left (Nat.not_le_of_gt hd)))
  · simp only [hd, ↓reduceIte, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hv (Nat.not_lt.mp hd)), Nat.zero_mul, Nat.zero_add]
    exact hrem

private theorem decode3Axes_encode {rowW da sa db sb dc sc va vb vc xb : Nat}
    (hAx : neViewAxisOrderOk rowW da sa db sb dc sc = true)
    (hva : va < da) (hvb : vb < db) (hvc : vc < dc) (hxb : xb < rowW) :
    decode3Axes da sa db sb dc sc (vc * sc + vb * sb + va * sa + xb) = (vc, vb, va, xb) := by
  unfold neViewAxisOrderOk at hAx; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAx
  rcases hAx with ⟨⟨hOkA, hOkB⟩, hOkC⟩
  have h1 := axis_bound_lt hOkA hva hxb; have h2 := axis_bound_lt hOkB hvb h1
  unfold decode3Axes
  rw [Nat.add_assoc (vc * sc + vb * sb), Nat.add_assoc (vc * sc), decodeAxis_encode hOkC hvc h2]
  dsimp only; rw [decodeAxis_encode hOkB hvb h1]; dsimp only; rw [decodeAxis_encode hOkA hva hxb]

private theorem orderedAxes_perm_elim {P : Prop} {dst : NeViewDstPort} {batchN outC h ni oc y : Nat}
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h)
    (cont : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      ∀ va vb vc, va < da → vb < db → vc < dc → dst.axisOrder.unpack vc vb va = (ni, oc, y) →
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = vc * sc + vb * sb + va * sa → P) : P := by
  rcases dst with ⟨_, _, nSt, cSt, hSt, _, ord⟩
  cases ord
  · exact cont y oc ni hy hoc hni rfl rfl
  · exact cont oc y ni hoc hy hni rfl (Nat.add_right_comm _ _ _)
  · exact cont y ni oc hy hni hoc rfl (congrArg (· + _) (Nat.add_comm _ _))
  · exact cont ni y oc hni hy hoc rfl (by rw [Nat.add_comm (ni * nSt), Nat.add_right_comm])
  · exact cont oc ni y hoc hni hy rfl (by rw [Nat.add_right_comm, Nat.add_comm (ni * nSt)])
  · exact cont ni oc y hni hoc hy rfl (by rw [Nat.add_comm (ni * nSt), Nat.add_right_comm, Nat.add_comm (oc * cSt)])

private theorem neViewDstPort_coordOf_offset_dma {dst : NeViewDstPort} {batchN outC h outW ni oc y ox : Nat}
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW) :
    dst.offset ni oc y ox % 2 = 0 ∧ dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW ∧
    dst.coordOf batchN outC h outW (dst.offset ni oc y ox) = some (ni, oc, y, ox) := by
  have hOffEv : dst.offset ni oc y ox % 2 = 0 := by
    unfold NeViewDstPort.offset
    exact add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both (mod2_of_mod64 hBase)
      (mul_mod_zero_of_right (mod2_of_mod64 hNSt))) (mul_mod_zero_of_right (mod2_of_mod64 hCSt)))
      (mul_mod_zero_of_right (mod2_of_mod64 hHSt))) (Nat.mul_mod_right 2 ox)
  have hOffLt : dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW := by
    unfold NeViewDstPort.offset NeViewDstPort.extent; simp only [hDma, Bool.false_eq_true, ↓reduceIte]
    have hS : ni * dst.nStride + oc * dst.cStride + y * dst.hStride + (2 * ox + 1) <
        2 * outW + (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride := by
      have hC := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.nStride (Nat.le_sub_one_of_lt hni))
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.cStride (Nat.le_sub_one_of_lt hoc))
          (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.hStride (Nat.le_sub_one_of_lt hy)) (two_mul_add_one_lt hox)))
      rw [Nat.add_comm ((h - 1) * dst.hStride), Nat.add_comm ((outC - 1) * dst.cStride),
          Nat.add_comm ((batchN - 1) * dst.nStride)] at hC
      simpa only [Nat.add_assoc] using hC
    simpa only [Nat.add_assoc] using Nat.add_lt_add_left (Nat.lt_of_lt_of_le hS (alignUp64_ge _)) dst.base
  refine ⟨hOffEv, hOffLt, ?_⟩
  apply orderedAxes_perm_elim (dst := dst) hni hoc hy
  unfold NeViewDstPort.coordOf NeViewDstPort.offset
  have hAssoc : dst.base + ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
      dst.base + (ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox) := by simp only [Nat.add_assoc]
  rw [hAssoc, ite_eq_right (fun hlt => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_right _ _))), Nat.add_sub_cancel_left]
  generalize dst.orderedAxes batchN outC h = ax at hAx ⊢; rcases ax with ⟨da, sa, db, sb, dc, sc⟩
  intro va vb vc hva hvb hvc hUnpack hSum
  dsimp only at hAx ⊢; rw [hSum, decode3Axes_encode hAx hva hvb hvc (Nat.lt_of_lt_of_le (mul2_lt_mul2 hox) (alignUp64_ge _))]
  simp only [hvc, hvb, hva, Nat.mul_mod_right, Nat.mul_div_right _ Nat.two_pos, hox, and_self, ↓reduceIte, hUnpack]

private theorem read_writeNeViewDstRegion_same (buf : Surface UInt16) {dst : NeViewDstPort}
    {batchN outC h outW ni oc y ox : Nat} (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
      (dst.offset ni oc y ox / 2) none = val ni oc y ox := by
  rcases neViewDstPort_coordOf_offset_dma hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox with ⟨hEv, hLt, hCo⟩
  have hExtEv : (dst.base + dst.extent batchN outC h outW) % 2 = 0 :=
    add_mod_zero_of_both (mod2_of_mod64 hBase) (mod2_of_mod64 (by unfold NeViewDstPort.extent; simp only [hDma, Bool.false_eq_true, ↓reduceIte]; exact alignUp64_dvd _))
  have hIdxLt := Nat.lt_of_lt_of_le (div2_lt_of_lt_even hExtEv (Nat.lt_of_succ_lt hLt)) (Nat.le_max_right buf.size _)
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, two_mul_div_two hEv, hCo]

private theorem read_writeNeViewDstRegion_disjoint (buf : Surface UInt16) {dst : NeViewDstPort} {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0) (hNotL2 : dst.target ≠ .l2)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hbEv : b % 2 = 0) (hDisj : b < dst.base ∨ dst.base + dst.extent batchN outC h outW ≤ b)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD (b / 2) none = buf.getD (b / 2) none :=
  writeNeViewDstRegion_getD_outside buf
    ⟨hBase, by simp only [hDma, Bool.false_eq_true, ↓reduceIte]; exact ⟨hNotL2, hHSt, hCSt, hNSt, hAx⟩⟩
    (by rwa [two_mul_div_two hbEv]) val

private theorem canonChw_inWrittenRow_false_imp_disjoint {base : Nat} {d : TensorDims} {b : Nat}
    (hdPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hRowF : (canonChwPort base d).inWrittenRow d.c d.h d.w ((canonChwPort base d).extent d.c d.h d.w) b = false) :
    b < base ∨ base + (canonChwPort base d).extent d.c d.h d.w ≤ b := by
  by_cases hlt : b < base; · exact Or.inl hlt
  · right; by_cases hGe : base + (canonChwPort base d).extent d.c d.h d.w ≤ b; · exact hGe
    · exfalso
      have hRowDvd : surfRow d % 64 = 0 := alignUp64_dvd _
      have hRowPos : 0 < surfRow d := Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hdPos.2.2) (alignUp64_ge _)
      have hPlanePos : 0 < surfPlane d := Nat.mul_pos hdPos.2.1 hRowPos
      have hExtEq : (canonChwPort base d).extent d.c d.h d.w = d.c * surfPlane d := by
        unfold canonChwPort MemPort.extent; dsimp only
        have hM64 : ((d.h - 1) * surfRow d + (d.c - 1) * surfPlane d) % 64 = 0 :=
          add_mod_zero_of_both (mul_mod_zero_of_right hRowDvd) (mul_mod_zero_of_right (mul_mod_zero_of_right (a := d.h) hRowDvd))
        rw [Nat.add_assoc (2 * d.w), alignUp_add_dvd _ _ 64 hM64]
        change surfRow d + ((d.h - 1) * surfRow d + (d.c - 1) * (d.h * surfRow d)) = d.c * (d.h * surfRow d)
        rw [← Nat.add_assoc, add_pred_mul hdPos.2.1, add_pred_mul hdPos.1]
      have hjLt : b - base < d.c * surfPlane d := hExtEq ▸ Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hlt) (Nat.not_le.mp hGe)
      have hchLt : (b - base) / surfPlane d < d.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hyLt : (b - base) % surfPlane d / surfRow d < d.h :=
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (b - base) hPlanePos; unfold surfPlane at this; rwa [Nat.mul_comm])
      have hxbLt : (b - base) % surfPlane d % surfRow d < alignUp (2 * d.w) 64 := Nat.mod_lt _ hRowPos
      unfold canonChwPort MemPort.inWrittenRow at hRowF
      simp only [hlt, hGe, hchLt, hyLt, hxbLt, decide_true, Bool.and_self] at hRowF; cases hRowF

private theorem view_singleton_out_any (out0 : ValidatedSurface) (y : Surface UInt16) :
    (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
      (fun p => p.1.sect.addr == out0.sect.addr) = true := by
  rw [← Array.any_toList]
  exact List.any_eq_true.mpr ⟨(out0, y), List.mem_singleton_self _, beq_self_eq_true _⟩

private theorem writeNeViewBuf_step_canonChw
    {st : ProgState} {out0 : ValidatedSurface} {dst : NeViewDstPort} {batchN outC h outW : Nat} {outDims : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hNotL2 : dst.target ≠ .l2) (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hExtEq : dst.extent batchN outC h outW = (canonChwPort dst.base outDims).extent outDims.c outDims.h outDims.w)
    (outT : Tensor UInt16 outDims) (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW ∧
        dst.offset ni oc y ox = (canonChwPort dst.base outDims).offset ch.val r.val col.val ∧
        val ni oc y ox = some (outT ch r col)) :
    let dstReg : MemRegion := MemRegion.mk dst.target (canonChwPort dst.base outDims)
    RegionValid dstReg outDims ∧
    ∃ st', st.writeNeViewBuf dst batchN outC h outW val = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  intro dstReg
  have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
  have hDstV : RegionValid dstReg outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase, hr64, mul_mod_zero_of_right hr64, alignUp64_ge _, Nat.le_refl _⟩⟩
  have hReadSame : ∀ buf (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := fun buf ch r col => by
    obtain ⟨ni, oc, y, ox, hni, hoc, hy, hox, hOff, hVal⟩ := hMatch ch r col
    rw [← hOff, read_writeNeViewDstRegion_same buf hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox val, hVal]
  have hReadLive : ∀ buf (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      targetsAlias dst.target liveReg.target = true →
      regionDisjointFromWrite dstReg outDims liveReg liveD = true →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hLiveElem hAlias hDisj ch r col
    dsimp only [regionDisjointFromWrite, dstReg] at hDisj
    simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
    have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
        dst.base + dst.extent batchN outC h outW ≤ liveReg.port.offset ch.val r.val col.val := by
      change dst.base + _ ≤ _ ∨ _ ≤ dst.base at hDisj; rw [← hExtEq] at hDisj
      rcases hDisj with h1 | h2
      · exact Or.inr (Nat.le_trans h1 hbLo)
      · exact Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h2)
    rw [read_writeNeViewDstRegion_disjoint buf hDma hBase hNotL2 hHSt hCSt hNSt hAx hbEv hDisjB val]; exact hLiveElem ch r col
  rcases hOuts with ⟨y0, hy0⟩
  refine ⟨hDstV, ?_⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | l2 => exact absurd ht hNotL2
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeNeViewDstRegion y0 dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by
        unfold ProgState.writeNeViewBuf; rw [ht, hy0]; dsimp only
        rw [view_singleton_out_any out0 y0]; simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, st', y'],
      ⟨y', rfl⟩, ⟨y', by simp only [dstReg, ProgState.readBuf, ht, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rw [hy0] at hy1; simp only [st', Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2
        rw [← hy1.1.2, ← hy2.1.2]
        have hDisj0 := canonChw_inWrittenRow_false_imp_disjoint hOutPos hRowF; rw [← hExtEq] at hDisj0
        exact read_writeNeViewDstRegion_disjoint y0 hDma hBase hNotL2 hHSt hCSt hNSt hAx hbEv hDisj0 val⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => ?_⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha; simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        exact ⟨y', by simp only [ProgState.readBuf, hlt, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte],
          hReadLive y0 liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; exact beq_self_eq_true _) hDisj⟩
      · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead; cases hRead
  | scratch scSz =>
    let sc' := writeNeViewDstRegion st.scratch dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨sc', by simp only [dstReg, ProgState.readBuf, ht, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        rw [hy0] at hy1; simp only [st', hy0, Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2; rw [← hy1.1.2, ← hy2.1.2]⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => by
        cases hlt : liveReg.target with
        | scratch _ => simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
                       exact ⟨sc', by simp only [ProgState.readBuf, hlt, st'], hReadLive st.scratch liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; rfl) hDisj⟩
        | _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩⟩

/-- Shared final assembly for DMA `.neView` tasks writing canonical CHW `outDims`. -/
private theorem neView_dma_step_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite} {st : ProgState}
    {batchN c h w th : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutNorm : TensorNormed outDims outT)
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hDstDma : dst.isL2 = false)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hExtEq : dst.extent batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w) =
      (canonChwPort dst.base outDims).extent outDims.c outDims.h outDims.w)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < (if ctrl.transposeCW then w else c) ∧ y < h ∧
        ox < (if ctrl.transposeCW then c else w) ∧
        dst.offset ni oc y ox = (canonChwPort dst.base outDims).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col))) :
    let dstReg := MemRegion.mk dst.target (canonChwPort dst.base outDims)
    let stages := srcStage?.toList ++ dstStage?.toList
    RegionValid dstReg outDims ∧ TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  have hDmaProps := decodeNeViewDstPort_dma_props hDecDst hDstDma
  simp only [ite_pair_eq ctrl.transposeCW w c c w] at hDmaProps
  rcases hDmaProps with ⟨hBase64, hH64, hC64, hN64, hNotL2, hNotIn, hAx⟩
  obtain ⟨hDstV, st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeNeViewBuf_step_canonChw hOuts hOutPos hDstDma hBase64 hH64 hC64 hN64 hNotL2 hNotIn hOutMatch hAx hExtEq outT
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) hMatch
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc hAllRead hWb,
    hOuts', regionMatches_poisonL2 hDstV hDstM (fun hL2 => absurd hL2 hNotL2), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

private theorem decodeAxis_recombine (d s rem : Nat) :
    (decodeAxis d s rem).1 * s + (decodeAxis d s rem).2 = rem := by
  unfold decodeAxis
  by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]; rw [Nat.mul_comm]; exact Nat.div_add_mod rem s
  · simp only [hd, ↓reduceIte, Nat.zero_mul, Nat.zero_add]

private theorem decode3Axes_recombine (da sa db sb dc sc j : Nat) :
    let t := decode3Axes da sa db sb dc sc j
    t.1 * sc + t.2.1 * sb + t.2.2.1 * sa + t.2.2.2 = j := by
  unfold decode3Axes; dsimp only
  have h3 := decodeAxis_recombine da sa (decodeAxis db sb (decodeAxis dc sc j).2).2
  have h2 := decodeAxis_recombine db sb (decodeAxis dc sc j).2
  have h1 := decodeAxis_recombine dc sc j
  omega

private theorem unpack_orderedAxes_sum (dst : NeViewDstPort) (batchN outC h vc vb va : Nat) :
    let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
    let (ni, oc, y) := dst.axisOrder.unpack vc vb va
    (vc < dc ∧ vb < db ∧ va < da → ni < batchN ∧ oc < outC ∧ y < h) ∧
    ni * dst.nStride + oc * dst.cStride + y * dst.hStride = vc * sc + vb * sb + va * sa := by
  rcases dst with ⟨_, _, nSt, cSt, hSt, _, ord⟩
  cases ord <;> dsimp only [NeViewDstPort.orderedAxes, NeViewAxisOrder.unpack] <;>
    exact ⟨fun ⟨h1, h2, h3⟩ => by exact ⟨by assumption, by assumption, by assumption⟩, by omega⟩

private theorem neView_written_elim {dst : NeViewDstPort} {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false)
    (hW : dst.coordOf batchN outC h outW b ≠ none ∨ dst.inWrittenRow batchN outC h outW b = true) :
    ∃ ni oc y xb, ni < batchN ∧ oc < outC ∧ y < h ∧ xb < alignUp (2 * outW) 64 ∧
      b = dst.base + ni * dst.nStride + oc * dst.cStride + y * dst.hStride + xb := by
  have hRec := decode3Axes_recombine
  have hGeo : ¬(b < dst.base) ∧
      let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      let (vc, vb, va, xb) := decode3Axes da sa db sb dc sc (b - dst.base)
      vc < dc ∧ vb < db ∧ va < da ∧ xb < alignUp (2 * outW) 64 := by
    rcases hW with hCo | hRow
    · unfold NeViewDstPort.coordOf at hCo
      by_cases hlt : b < dst.base
      · simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false] at hCo
      · simp only [hlt, ↓reduceIte] at hCo
        generalize hAx : dst.orderedAxes batchN outC h = ax at hCo ⊢
        rcases ax with ⟨da, sa, db, sb, dc, sc⟩; dsimp only at hCo ⊢
        generalize hDec : decode3Axes da sa db sb dc sc (b - dst.base) = t at hCo ⊢
        rcases t with ⟨vc, vb, va, xb⟩; dsimp only at hCo ⊢
        by_cases hc : vc < dc ∧ vb < db ∧ va < da ∧ xb % 2 = 0 ∧ xb / 2 < outW
        · rcases hc with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨hlt, h1, h2, h3, Nat.lt_of_lt_of_le (by omega) (alignUp64_ge _)⟩
        · simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false] at hCo
    · unfold NeViewDstPort.inWrittenRow at hRow
      by_cases hlt : b < dst.base
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at hRow
      · simp only [hlt, hDma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRow
        exact ⟨hlt, hRow.1.1.1, hRow.1.1.2, hRow.1.2, hRow.2⟩
  rcases hGeo with ⟨hNotLt, hG⟩
  generalize hAx : dst.orderedAxes batchN outC h = ax at hG
  rcases ax with ⟨da, sa, db, sb, dc, sc⟩; dsimp only at hG
  generalize hDec : decode3Axes da sa db sb dc sc (b - dst.base) = t at hG
  rcases t with ⟨vc, vb, va, xb⟩; dsimp only at hG
  have hSum := hRec da sa db sb dc sc (b - dst.base)
  rw [hDec] at hSum; dsimp only at hSum
  have hUnp := unpack_orderedAxes_sum dst batchN outC h vc vb va
  rw [hAx] at hUnp; dsimp only at hUnp
  rcases hU : dst.axisOrder.unpack vc vb va with ⟨ni, oc, y⟩
  rw [hU] at hUnp; dsimp only at hUnp
  rcases hUnp with ⟨hBnds, hEq⟩
  rcases hBnds ⟨hG.1, hG.2.1, hG.2.2.1⟩ with ⟨hni, hoc, hy⟩
  refine ⟨ni, oc, y, xb, hni, hoc, hy, hG.2.2.2, ?_⟩
  omega

private theorem read_writeNeViewDstRegion_unwritten (buf : Surface UInt16) {dst : NeViewDstPort}
    {batchN outC h outW ext b : Nat} (hbEv : b % 2 = 0)
    (hCo : dst.coordOf batchN outC h outW b = none)
    (hRow : dst.inWrittenRow batchN outC h outW b = false)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW ext val).getD (b / 2) none = buf.getD (b / 2) none := by
  by_cases hLt : b / 2 < max buf.size ((dst.base + ext) / 2)
  · rw [Array.getD_eq_getD_getElem?]
    simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hLt, ↓reduceDIte, Option.getD_some,
      two_mul_div_two hbEv, hCo, hRow, Bool.false_eq_true, ↓reduceIte]
  · have hGeBuf : buf.size ≤ b / 2 := Nat.le_trans (Nat.le_max_left _ _) (Nat.not_lt.mp hLt)
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
    simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hLt, ↓reduceDIte, Array.getElem?_eq_none hGeBuf]

private theorem strided_cyclic_disjoint {R liveBase resBase kL rL kR rR liveW resW64 : Nat}
    (hrL : rL < liveW) (hrR : rR < resW64)
    (hCyc : if liveBase ≤ resBase then
        liveW ≤ (resBase - liveBase) % R ∧ (resBase - liveBase) % R + resW64 ≤ R
      else
        resW64 ≤ (liveBase - resBase) % R ∧ (liveBase - resBase) % R + liveW ≤ R)
    (hEq : liveBase + kL * R + rL = resBase + kR * R + rR) : False := by
  by_cases hLe : liveBase ≤ resBase
  · simp only [hLe, ↓reduceIte] at hCyc
    have hDiff : kL * R + rL = (resBase - liveBase) + kR * R + rR := by omega
    have hMod := congrArg (· % R) hDiff
    have hL : (kL * R + rL) % R = rL := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hR : ((resBase - liveBase) + kR * R + rR) % R = (resBase - liveBase) % R + rR := by
      rw [show (resBase - liveBase) + kR * R + rR = kR * R + ((resBase - liveBase) + rR) by omega,
        Nat.mul_add_mod_self_right, Nat.add_mod,
        Nat.mod_eq_of_lt (show rR < R by omega),
        Nat.mod_eq_of_lt (show (resBase - liveBase) % R + rR < R by omega)]
    rw [hL, hR] at hMod; omega
  · simp only [hLe, ↓reduceIte] at hCyc
    have hDiff : (liveBase - resBase) + kL * R + rL = kR * R + rR := by omega
    have hMod := congrArg (· % R) hDiff
    have hR : (kR * R + rR) % R = rR := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hL : ((liveBase - resBase) + kL * R + rL) % R = (liveBase - resBase) % R + rL := by
      rw [show (liveBase - resBase) + kL * R + rL = kL * R + ((liveBase - resBase) + rL) by omega,
        Nat.mul_add_mod_self_right, Nat.add_mod,
        Nat.mod_eq_of_lt (show rL < R by omega),
        Nat.mod_eq_of_lt (show (liveBase - resBase) % R + rL < R by omega)]
    rw [hL, hR] at hMod; omega

private theorem stridedChw_inWrittenRow_true {base outRowSt ch r xb : Nat} {d : TensorDims}
    (hRowGe : surfRow d ≤ outRowSt) (hRow64 : outRowSt % 64 = 0)
    (hch : ch < d.c) (hr : r < d.h) (hxb : xb < alignUp (2 * d.w) 64) :
    (stridedChwPort base d outRowSt).inWrittenRow d.c d.h d.w
      ((stridedChwPort base d outRowSt).extent d.c d.h d.w)
      (base + ch * (d.h * outRowSt) + r * outRowSt + xb) = true := by
  have hxbLtR : xb < outRowSt := Nat.lt_of_lt_of_le hxb hRowGe
  have hRowPlaneLt : r * outRowSt + xb < d.h * outRowSt := mul_add_lt_mul hr hxbLtR
  have hExt : (stridedChwPort base d outRowSt).extent d.c d.h d.w =
      alignUp (2 * d.w) 64 + ((d.h - 1) * outRowSt + (d.c - 1) * (d.h * outRowSt)) := by
    unfold stridedChwPort MemPort.extent; dsimp only
    have hM64 : ((d.h - 1) * outRowSt + (d.c - 1) * (d.h * outRowSt)) % 64 = 0 :=
      add_mod_zero_of_both (mul_mod_zero_of_right hRow64) (mul_mod_zero_of_right (mul_mod_zero_of_right (a := d.h) hRow64))
    rw [Nat.add_assoc (2 * d.w), alignUp_add_dvd _ _ 64 hM64]
  have hSumLt : ch * (d.h * outRowSt) + r * outRowSt + xb < (stridedChwPort base d outRowSt).extent d.c d.h d.w := by
    rw [hExt]
    have h1 := Nat.mul_le_mul_right (d.h * outRowSt) (Nat.le_sub_one_of_lt hch)
    have h2 := Nat.mul_le_mul_right outRowSt (Nat.le_sub_one_of_lt hr)
    omega
  unfold stridedChwPort MemPort.inWrittenRow; dsimp only
  have hNotLt : ¬(base + ch * (d.h * outRowSt) + r * outRowSt + xb < base) := by omega
  have hNotGe : ¬(base + (stridedChwPort base d outRowSt).extent d.c d.h d.w ≤
      base + ch * (d.h * outRowSt) + r * outRowSt + xb) := by omega
  have hSub : base + ch * (d.h * outRowSt) + r * outRowSt + xb - base =
      ch * (d.h * outRowSt) + (r * outRowSt + xb) := by omega
  simp only [hNotLt, hNotGe, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hSub]
  rw [(div_mod_linear (a := ch) hRowPlaneLt).1, (div_mod_linear (a := ch) hRowPlaneLt).2,
    (div_mod_linear (a := r) hxbLtR).1, (div_mod_linear (a := r) hxbLtR).2]
  simp only [hch, hr, hxb, decide_true, Bool.and_self]

private theorem writeNeViewBuf_step_stridedChw
    {st : ProgState} {out0 : ValidatedSurface} {dst : NeViewDstPort}
    {batchN outC h outW outRowSt : Nat} {outDims : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hNotL2 : dst.target ≠ .l2) (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hOutW : outW = outDims.w) (hRowGe : surfRow outDims ≤ outRowSt) (hRow64 : outRowSt % 64 = 0)
    (hExtEq : dst.extent batchN outC h outW = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w)
    (hCoordMap : ∀ ni < batchN, ∀ oc < outC, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt)
    (outT : Tensor UInt16 outDims) (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        val ni oc y ox = some (outT ch r col)) :
    let dstReg : MemRegion := MemRegion.mk dst.target (stridedChwPort dst.base outDims outRowSt)
    RegionValid dstReg outDims ∧
    ∃ st', st.writeNeViewBuf dst batchN outC h outW val = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  intro dstReg
  have hRow2W : 2 * outDims.w ≤ outRowSt := Nat.le_trans (alignUp64_ge _) hRowGe
  have hDstV : RegionValid dstReg outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase, hRow64, mul_mod_zero_of_right hRow64, hRow2W, Nat.le_refl _⟩⟩
  have hReadSame : ∀ buf (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := fun buf ch r col => by
    obtain ⟨ni, oc, y, ox, hni, hoc, hy, hox, hOff, hVal⟩ := hMatch ch r col
    rw [← hOff, read_writeNeViewDstRegion_same buf hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox val, hVal]
  have hReadOutsideRow : ∀ buf b, b % 2 = 0 →
      (stridedChwPort dst.base outDims outRowSt).inWrittenRow outDims.c outDims.h outDims.w
        ((stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w) b = false →
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD (b / 2) none =
        buf.getD (b / 2) none := fun buf b hbEv hRowF => by
    have hNotW : dst.coordOf batchN outC h outW b = none ∧ dst.inWrittenRow batchN outC h outW b = false := by
      have hContra : ¬(dst.coordOf batchN outC h outW b ≠ none ∨ dst.inWrittenRow batchN outC h outW b = true) := by
        intro hOr
        obtain ⟨ni, oc, y, xb, hni, hoc, hy, hxb, hbEq⟩ := neView_written_elim hDma hOr
        obtain ⟨ch, hch, r, hr, hSumEq⟩ := hCoordMap ni hni oc hoc y hy
        have hbEq' : b = dst.base + ch * (outDims.h * outRowSt) + r * outRowSt + xb := by omega
        rw [hbEq', stridedChw_inWrittenRow_true hRowGe hRow64 hch hr (hOutW ▸ hxb)] at hRowF
        cases hRowF
      cases hc : dst.coordOf batchN outC h outW b with
      | some _ => exact absurd (Or.inl (by rw [hc]; simp)) hContra
      | none =>
        cases hr : dst.inWrittenRow batchN outC h outW b with
        | true => exact absurd (Or.inr hr) hContra
        | false => exact ⟨rfl, rfl⟩
    exact read_writeNeViewDstRegion_unwritten buf hbEv hNotW.1 hNotW.2 val
  have hReadLive : ∀ buf (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      targetsAlias dst.target liveReg.target = true →
      regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hLiveElem hAlias hDisj ch r col
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    unfold regionDisjointFromStridedWrite at hDisj
    cases hRegD : regionDisjointFromWrite dstReg outDims liveReg liveD with
    | true =>
      dsimp only [regionDisjointFromWrite, dstReg] at hRegD
      simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hRegD
      rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
      have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
          dst.base + dst.extent batchN outC h outW ≤ liveReg.port.offset ch.val r.val col.val := by
        change dst.base + _ ≤ _ ∨ _ ≤ dst.base at hRegD; rw [← hExtEq] at hRegD
        rcases hRegD with h1 | h2
        · exact Or.inr (Nat.le_trans h1 hbLo)
        · exact Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h2)
      rw [read_writeNeViewDstRegion_disjoint buf hDma hBase hNotL2 hHSt hCSt hNSt hAx hbEv hDisjB val]
      exact hLiveElem ch r col
    | false =>
      simp only [hRegD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj
      rcases hDisj with ⟨⟨⟨⟨⟨⟨_, hLiveLay⟩, _⟩, hLiveH⟩, _⟩, hLiveC⟩, hCyc⟩
      have hNotW : dst.coordOf batchN outC h outW (liveReg.port.offset ch.val r.val col.val) = none ∧
          dst.inWrittenRow batchN outC h outW (liveReg.port.offset ch.val r.val col.val) = false := by
        have hContra : ¬(dst.coordOf batchN outC h outW (liveReg.port.offset ch.val r.val col.val) ≠ none ∨
            dst.inWrittenRow batchN outC h outW (liveReg.port.offset ch.val r.val col.val) = true) := by
          intro hOr
          obtain ⟨ni, oc, y, xb, hni, hoc, hy, hxb, hbEq⟩ := neView_written_elim hDma hOr
          obtain ⟨ch', _, r', _, hSumEq⟩ := hCoordMap ni hni oc hoc y hy
          have hResForm : liveReg.port.offset ch.val r.val col.val = dst.base + (ch' * outDims.h + r') * outRowSt + xb := by
            have : ch' * (outDims.h * outRowSt) + r' * outRowSt = (ch' * outDims.h + r') * outRowSt := by
              rw [Nat.add_mul, Nat.mul_assoc]
            omega
          have hLiveCmul : ∃ qc, ch.val * liveReg.port.chanStride = qc * outRowSt := by
            rcases hLiveC with hc1 | hmod
            · exact ⟨0, by rw [Nat.lt_one_iff.mp (hc1 ▸ ch.isLt : ch.val < 1)]; simp⟩
            · refine ⟨ch.val * (liveReg.port.chanStride / outRowSt), ?_⟩
              have hdiv := Nat.div_add_mod liveReg.port.chanStride outRowSt
              rw [hmod, Nat.add_zero, Nat.mul_comm] at hdiv
              rw [Nat.mul_assoc, hdiv]
          have hLiveHmul : ∃ qh, r.val * liveReg.port.rowStride = qh * outRowSt := by
            rcases hLiveH with hh1 | hEqR
            · exact ⟨0, by rw [Nat.lt_one_iff.mp (hh1 ▸ r.isLt : r.val < 1)]; simp⟩
            · exact ⟨r.val, by rw [hEqR]⟩
          rcases hLiveCmul with ⟨qc, hqc⟩
          rcases hLiveHmul with ⟨qh, hqh⟩
          have hLiveForm : liveReg.port.offset ch.val r.val col.val = liveReg.port.base + (qc + qh) * outRowSt + 2 * col.val := by
            unfold MemPort.offset; rw [hqc, hqh, Nat.add_mul]; omega
          have hCyc' : if liveReg.port.base ≤ dst.base then
              2 * liveD.w ≤ (dst.base - liveReg.port.base) % outRowSt ∧
              (dst.base - liveReg.port.base) % outRowSt + alignUp (2 * outDims.w) 64 ≤ outRowSt
            else
              alignUp (2 * outDims.w) 64 ≤ (liveReg.port.base - dst.base) % outRowSt ∧
              (liveReg.port.base - dst.base) % outRowSt + 2 * liveD.w ≤ outRowSt := by
            by_cases hLe : liveReg.port.base ≤ dst.base
            · simp only [dstReg, hLe, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hCyc ⊢
              exact hCyc
            · simp only [dstReg, hLe, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hCyc ⊢
              exact hCyc
          exact strided_cyclic_disjoint (mul2_lt_mul2 col.isLt) (hOutW ▸ hxb) hCyc' (hLiveForm.symm.trans hResForm)
        cases hc : dst.coordOf batchN outC h outW (liveReg.port.offset ch.val r.val col.val) with
        | some _ => exact absurd (Or.inl (by rw [hc]; simp)) hContra
        | none =>
          cases hr : dst.inWrittenRow batchN outC h outW (liveReg.port.offset ch.val r.val col.val) with
          | true => exact absurd (Or.inr hr) hContra
          | false => exact ⟨rfl, rfl⟩
      rw [read_writeNeViewDstRegion_unwritten buf hbEv hNotW.1 hNotW.2 val]
      exact hLiveElem ch r col
  rcases hOuts with ⟨y0, hy0⟩
  refine ⟨hDstV, ?_⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | l2 => exact absurd ht hNotL2
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeNeViewDstRegion y0 dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by
        unfold ProgState.writeNeViewBuf; rw [ht, hy0]; dsimp only
        rw [view_singleton_out_any out0 y0]; simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, st', y'],
      ⟨y', rfl⟩, ⟨y', by simp only [dstReg, ProgState.readBuf, ht, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rw [hy0] at hy1; simp only [st', Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2
        rw [← hy1.1.2, ← hy2.1.2]
        exact hReadOutsideRow y0 b hbEv hRowF⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => ?_⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha; simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        exact ⟨y', by simp only [ProgState.readBuf, hlt, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte],
          hReadLive y0 liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; exact beq_self_eq_true _) hDisj⟩
      · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead; cases hRead
  | scratch scSz =>
    let sc' := writeNeViewDstRegion st.scratch dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨sc', by simp only [dstReg, ProgState.readBuf, ht, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        rw [hy0] at hy1; simp only [st', hy0, Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2; rw [← hy1.1.2, ← hy2.1.2]⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => by
        cases hlt : liveReg.target with
        | scratch _ => simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
                       exact ⟨sc', by simp only [ProgState.readBuf, hlt, st'], hReadLive st.scratch liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; rfl) hDisj⟩
        | _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩⟩

/-- Shared final assembly for DMA `.neView` tasks writing strided CHW `outDims` with explicit `outRowSt`. -/
private theorem neView_dma_step_strided_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite} {st : ProgState}
    {batchN c h w th outRowSt : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutNorm : TensorNormed outDims outT)
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hDstDma : dst.isL2 = false)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hOutW : (if ctrl.transposeCW then c else w) = outDims.w)
    (hRowGe : surfRow outDims ≤ outRowSt) (hRow64 : outRowSt % 64 = 0)
    (hExtEq : dst.extent batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w) =
      (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w)
    (hCoordMap : ∀ ni < batchN, ∀ oc < (if ctrl.transposeCW then w else c), ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < (if ctrl.transposeCW then w else c) ∧ y < h ∧
        ox < (if ctrl.transposeCW then c else w) ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col))) :
    let dstReg := MemRegion.mk dst.target (stridedChwPort dst.base outDims outRowSt)
    let stages := srcStage?.toList ++ dstStage?.toList
    RegionValid dstReg outDims ∧ TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  have hDmaProps := decodeNeViewDstPort_dma_props hDecDst hDstDma
  simp only [ite_pair_eq ctrl.transposeCW w c c w] at hDmaProps
  rcases hDmaProps with ⟨hBase64, hH64, hC64, hN64, hNotL2, hNotIn, hAx⟩
  obtain ⟨hDstV, st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeNeViewBuf_step_stridedChw hOuts hOutPos hDstDma hBase64 hH64 hC64 hN64 hNotL2 hNotIn hOutMatch hAx
      hOutW hRowGe hRow64 hExtEq hCoordMap outT
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) hMatch
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc hAllRead hWb,
    hOuts', regionMatches_poisonL2 hDstV hDstM (fun hL2 => absurd hL2 hNotL2), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

-- ============================================================================
-- 2. `validateDagReshape_sound`
-- ============================================================================

private theorem flat_lt_inDims {inDims outDims : TensorDims}
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    (ch.val * outDims.h + r.val) * outDims.w + col.val < inDims.c * (inDims.h * inDims.w) := by
  rw [← Nat.mul_assoc, hCount]
  exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt

private theorem reshape_offset_match {base : Nat} {inDims outDims : TensorDims} {src : NeViewSrcPort}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w) (hBase : src.base = base)
    (hLayout :
      ((outDims.w = inDims.w ∧ (outDims.h = 1 ∨ src.hStride = surfRow inDims)) ∧
        (outDims.c = 1 ∨ src.cStride = outDims.h * surfRow inDims)) ∨
      (((inDims.w % 32 = 0 ∨ (inDims.c = 1 ∧ inDims.h = 1)) ∧
        (outDims.h = 1 ∨ src.hStride = 2 * outDims.w)) ∧ (outDims.c = 1 ∨ src.cStride = 2 * outDims.h * outDims.w)))
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    src.offset 0 ch.val r.val col.val =
      (canonChwPort base inDims).offset (flat / inHw) ((flat % inHw) / inDims.w) ((flat % inHw) % inDims.w) := by
  intro flat inHw
  have hFlatLt : flat < inDims.c * inHw := flat_lt_inDims hCount ch r col
  rcases hLayout with ⟨⟨hwEq, hhSt⟩, hcSt⟩ | ⟨⟨hDense, hhSt⟩, hcSt⟩
  · let row := ch.val * outDims.h + r.val; let q := row / inDims.h; let s := row % inDims.h
    have hs : s < inDims.h := Nat.mod_lt _ hInPos.2.1; have hCol : col.val < inDims.w := hwEq ▸ col.isLt
    have hRowEq : q * inDims.h + s = row := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hFlatEq : flat = q * inHw + (s * inDims.w + col.val) := by
      dsimp only [inHw]; rw [show flat = row * inDims.w + col.val by simp only [flat, row, hwEq], ← hRowEq, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rcases div_mod_linear (a := q) (mul_add_lt_mul hs hCol) with ⟨hd1, hm1⟩
    rcases div_mod_linear (a := s) hCol with ⟨hd2, hm2⟩
    unfold NeViewSrcPort.offset canonChwPort MemPort.offset
    rw [hBase, mul_eq_of_eq_one_or_eq ch.isLt hcSt, mul_eq_of_eq_one_or_eq r.isLt hhSt, hFlatEq, hd1, hm1, hd2, hm2]
    simp only [Nat.zero_mul, Nat.add_zero, surfPlane]
    rw [Nat.add_assoc base, ← Nat.mul_assoc ch.val, ← Nat.add_mul, Nat.add_assoc base (q * _), ← Nat.mul_assoc q, ← Nat.add_mul, hRowEq]
  · have hLhs : src.offset 0 ch.val r.val col.val = base + 2 * flat := by
      unfold NeViewSrcPort.offset; rw [hBase, mul_eq_of_eq_one_or_eq ch.isLt hcSt, mul_eq_of_eq_one_or_eq r.isLt hhSt]
      simp only [Nat.zero_mul, Nat.add_zero, flat]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
        show ch.val * (2 * outDims.h * outDims.w) = 2 * (ch.val * outDims.h * outDims.w) by rw [Nat.mul_assoc 2, Nat.mul_left_comm, ← Nat.mul_assoc ch.val],
        Nat.mul_left_comm r.val 2, Nat.add_assoc base, Nat.add_assoc base]
    rw [hLhs]; unfold canonChwPort MemPort.offset
    rcases hDense with hw32 | ⟨hc1, hh1⟩
    · have hRowEq : surfRow inDims = 2 * inDims.w :=
        alignUp_of_dvd (by rw [show (64 : Nat) = 2 * 32 from rfl, Nat.mul_mod_mul_left, hw32, Nat.mul_zero])
      have hPlaneEq : surfPlane inDims = 2 * inHw := by unfold surfPlane; rw [hRowEq]; exact Nat.mul_left_comm inDims.h 2 inDims.w
      rw [hRowEq, hPlaneEq]; dsimp only
      have hRecomb : (flat / inHw) * inHw + ((flat % inHw) / inDims.w) * inDims.w + (flat % inHw) % inDims.w = flat := by
        rw [Nat.add_assoc, Nat.mul_comm ((flat % inHw) / inDims.w), Nat.div_add_mod, Nat.mul_comm (flat / inHw), Nat.div_add_mod]
      rw [Nat.add_assoc base, Nat.add_assoc base, Nat.mul_left_comm (flat / inHw) 2, Nat.mul_left_comm ((flat % inHw) / inDims.w) 2, ← Nat.mul_add, ← Nat.mul_add, hRecomb]
    · have hLtHw : flat < inHw := by rw [hc1, Nat.one_mul] at hFlatLt; exact hFlatLt
      have hLtW : flat < inDims.w := by simpa only [inHw, hh1, Nat.one_mul] using hLtHw
      rw [Nat.div_eq_of_lt hLtHw, Nat.mod_eq_of_lt hLtHw, Nat.div_eq_of_lt hLtW, Nat.mod_eq_of_lt hLtW]; simp only [Nat.zero_mul, Nat.add_zero]

private theorem writeNeViewBuf_batch1_ignore_ni {st : ProgState} {dst : NeViewDstPort} {c h w : Nat}
    (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hCoord : ∀ b, dst.coordOf 1 c h w b = ((dst.toMemRegion3D c h w).port.coordOf c h w b).map fun p => (0, p.1, p.2.1, p.2.2)) :
    st.writeNeViewBuf dst 1 c h w val = st.writeNeViewBuf dst 1 c h w (fun _ => val 0) := by
  have hReg : ∀ buf, writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) val =
      writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) (fun _ => val 0) := fun buf => by
    unfold writeNeViewDstRegion; congr 1; funext i; rw [hCoord (2 * i.val)]
    cases (dst.toMemRegion3D c h w).port.coordOf c h w (2 * i.val) <;> rfl
  unfold ProgState.writeNeViewBuf; cases dst.target <;> simp only [hReg]

private theorem neView_l2_stage_disjoint {target : Target} {ws : Array DecodedWrite}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {outDims : TensorDims} {th : Nat}
    {ctrl : NeViewCtrl} {srcStage? dstStage? : Option L2Range}
    (hDstTgt : (dst.toMemRegion3D outDims.c outDims.h outDims.w).target = dst.target)
    (hDstExt : dst.extent 1 outDims.c outDims.h outDims.w = (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.extent outDims.c outDims.h outDims.w)
    (hDecDstSt : decodeNeViewDstStage target ws dst outDims.c outDims.w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst 1 outDims.c outDims.h outDims.w outDims.c outDims.w srcStage? dstStage?) = .ok ()) :
    (dst.toMemRegion3D outDims.c outDims.h outDims.w).target = .l2 →
    ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
      r.disjoint (L2Range.mk (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base
        ((dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base +
          (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.extent outDims.c outDims.h outDims.w)) = true := by
  intro hL23 r hr; have hL2 : dst.target = .l2 := hDstTgt ▸ hL23
  have hDstNone := decodeNeViewDstStage_none_of_l2 hDecDstSt hL2; subst hDstNone
  cases hss : srcStage? with
  | none => simp only [hss, Option.toList_none, List.append_nil, List.not_mem_nil] at hr
  | some s =>
    simp only [hss, Option.toList_some, Option.toList_none, List.append_nil, List.mem_singleton] at hr; subst hr
    have hBase3 : (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base = dst.base := by
      unfold NeViewDstPort.toMemRegion3D; cases dst.isL2 <;> rfl
    rw [hss] at hL2Ok
    simp only [neViewL2Accesses, hL2, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none, List.append_nil] at hL2Ok
    rw [hBase3, ← hDstExt]
    exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _)) (List.mem_singleton_self _) (Or.inl rfl)

theorem validateDagReshape_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {applyNorm : Bool}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hNormReq : applyNorm = false → TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagReshape info out0 ws inDims outDims srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let inHw := inDims.h * inDims.w
      have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
      have hFlatLt : flat < inDims.c * inHw := by
        have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ch.isLt)
        have hB : (ch.val * outDims.h + r.val) * outDims.w + col.val < outDims.c * outDims.h * outDims.w :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _)
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hA)
        rw [← Nat.mul_assoc, hCount]; exact hB
      let v := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      if applyNorm then neNorm v else v
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagReshape at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply except_bind_6_elim hVal; clear hVal; intro dTup _ th ctrl _ _ hDims hDimsEq hTh hCtrl hNotT hSrc2 hVal
  rcases dTup with ⟨batchN, c, h, w⟩; dsimp only at hDimsEq hTh hCtrl hVal
  apply except_bind_elim hVal; clear hVal; intro src hDecSrc hVal
  apply guardOk_5_elim hVal; clear hVal; intro _ hCanonEq hSrcTB _ hLayB hVal
  apply except_bind_elim hVal; clear hVal; intro dst hDecDst hVal
  apply guardOk_elim hVal; clear hVal; intro hOrd hVal
  apply guardOk_elim hVal; clear hVal; intro hOutMatch hTail
  apply neView_tail_elim hTail; clear hTail
  intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
  have hDimsEq' := guardOk_ok_dag hDimsEq; clear hDimsEq
  have hNotT' : ctrl.transposeCW = false := by simpa only [Bool.not_eq_true'] using guardOk_ok_dag hNotT
  clear hNotT
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq'
  rcases hDimsEq' with ⟨⟨⟨hBEq, hCEq⟩, hHEq⟩, hWEq⟩; subst batchN c h w hDstRegEq hStagesEq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hLayB
  rcases decodeNeViewDstPort_toMemRegion3D_props hOutPos hDecDst hOrd with ⟨hDstStr, hDstTgt, hNotIn, hDstExt, hDstCoord, hDstInRow⟩
  have hDstV : RegionValid (dst.toMemRegion3D outDims.c outDims.h outDims.w) outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  have hOutNorm : TensorNormed outDims outT := fun ch r col => by
    dsimp only [outT]; cases hAN : applyNorm with
    | true => simp only [↓reduceIte]; exact neNorm_neNorm _
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hNormReq hAN _ _ _
  obtain ⟨hSrcBase, srcBuf, hReadSrc, hSrcElem0⟩ := canonSrc_read hSrcM hCanonEq hSrcTB
  clear hCanonEq hSrcTB
  have hSrcElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset 0 ch.val r.val col.val / 2) none).map neNorm = some (outT ch r col) := fun ch r col => by
    have hOff := reshape_offset_match hInPos hCount hSrcBase hLayB ch r col; dsimp only at hOff
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val; let inHw := inDims.h * inDims.w
    have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
    have hFlatLt : flat < inDims.c * inHw := flat_lt_inDims hCount ch r col
    have hEl := hSrcElem0 ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
      ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
    rw [hOff]; dsimp only [canonChwPort, MemPort.offset]; rw [← hSrcBase, hEl]
    dsimp only [outT, flat, inHw, Option.map]
    cases hAN : applyNorm with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]; exact hNormReq hAN _ _ _
  have hAllRead : ∀ ni < 1, ∀ ch < outDims.c, ∀ y < outDims.h, ∀ x < outDims.w,
      (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true := fun ni hni ch hch y hy x hx => by
    cases Nat.lt_one_iff.mp hni; exact isSome_of_map_eq_some (hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩)
  obtain ⟨st', hWb3, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeBuf_step hOuts hDstV (hDstTgt ▸ hNotIn) hOutMatch outT (fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm) hSrcElem
  have hWb : st.writeNeViewBuf dst 1 outDims.c outDims.h outDims.w
      (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) = .ok st' := by
    rw [writeNeViewBuf_batch1_ignore_ni _ hDstCoord, writeNeViewBuf_eq_writeBuf hDstTgt hDstExt hDstCoord hDstInRow]; exact hWb3
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc (by rw [hNotT']; exact hDecDst)
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hSrcDstDisj) hDecSrcSt hDecDstSt
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hL2Ok) hReadSrc hAllRead
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hWb),
    hOuts', regionMatches_poisonL2 hDstV hDstM (neView_l2_stage_disjoint hDstTgt hDstExt hDecDstSt hL2Ok), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

-- ============================================================================
-- 3. `validateDagTranspose_sound`
-- ============================================================================

private theorem elem_cons_false {a b : Nat} {xs : List Nat}
    (h : List.elem a (b :: xs) = false) : a ≠ b ∧ List.elem a xs = false := by
  unfold List.elem at h
  cases hab : (a == b) with
  | true => simp only [hab] at h; cases h
  | false => simp only [hab] at h; exact ⟨beq_eq_false_iff_ne.mp hab, h⟩

private theorem nat_lt4_ne0 {n : Nat} (hlt : n < 4) (hne : 0 ≠ n) : n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact absurd rfl hne
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (Or.inl rfl)
  | 3 => exact Or.inr (Or.inr rfl)
  | _ + 4 => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

theorem validPerm4_cases {perm : Array Nat}
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true) :
    perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
    perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1] := by
  obtain ⟨b, c, d, hEq⟩ : ∃ b c d, perm = #[0, b, c, d] := by
    rcases perm with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩⟩ <;> try cases hSz
    exact ⟨b, c, d, congrArg (fun x => #[x, b, c, d]) h0⟩
  subst hEq; unfold isValidPerm at hV
  simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq, listNodupB, Bool.not_eq_true'] at hV
  have hsz4 : (#[0, b, c, d] : Array Nat).size = 4 := rfl
  have hb : b < 4 := hV.1 1 (hsz4 ▸ Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  have hc : c < 4 := hV.1 2 (hsz4 ▸ Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  have hd : d < 4 := hV.1 3 (hsz4 ▸ Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  rcases elem_cons_false hV.2.1 with ⟨hb0, h1⟩
  rcases elem_cons_false h1 with ⟨hc0, h2⟩
  rcases elem_cons_false h2 with ⟨hd0, _⟩
  rcases elem_cons_false hV.2.2.1 with ⟨hbc, h3⟩
  rcases elem_cons_false h3 with ⟨hbd, _⟩
  rcases elem_cons_false hV.2.2.2.1 with ⟨hcd, _⟩
  clear hV hSz h0 hsz4
  rcases nat_lt4_ne0 hb hb0 with rfl | rfl | rfl <;>
    rcases nat_lt4_ne0 hc hc0 with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hbc
    | (rcases nat_lt4_ne0 hd hd0 with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hbd | exact absurd rfl hcd
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

private abbrev TransposeOutT (inDims outDims : TensorDims) (perm : Array Nat)
    (t : Tensor UInt16 inDims) : Tensor UInt16 outDims := fun ch r col =>
  let inC := transposeReadCoord perm ch.val r.val col.val 1
  let inH := transposeReadCoord perm ch.val r.val col.val 2
  let inW := transposeReadCoord perm ch.val r.val col.val 3
  if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
    t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
  else 0x0000

private abbrev tmodePos (perm : Array Nat) (ax : Nat) : Nat :=
  if perm[1]! == ax then 1 else if perm[2]! == ax then 2 else if perm[3]! == ax then 3 else 0

private abbrev TModeChecks (inDims outDims : TensorDims) (perm : Array Nat)
    (batchN c h w oc outRowSt : Nat) (src : NeViewSrcPort) (dst : NeViewDstPort) : Prop :=
  let aC := perm[3]!; let aOther := 3 - aC
  let (aN, aH) := if dimAt inDims aOther > 1 && tmodePos perm aOther < tmodePos perm 3 then (aOther, 0) else (0, aOther)
  (batchN == dimAt inDims aN && c == dimAt inDims aC && h == dimAt inDims aH && w == inDims.w) = true ∧
  ((batchN == 1 || src.nStride == dims4DStride inDims aN) &&
   (c == 1 || src.cStride == dims4DStride inDims aC) &&
   (h == 1 || src.hStride == dims4DStride inDims aH)) = true ∧
  ((batchN == 1 || dst.nStride == dims4DStrideWithRow outDims outRowSt (tmodePos perm aN)) &&
   (oc == 1 || dst.cStride == dims4DStrideWithRow outDims outRowSt (tmodePos perm 3)) &&
   (h == 1 || dst.hStride == dims4DStrideWithRow outDims outRowSt (tmodePos perm aH))) = true

private theorem transposeOut_eq {inDims outDims : TensorDims} {perm : Array Nat}
    {t : Tensor UInt16 inDims} {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w} {ic iy ix : Nat}
    (hic : ic < inDims.c) (hiy : iy < inDims.h) (hix : ix < inDims.w)
    (h1 : transposeReadCoord perm ch.val r.val col.val 1 = ic)
    (h2 : transposeReadCoord perm ch.val r.val col.val 2 = iy)
    (h3 : transposeReadCoord perm ch.val r.val col.val 3 = ix) :
    TransposeOutT inDims outDims perm t ch r col = t ⟨ic, hic⟩ ⟨iy, hiy⟩ ⟨ix, hix⟩ := by
  dsimp only [TransposeOutT]; subst h1 h2 h3; simp only [hic, hiy, hix, and_self, ↓reduceDIte]

private theorem norm_some_eq {inDims : TensorDims} {t : Tensor UInt16 inDims}
    (hNorm : TensorNormed inDims t) {buf : Surface UInt16} {idx : Nat}
    {ic : Fin inDims.c} {iy : Fin inDims.h} {ix : Fin inDims.w} {v : UInt16}
    (hRead : buf.getD idx none = some (t ic iy ix)) (hv : v = t ic iy ix) :
    (buf.getD idx none).map neNorm = some v := by
  rw [hRead, hv]; exact congrArg some (hNorm ic iy ix)

private theorem dst_1ch_stridedChw {dst : NeViewDstPort} {outDims : TensorDims} {outRowSt : Nat} (hDma : dst.isL2 = false)
    (hCSt : outDims.c = 1 ∨ dst.cStride = outDims.h * outRowSt) (hHSt : outDims.h = 1 ∨ dst.hStride = outRowSt) :
    dst.extent 1 outDims.c outDims.h outDims.w = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < 1, ∀ oc < outDims.c, ∀ y < outDims.h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      dst.offset 0 ch.val r.val col.val = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val := by
  refine ⟨?_, fun ni hni oc hoc y hy => ?_, fun ch r col => ?_⟩
  · unfold NeViewDstPort.extent stridedChwPort MemPort.extent
    simp only [hDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [pred_mul_eq_of_eq_one_or_eq hCSt, pred_mul_eq_of_eq_one_or_eq hHSt]
  · cases Nat.lt_one_iff.mp hni
    refine ⟨oc, hoc, y, hy, ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [mul_eq_of_eq_one_or_eq hoc hCSt, mul_eq_of_eq_one_or_eq hy hHSt]
  · unfold NeViewDstPort.offset stridedChwPort MemPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq ch.isLt hCSt, mul_eq_of_eq_one_or_eq r.isLt hHSt]

private theorem dst_nch_stridedChw {dst : NeViewDstPort} {outDims : TensorDims} {outRowSt : Nat} (hDma : dst.isL2 = false)
    (hNSt : outDims.c = 1 ∨ dst.nStride = outDims.h * outRowSt) (hCSt : outDims.h = 1 ∨ dst.cStride = outRowSt) :
    dst.extent outDims.c outDims.h 1 outDims.w = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < outDims.c, ∀ oc < outDims.h, ∀ y < 1,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      dst.offset ch.val r.val 0 col.val = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val := by
  refine ⟨?_, fun ni hni oc hoc y hy => ?_, fun ch r col => ?_⟩
  · unfold NeViewDstPort.extent stridedChwPort MemPort.extent
    simp only [hDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [pred_mul_eq_of_eq_one_or_eq hNSt, pred_mul_eq_of_eq_one_or_eq hCSt]
  · cases Nat.lt_one_iff.mp hy
    refine ⟨ni, hni, oc, hoc, ?_⟩
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq hni hNSt, mul_eq_of_eq_one_or_eq hoc hCSt]
  · unfold NeViewDstPort.offset stridedChwPort MemPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq ch.isLt hNSt, mul_eq_of_eq_one_or_eq r.isLt hCSt]

private theorem transpose_plain_branch
    {inDims outDims : TensorDims} {perm : Array Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims} {batchN c h w : Nat}
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false)
    (hPermCases : perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
      perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1])
    (hOutC : outDims.c = dimAt inDims perm[1]!) (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hWPres : perm[3]! = 3 ∨ (inDims.w = 1 ∧ outDims.w = 1))
    (hDimsP : ((batchN = 1 ∧ c = outDims.c) ∧ h = outDims.h) ∧ w = outDims.w)
    (hSrcSt : (c = 1 ∨ src.cStride = dims4DStride inDims perm[1]!) ∧ (h = 1 ∨ src.hStride = dims4DStride inDims perm[2]!))
    (hDstSt : (c = 1 ∨ dst.cStride = surfPlane outDims) ∧ (h = 1 ∨ dst.hStride = surfRow outDims)) :
    dst.extent batchN c h w = (stridedChwPort dst.base outDims (surfRow outDims)).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < c, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * surfRow outDims) + r * surfRow outDims) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < c ∧ y < h ∧ ox < w ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims (surfRow outDims)).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  rcases hDimsP with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rcases dst_1ch_stridedChw (outRowSt := surfRow outDims) hDstDma hDstSt.1 hDstSt.2 with ⟨hExtEq, hCMap, hDstOff⟩
  have hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.offset 0 ch.val r.val col.val = src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        TransposeOutT inDims outDims perm t ch r col = t ic iy ix := fun ch r col => by
    unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq ch.isLt hSrcSt.1, mul_eq_of_eq_one_or_eq r.isLt hSrcSt.2]
    clear hSrcSt hDstSt hExtEq hCMap hDstOff hCanonRead hNorm hDstDma
    have hZ : ∀ {k n : Nat}, k < n → n = 1 → k = 0 := fun hk hn => Nat.lt_one_iff.mp (hn ▸ hk)
    have hL : ∀ {k a b : Nat}, k < a → a = b → k < b := fun hk h => h ▸ hk
    rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨ch.val, hL ch.isLt hOutC⟩, ⟨r.val, hL r.isLt hOutH⟩, ⟨col.val, hL col.isLt hOutW⟩, rfl, transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨ch.val, hL ch.isLt hOutC⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩,
        by change src.base + ch.val * surfPlane inDims + r.val * 2 + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ r.isLt (hOutH.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · exact ⟨⟨r.val, hL r.isLt hOutH⟩, ⟨ch.val, hL ch.isLt hOutC⟩, ⟨col.val, hL col.isLt hOutW⟩,
        by change src.base + ch.val * surfRow inDims + r.val * surfPlane inDims + 2 * col.val = _; rw [Nat.add_right_comm src.base],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩, ⟨r.val, hL r.isLt hOutH⟩,
        by change src.base + ch.val * surfRow inDims + r.val * 2 + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ r.isLt (hOutH.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨r.val, hL r.isLt hOutH⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩,
        by change src.base + ch.val * 2 + r.val * surfPlane inDims + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ ch.isLt (hOutC.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩, ⟨ch.val, hL ch.isLt hOutC⟩,
        by change src.base + ch.val * 2 + r.val * surfRow inDims + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ ch.isLt (hOutC.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
  refine ⟨hExtEq, hCMap, fun ni hni ch' hch' y hy x hx => ?_, fun ch r col => ?_⟩
  · cases Nat.lt_one_iff.mp hni
    obtain ⟨ic, iy, ix, hOff, _⟩ := hMap ⟨ch', hch'⟩ ⟨y, hy⟩ ⟨x, hx⟩; rw [hOff, hCanonRead ic iy ix]; rfl
  · obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMap ch r col
    exact ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one, ch.isLt, r.isLt, col.isLt,
      hDstOff ch r col, norm_some_eq hNorm (hOff ▸ hCanonRead ic iy ix) hOutEq⟩

private theorem src_off_nch {src : NeViewSrcPort} {d1 d2 s1 s2 a b x : Nat}
    (ha : a < d1) (hb : b < d2) (h1 : d1 = 1 ∨ src.nStride = s1) (h2 : d2 = 1 ∨ src.cStride = s2) :
    src.offset a b 0 x = src.base + a * s1 + b * s2 + 2 * x := by
  unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
  rw [mul_eq_of_eq_one_or_eq ha h1, mul_eq_of_eq_one_or_eq hb h2]

private theorem src_off_1ch {src : NeViewSrcPort} {d1 d2 s1 s2 a b x : Nat}
    (ha : a < d1) (hb : b < d2) (h1 : d1 = 1 ∨ src.cStride = s1) (h2 : d2 = 1 ∨ src.hStride = s2) :
    src.offset 0 a b x = src.base + a * s1 + b * s2 + 2 * x := by
  unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
  rw [mul_eq_of_eq_one_or_eq ha h1, mul_eq_of_eq_one_or_eq hb h2]

private theorem tmode_nch_branch {inDims outDims : TensorDims} {perm : Array Nat}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims}
    {batchN c h w outRowSt : Nat} (sN sC : Nat)
    (hPosC : 0 < outDims.c) (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false) (hOutH : outDims.h = inDims.w)
    (hT : TModeChecks inDims outDims perm batchN c h w w outRowSt src dst)
    (hD : dimAt inDims (3 - perm[3]!) = outDims.c) (hDC : dimAt inDims perm[3]! = outDims.w)
    (hSN : dims4DStride inDims (3 - perm[3]!) = sN) (hSC : dims4DStride inDims perm[3]! = sC)
    (hP1 : tmodePos perm (3 - perm[3]!) = 1) (hP2 : tmodePos perm 3 = 2)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.base + ch.val * sN + col.val * sC + 2 * r.val =
          src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        TransposeOutT inDims outDims perm t ch r col = t ic iy ix) :
    c = outDims.w ∧
    dst.extent batchN w h c = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < w, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  have hUnp : batchN = outDims.c ∧ c = outDims.w ∧ h = 1 ∧ w = inDims.w ∧
      (outDims.c = 1 ∨ src.nStride = sN) ∧ (outDims.w = 1 ∨ src.cStride = sC) ∧
      (outDims.c = 1 ∨ dst.nStride = outDims.h * outRowSt) ∧ (inDims.w = 1 ∨ dst.cStride = outRowSt) := by
    dsimp only [TModeChecks] at hT
    have hc : (decide (dimAt inDims (3 - perm[3]!) > 1) && decide (tmodePos perm (3 - perm[3]!) < tmodePos perm 3)) = decide (outDims.c > 1) := by
      rw [hD, hP1, hP2]; simp only [show decide (1 < 2) = true from rfl, Bool.and_true]
    rw [hc] at hT
    by_cases hgt : outDims.c > 1
    · simp only [hgt, decide_true, ↓reduceIte] at hT; rw [hD, hDC, hSN, hSC, hP1, hP2] at hT
      simp only [dimAt, dims4DStride, dims4DStrideWithRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ⟨⟨h1, h2⟩, _⟩, ⟨⟨h3, h4⟩, _⟩⟩; exact ⟨rfl, rfl, rfl, rfl, h1, h2, h3, h4⟩
    · have hd1 : outDims.c = 1 := Nat.le_antisymm (Nat.not_lt.mp hgt) hPosC
      simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at hT; rw [hD, hDC, hSC, hP2] at hT
      simp only [dimAt, dims4DStride, dims4DStrideWithRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ⟨⟨_, h2⟩, _⟩, ⟨⟨_, h4⟩, _⟩⟩; exact ⟨hd1.symm, rfl, hd1, rfl, Or.inl hd1, h2, Or.inl hd1, h4⟩
  clear hT; rcases hUnp with ⟨rfl, rfl, rfl, rfl, hSN', hSC', hDN', hDC'⟩
  rcases dst_nch_stridedChw (outRowSt := outRowSt) hDstDma hDN' (hOutH.symm ▸ hDC') with ⟨hExtEq, hCMap, hDstOff⟩
  have hElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset ch.val col.val 0 r.val / 2) none).map neNorm =
        some (TransposeOutT inDims outDims perm t ch r col) := fun ch r col => by
    obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMap ch r col
    exact norm_some_eq hNorm ((src_off_nch ch.isLt col.isLt hSN' hSC').trans hOff ▸ hCanonRead ic iy ix) hOutEq
  exact ⟨rfl, by rw [← hOutH]; exact hExtEq,
    fun ni hni oc hoc y hy => hCMap ni hni oc (hOutH.symm ▸ hoc) y hy,
    fun ni hni ch' hch' y hy x hx => by
      cases Nat.lt_one_iff.mp hy; exact isSome_of_map_eq_some (hElem ⟨ni, hni⟩ ⟨x, hOutH.symm ▸ hx⟩ ⟨ch', hch'⟩),
    fun ch r col => ⟨ch.val, r.val, 0, col.val, ch.isLt, hOutH ▸ r.isLt, Nat.zero_lt_one, col.isLt, hDstOff ch r col, hElem ch r col⟩⟩

private theorem tmode_1ch_branch {inDims outDims : TensorDims} {perm : Array Nat}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims}
    {batchN c h w outRowSt : Nat} (sC sH : Nat)
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false) (hOutC : outDims.c = inDims.w)
    (hT : TModeChecks inDims outDims perm batchN c h w w outRowSt src dst)
    (hDC : dimAt inDims perm[3]! = outDims.w) (hDH : dimAt inDims (3 - perm[3]!) = outDims.h)
    (hSC : dims4DStride inDims perm[3]! = sC) (hSH : dims4DStride inDims (3 - perm[3]!) = sH)
    (hP1 : tmodePos perm (3 - perm[3]!) = 2) (hP2 : tmodePos perm 3 = 1)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.base + col.val * sC + r.val * sH + 2 * ch.val =
          src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        TransposeOutT inDims outDims perm t ch r col = t ic iy ix) :
    c = outDims.w ∧
    dst.extent batchN w h c = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < w, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  dsimp only [TModeChecks] at hT
  have hc : (decide (dimAt inDims (3 - perm[3]!) > 1) && decide (tmodePos perm (3 - perm[3]!) < tmodePos perm 3)) = false := by
    rw [hP1, hP2]; exact Bool.and_false _
  rw [hc] at hT; simp only [Bool.false_eq_true, ↓reduceIte] at hT; rw [hDC, hDH, hSC, hSH, hP1, hP2] at hT
  simp only [dimAt, dims4DStride, dims4DStrideWithRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hT
  rcases hT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ⟨⟨_, hSC'⟩, hSH'⟩, ⟨⟨_, hDC'⟩, hDH'⟩⟩
  rcases dst_1ch_stridedChw (outRowSt := outRowSt) hDstDma (hOutC.symm ▸ hDC') hDH' with ⟨hExtEq, hCMap, hDstOff⟩
  have hElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset 0 col.val r.val ch.val / 2) none).map neNorm =
        some (TransposeOutT inDims outDims perm t ch r col) := fun ch r col => by
    obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMap ch r col
    exact norm_some_eq hNorm ((src_off_1ch col.isLt r.isLt hSC' hSH').trans hOff ▸ hCanonRead ic iy ix) hOutEq
  exact ⟨rfl, by rw [← hOutC]; exact hExtEq,
    fun ni hni oc hoc y hy => hCMap ni hni oc (hOutC.symm ▸ hoc) y hy,
    fun ni hni ch' hch' y hy x hx => by
      cases Nat.lt_one_iff.mp hni; exact isSome_of_map_eq_some (hElem ⟨x, hOutC.symm ▸ hx⟩ ⟨y, hy⟩ ⟨ch', hch'⟩),
    fun ch r col => ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one, hOutC ▸ ch.isLt, r.isLt, col.isLt, hDstOff ch r col, hElem ch r col⟩⟩

private theorem transpose_tmode_branch
    {inDims outDims : TensorDims} {perm : Array Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims} {batchN c h w outRowSt : Nat}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false)
    (hPermCases : perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
      perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1])
    (hOutC : outDims.c = dimAt inDims perm[1]!) (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hTGuard : perm[3]! ≠ 3)
    (hTChecks : TModeChecks inDims outDims perm batchN c h w w outRowSt src dst) :
    c = outDims.w ∧
    dst.extent batchN w h c = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < w, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  have hL : ∀ {k a b : Nat}, k < a → a = b → k < b := fun hk h => h ▸ hk
  rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hTGuard
  · exact tmode_nch_branch (surfPlane inDims) (surfRow inDims) (hOutC.symm ▸ hInPos.1) hNorm hDstDma hOutH
      hTChecks hOutC.symm hOutW.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨ch.val, hL ch.isLt hOutC⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩, rfl, transposeOut_eq _ _ _ rfl rfl rfl⟩
  · exact absurd rfl hTGuard
  · exact tmode_nch_branch (surfRow inDims) (surfPlane inDims) (hOutC.symm ▸ hInPos.2.1) hNorm hDstDma hOutH
      hTChecks hOutC.symm hOutW.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩, ⟨r.val, hL r.isLt hOutH⟩,
        by rw [Nat.add_right_comm src.base], transposeOut_eq _ _ _ rfl rfl rfl⟩
  · exact tmode_1ch_branch (surfRow inDims) (surfPlane inDims) hNorm hDstDma hOutC
      hTChecks hOutW.symm hOutH.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨r.val, hL r.isLt hOutH⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩,
        by rw [Nat.add_right_comm src.base], transposeOut_eq _ _ _ rfl rfl rfl⟩
  · exact tmode_1ch_branch (surfPlane inDims) (surfRow inDims) hNorm hDstDma hOutC
      hTChecks hOutW.symm hOutH.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩, ⟨ch.val, hL ch.isLt hOutC⟩, rfl, transposeOut_eq _ _ _ rfl rfl rfl⟩

theorem validateDagTranspose_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {perm : Array Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hNorm : TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagTranspose info out0 ws inDims outDims perm srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagTranspose at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply guardOk_elim hVal; clear hVal; intro hPermOk hVal
  apply guardOk_elim hVal; clear hVal; intro hOutD hVal
  apply except_bind_6_elim hVal; clear hVal; intro dTup th ctrl _ src dst hDims hTh hCtrl hSrc2 hDecSrc hDecDst hVal
  rcases dTup with ⟨batchN, c, h, w⟩; dsimp only at hTh hCtrl hDecSrc hDecDst hVal
  apply guardOk_4_elim hVal; clear hVal; intro hDmaB hCanonEq hSrcTB hOutMatch hVal
  simp only [Bool.and_eq_true, beq_iff_eq] at hPermOk hOutD
  rcases hPermOk with ⟨⟨hPermSz, hPerm0⟩, hPermV⟩
  rcases hOutD with ⟨⟨hOutC, hOutH⟩, hOutW⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
  have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  obtain ⟨_, srcBuf, hReadSrc, hCanonRead⟩ := canonSrc_read hSrcM hCanonEq hSrcTB
  have hOutNorm : TensorNormed outDims outT := fun ch r col => by
    dsimp only [outT]
    by_cases hc : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
        transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
        transposeReadCoord perm ch.val r.val col.val 3 < inDims.w
    · rw [dite_eq_left_of_eq_true (eq_true hc)]; exact hNorm _ _ _
    · rw [dite_eq_right_of_eq_false (eq_false hc)]; rfl
  have hPermCases := validPerm4_cases hPermSz hPerm0 hPermV
  clear hDmaB hCanonEq hSrcTB hPermSz hPerm0 hPermV hSrcM
  revert hDecDst hVal
  cases hT : ctrl.transposeCW with
  | false =>
    intro hDecDst hVal
    simp only [Bool.not_false, ↓reduceIte] at hVal
    apply guardOk_4_elim hVal; clear hVal; intro hWPres hDimsP hSrcSt hDstSt hTail
    apply except_bind_elim hTail; clear hTail; intro outRowSt hPureRow hTail
    cases hPureRow
    apply neView_tail_elim hTail; clear hTail
    intro ss ds hDisj hSS hDS hL2 hDstEq hStEq; subst hDstEq hStEq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hWPres hDimsP hSrcSt hDstSt
    rcases transpose_plain_branch hNorm hDstDma hPermCases hOutC hOutH hOutW hCanonRead hWPres hDimsP hSrcSt hDstSt with ⟨hExt, hCMap, hAll, hMatch⟩
    exact neView_dma_step_strided_sound hOuts hOutPos hOutNorm hKnown hDims hTh hCtrl hSrc2 hDecSrc (by rw [hT]; exact hDecDst) hDstDma hOutMatch
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hDisj) hSS hDS
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hL2) hReadSrc
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hDimsP.2) (Nat.le_refl _) (alignUp64_dvd _)
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hExt)
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hCMap) hAll (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hMatch)
  | true =>
    intro hDecDst hVal
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
    apply guardOk_5_elim hVal; clear hVal; intro hTGuard hDimsT hSrcSt hRowOk hDstSt hTail
    apply except_bind_elim hTail; clear hTail; intro outRowSt hPureRow hTail
    have hRowEq : outRowSt = _ := (Except.ok.inj hPureRow).symm
    subst hRowEq
    apply neView_tail_elim hTail; clear hTail
    intro ss ds hDisj hSS hDS hL2 hDstEq hStEq; subst hDstEq hStEq
    simp only [Bool.and_eq_true, bne_iff_ne] at hTGuard
    rcases (Bool.and_eq_true _ _).mp hRowOk with ⟨hRowGeB, hRow64B⟩
    have hRowGe := of_decide_eq_true hRowGeB
    have hRow64 := beq_iff_eq.mp hRow64B
    rcases transpose_tmode_branch hInPos hNorm hDstDma hPermCases hOutC hOutH hOutW hCanonRead hTGuard.1 ⟨hDimsT, hSrcSt, hDstSt⟩ with ⟨hCW, hExt, hCMap, hAll, hMatch⟩
    exact neView_dma_step_strided_sound hOuts hOutPos hOutNorm hKnown hDims hTh hCtrl hSrc2 hDecSrc (by rw [hT]; exact hDecDst) hDstDma hOutMatch
      (by simp only [hT, ↓reduceIte]; exact hDisj) hSS hDS (by simp only [hT, ↓reduceIte]; exact hL2) hReadSrc
      (by simp only [hT, ↓reduceIte]; exact hCW) hRowGe hRow64
      (by simp only [hT, ↓reduceIte]; exact hExt)
      (by simp only [hT, ↓reduceIte]; exact hCMap) hAll (by simp only [hT, ↓reduceIte]; exact hMatch)

-- ============================================================================
-- 4. `validateDagMatmulTr_sound`
-- ============================================================================

theorem validateDagMatmulTr_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {heads rows cols : Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 { c := heads * rows, h := 1, w := cols }}
    (hPos : 0 < heads ∧ 0 < rows ∧ 0 < cols)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg { c := heads * rows, h := 1, w := cols } t)
    (hVal : validateDagMatmulTr info out0 ws heads rows cols srcReg taskId = .ok (dstReg, stages)) :
    let outDims : TensorDims := { c := heads * cols, h := 1, w := rows }
    let outT : Tensor UInt16 outDims := fun outCh _ outW =>
      let bi := outCh.val / cols
      let ci := outCh.val % cols
      let ri := outW.val
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hci : ci < cols := Nat.mod_lt _ hPos.2.2
      have hri : ri < rows := outW.isLt
      have hInCh : bi * rows + ri < heads * rows :=
        calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
          _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
      neNorm (t ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outDims outT
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := ⟨Nat.mul_pos hPos.1 hPos.2.2, Nat.zero_lt_one, hPos.2.1⟩
  unfold validateDagMatmulTr at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply except_bind_6_elim hVal; clear hVal; intro dTup _ th ctrl _ _ hDims hDimsEq hTh hCtrl hTMode hSrc2 hVal
  rcases dTup with ⟨batchN, c, h, w⟩; dsimp only at hDimsEq hTh hCtrl hVal
  apply except_bind_2_elim hVal; clear hVal; intro src dst hDecSrc hDecDst hVal
  apply guardOk_elim hVal; clear hVal; intro hDmaB hVal
  apply guardOk_5_elim hVal; clear hVal; intro hCanonEq hSrcTB hSrcSt hDstSt hOutMatch hTail
  apply neView_tail_elim hTail; clear hTail
  intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
  have hDimsEq' := guardOk_ok_dag hDimsEq; have hTMode' := guardOk_ok_dag hTMode
  clear hDimsEq hTMode
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq'
  rcases hDimsEq' with ⟨⟨⟨hBEq, hCEq⟩, hHEq⟩, hWEq⟩; subst batchN c h w hDstRegEq hStagesEq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTMode' hSrcSt hDstSt
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
  have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  have hOutCW : (if ctrl.transposeCW = true then cols else rows) = cols ∧
      (if ctrl.transposeCW = true then rows else cols) = rows := by
    clear hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hDmaB hCanonEq hSrcTB hSrcSt hDstSt hOutMatch
      hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstDma hOuts hSrcM hOutPos
    rcases hTMode' with hT | ⟨rfl, rfl⟩
    · simp only [hT, ↓reduceIte, and_self]
    · cases ctrl.transposeCW <;> exact ⟨rfl, rfl⟩
  obtain ⟨_, srcBuf, hReadSrc, hSrcElem0⟩ := canonSrc_read hSrcM hCanonEq hSrcTB
  have hOutPlane : surfPlane outDims = surfRow outDims := Nat.one_mul _
  clear hDmaB hCanonEq hSrcTB
  have hSrcRead : ∀ (ni : Fin heads) (ri : Fin rows) (ci : Fin cols),
      srcBuf.getD (src.offset ni.val ri.val 0 ci.val / 2) none =
        some (t ⟨ni.val * rows + ri.val, mul_add_lt_mul ni.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci) := fun ni ri ci => by
    have hOff := src_off_nch (x := ci.val) ni.isLt ri.isLt hSrcSt.2 hSrcSt.1
    rw [hOff, show src.base + ni.val * (rows * surfRow { c := heads * rows, h := 1, w := cols }) +
          ri.val * surfRow { c := heads * rows, h := 1, w := cols } + 2 * ci.val =
        src.base + (ni.val * rows + ri.val) * surfRow { c := heads * rows, h := 1, w := cols } +
          0 * surfRow { c := heads * rows, h := 1, w := cols } + 2 * ci.val by
      simp only [Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]
    exact hSrcElem0 ⟨ni.val * rows + ri.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ci
  have hAllRead : ∀ ni < heads, ∀ ch < rows, ∀ y < 1, ∀ x < cols, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true :=
    fun ni hni ch hch y hy x hx => by cases Nat.lt_one_iff.mp hy; rw [hSrcRead ⟨ni, hni⟩ ⟨ch, hch⟩ ⟨x, hx⟩]; rfl
  have hExtEq : dst.extent heads (if ctrl.transposeCW = true then cols else rows) 1 (if ctrl.transposeCW = true then rows else cols) =
      (canonChwPort dst.base outDims).extent outDims.c outDims.h outDims.w := by
    rw [hOutCW.1, hOutCW.2]; unfold NeViewDstPort.extent canonChwPort MemPort.extent
    simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, hOutPlane, outDims]
    have hSub : cols - 1 + (heads - 1) * cols = heads * cols - 1 := by
      clear hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcSt hDstSt hOutMatch hSrcDstDisj hDecSrcSt
        hDecDstSt hL2Ok hDstDma hOuts hSrcM hOutPos hTMode' hOutCW hReadSrc hSrcElem0 hOutPlane hSrcRead hAllRead
      cases heads with
      | zero => exact absurd hPos.1 (Nat.lt_irrefl 0)
      | succ a =>
        cases cols with
        | zero => exact absurd hPos.2.2 (Nat.lt_irrefl 0)
        | succ b => simp only [Nat.add_sub_cancel, Nat.succ_mul]; rw [Nat.add_comm b (a * (b + 1)), ← Nat.add_assoc, Nat.add_sub_cancel]
    rw [pred_mul_eq_of_eq_one_or_eq hDstSt.1, pred_mul_eq_of_eq_one_or_eq hDstSt.2,
      Nat.add_assoc (2 * rows), ← Nat.mul_assoc (heads - 1), ← Nat.add_mul, hSub]
  have hMatchProp : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < heads ∧ oc < (if ctrl.transposeCW = true then cols else rows) ∧
        y < 1 ∧ ox < (if ctrl.transposeCW = true then rows else cols) ∧
        dst.offset ni oc y ox = (canonChwPort dst.base outDims).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW = true then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col)) := fun ch r col => by
    let bi := ch.val / cols; let ci := ch.val % cols
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ch.isLt)
    have hci : ci < cols := Nat.mod_lt _ hPos.2.2
    refine ⟨bi, ci, 0, col.val, hbi, hOutCW.1.symm ▸ hci, Nat.zero_lt_one, hOutCW.2.symm ▸ col.isLt, ?_, ?_⟩
    · unfold NeViewDstPort.offset canonChwPort MemPort.offset
      simp only [Nat.lt_one_iff.mp r.isLt, Nat.zero_mul, Nat.add_zero, hOutPlane]
      rw [mul_eq_of_eq_one_or_eq hbi hDstSt.2, mul_eq_of_eq_one_or_eq hci hDstSt.1,
        ← show bi * cols + ci = ch.val by simp only [bi, ci]; rw [Nat.mul_comm, Nat.div_add_mod],
        Nat.add_mul, Nat.mul_assoc, Nat.add_assoc dst.base]
    · dsimp only [outT]; rcases hTMode' with hT | ⟨hR1, hC1⟩
      · simp only [hT, ↓reduceIte]; rw [hSrcRead ⟨bi, hbi⟩ col ⟨ci, hci⟩]; rfl
      · have hci0 : ci = 0 := Nat.lt_one_iff.mp (hC1 ▸ hci)
        have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hR1 ▸ col.isLt)
        have hSwapEq : (if ctrl.transposeCW = true then (col.val, ci) else (ci, col.val)) = (col.val, ci) := by
          clear hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcSt hDstSt hOutMatch hSrcDstDisj hDecSrcSt
            hDecDstSt hL2Ok hDstDma hOuts hSrcM hOutPos hOutCW hReadSrc hSrcElem0 hOutPlane hSrcRead hAllRead hExtEq
          cases ctrl.transposeCW <;> simp only [hci0, hcol0, ↓reduceIte, Bool.false_eq_true]
        rw [hSwapEq, hSrcRead ⟨bi, hbi⟩ col ⟨ci, hci⟩]; rfl
  rw [show MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)) =
      MemRegion.mk dst.target (canonChwPort dst.base outDims) by simp only [canonChwPort, hOutPlane]]
  exact neView_dma_step_sound hOuts hOutPos (fun _ _ _ => neNorm_neNorm _) hKnown hDims hTh hCtrl
    hSrc2 hDecSrc hDecDst hDstDma hOutMatch (by revert hSrcDstDisj; cases ctrl.transposeCW <;> exact id)
    hDecSrcSt hDecDstSt (by revert hL2Ok; cases ctrl.transposeCW <;> exact id) hReadSrc hExtEq hAllRead hMatchProp

end Vane.Proofs
