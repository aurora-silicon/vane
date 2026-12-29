module
public import Vane.Proofs.BackendDag.Core.MemPort

public import Vane.Backend.ValidateDag
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.MachinePortHelpers.Arith
import Vane.Proofs.MachinePortHelpers.Ports

public section

/-!
# BackendDag Core — `neNorm` & Region Helpers
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane
open Vane.Proofs.Fp16Helpers Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine

-- ============================================================================
-- 2a. `neNorm` Fixed-Point Lemmas & `memRegionEquiv` Helpers
-- ============================================================================

private theorem neNorm_eq_self_of_sign_toNat {u : UInt16} {sign val : Nat}
    (hSign : sign = 0 ∨ sign = 32768) (hLo : 1 ≤ val) (hHi : val < 31744)
    (hNat : u.toNat = sign + val) : neNorm u = u := by
  have h32 : val < 32768 := Nat.lt_trans hHi (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  rw [neNorm_iff_toNat, hNat]
  rcases hSign with rfl | rfl
  · rw [Nat.zero_add, Nat.mod_eq_of_lt h32]; exact ⟨Nat.ne_of_lt h32, Nat.le_of_lt hHi⟩
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt h32]
    exact ⟨Nat.ne_of_gt (Nat.lt_add_of_pos_right hLo), Nat.le_of_lt hHi⟩

private theorem sign_add_toUInt16_toNat {sign val : Nat}
    (hSign : sign = 0 ∨ sign = 32768) (hHi : val < 31744) :
    (sign + val).toUInt16.toNat = sign + val := by
  rw [nat_toUInt16_toNat]
  have hSignLe : sign ≤ 32768 := hSign.elim (fun h => h ▸ Nat.zero_le _) (fun h => h ▸ Nat.le_refl _)
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (add_lt_of_le_lt hSignLe hHi) (Nat.le_of_ble_eq_true rfl))

private theorem int_add15_toNat_bounds {e : Int} (hLo : -14 ≤ e) (hHi : ¬(e ≥ 16)) :
    1 ≤ (e + 15).toNat ∧ (e + 15).toNat < 31 := by
  have h1 : (1 : Int) ≤ e + 15 := Int.add_le_add_right hLo 15
  have h2 : e + 15 < (31 : Int) := Int.add_lt_add_right (Int.not_le.mp hHi) 15
  have h0 : (0 : Int) ≤ e + 15 := Int.le_trans (Int.ofNat_le.mpr (Nat.zero_le 1)) h1
  exact ⟨Int.ofNat_le.mp (Int.toNat_of_nonneg h0 ▸ h1),
    Int.ofNat_lt.mp (Int.toNat_of_nonneg h0 ▸ h2)⟩

private theorem neNorm_ite_bool {c : Bool} {a b : UInt16}
    (ha : neNorm a = a) (hb : neNorm b = b) :
    neNorm (if c = true then a else b) = if c = true then a else b := by
  cases c with | true => exact ha | false => exact hb

private theorem neNorm_ite_prop {p : Prop} [Decidable p] {a b : UInt16}
    (ha : neNorm a = a) (hb : neNorm b = b) : neNorm (if p then a else b) = if p then a else b := by
  by_cases h : p <;> simp only [h, ↓reduceIte, ha, hb]

private theorem neNorm_0x7c00 : neNorm (0x7c00 : UInt16) = 0x7c00 := by
  rw [neNorm_iff_toNat]; exact ⟨Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)), Nat.le_refl _⟩
private theorem neNorm_0xfc00 : neNorm (0xfc00 : UInt16) = 0xfc00 := by
  rw [neNorm_iff_toNat]; exact ⟨Nat.ne_of_gt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)), Nat.le_refl _⟩

theorem neNorm_neNorm (u : UInt16) : neNorm (neNorm u) = neNorm u := neNorm_idem u
theorem neNorm_neRelu (u : UInt16) : neNorm (neRelu u) = neRelu u := neNorm_ite_bool rfl (neNorm_neNorm u)

theorem neNorm_neActOpDesc {op : NeActOpDesc} (hv : op.Valid) (u : UInt16) :
    neNorm (op.eval u) = op.eval u := by
  cases op with
  | copy => exact neNorm_neNorm u
  | relu => exact neNorm_neRelu u
  | abs => exact neNorm_and_7fff u
  | generalLut tbl preScale shift? => exact neNorm_lutTable_eval tbl preScale shift? u false
  | relu6 => dsimp only [NeActOpDesc.eval, f16Clamp]; exact neNorm_ite_prop rfl (neNorm_ite_prop rfl (neNorm_neNorm u))
  | sign => dsimp only [NeActOpDesc.eval]; exact neNorm_ite_prop rfl (neNorm_ite_prop rfl rfl)
  | thresholdedRelu _ => dsimp only [NeActOpDesc.eval]; exact neNorm_ite_prop rfl (neNorm_neNorm u)
  | clip lo hi =>
    dsimp only [NeActOpDesc.eval, f16Clamp]
    exact neNorm_ite_prop (neNorm_of_isFiniteNormF16 hv.1) (neNorm_ite_prop (neNorm_of_isFiniteNormF16 hv.2.1) (neNorm_neNorm u))
  | threshold _ | clampMax _ | clampMin _ =>
    dsimp only [NeActOpDesc.eval]; exact neNorm_ite_prop (neNorm_of_isFiniteNormF16 hv) (neNorm_neNorm u)

theorem neNorm_round16 (v : F16Exact) : neNorm (F16Exact.round16 v) = F16Exact.round16 v := by
  unfold F16Exact.round16
  by_cases hz : v.mag == 0
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rcases scaleRna_norm_bounds (fun h => hz (beq_iff_eq.mpr h)) with ⟨hn1Lo, hn1Hi⟩
    let sign : Nat := if v.neg then 0x8000 else 0
    have hsignCase : sign = 0 ∨ sign = 32768 := by
      dsimp only [sign]
      cases v.neg with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    let n1 := scaleRna v.mag (10 - (Nat.log2 v.mag : Int))
    let e0 : Int := (Nat.log2 v.mag : Int) + v.exp
    have hne : ∀ (n : Nat) (e : Int), 1024 ≤ n → n < 2048 →
        neNorm (if e ≥ 16 then (sign + 0x7c00).toUInt16
          else if e ≥ -14 then (sign + (e + 15).toNat * 1024 + (n - 1024)).toUInt16
          else
            let n2 := scaleRna n (e + 14)
            if n2 == 0 then 0 else (sign + n2).toUInt16) =
        (if e ≥ 16 then (sign + 0x7c00).toUInt16
          else if e ≥ -14 then (sign + (e + 15).toNat * 1024 + (n - 1024)).toUInt16
          else
            let n2 := scaleRna n (e + 14)
            if n2 == 0 then 0 else (sign + n2).toUInt16) := by
      intro n e hnLo hnHi
      by_cases h16 : e ≥ 16
      · simp only [h16, ↓reduceIte]; rcases hsignCase with hs | hs <;> (rw [hs]; rfl)
      · simp only [h16, ↓reduceIte]
        by_cases hm14 : e ≥ -14
        · simp only [hm14, ↓reduceIte]
          rcases int_add15_toNat_bounds hm14 h16 with ⟨hebLo, hebHi⟩
          have hSubLt : n - 1024 < 1024 := Nat.sub_lt_left_of_lt_add hnLo hnHi
          have hValLo : 1 ≤ (e + 15).toNat * 1024 + (n - 1024) :=
            Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1 ≤ 1 * 1024)
              (Nat.le_trans (Nat.mul_le_mul_right 1024 hebLo) (Nat.le_add_right _ _))
          have hValHi : (e + 15).toNat * 1024 + (n - 1024) < 31744 :=
            mul_add_lt_mul hebHi hSubLt
          exact neNorm_eq_self_of_sign_toNat hsignCase hValLo hValHi
            (by rw [Nat.add_assoc sign]; exact sign_add_toUInt16_toNat hsignCase hValHi)
        · simp only [hm14, ↓reduceIte]
          have hE14Neg : e + 14 < 0 := Int.add_lt_add_right (Int.not_le.mp hm14) 14
          have hNotGe0 : ¬(e + 14 ≥ 0) := Int.not_le.mpr hE14Neg
          have hn2Le : scaleRna n (e + 14) ≤ 1024 := by
            unfold scaleRna; simp only [hNotGe0, ↓reduceIte]
            let s := (-(e + 14)).toNat
            have hs1 : 1 ≤ s := by
              have hPos : (0 : Int) < -(e + 14) := Int.neg_pos.mpr hE14Neg
              exact Int.ofNat_le.mp (Int.toNat_of_nonneg (Int.le_of_lt hPos) ▸ hPos)
            have hpow : 2 ≤ 2 ^ s := Nat.pow_le_pow_right Nat.two_pos hs1
            have hpowPos : 0 < 2 ^ s := Nat.two_pow_pos s
            change (n + 2 ^ s / 2) / 2 ^ s ≤ 1024
            have hNumLt : n + 2 ^ s / 2 < 1025 * 2 ^ s := by
              have h1 : n < 1024 * 2 ^ s := Nat.lt_of_lt_of_le hnHi (Nat.mul_le_mul_left 1024 hpow)
              have h2 : 2 ^ s / 2 < 2 ^ s := Nat.div_lt_self hpowPos (Nat.lt_succ_self 1)
              rw [Nat.succ_mul]
              exact Nat.add_lt_add h1 h2
            exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpowPos).mpr hNumLt)
          by_cases hn2z : scaleRna n (e + 14) == 0
          · simp only [hn2z, ↓reduceIte]; rfl
          · simp only [hn2z, Bool.false_eq_true, ↓reduceIte]
            have hNe0 : scaleRna n (e + 14) ≠ 0 := fun h => hn2z (beq_iff_eq.mpr h)
            have hValHi : scaleRna n (e + 14) < 31744 :=
              Nat.lt_of_le_of_lt hn2Le (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
            exact neNorm_eq_self_of_sign_toNat hsignCase (Nat.pos_of_ne_zero hNe0) hValHi
              (sign_add_toUInt16_toNat hsignCase hValHi)
    by_cases h2048 : n1 == 2048
    · simp only [n1] at h2048 ⊢; simp only [h2048, ↓reduceIte]
      exact hne 1024 (e0 + 1) (Nat.le_refl _) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
    · simp only [n1] at h2048 ⊢; simp only [h2048, Bool.false_eq_true, ↓reduceIte]
      exact hne n1 e0 hn1Lo (Nat.lt_of_le_of_ne hn1Hi (fun h => h2048 (beq_iff_eq.mpr h)))

theorem neNorm_q15ToFp16 (a : MacAcc) : neNorm (q15ToFp16 a) = q15ToFp16 a :=
  Fp16Helpers.neNorm_q15ToFp16 a

theorem neNorm_evalDagUnaryOp {op : DagNodeOp} (hv : op.Valid) (u : UInt16) :
    neNorm (evalDagUnaryOp op u) = evalDagUnaryOp op u := by
  cases op with
  | peAbs | peSquare | peChain _ _ _ => exact neNorm_round16 _
  | neAct actOp => exact neNorm_neActOpDesc hv u

theorem neNorm_peF16Binary (op : Machine.BinaryOp) (a b : UInt16) :
    neNorm (peF16Binary op a b) = peF16Binary op a b :=
  neNorm_round16 _

theorem neNorm_convActDesc {act : ConvActDesc} (hv : act.Valid) {u : UInt16}
    (hu : neNorm u = u) : neNorm (act.eval u) = act.eval u := by
  cases act with
  | none => exact hu
  | relu => exact neNorm_neRelu u
  | lut actOp =>
    cases actOp with
    | generalLut tbl preScale _ => exact neNorm_lutTable_eval tbl preScale none u true
    | copy | relu | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _
    | clampMax _ | clampMin _ => exact neNorm_neActOpDesc hv.1 u

theorem neNorm_evalPePoolPixel (hin win kh kw sy sx pt pl : Nat) (kind : PePoolKind)
    (readIn : Nat → Nat → Nat → UInt16) (ch oy ox : Nat) :
    neNorm (evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox) =
    evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox := by
  unfold evalPePoolPixel
  cases kind with
  | max =>
    dsimp only; cases (List.range kh).foldl _ none with
    | none => rfl | some _ => exact neNorm_round16 _
  | avg excl =>
    exact neNorm_ite_bool rfl (neNorm_round16 _)

theorem neNorm_nePoolScaleMul (f16Sum scaleBits : UInt16) :
    neNorm (nePoolScaleMul f16Sum scaleBits) = nePoolScaleMul f16Sum scaleBits := by
  unfold nePoolScaleMul
  refine neNorm_ite_bool (neNorm_ite_bool rfl ?_) (neNorm_round16 _)
  have h := u16_and_8000_toNat (f16Sum ^^^ scaleBits)
  by_cases hs : (f16Sum ^^^ scaleBits).toNat < 32768
  · rw [u16_eq_of_toNat (show ((f16Sum ^^^ scaleBits) &&& 0x8000).toNat = (0x0000 : UInt16).toNat by
      rw [h]; simp only [hs, ↓reduceIte]; rfl)]
    exact neNorm_0x7c00
  · rw [u16_eq_of_toNat (show ((f16Sum ^^^ scaleBits) &&& 0x8000).toNat = (0x8000 : UInt16).toNat by
      rw [h]; simp only [hs, ↓reduceIte]; rfl)]
    exact neNorm_0xfc00

private theorem foldl_opt_neNorm {α : Type} {f : Option UInt16 → α → Option UInt16}
    (hStep : ∀ acc x, (∀ z, acc = some z → neNorm z = z) →
      ∀ z, f acc x = some z → neNorm z = z)
    (xs : List α) (init : Option UInt16) (hInit : ∀ z, init = some z → neNorm z = z)
    (z : UInt16) (hz : xs.foldl f init = some z) : neNorm z = z := by
  induction xs generalizing init with
  | nil => exact hInit z hz
  | cons x rest ih => exact ih (f init x) (hStep init x hInit) hz

private theorem opt_neNorm_update {acc : Option UInt16} {v : UInt16}
    {p : UInt16 → Prop} [∀ cur, Decidable (p cur)] {z : UInt16}
    (hz : (match acc with | none => some v | some cur => some (if p cur then v else cur)) = some z)
    (hAcc : ∀ z, acc = some z → neNorm z = z) (hv : neNorm v = v) :
    neNorm z = z := by
  cases acc with
  | none => cases hz; exact hv
  | some cur => cases hz; exact neNorm_ite_prop hv (hAcc cur rfl)

private theorem ite_opt_neNorm {p : Prop} [Decidable p] {acc res : Option UInt16} {z : UInt16}
    (hz : (if p then res else acc) = some z)
    (hAcc : ∀ q, acc = some q → neNorm q = q)
    (hThen : p → res = some z → neNorm z = z) : neNorm z = z := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at hz; exact hThen hp hz
  · simp only [hp, ↓reduceIte] at hz; exact hAcc z hz

theorem neNorm_evalNePoolPixel (hin win kh kw sy sx pt pl : Nat) (kind : NePoolKind)
    (readIn : Nat → Nat → Nat → UInt16) (ch oy ox : Nat) :
    neNorm (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox) =
    evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox := by
  unfold evalNePoolPixel
  cases kind with
  | avg scaleBits => exact neNorm_nePoolScaleMul _ scaleBits
  | max =>
    dsimp only
    cases hb : (List.range kh).foldl _ none with
    | none => rfl
    | some u =>
      refine foldl_opt_neNorm (fun accY ky hA z hz => ?_) (List.range kh) none (fun _ hc => by cases hc) u hb
      exact ite_opt_neNorm hz hA fun _ hz' =>
        foldl_opt_neNorm (fun accX kx hAx q hq =>
          ite_opt_neNorm hq hAx fun _ hq' => opt_neNorm_update hq' hAx (neNorm_neNorm _))
          (List.range kw) accY hA z hz'

private theorem neNorm_evalPeRedPostOp (postOp : Nat) (acc : F16Exact) :
    neNorm (evalPeRedPostOp postOp acc) = evalPeRedPostOp postOp acc := by
  match postOp with
  | 0 => exact neNorm_round16 acc
  | 1 => simp only [evalPeRedPostOp]; cases peRedNorm11 acc with | none => exact neNorm_0x7c00 | some _ => exact neNorm_round16 _
  | 2 =>
    simp only [evalPeRedPostOp]
    cases peRedNorm11 acc with
    | none => exact neNorm_0x7c00
    | some t => rcases t with ⟨neg, _, _⟩; cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact neNorm_round16 _; rfl
  | 3 => simp only [evalPeRedPostOp]; cases peRedNorm11 acc with | none => rfl | some _ => exact neNorm_round16 _
  | _ + 4 => simp only [evalPeRedPostOp]; rfl

theorem neNorm_evalPeReduceCell (sH sD w : Nat) (kind : PeReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) :
    neNorm (evalPeReduceCell sH sD w kind readIn) =
    evalPeReduceCell sH sD w kind readIn := by
  unfold evalPeReduceCell
  refine neNorm_ite_bool ?_ (neNorm_evalPeRedPostOp _ _)
  dsimp only; cases (List.range sH).foldl _ none with
  | none => rfl | some _ => exact neNorm_round16 _

theorem neNorm_evalNeChannelReducePixel (cin : Nat) (kind : NeChannelReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) (oy ox : Nat) :
    neNorm (evalNeChannelReducePixel cin kind readIn oy ox) =
    evalNeChannelReducePixel cin kind readIn oy ox := by
  unfold evalNeChannelReducePixel
  cases kind with
  | sum scaleBits => exact neNorm_nePoolScaleMul _ scaleBits
  | max | min =>
    dsimp only
    cases hb : (List.range cin).foldl _ none with
    | none => rfl
    | some u =>
      exact foldl_opt_neNorm (fun _ _ hA _ hz => opt_neNorm_update hz hA (neNorm_neNorm _))
        (List.range cin) none (fun _ hc => by cases hc) u hb

theorem memLayout_eq_of_beq {a b : MemLayout} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem memTarget_eq_of_beq {a b : MemTarget} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try (first | rfl | cases h)
  all_goals
    simp only [BEq.beq, instBEqMemTarget.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    try rcases h with ⟨rfl, rfl⟩
    try subst h
    rfl

theorem memRegionEquiv_elim {d : TensorDims} {a b : MemRegion} (h : memRegionEquiv d a b = true) :
    a.target = b.target ∧ a.port.layout = b.port.layout ∧ a.port.base = b.port.base ∧
    (d.h = 1 ∨ a.port.rowStride = b.port.rowStride) ∧ (d.c = 1 ∨ a.port.chanStride = b.port.chanStride) := by
  unfold memRegionEquiv at h; simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨memTarget_eq_of_beq h.1.1.1.1, memLayout_eq_of_beq h.1.1.1.2, beq_iff_eq.mp h.1.1.2,
    h.1.2.imp beq_iff_eq.mp beq_iff_eq.mp, h.2.imp beq_iff_eq.mp beq_iff_eq.mp⟩

theorem memRegionEquiv_symm {d : TensorDims} {a b : MemRegion} (h : memRegionEquiv d a b = true) :
    memRegionEquiv d b a = true := by
  obtain ⟨ht, hl, hb, hr, hc⟩ := memRegionEquiv_elim h
  have htB : (b.target == a.target) = true := by rw [ht]; cases b.target <;> simp only [BEq.beq, instBEqMemTarget.beq, Bool.and_self, decide_true]
  have hlB : (b.port.layout == a.port.layout) = true := by rw [hl]; cases b.port.layout <;> rfl
  unfold memRegionEquiv; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨htB, hlB⟩, hb.symm⟩, hr.imp id Eq.symm⟩, hc.imp id Eq.symm⟩

theorem memRegionEquiv_offset {d : TensorDims} {a b : MemRegion} (h : memRegionEquiv d a b = true)
    {ch y x : Nat} (hch : ch < d.c) (hy : y < d.h) : a.port.offset ch y x = b.port.offset ch y x := by
  obtain ⟨_, _, hBase, hRow, hChan⟩ := memRegionEquiv_elim h
  unfold MemPort.offset; rw [hBase, mul_eq_of_eq_one_or_eq hch hChan, mul_eq_of_eq_one_or_eq hy hRow]

theorem memRegionEquiv_regionMatches {st : ProgState} {a b : MemRegion} {d : TensorDims} {t : Tensor UInt16 d}
    (hEq : memRegionEquiv d a b = true) (hM : RegionMatches st b d t) : RegionMatches st a d t := by
  obtain ⟨hTgt, _, _, _, _⟩ := memRegionEquiv_elim hEq; rcases hM with ⟨buf, hRead, hElem⟩
  exact ⟨buf, hTgt ▸ hRead, fun ch r col => by rw [memRegionEquiv_offset hEq ch.isLt r.isLt]; exact hElem ch r col⟩

/-- Core multi-task translation-validation invariant. -/
@[expose] def LiveStateMatch (out0 : ValidatedSurface) (vEnv : DagEnv) (loc : LiveLocMap) (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  ∀ v reg d normed, (v, reg, d, normed) ∈ loc →
    RegionValid reg d ∧ ∃ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩ ∧
      RegionMatches st reg d t ∧ (normed = true → TensorNormed d t)

theorem lookupLoc_mem {loc : LiveLocMap} {v : ValueId} {reg : MemRegion} {d : TensorDims} {normed : Bool}
    (h : lookupLoc loc v = some (reg, d, normed)) : (v, reg, d, normed) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold lookupLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)

theorem checkDisjointAll_elim {dst : MemRegion} {d : TensorDims} {tid : Nat} {loc : LiveLocMap}
    (h : checkDisjointAll dst d tid loc = .ok ()) :
    ∀ v reg dl normed, (v, reg, dl, normed) ∈ loc → regionDisjointFromWrite dst d reg dl = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkDisjointAll at h
    obtain ⟨_, h1, hrest⟩ := except_bind_ok_dag h; intro v reg dl normed hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact guardOk_ok_dag h1
    · exact ih hrest v reg dl normed hm'

private theorem checkStagesDisjointRange_elim {liveRange : L2Range} {v : ValueId} {tid : Nat}
    {stages : List L2Range} (h : checkStagesDisjointRange liveRange v tid stages = .ok ()) :
    ∀ r ∈ stages, r.disjoint liveRange = true := by
  induction stages with
  | nil => intro _ hm; cases hm
  | cons s rest ih =>
    unfold checkStagesDisjointRange at h; obtain ⟨_, h1, hrest⟩ := except_bind_ok_dag h; intro r hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact guardOk_ok_dag h1
    · exact ih hrest r hm'

theorem checkStageDisjointAll_elim {stages : List L2Range} {tid : Nat} {loc : LiveLocMap}
    (h : checkStageDisjointAll stages tid loc = .ok ()) :
    ∀ v reg dl normed, (v, reg, dl, normed) ∈ loc → reg.target = .l2 →
      ∀ r ∈ stages, r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dl.c dl.h dl.w } = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkStageDisjointAll at h; intro v reg dl normed hm hL2
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simp only [hL2] at h; obtain ⟨_, h1, _⟩ := except_bind_ok_dag h; exact checkStagesDisjointRange_elim h1
    · cases hrt : r.target with
      | l2 => simp only [hrt] at h; obtain ⟨_, _, hrest⟩ := except_bind_ok_dag h; exact ih hrest v reg dl normed hm' hL2
      | inputSurf _ _ | outputSurf _ _ | scratch _ => simp only [hrt] at h; exact ih h v reg dl normed hm' hL2

theorem regionMatches_poisonL2 {st : ProgState} {reg : MemRegion} {d : TensorDims}
    {t : Tensor UInt16 d} {stages : List L2Range}
    (hRegV : RegionValid reg d) (hM : RegionMatches st reg d t)
    (hDisj : reg.target = .l2 →
      ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true) :
    RegionMatches { st with l2 := poisonRanges st.l2 stages } reg d t := by
  rcases hM with ⟨buf, hRead, hElem⟩
  cases ht : reg.target with
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ProgState.readBuf, ht] at hRead
    exact ⟨buf, by simp only [ProgState.readBuf, ht]; exact hRead, hElem⟩
  | l2 =>
    simp only [ProgState.readBuf, ht, Except.ok.injEq] at hRead; subst hRead
    exact ⟨poisonRanges st.l2 stages, by simp only [ProgState.readBuf, ht], fun ch r col => by
      rw [read_poisonRanges_disjoint stages st.l2 hRegV.2.2.2 (hDisj ht) ch r col]
      exact hElem ch r col⟩

theorem checkIntraTaskL2_append {xs ys : List L2Access}
    (h : checkIntraTaskL2 (xs ++ ys) = .ok ()) {a b : L2Access}
    (ha : a ∈ xs) (hb : b ∈ ys) (hw : a.isWrite = true ∨ b.isWrite = true) :
    a.range.disjoint b.range = true := by
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.mp ha
  exact checkIntraTaskL2_pairs h (l1 := l1) (l2 := l2 ++ ys) (by rw [List.append_assoc]; rfl)
    (List.mem_append_right _ hb) hw

theorem decodeResStage_none_of_l2 {ws : Array DecodedWrite} {isNeAct : Bool}
    {dst : MemRegion} {c w th : Nat} {label : String} {r? : Option L2Range}
    (hDec : decodeResStage ws isNeAct dst c w th label = .ok r?) (hL2 : dst.target = .l2) :
    r? = none := by
  unfold decodeResStage at hDec; rw [hL2] at hDec
  simp only [pure, Except.pure, Except.ok.injEq] at hDec; exact hDec.symm


theorem list_foldl_congr {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init :=
  ProofHelpers.list_foldl_congr


theorem writeRegion_preserves_disjoint (buf : Surface UInt16)
    {dst live : MemRegion} {d dl : TensorDims} {t : Tensor UInt16 dl}
    (hDstV : RegionValid dst d) (hLiveV : RegionValid live dl)
    (hRange : dst.port.base + dst.port.extent d.c d.h d.w ≤ live.port.base ∨
              live.port.base + live.port.extent dl.c dl.h dl.w ≤ dst.port.base)
    (hMatch : ∀ (ch : Fin dl.c) (r : Fin dl.h) (col : Fin dl.w),
      buf.getD (live.port.offset ch.val r.val col.val / 2) none = some (t ch r col))
    (val : Nat → Nat → Nat → Option UInt16)
    (ch : Fin dl.c) (r : Fin dl.h) (col : Fin dl.w) :
    (writeRegion buf dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val).getD
      (live.port.offset ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
  rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
  have hDisjB : live.port.offset ch.val r.val col.val < dst.port.base ∨
      dst.port.base + dst.port.extent d.c d.h d.w ≤ live.port.offset ch.val r.val col.val :=
    hRange.elim (fun h => Or.inr (Nat.le_trans h hbLo))
      (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h))
  rw [read_writeRegion_disjoint buf hDstV.2.2.2 hDstV.1 hDstV.2.1 hDstV.2.2.1 hbEv hDisjB val]
  exact hMatch ch r col

/-- Preservation of `inputs` and `outputs` outside the written region of a single task step. -/
@[expose] def OutputsPreservedOutside (out0 : ValidatedSurface) (dst : MemRegion) (d : TensorDims)
    (st st' : ProgState) : Prop :=
  st'.inputs = st.inputs ∧
  ((∀ a sp, dst.target ≠ .outputSurf a sp) → st'.outputs = st.outputs) ∧
  ∀ y y', st.outputs = #[(out0, y)] → st'.outputs = #[(out0, y')] →
    ∀ b, b % 2 = 0 →
      dst.port.coordOf d.c d.h d.w b = none →
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false →
      y'.getD (b / 2) none = y.getD (b / 2) none

/-- Cell-level preservation of a non-L2 target buffer (`dst.target ≠ .l2`) outside the cells
    written by `(dst, d)`. -/
@[expose] def TargetBufPreservedOutside (dst : MemRegion) (d : TensorDims)
    (st st' : ProgState) : Prop :=
  ∀ buf buf', st.readBuf dst.target = .ok buf → st'.readBuf dst.target = .ok buf' →
    dst.target ≠ .l2 →
    ∀ b, b % 2 = 0 →
      dst.port.coordOf d.c d.h d.w b = none →
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false →
      buf'.getD (b / 2) none = buf.getD (b / 2) none

private theorem singleton_out_snd_eq {out0 : ValidatedSurface} {y1 y2 : Surface UInt16}
    (h : (#[(out0, y1)] : Array (ValidatedSurface × Surface UInt16)) = #[(out0, y2)]) : y1 = y2 :=
  (Prod.mk.inj (List.cons.inj (Array.mk.inj h)).1).2

private theorem singleton_out_any_self (out0 : ValidatedSurface) (y : Surface UInt16) :
    (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
      (fun p => p.1.sect.addr == out0.sect.addr) = true := by
  rw [← Array.any_toList]
  exact List.any_eq_true.mpr ⟨(out0, y), List.mem_singleton_self _, beq_self_eq_true _⟩

private theorem readBuf_outputSurf_singleton {st : ProgState} {out0 : ValidatedSurface}
    {y : Surface UInt16} {sp : Nat} (h : st.outputs = #[(out0, y)]) :
    st.readBuf (.outputSurf out0.sect.addr sp) = .ok y := by
  simp only [ProgState.readBuf, h, Array.find?_singleton, beq_self_eq_true, ↓reduceIte]

private theorem regionDisjointFromWrite_same {dst live : MemRegion} {d dl : TensorDims}
    (hAlias : targetsAlias dst.target live.target = true)
    (hDisj : regionDisjointFromWrite dst d live dl = true) :
    dst.port.base + dst.port.extent d.c d.h d.w ≤ live.port.base ∨
    live.port.base + live.port.extent dl.c dl.h dl.w ≤ dst.port.base := by
  unfold regionDisjointFromWrite at hDisj
  simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
    decide_eq_true_eq] at hDisj
  exact hDisj

private theorem outputsPreservedOutside_of_eq {out0 : ValidatedSurface} {dst : MemRegion}
    {d : TensorDims} {st st' : ProgState} (hIn : st'.inputs = st.inputs)
    (hOut : st'.outputs = st.outputs) : OutputsPreservedOutside out0 dst d st st' :=
  ⟨hIn, fun _ => hOut, fun _ _ hy1 hy2 _ _ _ _ => by
    rw [singleton_out_snd_eq (hy1.symm.trans (hOut.symm.trans hy2))]⟩

theorem writeBuf_step_exact {st : ProgState} {out0 : ValidatedSurface}
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    {dst : MemRegion} {d : TensorDims}
    (hDstV : RegionValid dst d)
    (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (t : Tensor UInt16 d) (val : Nat → Nat → Nat → Option UInt16)
    (hVal : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), val ch.val r.val col.val = some (t ch r col)) :
    ∃ st', st.writeBuf dst.target dst.port d.c d.h d.w val = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst d t ∧
      OutputsPreservedOutside out0 dst d st st' ∧
      TargetBufPreservedOutside dst d st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst d liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  rcases hOuts with ⟨y0, hy0⟩
  have hSame : ∀ buf (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      (writeRegion buf dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val).getD
        (dst.port.offset ch.val r.val col.val / 2) none = some (t ch r col) := fun buf ch r col => by
    rw [read_writeRegion_same buf hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]
  have hFrameOf : ∀ {st' : ProgState},
      (∀ liveTgt buf, st.readBuf liveTgt = .ok buf →
        st'.readBuf liveTgt = .ok buf ∨
        (targetsAlias dst.target liveTgt = true ∧
          st'.readBuf liveTgt = .ok (writeRegion buf dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val))) →
      ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst d liveReg liveD = true → RegionMatches st' liveReg liveD liveT := by
    intro st' hRf liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    rcases hRf liveReg.target buf hRead with hSameRd | ⟨hAlias, hWrit⟩
    · exact ⟨buf, hSameRd, hMatch⟩
    · exact ⟨_, hWrit, writeRegion_preserves_disjoint buf hDstV hLiveV
        (regionDisjointFromWrite_same hAlias hDisj) hMatch val⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeRegion y0 dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by
        unfold ProgState.writeBuf; rw [hy0]; dsimp only
        rw [singleton_out_any_self out0 y0]
        simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, st', y'],
      ⟨y', rfl⟩,
      ⟨y', ht.symm ▸ readBuf_outputSurf_singleton (st := st') rfl, hSame y0⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv hCoord hRow => by
        rw [← singleton_out_snd_eq (hy0.symm.trans hy1), ← singleton_out_snd_eq hy2]
        exact read_writeRegion_outside_cell y0 hbEv hCoord hRow val⟩,
      (fun buf buf' hRd hRd' _ b hbEv hCoord hRow => by
        rw [ht] at hRd hRd'
        rw [← ok_eq_of_eq_ok (readBuf_outputSurf_singleton hy0) hRd,
            ← ok_eq_of_eq_ok (readBuf_outputSurf_singleton (st := st') rfl) hRd']
        exact read_writeRegion_outside_cell y0 hbEv hCoord hRow val),
      hFrameOf fun liveTgt buf hRead => ?_⟩
    cases liveTgt with
    | inputSurf _ _ | l2 | scratch _ => exact Or.inl hRead
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha
        rw [← ok_eq_of_eq_ok (readBuf_outputSurf_singleton hy0) hRead]
        exact Or.inr ⟨by rw [ht]; exact beq_self_eq_true _, readBuf_outputSurf_singleton (st := st') rfl⟩
      · simp only [ProgState.readBuf, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead
        cases hRead
  | l2 =>
    let l2' := writeRegion st.l2 dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    refine ⟨{ st with l2 := l2' }, rfl, ⟨y0, hy0⟩, ⟨l2', ht.symm ▸ rfl, hSame st.l2⟩,
      outputsPreservedOutside_of_eq rfl rfl, (fun _ _ _ _ hNotL2 => absurd ht hNotL2),
      hFrameOf fun liveTgt buf hRead => by cases liveTgt with | l2 => cases hRead; exact Or.inr ⟨ht.symm ▸ rfl, rfl⟩ | _ => exact Or.inl hRead⟩
  | scratch sz =>
    let sc' := writeRegion st.scratch dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    refine ⟨{ st with scratch := sc' }, rfl, ⟨y0, hy0⟩, ⟨sc', ht.symm ▸ rfl, hSame st.scratch⟩,
      outputsPreservedOutside_of_eq rfl rfl,
      (fun buf buf' hRd hRd' _ b hbEv hCoord hRow => by rw [ht] at hRd hRd'; cases hRd; cases hRd'; exact read_writeRegion_outside_cell st.scratch hbEv hCoord hRow val),
      hFrameOf fun liveTgt buf hRead => by cases liveTgt with | scratch _ => cases hRead; exact Or.inr ⟨ht.symm ▸ rfl, rfl⟩ | _ => exact Or.inl hRead⟩

theorem writeBuf_step {st : ProgState} {out0 : ValidatedSurface}
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    {dst : MemRegion} {d : TensorDims}
    (hDstV : RegionValid dst d)
    (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (t : Tensor UInt16 d) (val : Nat → Nat → Nat → Option UInt16)
    (hVal : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), val ch.val r.val col.val = some (t ch r col)) :
    ∃ st', st.writeBuf dst.target dst.port d.c d.h d.w val = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst d t ∧
      OutputsPreservedOutside out0 dst d st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst d liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, _, hFrame⟩ :=
    writeBuf_step_exact hOuts hDstV hNotIn hOutMatch t val hVal
  exact ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩


end Vane.Proofs
