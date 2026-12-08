module

public import Vane.Backend.ValidateDag
import all Vane.Pe
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.BackendPe
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Verified Translation Validation soundness for C2 multi-task PE + NE Act DAG compilation

Proves `Vane.Proofs.backend_dag_sound : Vane.Spec.S_c2_dag` (and `Vane.Proofs.s_c2_dag_unfolded`)
by composing:
1. `MemPort` geometry, `coordOf_offset`, `coordOf_disjoint`, and `writeRegion` read-after-write /
   frame lemmas for both `.chw` (surfaces & BAR 3 scratch) and `.hcw` (L2 SRAM).
2. Single-step invariant preservation `validateDagStep_sound` over `LiveStateMatch`, reusing
   `pwlLut_eval_eq_op` from `Vane.Proofs.BackendNeAct`.
3. Structural list induction `validateDagSteps_sound` → `validateDagHwx_sound` →
   `compileAneProgram_dag_validated` → `backend_dag_sound`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. `MemPort` Geometry & `writeRegion` Frame / Read-After-Write Lemmas
-- ============================================================================

theorem alignUp64_ge (n : Nat) : n ≤ alignUp n 64 :=
  alignUp_ge n 64

theorem alignUp64_dvd (n : Nat) : alignUp n 64 % 64 = 0 :=
  alignUp_dvd_64 n

theorem alignUp64_le_of_le_dvd {a b : Nat} (hle : a ≤ b) (hdvd : b % 64 = 0) :
    alignUp a 64 ≤ b :=
  alignUp_le_of_le_dvd hle hdvd

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
@[expose] def memPortStridesOk (p : MemPort) (c h w : Nat) : Prop :=
  match p.layout with
  | .chw =>
    p.base % 64 = 0 ∧ p.rowStride % 64 = 0 ∧ p.chanStride % 64 = 0 ∧
    2 * w ≤ p.rowStride ∧ h * p.rowStride ≤ p.chanStride
  | .hcw =>
    p.base % 64 = 0 ∧ p.chanStride % 16 = 0 ∧ p.rowStride % 16 = 0 ∧
    2 * w ≤ p.chanStride ∧ c * p.chanStride ≤ p.rowStride

theorem memPort_offset_even {p : MemPort} {c h w : Nat}
    (hs : memPortStridesOk p c h w) (ch y x : Nat) : p.offset ch y x % 2 = 0 :=
  port_offset_even hs ch y x

theorem memPort_base_ext_even {p : MemPort} {c h w : Nat}
    (hs : memPortStridesOk p c h w) : (p.base + p.extent c h w) % 2 = 0 :=
  port_base_ext_even hs

theorem memPort_offset_bounds {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.base ≤ p.offset ch y x ∧ p.offset ch y x + 1 < p.base + p.extent c h w :=
  port_offset_bounds hs hch hy hx

theorem div_mod_linear {a b s : Nat} (hb : b < s) :
    (a * s + b) / s = a ∧ (a * s + b) % s = b :=
  ⟨mul_add_div hb, mul_add_mod hb⟩

theorem memPort_coordOf_offset {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.coordOf c h w (p.offset ch y x) = some (ch, y, x) := by
  unfold MemPort.coordOf MemPort.offset memPortStridesOk at *
  have hgeB : ¬(p.base + ch * p.chanStride + y * p.rowStride + 2 * x < p.base) :=
    Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hsub : p.base + ch * p.chanStride + y * p.rowStride + 2 * x - p.base =
      ch * p.chanStride + y * p.rowStride + 2 * x := by
    rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_sub_cancel_left]
  have h2xLt : 2 * x < 2 * w := Nat.mul_lt_mul_of_pos_left hx Nat.two_pos
  simp only [hgeB, ↓reduceIte, hsub]
  cases hl : p.layout <;> simp only [hl] at hs ⊢
  · rcases hs with ⟨_, _, _, hrow, hchan⟩
    have h2xR : 2 * x < p.rowStride := Nat.lt_of_lt_of_le h2xLt hrow
    have ⟨hdC, hmC⟩ := div_mod_linear (a := ch) (Nat.lt_of_lt_of_le (mul_add_lt_mul hy h2xR) hchan)
    have ⟨hdR, hmR⟩ := div_mod_linear (a := y) h2xR
    rw [Nat.add_assoc (ch * p.chanStride), hdC, hmC, hdR, hmR]
    simp only [hch, hy, Nat.mul_mod_right, Nat.mul_div_cancel_left _ Nat.two_pos, hx, and_self, ↓reduceIte]
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have h2xC : 2 * x < p.chanStride := Nat.lt_of_lt_of_le h2xLt hchan
    have ⟨hdR, hmR⟩ := div_mod_linear (a := y) (Nat.lt_of_lt_of_le (mul_add_lt_mul hch h2xC) hrow)
    have ⟨hdC, hmC⟩ := div_mod_linear (a := ch) h2xC
    rw [Nat.add_comm (ch * p.chanStride), Nat.add_assoc (y * p.rowStride), hdR, hmR, hdC, hmC]
    simp only [hch, hy, Nat.mul_mod_right, Nat.mul_div_cancel_left _ Nat.two_pos, hx, and_self, ↓reduceIte]

theorem memPort_coordOf_disjoint {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none :=
  port_coordOf_disjoint hs hc0 hh0 hw0 hDisj

theorem read_writeRegion_same (buf : Surface UInt16) {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD (p.offset ch y x / 2) none = val ch y x := by
  have hev := memPort_offset_even hs ch y x
  have hbe := memPort_base_ext_even hs
  have ⟨_, hlt⟩ := memPort_offset_bounds hs hch hy hx
  have hIdxLt : p.offset ch y x / 2 < max buf.size ((p.base + p.extent c h w) / 2) :=
    Nat.lt_of_lt_of_le (div2_lt_of_lt_even hbe (Nat.lt_of_succ_lt hlt)) (Nat.le_max_right _ _)
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some,
    two_mul_div_two hev, memPort_coordOf_offset hs hch hy hx]

theorem memPort_inWrittenRow_false_of_disjoint (p : MemPort) (c h w ext b : Nat)
    (hDisj : b < p.base ∨ p.base + ext ≤ b) :
    p.inWrittenRow c h w ext b = false :=
  port_inWrittenRow_false_of_disjoint p c h w ext b hDisj

theorem read_writeRegion_outside_cell (buf : Surface UInt16) {p : MemPort} {c h w ext b : Nat}
    (hbEv : b % 2 = 0)
    (hCoord : p.coordOf c h w b = none)
    (hRow : p.inWrittenRow c h w ext b = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w ext val).getD (b / 2) none = buf.getD (b / 2) none :=
  MachinePortHelpers.read_writeRegion_outside_cell buf hbEv hCoord hRow val

theorem read_writeRegion_disjoint (buf : Surface UInt16) {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hbEv : b % 2 = 0) (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD (b / 2) none = buf.getD (b / 2) none :=
  read_writeRegion_outside_cell buf hbEv (memPort_coordOf_disjoint hs hc0 hh0 hw0 hDisj)
    (memPort_inWrittenRow_false_of_disjoint p c h w (p.extent c h w) b hDisj) val

theorem read_poisonRange_disjoint (buf : Surface UInt16) {p : MemPort} {c h w lo hi : Nat}
    (hs : memPortStridesOk p c h w)
    (hDisj : hi ≤ p.base ∨ p.base + p.extent c h w ≤ lo)
    (ch : Fin c) (r : Fin h) (col : Fin w) :
    (poisonRange buf lo hi).getD (p.offset ch.val r.val col.val / 2) none =
      buf.getD (p.offset ch.val r.val col.val / 2) none := by
  have hev := memPort_offset_even hs ch.val r.val col.val
  have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hs ch.isLt r.isLt col.isLt
  exact poisonRange_getD_outside buf (by
    rw [two_mul_div_two hev]
    exact hDisj.elim (fun h => Or.inl (Nat.le_trans h hbLo))
      (fun h => Or.inr (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h)))

theorem read_poisonRanges_disjoint :
    ∀ (stages : List L2Range) (buf : Surface UInt16) {p : MemPort} {c h w : Nat},
      memPortStridesOk p c h w →
      (∀ r ∈ stages, r.disjoint { lo := p.base, hi := p.base + p.extent c h w } = true) →
      ∀ (ch : Fin c) (r : Fin h) (col : Fin w),
        (poisonRanges buf stages).getD (p.offset ch.val r.val col.val / 2) none =
          buf.getD (p.offset ch.val r.val col.val / 2) none
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | stg :: rest, buf, p, c, h, w, hs, hDisj, ch, r, col => by
    unfold poisonRanges
    rw [read_poisonRanges_disjoint rest (poisonRange buf stg.lo stg.hi) hs
      (fun s hsM => hDisj s (List.mem_cons_of_mem _ hsM)) ch r col]
    have hd := hDisj stg (List.mem_cons_self ..)
    unfold L2Range.disjoint at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    exact read_poisonRange_disjoint buf hs hd ch r col

-- ============================================================================
-- 2. Bridges, `LiveStateMatch` Invariant, and `ProgState` Frame Lemmas
-- ============================================================================

theorem except_bind_ok_dag {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  ProofHelpers.except_bind_ok h

theorem guardOk_ok_dag {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true :=
  guardOk_ok h

theorem guardForbidOutputSurf_ok {α : Type} {forbid : Bool} {dst : MemRegion}
    {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if forbid = true then
            guardOk (match dst.target with | .outputSurf _ _ => false | _ => true) msg >>= k
          else k ()) = .ok r) :
    (forbid = true → ∀ a sp, dst.target ≠ .outputSurf a sp) ∧ k () = .ok r := by
  cases forbid with
  | false => exact ⟨(fun hc => by cases hc), h⟩
  | true =>
    obtain ⟨_, hNoOut, hRest⟩ := except_bind_ok_dag h
    have hNoOut := guardOk_ok_dag hNoOut
    exact ⟨(fun _ a sp hEq => by rw [hEq] at hNoOut; cases hNoOut), hRest⟩

theorem requireSome_ok_dag {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a :=
  requireSome_ok h

theorem requireNone_ok_dag {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none :=
  requireNone_ok h

theorem allCoords_true_dag (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch < c, ∀ r < h, ∀ col < w, f ch r col = true) :
    Machine.allCoords c h w f = true :=
  allCoords_eq_true c h w f hf

theorem taskKind_eq_of_beq {a b : TaskKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem checkChainReg_sound_dag {ws : Array DecodedWrite} {addr : Nat}
    {expected : Option UInt16} {name : String}
    (h : checkChainReg ws addr expected name = .ok ()) :
    Machine.chainConst (α := F16Exact) ws addr name =
      .ok (expected.map fun c => PeScalar.const (f16ToF32Bits c)) :=
  checkChainReg_sound h

theorem decodeResMemPort_props_dag {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {reg : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok reg) :
    memPortStridesOk reg.port c h w ∧ (∀ a sp, reg.target ≠ .inputSurf a sp) :=
  MachinePortHelpers.decodeResMemPort_props hOk

/-- Validated positive dims and stride legality for a live `MemRegion`. -/
@[expose] def RegionValid (reg : MemRegion) (d : TensorDims) : Prop :=
  0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ memPortStridesOk reg.port d.c d.h d.w

/-- Machine state `st` stores every element of mathematical tensor `t` inside `reg`. -/
@[expose] def RegionMatches (st : ProgState) (reg : MemRegion) (d : TensorDims) (t : Tensor UInt16 d) : Prop :=
  ∃ buf, st.readBuf reg.target = .ok buf ∧
    ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      buf.getD (reg.port.offset ch.val r.val col.val / 2) none = some (t ch r col)

/-- Every element of tensor `t` is already a fixed point of `neNorm` (no `-0.0` or non-canonical NaNs). -/
@[expose] def TensorNormed (d : TensorDims) (t : Tensor UInt16 d) : Prop :=
  ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), neNorm (t ch r col) = t ch r col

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

theorem neNorm_neNorm (u : UInt16) : neNorm (neNorm u) = neNorm u :=
  neNorm_idem u

theorem neNorm_neRelu (u : UInt16) : neNorm (neRelu u) = neRelu u := by
  unfold neRelu; dsimp only; split <;> first | rfl | exact neNorm_neNorm u

theorem neNorm_neActOpDesc {op : NeActOpDesc} (hv : op.Valid) (u : UInt16) :
    neNorm (op.eval u) = op.eval u := by
  cases op with
  | copy => exact neNorm_neNorm u
  | relu => exact neNorm_neRelu u
  | abs => exact neNorm_and_7fff u
  | generalLut tbl preScale shift? => exact neNorm_lutTable_eval tbl preScale shift? u false
  | relu6 | sign | thresholdedRelu _ =>
    dsimp only [NeActOpDesc.eval, f16Clamp]
    split <;> first | rfl | exact neNorm_neNorm u | (split <;> first | rfl | exact neNorm_neNorm u)
  | clip lo hi =>
    rcases hv with ⟨hlo, hhi, _⟩
    dsimp only [NeActOpDesc.eval, f16Clamp]
    split; · exact neNorm_of_isFiniteNormF16 hlo
    split; · exact neNorm_of_isFiniteNormF16 hhi
    exact neNorm_neNorm u
  | threshold _ | clampMax _ | clampMin _ =>
    dsimp only [NeActOpDesc.eval]
    split; · exact neNorm_of_isFiniteNormF16 hv
    exact neNorm_neNorm u

theorem neNorm_round16 (v : F16Exact) : neNorm (F16Exact.round16 v) = F16Exact.round16 v := by
  unfold F16Exact.round16
  by_cases hz : v.mag == 0
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have ⟨hn1Lo, hn1Hi⟩ := scaleRna_norm_bounds (by simpa using hz : v.mag ≠ 0)
    let sign : Nat := if v.neg then 0x8000 else 0
    have hsignCase : sign = 0 ∨ sign = 32768 := by cases v.neg <;> simp [sign]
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
          have ⟨hebLo, hebHi⟩ := int_add15_toNat_bounds hm14 h16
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
            have hNe0 : scaleRna n (e + 14) ≠ 0 := by simpa using hn2z
            have hValHi : scaleRna n (e + 14) < 31744 :=
              Nat.lt_of_le_of_lt hn2Le (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
            exact neNorm_eq_self_of_sign_toNat hsignCase (Nat.pos_of_ne_zero hNe0) hValHi
              (sign_add_toUInt16_toNat hsignCase hValHi)
    by_cases h2048 : n1 == 2048
    · simp only [n1] at h2048 ⊢; simp only [h2048, ↓reduceIte]
      exact hne 1024 (e0 + 1) (Nat.le_refl _) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
    · simp only [n1] at h2048 ⊢; simp only [h2048, Bool.false_eq_true, ↓reduceIte]
      have hNe : n1 ≠ 2048 := by simpa [n1] using h2048
      exact hne n1 e0 hn1Lo (Nat.lt_of_le_of_ne hn1Hi hNe)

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
  | max => dsimp only; split <;> first | rfl | exact neNorm_round16 _
  | avg excl =>
    dsimp only
    generalize (if excl then
      (List.range kh).foldl (fun c ky =>
        if 0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
           ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin : Int) then c + 1 else c) 0 *
      (List.range kw).foldl (fun c kx =>
        if 0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
           ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win : Int) then c + 1 else c) 0
    else kh * kw) = cnt
    split <;> first | rfl | exact neNorm_round16 _

theorem neNorm_nePoolScaleMul (f16Sum scaleBits : UInt16) :
    neNorm (nePoolScaleMul f16Sum scaleBits) = nePoolScaleMul f16Sum scaleBits := by
  unfold nePoolScaleMul
  split
  · split
    · rfl
    · have h := u16_and_8000_toNat (f16Sum ^^^ scaleBits)
      by_cases hs : (f16Sum ^^^ scaleBits).toNat < 32768
      · rw [u16_eq_of_toNat (show ((f16Sum ^^^ scaleBits) &&& 0x8000).toNat = (0x0000 : UInt16).toNat by
          rw [h]; simp only [hs, ↓reduceIte]; rfl)]; decide
      · rw [u16_eq_of_toNat (show ((f16Sum ^^^ scaleBits) &&& 0x8000).toNat = (0x8000 : UInt16).toNat by
          rw [h]; simp only [hs, ↓reduceIte]; rfl)]; decide
  · exact neNorm_round16 _

private theorem foldl_opt_neNorm {α : Type} {f : Option UInt16 → α → Option UInt16}
    (hStep : ∀ acc x, (∀ z, acc = some z → neNorm z = z) →
      ∀ z, f acc x = some z → neNorm z = z) :
    ∀ (xs : List α) (init : Option UInt16),
      (∀ z, init = some z → neNorm z = z) →
      ∀ z, xs.foldl f init = some z → neNorm z = z
  | [], _, hInit, z, hz => hInit z hz
  | x :: rest, init, hInit, z, hz =>
    foldl_opt_neNorm hStep rest (f init x) (hStep init x hInit) z hz

private theorem opt_neNorm_update {acc : Option UInt16} {v : UInt16}
    {p : UInt16 → Prop} [∀ cur, Decidable (p cur)] {z : UInt16}
    (hz : (match acc with | none => some v | some cur => some (if p cur then v else cur)) = some z)
    (hAcc : ∀ z, acc = some z → neNorm z = z) (hv : neNorm v = v) :
    neNorm z = z := by
  cases acc with
  | none => cases hz; exact hv
  | some cur =>
    cases hz; split
    · exact hv
    · exact hAcc cur rfl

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
      split at hz
      · refine foldl_opt_neNorm (fun accX kx hAx q hq => ?_) (List.range kw) accY hA z hz
        split at hq
        · exact opt_neNorm_update hq hAx (neNorm_neNorm _)
        · exact hAx q hq
      · exact hA z hz

private theorem neNorm_0x7c00 : neNorm (0x7c00 : UInt16) = 0x7c00 := by
  rw [Vane.Proofs.Fp16Helpers.neNorm_iff_toNat]
  exact ⟨Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)), Nat.le_refl _⟩

private theorem neNorm_0x0000 : neNorm (0x0000 : UInt16) = 0x0000 := rfl

private theorem neNorm_evalPeRedPostOp (postOp : Nat) (acc : F16Exact) :
    neNorm (evalPeRedPostOp postOp acc) = evalPeRedPostOp postOp acc := by
  match postOp with
  | 0 => exact neNorm_round16 acc
  | 1 =>
    simp only [evalPeRedPostOp]
    cases peRedNorm11 acc with | none => exact neNorm_0x7c00 | some _ => exact neNorm_round16 _
  | 2 =>
    simp only [evalPeRedPostOp]
    cases peRedNorm11 acc with
    | none => exact neNorm_0x7c00
    | some t =>
      rcases t with ⟨neg, _, _⟩
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact neNorm_round16 _
      · simp only [↓reduceIte]; exact neNorm_0x0000
  | 3 =>
    simp only [evalPeRedPostOp]
    cases peRedNorm11 acc with | none => exact neNorm_0x0000 | some _ => exact neNorm_round16 _
  | _ + 4 =>
    simp only [evalPeRedPostOp]
    exact neNorm_0x0000

theorem neNorm_evalPeReduceCell (sH sD w : Nat) (kind : PeReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) :
    neNorm (evalPeReduceCell sH sD w kind readIn) =
    evalPeReduceCell sH sD w kind readIn := by
  unfold evalPeReduceCell
  split
  · dsimp only; split <;> first | rfl | exact neNorm_round16 _
  · exact neNorm_evalPeRedPostOp _ _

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


theorem memRegionEquiv_elim {d : TensorDims} {a b : MemRegion}
    (h : memRegionEquiv d a b = true) :
    a.target = b.target ∧ a.port.layout = b.port.layout ∧ a.port.base = b.port.base ∧
    (d.h = 1 ∨ a.port.rowStride = b.port.rowStride) ∧
    (d.c = 1 ∨ a.port.chanStride = b.port.chanStride) := by
  unfold memRegionEquiv at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨memTarget_eq_of_beq h.1.1.1.1, memLayout_eq_of_beq h.1.1.1.2, beq_iff_eq.mp h.1.1.2,
    h.1.2.imp beq_iff_eq.mp beq_iff_eq.mp, h.2.imp beq_iff_eq.mp beq_iff_eq.mp⟩

theorem memRegionEquiv_symm {d : TensorDims} {a b : MemRegion}
    (h : memRegionEquiv d a b = true) : memRegionEquiv d b a = true := by
  obtain ⟨ht, hl, hb, hr, hc⟩ := memRegionEquiv_elim h
  have htB : (b.target == a.target) = true := by rw [ht]; cases b.target <;> simp [BEq.beq, instBEqMemTarget.beq]
  have hlB : (b.port.layout == a.port.layout) = true := by rw [hl]; cases b.port.layout <;> rfl
  unfold memRegionEquiv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨htB, hlB⟩, hb.symm⟩, hr.imp id Eq.symm⟩, hc.imp id Eq.symm⟩

theorem memRegionEquiv_offset {d : TensorDims} {a b : MemRegion}
    (h : memRegionEquiv d a b = true) {ch y x : Nat}
    (hch : ch < d.c) (hy : y < d.h) :
    a.port.offset ch y x = b.port.offset ch y x := by
  obtain ⟨_, _, hBase, hRow, hChan⟩ := memRegionEquiv_elim h
  unfold MemPort.offset
  rw [hBase, mul_eq_of_eq_one_or_eq hch hChan, mul_eq_of_eq_one_or_eq hy hRow]

theorem memRegionEquiv_regionMatches {st : ProgState} {a b : MemRegion} {d : TensorDims}
    {t : Tensor UInt16 d} (hEq : memRegionEquiv d a b = true)
    (hM : RegionMatches st b d t) : RegionMatches st a d t := by
  obtain ⟨hTgt, _, _, _, _⟩ := memRegionEquiv_elim hEq
  rcases hM with ⟨buf, hRead, hElem⟩
  exact ⟨buf, hTgt ▸ hRead, fun ch r col => by
    rw [memRegionEquiv_offset hEq ch.isLt r.isLt]; exact hElem ch r col⟩

/-- Core multi-task translation-validation invariant. -/
@[expose] def LiveStateMatch (out0 : ValidatedSurface) (vEnv : DagEnv) (loc : LiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  ∀ v reg d normed, (v, reg, d, normed) ∈ loc →
    RegionValid reg d ∧
    ∃ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩ ∧ RegionMatches st reg d t ∧
      (normed = true → TensorNormed d t)

theorem lookupLoc_mem {loc : LiveLocMap} {v : ValueId} {reg : MemRegion}
    {d : TensorDims} {normed : Bool}
    (h : lookupLoc loc v = some (reg, d, normed)) : (v, reg, d, normed) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold lookupLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem checkDisjointAll_elim {dst : MemRegion} {d : TensorDims} {tid : Nat}
    {loc : LiveLocMap} (h : checkDisjointAll dst d tid loc = .ok ()) :
    ∀ v reg dl normed, (v, reg, dl, normed) ∈ loc → regionDisjointFromWrite dst d reg dl = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkDisjointAll at h
    obtain ⟨_, h1, hrest⟩ := except_bind_ok_dag h
    intro v reg dl normed hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact guardOk_ok_dag h1
    · exact ih hrest v reg dl normed hm'

private theorem checkStagesDisjointRange_elim {liveRange : L2Range} {v : ValueId} {tid : Nat}
    {stages : List L2Range} (h : checkStagesDisjointRange liveRange v tid stages = .ok ()) :
    ∀ r ∈ stages, r.disjoint liveRange = true := by
  induction stages with
  | nil => intro _ hm; cases hm
  | cons s rest ih =>
    unfold checkStagesDisjointRange at h
    obtain ⟨_, h1, hrest⟩ := except_bind_ok_dag h
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact guardOk_ok_dag h1
    · exact ih hrest r hm'

theorem checkStageDisjointAll_elim {stages : List L2Range} {tid : Nat} {loc : LiveLocMap}
    (h : checkStageDisjointAll stages tid loc = .ok ()) :
    ∀ v reg dl normed, (v, reg, dl, normed) ∈ loc → reg.target = .l2 →
      ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dl.c dl.h dl.w } = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkStageDisjointAll at h
    intro v reg dl normed hm hL2
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simp only [hL2] at h
      obtain ⟨_, h1, _⟩ := except_bind_ok_dag h
      exact checkStagesDisjointRange_elim h1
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
    exact ⟨buf, by simpa [ProgState.readBuf, ht] using hRead, hElem⟩
  | l2 =>
    simp only [ProgState.readBuf, ht, Except.ok.injEq] at hRead; subst hRead
    exact ⟨poisonRanges st.l2 stages, by simp [ProgState.readBuf, ht], fun ch r col => by
      rw [read_poisonRanges_disjoint stages st.l2 hRegV.2.2.2 (hDisj ht) ch r col]
      exact hElem ch r col⟩

theorem checkIntraTaskL2_append {xs ys : List L2Access}
    (h : checkIntraTaskL2 (xs ++ ys) = .ok ()) {a b : L2Access}
    (ha : a ∈ xs) (hb : b ∈ ys) (hw : a.isWrite = true ∨ b.isWrite = true) :
    a.range.disjoint b.range = true := by
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.mp ha
  exact checkIntraTaskL2_pairs h (l1 := l1) (l2 := l2 ++ ys) (by simp [List.append_assoc])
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
  have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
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
  ⟨hIn, fun _ => hOut, fun y1 y2 hy1 hy2 _ _ _ _ => by
    have : y1 = y2 := by simpa using hy1.symm.trans (hOut.symm.trans hy2)
    subst this; rfl⟩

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
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeRegion y0 dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by unfold ProgState.writeBuf; rw [hy0]; simp [st', y'], ⟨y', rfl⟩,
      ⟨y', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same y0 hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv hCoord hRow => by
        have hy1' : y0 = y1 := by simpa [hy0] using hy1
        have hy2' : y' = y2 := by simpa [st'] using hy2
        rw [← hy1', ← hy2']; exact read_writeRegion_outside_cell y0 hbEv hCoord hRow val⟩,
      (fun buf buf' hRd hRd' _ b hbEv hCoord hRow => by
        simp only [ProgState.readBuf, ht, hy0, st', beq_self_eq_true, Array.find?_singleton,
          ↓reduceIte, Except.ok.injEq] at hRd hRd'
        subst hRd; subst hRd'; exact read_writeRegion_outside_cell y0 hbEv hCoord hRow val), ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | outputSurf a2 sp2 =>
      simp only [ProgState.readBuf, hlt, hy0] at hRead
      by_cases ha : out0.sect.addr == a2
      · have haEq : a2 = out0.sect.addr := (beq_iff_eq.mp ha).symm; subst haEq
        simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        have hRng := regionDisjointFromWrite_same (by simp [targetsAlias, ht, hlt]) hDisj
        exact ⟨y', by simp [ProgState.readBuf, hlt, st'],
          writeRegion_preserves_disjoint y0 hDstV hLiveV hRng hMatch val⟩
      · simp [ha] at hRead
  | l2 =>
    let l2' := writeRegion st.l2 dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with l2 := l2' }
    refine ⟨st', by unfold ProgState.writeBuf; simp [st', l2'], ⟨y0, hy0⟩,
      ⟨l2', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same st.l2 hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      outputsPreservedOutside_of_eq rfl rfl, (fun _ _ _ _ hNotL2 => absurd ht hNotL2), ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | l2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      have hRng := regionDisjointFromWrite_same (by simp [targetsAlias, ht, hlt]) hDisj
      exact ⟨l2', by simp [ProgState.readBuf, hlt, st'],
        writeRegion_preserves_disjoint st.l2 hDstV hLiveV hRng hMatch val⟩
  | scratch sz =>
    let sc' := writeRegion st.scratch dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeBuf; simp [st', sc'], ⟨y0, hy0⟩,
      ⟨sc', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same st.scratch hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      outputsPreservedOutside_of_eq rfl rfl,
      (fun buf buf' hRd hRd' _ b hbEv hCoord hRow => by
        simp only [ProgState.readBuf, ht, st', Except.ok.injEq] at hRd hRd'
        subst hRd; subst hRd'; exact read_writeRegion_outside_cell st.scratch hbEv hCoord hRow val), ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | l2 =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | scratch _ =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      have hRng := regionDisjointFromWrite_same (by simp [targetsAlias, ht, hlt]) hDisj
      exact ⟨sc', by simp [ProgState.readBuf, hlt, st'],
        writeRegion_preserves_disjoint st.scratch hDstV hLiveV hRng hMatch val⟩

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

-- ============================================================================
-- 3. Single-Task & Multi-Task Step Soundness
-- ============================================================================

theorem checkDisabledSrc2_elim {ws : Array DecodedWrite}
    (h : checkDisabledSrc2 ws = .ok ()) :
    ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
  intro s2 hs2; unfold checkDisabledSrc2 at h; simp only [hs2] at h
  exact beq_iff_eq.mp (guardOk_ok_dag h)

theorem validateDagOneSrc_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {d : TensorDims} {srcReg dst : MemRegion}
    {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 d}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg d t)
    (hVal : validateDagOneSrc info out0 ws known isNeAct d srcReg taskId = .ok (dst, stages))
    (f : UInt16 → UInt16) :
    RegionValid dst d ∧
    ∃ st', Machine.stepOneSrc info ws known isNeAct f st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst d (fun ch r col => f (t ch r col)) ∧
      OutputsPreservedOutside out0 dst d st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst d liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagOneSrc at hVal
  obtain ⟨_, hKnown, hVal1⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
  obtain ⟨_, hcd, hVal3⟩ := except_bind_ok_dag hVal2; rcases guardDims_ok hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hSrc2, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨src, hDecSrc, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrcEq, hVal⟩ := except_bind_ok_dag hVal; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst', hDecDst, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOutMatch, hVal⟩ := except_bind_ok_dag hVal; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨srcStage?, hDecSrcSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨dstStage?, hDecDstSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst d := ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  rcases memRegionEquiv_regionMatches hSrcEq hSrcM with ⟨srcBuf, hReadSrc, hSrcElem⟩
  have hAllRead : Machine.allCoords d.c d.h d.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by rw [hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩]; rfl
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch
    (fun ch r col => f (t ch r col))
    (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).map f)
    (fun ch r col => by rw [hSrcElem ch r col]; rfl)
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent d.c d.h d.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2; subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : oneSrcL2Accesses src dst d.c d.h d.w (some r) none =
          ((l2AccessOfRegion src d.c d.h d.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by simp [oneSrcL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent d.c d.h d.w)) true ∈
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  unfold Machine.stepOneSrc
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
  | none =>
    simp only [hKnown, hDims, hTh, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok,
      hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, hWb, stages']
  | some s2 =>
    simp only [hKnown, hDims, hTh, checkDisabledSrc2_elim hSrc2 s2 hs2, bne_self_eq_false,
      hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']

private theorem bcast_read_region {reg : MemRegion} {d dout : TensorDims} {t : Tensor UInt16 d}
    (hb : BcastValid d dout) {buf : Surface UInt16}
    (hElem : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      buf.getD (reg.port.offset ch.val r.val col.val / 2) none = some (t ch r col))
    (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w) :
    buf.getD (reg.port.offset (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val)
      (Machine.bcastIdx d.w col.val) / 2) none = some (t.bget hb ch r col) :=
  hElem ⟨_, bcastIdx_lt_dim hb.1 hb.2.2.2.1 ch.isLt⟩
    ⟨_, bcastIdx_lt_dim hb.2.1 hb.2.2.2.2.1 r.isLt⟩
    ⟨_, bcastIdx_lt_dim hb.2.2.1 hb.2.2.2.2.2 col.isLt⟩

theorem validateDagTwoSrc_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {binOp : PeBinOp} {rev : Bool} {dx dz dout : TensorDims}
    {xReg zReg dst : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {tx : Tensor UInt16 dx} {tz : Tensor UInt16 dz}
    (hPos : 0 < dout.c ∧ 0 < dout.h ∧ 0 < dout.w)
    (hbx : BcastValid dx dout) (hbz : BcastValid dz dout)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hxM : RegionMatches st xReg dx tx) (hzM : RegionMatches st zReg dz tz)
    (hVal : validateDagTwoSrc info out0 ws binOp rev dx dz dout xReg zReg taskId = .ok (dst, stages)) :
    let outT : Tensor UInt16 dout := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    RegionValid dst dout ∧
    ∃ st', Machine.stepTwoSrc info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dout outT ∧
      OutputsPreservedOutside out0 dst dout st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dout liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagTwoSrc at hVal
  obtain ⟨wOp, hOpFind, hVal1⟩ := except_bind_ok_dag hVal; have hOpFind := requireSome_ok_dag hOpFind
  obtain ⟨_, hOpVal, hVal2⟩ := except_bind_ok_dag hVal1; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
  obtain ⟨_, hKnown, hVal3⟩ := except_bind_ok_dag hVal2; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
  obtain ⟨_, hcd, hVal5⟩ := except_bind_ok_dag hVal4; rcases guardDims_ok hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨th, hTh, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨bcast, hBcastReg, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨⟨c1, h1, w1⟩, hSrc1Dims, hVal8⟩ := except_bind_ok_dag hVal7; dsimp only at hVal8
  obtain ⟨⟨c2, h2, w2⟩, hSrc2Dims, hVal9⟩ := except_bind_ok_dag hVal8; dsimp only at hVal9
  obtain ⟨_, hc1, hVal10⟩ := except_bind_ok_dag hVal9; rcases guardDims_ok hc1 with ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hc2, hVal11⟩ := except_bind_ok_dag hVal10; rcases guardDims_ok hc2 with ⟨rfl, rfl, rfl⟩
  obtain ⟨src1, hDec1, hVal⟩ := except_bind_ok_dag hVal11
  obtain ⟨src2, hDec2, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hEq1, hVal⟩ := except_bind_ok_dag hVal; have hEq1 := guardOk_ok_dag hEq1
  obtain ⟨_, hEq2, hVal⟩ := except_bind_ok_dag hVal; have hEq2 := guardOk_ok_dag hEq2
  obtain ⟨dst', hDecDst, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOutMatch, hVal⟩ := except_bind_ok_dag hVal; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hDisj1, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hDisj2, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨src1Stage?, hDecSt1, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨src2Stage?, hDecSt2, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨dstStage?, hDecDstSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst dout := ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  have hBufs : ∃ buf1 buf2,
      st.readBuf src1.target = .ok buf1 ∧ st.readBuf src2.target = .ok buf2 ∧
      ∀ (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w),
        buf1.getD (src1.port.offset
          (Machine.bcastIdx (if rev then dz else dx).c ch.val)
          (Machine.bcastIdx (if rev then dz else dx).h r.val)
          (Machine.bcastIdx (if rev then dz else dx).w col.val) / 2) none =
          some (if rev then tz.bget hbz ch r col else tx.bget hbx ch r col) ∧
        buf2.getD (src2.port.offset
          (Machine.bcastIdx (if rev then dx else dz).c ch.val)
          (Machine.bcastIdx (if rev then dx else dz).h r.val)
          (Machine.bcastIdx (if rev then dx else dz).w col.val) / 2) none =
          some (if rev then tx.bget hbx ch r col else tz.bget hbz ch r col) := by
    cases rev
    · rcases memRegionEquiv_regionMatches hEq1 hxM with ⟨b1, hr1, he1⟩
      rcases memRegionEquiv_regionMatches hEq2 hzM with ⟨b2, hr2, he2⟩
      exact ⟨b1, b2, hr1, hr2, fun ch r col => ⟨bcast_read_region hbx he1 ch r col, bcast_read_region hbz he2 ch r col⟩⟩
    · rcases memRegionEquiv_regionMatches hEq1 hzM with ⟨b1, hr1, he1⟩
      rcases memRegionEquiv_regionMatches hEq2 hxM with ⟨b2, hr2, he2⟩
      exact ⟨b1, b2, hr1, hr2, fun ch r col => ⟨bcast_read_region hbz he1 ch r col, bcast_read_region hbx he2 ch r col⟩⟩
  rcases hBufs with ⟨buf1, buf2, hRead1, hRead2, hR12⟩
  have hAllRead : Machine.allCoords dout.c dout.h dout.w (fun ch y x =>
      (buf1.getD (src1.port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).isSome &&
      (buf2.getD (src2.port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch)
        (Machine.bcastIdx (if rev then dx else dz).h y)
        (Machine.bcastIdx (if rev then dx else dz).w x) / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      have ⟨hr1, hr2⟩ := hR12 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩; rw [hr1, hr2]; rfl
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun ch y x =>
      (buf1.getD (src1.port.offset
        (Machine.bcastIdx (if rev then dz else dx).c ch)
        (Machine.bcastIdx (if rev then dz else dx).h y)
        (Machine.bcastIdx (if rev then dz else dx).w x) / 2) none).bind fun a =>
      (buf2.getD (src2.port.offset
        (Machine.bcastIdx (if rev then dx else dz).c ch)
        (Machine.bcastIdx (if rev then dx else dz).h y)
        (Machine.bcastIdx (if rev then dx else dz).w x) / 2) none).map fun b =>
        peF16Binary (peBinOpToMachine binOp) a b)
    (fun ch r col => by have ⟨hr1, hr2⟩ := hR12 ch r col; rw [hr1, hr2]; cases rev <;> rfl)
  let stages' := src1Stage?.toList ++ src2Stage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent dout.c dout.h dout.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2; subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil, List.mem_append] at hr
    let hw1 := if rev then dz else dx; let hw2 := if rev then dx else dz
    let pre := (l2AccessOfRegion src1 hw1.c hw1.h hw1.w false).toList ++
      (src1Stage?.map fun x => L2Access.mk x true).toList ++
      (l2AccessOfRegion src2 hw2.c hw2.h hw2.w false).toList ++
      (src2Stage?.map fun x => L2Access.mk x true).toList
    have hSplit : twoSrcL2Accesses src1 hw1.c hw1.h hw1.w src2 hw2.c hw2.h hw2.w dst dout.c dout.h dout.w
        src1Stage? src2Stage? none = pre ++ (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by
      simp [twoSrcL2Accesses, pre, List.append_assoc]
    rw [hSplit] at hL2Ok
    have hPreMem : L2Access.mk r true ∈ pre := by
      rcases hr with hr1 | hr2
      · cases h1s : src1Stage? with
        | none => simp [h1s] at hr1
        | some s => simp only [h1s, Option.toList_some, List.mem_singleton] at hr1; subst hr1; simp [pre, h1s]
      · cases h2s : src2Stage? with
        | none => simp [h2s] at hr2
        | some s => simp only [h2s, Option.toList_some, List.mem_singleton] at hr2; subst hr2; simp [pre, h2s]
    have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent dout.c dout.h dout.w)) true ∈
        (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by simp [l2AccessOfRegion, hL2]
    exact checkIntraTaskL2_append hL2Ok hPreMem hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  unfold Machine.stepTwoSrc
  simp only [hOpFind, hOpVal, binaryOp_ofWord_regValue, hKnown, hDims, hTh, hBcastReg,
    hSrc1Dims, hSrc2Dims, hDec1, hDec2, hDecDst, hDisj1, hDisj2, hDecSt1, hDecSt2, hDecDstSt,
    hL2Ok, hRead1, hRead2, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure, hWb, stages']


theorem alignUp8_ge_dag (n : Nat) : n ≤ alignUp n 8 :=
  alignUp_ge n 8

theorem alignUp8_dvd_dag (n : Nat) : alignUp n 8 % 8 = 0 :=
  alignUp_dvd n 8 (Nat.zero_lt_succ 7)

theorem decodeNeViewDmaStride_dvd_dag {ws : Array DecodedWrite} {dim addr sv : Nat}
    {nm dirLbl : String}
    (hOk : Machine.decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv) : sv % 64 = 0 :=
  decodeNeViewDmaStride_mod64 hOk

theorem ex_ite_err_dag {α : Type} {c : Bool} {e : String} {k : Except String α} {r : α}
    (h : (if c = true then Except.error e else k) = .ok r) : c = false ∧ k = .ok r :=
  except_ite_error_ok h

theorem ex_ite_bind_err_dag {α : Type} {c : Bool} {e : String}
    {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error e >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r :=
  except_ite_throw_ok h

theorem ex_ite_prop_bind_err_dag {α : Type} {p : Prop} [Decidable p] {e : String}
    {k : Unit → Except String α} {r : α}
    (h : (if p then (Except.error e >>= k) else k ()) = .ok r) :
    ¬p ∧ k () = .ok r :=
  except_ite_prop_throw_ok h

theorem decodeNeViewSrcPort_toMemRegion3D_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {src : Machine.NeViewSrcPort}
    (hOk : Machine.decodeNeViewSrcPort info ws 1 c h w = .ok src) :
    src.target = (src.toMemRegion3D c h w).target ∧
    ∀ ch < c, ∀ y < h, ∀ x < w,
      src.offset 0 ch y x = (src.toMemRegion3D c h w).port.offset ch y x := by
  have ⟨⟨_, hRest⟩, _⟩ := decodeNeViewSrcPort_props hOk
  cases hIsL2 : src.isL2 with
  | true =>
    simp only [hIsL2, ↓reduceIte] at hRest
    exact ⟨by simp [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, hRest.1], fun ch _ y _ x _ => by
      simp [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, Machine.NeViewSrcPort.offset, MemPort.offset]⟩
  | false =>
    have hMul1 : ∀ {i n s s' : Nat}, i < n → i * s = i * (if n == 1 then s' else s) := by
      intro i n s s' hi
      by_cases h1 : n == 1
      · have hi0 : i = 0 := Nat.lt_one_iff.mp (beq_iff_eq.mp h1 ▸ hi)
        simp [hi0]
      · simp [h1]
    refine ⟨by simp [Machine.NeViewSrcPort.toMemRegion3D, hIsL2], fun ch hch y hy x _ => ?_⟩
    simp only [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, Bool.false_eq_true, ↓reduceIte,
      Machine.NeViewSrcPort.offset, MemPort.offset, Nat.zero_mul, Nat.add_zero]
    rw [hMul1 (s := src.cStride) (s' := h * (if h == 1 then alignUp (2 * w) 64 else src.hStride)) hch,
        hMul1 (s := src.hStride) (s' := alignUp (2 * w) 64) hy]

private theorem decodeAxis_iff {dim rawSt st bound j : Nat}
    (hDim : 0 < dim) (hStPos : 0 < st) (hBnd : bound ≤ st) (hGt : dim > 1 → rawSt = st) :
    ((Machine.decodeAxis dim rawSt j).1 < dim ∧ (Machine.decodeAxis dim rawSt j).2 < bound →
      (Machine.decodeAxis dim rawSt j).1 = j / st ∧ (Machine.decodeAxis dim rawSt j).2 = j % st ∧
      j / st < dim ∧ j % st < bound) ∧
    (j / st < dim ∧ j % st < bound →
      (Machine.decodeAxis dim rawSt j).1 = j / st ∧ (Machine.decodeAxis dim rawSt j).2 = j % st ∧
      (Machine.decodeAxis dim rawSt j).1 < dim ∧ (Machine.decodeAxis dim rawSt j).2 < bound) := by
  unfold Machine.decodeAxis
  by_cases h1 : dim > 1
  · simp only [h1, ↓reduceIte, hGt h1]
    exact ⟨fun ⟨hq, hr⟩ => ⟨trivial, trivial, hq, hr⟩, fun ⟨hq, hr⟩ => ⟨trivial, trivial, hq, hr⟩⟩
  · have hEq1 : dim = 1 := Nat.le_antisymm (Nat.le_of_not_gt h1) hDim
    simp only [h1, ↓reduceIte]
    constructor
    · rintro ⟨_, hr⟩
      have hlt : j < st := Nat.lt_of_lt_of_le hr hBnd
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, rfl, hDim, hr⟩
    · rintro ⟨hq, hr⟩
      have hlt : j < st := Nat.one_mul st ▸ div_mod_lt_mul1 (hEq1 ▸ hq) hStPos
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; rw [Nat.mod_eq_of_lt hlt] at hr
      exact ⟨rfl, rfl, hDim, hr⟩

private theorem decode3Axes_two_axis_iff
    {d1 rawS1 s1 d2 rawS2 s2 nSt bound j : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hs2 : 0 < s2)
    (hbnd : bound ≤ s2) (hs1 : d2 * s2 ≤ s1)
    (hGt1 : d1 > 1 → rawS1 = s1) (hGt2 : d2 > 1 → rawS2 = s2) :
    let d := Machine.decode3Axes d2 rawS2 d1 rawS1 1 nSt j
    (d.1 < 1 ∧ d.2.1 < d1 ∧ d.2.2.1 < d2 ∧ d.2.2.2 < bound →
      d.2.1 = j / s1 ∧ d.2.2.1 = j % s1 / s2 ∧ d.2.2.2 = j % s1 % s2 ∧
      j / s1 < d1 ∧ j % s1 / s2 < d2 ∧ j % s1 % s2 < bound) ∧
    (j / s1 < d1 ∧ j % s1 / s2 < d2 ∧ j % s1 % s2 < bound →
      d.1 < 1 ∧ d.2.1 = j / s1 ∧ d.2.2.1 = j % s1 / s2 ∧ d.2.2.2 = j % s1 % s2) := by
  intro d; dsimp only [d]; unfold Machine.decode3Axes
  have hs1Pos : 0 < s1 := Nat.lt_of_lt_of_le (Nat.mul_pos hd2 hs2) hs1
  rw [show Machine.decodeAxis 1 nSt j = (0, j) from rfl]
  have hOut := decodeAxis_iff (j := j) hd1 hs1Pos hs1 hGt1
  rcases h1 : Machine.decodeAxis d1 rawS1 j with ⟨q1, r1⟩
  have hIn := decodeAxis_iff (j := r1) hd2 hs2 hbnd hGt2
  rcases h2 : Machine.decodeAxis d2 rawS2 r1 with ⟨q2, r2⟩
  simp only [h1, h2] at hOut hIn ⊢
  constructor
  · rintro ⟨_, hq1, hq2, hr2⟩
    have ⟨eq2, er2, hq2', hr2'⟩ := hIn.1 ⟨hq2, hr2⟩
    have ⟨eq1, er1, hq1', _⟩ := hOut.1 ⟨hq1, div_mod_lt_mul1 hq2' hs2⟩
    rw [er1] at eq2 er2 hq2' hr2'
    exact ⟨eq1, eq2, er2, hq1', hq2', hr2'⟩
  · rintro ⟨hq1, hq2, hr2⟩
    have ⟨eq1, er1, _, _⟩ := hOut.2 ⟨hq1, div_mod_lt_mul1 hq2 hs2⟩
    have ⟨eq2, er2, _, _⟩ := hIn.2 ⟨er1.symm ▸ hq2, er1.symm ▸ hr2⟩
    rw [er1] at eq2 er2
    exact ⟨Nat.zero_lt_one, eq1, eq2, er2⟩

theorem decodeNeViewDstPort_toMemRegion3D_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {dst : Machine.NeViewDstPort}
    (hPos : 0 < c ∧ 0 < h ∧ 0 < w)
    (hOk : Machine.decodeNeViewDstPort info ws 1 c h w false = .ok dst)
    (hOrd : (dst.isL2 || dst.axisOrder == .hcn) = true) :
    let r3 := dst.toMemRegion3D c h w
    memPortStridesOk r3.port c h w ∧
    r3.target = dst.target ∧
    (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
    dst.extent 1 c h w = r3.port.extent c h w ∧
    (∀ b, dst.coordOf 1 c h w b =
      (r3.port.coordOf c h w b).map fun p => (0, p.1, p.2.1, p.2.2)) ∧
    (∀ b, dst.inWrittenRow 1 c h w b =
      r3.port.inWrittenRow c h w (r3.port.extent c h w) b) := by
  intro r3
  rcases hPos with ⟨hc0, hh0, hw0⟩
  have ⟨⟨hBaseMod, hRest⟩, hNotIn⟩ := decodeNeViewDstPort_props hOk
  cases hIsL2 : dst.isL2 with
  | true =>
    simp only [hIsL2, ↓reduceIte] at hRest
    rcases hRest with ⟨hTgtL2, _, hOrdChn, hN0, hChsEq, hRowEq⟩
    have hw8ge := alignUp8_ge_dag w
    have hw8dvd := alignUp8_dvd_dag w
    have h2w8Dvd : (2 * alignUp w 8) % 16 = 0 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hw8dvd
      rw [hk, ← Nat.mul_assoc]; exact Nat.mul_mod_right 16 k
    have h2wLeChs : 2 * w ≤ dst.cStride := hChsEq ▸ Nat.mul_le_mul_left 2 hw8ge
    have hr3Eq : r3 =
        { target := .l2,
          port := { layout := .hcw, base := dst.base, chanStride := dst.cStride, rowStride := dst.hStride } } := by
      simp [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2]
    have hStr : memPortStridesOk r3.port c h w := by
      rw [hr3Eq]; unfold memPortStridesOk; dsimp only
      rw [hRowEq, hChsEq]
      exact ⟨hBaseMod, h2w8Dvd, mul_mod_zero_of_right h2w8Dvd, Nat.mul_le_mul_left 2 hw8ge, Nat.le_refl _⟩
    have hExt : dst.extent 1 c h w = r3.port.extent c h w := by
      rw [hr3Eq]; simp [Machine.NeViewDstPort.extent, MemPort.extent, hIsL2]
    refine ⟨hStr, by rw [hr3Eq, hTgtL2], hNotIn, hExt, ?_, ?_⟩
    · intro b
      unfold Machine.NeViewDstPort.coordOf MemPort.coordOf
      rw [hr3Eq]; dsimp only
      by_cases hb : b < dst.base
      · simp [hb]
      · simp only [hb, ↓reduceIte, Machine.NeViewDstPort.orderedAxes, hOrdChn, hN0,
          Machine.NeViewAxisOrder.unpack]
        generalize b - dst.base = j
        have ⟨hFwd, hBwd⟩ := decode3Axes_two_axis_iff
          (rawS1 := dst.hStride) (s1 := dst.hStride) (rawS2 := dst.cStride) (s2 := dst.cStride)
          (nSt := 0) (j := j) hh0 hc0 (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hw0) h2wLeChs)
          h2wLeChs (by rw [hRowEq]; exact Nat.le_refl _) (fun _ => rfl) (fun _ => rfl)
        by_cases hR : (j % dst.hStride / dst.cStride < c ∧ j / dst.hStride < h ∧
            j % dst.hStride % dst.cStride % 2 = 0 ∧ j % dst.hStride % dst.cStride / 2 < w)
        · have ⟨hd1, hd2, hd3, hd4⟩ := hBwd ⟨hR.2.1, hR.1, lt_two_mul_of_div2_lt hR.2.2.2⟩
          have hd1z : (Machine.decode3Axes c dst.cStride h dst.hStride 1 0 j).1 = 0 := Nat.lt_one_iff.mp hd1
          simp only [hR, ↓reduceIte, Option.map_some, hd1z, hd2, hd3, hd4, Nat.zero_lt_one, and_self]
        · simp only [hR, ↓reduceIte, Option.map_none]
          apply ite_eq_right; rintro ⟨hL1, hL2, hL3, hL4, hL5⟩
          have hxb : (Machine.decode3Axes c dst.cStride h dst.hStride 1 0 j).2.2.2 < 2 * w :=
            lt_two_mul_of_div2_lt hL5
          have ⟨_, _, e3, hy', hc', _⟩ := hFwd ⟨hL1, hL2, hL3, hxb⟩
          exact hR ⟨hc', hy', e3 ▸ hL4, e3 ▸ hL5⟩
    · intro b
      unfold Machine.NeViewDstPort.inWrittenRow MemPort.inWrittenRow
      rw [hr3Eq]; dsimp only
      simp only [hIsL2, ↓reduceIte]
      by_cases hb : b < dst.base
      · simp [hb, Nat.not_le.mpr hb]
      · simp [hb, Nat.le_of_not_lt hb, Machine.NeViewDstPort.extent, MemPort.extent, hIsL2]; rfl
  | false =>
    simp only [hIsL2, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hRest hOrd
    rcases hRest with ⟨_, hHStDvd, hCStDvd, _, hAxisOk⟩
    have hOrdEq : dst.axisOrder = .hcn := by
      cases ho : dst.axisOrder <;> rw [ho] at hOrd <;> first | rfl | cases hOrd
    simp only [Machine.NeViewDstPort.orderedAxes, hOrdEq, Machine.neViewAxisOrderOk,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAxisOk
    rcases hAxisOk with ⟨⟨hOkH, hOkC⟩, _⟩
    let rowW := alignUp (2 * w) 64
    have hRowWGe : 2 * w ≤ rowW := alignUp64_ge (2 * w)
    have hRowWDvd : rowW % 64 = 0 := alignUp64_dvd (2 * w)
    let row := if h == 1 then rowW else dst.hStride
    let plane := if c == 1 then h * row else dst.cStride
    have hRowGeW : rowW ≤ row := by
      dsimp only [row]; split
      · exact Nat.le_refl _
      · next hne => exact hOkH.resolve_left fun hle => hne (beq_iff_eq.mpr (Nat.le_antisymm hle hh0))
    have hRowDvd : row % 64 = 0 := by
      dsimp only [row]; split
      · exact hRowWDvd
      · exact hHStDvd
    have hSpanEq : (if h > 1 then h * dst.hStride else rowW) = h * row := by
      dsimp only [row]; by_cases hh1 : h = 1
      · simp [hh1]
      · simp [gt_one_of_pos_ne_one hh0 hh1, beq_false_of_ne hh1]
    have hPlaneGe : h * row ≤ plane := by
      dsimp only [plane]; split
      · exact Nat.le_refl _
      · next hne => rw [← hSpanEq]; exact hOkC.resolve_left fun hle => hne (beq_iff_eq.mpr (Nat.le_antisymm hle hc0))
    have hPlaneDvd : plane % 64 = 0 := by
      dsimp only [plane]; split
      · exact mul_mod_zero_of_right hRowDvd
      · exact hCStDvd
    have hr3Port : r3.port = { layout := .chw, base := dst.base, chanStride := plane, rowStride := row } := by
      simp [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2, row, plane, rowW]
    have hr3Tgt : r3.target = dst.target := by simp [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2]
    have hStr : memPortStridesOk r3.port c h w := by
      rw [hr3Port]; unfold memPortStridesOk
      exact ⟨hBaseMod, hRowDvd, hPlaneDvd, Nat.le_trans hRowWGe hRowGeW, hPlaneGe⟩
    have hExt : dst.extent 1 c h w = r3.port.extent c h w := by
      rw [hr3Port]
      simp only [Machine.NeViewDstPort.extent, hIsL2, Bool.false_eq_true, ↓reduceIte,
        MemPort.extent, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have hHmul : (h - 1) * dst.hStride = (h - 1) * row := by
        dsimp only [row]; split
        · next h1 => rw [beq_iff_eq.mp h1]; simp
        · rfl
      have hCmul : (c - 1) * dst.cStride = (c - 1) * plane := by
        dsimp only [plane]; split
        · next h1 => rw [beq_iff_eq.mp h1]; simp
        · rfl
      rw [hHmul, hCmul]
    have hRowPos : 0 < row :=
      Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hw0) (Nat.le_trans hRowWGe hRowGeW)
    have hDecodeMatch := fun j =>
      decode3Axes_two_axis_iff (rawS1 := dst.cStride) (s1 := plane) (rawS2 := dst.hStride) (s2 := row)
        (nSt := dst.nStride) (j := j) hc0 hh0 hRowPos hRowGeW hPlaneGe
        (fun hc1 => by dsimp only [plane]; simp [beq_false_of_ne (Nat.ne_of_gt hc1)])
        (fun hh1 => by dsimp only [row]; simp [beq_false_of_ne (Nat.ne_of_gt hh1)])
    refine ⟨hStr, hr3Tgt, hNotIn, hExt, ?_, ?_⟩
    · intro b
      unfold Machine.NeViewDstPort.coordOf MemPort.coordOf; rw [hr3Port]
      by_cases hb : b < dst.base
      · simp [hb]
      · simp only [hb, ↓reduceIte, Machine.NeViewDstPort.orderedAxes, hOrdEq,
          Machine.NeViewAxisOrder.unpack]
        generalize b - dst.base = j
        have ⟨hFwd, hBwd⟩ := hDecodeMatch j
        by_cases hR : (j / plane < c ∧ j % plane / row < h ∧
            j % plane % row % 2 = 0 ∧ j % plane % row / 2 < w)
        · have ⟨hd1, hd2, hd3, hd4⟩ :=
            hBwd ⟨hR.1, hR.2.1, Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hR.2.2.2) hRowWGe⟩
          have hd1z : (Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).1 = 0 := Nat.lt_one_iff.mp hd1
          simp only [hR, ↓reduceIte, Option.map_some, hd1z, hd2, hd3, hd4, Nat.zero_lt_one, and_self]
        · simp only [hR, ↓reduceIte, Option.map_none]
          split
          · rename_i hL; rcases hL with ⟨hL1, hL2, hL3, hL4, hL5⟩
            have hxb : (Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j).2.2.2 < rowW :=
              Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hL5) hRowWGe
            have ⟨_, _, e3, hc', hy', _⟩ := hFwd ⟨hL1, hL2, hL3, hxb⟩
            exact absurd ⟨hc', hy', e3 ▸ hL4, e3 ▸ hL5⟩ hR
          · rfl
    · intro b
      unfold Machine.NeViewDstPort.inWrittenRow MemPort.inWrittenRow; rw [hr3Port]
      by_cases hb : b < dst.base
      · simp [hb]
      · simp only [hb, hIsL2, Bool.false_eq_true, ↓reduceIte, Machine.NeViewDstPort.orderedAxes, hOrdEq]
        let j := b - dst.base
        have ⟨hFwd, hBwd⟩ := hDecodeMatch j
        let d := Machine.decode3Axes h dst.hStride c dst.cStride 1 dst.nStride j
        cases hR : decide (j / plane < c ∧ j % plane / row < h ∧ j % plane % row < rowW) with
        | true =>
          have hR' := of_decide_eq_true hR
          have hInB : b < dst.base + alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 := by
            have hjLt := div_mod_lt_bound2 hR'.1 hR'.2.1 hR'.2.2
            have hExtEq : alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 =
                rowW + ((h - 1) * row + (c - 1) * plane) := by
              rw [Nat.add_assoc (2 * w),
                alignUp_add_dvd _ _ 64 (add_mod_zero_of_both (mul_mod_zero_of_right hRowDvd) (mul_mod_zero_of_right hPlaneDvd))]
            have hjLt' : j < alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 := by
              rw [hExtEq]
              simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hjLt
            have hle := Nat.le_of_not_lt hb
            simpa only [j, Nat.add_sub_of_le hle] using Nat.add_lt_add_left hjLt' dst.base
          have hInB' : ¬(b ≥ dst.base +
              ({ layout := .chw, base := dst.base, chanStride := plane, rowStride := row : MemPort }).extent c h w) := by
            simpa [MemPort.extent] using Nat.not_le.mpr hInB
          have ⟨hd1, hd2, hd3, hd4⟩ := hBwd hR'
          simp [hInB', hd1, hd2, hd3, hd4, hR'.1, hR'.2.1, hR'.2.2, rowW, j]
        | false =>
          have hNotR := of_decide_eq_false hR
          have hLFalse : (decide (d.1 < 1) && decide (d.2.1 < c) &&
              decide (d.2.2.1 < h) && decide (d.2.2.2 < alignUp (2 * w) 64)) = false :=
            Bool.eq_false_iff.mpr fun hLf => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hLf
              have ⟨_, _, _, hc', hy', hx'⟩ := hFwd ⟨hLf.1.1.1, hLf.1.1.2, hLf.1.2, hLf.2⟩
              exact hNotR ⟨hc', hy', hx'⟩
          rw [hLFalse]; split
          · rfl
          · exact (Bool.eq_false_iff.mpr fun hRf => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hRf
              exact hNotR ⟨hRf.1.1, hRf.1.2, hRf.2⟩).symm

theorem writeNeViewBuf_eq_writeBuf {st : ProgState} {dst : Machine.NeViewDstPort}
    {c h w : Nat} {val : Nat → Nat → Nat → Option UInt16}
    (hTgt : (dst.toMemRegion3D c h w).target = dst.target)
    (hExt : dst.extent 1 c h w = (dst.toMemRegion3D c h w).port.extent c h w)
    (hCoord : ∀ b, dst.coordOf 1 c h w b =
      ((dst.toMemRegion3D c h w).port.coordOf c h w b).map fun p => (0, p.1, p.2.1, p.2.2))
    (hInRow : ∀ b, dst.inWrittenRow 1 c h w b =
      (dst.toMemRegion3D c h w).port.inWrittenRow c h w
        ((dst.toMemRegion3D c h w).port.extent c h w) b) :
    st.writeNeViewBuf dst 1 c h w (fun _ ch y x => val ch y x) =
    st.writeBuf (dst.toMemRegion3D c h w).target (dst.toMemRegion3D c h w).port c h w val := by
  have hBase : dst.base = (dst.toMemRegion3D c h w).port.base := by
    unfold Machine.NeViewDstPort.toMemRegion3D; split <;> rfl
  have hReg : ∀ buf,
      Machine.writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) (fun _ ch y x => val ch y x) =
      Machine.writeRegion buf (dst.toMemRegion3D c h w).port c h w
        ((dst.toMemRegion3D c h w).port.extent c h w) val := fun buf => by
    unfold Machine.writeNeViewDstRegion Machine.writeRegion
    rw [hBase, hExt]; congr 1; funext i
    rw [hCoord (2 * i.val), hInRow (2 * i.val)]
    cases (dst.toMemRegion3D c h w).port.coordOf c h w (2 * i.val) <;> rfl
  unfold ProgState.writeNeViewBuf ProgState.writeBuf; rw [hTgt]
  cases dst.target <;> simp only [hReg]

theorem decodeNeViewDstStage_none_of_l2 {target : Target} {ws : Array DecodedWrite}
    {dst : Machine.NeViewDstPort} {c w th : Nat} {ctrl : Machine.NeViewCtrl}
    {r? : Option L2Range}
    (hOk : Machine.decodeNeViewDstStage target ws dst c w th ctrl = .ok r?)
    (hL2 : dst.target = .l2) : r? = none := by
  unfold Machine.decodeNeViewDstStage at hOk; rw [hL2] at hOk; cases hOk; rfl

theorem validateDagNeViewCopy_sound_exact
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {dims : TensorDims} {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagNeViewCopy info out0 ws dims srcReg taskId = .ok (dstReg, stages)) :
    RegionValid dstReg dims ∧
    (dstReg.target ≠ .l2 →
      (dims.h = 1 → dstReg.port.rowStride = alignUp (2 * dims.w) 64) ∧
      (dims.c = 1 → dstReg.port.chanStride = dims.h * dstReg.port.rowStride)) ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dstReg dims st st' ∧
      TargetBufPreservedOutside dstReg dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagNeViewCopy at hVal
  obtain ⟨_, hKnown, hVal1⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨batchN, c, h, w⟩, hDims, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
  obtain ⟨_, hDimsEq, hVal3⟩ := except_bind_ok_dag hVal2
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal3
  obtain ⟨ctrl, hCtrl, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hNotT, hVal⟩ := except_bind_ok_dag hVal
  have hNotT : ctrl.transposeCW = false := by simpa using guardOk_ok_dag hNotT
  obtain ⟨_, hSrc2, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨src, hDecSrc, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrcEq, hVal⟩ := except_bind_ok_dag hVal; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst, hDecDst, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hOrd, hVal⟩ := except_bind_ok_dag hVal; have hOrd := guardOk_ok_dag hOrd
  obtain ⟨_, hOutMatch, hVal⟩ := except_bind_ok_dag hVal; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨srcStage?, hDecSrcSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨dstStage?, hDecDstSt, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal
  cases hPure
  have ⟨hSrcTgt, hSrcOff⟩ := decodeNeViewSrcPort_toMemRegion3D_props hDecSrc
  have ⟨hDstStr, hDstTgt, hNotIn, hDstExt, hDstCoord, hDstInRow⟩ :=
    decodeNeViewDstPort_toMemRegion3D_props hPos hDecDst hOrd
  have hDstV : RegionValid (dst.toMemRegion3D dims.c dims.h dims.w) dims :=
    ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  have hSingStr : (dst.toMemRegion3D dims.c dims.h dims.w).target ≠ .l2 →
      (dims.h = 1 → (dst.toMemRegion3D dims.c dims.h dims.w).port.rowStride = alignUp (2 * dims.w) 64) ∧
      (dims.c = 1 → (dst.toMemRegion3D dims.c dims.h dims.w).port.chanStride =
        dims.h * (dst.toMemRegion3D dims.c dims.h dims.w).port.rowStride) := fun hNotL2 => by
    have hIsL2F : dst.isL2 = false := by
      cases hl2 : dst.isL2 with
      | false => rfl
      | true => exact absurd (by simp [Machine.NeViewDstPort.toMemRegion3D, hl2]) hNotL2
    exact ⟨fun hh1 => by simp [Machine.NeViewDstPort.toMemRegion3D, hIsL2F, hh1],
      fun hc1 => by simp [Machine.NeViewDstPort.toMemRegion3D, hIsL2F, hc1]⟩
  rcases memRegionEquiv_regionMatches hSrcEq hSrcM with ⟨srcBuf, hReadSrc3, hSrcElem3⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := hSrcTgt.symm ▸ hReadSrc3
  have hSrcElem : ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
      srcBuf.getD (src.offset 0 ch.val r.val col.val / 2) none = some (t ch r col) := fun ch r col => by
    rw [hSrcOff ch.val ch.isLt r.val r.isLt col.val col.isLt]; exact hSrcElem3 ch r col
  have hAllRead :
      ((List.range 1).all fun ni => (List.range dims.c).all fun ch =>
        (List.range dims.h).all fun y => (List.range dims.w).all fun x =>
          (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro ni hni ch hch y hy x hx
    rw [Nat.lt_one_iff.mp hni, hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩]; rfl
  obtain ⟨st', hWb3, hOuts', hDstM, hOutPres, hTgtPres, hFrame⟩ :=
    writeBuf_step_exact hOuts hDstV (hDstTgt.symm ▸ hNotIn) hOutMatch
      (fun ch r col => neNorm (t ch r col))
      (fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm)
      (fun ch r col => by rw [hSrcElem ch r col]; rfl)
  have hWb : st.writeNeViewBuf dst 1 dims.c dims.h dims.w
      (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) = .ok st' := by
    have hReg0 : ∀ buf,
        Machine.writeNeViewDstRegion buf dst 1 dims.c dims.h dims.w (dst.extent 1 dims.c dims.h dims.w)
          (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
        Machine.writeNeViewDstRegion buf dst 1 dims.c dims.h dims.w (dst.extent 1 dims.c dims.h dims.w)
          (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := fun buf => by
      unfold Machine.writeNeViewDstRegion; congr 1; funext i
      rw [hDstCoord (2 * i.val)]
      cases (dst.toMemRegion3D dims.c dims.h dims.w).port.coordOf dims.c dims.h dims.w (2 * i.val) <;> rfl
    have hNi0 :
        st.writeNeViewBuf dst 1 dims.c dims.h dims.w
          (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
        st.writeNeViewBuf dst 1 dims.c dims.h dims.w
          (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := by
      unfold ProgState.writeNeViewBuf; cases dst.target <;> simp only [hReg0]
    rw [hNi0, writeNeViewBuf_eq_writeBuf hDstTgt hDstExt hDstCoord hDstInRow]; exact hWb3
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : (dst.toMemRegion3D dims.c dims.h dims.w).target = .l2 →
      ∀ r ∈ stages',
        r.disjoint
          (L2Range.mk (dst.toMemRegion3D dims.c dims.h dims.w).port.base
            ((dst.toMemRegion3D dims.c dims.h dims.w).port.base +
              (dst.toMemRegion3D dims.c dims.h dims.w).port.extent dims.c dims.h dims.w)) = true := by
    intro hL23 r hr
    have hL2 : dst.target = .l2 := hDstTgt ▸ hL23
    have hDstNone := decodeNeViewDstStage_none_of_l2 hDecDstSt hL2; subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hBase3 : (dst.toMemRegion3D dims.c dims.h dims.w).port.base = dst.base := by
        unfold Machine.NeViewDstPort.toMemRegion3D; split <;> rfl
      have hSplit :
          Machine.neViewL2Accesses src dst 1 dims.c dims.h dims.w dims.c dims.w (some r) none =
          ((match src.target with
            | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent 1 dims.c dims.h dims.w }, isWrite := false }]
            | _ => []) ++ [L2Access.mk r true]) ++
          [{ range := { lo := dst.base, hi := dst.base + dst.extent 1 dims.c dims.h dims.w }, isWrite := true }] := by
        simp [Machine.neViewL2Accesses, hL2, List.append_assoc]; rfl
      rw [hss, hSplit] at hL2Ok; rw [hBase3, ← hDstExt]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  have hTgtPres' : TargetBufPreservedOutside (dst.toMemRegion3D dims.c dims.h dims.w) dims st
      { st' with l2 := poisonRanges st'.l2 stages' } := fun buf buf' hRd hRd' hNotL2 b hbEv hCoord hRow =>
    hTgtPres buf buf' hRd (by
      cases ht : (dst.toMemRegion3D dims.c dims.h dims.w).target with
      | l2 => exact absurd ht hNotL2
      | inputSurf _ _ | outputSurf _ _ | scratch _ => simpa [ProgState.readBuf, ht] using hRd')
      hNotL2 b hbEv hCoord hRow
  refine ⟨hDstV, hSingStr, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, hTgtPres',
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  unfold Machine.stepNeView
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
  | none =>
    simp only [hKnown, hDims, hTh, hCtrl, hNotT, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
      hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, hWb, stages']
  | some s2 =>
    simp only [hKnown, hDims, hTh, hCtrl, hNotT, checkDisabledSrc2_elim hSrc2 s2 hs2,
      bne_self_eq_false, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc,
      hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      hWb, stages']

theorem validateDagNeViewCopy_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {dims : TensorDims} {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagNeViewCopy info out0 ws dims srcReg taskId = .ok (dstReg, stages)) :
    RegionValid dstReg dims ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dstReg dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  obtain ⟨hDstV, _, st', hStep, hOuts', hDstM, hOutPres, _, hFrame⟩ :=
    validateDagNeViewCopy_sound_exact hPos hOuts hSrcM hVal
  exact ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩

theorem validateDagViewCopy_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hNorm : TensorNormed dims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagViewCopy info out0 task dims srcReg taskId = .ok (dst, stages)) :
    RegionValid dst dims ∧
    ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims t ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagViewCopy at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
  have hFunEq : (fun ch r col => neNorm (t ch r col)) = t :=
    funext fun ch => funext fun r => funext fun col => hNorm ch r col
  by_cases hView : (classifyTask task == .neView) = true
  · simp only [hView, ↓reduceIte] at hVal
    have hCls : classifyTask task = .neView := taskKind_eq_of_beq hView
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hVal
    rw [hFunEq] at hDstM
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  · simp only [hView] at hVal
    obtain ⟨_, hClsRaw, hVal⟩ := except_bind_ok_dag hVal
    have hCls : classifyTask task = .neAct := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
    obtain ⟨_, hDwReg, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hDwDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hPgi, hVal⟩ := except_bind_ok_dag hVal; have hPgi := beq_iff_eq.mp (guardOk_ok_dag hPgi)
    obtain ⟨_, hNcReg, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hKindDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hWideDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hNcOk, hVal⟩ := except_bind_ok_dag hVal
    have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    obtain ⟨_, hNtReg, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hOcgDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hOcg, hVal⟩ := except_bind_ok_dag hVal; have hOcg := beq_iff_eq.mp (guardOk_ok_dag hOcg)
    obtain ⟨_, hOpReg, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hNoShDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hReluDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hLutDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hBits, hVal⟩ := except_bind_ok_dag hVal
    have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨⟨hNoSh, hLut0⟩, hRelu0⟩
    obtain ⟨_, hScReg, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hScDec, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hSc, hOne⟩ := except_bind_ok_dag hVal; have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
    rw [hFunEq] at hDstM
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
      hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
      hLutDec, hLut0, hRelu0, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
      Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
      show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep

theorem liveStateMatch_after_step
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {outId : ValueId} {outDims : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 outDims} {isNormed : Bool}
    (hInv : LiveStateMatch out0 vEnv loc st) (hFresh : lookupDagVal vEnv outId = none)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hDstV : RegionValid dst outDims)
    (hDstM : RegionMatches st' dst outDims outT)
    (hNorm : isNormed = true → TensorNormed outDims outT)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst outDims liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst outDims taskId loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ()) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, dst, outDims, isNormed) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) st' := by
  refine ⟨hOuts', ?_⟩
  intro v reg d normed hm
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨hDstV, outT, by simp [lookupDagVal], hDstM, hNorm⟩
  · have hmLoc := (List.mem_filter.mp hm').1
    have ⟨hRegV, t, htLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed hmLoc
    have hDisj := checkDisjointAll_elim hDisjAll v reg d normed hmLoc
    have hStDisj := checkStageDisjointAll_elim hStageAll v reg d normed hmLoc
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    exact ⟨hRegV, t, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup],
      hFrame reg d t hRegV hRegM hDisj hStDisj, hRegN⟩

theorem lookupDagVal_none_of_shape_none {sEnv : List (ValueId × TensorDims)}
    {vEnv : DagEnv} {v : ValueId}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hNone : lookupShape sEnv v = none) : lookupDagVal vEnv v = none := by
  have h := hDom v; rw [hNone] at h
  cases hl : lookupDagVal vEnv v with | none => rfl | some _ => simp [hl] at h


end Vane.Proofs
