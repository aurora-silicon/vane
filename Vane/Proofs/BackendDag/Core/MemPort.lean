module
public import Vane.Backend.ValidatePe
public import Vane.Spec.PeAneDesc

import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendPe
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import Vane.Proofs.MachinePortHelpers.Arith
import Vane.Proofs.MachinePortHelpers.Ports

public section

/-!
# BackendDag Core — `MemPort` Geometry & Bridges
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine

-- ============================================================================
-- 1. `MemPort` Geometry & `writeRegion` Frame / Read-After-Write Lemmas
-- ============================================================================

theorem alignUp64_ge (n : Nat) : n ≤ alignUp n 64 := alignUp_ge n 64
theorem alignUp64_dvd (n : Nat) : alignUp n 64 % 64 = 0 := alignUp_dvd_64 n
theorem alignUp64_le_of_le_dvd {a b : Nat} (hle : a ≤ b) (hdvd : b % 64 = 0) : alignUp a 64 ≤ b :=
  alignUp_le_of_le_dvd hle hdvd

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
@[expose] def memPortStridesOk (p : MemPort) (c h w : Nat) : Prop :=
  match p.layout with
  | .chw => p.base % 64 = 0 ∧ p.rowStride % 64 = 0 ∧ p.chanStride % 64 = 0 ∧ 2 * w ≤ p.rowStride ∧ h * p.rowStride ≤ p.chanStride
  | .hcw => p.base % 64 = 0 ∧ p.chanStride % 16 = 0 ∧ p.rowStride % 16 = 0 ∧ 2 * w ≤ p.chanStride ∧ c * p.chanStride ≤ p.rowStride

theorem memPort_offset_even {p : MemPort} {c h w : Nat} (hs : memPortStridesOk p c h w) (ch y x : Nat) :
    p.offset ch y x % 2 = 0 := port_offset_even hs ch y x
theorem memPort_base_ext_even {p : MemPort} {c h w : Nat} (hs : memPortStridesOk p c h w) :
    (p.base + p.extent c h w) % 2 = 0 := port_base_ext_even hs
theorem memPort_offset_bounds {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.base ≤ p.offset ch y x ∧ p.offset ch y x + 1 < p.base + p.extent c h w := port_offset_bounds hs hch hy hx
theorem div_mod_linear {a b s : Nat} (hb : b < s) : (a * s + b) / s = a ∧ (a * s + b) % s = b :=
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
    rcases div_mod_linear (a := ch) (Nat.lt_of_lt_of_le (mul_add_lt_mul hy h2xR) hchan) with ⟨hdC, hmC⟩
    rcases div_mod_linear (a := y) h2xR with ⟨hdR, hmR⟩
    rw [Nat.add_assoc (ch * p.chanStride), hdC, hmC, hdR, hmR]
    simp only [hch, hy, Nat.mul_mod_right, Nat.mul_div_cancel_left _ Nat.two_pos, hx, and_self, ↓reduceIte]
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have h2xC : 2 * x < p.chanStride := Nat.lt_of_lt_of_le h2xLt hchan
    rcases div_mod_linear (a := y) (Nat.lt_of_lt_of_le (mul_add_lt_mul hch h2xC) hrow) with ⟨hdR, hmR⟩
    rcases div_mod_linear (a := ch) h2xC with ⟨hdC, hmC⟩
    rw [Nat.add_comm (ch * p.chanStride), Nat.add_assoc (y * p.rowStride), hdR, hmR, hdC, hmC]
    simp only [hch, hy, Nat.mul_mod_right, Nat.mul_div_cancel_left _ Nat.two_pos, hx, and_self, ↓reduceIte]

theorem memPort_coordOf_disjoint {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) : p.coordOf c h w b = none :=
  port_coordOf_disjoint hs hc0 hh0 hw0 hDisj

theorem read_writeRegion_same (buf : Surface UInt16) {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD (p.offset ch y x / 2) none = val ch y x := by
  have hIdxLt : p.offset ch y x / 2 < max buf.size ((p.base + p.extent c h w) / 2) :=
    Nat.lt_of_lt_of_le (div2_lt_of_lt_even (memPort_base_ext_even hs)
      (Nat.lt_of_succ_lt (memPort_offset_bounds hs hch hy hx).2)) (Nat.le_max_right _ _)
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some,
    two_mul_div_two (memPort_offset_even hs ch y x), memPort_coordOf_offset hs hch hy hx]

theorem memPort_inWrittenRow_false_of_disjoint (p : MemPort) (c h w ext b : Nat)
    (hDisj : b < p.base ∨ p.base + ext ≤ b) : p.inWrittenRow c h w ext b = false :=
  port_inWrittenRow_false_of_disjoint p c h w ext b hDisj

theorem read_writeRegion_outside_cell (buf : Surface UInt16) {p : MemPort} {c h w ext b : Nat}
    (hbEv : b % 2 = 0) (hCoord : p.coordOf c h w b = none) (hRow : p.inWrittenRow c h w ext b = false)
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
    (hs : memPortStridesOk p c h w) (hDisj : hi ≤ p.base ∨ p.base + p.extent c h w ≤ lo)
    (ch : Fin c) (r : Fin h) (col : Fin w) :
    (poisonRange buf lo hi).getD (p.offset ch.val r.val col.val / 2) none =
      buf.getD (p.offset ch.val r.val col.val / 2) none := by
  rcases memPort_offset_bounds hs ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
  exact poisonRange_getD_outside buf (by
    rw [two_mul_div_two (memPort_offset_even hs ch.val r.val col.val)]
    exact hDisj.elim (fun h => Or.inl (Nat.le_trans h hbLo))
      (fun h => Or.inr (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h)))

theorem read_poisonRanges_disjoint :
    ∀ (stages : List L2Range) (buf : Surface UInt16) {p : MemPort} {c h w : Nat},
      memPortStridesOk p c h w →
      (∀ r ∈ stages, r.disjoint { lo := p.base, hi := p.base + p.extent c h w } = true) →
      ∀ (ch : Fin c) (r : Fin h) (col : Fin w),
        (poisonRanges buf stages).getD (p.offset ch.val r.val col.val / 2) none =
          buf.getD (p.offset ch.val r.val col.val / 2) none := by
  intro stages
  induction stages with
  | nil => intro _ _ _ _ _ _ _ _ _ _; rfl
  | cons stg rest ih =>
    intro buf p c h w hs hDisj ch r col; unfold poisonRanges
    rw [ih (poisonRange buf stg.lo stg.hi) hs (fun s hsM => hDisj s (List.mem_cons_of_mem _ hsM)) ch r col]
    have hd := hDisj stg (List.mem_cons_self ..); unfold L2Range.disjoint at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    exact read_poisonRange_disjoint buf hs hd ch r col

-- ============================================================================
-- 2. Bridges, `LiveStateMatch` Invariant, and `ProgState` Frame Lemmas
-- ============================================================================

theorem except_bind_ok_dag {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := ProofHelpers.except_bind_ok h
theorem guardOk_ok_dag {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := guardOk_ok h

theorem guardForbidOutputSurf_ok {α : Type} {forbid : Bool} {dst : MemRegion}
    {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if forbid = true then
            guardOk (match dst.target with | .outputSurf _ _ => false | _ => true) msg >>= k
          else k ()) = .ok r) :
    (forbid = true → ∀ a sp, dst.target ≠ .outputSurf a sp) ∧ k () = .ok r := by
  cases forbid with
  | false => exact ⟨(fun hc => by cases hc), h⟩
  | true =>
    obtain ⟨_, hNoOut, hRest⟩ := except_bind_ok_dag h; have hNoOut := guardOk_ok_dag hNoOut
    exact ⟨(fun _ a sp hEq => by rw [hEq] at hNoOut; cases hNoOut), hRest⟩

theorem requireSome_ok_dag {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := requireSome_ok h
theorem requireNone_ok_dag {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := requireNone_ok h
theorem allCoords_true_dag (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch < c, ∀ r < h, ∀ col < w, f ch r col = true) :
    Machine.allCoords c h w f = true := allCoords_eq_true c h w f hf
theorem taskKind_eq_of_beq {a b : TaskKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
theorem checkChainReg_sound_dag {ws : Array DecodedWrite} {addr : Nat}
    {expected : Option UInt16} {name : String} (h : checkChainReg ws addr expected name = .ok ()) :
    Machine.chainConst (α := F16Exact) ws addr name =
      .ok (expected.map fun c => PeScalar.const (f16ToF32Bits c)) := checkChainReg_sound h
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


end Vane.Proofs
