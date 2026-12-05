module

public import Vane.Backend.ValidateDag
import all Vane.Pe
import all Vane.Backend.ValidateDag
import Vane.Proofs.V2.BackendNeAct

public section

/-!
# Verified Translation Validation soundness for C2 multi-task PE + NE Act DAG compilation

Proves `Vane.Proofs.V2.backend_dag_sound : Vane.Spec.S_c2_dag` (and `Vane.Proofs.V2.s_c2_dag_unfolded`)
by composing:
1. `MemPort` geometry, `coordOf_offset`, `coordOf_disjoint`, and `writeRegion` read-after-write /
   frame lemmas for both `.chw` (surfaces & BAR 3 scratch) and `.hcw` (L2 SRAM).
2. Single-step invariant preservation `validateDagStep_sound` over `LiveStateMatch`, reusing
   `pwlLut_eval_eq_op` from `Vane.Proofs.V2.BackendNeAct`.
3. Structural list induction `validateDagSteps_sound` → `validateDagHwx_sound` →
   `compileAneProgram_dag_validated` → `backend_dag_sound`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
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

theorem alignUp64_ge (n : Nat) : n ≤ alignUp n 64 := by
  unfold alignUp; simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem alignUp64_dvd (n : Nat) : alignUp n 64 % 64 = 0 := by
  unfold alignUp; simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => exact beq_iff_eq.mp h
  · next h =>
    have hne : n % 64 ≠ 0 := by simpa using h
    have hlt : n % 64 < 64 := Nat.mod_lt _ (by omega)
    omega

theorem alignUp64_le_of_le_dvd {a b : Nat} (hle : a ≤ b) (hdvd : b % 64 = 0) :
    alignUp a 64 ≤ b := by
  unfold alignUp; simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · exact hle
  · rename_i hne
    have hne' : a % 64 ≠ 0 := by simpa using hne
    have hlt : a % 64 < 64 := Nat.mod_lt a (by omega)
    omega

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
@[expose] def memPortStridesOk (p : MemPort) (c h w : Nat) : Prop :=
  match p.layout with
  | .chw =>
    p.base % 64 = 0 ∧ p.rowStride % 64 = 0 ∧ p.chanStride % 64 = 0 ∧
    2 * w ≤ p.rowStride ∧ h * p.rowStride ≤ p.chanStride
  | .hcw =>
    p.base % 64 = 0 ∧ p.chanStride % 16 = 0 ∧ p.rowStride % 16 = 0 ∧
    2 * w ≤ p.chanStride ∧ c * p.chanStride ≤ p.rowStride

private theorem checkStrides_elim {p : MemPort} {c h w : Nat} {name : String}
    (hOk : p.checkStrides c h w name = .ok ()) : memPortStridesOk p c h w := by
  unfold MemPort.checkStrides at hOk; unfold memPortStridesOk
  cases hl : p.layout <;> simp only [hl] at hOk ⊢ <;>
  · split at hOk
    · cases hOk
    · rename_i hAlign
      split at hOk
      · cases hOk
      · rename_i hStride
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hAlign hStride
        exact ⟨by omega, by omega, by omega, hStride.1, hStride.2⟩

theorem memPort_offset_even {p : MemPort} {c h w : Nat}
    (hs : memPortStridesOk p c h w) (ch y x : Nat) : p.offset ch y x % 2 = 0 := by
  unfold MemPort.offset memPortStridesOk at *
  cases hl : p.layout <;> rw [hl] at hs
  · rcases hs with ⟨hb, hr, hc, _, _⟩
    have hc2 : p.chanStride % 2 = 0 := by omega
    have hr2 : p.rowStride % 2 = 0 := by omega
    have h1 : (ch * p.chanStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have h2 : (y * p.rowStride) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega
  · rcases hs with ⟨hb, hc, hr, _, _⟩
    have hc2 : p.chanStride % 2 = 0 := by omega
    have hr2 : p.rowStride % 2 = 0 := by omega
    have h1 : (ch * p.chanStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have h2 : (y * p.rowStride) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega

theorem memPort_base_ext_even {p : MemPort} {c h w : Nat}
    (hs : memPortStridesOk p c h w) : (p.base + p.extent c h w) % 2 = 0 := by
  have he : p.extent c h w % 64 = 0 := by unfold MemPort.extent; cases p.layout <;> exact alignUp64_dvd _
  have hb : p.base % 64 = 0 := by
    unfold memPortStridesOk at hs; cases hl : p.layout <;> rw [hl] at hs <;> exact hs.1
  omega

theorem memPort_offset_bounds {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.base ≤ p.offset ch y x ∧ p.offset ch y x + 1 < p.base + p.extent c h w := by
  unfold MemPort.offset MemPort.extent memPortStridesOk at *
  cases hl : p.layout <;> simp only [hl] at hs ⊢
  · rcases hs with ⟨_, _, _, hrow, hchan⟩
    have hge := alignUp64_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
    have h1 : ch * p.chanStride ≤ (c - 1) * p.chanStride := Nat.mul_le_mul_right _ (by omega)
    have h2 : y * p.rowStride ≤ (h - 1) * p.rowStride := Nat.mul_le_mul_right _ (by omega)
    omega
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have hge := alignUp64_ge (h * p.rowStride)
    have h1 : ch * p.chanStride + 2 * x + 1 < (ch + 1) * p.chanStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (ch + 1) * p.chanStride ≤ c * p.chanStride := Nat.mul_le_mul_right _ hch
    have h3 : y * p.rowStride + ch * p.chanStride + 2 * x + 1 < (y + 1) * p.rowStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (y + 1) * p.rowStride ≤ h * p.rowStride := Nat.mul_le_mul_right _ hy
    omega

theorem div_mod_linear {a b s : Nat} (hb : b < s) :
    (a * s + b) / s = a ∧ (a * s + b) % s = b := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have heq : a * s + b = b + s * a := by rw [Nat.mul_comm s a]; omega
  exact ⟨by rw [heq, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hb, Nat.zero_add],
         by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]⟩

theorem memPort_coordOf_offset {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.coordOf c h w (p.offset ch y x) = some (ch, y, x) := by
  unfold MemPort.coordOf MemPort.offset memPortStridesOk at *
  have hgeB : ¬(p.base + ch * p.chanStride + y * p.rowStride + 2 * x < p.base) := by omega
  have hsub : p.base + ch * p.chanStride + y * p.rowStride + 2 * x - p.base =
      ch * p.chanStride + y * p.rowStride + 2 * x := by omega
  simp only [hgeB, ↓reduceIte, hsub]
  cases hl : p.layout <;> simp only [hl] at hs ⊢
  · rcases hs with ⟨_, _, _, hrow, hchan⟩
    have hrcLt : y * p.rowStride + 2 * x < p.chanStride := by
      have h1 : y * p.rowStride + 2 * x < (y + 1) * p.rowStride := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hy) hchan)
    have ⟨hdC, hmC⟩ := div_mod_linear (a := ch) hrcLt
    have ⟨hdR, hmR⟩ := div_mod_linear (a := y) (show 2 * x < p.rowStride by omega)
    have hAssoc : ch * p.chanStride + y * p.rowStride + 2 * x =
        ch * p.chanStride + (y * p.rowStride + 2 * x) := by omega
    rw [hAssoc, hdC, hmC, hdR, hmR]
    simp only [hch, hy, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega, hx, and_self, ↓reduceIte]
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have hcxLt : ch * p.chanStride + 2 * x < p.rowStride := by
      have h1 : ch * p.chanStride + 2 * x < (ch + 1) * p.chanStride := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hch) hrow)
    have ⟨hdR, hmR⟩ := div_mod_linear (a := y) hcxLt
    have ⟨hdC, hmC⟩ := div_mod_linear (a := ch) (show 2 * x < p.chanStride by omega)
    have hAssoc : ch * p.chanStride + y * p.rowStride + 2 * x =
        y * p.rowStride + (ch * p.chanStride + 2 * x) := by omega
    rw [hAssoc, hdR, hmR, hdC, hmC]
    simp only [hch, hy, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega, hx, and_self, ↓reduceIte]

theorem memPort_coordOf_disjoint {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none := by
  unfold MemPort.coordOf
  rcases hDisj with hlt | hge
  · simp [hlt]
  · simp only [show ¬(b < p.base) by omega, ↓reduceIte]
    unfold MemPort.extent memPortStridesOk at *
    cases hl : p.layout <;> simp only [hl] at hs hge ⊢
    · rcases hs with ⟨_, _, _, hrow, hchan⟩
      have hgeExt := alignUp64_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
      split
      · rename_i hcond; rcases hcond with ⟨hch, hy, _, hx⟩
        have h1 := Nat.div_add_mod (b - p.base) p.chanStride
        have h2 := Nat.div_add_mod ((b - p.base) % p.chanStride) p.rowStride
        rw [Nat.mul_comm p.chanStride] at h1
        rw [Nat.mul_comm p.rowStride] at h2
        have h3 : (b - p.base) / p.chanStride * p.chanStride ≤ (c - 1) * p.chanStride :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : (b - p.base) % p.chanStride / p.rowStride * p.rowStride ≤ (h - 1) * p.rowStride :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · rfl
    · rcases hs with ⟨_, _, _, hchan, hrow⟩
      have hgeExt := alignUp64_ge (h * p.rowStride)
      have hrowPos : 0 < p.rowStride := Nat.lt_of_lt_of_le (Nat.mul_pos hc0 (by omega)) hrow
      split
      · rename_i hcond; rcases hcond with ⟨_, hy, _, _⟩
        have h1 := Nat.div_add_mod (b - p.base) p.rowStride
        rw [Nat.mul_comm p.rowStride] at h1
        have hmod : (b - p.base) % p.rowStride < p.rowStride := Nat.mod_lt _ hrowPos
        have h2 : ((b - p.base) / p.rowStride + 1) * p.rowStride ≤ h * p.rowStride :=
          Nat.mul_le_mul_right _ hy
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      · rfl

theorem read_writeRegion_same (buf : Surface UInt16) {p : MemPort} {c h w ch y x : Nat}
    (hs : memPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD (p.offset ch y x / 2) none = val ch y x := by
  have hev := memPort_offset_even hs ch y x
  have hbe := memPort_base_ext_even hs
  have ⟨_, hlt⟩ := memPort_offset_bounds hs hch hy hx
  have hIdxLt : p.offset ch y x / 2 < max buf.size ((p.base + p.extent c h w) / 2) := by omega
  have hMul : 2 * (p.offset ch y x / 2) = p.offset ch y x := by omega
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul,
    memPort_coordOf_offset hs hch hy hx]

theorem memPort_inWrittenRow_false_of_disjoint (p : MemPort) (c h w ext b : Nat)
    (hDisj : b < p.base ∨ p.base + ext ≤ b) :
    p.inWrittenRow c h w ext b = false := by
  unfold MemPort.inWrittenRow
  cases p.layout <;> simp only [Bool.or_eq_true, decide_eq_true_eq]
  · split
    · rfl
    · rename_i h; omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem read_writeRegion_outside_cell (buf : Surface UInt16) {p : MemPort} {c h w ext b : Nat}
    (hbEv : b % 2 = 0)
    (hCoord : p.coordOf c h w b = none)
    (hRow : p.inWrittenRow c h w ext b = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w ext val).getD (b / 2) none = buf.getD (b / 2) none := by
  have hMul : 2 * (b / 2) = b := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : b / 2 < max buf.size ((p.base + ext) / 2)
  · simp only [writeRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hMul,
      hCoord, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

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
  have hMul : 2 * (p.offset ch.val r.val col.val / 2) = p.offset ch.val r.val col.val := by omega
  have hNotIn : ¬(lo ≤ p.offset ch.val r.val col.val ∧ p.offset ch.val r.val col.val < hi) := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : p.offset ch.val r.val col.val / 2 < buf.size
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hMul,
      hNotIn, ↓reduceIte]
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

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
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

theorem guardOk_ok_dag {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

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

private theorem guardDims_ok_dag {c h w : Nat} {d : TensorDims} {msg : String}
    (hG : guardOk (c == d.c && h == d.h && w == d.w) msg = .ok ()) :
    c = d.c ∧ h = d.h ∧ w = d.w := by
  have hG := guardOk_ok_dag hG; simp only [Bool.and_eq_true, beq_iff_eq] at hG
  exact ⟨hG.1.1, hG.1.2, hG.2⟩

theorem requireSome_ok_dag {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

theorem requireNone_ok_dag {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := by
  unfold requireNone at h; cases o with | some _ => cases h | none => rfl

theorem allCoords_true_dag (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch < c, ∀ r < h, ∀ col < w, f ch r col = true) :
    Machine.allCoords c h w f = true := by
  unfold Machine.allCoords; simp only [List.all_eq_true, List.mem_range]
  intro ch hc r hr col hw; exact hf ch hc r hr col hw

private theorem binaryOp_ofWord_regValue_dag (op : PeBinOp) :
    Machine.BinaryOp.ofWord? op.regValue = some (peBinOpToMachine op) := by
  cases op <;> decide

theorem taskKind_eq_of_beq {a b : TaskKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem checkChainReg_sound_dag {ws : Array DecodedWrite} {addr : Nat}
    {expected : Option UInt16} {name : String}
    (h : checkChainReg ws addr expected name = .ok ()) :
    Machine.chainConst (α := F16Exact) ws addr name =
      .ok (expected.map fun c => PeScalar.const (f16ToF32Bits c)) := by
  unfold checkChainReg at h; unfold Machine.chainConst
  cases expected with
  | none =>
    cases hfind : ws.find? (·.byteAddr == addr) with
    | none => rfl
    | some _ => simp [hfind] at h
  | some c =>
    cases hfind : ws.find? (·.byteAddr == addr) with
    | none => simp [hfind] at h
    | some w =>
      simp only [hfind] at h ⊢
      cases hval : (w.value != f16ToF32Bits c) with
      | true => simp [hval] at h
      | false =>
        have hveq : w.value = f16ToF32Bits c := by simpa [bne_iff_ne] using hval
        simp only [hval, Bool.false_eq_true, ↓reduceIte] at h
        cases hwid : Machine.isWidenedF16 w.value with
        | false => simp [hwid] at h
        | true => simp [hveq, pure, Except.pure]

private theorem decodeDmaMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {lo hi rowA planeA : Nat} {dir : SurfaceDirection} {c h w : Nat} {label : String}
    {reg : MemRegion}
    (hOk : decodeDmaMemPort info ws lo hi rowA planeA dir c h w label = .ok reg) :
    memPortStridesOk reg.port c h w ∧ (dir = .output → ∀ a sp, reg.target ≠ .inputSurf a sp) := by
  unfold decodeDmaMemPort at hOk
  cases hLo : ws.find? (·.byteAddr == lo) <;> simp only [hLo] at hOk
  · cases hOk
  · cases hHi : ws.find? (·.byteAddr == hi) <;> simp only [hHi] at hOk
    · cases hOk
    · rename_i wLo wHi
      cases hSlot : wLo.barSlot <;> simp only [hSlot] at hOk
      · cases hOk
      · rename_i slot
        by_cases hSlotNe : (wHi.barSlot != some slot) = true
        · simp only [hSlotNe, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · simp only [hSlotNe, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hRw : ws.find? (·.byteAddr == rowA) with
          | none =>
            simp only [hRw] at hOk
            split at hOk
            · obtain ⟨row, _, hOk⟩ := except_bind_ok_dag hOk
              cases hPl : ws.find? (·.byteAddr == planeA) with
              | none =>
                simp only [hPl] at hOk
                split at hOk
                · obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
                  obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
                  obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
                  have hStrOk := checkStrides_elim hStr
                  cases bt with
                  | surface s =>
                    dsimp only at hOk
                    split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · split at hOk
                      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                      · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                        subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
                  | scratch sc =>
                    dsimp only at hOk
                    split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · split at hOk
                      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                      · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                        subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
                  | kernel _ => cases hOk
                  | configZero => cases hOk
                · cases hOk
              | some wp =>
                simp only [hPl] at hOk
                obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
                have hStrOk := checkStrides_elim hStr
                cases bt with
                | surface s =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
                | scratch sc =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
                | kernel _ => cases hOk
                | configZero => cases hOk
            · cases hOk
          | some wr =>
            simp only [hRw] at hOk
            obtain ⟨row, _, hOk⟩ := except_bind_ok_dag hOk
            cases hPl : ws.find? (·.byteAddr == planeA) with
            | none =>
              simp only [hPl] at hOk
              split at hOk
              · obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
                obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
                have hStrOk := checkStrides_elim hStr
                cases bt with
                | surface s =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
                | scratch sc =>
                  dsimp only at hOk
                  split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · split at hOk
                    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                    · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                      subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
                | kernel _ => cases hOk
                | configZero => cases hOk
              · cases hOk
            | some wp =>
              simp only [hPl] at hOk
              obtain ⟨plane, _, hOk⟩ := except_bind_ok_dag hOk
              obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
              obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
              have hStrOk := checkStrides_elim hStr
              cases bt with
              | surface s =>
                dsimp only at hOk
                split at hOk
                · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                · split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                    subst hOk; exact ⟨hStrOk, fun hdir a sp => by subst hdir; simp⟩
              | scratch sc =>
                dsimp only at hOk
                split at hOk
                · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                · split at hOk
                  · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
                  · simp only [pure, Except.pure, Except.ok.injEq] at hOk
                    subst hOk; exact ⟨hStrOk, fun _ _ _ => by simp⟩
              | kernel _ => cases hOk
              | configZero => cases hOk

theorem decodeResMemPort_props_dag {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {reg : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok reg) :
    memPortStridesOk reg.port c h w ∧ (∀ a sp, reg.target ≠ .inputSurf a sp) := by
  unfold decodeResMemPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨pVal, _, hOk⟩ := except_bind_ok_dag hOk
  by_cases hp : (pVal != 1) = true
  · simp only [hp, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
  · simp only [hp] at hOk
    by_cases hmL2 : (mode == portModeL2) = true
    · simp only [hmL2, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, hStr, hOk⟩ := except_bind_ok_dag hOk
      split at hOk
      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
      · simp only [pure, Except.pure, Except.ok.injEq] at hOk
        subst hOk; exact ⟨checkStrides_elim hStr, fun _ _ => by simp⟩
    · simp only [hmL2] at hOk
      by_cases hmDma : (mode == portModeDma) = true
      · simp only [hmDma, ↓reduceIte] at hOk
        obtain ⟨fmt, _, hOk⟩ := except_bind_ok_dag hOk
        split at hOk
        · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hOk; cases hE
        · have ⟨hs, hni⟩ := decodeDmaMemPort_props hOk
          exact ⟨hs, hni rfl⟩
      · simp only [hmDma] at hOk; cases hOk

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

private theorem u16_and_7c00_eq_imp_mod_ge {u : UInt16} (h : u &&& 0x7c00 = 0x7c00) :
    31744 ≤ u.toNat % 32768 := by
  have hassoc : (u &&& 0x7fff) &&& 0x7c00 = 0x7c00 := by
    rw [UInt16.and_assoc]
    change u &&& (0x7fff &&& 0x7c00) = 0x7c00
    exact h
  have hnat : ((u &&& 0x7fff) &&& 0x7c00).toNat = 31744 := by rw [hassoc]; rfl
  rw [UInt16.toNat_and] at hnat
  have hle : (u &&& 0x7fff).toNat &&& (0x7c00 : UInt16).toNat ≤ (u &&& 0x7fff).toNat :=
    Nat.and_le_left
  have hmod : (u &&& 0x7fff).toNat = u.toNat % 32768 := by
    rw [UInt16.toNat_and]
    have hm : (0x7fff : UInt16).toNat = 2 ^ 15 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem neNorm_eq_self_of_toNat {u : UInt16}
    (hne : u ≠ 0x8000) (hlt : u.toNat % 32768 < 31744) : neNorm u = u := by
  unfold neNorm
  have h1 : (u == 0x8000) = false := beq_eq_false_iff_ne.mpr hne
  have h2 : ((u &&& 0x7c00) == 0x7c00) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro heq
    have := u16_and_7c00_eq_imp_mod_ge heq
    omega
  simp [h1, h2]

theorem neNorm_neNorm (u : UInt16) : neNorm (neNorm u) = neNorm u := by
  unfold neNorm
  by_cases h1 : u == 0x8000
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (u &&& 0x7c00) == 0x7c00
    · simp only [h2, ↓reduceIte]
      have h2eq : u &&& 0x7c00 = 0x7c00 := beq_iff_eq.mp h2
      have hne : u &&& 0xfc00 ≠ 0x8000 := by
        intro heq
        have hc : (u &&& 0xfc00) &&& 0x7c00 = 0x8000 &&& 0x7c00 := congrArg (· &&& 0x7c00) heq
        rw [UInt16.and_assoc] at hc
        change u &&& 0x7c00 = 0x0000 at hc
        rw [h2eq] at hc; cases hc
      have hfc : (u &&& 0xfc00) &&& 0x7c00 = 0x7c00 := by
        rw [UInt16.and_assoc]; exact h2eq
      have hfc2 : (u &&& 0xfc00) &&& 0xfc00 = u &&& 0xfc00 := by
        rw [UInt16.and_assoc]; rfl
      simp [beq_eq_false_iff_ne.mpr hne, hfc, hfc2]
    · simp [h1, h2]

theorem neNorm_neRelu (u : UInt16) : neNorm (neRelu u) = neRelu u := by
  unfold neRelu; dsimp only
  split
  · rfl
  · exact neNorm_neNorm u

private theorem neNorm_and_7fff_neNorm (u : UInt16) :
    neNorm (neNorm u &&& 0x7fff) = neNorm u &&& 0x7fff := by
  have hN := neNorm_neNorm u
  let x := neNorm u
  have hne : x &&& 0x7fff ≠ 0x8000 := by
    intro heq
    have hnat : (x &&& 0x7fff).toNat = 32768 := by rw [heq]; rfl
    rw [UInt16.toNat_and] at hnat
    have hm : (0x7fff : UInt16).toNat = 2 ^ 15 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hnat
    have : x.toNat % 32768 < 32768 := Nat.mod_lt _ (by omega)
    omega
  unfold neNorm
  change (if (x &&& 0x7fff) == 0x8000 then 0x0000
    else if ((x &&& 0x7fff) &&& 0x7c00) == 0x7c00 then (x &&& 0x7fff) &&& 0xfc00
    else x &&& 0x7fff) = x &&& 0x7fff
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  by_cases hinf : (x &&& 0x7fff) &&& 0x7c00 == 0x7c00
  · simp only [hinf, ↓reduceIte]
    have hx7c : x &&& 0x7c00 = 0x7c00 := by
      have h := beq_iff_eq.mp hinf
      rw [UInt16.and_assoc] at h
      exact h
    have hxne : x ≠ 0x8000 := by
      intro heq; rw [heq] at hx7c; cases hx7c
    have hN' : neNorm x = x := hN
    unfold neNorm at hN'
    simp only [beq_eq_false_iff_ne.mpr hxne, Bool.false_eq_true, ↓reduceIte, hx7c, beq_self_eq_true] at hN'
    have hcomm : (x &&& 0x7fff) &&& 0xfc00 = (x &&& 0xfc00) &&& 0x7fff := by
      rw [UInt16.and_assoc, UInt16.and_comm 0x7fff 0xfc00, ← UInt16.and_assoc]
    rw [hcomm, hN']
  · simp [hinf]

private theorem neNorm_of_isFiniteNormF16 {h : UInt16} (hf : isFiniteNormF16 h = true) :
    neNorm h = h := by
  unfold isFiniteNormF16 at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  exact hf.2

theorem neNorm_neActOpDesc {op : NeActOpDesc} (hv : op.Valid) (u : UInt16) :
    neNorm (op.eval u) = op.eval u := by
  cases op with
  | copy => exact neNorm_neNorm u
  | relu => exact neNorm_neRelu u
  | relu6 =>
    dsimp only [NeActOpDesc.eval, f16Clamp]
    split
    · rfl
    · split
      · rfl
      · exact neNorm_neNorm u
  | clip lo hi =>
    rcases hv with ⟨hlo, hhi, _⟩
    dsimp only [NeActOpDesc.eval, f16Clamp]
    split
    · exact neNorm_of_isFiniteNormF16 hlo
    · split
      · exact neNorm_of_isFiniteNormF16 hhi
      · exact neNorm_neNorm u
  | abs => exact neNorm_and_7fff_neNorm u
  | sign =>
    dsimp only [NeActOpDesc.eval]
    split
    · rfl
    · split <;> rfl
  | threshold a =>
    dsimp only [NeActOpDesc.eval]
    split
    · exact neNorm_of_isFiniteNormF16 hv
    · exact neNorm_neNorm u
  | thresholdedRelu a =>
    dsimp only [NeActOpDesc.eval]
    split
    · rfl
    · exact neNorm_neNorm u
  | clampMax v =>
    dsimp only [NeActOpDesc.eval]
    split
    · exact neNorm_of_isFiniteNormF16 hv
    · exact neNorm_neNorm u
  | clampMin v =>
    dsimp only [NeActOpDesc.eval]
    split
    · exact neNorm_of_isFiniteNormF16 hv
    · exact neNorm_neNorm u
  | generalLut tbl preScale shift? => exact neNorm_lutTable_eval tbl preScale shift? u false

private theorem scaleRna_norm_bounds {m : Nat} (hm : m ≠ 0) :
    1024 ≤ scaleRna m (10 - (Nat.log2 m : Int)) ∧
    scaleRna m (10 - (Nat.log2 m : Int)) ≤ 2048 := by
  have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
  have hhi : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
  unfold scaleRna
  by_cases hge : (10 - (Nat.log2 m : Int)) ≥ 0
  · simp only [hge, ↓reduceIte]
    have hk : (10 - (Nat.log2 m : Int)).toNat = 10 - Nat.log2 m := by omega
    rw [hk]
    have h1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) = 1024 := by
      rw [← Nat.pow_add, show Nat.log2 m + (10 - Nat.log2 m) = 10 by omega]
    have h2 : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
      rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
    have hmul1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) ≤ m * 2 ^ (10 - Nat.log2 m) :=
      Nat.mul_le_mul_right _ hlo
    have hmul2 : m * 2 ^ (10 - Nat.log2 m) < 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
    omega
  · simp only [hge, ↓reduceIte]
    have hk : (-(10 - (Nat.log2 m : Int))).toNat = Nat.log2 m - 10 := by omega
    rw [hk]
    let s := Nat.log2 m - 10
    have hsPos : 0 < 2 ^ s := Nat.two_pow_pos s
    have h1 : 1024 * 2 ^ s = 2 ^ Nat.log2 m := by
      have : 1024 = 2 ^ 10 := by decide
      rw [this, ← Nat.pow_add, show 10 + s = Nat.log2 m by omega]
    have h2 : 2048 * 2 ^ s = 2 ^ (Nat.log2 m + 1) := by
      have : 2048 = 2 ^ 11 := by decide
      rw [this, ← Nat.pow_add, show 11 + s = Nat.log2 m + 1 by omega]
    have hdiv1 : 1024 ≤ (m + 2 ^ s / 2) / 2 ^ s := by
      rw [Nat.le_div_iff_mul_le hsPos]; omega
    have hhalf : 2 ^ s / 2 ≤ 2 ^ s := Nat.div_le_self _ _
    have hdiv2 : (m + 2 ^ s / 2) / 2 ^ s < 2049 := by
      rw [Nat.div_lt_iff_lt_mul hsPos]; omega
    exact ⟨hdiv1, Nat.le_of_lt_succ hdiv2⟩

private theorem nat_toUInt16_toNat (n : Nat) : n.toUInt16.toNat = n % 65536 :=
  UInt16.toNat_ofNat

private theorem nat_testBit_add_two_pow_mul {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add, show i + (k - i - 1 + 1) = k by omega]
    have hmul : 2 ^ k * b = (2 * (2 ^ (k - i - 1) * b)) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hmod : (a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b)) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [hmod]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, show k + (i - k) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ k) b,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem neNorm_round16 (v : F16Exact) : neNorm (F16Exact.round16 v) = F16Exact.round16 v := by
  unfold F16Exact.round16
  by_cases hz : v.mag == 0
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hmagNe : v.mag ≠ 0 := by simpa using hz
    have ⟨hn1Lo, hn1Hi⟩ := scaleRna_norm_bounds hmagNe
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
      · simp only [h16, ↓reduceIte]
        rcases hsignCase with hs | hs <;> simp [hs] <;> decide
      · simp only [h16, ↓reduceIte]
        by_cases hm14 : e ≥ -14
        · simp only [hm14, ↓reduceIte]
          let val : Nat := (e + 15).toNat * 1024 + (n - 1024)
          have hvalLo : 1024 ≤ val := by dsimp only [val]; omega
          have hvalHi : val < 31744 := by dsimp only [val]; omega
          have haddEq : sign + (e + 15).toNat * 1024 + (n - 1024) = sign + val := by
            dsimp only [val]; omega
          rw [haddEq]
          apply neNorm_eq_self_of_toNat
          · intro heq
            have hnat : (sign + val).toUInt16.toNat = 32768 := by rw [heq]; rfl
            rw [nat_toUInt16_toNat] at hnat
            rcases hsignCase with hs | hs <;> omega
          · rw [nat_toUInt16_toNat]
            rcases hsignCase with hs | hs <;> omega
        · simp only [hm14, ↓reduceIte]
          have hneg : ¬(e + 14 ≥ 0) := by omega
          have hn2Le : scaleRna n (e + 14) ≤ 1024 := by
            unfold scaleRna
            simp only [hneg, ↓reduceIte]
            let s := (-(e + 14)).toNat
            have hs1 : 1 ≤ s := by dsimp only [s]; omega
            have hpow : 2 ≤ 2 ^ s := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) hs1
              simpa using this
            have hsPos : 0 < 2 ^ s := by omega
            have hlt : n + 2 ^ s / 2 < 1025 * 2 ^ s := by omega
            have hdiv := (Nat.div_lt_iff_lt_mul hsPos).mpr hlt
            exact Nat.le_of_lt_succ hdiv
          by_cases hn2z : scaleRna n (e + 14) == 0
          · simp only [hn2z, ↓reduceIte]; rfl
          · simp only [hn2z, Bool.false_eq_true, ↓reduceIte]
            have hn2Pos : 1 ≤ scaleRna n (e + 14) := by
              have : scaleRna n (e + 14) ≠ 0 := by simpa using hn2z
              omega
            apply neNorm_eq_self_of_toNat
            · intro heq
              have hnat : (sign + scaleRna n (e + 14)).toUInt16.toNat = 32768 := by rw [heq]; rfl
              rw [nat_toUInt16_toNat] at hnat
              rcases hsignCase with hs | hs <;> omega
            · rw [nat_toUInt16_toNat]
              rcases hsignCase with hs | hs <;> omega
    by_cases h2048 : n1 == 2048
    · simp only [n1] at h2048 ⊢
      simp only [h2048, ↓reduceIte]
      exact hne 1024 (e0 + 1) (by omega) (by omega)
    · simp only [n1] at h2048 ⊢
      simp only [h2048, Bool.false_eq_true, ↓reduceIte]
      have hn1Lt : n1 < 2048 := by
        have : n1 ≠ 2048 := by simpa [n1] using h2048
        omega
      exact hne n1 e0 hn1Lo hn1Lt

theorem neNorm_q15ToFp16 (a : MacAcc) : neNorm (q15ToFp16 a) = q15ToFp16 a := by
  unfold q15ToFp16
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i _ _ _ hvalNe
          have hmNe : a.val.natAbs ≠ 0 := by
            intro hc; apply hvalNe; simp [Int.natAbs_eq_zero.mp hc]
          dsimp only
          let sign : UInt16 := if a.val < 0 then 0x8000 else 0x0000
          have hsignCase : sign = 0x0000 ∨ sign = 0x8000 := by
            by_cases hlt : a.val < 0 <;> simp [sign, hlt]
          by_cases hm4 : a.val.natAbs < 4
          · simp only [hm4, ↓reduceIte]
            have hmCases : a.val.natAbs = 1 ∨ a.val.natAbs = 2 ∨ a.val.natAbs = 3 := by omega
            change neNorm (sign ||| (a.val.natAbs * 256).toUInt16) = sign ||| (a.val.natAbs * 256).toUInt16
            rcases hsignCase with hs | hs <;> rcases hmCases with h | h | h <;> (rw [hs, h]; decide)
          · simp only [hm4, ↓reduceIte]
            have hmGe4 : 4 ≤ a.val.natAbs := by omega
            let m := a.val.natAbs
            let k := Nat.log2 m
            have hkGe2 : 2 ≤ k :=
              (Nat.le_log2 hmNe).mpr (show 2 ^ 2 ≤ m by dsimp only [m]; omega)
            have hlo : 2 ^ k ≤ m := Nat.log2_self_le hmNe
            have hhi : m < 2 ^ (k + 1) := (Nat.log2_lt hmNe).mp (Nat.lt_succ_self _)
            have hstep : ∀ (exp mant : Nat), 1 ≤ exp → 1024 ≤ mant → mant < 2048 →
                neNorm (if exp ≥ 31 then sign ||| 0x7c00
                  else sign ||| (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16) =
                (if exp ≥ 31 then sign ||| 0x7c00
                  else sign ||| (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16) := by
              intro exp mant hexpGe1 hmLo hmHi
              by_cases h31 : exp ≥ 31
              · simp only [h31, ↓reduceIte]
                rcases hsignCase with hs | hs <;> simp [hs] <;> decide
              · simp only [h31, ↓reduceIte]
                have hexpLt : exp < 31 := by omega
                have hbody : (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16 =
                    (exp * 1024 + (mant - 1024)).toUInt16 := by
                  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  change ((exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16).toNat =
                    (exp * 1024 + (mant - 1024)).toUInt16.toNat
                  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, nat_toUInt16_toNat, nat_toUInt16_toNat,
                    nat_toUInt16_toNat]
                  have he1 : exp % 65536 = exp := Nat.mod_eq_of_lt (by omega)
                  have he2 : (10 : UInt16).toNat % 16 = 10 := by decide
                  have he3 : exp <<< 10 = exp * 1024 := Nat.shiftLeft_eq exp 10
                  have he4 : (exp * 1024) % 65536 = exp * 1024 := Nat.mod_eq_of_lt (by omega)
                  have hm1 : (mant - 1024) % 65536 = mant - 1024 := Nat.mod_eq_of_lt (by omega)
                  have hm2 : (exp * 1024 + (mant - 1024)) % 65536 = exp * 1024 + (mant - 1024) :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [he1, he2, he3, he4, hm1, hm2]
                  apply Nat.eq_of_testBit_eq; intro i
                  rw [Nat.testBit_or]
                  have hadd : exp * 1024 + (mant - 1024) = (mant - 1024) + 2 ^ 10 * exp := by
                    rw [show (2 ^ 10 : Nat) = 1024 by decide, Nat.mul_comm 1024 exp, Nat.add_comm]
                  by_cases hi : i < 10
                  · have hmul : (exp * 1024).testBit i = false := by
                      rw [show exp * 1024 = exp <<< 10 from he3.symm, Nat.testBit_shiftLeft]
                      simp [show ¬(10 ≤ i) by omega]
                    rw [hmul, Bool.false_or, hadd, nat_testBit_add_two_pow_mul (by omega : mant - 1024 < 2 ^ 10)]
                    simp [hi]
                  · have hlow : (mant - 1024).testBit i = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show mant - 1024 < 2 ^ 10 by omega)
                        (Nat.pow_le_pow_right (by omega) (by omega)))
                    rw [hlow, Bool.or_false, hadd, nat_testBit_add_two_pow_mul (by omega : mant - 1024 < 2 ^ 10)]
                    simp only [hi, ↓reduceIte]
                    rw [show exp * 1024 = exp <<< 10 from he3.symm, Nat.testBit_shiftLeft]
                    simp [show 10 ≤ i by omega]
                rw [UInt16.or_assoc, hbody]
                let val := exp * 1024 + (mant - 1024)
                have hvalLo : 1024 ≤ val := by dsimp only [val]; omega
                have hvalHi : val < 31744 := by dsimp only [val]; omega
                have hSignOr : (sign ||| val.toUInt16).toNat = sign.toNat + val := by
                  rw [UInt16.toNat_or, nat_toUInt16_toNat, Nat.mod_eq_of_lt (by omega : val < 65536)]
                  rcases hsignCase with hs | hs
                  · simp [hs]
                  · rw [hs]
                    change (32768 ||| val) = 32768 + val
                    apply Nat.eq_of_testBit_eq; intro i
                    rw [Nat.testBit_or]
                    have hadd : 32768 + val = val + 2 ^ 15 * 1 := by omega
                    rw [hadd, nat_testBit_add_two_pow_mul (by omega : val < 2 ^ 15)]
                    by_cases hi : i < 15
                    · have h32 : (32768 : Nat).testBit i = false := by
                        rw [show (32768 : Nat) = 1 <<< 15 by decide, Nat.testBit_shiftLeft]
                        simp [show ¬(15 ≤ i) by omega]
                      simp [hi, h32]
                    · have hv0 : val.testBit i = false :=
                        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show val < 2 ^ 15 by omega)
                          (Nat.pow_le_pow_right (by omega) (by omega)))
                      simp only [hi, ↓reduceIte, hv0, Bool.or_false]
                      rw [show (32768 : Nat) = 1 <<< 15 by decide, Nat.testBit_shiftLeft]
                      simp [show 15 ≤ i by omega]
                apply neNorm_eq_self_of_toNat
                · intro heq
                  have hnat : (sign ||| val.toUInt16).toNat = 32768 := by rw [heq]; rfl
                  rw [hSignOr] at hnat
                  rcases hsignCase with hs | hs <;> simp [hs] at hnat <;> omega
                · rw [hSignOr]
                  rcases hsignCase with hs | hs <;> simp [hs] <;> omega
            by_cases hk10 : k ≤ 10
            · have hk10' : k ≤ 10 := hk10
              simp only [k, m] at hk10 ⊢
              simp only [hk10, ↓reduceIte]
              have hsh : m <<< (10 - k) = m * 2 ^ (10 - k) := Nat.shiftLeft_eq m (10 - k)
              have h1 : 2 ^ k * 2 ^ (10 - k) = 1024 := by
                rw [← Nat.pow_add, show k + (10 - k) = 10 by omega]
              have h2 : 2 ^ (k + 1) * 2 ^ (10 - k) = 2048 := by
                rw [← Nat.pow_add, show k + 1 + (10 - k) = 11 by omega]
              have hmLo : 1024 ≤ m <<< (10 - k) := by
                rw [hsh]; have := Nat.mul_le_mul_right (2 ^ (10 - k)) hlo; omega
              have hmHi : m <<< (10 - k) < 2048 := by
                rw [hsh]; have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (10 - k)); omega
              exact hstep (k - 1) (m <<< (10 - k)) (by omega) hmLo hmHi
            · have hk10' : ¬(k ≤ 10) := hk10
              simp only [k, m] at hk10 ⊢
              simp only [hk10, ↓reduceIte]
              let s := k - 10
              have hsGe1 : 1 ≤ s := by dsimp only [s]; omega
              have hsPos : 0 < 2 ^ s := Nat.two_pow_pos s
              have h1 : 1024 * 2 ^ s = 2 ^ k := by
                have : 1024 = 2 ^ 10 := by decide
                rw [this, ← Nat.pow_add, show 10 + s = k by dsimp only [s]; omega]
              have h2 : 2048 * 2 ^ s = 2 ^ (k + 1) := by
                have : 2048 = 2 ^ 11 := by decide
                rw [this, ← Nat.pow_add, show 11 + s = k + 1 by dsimp only [s]; omega]
              have hrEq : (m + 1 <<< (s - 1)) >>> s = (m + 2 ^ (s - 1)) / 2 ^ s := by
                rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
              have h2pow : 2 ^ (s - 1) < 2 ^ s :=
                Nat.pow_lt_pow_right (by omega) (by omega)
              have hrLo : 1024 ≤ (m + 1 <<< (s - 1)) >>> s := by
                rw [hrEq, Nat.le_div_iff_mul_le hsPos, h1]
                exact Nat.le_trans hlo (Nat.le_add_right m _)
              have hrHi : (m + 1 <<< (s - 1)) >>> s ≤ 2048 := by
                have : (m + 2 ^ (s - 1)) / 2 ^ s < 2049 := by
                  rw [Nat.div_lt_iff_lt_mul hsPos, show 2049 * 2 ^ s = 2048 * 2 ^ s + 2 ^ s by omega, h2]; omega
                rw [hrEq]; exact Nat.le_of_lt_succ this
              by_cases hr2048 : ((m + 1 <<< (s - 1)) >>> s) == 2048
              · simp only [s, k, m] at hr2048 ⊢
                simp only [hr2048, ↓reduceIte]
                exact hstep (k - 1 + 1) 1024 (by omega) (by omega) (by omega)
              · simp only [s, k, m] at hr2048 ⊢
                simp only [hr2048, Bool.false_eq_true, ↓reduceIte]
                have hrLt : (m + 1 <<< (s - 1)) >>> s < 2048 := by
                  have : (m + 1 <<< (s - 1)) >>> s ≠ 2048 := by simpa [s, k, m] using hr2048
                  omega
                exact hstep (k - 1) ((m + 1 <<< (s - 1)) >>> s) (by omega) hrLo hrLt

theorem neNorm_evalDagUnaryOp {op : DagNodeOp} (hv : op.Valid) (u : UInt16) :
    neNorm (evalDagUnaryOp op u) = evalDagUnaryOp op u := by
  cases op with
  | peAbs => exact neNorm_round16 _
  | peSquare => exact neNorm_round16 _
  | peChain _ _ _ => exact neNorm_round16 _
  | neAct actOp => exact neNorm_neActOpDesc hv u

theorem neNorm_peF16Binary (op : Machine.BinaryOp) (a b : UInt16) :
    neNorm (peF16Binary op a b) = peF16Binary op a b := by
  exact neNorm_round16 _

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
    dsimp only
    split
    · rfl
    · exact neNorm_round16 _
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
    split
    · rfl
    · exact neNorm_round16 _

theorem neNorm_nePoolScaleMul (f16Sum scaleBits : UInt16) :
    neNorm (nePoolScaleMul f16Sum scaleBits) = nePoolScaleMul f16Sum scaleBits := by
  unfold nePoolScaleMul
  split
  · split
    · rfl
    · have hsign : ∀ w : UInt16, (w &&& 0x8000) = 0x0000 ∨ (w &&& 0x8000) = 0x8000 := by
        intro w
        have hlt : (w &&& 0x8000).toNat = 0 ∨ (w &&& 0x8000).toNat = 32768 := by
          rw [UInt16.toNat_and]
          have hm : (0x8000 : UInt16).toNat = 2 ^ 15 := by decide
          rw [hm]
          by_cases hb : w.toNat.testBit 15 = true
          · right
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.testBit_two_pow]
            by_cases hk : 15 = k
            · subst hk; simp [hb]
            · simp [hk]
          · left
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hk : 15 = k
            · subst hk; simp [hb]
            · simp [hk]
        rcases hlt with h0 | h1
        · left; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
        · right; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
      rcases hsign (f16Sum ^^^ scaleBits) with hs | hs <;> rw [hs] <;> decide
  · exact neNorm_round16 _

theorem neNorm_evalNePoolPixel (hin win kh kw sy sx pt pl : Nat) (kind : NePoolKind)
    (readIn : Nat → Nat → Nat → UInt16) (ch oy ox : Nat) :
    neNorm (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox) =
    evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox := by
  unfold evalNePoolPixel
  cases kind with
  | max =>
    dsimp only
    have hInner : ∀ (iy : Nat) (ys : List Nat) (acc : Option UInt16),
        (∀ z, acc = some z → neNorm z = z) →
        ∀ z, (ys.foldl (fun accX kx =>
          let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
          if 0 ≤ ixInt ∧ ixInt < (win : Int) then
            let v := neNorm (readIn ch iy ixInt.toNat)
            match accX with
            | none => some v
            | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)
          else accX) acc) = some z → neNorm z = z := by
      intro iy ys
      induction ys with
      | nil => intro acc hA z hz; exact hA z hz
      | cons kx ks ihY =>
        intro acc hA z hz
        apply ihY _ _ z hz
        intro q hq
        dsimp only at hq
        split at hq
        · cases acc with
          | none => cases hq; exact neNorm_neNorm _
          | some cur =>
            cases hq
            split
            · exact neNorm_neNorm _
            · exact hA cur rfl
        · exact hA q hq
    have hFoldInv : ∀ (xs : List Nat) (init : Option UInt16),
        (∀ u, init = some u → neNorm u = u) →
        ∀ u, (xs.foldl (fun accY ky =>
          let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
          if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
            let iy := iyInt.toNat
            (List.range kw).foldl (fun accX kx =>
              let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
              if 0 ≤ ixInt ∧ ixInt < (win : Int) then
                let v := neNorm (readIn ch iy ixInt.toNat)
                match accX with
                | none => some v
                | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)
              else accX) accY
          else accY) init) = some u → neNorm u = u := by
      intro xs
      induction xs with
      | nil => intro init hInit u hu; exact hInit u hu
      | cons ky rest ih =>
        intro init hInit u hu
        apply ih _ _ u hu
        intro w hw
        dsimp only at hw
        split at hw
        · exact hInner _ (List.range kw) init hInit w hw
        · exact hInit w hw
    cases hb : (List.range kh).foldl _ none with
    | none => rfl
    | some u => exact hFoldInv (List.range kh) none (fun _ hc => by cases hc) u hb
  | avg scaleBits =>
    exact neNorm_nePoolScaleMul _ scaleBits

private theorem neNorm_evalPeRedPostOp (postOp : Nat) (acc : F16Exact) :
    neNorm (evalPeRedPostOp postOp acc) = evalPeRedPostOp postOp acc := by
  unfold evalPeRedPostOp
  match postOp with
  | 0 => exact neNorm_round16 acc
  | 1 =>
    cases peRedNorm11 acc with
    | none => exact (by decide : neNorm 0x7c00 = 0x7c00)
    | some t => exact neNorm_round16 _
  | 2 =>
    cases peRedNorm11 acc with
    | none => exact (by decide : neNorm 0x7c00 = 0x7c00)
    | some t =>
      rcases t with ⟨neg, f, e⟩
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact neNorm_round16 _
      · simp only [↓reduceIte]; exact (by decide : neNorm 0x0000 = 0x0000)
  | 3 =>
    cases peRedNorm11 acc with
    | none => exact (by decide : neNorm 0x0000 = 0x0000)
    | some t => exact neNorm_round16 _
  | _ + 4 => exact (by decide : neNorm 0x0000 = 0x0000)

theorem neNorm_evalPeReduceCell (sH sD w : Nat) (kind : PeReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) :
    neNorm (evalPeReduceCell sH sD w kind readIn) =
    evalPeReduceCell sH sD w kind readIn := by
  unfold evalPeReduceCell
  split
  · dsimp only
    split
    · rfl
    · exact neNorm_round16 _
  · exact neNorm_evalPeRedPostOp _ _

theorem neNorm_evalNeChannelReducePixel (cin : Nat) (kind : NeChannelReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) (oy ox : Nat) :
    neNorm (evalNeChannelReducePixel cin kind readIn oy ox) =
    evalNeChannelReducePixel cin kind readIn oy ox := by
  unfold evalNeChannelReducePixel
  cases kind with
  | max =>
    dsimp only
    have hFold : ∀ (xs : List Nat) (init : Option UInt16),
        (∀ u, init = some u → neNorm u = u) →
        ∀ u, (xs.foldl (fun acc ch =>
          let v := neNorm (readIn ch oy ox)
          match acc with
          | none => some v
          | some cur => some (if f16Ord v ≥ f16Ord cur then v else cur)) init) = some u →
          neNorm u = u := by
      intro xs
      induction xs with
      | nil => intro init hI u hu; exact hI u hu
      | cons ch rest ih =>
        intro init hI u hu
        apply ih _ _ u hu
        intro w hw; dsimp only at hw
        cases init with
        | none => cases hw; exact neNorm_neNorm _
        | some cur =>
          cases hw; split
          · exact neNorm_neNorm _
          · exact hI cur rfl
    cases hb : (List.range cin).foldl _ none with
    | none => rfl
    | some u => exact hFold (List.range cin) none (fun _ hc => by cases hc) u hb
  | min =>
    dsimp only
    have hFold : ∀ (xs : List Nat) (init : Option UInt16),
        (∀ u, init = some u → neNorm u = u) →
        ∀ u, (xs.foldl (fun acc ch =>
          let v := neNorm (readIn ch oy ox)
          match acc with
          | none => some v
          | some cur => some (if f16Ord v ≤ f16Ord cur then v else cur)) init) = some u →
          neNorm u = u := by
      intro xs
      induction xs with
      | nil => intro init hI u hu; exact hI u hu
      | cons ch rest ih =>
        intro init hI u hu
        apply ih _ _ u hu
        intro w hw; dsimp only at hw
        cases init with
        | none => cases hw; exact neNorm_neNorm _
        | some cur =>
          cases hw; split
          · exact neNorm_neNorm _
          · exact hI cur rfl
    cases hb : (List.range cin).foldl _ none with
    | none => rfl
    | some u => exact hFold (List.range cin) none (fun _ hc => by cases hc) u hb
  | sum scaleBits =>
    exact neNorm_nePoolScaleMul _ scaleBits

theorem memLayout_eq_of_beq {a b : MemLayout} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem memTarget_eq_of_beq {a b : MemTarget} (h : (a == b) = true) : a = b := by
  cases a with
  | inputSurf a1 s1 =>
    cases b with
    | inputSurf a2 s2 =>
      simp only [BEq.beq, instBEqMemTarget.beq, Bool.and_eq_true] at h
      rw [beq_iff_eq.mp (show (a1 == a2) = true from h.1), beq_iff_eq.mp (show (s1 == s2) = true from h.2)]
    | _ => cases h
  | outputSurf a1 s1 =>
    cases b with
    | outputSurf a2 s2 =>
      simp only [BEq.beq, instBEqMemTarget.beq, Bool.and_eq_true] at h
      rw [beq_iff_eq.mp (show (a1 == a2) = true from h.1), beq_iff_eq.mp (show (s1 == s2) = true from h.2)]
    | _ => cases h
  | l2 => cases b <;> first | rfl | cases h
  | scratch s1 =>
    cases b with
    | scratch s2 =>
      simp only [BEq.beq, instBEqMemTarget.beq] at h
      rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h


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
  have htB : (b.target == a.target) = true := by
    rw [ht]; cases b.target <;> simp [BEq.beq, instBEqMemTarget.beq]
  have hlB : (b.port.layout == a.port.layout) = true := by
    rw [hl]; cases b.port.layout <;> rfl
  unfold memRegionEquiv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨htB, hlB⟩, hb.symm⟩, hr.imp id Eq.symm⟩, hc.imp id Eq.symm⟩

theorem memRegionEquiv_offset {d : TensorDims} {a b : MemRegion}
    (h : memRegionEquiv d a b = true) {ch y x : Nat}
    (hch : ch < d.c) (hy : y < d.h) :
    a.port.offset ch y x = b.port.offset ch y x := by
  obtain ⟨_, _, hBase, hRow, hChan⟩ := memRegionEquiv_elim h
  unfold MemPort.offset
  have hC : ch * a.port.chanStride = ch * b.port.chanStride := by
    rcases hChan with hc1 | hce
    · have : ch = 0 := by omega
      simp [this]
    · rw [hce]
  have hR : y * a.port.rowStride = y * b.port.rowStride := by
    rcases hRow with hh1 | hre
    · have : y = 0 := by omega
      simp [this]
    · rw [hre]
  rw [hBase, hC, hR]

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
    · cases heq
      simp only [hL2] at h
      obtain ⟨_, h1, _⟩ := except_bind_ok_dag h
      exact checkStagesDisjointRange_elim h1
    · cases hrt : r.target <;> simp only [hrt] at h
      · exact ih h v reg dl normed hm' hL2
      · exact ih h v reg dl normed hm' hL2
      · obtain ⟨_, _, hrest⟩ := except_bind_ok_dag h; exact ih hrest v reg dl normed hm' hL2
      · exact ih h v reg dl normed hm' hL2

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

private theorem checkL2Pairwise_mem {a b : L2Access} {rest : List L2Access}
    (h : checkL2Pairwise a rest = .ok ()) (hm : b ∈ rest)
    (hw : a.isWrite = true ∨ b.isWrite = true) : a.range.disjoint b.range = true := by
  induction rest with
  | nil => cases hm
  | cons x xs ih =>
    unfold checkL2Pairwise at h
    split at h
    · obtain ⟨_, hE, _⟩ := except_bind_ok_dag h; cases hE
    · rename_i hok
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hwb : (a.isWrite || b.isWrite) = true := by cases hw <;> simp [*]
        cases hd : a.range.disjoint b.range
        · exfalso; apply hok; simp [hwb, hd]
        · rfl
      · exact ih h hm'

theorem checkIntraTaskL2_append {xs ys : List L2Access}
    (h : checkIntraTaskL2 (xs ++ ys) = .ok ()) {a b : L2Access}
    (ha : a ∈ xs) (hb : b ∈ ys) (hw : a.isWrite = true ∨ b.isWrite = true) :
    a.range.disjoint b.range = true := by
  induction xs with
  | nil => cases ha
  | cons x xs' ih =>
    simp only [List.cons_append, checkIntraTaskL2] at h
    obtain ⟨_, hp, hrest⟩ := except_bind_ok_dag h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact checkL2Pairwise_mem hp (List.mem_append_right _ hb) hw
    · exact ih hrest ha'

theorem decodeResStage_none_of_l2 {ws : Array DecodedWrite} {isNeAct : Bool}
    {dst : MemRegion} {c w th : Nat} {label : String} {r? : Option L2Range}
    (hDec : decodeResStage ws isNeAct dst c w th label = .ok r?) (hL2 : dst.target = .l2) :
    r? = none := by
  unfold decodeResStage at hDec; rw [hL2] at hDec
  simp only [pure, Except.pure, Except.ok.injEq] at hDec; exact hDec.symm


theorem list_foldl_congr {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: rest, init, h => by
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact list_foldl_congr fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)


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
      dst.port.base + dst.port.extent d.c d.h d.w ≤ live.port.offset ch.val r.val col.val := by omega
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
        rw [hy0] at hy1
        have hy1' : y0 = y1 := by simpa using hy1
        have hy2' : y' = y2 := by simpa [st'] using hy2
        rw [← hy1', ← hy2']
        exact read_writeRegion_outside_cell y0 hbEv hCoord hRow val⟩,
      (fun buf buf' hRd hRd' _ b hbEv hCoord hRow => by
        simp only [ProgState.readBuf, ht, hy0, beq_self_eq_true, Array.find?_singleton, ↓reduceIte,
          Except.ok.injEq] at hRd
        simp only [ProgState.readBuf, ht, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte,
          Except.ok.injEq] at hRd'
        subst hRd; subst hRd'
        exact read_writeRegion_outside_cell y0 hbEv hCoord hRow val), ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | outputSurf a2 sp2 =>
      simp only [ProgState.readBuf, hlt, hy0] at hRead
      by_cases ha : out0.sect.addr == a2
      · have haEq : a2 = out0.sect.addr := (beq_iff_eq.mp ha).symm; subst haEq
        simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [ht, hlt, targetsAlias, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨y', by simp [ProgState.readBuf, hlt, st'],
          writeRegion_preserves_disjoint y0 hDstV hLiveV hDisj hMatch val⟩
      · simp [ha] at hRead
  | l2 =>
    let l2' := writeRegion st.l2 dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with l2 := l2' }
    refine ⟨st', by unfold ProgState.writeBuf; simp [st', l2'], ⟨y0, hy0⟩,
      ⟨l2', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same st.l2 hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        have : y1 = y2 := by
          have hEq : #[(out0, y1)] = #[(out0, y2)] := hy1.symm.trans hy2
          simpa using hEq
        subst this; rfl⟩,
      (fun _ _ _ _ hNotL2 => absurd ht hNotL2), ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | l2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [ht, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨l2', by simp [ProgState.readBuf, hlt, st'],
        fun ch r col => writeRegion_preserves_disjoint st.l2 hDstV hLiveV hDisj hMatch val ch r col⟩
  | scratch sz =>
    let sc' := writeRegion st.scratch dst.port d.c d.h d.w (dst.port.extent d.c d.h d.w) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeBuf; simp [st', sc'], ⟨y0, hy0⟩,
      ⟨sc', by simp [ProgState.readBuf, ht, st'],
        fun ch r col => by rw [read_writeRegion_same st.scratch hDstV.2.2.2 ch.isLt r.isLt col.isLt val, hVal]⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        have : y1 = y2 := by
          have hEq : #[(out0, y1)] = #[(out0, y2)] := hy1.symm.trans hy2
          simpa using hEq
        subst this; rfl⟩,
      (fun buf buf' hRd hRd' _ b hbEv hCoord hRow => by
        simp only [ProgState.readBuf, ht, Except.ok.injEq] at hRd
        simp only [ProgState.readBuf, ht, st', Except.ok.injEq] at hRd'
        subst hRd; subst hRd'
        exact read_writeRegion_outside_cell st.scratch hbEv hCoord hRow val), ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | l2 =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hMatch⟩
    | scratch _ =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [ht, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨sc', by simp [ProgState.readBuf, hlt, st'],
        fun ch r col => writeRegion_preserves_disjoint st.scratch hDstV hLiveV hDisj hMatch val ch r col⟩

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
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hcd, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrc2, hVal⟩ := except_bind_ok_dag hVal
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨src, hDecSrc, hVal1⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hSrcEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst', hDecDst, hVal3⟩ := except_bind_ok_dag hVal2
  obtain ⟨_, hOutMatch, hVal4⟩ := except_bind_ok_dag hVal3
  have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨srcStage?, hDecSrcSt, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨dstStage?, hDecDstSt, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal7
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
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : oneSrcL2Accesses src dst d.c d.h d.w (some r) none =
          ((l2AccessOfRegion src d.c d.h d.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by
        simp [oneSrcL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent d.c d.h d.w)) true ∈
          (l2AccessOfRegion dst d.c d.h d.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepOneSrc
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTh, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok,
        hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTh, hv, bne_self_eq_false, hDecSrc, hDecDst, hSrcDstDisj,
        hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

private theorem bcast_read_region {reg : MemRegion} {d dout : TensorDims} {t : Tensor UInt16 d}
    (hb : BcastValid d dout) {buf : Surface UInt16}
    (hElem : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      buf.getD (reg.port.offset ch.val r.val col.val / 2) none = some (t ch r col))
    (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w) :
    buf.getD (reg.port.offset (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val)
      (Machine.bcastIdx d.w col.val) / 2) none = some (t.bget hb ch r col) := by
  have hcB : Machine.bcastIdx d.c ch.val < d.c := by
    unfold Machine.bcastIdx; split
    · exact hb.1
    · next hne => have : d.c = dout.c := hb.2.2.2.1.resolve_left (by simpa using hne); omega
  have hrB : Machine.bcastIdx d.h r.val < d.h := by
    unfold Machine.bcastIdx; split
    · exact hb.2.1
    · next hne => have : d.h = dout.h := hb.2.2.2.2.1.resolve_left (by simpa using hne); omega
  have hwB : Machine.bcastIdx d.w col.val < d.w := by
    unfold Machine.bcastIdx; split
    · exact hb.2.2.1
    · next hne => have : d.w = dout.w := hb.2.2.2.2.2.resolve_left (by simpa using hne); omega
  exact hElem ⟨_, hcB⟩ ⟨_, hrB⟩ ⟨_, hwB⟩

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
  obtain ⟨wOp, hOpFind, hVal⟩ := except_bind_ok_dag hVal; have hOpFind := requireSome_ok_dag hOpFind
  obtain ⟨_, hOpVal, hVal⟩ := except_bind_ok_dag hVal; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hcd, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨th, hTh, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨bcast, hBcastReg, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨⟨c1, h1, w1⟩, hSrc1Dims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨⟨c2, h2, w2⟩, hSrc2Dims, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
  obtain ⟨_, hc1, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hc1 with ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hc2, hVal⟩ := except_bind_ok_dag hVal; rcases guardDims_ok_dag hc2 with ⟨rfl, rfl, rfl⟩
  obtain ⟨src1, hDec1, hVal1⟩ := except_bind_ok_dag hVal
  obtain ⟨src2, hDec2, hVal2⟩ := except_bind_ok_dag hVal1
  obtain ⟨_, hEq1, hVal3⟩ := except_bind_ok_dag hVal2
  have hEq1 := guardOk_ok_dag hEq1
  obtain ⟨_, hEq2, hVal4⟩ := except_bind_ok_dag hVal3
  have hEq2 := guardOk_ok_dag hEq2
  obtain ⟨dst', hDecDst, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hOutMatch, hVal6⟩ := except_bind_ok_dag hVal5
  have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hDisj1, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨_, hDisj2, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨src1Stage?, hDecSt1, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨src2Stage?, hDecSt2, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨dstStage?, hDecDstSt, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal11
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst dout := ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  have hBufs : ∃ buf1 buf2,
      st.readBuf src1.target = .ok buf1 ∧
      st.readBuf src2.target = .ok buf2 ∧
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
      exact ⟨b1, b2, hr1, hr2, fun ch r col =>
        ⟨bcast_read_region hbx he1 ch r col, bcast_read_region hbz he2 ch r col⟩⟩
    · rcases memRegionEquiv_regionMatches hEq1 hzM with ⟨b1, hr1, he1⟩
      rcases memRegionEquiv_regionMatches hEq2 hxM with ⟨b2, hr2, he2⟩
      exact ⟨b1, b2, hr1, hr2, fun ch r col =>
        ⟨bcast_read_region hbz he1 ch r col, bcast_read_region hbx he2 ch r col⟩⟩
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
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil, List.mem_append] at hr
    have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent dout.c dout.h dout.w)) true ∈
        (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by
      simp [l2AccessOfRegion, hL2]
    let hw1 := if rev then dz else dx
    let hw2 := if rev then dx else dz
    let pre := (l2AccessOfRegion src1 hw1.c hw1.h hw1.w false).toList ++
      (src1Stage?.map fun x => L2Access.mk x true).toList ++
      (l2AccessOfRegion src2 hw2.c hw2.h hw2.w false).toList ++
      (src2Stage?.map fun x => L2Access.mk x true).toList
    have hSplit : twoSrcL2Accesses src1 hw1.c hw1.h hw1.w
        src2 hw2.c hw2.h hw2.w dst dout.c dout.h dout.w
        src1Stage? src2Stage? none =
        pre ++ (l2AccessOfRegion dst dout.c dout.h dout.w true).toList := by
      simp [twoSrcL2Accesses, pre, List.append_assoc]
    rw [hSplit] at hL2Ok
    have hPreMem : L2Access.mk r true ∈ pre := by
      rcases hr with hr1 | hr2
      · cases h1s : src1Stage? with
        | none => simp [h1s] at hr1
        | some s =>
          simp only [h1s, Option.toList_some, List.mem_singleton] at hr1; subst hr1
          simp [pre, h1s]
      · cases h2s : src2Stage? with
        | none => simp [h2s] at hr2
        | some s =>
          simp only [h2s, Option.toList_some, List.mem_singleton] at hr2; subst hr2
          simp [pre, h2s]
    exact checkIntraTaskL2_append hL2Ok hPreMem hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepTwoSrc
    simp only [hOpFind, hOpVal, binaryOp_ofWord_regValue_dag, hKnown, hDims, hTh, hBcastReg,
      hSrc1Dims, hSrc2Dims, hDec1, hDec2, hDecDst, hDisj1, hDisj2, hDecSt1, hDecSt2, hDecDstSt,
      hL2Ok, hRead1, hRead2, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj


theorem alignUp8_ge_dag (n : Nat) : n ≤ alignUp n 8 := by
  unfold alignUp; simp only [show (8 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem alignUp8_dvd_dag (n : Nat) : alignUp n 8 % 8 = 0 := by
  unfold alignUp; simp only [show (8 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => exact beq_iff_eq.mp h
  · next h =>
    have hne : n % 8 ≠ 0 := by simpa using h
    have hlt : n % 8 < 8 := Nat.mod_lt _ (by omega)
    omega

theorem decodeNeViewDmaStride_dvd_dag {ws : Array DecodedWrite} {dim addr sv : Nat}
    {nm dirLbl : String}
    (hOk : Machine.decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv) : sv % 64 = 0 := by
  unfold Machine.decodeNeViewDmaStride at hOk
  cases hF : ws.find? (·.byteAddr == addr) with
  | none =>
    simp only [hF] at hOk
    split at hOk
    · cases hOk
    · cases hOk; rfl
  | some wr =>
    simp only [hF] at hOk
    split at hOk
    · cases hOk
    · rename_i hMod
      split at hOk
      · cases hOk
      · cases hOk
        simpa [bne_iff_ne] using hMod

theorem ex_ite_err_dag {α : Type} {c : Bool} {e : String} {k : Except String α} {r : α}
    (h : (if c = true then Except.error e else k) = .ok r) : c = false ∧ k = .ok r := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

theorem ex_ite_bind_err_dag {α : Type} {c : Bool} {e : String}
    {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error e >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | true => simp [bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

theorem ex_ite_prop_bind_err_dag {α : Type} {p : Prop} [Decidable p] {e : String}
    {k : Unit → Except String α} {r : α}
    (h : (if p then (Except.error e >>= k) else k ()) = .ok r) :
    ¬p ∧ k () = .ok r := by
  by_cases hp : p
  · simp [hp, bind, Except.bind] at h
  · exact ⟨hp, by simpa [hp] using h⟩

theorem decodeNeViewSrcPort_toMemRegion3D_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {src : Machine.NeViewSrcPort}
    (hOk : Machine.decodeNeViewSrcPort info ws 1 c h w = .ok src) :
    src.target = (src.toMemRegion3D c h w).target ∧
    ∀ ch < c, ∀ y < h, ∀ x < w,
      src.offset 0 ch y x = (src.toMemRegion3D c h w).port.offset ch y x := by
  unfold Machine.decodeNeViewSrcPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    simp only [hModeL2, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
    cases hOk
    refine ⟨rfl, fun ch _ y _ x _ => ?_⟩
    simp [Machine.NeViewSrcPort.toMemRegion3D, Machine.NeViewSrcPort.offset, MemPort.offset]
  | false =>
    simp only [hModeL2, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hModeDma : (mode == portModeDma) with
    | false => simp only [hModeDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hModeDma, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hLo : ws.find? (·.byteAddr == regSrc1BaseLo) with
      | none => simp only [hLo] at hOk; cases hOk
      | some wLo =>
        simp only [hLo] at hOk
        cases hHi : ws.find? (·.byteAddr == regSrc1BaseHi) with
        | none => simp only [hHi] at hOk; cases hOk
        | some wHi =>
          simp only [hHi] at hOk
          cases hSl : wLo.barSlot with
          | none => simp only [hSl] at hOk; cases hOk
          | some slot =>
            simp only [hSl] at hOk
            have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
            have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
            have hIsL2 : src.isL2 = false := by
              cases bt with
              | surface _ =>
                simp only [unsupported] at hOk
                have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
                have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
                cases hOk; rfl
              | kernel _ => simp only [unsupported] at hOk; cases hOk
              | scratch _ =>
                have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
                have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
                cases hOk; rfl
              | configZero => cases hOk
            refine ⟨by simp [Machine.NeViewSrcPort.toMemRegion3D, hIsL2],
              fun ch hch y hy x _ => ?_⟩
            simp only [Machine.NeViewSrcPort.toMemRegion3D, hIsL2, Bool.false_eq_true,
              ↓reduceIte, Machine.NeViewSrcPort.offset, MemPort.offset, Nat.zero_mul,
              Nat.add_zero]
            have hcEq : ch * src.cStride =
                ch * (if c == 1 then h * (if h == 1 then alignUp (2 * w) 64 else src.hStride)
                  else src.cStride) := by
              by_cases hc1 : c == 1
              · have : c = 1 := beq_iff_eq.mp hc1
                have : ch = 0 := by omega
                simp [this]
              · simp [hc1]
            have hhEq : y * src.hStride =
                y * (if h == 1 then alignUp (2 * w) 64 else src.hStride) := by
              by_cases hh1 : h == 1
              · have : h = 1 := beq_iff_eq.mp hh1
                have : y = 0 := by omega
                simp [this]
              · simp [hh1]
            omega

private theorem neViewAxisOrder_of_find_hcn {rowW n nSt outC cSt h hSt : Nat}
    (hFind : Machine.neViewFindAxisOrder rowW n nSt outC cSt h hSt = some .hcn) :
    Machine.neViewAxisOrderOk rowW h hSt outC cSt n nSt = true := by
  unfold Machine.neViewFindAxisOrder at hFind
  split at hFind
  · assumption
  · split at hFind
    · cases hFind
    · split at hFind
      · cases hFind
      · split at hFind
        · cases hFind
        · split at hFind
          · cases hFind
          · split at hFind <;> cases hFind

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
  unfold Machine.decodeNeViewDstPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hOk
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    simp only [hModeL2, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨baseW, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hBaseModB, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨chsW, _, hOk⟩ := except_bind_ok_dag hOk
    obtain ⟨rowW, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hChsEqB, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨hRowEqB, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
    cases hOk
    have hBaseMod : baseW.toNat % 64 = 0 := bne_eq_false_iff_eq.mp hBaseModB
    have hChsEq : chsW.toNat = 2 * alignUp w 8 := bne_eq_false_iff_eq.mp hChsEqB
    have hRowEq : rowW.toNat = c * (2 * alignUp w 8) := bne_eq_false_iff_eq.mp hRowEqB
    have hw8ge := alignUp8_ge_dag w
    have hw8dvd := alignUp8_dvd_dag w
    have hStr : memPortStridesOk r3.port c h w := by
      simp only [r3, Machine.NeViewDstPort.toMemRegion3D, ↓reduceIte,
        memPortStridesOk, hChsEq, hRowEq]
      refine ⟨hBaseMod, by omega, ?_, by omega, Nat.le_refl _⟩
      have h16 : (2 * alignUp w 8) % 16 = 0 := by omega
      rw [Nat.mul_mod, h16]; simp
    have hExt :
        ({ target := .l2, base := baseW.toNat, nStride := 0,
           cStride := chsW.toNat, hStride := rowW.toNat, isL2 := true,
           axisOrder := .chn : Machine.NeViewDstPort }).extent 1 c h w =
        r3.port.extent c h w := by
      simp [r3, Machine.NeViewDstPort.toMemRegion3D, Machine.NeViewDstPort.extent,
        MemPort.extent]
    refine ⟨hStr, rfl, (fun _ _ hEq => by cases hEq), hExt, ?_, ?_⟩
    · intro b
      unfold Machine.NeViewDstPort.coordOf MemPort.coordOf
      simp only [r3, Machine.NeViewDstPort.toMemRegion3D, ↓reduceIte]
      by_cases hb : b < baseW.toNat
      · simp [hb]
      · simp only [hb, ↓reduceIte, Machine.NeViewDstPort.orderedAxes,
          Machine.decode3Axes, Machine.decodeAxis,
          show ¬(1 > 1) by omega, Machine.NeViewAxisOrder.unpack]
        generalize b - baseW.toNat = j
        have hChsPos : 0 < chsW.toNat := by omega
        have hRowPos : 0 < rowW.toNat := by
          rw [hRowEq, ← hChsEq]; exact Nat.mul_pos hc0 hChsPos
        by_cases hh1 : h > 1
        · simp only [hh1, ↓reduceIte]
          by_cases hc1 : c > 1
          · simp only [hc1, ↓reduceIte]
            split <;> split <;> first | rfl | omega
          · have hcEq1 : c = 1 := by omega
            simp only [hc1, ↓reduceIte]
            by_cases hlt : j % rowW.toNat < chsW.toNat
            · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
              split <;> split <;> first | rfl | omega
            · have hdiv : 1 ≤ j % rowW.toNat / chsW.toNat :=
                (Nat.le_div_iff_mul_le hChsPos).mpr (by omega)
              split <;> split <;> first | rfl | omega
        · have hhEq1 : h = 1 := by omega
          simp only [hh1, ↓reduceIte]
          by_cases hltR : j < rowW.toNat
          · rw [Nat.div_eq_of_lt hltR, Nat.mod_eq_of_lt hltR]
            by_cases hc1 : c > 1
            · simp only [hc1, ↓reduceIte]
              split <;> split <;> first | rfl | omega
            · have hcEq1 : c = 1 := by omega
              simp only [hc1, ↓reduceIte]
              have hltC : j < chsW.toNat := by
                rw [hRowEq, ← hChsEq, hcEq1, Nat.one_mul] at hltR; exact hltR
              rw [Nat.div_eq_of_lt hltC, Nat.mod_eq_of_lt hltC]
              split <;> split <;> first | rfl | omega
          · have hdivR : 1 ≤ j / rowW.toNat :=
              (Nat.le_div_iff_mul_le hRowPos).mpr (by omega)
            by_cases hc1 : c > 1
            · simp only [hc1, ↓reduceIte]
              have hdivC : c ≤ j / chsW.toNat :=
                (Nat.le_div_iff_mul_le hChsPos).mpr (by rw [hChsEq, ← hRowEq]; omega)
              split <;> split <;> first | rfl | omega
            · have hcEq1 : c = 1 := by omega
              simp only [hc1, ↓reduceIte]
              have hgeC : chsW.toNat ≤ j := by
                rw [hRowEq, ← hChsEq, hcEq1, Nat.one_mul] at hltR; omega
              split <;> split <;> first | rfl | omega
    · intro b
      unfold Machine.NeViewDstPort.inWrittenRow MemPort.inWrittenRow
      simp only [r3, Machine.NeViewDstPort.toMemRegion3D, ↓reduceIte]
      by_cases hb : b < baseW.toNat
      · simp [hb, show ¬(baseW.toNat ≤ b) by omega]
      · simp [hb, show baseW.toNat ≤ b by omega, Machine.NeViewDstPort.extent, MemPort.extent]; rfl
  | false =>
    simp only [hModeL2, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hModeDma : (mode == portModeDma) with
    | false => simp only [hModeDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hModeDma, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hLo : ws.find? (·.byteAddr == regResBaseLo) with
      | none => simp only [hLo] at hOk; cases hOk
      | some wLo =>
        simp only [hLo] at hOk
        cases hHi : ws.find? (·.byteAddr == regResBaseHi) with
        | none => simp only [hHi] at hOk; cases hOk
        | some wHi =>
          simp only [hHi] at hOk
          cases hSl : wLo.barSlot with
          | none => simp only [hSl] at hOk; cases hOk
          | some slot =>
            simp only [hSl] at hOk
            have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
            have ⟨hBaseModB, hOk⟩ := ex_ite_bind_err_dag hOk
            have hBaseMod : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 = 0 :=
              bne_eq_false_iff_eq.mp hBaseModB
            obtain ⟨hSt, hHSt, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨cSt, hCSt, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨nSt, _, hOk⟩ := except_bind_ok_dag hOk
            have hHStDvd := decodeNeViewDmaStride_dvd_dag hHSt
            have hCStDvd := decodeNeViewDmaStride_dvd_dag hCSt
            cases hFind : Machine.neViewFindAxisOrder (alignUp (2 * w) 64) 1 nSt c cSt h hSt with
            | none => simp only [hFind] at hOk; cases hOk
            | some ord =>
              simp only [hFind] at hOk
              obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
              have hFields :
                  dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
                  dst.hStride = hSt ∧ dst.cStride = cSt ∧ dst.isL2 = false ∧
                  dst.axisOrder = ord ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) := by
                cases bt with
                | surface _ =>
                  simp only [unsupported] at hOk
                  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
                  have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
                  have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
                  cases hOk
                  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩
                | kernel _ => simp only [unsupported] at hOk; cases hOk
                | scratch _ =>
                  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
                  have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
                  have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
                  cases hOk
                  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩
                | configZero => cases hOk
              rcases hFields with ⟨hBaseEq, hHEq, hCEq, hIsL2, hOrdEq, hNotIn⟩
              rw [hIsL2, hOrdEq] at hOrd
              simp only [Bool.false_or] at hOrd
              have hOrdHcn : ord = .hcn := by
                cases ord <;> first | rfl | exact absurd hOrd (by decide)
              subst hOrdHcn
              have hAxisOk := neViewAxisOrder_of_find_hcn hFind
              unfold Machine.neViewAxisOrderOk at hAxisOk
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAxisOk
              rcases hAxisOk with ⟨⟨hOkH, hOkC⟩, _⟩
              let rowW := alignUp (2 * w) 64
              have hRowWGe : 2 * w ≤ rowW := alignUp64_ge (2 * w)
              have hRowWDvd : rowW % 64 = 0 := alignUp64_dvd (2 * w)
              let row := if h == 1 then rowW else hSt
              let plane := if c == 1 then h * row else cSt
              have hRowGeW : rowW ≤ row := by
                dsimp only [row]; split
                · exact Nat.le_refl _
                · next hne =>
                  have : ¬(h ≤ 1) := by
                    intro hle; apply hne; exact beq_iff_eq.mpr (by omega)
                  exact hOkH.resolve_left this
              have hRowDvd : row % 64 = 0 := by
                dsimp only [row]; split
                · exact hRowWDvd
                · exact hHStDvd
              have hSpanEq : (if h > 1 then h * hSt else rowW) = h * row := by
                dsimp only [row]
                by_cases hh1 : h = 1
                · simp [hh1]
                · have hhGt : h > 1 := by omega
                  simp [hhGt, show (h == 1) = false from beq_false_of_ne hh1]
              have hPlaneGe : h * row ≤ plane := by
                dsimp only [plane]; split
                · exact Nat.le_refl _
                · next hne =>
                  have : ¬(c ≤ 1) := by
                    intro hle; apply hne; exact beq_iff_eq.mpr (by omega)
                  rw [← hSpanEq]; exact hOkC.resolve_left this
              have hPlaneDvd : plane % 64 = 0 := by
                dsimp only [plane]; split
                · rw [Nat.mul_mod, hRowDvd]; simp
                · exact hCStDvd
              have hr3Port : r3.port =
                  { layout := .chw, base := dst.base, chanStride := plane, rowStride := row } := by
                simp [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2, hHEq, hCEq, row, plane, rowW]
              have hr3Tgt : r3.target = dst.target := by
                simp [r3, Machine.NeViewDstPort.toMemRegion3D, hIsL2]
              have hStr : memPortStridesOk r3.port c h w := by
                rw [hr3Port]; unfold memPortStridesOk
                exact ⟨by rw [hBaseEq]; exact hBaseMod, hRowDvd, hPlaneDvd,
                  Nat.le_trans hRowWGe hRowGeW, hPlaneGe⟩
              have hExt : dst.extent 1 c h w = r3.port.extent c h w := by
                rw [hr3Port]
                simp only [Machine.NeViewDstPort.extent, hIsL2, Bool.false_eq_true,
                  ↓reduceIte, MemPort.extent, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
                  hHEq, hCEq]
                have hHmul : (h - 1) * hSt = (h - 1) * row := by
                  dsimp only [row]; split
                  · next h1 => rw [beq_iff_eq.mp h1]; simp
                  · rfl
                have hCmul : (c - 1) * cSt = (c - 1) * plane := by
                  dsimp only [plane]; split
                  · next h1 => rw [beq_iff_eq.mp h1]; simp
                  · rfl
                rw [hHmul, hCmul]
              have hRowPos : 0 < row := by omega
              have hPlanePos : 0 < plane := Nat.lt_of_lt_of_le (Nat.mul_pos hh0 hRowPos) hPlaneGe
              have hDecodeMatch : ∀ j,
                  let d := Machine.decode3Axes h hSt c cSt 1 dst.nStride j
                  let ch := j / plane
                  let y := j % plane / row
                  let xb' := j % plane % row
                  (d.1 < 1 ∧ d.2.1 < c ∧ d.2.2.1 < h ∧ d.2.2.2 < rowW →
                    d.2.1 = ch ∧ d.2.2.1 = y ∧ d.2.2.2 = xb' ∧
                    ch < c ∧ y < h ∧ xb' < rowW) ∧
                  (ch < c ∧ y < h ∧ xb' < rowW →
                    d.1 < 1 ∧ d.2.1 = ch ∧ d.2.2.1 = y ∧ d.2.2.2 = xb') := by
                intro j; dsimp only
                simp only [Machine.decode3Axes, Machine.decodeAxis, show ¬(1 > 1) by omega,
                  ↓reduceIte]
                by_cases hc1 : c > 1
                · have hPlEq : plane = cSt := by
                    dsimp only [plane]; simp [show (c == 1) = false from beq_false_of_ne (by omega)]
                  simp only [hc1, ↓reduceIte, ← hPlEq]
                  by_cases hh1 : h > 1
                  · have hRwEq : row = hSt := by
                      dsimp only [row]; simp [show (h == 1) = false from beq_false_of_ne (by omega)]
                    simp only [hh1, ↓reduceIte, ← hRwEq]
                    exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨trivial, trivial, trivial, h1, h2, h3⟩,
                      fun _ => ⟨by omega, trivial, trivial, trivial⟩⟩
                  · have hhEq1 : h = 1 := by omega
                    simp only [hh1, ↓reduceIte]
                    constructor
                    · rintro ⟨_, h1, _, h3⟩
                      have hlt : j % plane < row := Nat.lt_of_lt_of_le h3 hRowGeW
                      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
                      exact ⟨trivial, rfl, rfl, h1, hh0, h3⟩
                    · rintro ⟨h1, h2, h3⟩
                      have hdiv0 : j % plane / row = 0 := Nat.lt_one_iff.mp (hhEq1 ▸ h2)
                      have hlt : j % plane < row := by
                        have hdm := Nat.div_add_mod (j % plane) row
                        have hml := Nat.mod_lt (j % plane) hRowPos
                        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm; omega
                      rw [Nat.mod_eq_of_lt hlt] at h3 ⊢
                      exact ⟨by omega, trivial, hdiv0.symm, rfl⟩
                · have hcEq1 : c = 1 := by omega
                  simp only [hc1, ↓reduceIte]
                  by_cases hh1 : h > 1
                  · have hRwEq : row = hSt := by
                      dsimp only [row]; simp [show (h == 1) = false from beq_false_of_ne (by omega)]
                    simp only [hh1, ↓reduceIte, ← hRwEq]
                    constructor
                    · rintro ⟨_, _, h2, h3⟩
                      have hjLt : j < plane := by
                        have hdm := Nat.div_add_mod j row
                        rw [Nat.mul_comm] at hdm
                        have hlt1 : j / row * row + j % row < (j / row + 1) * row := by
                          rw [Nat.add_mul, Nat.one_mul]
                          have := Nat.mod_lt j hRowPos; omega
                        have hle2 : (j / row + 1) * row ≤ h * row :=
                          Nat.mul_le_mul_right _ h2
                        omega
                      rw [Nat.div_eq_of_lt hjLt, Nat.mod_eq_of_lt hjLt]
                      exact ⟨rfl, rfl, rfl, hc0, h2, h3⟩
                    · rintro ⟨h1, h2, h3⟩
                      have hdiv0 : j / plane = 0 := Nat.lt_one_iff.mp (hcEq1 ▸ h1)
                      have hjLt : j < plane := by
                        have hdm := Nat.div_add_mod j plane
                        have hml := Nat.mod_lt j hPlanePos
                        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm; omega
                      rw [Nat.mod_eq_of_lt hjLt] at h2 h3 ⊢
                      exact ⟨by omega, hdiv0.symm, rfl, rfl⟩
                  · have hhEq1 : h = 1 := by omega
                    simp only [hh1, ↓reduceIte]
                    constructor
                    · rintro ⟨_, _, _, h3⟩
                      have hjLtR : j < row := Nat.lt_of_lt_of_le h3 hRowGeW
                      have hjLtP : j < plane := by
                        have : row ≤ h * row := by rw [hhEq1, Nat.one_mul]; exact Nat.le_refl _
                        omega
                      rw [Nat.div_eq_of_lt hjLtP, Nat.mod_eq_of_lt hjLtP,
                        Nat.div_eq_of_lt hjLtR, Nat.mod_eq_of_lt hjLtR]
                      exact ⟨rfl, rfl, rfl, hc0, hh0, h3⟩
                    · rintro ⟨h1, h2, h3⟩
                      have hdivP : j / plane = 0 := Nat.lt_one_iff.mp (hcEq1 ▸ h1)
                      have hjLtP : j < plane := by
                        have hdm := Nat.div_add_mod j plane
                        have hml := Nat.mod_lt j hPlanePos
                        rw [hdivP, Nat.mul_zero, Nat.zero_add] at hdm; omega
                      rw [Nat.mod_eq_of_lt hjLtP] at h2 h3 ⊢
                      have hdivR : j / row = 0 := Nat.lt_one_iff.mp (hhEq1 ▸ h2)
                      have hjLtR : j < row := by
                        have hdm := Nat.div_add_mod j row
                        have hml := Nat.mod_lt j hRowPos
                        rw [hdivR, Nat.mul_zero, Nat.zero_add] at hdm; omega
                      rw [Nat.mod_eq_of_lt hjLtR] at h3 ⊢
                      exact ⟨by omega, hdivP.symm, hdivR.symm, rfl⟩
              refine ⟨hStr, hr3Tgt, hNotIn, hExt, ?_, ?_⟩
              · intro b
                unfold Machine.NeViewDstPort.coordOf MemPort.coordOf
                rw [hr3Port]
                by_cases hb : b < dst.base
                · simp [hb]
                · simp only [hb, ↓reduceIte, Machine.NeViewDstPort.orderedAxes, hOrdEq,
                    hHEq, hCEq, Machine.NeViewAxisOrder.unpack]
                  generalize b - dst.base = j
                  have ⟨hFwd, hBwd⟩ := hDecodeMatch j
                  by_cases hR : (j / plane < c ∧ j % plane / row < h ∧
                      j % plane % row % 2 = 0 ∧ j % plane % row / 2 < w)
                  · have hxbLt : j % plane % row < rowW := by omega
                    have ⟨hd1, hd2, hd3, hd4⟩ := hBwd ⟨hR.1, hR.2.1, hxbLt⟩
                    have hd1z : (Machine.decode3Axes h hSt c cSt 1 dst.nStride j).1 = 0 := by omega
                    simp only [hR, ↓reduceIte, Option.map_some, hd1z, hd2, hd3, hd4,
                      Nat.zero_lt_one, and_self]
                  · simp only [hR, ↓reduceIte, Option.map_none]
                    split
                    · rename_i hL
                      rcases hL with ⟨hL1, hL2, hL3, hL4, hL5⟩
                      have hxbLt : (Machine.decode3Axes h hSt c cSt 1 dst.nStride j).2.2.2 < rowW := by
                        change (Machine.decode3Axes h hSt c cSt 1 dst.nStride j).2.2.2 / 2 < w at hL5
                        omega
                      have ⟨_, _, e3, hc', hy', _⟩ := hFwd ⟨hL1, hL2, hL3, hxbLt⟩
                      exact absurd ⟨hc', hy', by rw [← e3]; exact hL4,
                        by rw [← e3]; exact hL5⟩ hR
                    · rfl
              · intro b
                unfold Machine.NeViewDstPort.inWrittenRow MemPort.inWrittenRow
                rw [hr3Port]
                by_cases hb : b < dst.base
                · simp [hb]
                · simp only [hb, hIsL2, Bool.false_eq_true, ↓reduceIte,
                    Machine.NeViewDstPort.orderedAxes, hOrdEq, hHEq, hCEq]
                  let j := b - dst.base
                  have ⟨hFwd, hBwd⟩ := hDecodeMatch j
                  let d := Machine.decode3Axes h hSt c cSt 1 dst.nStride j
                  have hRowBound : ∀ (hch : j / plane < c) (hy : j % plane / row < h)
                      (hxb : j % plane % row < rowW),
                      b < dst.base + alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 := by
                    intro hch hy hxb
                    have h1 := Nat.div_add_mod j plane
                    have h2 := Nat.div_add_mod (j % plane) row
                    rw [Nat.mul_comm plane] at h1
                    rw [Nat.mul_comm row] at h2
                    have h3 : j / plane * plane ≤ (c - 1) * plane :=
                      Nat.mul_le_mul_right _ (by omega)
                    have h4 : j % plane / row * row ≤ (h - 1) * row :=
                      Nat.mul_le_mul_right _ (by omega)
                    have hExtGe := alignUp64_ge (2 * w + (h - 1) * row + (c - 1) * plane)
                    have hExtDvd := alignUp64_dvd (2 * w + (h - 1) * row + (c - 1) * plane)
                    let remE := alignUp (2 * w + (h - 1) * row + (c - 1) * plane) 64 -
                      ((h - 1) * row + (c - 1) * plane)
                    have hRemDvd : remE % 64 = 0 := by
                      have hd1 : ((h - 1) * row) % 64 = 0 := by rw [Nat.mul_mod, hRowDvd]; simp
                      have hd2 : ((c - 1) * plane) % 64 = 0 := by rw [Nat.mul_mod, hPlaneDvd]; simp
                      omega
                    have hRowLeRem : rowW ≤ remE := alignUp64_le_of_le_dvd (by omega) hRemDvd
                    omega
                  cases hR : decide (j / plane < c ∧ j % plane / row < h ∧ j % plane % row < rowW) with
                  | true =>
                    have hR' := of_decide_eq_true hR
                    have hInB := hRowBound hR'.1 hR'.2.1 hR'.2.2
                    have hInB' : ¬(b ≥ dst.base +
                        ({ layout := .chw, base := dst.base, chanStride := plane, rowStride := row : MemPort }).extent c h w) := by
                      simpa [MemPort.extent] using Nat.not_le.mpr hInB
                    have ⟨hd1, hd2, hd3, hd4⟩ := hBwd hR'
                    simp [hInB', hd1, hd2, hd3, hd4, hR'.1, hR'.2.1, hR'.2.2, rowW, j]
                  | false =>
                    have hNotR : ¬(j / plane < c ∧ j % plane / row < h ∧ j % plane % row < rowW) :=
                      of_decide_eq_false hR
                    have hLFalse : (decide (d.1 < 1) && decide (d.2.1 < c) &&
                        decide (d.2.2.1 < h) && decide (d.2.2.2 < rowW)) = false := by
                      cases hLf : (decide (d.1 < 1) && decide (d.2.1 < c) &&
                          decide (d.2.2.1 < h) && decide (d.2.2.2 < rowW)) with
                      | false => rfl
                      | true =>
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hLf
                        have ⟨_, _, _, hc', hy', hx'⟩ := hFwd ⟨hLf.1.1.1, hLf.1.1.2, hLf.1.2, hLf.2⟩
                        exact absurd ⟨hc', hy', hx'⟩ hNotR
                    rw [show (decide (d.1 < 1) && decide (d.2.1 < c) &&
                        decide (d.2.2.1 < h) && decide (d.2.2.2 < alignUp (2 * w) 64)) = false from hLFalse]
                    split
                    · rfl
                    · cases hRf : (decide (j / plane < c) && decide (j % plane / row < h) &&
                          decide (j % plane % row < alignUp (2 * w) 64)) with
                      | false => rfl
                      | true =>
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hRf
                        exact absurd ⟨hRf.1.1, hRf.1.2, hRf.2⟩ hNotR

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
        ((dst.toMemRegion3D c h w).port.extent c h w) val := by
    intro buf
    unfold Machine.writeNeViewDstRegion Machine.writeRegion
    have hSz : max buf.size ((dst.base + dst.extent 1 c h w) / 2) =
        max buf.size (((dst.toMemRegion3D c h w).port.base +
          (dst.toMemRegion3D c h w).port.extent c h w) / 2) := by
      rw [hBase, hExt]
    rw [hSz]
    congr 1; funext i
    rw [hCoord (2 * i.val), hInRow (2 * i.val)]
    cases (dst.toMemRegion3D c h w).port.coordOf c h w (2 * i.val) <;> rfl
  unfold ProgState.writeNeViewBuf ProgState.writeBuf
  rw [hTgt]
  cases dst.target with
  | inputSurf _ _ => rfl
  | outputSurf _ _ => simp only [hReg]
  | l2 => simp only [hReg]
  | scratch _ => simp only [hReg]

theorem decodeNeViewDstStage_none_of_l2 {target : Target} {ws : Array DecodedWrite}
    {dst : Machine.NeViewDstPort} {c w th : Nat} {ctrl : Machine.NeViewCtrl}
    {r? : Option L2Range}
    (hOk : Machine.decodeNeViewDstStage target ws dst c w th ctrl = .ok r?)
    (hL2 : dst.target = .l2) : r? = none := by
  unfold Machine.decodeNeViewDstStage at hOk
  rw [hL2] at hOk
  cases hOk; rfl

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
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨th, hTh, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨ctrl, hCtrl, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hNotT, hVal6⟩ := except_bind_ok_dag hVal5
  have hNotT : ctrl.transposeCW = false := by
    have h1 := guardOk_ok_dag hNotT; simpa using h1
  obtain ⟨_, hSrc2, hVal7⟩ := except_bind_ok_dag hVal6
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨src, hDecSrc, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨_, hSrcEq, hVal9⟩ := except_bind_ok_dag hVal8; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst, hDecDst, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨_, hOrd, hVal11⟩ := except_bind_ok_dag hVal10; have hOrd := guardOk_ok_dag hOrd
  obtain ⟨_, hOutMatch, hVal12⟩ := except_bind_ok_dag hVal11; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨srcStage?, hDecSrcSt, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨dstStage?, hDecDstSt, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal15
  cases hPure
  have ⟨hSrcTgt, hSrcOff⟩ := decodeNeViewSrcPort_toMemRegion3D_props hDecSrc
  have ⟨hDstStr, hDstTgt, hNotIn, hDstExt, hDstCoord, hDstInRow⟩ :=
    decodeNeViewDstPort_toMemRegion3D_props hPos hDecDst hOrd
  have hDstV : RegionValid (dst.toMemRegion3D dims.c dims.h dims.w) dims :=
    ⟨hPos.1, hPos.2.1, hPos.2.2, hDstStr⟩
  have hSingStr : (dst.toMemRegion3D dims.c dims.h dims.w).target ≠ .l2 →
      (dims.h = 1 → (dst.toMemRegion3D dims.c dims.h dims.w).port.rowStride = alignUp (2 * dims.w) 64) ∧
      (dims.c = 1 → (dst.toMemRegion3D dims.c dims.h dims.w).port.chanStride =
        dims.h * (dst.toMemRegion3D dims.c dims.h dims.w).port.rowStride) := by
    intro hNotL2
    have hIsL2F : dst.isL2 = false := by
      cases hl2 : dst.isL2 with
      | false => rfl
      | true =>
        exfalso; apply hNotL2
        simp [Machine.NeViewDstPort.toMemRegion3D, hl2]
    constructor
    · intro hh1
      simp [Machine.NeViewDstPort.toMemRegion3D, hIsL2F, hh1]
    · intro hc1
      simp [Machine.NeViewDstPort.toMemRegion3D, hIsL2F, hc1]
  rcases memRegionEquiv_regionMatches hSrcEq hSrcM with ⟨srcBuf, hReadSrc3, hSrcElem3⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by rw [hSrcTgt]; exact hReadSrc3
  have hSrcElem : ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
      srcBuf.getD (src.offset 0 ch.val r.val col.val / 2) none = some (t ch r col) := by
    intro ch r col
    rw [hSrcOff ch.val ch.isLt r.val r.isLt col.val col.isLt]
    exact hSrcElem3 ch r col
  have hAllRead :
      ((List.range 1).all fun ni => (List.range dims.c).all fun ch =>
        (List.range dims.h).all fun y => (List.range dims.w).all fun x =>
          (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro ni hni ch hch y hy x hx
    have : ni = 0 := by omega
    subst this
    rw [hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩]; rfl
  have hNotIn3 : ∀ a sp, (dst.toMemRegion3D dims.c dims.h dims.w).target ≠ .inputSurf a sp := by
    rw [hDstTgt]; exact hNotIn
  obtain ⟨st', hWb3, hOuts', hDstM, hOutPres, hTgtPres, hFrame⟩ := writeBuf_step_exact hOuts hDstV hNotIn3 hOutMatch
    (fun ch r col => neNorm (t ch r col))
    (fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm)
    (fun ch r col => by rw [hSrcElem ch r col]; rfl)
  have hWb : st.writeNeViewBuf dst 1 dims.c dims.h dims.w
      (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) = .ok st' := by
    have hEq := writeNeViewBuf_eq_writeBuf (st := st)
      (val := fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm)
      hDstTgt hDstExt hDstCoord hDstInRow
    have hNi0 :
        st.writeNeViewBuf dst 1 dims.c dims.h dims.w
          (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
        st.writeNeViewBuf dst 1 dims.c dims.h dims.w
          (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := by
      have hReg0 : ∀ buf,
          Machine.writeNeViewDstRegion buf dst 1 dims.c dims.h dims.w (dst.extent 1 dims.c dims.h dims.w)
            (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
          Machine.writeNeViewDstRegion buf dst 1 dims.c dims.h dims.w (dst.extent 1 dims.c dims.h dims.w)
            (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := by
        intro buf; unfold Machine.writeNeViewDstRegion; congr 1; funext i
        rw [hDstCoord (2 * i.val)]
        cases (dst.toMemRegion3D dims.c dims.h dims.w).port.coordOf dims.c dims.h dims.w (2 * i.val) <;> rfl
      unfold ProgState.writeNeViewBuf
      cases dst.target with
      | inputSurf _ _ => rfl
      | outputSurf _ _ => simp only [hReg0]
      | l2 => simp only [hReg0]
      | scratch _ => simp only [hReg0]
    rw [hNi0, hEq]; exact hWb3
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : (dst.toMemRegion3D dims.c dims.h dims.w).target = .l2 →
      ∀ r ∈ stages',
        r.disjoint
          (L2Range.mk (dst.toMemRegion3D dims.c dims.h dims.w).port.base
            ((dst.toMemRegion3D dims.c dims.h dims.w).port.base +
              (dst.toMemRegion3D dims.c dims.h dims.w).port.extent dims.c dims.h dims.w)) = true := by
    intro hL23 r hr
    have hL2 : dst.target = .l2 := by rw [← hDstTgt]; exact hL23
    have hDstNone := decodeNeViewDstStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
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
      rw [hss, hSplit] at hL2Ok
      rw [hBase3, ← hDstExt]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  have hTgtPres' : TargetBufPreservedOutside (dst.toMemRegion3D dims.c dims.h dims.w) dims st
      { st' with l2 := poisonRanges st'.l2 stages' } := by
    intro buf buf' hRd hRd' hNotL2 b hbEv hCoord hRow
    have hRd'' : st'.readBuf (dst.toMemRegion3D dims.c dims.h dims.w).target = .ok buf' := by
      cases ht : (dst.toMemRegion3D dims.c dims.h dims.w).target with
      | l2 => exact absurd ht hNotL2
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        simpa [ProgState.readBuf, ht] using hRd'
    exact hTgtPres buf buf' hRd hRd'' hNotL2 b hbEv hCoord hRow
  refine ⟨hDstV, hSingStr, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, hTgtPres', ?_⟩
  · unfold Machine.stepNeView
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTh, hCtrl, hNotT, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTh, hCtrl, hNotT, hv, bne_self_eq_false, hDecSrc, hDecDst,
        hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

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


end Vane.Proofs.V2
