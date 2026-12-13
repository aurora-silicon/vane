module

public import Vane.Spec.MachineMicroOp
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-!
# MachineFootprint Common Infrastructure

Low-level `MemPort`, `writeRegion`, `poisonRange`, `allCoords`, `ProgState` lemmas,
decoder invariants, and `TaskOpWithinFootprint` shared across `MachineFootprint` submodules.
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
open Vane.Proofs.MachinePortHelpers

-- ============================================================================
-- 0. Private Pure-Nat Arithmetic & Monadic Helpers
-- ============================================================================

private theorem ite_true_eq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) : (if p then a else b) = a := by simp only [h, ↓reduceIte]
private theorem ite_false_eq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp only [h, ↓reduceIte]

private theorem mod_of_gt1_or_zero {d s m : Nat}
    (h1 : d > 1 → s % m = 0) (h0 : d ≤ 1 → s = 0) : s % m = 0 :=
  if hgt : d > 1 then h1 hgt else by rw [h0 (Nat.le_of_not_lt hgt), Nat.zero_mod]

private theorem add_mod2_zero {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) : (a + b) % 2 = 0 :=
  ProofHelpers.add_mod_zero_of_both ha hb

private theorem mul_mod2_zero {a b : Nat} (hb : b % 2 = 0) : (a * b) % 2 = 0 :=
  ProofHelpers.mul_mod_zero_of_right hb

private theorem lt_div2_of_two_mul_lt_even {i e : Nat} (he : e % 2 = 0) (hlt : 2 * i < e) :
    i < e / 2 :=
  Nat.mul_div_right i Nat.two_pos ▸ div2_lt_of_lt_even he hlt

private theorem disj_of_not_in_interval {lo hi x : Nat} (h : ¬(lo ≤ x ∧ x < hi)) :
    x < lo ∨ hi ≤ x :=
  if h1 : x < lo then Or.inl h1 else Or.inr (Nat.le_of_not_lt fun h2 => h ⟨Nat.le_of_not_lt h1, h2⟩)

private theorem ex_axis_stride_bound (minS m : Nat) {ext : Nat} {mReg : Except String UInt32}
    {e1 : UInt32 → String} {e2 : String} {found : Bool} {sv : Nat}
    (h : (if ext > 1 then
            (mReg >>= fun v => if (decide (v.toNat < minS) || v.toNat % m != 0) = true then Except.error (e1 v) else pure v.toNat)
          else if found = true then Except.error e2 else pure 0) = .ok sv) :
    (ext > 1 → minS ≤ sv ∧ sv % m = 0) ∧ (ext ≤ 1 → sv = 0) := by
  by_cases hgt : ext > 1
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨v, _, hv⟩ := ProofHelpers.except_bind_ok h
    cases hb : (decide (v.toNat < minS) || v.toNat % m != 0) <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv
    · cases hv
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hb
      exact ⟨fun _ => ⟨Nat.le_of_not_lt hb.1, hb.2⟩, fun hle => absurd hgt (Nat.not_lt.mpr hle)⟩
    · cases hv
  · simp only [hgt, ↓reduceIte] at h
    cases found
    · cases h; exact ⟨fun h => absurd h hgt, fun _ => rfl⟩
    · cases h

-- ============================================================================
-- 1. Low-Level `MemPort`, `writeRegion`, `poisonRange`, `allCoords`, `ProgState` Lemmas
-- ============================================================================

theorem ex_bind_mf {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  ProofHelpers.except_bind_ok h

theorem ex_ite_err {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r :=
  ProofHelpers.except_ite_throw_ok h

theorem ex_ite_prop_err {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (Except.error msg >>= k) else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r :=
  ProofHelpers.except_ite_prop_throw_ok h

theorem ex_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b :=
  ProofHelpers.except_map_ok h

theorem alignUp64_ge_mf (n : Nat) : n ≤ alignUp n 64 :=
  alignUp_ge n 64

theorem alignUp64_add_left {a b : Nat} (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 :=
  MachinePortHelpers.alignUp64_add_left ha

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
@[expose] def mfPortStridesOk (p : MemPort) (c h w : Nat) : Prop :=
  match p.layout with
  | .chw =>
    p.base % 64 = 0 ∧ p.rowStride % 64 = 0 ∧ p.chanStride % 64 = 0 ∧
    2 * w ≤ p.rowStride ∧ h * p.rowStride ≤ p.chanStride
  | .hcw =>
    p.base % 64 = 0 ∧ p.chanStride % 16 = 0 ∧ p.rowStride % 16 = 0 ∧
    2 * w ≤ p.chanStride ∧ c * p.chanStride ≤ p.rowStride

theorem mf_port_offset_even {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) (ch y x : Nat) : p.offset ch y x % 2 = 0 :=
  port_offset_even hs ch y x

theorem mf_port_base_ext_even {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) : (p.base + p.extent c h w) % 2 = 0 :=
  port_base_ext_even hs

theorem mf_port_offset_in_extent {p : MemPort} {c h w ch y x : Nat}
    (hs : mfPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.base ≤ p.offset ch y x ∧ p.offset ch y x + 1 < p.base + p.extent c h w :=
  port_offset_bounds hs hch hy hx

private theorem opt_ite_none {α : Type} {c : Prop} [Decidable c] {e : Option α} {v : α}
    (h : (if c then none else e) = some v) : ¬c ∧ e = some v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · exact ⟨hc, by simpa only [hc, ↓reduceIte] using h⟩

private theorem opt_ite_some {α : Type} {c : Prop} [Decidable c] {x v : α}
    (h : (if c then some x else none) = some v) : c ∧ x = v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h; exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; cases h

private theorem opt_ite_cases {α : Type} {c : Prop} [Decidable c] {t e : Option α} {v : α} {P : Prop}
    (h : (if c then t else e) = some v) (ht : c → t = some v → P) (he : ¬c → e = some v → P) : P := by
  by_cases hc : c
  · exact ht hc (by simpa only [hc, ↓reduceIte] using h)
  · exact he hc (by simpa only [hc, ↓reduceIte] using h)

private theorem mf_port_coordOf_bounds {p : MemPort} {c h w b ch y x : Nat}
    (hEq : p.coordOf c h w b = some (ch, y, x)) : ch < c ∧ y < h ∧ x < w := by
  unfold MemPort.coordOf at hEq
  have hEq := (opt_ite_none hEq).2
  cases hl : p.layout <;> rw [hl] at hEq <;> dsimp only at hEq <;>
  · obtain ⟨hc, hv⟩ := opt_ite_some hEq
    cases hv; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩

private def writeTargetBuf (st : ProgState) (target : MemTarget)
    (wr : Surface UInt16 → Surface UInt16) : Except String ProgState :=
  match target with
  | .inputSurf _ _ => .error "cannot write to an input surface"
  | .outputSurf addr _ =>
    if st.outputs.any (fun q => q.1.sect.addr == addr) then
      .ok { st with
        outputs := st.outputs.map fun q =>
          if q.1.sect.addr == addr then (q.1, wr q.2) else q }
    else
      .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok { st with l2 := wr st.l2 }
  | .scratch _ => .ok { st with scratch := wr st.scratch }

private theorem writeTargetBuf_congr (st : ProgState) (tgt : MemTarget)
    {wr1 wr2 : Surface UInt16 → Surface UInt16} (hEq : ∀ buf, wr1 buf = wr2 buf) :
    writeTargetBuf st tgt wr1 = writeTargetBuf st tgt wr2 :=
  congrArg (writeTargetBuf st tgt) (funext hEq)

private theorem writeTargetBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) (wr : Surface UInt16 → Surface UInt16) :
    writeTargetBuf { st with l2 := l2' } tgt wr =
      (writeTargetBuf st tgt wr).map (fun st' => { st' with l2 := l2' }) := by
  cases tgt with
  | inputSurf _ _ => rfl
  | outputSurf addr _ =>
    dsimp only [writeTargetBuf]
    cases st.outputs.any (fun q => q.1.sect.addr == addr) <;> rfl
  | l2 => exact absurd rfl hne
  | scratch _ => rfl

private theorem writeTargetBuf_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
    (hne : tgt ≠ .l2) {wr : Surface UInt16 → Surface UInt16}
    (hOk : writeTargetBuf st tgt wr = .ok st') : st'.l2 = st.l2 := by
  cases tgt with
  | inputSurf _ _ => cases hOk
  | outputSurf addr _ =>
    dsimp only [writeTargetBuf] at hOk
    cases hAny : st.outputs.any (fun q => q.1.sect.addr == addr) <;>
      rw [hAny] at hOk <;> cases hOk
    rfl
  | l2 => exact absurd rfl hne
  | scratch _ => cases hOk; rfl

theorem writeRegion_val_congr (buf : Surface UInt16) (p : MemPort) (c h w ext : Nat)
    {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ch < c, ∀ y < h, ∀ x < w, v1 ch y x = v2 ch y x) :
    writeRegion buf p c h w ext v1 = writeRegion buf p c h w ext v2 :=
  congrArg Array.ofFn <| funext fun i => by
    cases hc : p.coordOf c h w (2 * i.val) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨ch, y, x⟩
      obtain ⟨hch, hy, hx⟩ := mf_port_coordOf_bounds hc
      exact hEq ch hch y hy x hx

theorem writeRegion_getD_outside (buf : Surface UInt16) {p : MemPort} {c h w i : Nat}
    (hs : mfPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent c h w ≤ 2 * i)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD i none = buf.getD i none :=
  ofFn_getD_outside buf _ i _ fun _ => by
    have hs' : MachinePortHelpers.portStridesOk p c h w := hs
    simp only [port_coordOf_disjoint hs' hc0 hh0 hw0 hDisj,
      port_inWrittenRow_false_of_disjoint p c h w (p.extent c h w) (2 * i) hDisj,
      Bool.false_eq_true, ↓reduceIte]

theorem poisonRange_getD_outside (buf : Surface UInt16) {lo hi i : Nat}
    (hDisj : hi ≤ 2 * i ∨ 2 * i < lo) :
    (poisonRange buf lo hi).getD i none = buf.getD i none :=
  MachinePortHelpers.poisonRange_getD_outside buf hDisj

theorem poisonRanges_getD_outside :
    ∀ (rs : List L2Range) (buf : Surface UInt16) {i : Nat},
      (∀ r ∈ rs, r.hi ≤ 2 * i ∨ 2 * i < r.lo) →
      (poisonRanges buf rs).getD i none = buf.getD i none := by
  intro rs
  induction rs with
  | nil => intro _ _ _; rfl
  | cons r rs ih =>
    intro buf i hDisj
    unfold poisonRanges
    rw [ih (poisonRange buf r.lo r.hi) (fun r' hr' => hDisj r' (List.mem_cons_of_mem _ hr'))]
    exact poisonRange_getD_outside buf (hDisj r (List.mem_cons_self ..))

theorem poisonRanges_append (buf : Surface UInt16) (rs1 rs2 : List L2Range) :
    poisonRanges buf (rs1 ++ rs2) = poisonRanges (poisonRanges buf rs1) rs2 := by
  induction rs1 generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, poisonRanges]
    exact ih (poisonRange buf r.lo r.hi)

theorem poisonRange_size (buf : Surface UInt16) (lo hi : Nat) :
    (poisonRange buf lo hi).size = buf.size := by
  simp only [poisonRange, Array.size_ofFn]

private theorem ite_none_comm {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x : Option α) :
    (if p then none else if q then none else x) = (if q then none else if p then none else x) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceIte]

private theorem poisonRange_getElem (buf : Surface UInt16) (lo hi i : Nat)
    (hiB : i < buf.size) :
    (poisonRange buf lo hi)[i]'(poisonRange_size buf lo hi ▸ hiB) =
      if lo ≤ 2 * i ∧ 2 * i < hi then none else buf[i] := by
  simp only [poisonRange, Array.getElem_ofFn, Array.getD, hiB, ↓reduceDIte]; rfl

private theorem poisonRange_getD_inside (buf : Surface UInt16) {lo hi i : Nat}
    (hIn : lo ≤ 2 * i ∧ 2 * i < hi) : (poisonRange buf lo hi).getD i none = none := by
  by_cases hiB : i < buf.size
  · have hiP : i < (poisonRange buf lo hi).size := poisonRange_size buf lo hi ▸ hiB
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiP, Option.getD_some, poisonRange_getElem buf lo hi i hiB]
    simp only [hIn, and_self, ↓reduceIte]
  · simp only [Array.getD, poisonRange_size, hiB, ↓reduceDIte]

private theorem poisonRange_comm (buf : Surface UInt16) (lo1 hi1 lo2 hi2 : Nat) :
    poisonRange (poisonRange buf lo1 hi1) lo2 hi2 =
    poisonRange (poisonRange buf lo2 hi2) lo1 hi1 := by
  apply Array.ext
  · rw [poisonRange_size, poisonRange_size, poisonRange_size, poisonRange_size]
  · intro i hiL _
    have hlt : i < buf.size := by rw [poisonRange_size, poisonRange_size] at hiL; exact hiL
    rw [poisonRange_getElem _ lo2 hi2 i (poisonRange_size buf lo1 hi1 ▸ hlt),
        poisonRange_getElem buf lo1 hi1 i hlt,
        poisonRange_getElem _ lo1 hi1 i (poisonRange_size buf lo2 hi2 ▸ hlt),
        poisonRange_getElem buf lo2 hi2 i hlt]
    exact ite_none_comm _ _ _

private theorem poisonRange_poisonRanges_comm (buf : Surface UInt16) (lo hi : Nat) (rs : List L2Range) :
    poisonRange (poisonRanges buf rs) lo hi = poisonRanges (poisonRange buf lo hi) rs := by
  induction rs generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [ih (poisonRange buf r.lo r.hi), poisonRange_comm]

theorem poisonRanges_comm (buf : Surface UInt16) (rs1 rs2 : List L2Range) :
    poisonRanges (poisonRanges buf rs1) rs2 = poisonRanges (poisonRanges buf rs2) rs1 := by
  induction rs1 generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [ih (poisonRange buf r.lo r.hi), ← poisonRange_poisonRanges_comm]

private theorem ofFn_poisonRange_comm (buf : Surface UInt16) (ext2 lo hi : Nat)
    (body : Surface UInt16 → Nat → Option UInt16)
    (hPass : ∀ b i, lo ≤ 2 * i ∧ 2 * i < hi → body b i = b.getD i none)
    (hCongr : ∀ b1 b2 i, b1.getD i none = b2.getD i none → body b1 i = body b2 i) :
    poisonRange (Array.ofFn (n := max buf.size ext2) fun i => body buf i.val) lo hi =
    Array.ofFn (n := max (poisonRange buf lo hi).size ext2) fun i => body (poisonRange buf lo hi) i.val := by
  apply Array.ext
  · rw [poisonRange_size, Array.size_ofFn, Array.size_ofFn, poisonRange_size]
  · intro i hiL _
    have hltMax : i < max buf.size ext2 := by rw [poisonRange_size, Array.size_ofFn] at hiL; exact hiL
    rw [poisonRange_getElem _ lo hi i (Array.size_ofFn (n := max buf.size ext2).symm ▸ hltMax),
        Array.getElem_ofFn, Array.getElem_ofFn]
    by_cases hInP : lo ≤ 2 * i ∧ 2 * i < hi
    · rw [ite_true_eq hInP, hPass _ i hInP, poisonRange_getD_inside buf hInP]
    · rw [ite_false_eq hInP]
      exact hCongr buf (poisonRange buf lo hi) i
        (poisonRange_getD_outside buf (disj_of_not_in_interval hInP).symm).symm

private theorem ofFn_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16) (ext2 : Nat)
    (body : Surface UInt16 → Nat → Option UInt16)
    (hPass : ∀ r ∈ rs, ∀ b i, r.lo ≤ 2 * i ∧ 2 * i < r.hi → body b i = b.getD i none)
    (hCongr : ∀ b1 b2 i, b1.getD i none = b2.getD i none → body b1 i = body b2 i) :
    poisonRanges (Array.ofFn (n := max buf.size ext2) fun i => body buf i.val) rs =
    Array.ofFn (n := max (poisonRanges buf rs).size ext2) fun i => body (poisonRanges buf rs) i.val := by
  induction rs generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [ofFn_poisonRange_comm buf ext2 r.lo r.hi body (hPass r List.mem_cons_self) hCongr]
    exact ih (poisonRange buf r.lo r.hi) (fun r' hr' => hPass r' (List.mem_cons_of_mem _ hr'))

theorem writeRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent c h w ≤ r.lo)
    (val : Nat → Nat → Nat → Option UInt16) :
    poisonRanges (writeRegion buf p c h w (p.extent c h w) val) rs =
    writeRegion (poisonRanges buf rs) p c h w (p.extent c h w) val :=
  ofFn_poisonRanges_comm rs buf ((p.base + p.extent c h w) / 2)
    (fun b i => match p.coordOf c h w (2 * i) with
      | some (ch, y, x) => val ch y x
      | none => if p.inWrittenRow c h w (p.extent c h w) (2 * i) then none else b.getD i none)
    (fun r hr _ i hIn => by
      have hOut := out_of_interval_of_disj (hDisj r hr) hIn
      simp only [port_coordOf_disjoint hs hc0 hh0 hw0 hOut,
        port_inWrittenRow_false_of_disjoint p c h w (p.extent c h w) (2 * i) hOut,
        Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ hEq => by cases p.coordOf c h w _ <;> simp only [hEq])

private theorem writeRegion_getElem (buf : Surface UInt16) (p : MemPort) (c h w ext : Nat)
    (val : Nat → Nat → Nat → Option UInt16) (i : Nat)
    (hi : i < (writeRegion buf p c h w ext val).size) :
    (writeRegion buf p c h w ext val)[i] =
      match p.coordOf c h w (2 * i) with
      | some (ch, y, x) => val ch y x
      | none => if p.inWrittenRow c h w ext (2 * i) then none else buf.getD i none := by
  simp only [writeRegion, Array.getElem_ofFn]; rfl

private theorem writeRegion_getElem_of_out {buf : Surface UInt16}
    {p1 p2 : MemPort} {c1 h1 w1 c2 h2 w2 i : Nat}
    (hs1 : mfPortStridesOk p1 c1 h1 w1)
    (hs2 : mfPortStridesOk p2 c2 h2 w2) (hc2 : 0 < c2) (hh2 : 0 < h2) (hw2 : 0 < w2)
    (hIn1 : p1.base ≤ 2 * i ∧ 2 * i < p1.base + p1.extent c1 h1 w1)
    (hOut2 : 2 * i < p2.base ∨ p2.base + p2.extent c2 h2 w2 ≤ 2 * i)
    (v1 v2 : Nat → Nat → Nat → Option UInt16) :
    (match p2.coordOf c2 h2 w2 (2 * i) with
     | some (ch, y, x) => v2 ch y x
     | none => if p2.inWrittenRow c2 h2 w2 (p2.extent c2 h2 w2) (2 * i) then none
               else (writeRegion buf p1 c1 h1 w1 (p1.extent c1 h1 w1) v1).getD i none) =
    (match p1.coordOf c1 h1 w1 (2 * i) with
     | some (ch, y, x) => v1 ch y x
     | none => if p1.inWrittenRow c1 h1 w1 (p1.extent c1 h1 w1) (2 * i) then none
               else (writeRegion buf p2 c2 h2 w2 (p2.extent c2 h2 w2) v2).getD i none) := by
  have hlt1 : i < max buf.size ((p1.base + p1.extent c1 h1 w1) / 2) :=
    Nat.lt_of_lt_of_le (lt_div2_of_two_mul_lt_even (mf_port_base_ext_even hs1) hIn1.2) (Nat.le_max_right _ _)
  rw [port_coordOf_disjoint hs2 hc2 hh2 hw2 hOut2,
    port_inWrittenRow_false_of_disjoint p2 c2 h2 w2 (p2.extent c2 h2 w2) (2 * i) hOut2,
    writeRegion_getD_outside buf hs2 hc2 hh2 hw2 hOut2 v2]
  simp only [Bool.false_eq_true, ↓reduceIte, writeRegion, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, hlt1, ↓reduceDIte, Option.getD_some]; rfl

theorem writeRegion_writeRegion_comm (buf : Surface UInt16)
    {p1 p2 : MemPort} {c1 h1 w1 c2 h2 w2 : Nat}
    (hs1 : mfPortStridesOk p1 c1 h1 w1) (hc1 : 0 < c1) (hh1 : 0 < h1) (hw1 : 0 < w1)
    (hs2 : mfPortStridesOk p2 c2 h2 w2) (hc2 : 0 < c2) (hh2 : 0 < h2) (hw2 : 0 < w2)
    (hDisj : p1.base + p1.extent c1 h1 w1 ≤ p2.base ∨ p2.base + p2.extent c2 h2 w2 ≤ p1.base)
    (v1 v2 : Nat → Nat → Nat → Option UInt16) :
    writeRegion (writeRegion buf p1 c1 h1 w1 (p1.extent c1 h1 w1) v1) p2 c2 h2 w2 (p2.extent c2 h2 w2) v2 =
    writeRegion (writeRegion buf p2 c2 h2 w2 (p2.extent c2 h2 w2) v2) p1 c1 h1 w1 (p1.extent c1 h1 w1) v1 := by
  apply Array.ext
  · simp only [writeRegion, Array.size_ofFn, Nat.max_assoc, Nat.max_comm ((p1.base + p1.extent c1 h1 w1) / 2)]
  · intro i _ _
    rw [writeRegion_getElem, writeRegion_getElem]
    by_cases hIn1 : p1.base ≤ 2 * i ∧ 2 * i < p1.base + p1.extent c1 h1 w1
    · exact writeRegion_getElem_of_out hs1 hs2 hc2 hh2 hw2 hIn1 (out_of_interval_of_disj hDisj hIn1) v1 v2
    · by_cases hIn2 : p2.base ≤ 2 * i ∧ 2 * i < p2.base + p2.extent c2 h2 w2
      · exact (writeRegion_getElem_of_out hs2 hs1 hc1 hh1 hw1 hIn2 (out_of_interval_of_disj hDisj.symm hIn2) v2 v1).symm
      · have hOut1 := disj_of_not_in_interval hIn1
        have hOut2 := disj_of_not_in_interval hIn2
        simp only [port_coordOf_disjoint hs1 hc1 hh1 hw1 hOut1,
          port_coordOf_disjoint hs2 hc2 hh2 hw2 hOut2,
          port_inWrittenRow_false_of_disjoint p1 c1 h1 w1 (p1.extent c1 h1 w1) (2 * i) hOut1,
          port_inWrittenRow_false_of_disjoint p2 c2 h2 w2 (p2.extent c2 h2 w2) (2 * i) hOut2,
          Bool.false_eq_true, ↓reduceIte,
          writeRegion_getD_outside buf hs1 hc1 hh1 hw1 hOut1 v1,
          writeRegion_getD_outside buf hs2 hc2 hh2 hw2 hOut2 v2]

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_all_and {α : Type} (l : List α) (p q : α → Bool) :
    l.all (fun x => p x && q x) = (l.all p && l.all q) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, ih]
    cases p a <;> cases q a <;> cases t.all p <;> cases t.all q <;> rfl

theorem allCoords_congr (c h w : Nat) {f1 f2 : Nat → Nat → Nat → Bool}
    (heq : ∀ ch < c, ∀ y < h, ∀ x < w, f1 ch y x = f2 ch y x) :
    allCoords c h w f1 = allCoords c h w f2 := by
  unfold allCoords
  apply list_all_congr; intro ch hch; rw [List.mem_range] at hch
  apply list_all_congr; intro y hy; rw [List.mem_range] at hy
  apply list_all_congr; intro x hx; rw [List.mem_range] at hx
  exact heq ch hch y hy x hx

theorem allCoords_and (c h w : Nat) (f g : Nat → Nat → Nat → Bool) :
    allCoords c h w (fun ch y x => f ch y x && g ch y x) =
    (allCoords c h w f && allCoords c h w g) := by
  unfold allCoords
  have h1 : ∀ ch, ((List.range h).all fun y => (List.range w).all fun x => f ch y x && g ch y x) =
      (((List.range h).all fun y => (List.range w).all fun x => f ch y x) &&
       ((List.range h).all fun y => (List.range w).all fun x => g ch y x)) := by
    intro ch
    simp only [list_all_and (List.range w)]
    exact list_all_and (List.range h) _ _
  simp only [h1]
  exact list_all_and (List.range c) _ _

theorem bcastIdx_lt {c c1 ch : Nat} (hc : 0 < c) (h1 : c1 = 1 ∨ c1 = c) (hch : ch < c) :
    bcastIdx c1 ch < c1 := by
  unfold bcastIdx
  rcases h1 with rfl | rfl
  · exact Nat.zero_lt_one
  · cases hc1 : (c1 == 1)
    · exact hch
    · exact hc

theorem evalNeConvPixel_read_congr
    {cin hin win cinW kh kw sy sx pt pl oc oy ox : Nat} {isDw edgePad : Bool}
    {r1 r2 : Nat → Nat → Nat → UInt16} {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hDw : isDw = true → oc < cin) (hDense : isDw = false → cinW = cin)
    (heq : ∀ ch < cin, ∀ y < hin, ∀ x < win, r1 ch y x = r2 ch y x) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw r1 weightAt biasAt oc oy ox edgePad =
    evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw r2 weightAt biasAt oc oy ox edgePad :=
  evalNeConvPixel_congr_gen rfl (fun _ _ _ _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ => ⟨rfl, rfl⟩) fun ci hci y hy x hx => by
      cases isDw
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact heq ci (hDense rfl ▸ hci) y hy x hx
      · simp only [↓reduceIte]; exact heq oc (hDw rfl) y hy x hx

theorem evalPePoolPixel_read_congr
    {cin hin win kh kw sy sx pt pl ch oy ox : Nat} {kind : PePoolKind}
    {r1 r2 : Nat → Nat → Nat → UInt16}
    (hCh : ch < cin)
    (heq : ∀ c < cin, ∀ y < hin, ∀ x < win, r1 c y x = r2 c y x) :
    evalPePoolPixel hin win kh kw sy sx pt pl kind r1 ch oy ox =
    evalPePoolPixel hin win kh kw sy sx pt pl kind r2 ch oy ox :=
  evalPePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => heq ch hCh y hy x hx

theorem evalNePoolPixel_read_congr
    {cin hin win kh kw sy sx pt pl ch oy ox : Nat} {kind : NePoolKind}
    {r1 r2 : Nat → Nat → Nat → UInt16}
    (hCh : ch < cin)
    (heq : ∀ c < cin, ∀ y < hin, ∀ x < win, r1 c y x = r2 c y x) :
    evalNePoolPixel hin win kh kw sy sx pt pl kind r1 ch oy ox =
    evalNePoolPixel hin win kh kw sy sx pt pl kind r2 ch oy ox :=
  evalNePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => heq ch hCh y hy x hx

-- ============================================================================
-- 1b. PE Reduce & NE Channel Reduce Port/Eval Helpers
-- ============================================================================

private theorem list_all_range_mul (a b : Nat) (p : Nat → Nat → Bool) :
    ((List.range a).all fun i => (List.range b).all fun j => p i j) =
    (List.range (a * b)).all fun k => p (k / b) (k % b) := by
  cases b with
  | zero =>
    simp only [Nat.mul_zero, List.range_zero, List.all_nil]
    induction a with
    | zero => rfl
    | succ n ih => simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, ih]
  | succ b' =>
    have hb : 0 < b' + 1 := Nat.succ_pos b'
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h k hk
      exact h _ (Nat.div_lt_of_lt_mul (Nat.mul_comm a (b' + 1) ▸ hk)) _ (Nat.mod_lt k hb)
    · intro h i hi j hj
      have hRes := h (i * (b' + 1) + j) (ProofHelpers.mul_add_lt_mul hi hj)
      rwa [ProofHelpers.mul_add_div hj, ProofHelpers.mul_add_mod hj] at hRes

theorem allCoords_5d_eq (sN sC sH sD w : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    ((List.range sN).all fun n => (List.range sC).all fun c =>
      (List.range sH).all fun h => (List.range sD).all fun d =>
      (List.range w).all fun x => f n c h d x) =
    allCoords (sN * sC) (sH * sD) w (fun nc hd x => f (nc / sC) (nc % sC) (hd / sD) (hd % sD) x) := by
  unfold allCoords
  rw [list_all_range_mul sN sC]
  apply list_all_congr; intro nc _
  exact list_all_range_mul sH sD (fun h d => (List.range w).all fun x => f (nc / sC) (nc % sC) h d x)

theorem evalPeReduceCell_read_congr
    {sH sD w : Nat} {kind : PeReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ h < sH, ∀ d < sD, ∀ x < w, r1 h d x = r2 h d x) :
    evalPeReduceCell sH sD w kind r1 = evalPeReduceCell sH sD w kind r2 :=
  MachinePortHelpers.evalPeReduceCell_read_congr heq

theorem evalNeChannelReducePixel_read_congr
    {cin oy ox : Nat} {kind : NeChannelReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ ch < cin, r1 ch oy ox = r2 ch oy ox) :
    evalNeChannelReducePixel cin kind r1 oy ox =
    evalNeChannelReducePixel cin kind r2 oy ox :=
  MachinePortHelpers.evalNeChannelReducePixel_read_congr heq

/-- Validated alignment and stride invariant for a 5D `PeRedSrcPort`. -/
@[expose] def peRedSrcStridesOk (p : PeRedSrcPort) (sN sC sH sD w : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧
    (sC > 1 → 2 * alignUp w 8 ≤ p.cStride ∧ p.cStride % 16 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sH > 1 → 2 * alignUp w 8 ≤ p.hStride ∧ p.hStride % 16 = 0) ∧ (sH ≤ 1 → p.hStride = 0) ∧
    (sD > 1 → 2 * alignUp w 8 ≤ p.dStride ∧ p.dStride % 16 = 0) ∧ (sD ≤ 1 → p.dStride = 0) ∧
    (sN > 1 → 2 * alignUp w 8 ≤ p.nStride ∧ p.nStride % 16 = 0) ∧ (sN ≤ 1 → p.nStride = 0)
  else
    p.target ≠ .l2 ∧
    (sH > 1 → alignUp (2 * w) 64 ≤ p.hStride ∧ p.hStride % 64 = 0) ∧ (sH ≤ 1 → p.hStride = 0) ∧
    (sC > 1 → alignUp (2 * w) 64 ≤ p.cStride ∧ p.cStride % 64 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sD > 1 → alignUp (2 * w) 64 ≤ p.dStride ∧ p.dStride % 64 = 0) ∧ (sD ≤ 1 → p.dStride = 0) ∧
    (sN > 1 → alignUp (2 * w) 64 ≤ p.nStride ∧ p.nStride % 64 = 0) ∧ (sN ≤ 1 → p.nStride = 0)

theorem alignUp8_ge_mf (n : Nat) : n ≤ alignUp n 8 :=
  alignUp_ge n 8

theorem peRedSrc_offset_even {p : PeRedSrcPort} {sN sC sH sD w : Nat}
    (hs : peRedSrcStridesOk p sN sC sH sD w) (n c h d x : Nat) :
    p.offset n c h d x % 2 = 0 := by
  unfold PeRedSrcPort.offset peRedSrcStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  obtain ⟨hn2, hc2, hh2, hd2⟩ :
      p.nStride % 2 = 0 ∧ p.cStride % 2 = 0 ∧ p.hStride % 2 = 0 ∧ p.dStride % 2 = 0 := by
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest
    · rcases hrest with ⟨_, hh1, hh0, hc1, hc0, hd1, hd0, hn1, hn0⟩
      exact ⟨mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hn1 h).2) hn0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hc1 h).2) hc0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hh1 h).2) hh0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod64 (hd1 h).2) hd0⟩
    · rcases hrest with ⟨_, hc1, hc0, hh1, hh0, hd1, hd0, hn1, hn0⟩
      exact ⟨mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hn1 h).2) hn0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hc1 h).2) hc0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hh1 h).2) hh0,
             mod_of_gt1_or_zero (fun h => mod2_of_mod16 (hd1 h).2) hd0⟩
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb)
      (mul_mod2_zero hn2)) (mul_mod2_zero hc2)) (mul_mod2_zero hh2)) (mul_mod2_zero hd2))
    (Nat.mul_mod_right 2 x)

theorem peRedSrc_offset_in_extent {p : PeRedSrcPort} {sN sC sH sD w n c h d x : Nat}
    (hs : peRedSrcStridesOk p sN sC sH sD w)
    (hn : n < sN) (hc : c < sC) (hh : h < sH) (hd : d < sD) (hx : x < w) :
    p.base ≤ p.offset n c h d x ∧ p.offset n c h d x + 1 < p.base + p.extent sN sC sH sD w := by
  have _ := hs
  unfold PeRedSrcPort.offset PeRedSrcPort.extent
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))), ?_⟩
  rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base]
  apply Nat.add_lt_add_left
  have h1 := mul_le_pred_mul (s := p.nStride) hn
  have h2 := mul_le_pred_mul (s := p.cStride) hc
  have h3 := mul_le_pred_mul (s := p.hStride) hh
  have h4 := mul_le_pred_mul (s := p.dStride) hd
  have hsum : n * p.nStride + c * p.cStride + h * p.hStride + d * p.dStride + 2 * x + 1 <
      (sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride + 2 * w := by
    have h4a : n * p.nStride + c * p.cStride + h * p.hStride + d * p.dStride ≤
        (sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride := by
      have hnc : n * p.nStride + c * p.cStride ≤ (sC - 1) * p.cStride + (sN - 1) * p.nStride :=
        Nat.add_comm ((sN - 1) * p.nStride) _ ▸ Nat.add_le_add h1 h2
      have h3a := Nat.add_le_add (Nat.add_le_add hnc h3) h4
      rw [Nat.add_right_comm ((sC - 1) * p.cStride) ((sN - 1) * p.nStride),
          Nat.add_right_comm (_ + _) ((sN - 1) * p.nStride)] at h3a
      exact h3a
    rw [Nat.add_assoc _ (2 * x) 1]
    exact add_lt_of_le_lt h4a (two_mul_add_one_lt hx)
  cases hL2 : p.isL2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : (sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride + 2 * w ≤
        (sH - 1) * p.hStride + (sC - 1) * p.cStride + (sD - 1) * p.dStride + (sN - 1) * p.nStride + alignUp (2 * w) 64 := by
      rw [Nat.add_comm ((sH - 1) * p.hStride) ((sC - 1) * p.cStride)]
      exact Nat.add_le_add_left (alignUp_ge (2 * w) 64) _
    exact Nat.lt_of_lt_of_le hsum hle
  · simp only [↓reduceIte]
    exact Nat.lt_of_lt_of_le hsum (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (alignUp_ge w 8)) _)
      (alignUp_ge _ 64))

/-- Validated alignment and stride invariant for a 2D `PeRedDstPort`. -/
@[expose] def peRedDstStridesOk (p : PeRedDstPort) (sN sC : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧
    (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0)
  else
    p.target ≠ .l2 ∧
    (sC > 1 → 64 ≤ p.cStride ∧ p.cStride % 64 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sN > 1 → 64 ≤ p.nStride ∧ p.nStride % 64 = 0) ∧ (sN ≤ 1 → p.nStride = 0)

theorem peRedDst_base_ext_even {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) : (p.base + p.extent sN sC) % 2 = 0 := by
  unfold PeRedDstPort.extent peRedDstStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · rcases hrest with ⟨_, hc1, hc0, hn1, hn0⟩
    have hc64 := mod_of_gt1_or_zero (fun h => (hc1 h).2) hc0
    have hn64 := mod_of_gt1_or_zero (fun h => (hn1 h).2) hn0
    exact add_mod2_zero (mod2_of_mod64 hb) (add_mod2_zero
      (add_mod2_zero (mul_mod2_zero (mod2_of_mod64 hc64)) (mul_mod2_zero (mod2_of_mod64 hn64))) rfl)
  · exact add_mod2_zero (mod2_of_mod64 hb) (mod2_of_mod64 (alignUp_dvd_64 _))

theorem peRedDst_coordOf_bounds {p : PeRedDstPort} {sN sC b n c : Nat}
    (hN : 0 < sN) (hC : 0 < sC)
    (hEq : p.coordOf sN sC b = some (n, c)) : n < sN ∧ c < sC := by
  unfold PeRedDstPort.coordOf at hEq
  have hEq := (opt_ite_none hEq).2
  refine opt_ite_cases hEq (fun _ h => ?_) (fun _ hEq => ?_)
  · obtain ⟨_, hv⟩ := opt_ite_some h; cases hv; exact ⟨hN, hC⟩
  · refine opt_ite_cases hEq (fun _ h => ?_) (fun _ hEq => ?_)
    · obtain ⟨hc, hv⟩ := opt_ite_some h; cases hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hN, hc.1⟩
    · refine opt_ite_cases hEq (fun _ h => ?_) (fun _ hEq => ?_)
      · obtain ⟨hc, hv⟩ := opt_ite_some h; cases hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1, hC⟩
      · refine opt_ite_cases hEq (fun _ h => ?_) (fun _ h => ?_) <;>
        · obtain ⟨hc, hv⟩ := opt_ite_some h; cases hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2⟩

private theorem peRedDst_l2_strides {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) (hL2 : p.isL2 = true) :
    (sC > 1 → p.cStride = 16) ∧ (sN > 1 → p.nStride = sC * 16) := by
  unfold peRedDstStridesOk at hs; simp only [hL2, ↓reduceIte] at hs
  exact ⟨hs.2.2.1, hs.2.2.2.2.1⟩

theorem peRedDst_inWrittenRow_false_of_disjoint {p : PeRedDstPort} {sN sC b : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.inWrittenRow sN sC b = false :=
  (peRedDst_disjoint_outside hN hC (peRedDst_l2_strides hs) hDisj).2

theorem peRedDst_coordOf_disjoint {p : PeRedDstPort} {sN sC b : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.coordOf sN sC b = none :=
  (peRedDst_disjoint_outside hN hC (peRedDst_l2_strides hs) hDisj).1

theorem writePeRedDstRegion_val_congr (buf : Surface UInt16) (p : PeRedDstPort) (sN sC ext : Nat)
    (hN : 0 < sN) (hC : 0 < sC) {v1 v2 : Nat → Nat → Option UInt16}
    (hEq : ∀ n < sN, ∀ c < sC, v1 n c = v2 n c) :
    writePeRedDstRegion buf p sN sC ext v1 = writePeRedDstRegion buf p sN sC ext v2 :=
  congrArg Array.ofFn <| funext fun i => by
    cases hc : p.coordOf sN sC (2 * i.val) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨n, c⟩
      obtain ⟨hn, hc'⟩ := peRedDst_coordOf_bounds hN hC hc
      exact hEq n hn c hc'

theorem writePeRedDstRegion_getD_outside (buf : Surface UInt16) {p : PeRedDstPort} {sN sC i : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent sN sC ≤ 2 * i)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD i none = buf.getD i none :=
  MachinePortHelpers.writePeRedDstRegion_getD_outside buf hN hC (peRedDst_l2_strides hs) hDisj val

theorem writePeRedDstRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent sN sC ≤ r.lo)
    (val : Nat → Nat → Option UInt16) :
    poisonRanges (writePeRedDstRegion buf p sN sC (p.extent sN sC) val) rs =
    writePeRedDstRegion (poisonRanges buf rs) p sN sC (p.extent sN sC) val :=
  ofFn_poisonRanges_comm rs buf ((p.base + p.extent sN sC) / 2)
    (fun b i => match p.coordOf sN sC (2 * i) with
      | some (n, c) => val n c
      | none => if p.inWrittenRow sN sC (2 * i) then none else b.getD i none)
    (fun r hr _ i hIn => by
      have hOut := out_of_interval_of_disj (hDisj r hr) hIn
      simp only [peRedDst_coordOf_disjoint hs hN hC hOut,
        peRedDst_inWrittenRow_false_of_disjoint hs hN hC hOut, Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ hEq => by cases p.coordOf sN sC _ <;> simp only [hEq])

theorem writePeRedBuf_val_congr (st : ProgState) (p : PeRedDstPort) (sN sC : Nat)
    (hN : 0 < sN) (hC : 0 < sC) {v1 v2 : Nat → Nat → Option UInt16}
    (hEq : ∀ n < sN, ∀ c < sC, v1 n c = v2 n c) :
    st.writePeRedBuf p sN sC v1 = st.writePeRedBuf p sN sC v2 :=
  writeTargetBuf_congr st p.target
    (wr1 := fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) v1)
    (wr2 := fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) v2)
    fun _ => writePeRedDstRegion_val_congr _ _ _ _ _ hN hC hEq

theorem writePeRedBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {p : PeRedDstPort}
    (hne : p.target ≠ .l2) (sN sC : Nat) (val : Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writePeRedBuf p sN sC val =
      (st.writePeRedBuf p sN sC val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne (fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) val)

theorem writePeRedBuf_nonL2_l2 {st st' : ProgState} {p : PeRedDstPort}
    (hne : p.target ≠ .l2) {sN sC : Nat} {val : Nat → Nat → Option UInt16}
    (hOk : st.writePeRedBuf p sN sC val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne (wr := fun buf => writePeRedDstRegion buf p sN sC (p.extent sN sC) val) hOk

-- ============================================================================
-- 1c. Generalized 4D NE View & Dynamic Runtime-Kernel NE MatMul Port/Eval Helpers
-- ============================================================================

theorem allCoords_4d_eq (batchN c h w : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    ((List.range batchN).all fun ni => (List.range c).all fun ch =>
      (List.range h).all fun y => (List.range w).all fun x => f ni ch y x) =
    allCoords (batchN * c) h w (fun nc y x => f (nc / c) (nc % c) y x) := by
  unfold allCoords
  exact list_all_range_mul batchN c (fun ni ch => (List.range h).all fun y => (List.range w).all fun x => f ni ch y x)

/-- Validated alignment and stride invariant for a 4D `NeViewSrcPort`. -/
@[expose] def neViewSrcStridesOk (p : NeViewSrcPort) (batchN c _h w : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ batchN = 1 ∧ p.nStride = 0 ∧
    p.cStride = 2 * alignUp w 8 ∧ p.hStride = c * p.cStride
  else
    p.target ≠ .l2 ∧ p.hStride % 64 = 0 ∧ p.cStride % 64 = 0 ∧ p.nStride % 64 = 0

theorem neViewSrc_offset_even {p : NeViewSrcPort} {batchN c h w : Nat}
    (hs : neViewSrcStridesOk p batchN c h w) (ni ch y x : Nat) :
    p.offset ni ch y x % 2 = 0 := by
  unfold NeViewSrcPort.offset neViewSrcStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  obtain ⟨hn2, hc2, hh2⟩ : p.nStride % 2 = 0 ∧ p.cStride % 2 = 0 ∧ p.hStride % 2 = 0 := by
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest
    · rcases hrest with ⟨_, hh, hc, hn⟩
      exact ⟨mod2_of_mod64 hn, mod2_of_mod64 hc, mod2_of_mod64 hh⟩
    · rcases hrest with ⟨_, _, hn0, hc, hh⟩
      have hc2 : p.cStride % 2 = 0 := hc ▸ Nat.mul_mod_right 2 _
      exact ⟨by rw [hn0], hc2, hh ▸ mul_mod2_zero hc2⟩
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb)
      (mul_mod2_zero hn2)) (mul_mod2_zero hc2)) (mul_mod2_zero hh2))
    (Nat.mul_mod_right 2 x)

theorem neViewSrc_offset_in_extent {p : NeViewSrcPort} {batchN c h w ni ch y x : Nat}
    (hs : neViewSrcStridesOk p batchN c h w)
    (hn : ni < batchN) (hc : ch < c) (hh : y < h) (hx : x < w) :
    p.base ≤ p.offset ni ch y x ∧ p.offset ni ch y x + 1 < p.base + p.extent batchN c h w := by
  unfold NeViewSrcPort.offset NeViewSrcPort.extent neViewSrcStridesOk at *
  rcases hs with ⟨_, hrest⟩
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))), ?_⟩
  rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base]
  apply Nat.add_lt_add_left
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · have hle : ni * p.nStride + ch * p.cStride + y * p.hStride ≤
        (batchN - 1) * p.nStride + (c - 1) * p.cStride + (h - 1) * p.hStride :=
      Nat.add_le_add (Nat.add_le_add (mul_le_pred_mul (s := p.nStride) hn)
        (mul_le_pred_mul (s := p.cStride) hc)) (mul_le_pred_mul (s := p.hStride) hh)
    have hlt := add_lt_of_le_lt hle (two_mul_add_one_lt hx)
    have hlt' : ni * p.nStride + ch * p.cStride + y * p.hStride + 2 * x + 1 <
        2 * w + (h - 1) * p.hStride + (c - 1) * p.cStride + (batchN - 1) * p.nStride := by
      rw [Nat.add_assoc _ (2 * x) 1]
      refine Nat.lt_of_lt_of_eq hlt ?_
      rw [Nat.add_comm ((batchN - 1) * p.nStride) ((c - 1) * p.cStride),
          Nat.add_right_comm ((c - 1) * p.cStride) ((batchN - 1) * p.nStride),
          Nat.add_comm ((c - 1) * p.cStride) ((h - 1) * p.hStride),
          Nat.add_right_comm ((h - 1) * p.hStride + (c - 1) * p.cStride) ((batchN - 1) * p.nStride),
          Nat.add_comm _ (2 * w), Nat.add_assoc (2 * w), Nat.add_assoc (2 * w), ← Nat.add_assoc (2 * w)]
    exact Nat.lt_of_lt_of_le hlt' (alignUp_ge _ 64)
  · rcases hrest with ⟨_, _, hn0, hcE, hhE⟩
    have hw2 : 2 * x + 1 < p.cStride :=
      Nat.lt_of_lt_of_le (two_mul_add_one_lt hx) (hcE ▸ Nat.mul_le_mul_left 2 (alignUp_ge w 8))
    have h1 : ch * p.cStride + (2 * x + 1) < p.hStride :=
      hhE ▸ ProofHelpers.mul_add_lt_mul hc hw2
    have h2 : y * p.hStride + (ch * p.cStride + (2 * x + 1)) < h * p.hStride :=
      ProofHelpers.mul_add_lt_mul hh h1
    rw [hn0, Nat.mul_zero, Nat.zero_add]
    exact Nat.lt_of_lt_of_le (by simpa only [Nat.add_left_comm, Nat.add_assoc] using h2) (alignUp_ge _ 64)

/-- Validated alignment and non-overlap stride invariant for a 4D `NeViewDstPort`. -/
@[expose] def neViewDstStridesOk (p : NeViewDstPort) (batchN outC h outW : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ batchN = 1 ∧ p.axisOrder = .chn ∧ p.nStride = 0 ∧
    p.cStride = 2 * alignUp outW 8 ∧ p.hStride = outC * p.cStride
  else
    p.target ≠ .l2 ∧ p.hStride % 64 = 0 ∧ p.cStride % 64 = 0 ∧ p.nStride % 64 = 0 ∧
    let (da, sa, db, sb, dc, sc) := p.orderedAxes batchN outC h
    neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true

theorem neViewDst_base_ext_even {p : NeViewDstPort} {batchN outC h outW : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW) :
    (p.base + p.extent batchN outC h outW) % 2 = 0 := by
  have he : p.extent batchN outC h outW % 64 = 0 := by
    unfold NeViewDstPort.extent; cases p.isL2 <;> exact alignUp_dvd_64 _
  exact add_mod2_zero (mod2_of_mod64 hs.1) (mod2_of_mod64 he)

private theorem neView_unpack_bounds (p : NeViewDstPort) (batchN outC h vc vb va ni oc y : Nat)
    (hc : vc < (p.orderedAxes batchN outC h).2.2.2.2.1)
    (hb : vb < (p.orderedAxes batchN outC h).2.2.1)
    (ha : va < (p.orderedAxes batchN outC h).1)
    (hv : p.axisOrder.unpack vc vb va = (ni, oc, y)) :
    ni < batchN ∧ oc < outC ∧ y < h := by
  cases p with
  | mk _ _ _ _ _ _ ord =>
    cases ord <;> (rcases hv with ⟨rfl, rfl, rfl⟩)
    · exact ⟨hc, hb, ha⟩
    · exact ⟨hc, ha, hb⟩
    · exact ⟨hb, hc, ha⟩
    · exact ⟨ha, hc, hb⟩
    · exact ⟨hb, ha, hc⟩
    · exact ⟨ha, hb, hc⟩

theorem neViewDst_coordOf_bounds {p : NeViewDstPort} {batchN outC h outW b ni oc y ox : Nat}
    (hEq : p.coordOf batchN outC h outW b = some (ni, oc, y, ox)) :
    ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW := by
  unfold NeViewDstPort.coordOf at hEq
  have hEq := (opt_ite_none hEq).2
  dsimp only at hEq
  obtain ⟨⟨hc, hb, ha, _, hox⟩, hv⟩ := opt_ite_some hEq
  rcases Prod.mk.inj hv with ⟨hni, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hoc, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨hy, hoxEq⟩
  obtain ⟨h1, h2, h3⟩ := neView_unpack_bounds p batchN outC h _ _ _ ni oc y hc hb ha
    (Prod.ext hni (Prod.ext hoc hy))
  exact ⟨h1, h2, h3, hoxEq ▸ hox⟩

theorem neViewDst_coordOf_disjoint {p : NeViewDstPort} {batchN outC h outW b : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : b < p.base ∨ p.base + p.extent batchN outC h outW ≤ b) :
    p.coordOf batchN outC h outW b = none :=
  MachinePortHelpers.neViewDst_coordOf_disjoint hs hDisj

theorem neViewDst_inWrittenRow_false_of_disjoint {p : NeViewDstPort} {batchN outC h outW b : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : b < p.base ∨ p.base + p.extent batchN outC h outW ≤ b) :
    p.inWrittenRow batchN outC h outW b = false :=
  MachinePortHelpers.neViewDst_inWrittenRow_false_of_disjoint hs hDisj

theorem writeNeViewDstRegion_val_congr (buf : Surface UInt16) (p : NeViewDstPort)
    (batchN outC h outW ext : Nat) {v1 v2 : Nat → Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW, v1 ni oc y ox = v2 ni oc y ox) :
    writeNeViewDstRegion buf p batchN outC h outW ext v1 =
    writeNeViewDstRegion buf p batchN outC h outW ext v2 :=
  congrArg Array.ofFn <| funext fun i => by
    cases hc : p.coordOf batchN outC h outW (2 * i.val) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨ni, oc, y, ox⟩
      obtain ⟨hni, hoc, hy, hox⟩ := neViewDst_coordOf_bounds hc
      exact hEq ni hni oc hoc y hy ox hox

theorem writeNeViewDstRegion_getD_outside (buf : Surface UInt16) {p : NeViewDstPort}
    {batchN outC h outW i : Nat} (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent batchN outC h outW ≤ 2 * i)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val).getD i none =
    buf.getD i none :=
  MachinePortHelpers.writeNeViewDstRegion_getD_outside buf hs hDisj val

theorem writeNeViewDstRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : NeViewDstPort} {batchN outC h outW : Nat}
    (hs : neViewDstStridesOk p batchN outC h outW)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent batchN outC h outW ≤ r.lo)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    poisonRanges (writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val) rs =
    writeNeViewDstRegion (poisonRanges buf rs) p batchN outC h outW (p.extent batchN outC h outW) val :=
  ofFn_poisonRanges_comm rs buf ((p.base + p.extent batchN outC h outW) / 2)
    (fun b i => match p.coordOf batchN outC h outW (2 * i) with
      | some (ni, oc, y, ox) => val ni oc y ox
      | none => if p.inWrittenRow batchN outC h outW (2 * i) then none else b.getD i none)
    (fun r hr _ i hIn => by
      have hOut := out_of_interval_of_disj (hDisj r hr) hIn
      simp only [neViewDst_coordOf_disjoint hs hOut,
        neViewDst_inWrittenRow_false_of_disjoint hs hOut, Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ hEq => by cases p.coordOf batchN outC h outW _ <;> simp only [hEq])

theorem writeNeViewBuf_val_congr (st : ProgState) (p : NeViewDstPort) (batchN outC h outW : Nat)
    {v1 v2 : Nat → Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW, v1 ni oc y ox = v2 ni oc y ox) :
    st.writeNeViewBuf p batchN outC h outW v1 = st.writeNeViewBuf p batchN outC h outW v2 :=
  writeTargetBuf_congr st p.target
    (wr1 := fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) v1)
    (wr2 := fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) v2)
    fun _ => writeNeViewDstRegion_val_congr _ _ _ _ _ _ _ hEq

theorem writeNeViewBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {p : NeViewDstPort}
    (hne : p.target ≠ .l2) (batchN outC h outW : Nat) (val : Nat → Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeNeViewBuf p batchN outC h outW val =
      (st.writeNeViewBuf p batchN outC h outW val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne
    (fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val)

theorem writeNeViewBuf_nonL2_l2 {st st' : ProgState} {p : NeViewDstPort}
    (hne : p.target ≠ .l2) {batchN outC h outW : Nat} {val : Nat → Nat → Nat → Nat → Option UInt16}
    (hOk : st.writeNeViewBuf p batchN outC h outW val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne
    (wr := fun buf => writeNeViewDstRegion buf p batchN outC h outW (p.extent batchN outC h outW) val) hOk

theorem evalNeMatmulCell_read_congr {k : Nat} {scaleBits : UInt16}
    {a1 a2 b1 b2 : Nat → UInt16}
    (ha : ∀ ki < k, a1 ki = a2 ki) (hb : ∀ ki < k, b1 ki = b2 ki) :
    evalNeMatmulCell k scaleBits a1 b1 = evalNeMatmulCell k scaleBits a2 b2 :=
  MachinePortHelpers.evalNeMatmulCell_read_congr ha hb

/-- Validated alignment and stride invariant for a dynamic-kernel `NeMatmulKernPort`. -/
@[expose] def neMatmulKernStridesOk (p : NeMatmulKernPort) (b m k : Nat) : Prop :=
  p.base % 64 = 0 ∧ p.target ≠ .l2 ∧
  p.chunkSize = alignUp (2 * k) 64 ∧
  m * p.chunkSize ≤ p.batchStride ∧ p.batchStride % p.chunkSize = 0 ∧
  (b ≤ 1 → p.batchStride = m * p.chunkSize)

theorem neMatmulKern_offset_even {p : NeMatmulKernPort} {b m k : Nat}
    (hs : neMatmulKernStridesOk p b m k) (bi mi ki : Nat) :
    p.offset bi mi ki % 2 = 0 := by
  unfold NeMatmulKernPort.offset neMatmulKernStridesOk at *
  rcases hs with ⟨hb, _, hcs, _, hbsMod, _⟩
  have hcs2 : p.chunkSize % 2 = 0 := mod2_of_mod64 (hcs ▸ alignUp_dvd_64 (2 * k))
  have hbs2 : p.batchStride % 2 = 0 := mod_of_mod_dvd hbsMod hcs2
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb) (mul_mod2_zero hbs2)) (mul_mod2_zero hcs2))
    (Nat.mul_mod_right 2 ki)

theorem neMatmulKern_offset_in_batch {p : NeMatmulKernPort} {b m k bi mi ki : Nat}
    (hs : neMatmulKernStridesOk p b m k) (hmi : mi < m) (hki : ki < k) :
    p.base + bi * p.batchStride ≤ p.offset bi mi ki ∧
    p.offset bi mi ki + 2 ≤ p.base + bi * p.batchStride + m * p.chunkSize := by
  unfold NeMatmulKernPort.offset neMatmulKernStridesOk at *
  rcases hs with ⟨_, _, hcs, _, _, _⟩
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), ?_⟩
  rw [Nat.add_assoc (p.base + bi * p.batchStride), Nat.add_assoc (p.base + bi * p.batchStride)]
  apply Nat.add_le_add_left
  have h1 : mi * p.chunkSize + (2 * ki + 2) ≤ (mi + 1) * p.chunkSize := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_trans (two_mul_add_two_le hki) (hcs ▸ alignUp_ge (2 * k) 64)) _
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hmi)

theorem neMatmulKern_offset_in_extent {p : NeMatmulKernPort} {b m k bi mi ki : Nat}
    (hs : neMatmulKernStridesOk p b m k) (hbi : bi < b) (hmi : mi < m) (hki : ki < k) :
    p.base ≤ p.offset bi mi ki ∧ p.offset bi mi ki + 2 ≤ p.base + p.extent b m := by
  obtain ⟨h1, h2⟩ := neMatmulKern_offset_in_batch (bi := bi) hs hmi hki
  unfold NeMatmulKernPort.extent
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.le_trans h2 ?_⟩
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left (mul_le_pred_mul hbi) p.base) _

/-- Validated alignment and stride invariant for an `NeMatmulSrcPort`. -/
@[expose] def neMatmulSrcStridesOk (p : NeMatmulSrcPort) (_b k n : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ p.kStride = 2 * alignUp n 8 ∧ p.nStride = k * p.kStride
  else
    p.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ p.kStride ∧ p.kStride % 64 = 0 ∧
    k * p.kStride ≤ p.nStride ∧ p.nStride % 64 = 0

theorem neMatmulSrc_offset_even {p : NeMatmulSrcPort} {b k n : Nat}
    (hs : neMatmulSrcStridesOk p b k n) (bi ki ni : Nat) :
    p.offset bi ki ni % 2 = 0 := by
  unfold NeMatmulSrcPort.offset neMatmulSrcStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  obtain ⟨hn2, hk2⟩ : p.nStride % 2 = 0 ∧ p.kStride % 2 = 0 := by
    cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest
    · exact ⟨mod2_of_mod64 hrest.2.2.2.2, mod2_of_mod64 hrest.2.2.1⟩
    · have hk2 : p.kStride % 2 = 0 := hrest.2.1 ▸ Nat.mul_mod_right 2 _
      exact ⟨hrest.2.2 ▸ mul_mod2_zero hk2, hk2⟩
  exact add_mod2_zero
    (add_mod2_zero (add_mod2_zero (mod2_of_mod64 hb) (mul_mod2_zero hn2)) (mul_mod2_zero hk2))
    (Nat.mul_mod_right 2 ni)

theorem neMatmulSrc_offset_in_extent {p : NeMatmulSrcPort} {b k n bi ki ni : Nat}
    (hs : neMatmulSrcStridesOk p b k n) (hbi : bi < b) (hki : ki < k) (hni : ni < n) :
    p.base ≤ p.offset bi ki ni ∧ p.offset bi ki ni + 1 < p.base + p.extent b k n := by
  unfold NeMatmulSrcPort.offset NeMatmulSrcPort.extent neMatmulSrcStridesOk at *
  rcases hs with ⟨_, hrest⟩
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)), ?_⟩
  rw [Nat.add_assoc p.base, Nat.add_assoc p.base, Nat.add_assoc p.base]
  apply Nat.add_lt_add_left
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · have hlt := add_lt_of_le_lt (Nat.add_le_add (mul_le_pred_mul (s := p.nStride) hbi)
      (mul_le_pred_mul (s := p.kStride) hki))
      (Nat.lt_of_lt_of_le (two_mul_add_one_lt hni) (alignUp_ge (2 * n) 64))
    simpa only [Nat.add_assoc] using hlt
  · rcases hrest with ⟨_, hkE, hnE⟩
    have hn2 : 2 * ni + 1 < p.kStride :=
      Nat.lt_of_lt_of_le (two_mul_add_one_lt hni) (hkE ▸ Nat.mul_le_mul_left 2 (alignUp_ge n 8))
    have h1 : ki * p.kStride + (2 * ni + 1) < p.nStride :=
      hnE ▸ ProofHelpers.mul_add_lt_mul hki hn2
    have h2 : bi * p.nStride + (ki * p.kStride + (2 * ni + 1)) < b * p.nStride :=
      ProofHelpers.mul_add_lt_mul hbi h1
    have h2' : bi * p.nStride + ki * p.kStride + 2 * ni + 1 < b * (k * (2 * alignUp n 8)) := by
      rw [← hkE, ← hnE]; simpa only [Nat.add_assoc] using h2
    exact Nat.lt_of_lt_of_le h2' (alignUp_ge _ 64)

/-- Validated alignment and stride invariant for an `NeMatmulDstPort`. -/
@[expose] def neMatmulDstStridesOk (p : NeMatmulDstPort) (_b m n : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧ p.mStride = 2 * alignUp n 8 ∧ p.nStride = m * p.mStride
  else
    p.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ p.mStride ∧ p.mStride % 64 = 0 ∧
    m * p.mStride ≤ p.nStride ∧ p.nStride % 64 = 0

/-- Cell-level write-footprint predicate for `NeMatmulDstPort`: exact cells modified by
    `writeNeMatmulDstRegion` (enabling per-batch DRAM footprint soundness when `outNSt > m * rowBN`). -/
@[expose] def neMatmulDstTouchesCell (p : NeMatmulDstPort) (b m n i : Nat) : Prop :=
  if p.isL2 then
    p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent b m n
  else
    p.base ≤ 2 * i ∧
    let j := 2 * i - p.base
    j / p.nStride < b ∧ j % p.nStride / p.mStride < m ∧ j % p.nStride % p.mStride < alignUp (2 * n) 64

theorem neMatmulDst_base_ext_even {p : NeMatmulDstPort} {b m n : Nat}
    (hs : neMatmulDstStridesOk p b m n) :
    (p.base + p.extent b m n) % 2 = 0 :=
  MachinePortHelpers.neMatmulDst_base_ext_even hs

theorem neMatmulDst_coordOf_bounds {p : NeMatmulDstPort} {b m n byteOff bi mi ni : Nat}
    (hEq : p.coordOf b m n byteOff = some (bi, mi, ni)) :
    bi < b ∧ mi < m ∧ ni < n := by
  unfold NeMatmulDstPort.coordOf at hEq
  have hEq := (opt_ite_none hEq).2
  dsimp only at hEq
  obtain ⟨hc, hv⟩ := opt_ite_some hEq
  cases hv; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩

theorem neMatmulDst_coordOf_none_of_not_touches {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hNot : ¬ neMatmulDstTouchesCell p b m n i) :
    p.coordOf b m n (2 * i) = none :=
  MachinePortHelpers.neMatmulDst_coordOf_none_of_not_touches hs hNot

theorem neMatmulDst_inWrittenRow_false_of_not_touches {p : NeMatmulDstPort} {b m n i : Nat}
    (hNot : ¬ neMatmulDstTouchesCell p b m n i) :
    p.inWrittenRow b m n (2 * i) = false :=
  MachinePortHelpers.neMatmulDst_inWrittenRow_false_of_not_touches hNot

theorem neMatmulDst_touches_in_extent {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hT : neMatmulDstTouchesCell p b m n i) :
    p.base ≤ 2 * i ∧ 2 * i + 2 ≤ p.base + p.extent b m n :=
  MachinePortHelpers.neMatmulDst_touches_in_extent hs
    (hT : MachinePortHelpers.neMatmulDstTouchesCell p b m n i)

theorem neMatmulDst_touches_in_batch {p : NeMatmulDstPort} {b m n i : Nat}
    (hs : neMatmulDstStridesOk p b m n) (hDma : p.isL2 = false) (hPl : p.mStride = alignUp (2 * n) 64)
    (hT : neMatmulDstTouchesCell p b m n i) :
    let bi := (2 * i - p.base) / p.nStride
    bi < b ∧ p.base + bi * p.nStride ≤ 2 * i ∧
    2 * i + 2 ≤ p.base + bi * p.nStride + m * alignUp (2 * n) 64 := by
  unfold neMatmulDstTouchesCell at hT
  simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hT
  rcases hT with ⟨hge, hbi, hmi, hxb⟩
  have hdm1 := Nat.div_add_mod (2 * i - p.base) p.nStride
  rw [Nat.mul_comm p.nStride] at hdm1
  have hModLt : (2 * i - p.base) % p.nStride < m * alignUp (2 * n) 64 := by
    rw [← hPl] at hxb ⊢
    exact div_mod_lt_mul1 hmi (Nat.lt_of_le_of_lt (Nat.zero_le _) hxb)
  have hbaseLe : p.base + (2 * i - p.base) / p.nStride * p.nStride ≤ 2 * i := by
    have hle : (2 * i - p.base) / p.nStride * p.nStride ≤ 2 * i - p.base :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdm1)
    simpa only [Nat.add_sub_of_le hge] using Nat.add_le_add_left hle p.base
  have hltEnd : 2 * i < p.base + (2 * i - p.base) / p.nStride * p.nStride + m * alignUp (2 * n) 64 := by
    have h1 := Nat.add_lt_add_left hModLt (p.base + (2 * i - p.base) / p.nStride * p.nStride)
    rwa [Nat.add_assoc, hdm1, Nat.add_sub_of_le hge] at h1
  have hn64 : p.nStride % 64 = 0 := by
    unfold neMatmulDstStridesOk at hs; simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hs; exact hs.2.2.2.2.2
  have hevB : (p.base + (2 * i - p.base) / p.nStride * p.nStride + m * alignUp (2 * n) 64) % 2 = 0 :=
    add_mod2_zero
      (add_mod2_zero (mod2_of_mod64 hs.1) (mul_mod2_zero (mod2_of_mod64 hn64)))
      (mul_mod2_zero (mod2_of_mod64 (alignUp_dvd_64 (2 * n))))
  exact ⟨hbi, hbaseLe, two_mul_add_two_le_of_lt_even hevB hltEnd⟩

theorem writeNeMatmulDstRegion_val_congr (buf : Surface UInt16) (p : NeMatmulDstPort)
    (b m n ext : Nat) {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ bi < b, ∀ mi < m, ∀ ni < n, v1 bi mi ni = v2 bi mi ni) :
    writeNeMatmulDstRegion buf p b m n ext v1 = writeNeMatmulDstRegion buf p b m n ext v2 :=
  congrArg Array.ofFn <| funext fun i => by
    cases hc : p.coordOf b m n (2 * i.val) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨bi, mi, ni⟩
      obtain ⟨hbi, hmi, hni⟩ := neMatmulDst_coordOf_bounds hc
      exact hEq bi hbi mi hmi ni hni

theorem writeNeMatmulDstRegion_getD_outside (buf : Surface UInt16) {p : NeMatmulDstPort}
    {b m n i : Nat} (hs : neMatmulDstStridesOk p b m n)
    (hNot : ¬ neMatmulDstTouchesCell p b m n i)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf p b m n (p.extent b m n) val).getD i none = buf.getD i none :=
  MachinePortHelpers.writeNeMatmulDstRegion_getD_outside buf hs hNot val

theorem writeNeMatmulDstRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : NeMatmulDstPort} {b m n : Nat} (hs : neMatmulDstStridesOk p b m n)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent b m n ≤ r.lo)
    (val : Nat → Nat → Nat → Option UInt16) :
    poisonRanges (writeNeMatmulDstRegion buf p b m n (p.extent b m n) val) rs =
    writeNeMatmulDstRegion (poisonRanges buf rs) p b m n (p.extent b m n) val :=
  ofFn_poisonRanges_comm rs buf ((p.base + p.extent b m n) / 2)
    (fun buf' i => match p.coordOf b m n (2 * i) with
      | some (bi, mi, ni) => val bi mi ni
      | none => if p.inWrittenRow b m n (2 * i) then none else buf'.getD i none)
    (fun r hr _ i hIn => by
      have hNotT : ¬ neMatmulDstTouchesCell p b m n i := fun hT => by
        obtain ⟨h1, h2⟩ := neMatmulDst_touches_in_extent hs hT
        exact (out_of_interval_of_disj (hDisj r hr) hIn).elim
          (Nat.not_lt.mpr h1)
          (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.two_pos) h2))
      simp only [neMatmulDst_coordOf_none_of_not_touches hs hNotT,
        neMatmulDst_inWrittenRow_false_of_not_touches hNotT, Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ hEq => by cases p.coordOf b m n _ <;> simp only [hEq])

theorem writeNeMatmulBuf_val_congr (st : ProgState) (p : NeMatmulDstPort) (b m n : Nat)
    {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ bi < b, ∀ mi < m, ∀ ni < n, v1 bi mi ni = v2 bi mi ni) :
    st.writeNeMatmulBuf p b m n v1 = st.writeNeMatmulBuf p b m n v2 :=
  writeTargetBuf_congr st p.target
    (wr1 := fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) v1)
    (wr2 := fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) v2)
    fun _ => writeNeMatmulDstRegion_val_congr _ _ _ _ _ _ hEq

theorem writeNeMatmulBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {p : NeMatmulDstPort}
    (hne : p.target ≠ .l2) (b m n : Nat) (val : Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeNeMatmulBuf p b m n val =
      (st.writeNeMatmulBuf p b m n val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne (fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) val)

theorem writeNeMatmulBuf_nonL2_l2 {st st' : ProgState} {p : NeMatmulDstPort}
    (hne : p.target ≠ .l2) {b m n : Nat} {val : Nat → Nat → Nat → Option UInt16}
    (hOk : st.writeNeMatmulBuf p b m n val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne (wr := fun buf => writeNeMatmulDstRegion buf p b m n (p.extent b m n) val) hOk

theorem readBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) :
    ({ st with l2 := l2' }).readBuf tgt = st.readBuf tgt := by
  cases tgt with
  | l2 => exact absurd rfl hne
  | inputSurf _ _ | outputSurf _ _ | scratch _ => rfl

theorem writeBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) (p : MemPort) (c h w : Nat) (val : Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeBuf tgt p c h w val =
      (st.writeBuf tgt p c h w val).map (fun st' => { st' with l2 := l2' }) :=
  writeTargetBuf_with_l2 st l2' hne (fun buf => writeRegion buf p c h w (p.extent c h w) val)

theorem writeBuf_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
    (hne : tgt ≠ .l2) {p : MemPort} {c h w : Nat} {val : Nat → Nat → Nat → Option UInt16}
    (hOk : st.writeBuf tgt p c h w val = .ok st') : st'.l2 = st.l2 :=
  writeTargetBuf_nonL2_l2 hne (wr := fun buf => writeRegion buf p c h w (p.extent c h w) val) hOk

-- ============================================================================
-- 2. `DecodedTaskOpWf` & Sequential Refinement (`stepTask` ↔ `[s1, s2, c, r]`)
-- ============================================================================

/-- Static well-formedness invariants guaranteed by `decodeTaskOp`. -/
@[expose] def DecodedTaskOpWf : DecodedTaskOp → Prop
  | .oneSrc c h w src dst srcStage? dstStage? _ =>
    0 < c ∧ 0 < h ∧ 0 < w ∧
    mfPortStridesOk src.port c h w ∧ mfPortStridesOk dst.port c h w ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (src.target ≠ .l2 → srcStage?.isSome = true) ∧
    (dst.target ≠ .l2 → dstStage?.isSome = true) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?) = .ok ()
  | .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? _ =>
    0 < c ∧ 0 < h ∧ 0 < w ∧
    (c1 = 1 ∨ c1 = c) ∧ (h1 = 1 ∨ h1 = h) ∧ (w1 = 1 ∨ w1 = w) ∧
    (c2 = 1 ∨ c2 = c) ∧ (h2 = 1 ∨ h2 = h) ∧ (w2 = 1 ∨ w2 = w) ∧
    mfPortStridesOk src1.port c1 h1 w1 ∧ mfPortStridesOk src2.port c2 h2 w2 ∧
    mfPortStridesOk dst.port c h w ∧
    (src1.target = .l2 → src1Stage? = none) ∧
    (src2.target = .l2 → src2Stage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, src1Stage? = some r → r.lo < r.hi) ∧
    (∀ r, src2Stage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src1.target ≠ .outputSurf a s) ∧
    (∀ a s, src2.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (twoSrcL2Accesses src1 c1 h1 w1 src2 c2 h2 w2 dst c h w src1Stage? src2Stage? dstStage?) = .ok ()
  | .neConv cin hin win cout hout wout _ _ _ _ _ _ isDw _ src dst srcStage? dstStage? _ _ =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧
    (isDw = true → cin = cout) ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .pePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .nePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .peReduce sN sC sH sD w _ src dst srcStage? dstStage? =>
    0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD ∧ 0 < w ∧
    peRedSrcStridesOk src sN sC sH sD w ∧ peRedDstStridesOk dst sN sC ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (
      (match src.target with
       | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
       | _ => []) ++
      (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
      (match dst.target with
       | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
       | _ => []) ++
      (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok ()
  | .neChannelReduce cin h w _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < h ∧ 0 < w ∧
    mfPortStridesOk src.port cin h w ∧ mfPortStridesOk dst.port 1 h w ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?) = .ok ()
  | .neView batchN c h w transposeCW src dst srcStage? dstStage? =>
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    0 < batchN ∧ 0 < c ∧ 0 < h ∧ 0 < w ∧
    neViewSrcStridesOk src batchN c h w ∧ neViewDstStridesOk dst batchN outC h outW ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?) = .ok ()
  | .neMatmul b m k n _ kern src dst srcStage? dstStage? =>
    0 < b ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    neMatmulKernStridesOk kern b m k ∧ neMatmulSrcStridesOk src b k n ∧ neMatmulDstStridesOk dst b m n ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, kern.target ≠ .outputSurf a s) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (neMatmulL2Accesses src dst b m k n srcStage? dstStage?) = .ok ()

theorem checkIntraTaskL2_pairs {l : List L2Access}
    (hOk : checkIntraTaskL2 l = .ok ()) :
    ∀ {l1 l2 : List L2Access} {a b : L2Access},
      l = l1 ++ a :: l2 → b ∈ l2 → (a.isWrite = true ∨ b.isWrite = true) →
      a.range.disjoint b.range = true :=
  MachinePortHelpers.checkIntraTaskL2_pairs hOk

private theorem ex_dma_bar_pair {α : Type} {oLo oHi : Option DecodedWrite}
    {eLo eHi eSlot eMis : String} {k : DecodedWrite → DecodedWrite → UInt8 → Except String α} {r : α}
    (h : (match oLo with
          | some wLo => match oHi with
            | some wHi => match wLo.barSlot with
              | some slot =>
                if (wHi.barSlot != some slot) = true then
                  (Except.error eMis : Except String Unit) >>= fun _ => k wLo wHi slot
                else k wLo wHi slot
              | _ => Except.error eSlot
            | _ => Except.error eHi
          | _ => Except.error eLo) = .ok r) :
    ∃ wLo wHi slot, k wLo wHi slot = .ok r := by
  cases oLo with
  | none => cases h
  | some wLo => cases oHi with
    | none => cases h
    | some wHi =>
      dsimp only at h
      cases hSl : wLo.barSlot with
      | none => rw [hSl] at h; cases h
      | some slot => rw [hSl] at h; exact ⟨wLo, wHi, slot, (ex_ite_err h).2⟩

private theorem ex_bind_skip_2 {α1 α2 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2}
    {k : α1 → α2 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => k x1 x2) = .ok v)
    (hk : ∀ x1 x2, k x1 x2 = .ok v → P) : P :=
  (ProofHelpers.except_bind_ok h).elim fun x1 h1 => (ProofHelpers.except_bind_ok h1.2).elim fun x2 h2 => hk x1 x2 h2.2

private theorem ex_bind_skip_5 {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 =>
          m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 => k x1 x2 x3 x4 x5) = .ok v)
    (hk : ∀ x1 x2 x3 x4 x5, k x1 x2 x3 x4 x5 = .ok v → P) : P :=
  ex_bind_skip_2 h fun x1 x2 h => ex_bind_skip_2 h fun x3 x4 h =>
    (ProofHelpers.except_bind_ok h).elim fun x5 h5 => hk x1 x2 x3 x4 x5 h5.2

private theorem ex_bind_skip_6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {k : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {v : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 =>
          m4 x1 x2 x3 >>= fun x4 => m5 x1 x2 x3 x4 >>= fun x5 =>
          m6 x1 x2 x3 x4 x5 >>= fun x6 => k x1 x2 x3 x4 x5 x6) = .ok v)
    (hk : ∀ x1 x2 x3 x4 x5 x6, k x1 x2 x3 x4 x5 x6 = .ok v → P) : P :=
  ex_bind_skip_5 h fun x1 x2 x3 x4 x5 h =>
    (ProofHelpers.except_bind_ok h).elim fun x6 h6 => hk x1 x2 x3 x4 x5 x6 h6.2

private theorem ex_ite_skip {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {v : α} {P : Prop}
    (h : (if c = true then Except.error msg >>= k else k ()) = .ok v) (hk : c = false → k () = .ok v → P) : P := by
  cases hc : c with | true => rw [hc] at h; cases h | false => rw [hc] at h; exact hk hc h

private theorem ite_bool_eq_or {α : Type} (b : Bool) (x y : α) :
    (if b = true then x else y) = x ∨ (if b = true then x else y) = y := by
  cases b; exact Or.inr rfl; exact Or.inl rfl

theorem decodeDims_pos {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) : 0 < c ∧ 0 < h ∧ 0 < w := by
  unfold decodeDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ?_
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact hOk
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.2, Nat.pos_of_ne_zero hnz.1.2, Nat.pos_of_ne_zero hnz.1.1⟩

theorem decodeNeConvDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
    (hOk : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout :=
  MachinePortHelpers.decodeNeConvDims_pos hOk

theorem decodePePoolDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
    (hOk : decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin := by
  unfold decodePePoolDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun hEq hOk => ?_
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (cin, hin, win, cout, hout, wout) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact hOk
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hnz hEq
  exact ⟨Nat.pos_of_ne_zero hnz.1.1.1.2, Nat.pos_of_ne_zero hnz.1.1.1.1.2,
    Nat.pos_of_ne_zero hnz.1.1.1.1.1, Nat.pos_of_ne_zero hnz.2,
    Nat.pos_of_ne_zero hnz.1.2, Nat.pos_of_ne_zero hnz.1.1.2, hEq⟩

theorem decodePeReduceDims_pos {ws : Array DecodedWrite} {sN sC sH sD w : Nat}
    (hOk : decodePeReduceDims ws = .ok (sN, sC, sH, sD, w)) :
    0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD ∧ 0 < w := by
  unfold decodePeReduceDims at hOk
  refine ex_bind_skip_6 hOk fun _ _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ?_
  cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.2, Nat.pos_of_ne_zero hnz.1.1.1.2,
    Nat.pos_of_ne_zero hnz.1.1.1.1.2, Nat.pos_of_ne_zero hnz.1.2,
    Nat.pos_of_ne_zero hnz.1.1.1.1.1⟩

theorem decodeNeChannelReduceDims_pos {ws : Array DecodedWrite} {cin h w : Nat}
    (hOk : decodeNeChannelReduceDims ws = .ok (cin, h, w)) :
    0 < cin ∧ 0 < h ∧ 0 < w := by
  unfold decodeNeChannelReduceDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk =>
    ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ex_ite_skip hOk fun _ hOk => ?_
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jp at hOk
  have hOk : jp () = .ok (cin, h, w) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact hOk
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jp] at hOk; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.1.2, Nat.pos_of_ne_zero hnz.1.1.2, Nat.pos_of_ne_zero hnz.1.1.1⟩

theorem decodePeRedSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat} {p : PeRedSrcPort}
    (hOk : decodePeRedSrcPort info ws sN sC sH sD w = .ok p) :
    peRedSrcStridesOk p sN sC sH sD w ∧ (∀ a s, p.target ≠ .outputSurf a s) := by
  unfold decodePeRedSrcPort at hOk
  obtain ⟨_, mode, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  refine ex_ite_skip hOk fun _ hOk => ?_; dsimp -zeta only at hOk
  by_cases hmL2 : (mode == portModeL2) = true
  · rw [ite_true_eq hmL2] at hOk
    obtain ⟨_, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
    refine ex_ite_skip hOk fun hb64 hOk => ?_
    obtain ⟨_, _, _, _, hCS, hHS, hDS, hNS, hOk⟩ := ProofHelpers.except_bind_4 hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    have hC := ex_axis_stride_bound (2 * alignUp w 8) 16 hCS; have hH := ex_axis_stride_bound (2 * alignUp w 8) 16 hHS
    have hD := ex_axis_stride_bound (2 * alignUp w 8) 16 hDS; have hN := ex_axis_stride_bound (2 * alignUp w 8) 16 hNS
    exact ⟨⟨bne_eq_false_iff_eq.mp hb64, rfl, hC.1, hC.2, hH.1, hH.2, hD.1, hD.2, hN.1, hN.2⟩, fun _ _ hc => by cases hc⟩
  · rw [ite_false_eq hmL2] at hOk
    by_cases hmDma : (mode == portModeDma) = true
    · rw [ite_true_eq hmDma] at hOk
      obtain ⟨_, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
      refine ex_ite_skip hOk fun _ hOk => ?_; dsimp -zeta only at hOk
      obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair hOk
      refine ex_ite_skip hOk fun hb64 hOk => ?_
      obtain ⟨_, _, _, _, tgt, hHS, hCS, hDS, hNS, _, hOk⟩ := ProofHelpers.except_bind_5 hOk
      have hH := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hHS; have hC := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hCS
      have hD := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hDS; have hN := ex_axis_stride_bound (alignUp (2 * w) 64) 64 hNS
      cases tgt with
      | surface _ | scratch _ =>
        refine ex_ite_skip hOk fun _ hOk => ?_; have hOk := (ex_ite_prop_err hOk).2; cases hOk
        exact ⟨⟨bne_eq_false_iff_eq.mp hb64, (fun hc => by cases hc), hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2⟩, fun _ _ hc => by cases hc⟩
      | kernel _ | configZero => cases hOk
    · rw [ite_false_eq hmDma] at hOk; cases hOk

theorem decodePeRedDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    peRedDstStridesOk p sN sC ∧ (∀ a s, p.target ≠ .inputSurf a s) := by
  obtain ⟨h1, h2, _⟩ := decodePeRedDstPort_props_full hOk
  exact ⟨(h1 : MachinePortHelpers.peRedDstStridesOk p sN sC), h2⟩

theorem srcDims_cases {bcast : UInt32} {pfx : String} {c h w c' h' w' : Nat}
    (hOk : srcDims bcast pfx c h w = .ok (c', h', w')) :
    (c' = 1 ∨ c' = c) ∧ (h' = 1 ∨ h' = h) ∧ (w' = 1 ∨ w' = w) := by
  unfold srcDims at hOk
  obtain ⟨_, _, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  cases hOk
  exact ⟨ite_bool_eq_or _ 1 c, ite_bool_eq_or _ 1 h, ite_bool_eq_or _ 1 w⟩

theorem decodeSrcMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgA : Nat} {cfgN : String} {l2B l2C l2R fmtA lo hi dR dP c h w : Nat} {lbl : String}
    {r : MemRegion}
    (hOk : decodeSrcMemPort info ws cfgA cfgN l2B l2C l2R fmtA lo hi dR dP c h w lbl = .ok r) :
    mfPortStridesOk r.port c h w ∧ (∀ a s, r.target ≠ .outputSurf a s) := by
  unfold decodeSrcMemPort at hOk
  obtain ⟨_, mode, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  have hOk := (ex_ite_err hOk).2
  by_cases hmL2 : (mode == portModeL2) = true
  · rw [ite_true_eq hmL2] at hOk
    obtain ⟨_, _, _, ⟨⟩, _, _, _, hStr, hOk⟩ := ProofHelpers.except_bind_4 hOk
    have hOk := (ex_ite_prop_err hOk).2; cases hOk
    exact ⟨checkStrides_elim hStr, fun _ _ hc => by cases hc⟩
  · rw [ite_false_eq hmL2] at hOk
    by_cases hmDma : (mode == portModeDma) = true
    · rw [ite_true_eq hmDma] at hOk
      obtain ⟨_, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
      obtain ⟨h1, _, h3, _⟩ := decodeDmaMemPort_props (ex_ite_err hOk).2
      exact ⟨h1, h3 rfl⟩
    · rw [ite_false_eq hmDma] at hOk; cases hOk

theorem decodeResMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {lbl : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w lbl = .ok r) :
    mfPortStridesOk r.port c h w ∧ (∀ a s, r.target ≠ .inputSurf a s) :=
  MachinePortHelpers.decodeResMemPort_props hOk

theorem checkStageRange_props {lo sz : Nat} {lbl : String} {r : L2Range}
    (hOk : checkStageRange lo sz lbl = .ok r) : r.lo < r.hi := by
  unfold checkStageRange at hOk
  obtain ⟨hlt, hOk⟩ := ex_ite_err (ex_ite_err hOk).2
  have hOk := (ex_ite_prop_err hOk).2; cases hOk
  simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt; exact hlt

private theorem stage_map_props {tgt : MemTarget} (hne : tgt ≠ .l2) {lo sz : Nat} {lbl : String}
    {st? : Option L2Range} (hOk : (some <$> checkStageRange lo sz lbl) = .ok st?) :
    (tgt = .l2 → st? = none) ∧ (tgt ≠ .l2 → st?.isSome = true) ∧ (∀ r, st? = some r → r.lo < r.hi) := by
  obtain ⟨r, hchk, rfl⟩ := ProofHelpers.except_map_ok hOk
  exact ⟨fun h => absurd h hne, fun _ => rfl, fun _ hr => Option.some.inj hr ▸ checkStageRange_props hchk⟩

private theorem stage_nonL2_split {tgt : MemTarget} {st? : Option L2Range}
    {m : Except String (Option L2Range)} {P : Prop}
    (hOk : (match tgt with | .l2 => pure none | _ => m) = .ok st?)
    (hL2 : tgt = .l2 → st? = none → P)
    (hOther : tgt ≠ .l2 → m = .ok st? → P) : P := by
  cases tgt with
  | l2 => cases hOk; exact hL2 rfl rfl
  | inputSurf _ _ | outputSurf _ _ | scratch _ => exact hOther (fun h => by cases h) hOk

private theorem stage_nonL2_props3 {tgt : MemTarget} {st? : Option L2Range}
    {m : Except String (Option L2Range)}
    (hOk : (match tgt with | .l2 => pure none | _ => m) = .ok st?)
    (hOther : m = .ok st? → ∃ lo sz lbl, (some <$> checkStageRange lo sz lbl) = .ok st?) :
    (tgt = .l2 → st? = none) ∧ (tgt ≠ .l2 → st?.isSome = true) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_split hOk
    (fun hL2 h => ⟨fun _ => h, fun hne => absurd hL2 hne, fun _ hr => by rw [h] at hr; cases hr⟩)
    (fun hne h => (hOther h).elim fun _ h1 => h1.elim fun _ h2 => h2.elim fun _ hMap => stage_map_props hne hMap)

private theorem stage_nonL2_props {tgt : MemTarget} {st? : Option L2Range}
    {m : Except String (Option L2Range)}
    (hOk : (match tgt with | .l2 => pure none | _ => m) = .ok st?)
    (hOther : m = .ok st? → ∃ lo sz lbl, (some <$> checkStageRange lo sz lbl) = .ok st?) :
    (tgt = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  let h := stage_nonL2_props3 hOk hOther; ⟨h.1, h.2.2⟩

theorem decodeSrcStage_props {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {sh th bA rA : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeSrcStage ws isNe src sh th bA rA lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (src.target ≠ .l2 → st?.isSome = true) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props3 hOk fun h => by
    obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩

theorem decodeResStage_props {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeResStage ws isNe dst c w th lbl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧
    (dst.target ≠ .l2 → st?.isSome = true) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props3 hOk fun h => by
    obtain ⟨_, direct, _, _, _, _, h⟩ := ProofHelpers.except_bind_3 h
    by_cases hd : (direct == 1) = true
    · rw [ite_true_eq hd] at h
      cases isNe
      · obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := ProofHelpers.except_bind_5 h; exact ⟨_, _, _, h⟩
    · rw [ite_false_eq hd] at h
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h; exact ⟨_, _, _, h⟩

theorem decodeNeConvSrcStage_props {ws : Array DecodedWrite} {src : MemRegion}
    {kh kw hin sy sx pt hout th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h => by
    obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩

theorem decodeNeConvResStage_props {ws : Array DecodedWrite} {dst : MemRegion}
    {f effOcg fat th hx vy : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeNeConvResStage ws dst f effOcg fat th lbl hx vy = .ok st?) :
    (dst.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h => by
    obtain ⟨_, direct, _, _, _, _, h⟩ := ProofHelpers.except_bind_3 h
    by_cases hd : (direct == 1) = true
    · rw [ite_true_eq hd] at h
      obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩
    · rw [ite_false_eq hd] at h
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h; exact ⟨_, _, _, h⟩

theorem decodePoolSrcStage_props {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {hin kh sy pt hout th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodePoolSrcStage ws isNe src hin kh sy pt hout th lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h => by
    obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h; exact ⟨_, _, _, h⟩

theorem decodeNeViewDims_pos {ws : Array DecodedWrite} {batchN c h w : Nat}
    (hOk : decodeNeViewDims ws = .ok (batchN, c, h, w)) :
    0 < batchN ∧ 0 < c ∧ 0 < h ∧ 0 < w := by
  unfold decodeNeViewDims at hOk
  refine ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ex_bind_skip_5 hOk fun _ _ _ _ _ hOk => ?_
  extract_lets -underBinder +onlyGivenNames _cout jpDin at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpDin v = .ok (batchN, c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regDin) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpDin] at hOk; extract_lets -underBinder +onlyGivenNames jpDout at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpDout v = .ok (batchN, c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regDout) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpDout] at hOk; extract_lets -underBinder +onlyGivenNames jpBN at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpBN v = .ok (batchN, c, h, w) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpBN] at hOk
  refine ex_ite_skip hOk fun _ hOk => ex_ite_skip hOk fun hnz hOk => ex_ite_skip hOk fun _ hOk => ?_
  cases hOk; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  exact ⟨Nat.pos_of_ne_zero hnz.2, Nat.pos_of_ne_zero hnz.1.2,
    Nat.pos_of_ne_zero hnz.1.1.2, Nat.pos_of_ne_zero hnz.1.1.1⟩

theorem decodeNeViewSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {p : NeViewSrcPort}
    (hOk : decodeNeViewSrcPort info ws batchN c h w = .ok p) :
    neViewSrcStridesOk p batchN c h w ∧ (∀ a s, p.target ≠ .outputSurf a s) :=
  (MachinePortHelpers.decodeNeViewSrcPort_props hOk :
    MachinePortHelpers.neViewSrcStridesOk p batchN c h w ∧ _)

theorem decodeNeViewDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {p : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok p) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    neViewDstStridesOk p batchN outC h outW ∧ (∀ a s, p.target ≠ .inputSurf a s) :=
  (MachinePortHelpers.decodeNeViewDstPort_props hOk :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    MachinePortHelpers.neViewDstStridesOk p batchN outC h outW ∧ _)

theorem decodeNeViewSrcStage_props {ws : Array DecodedWrite} {src : NeViewSrcPort}
    {c w th : Nat} {ctrl : NeViewCtrl} {st? : Option L2Range}
    (hOk : decodeNeViewSrcStage ws src c w th ctrl = .ok st?) :
    (src.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_5 h fun _ _ _ _ _ h =>
      ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ⟨_, _, _, h⟩

theorem decodeNeViewDstStage_props {target : Target} {ws : Array DecodedWrite} {dst : NeViewDstPort}
    {c w th : Nat} {ctrl : NeViewCtrl} {st? : Option L2Range}
    (hOk : decodeNeViewDstStage target ws dst c w th ctrl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_2 h fun _ direct h => ex_ite_skip h fun _ h => by
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h
      by_cases hd : (direct == 1) = true
      · rw [ite_true_eq hd] at h; exact ⟨_, _, _, h⟩
      · rw [ite_false_eq hd] at h
        exact ex_bind_skip_2 h fun _ _ h => ex_bind_skip_2 h fun _ _ h =>
          ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ⟨_, _, _, h⟩

theorem decodeNeMatmulDims_pos {ws : Array DecodedWrite} {b m k n : Nat}
    (hOk : decodeNeMatmulDims ws = .ok (b, m, k, n)) :
    0 < b ∧ 0 < m ∧ 0 < k ∧ 0 < n := by
  unfold decodeNeMatmulDims at hOk
  refine ex_bind_skip_6 hOk fun _ _ _ _ _ _ hOk => ex_bind_skip_6 hOk fun _ _ _ _ _ _ hOk => ?_
  extract_lets -underBinder +onlyGivenNames _th jpB at hOk
  obtain ⟨_, hOk⟩ : ∃ v, jpB v = .ok (b, m, k, n) := by
    cases hF : ws.find? (·.byteAddr == regBatchN) <;> rw [hF] at hOk
    · exact ⟨1, hOk⟩
    · exact (ProofHelpers.except_bind_ok hOk).elim fun u hu => ⟨u.toNat, hu.2⟩
  dsimp -zeta only [jpB] at hOk
  refine ex_ite_skip hOk fun _ hOk => ex_ite_skip hOk fun hn hOk => ex_ite_skip hOk fun hkb hOk => ?_
  have hOk := (ex_ite_err (ex_ite_prop_err hOk).2).2; cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hn hkb
  exact ⟨Nat.pos_of_ne_zero hkb.2, Nat.pos_of_ne_zero hkb.1.2,
    Nat.pos_of_ne_zero hkb.1.1, Nat.pos_of_ne_zero hn.1⟩

theorem decodeNeMatmulKernPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m k : Nat} {p : NeMatmulKernPort}
    (hOk : decodeNeMatmulKernPort info ws taskId isLast b m k = .ok p) :
    neMatmulKernStridesOk p b m k ∧ (∀ a s, p.target ≠ .outputSurf a s) := by
  unfold decodeNeMatmulKernPort at hOk
  obtain ⟨_, _, _, hOk⟩ := ex_dma_bar_pair hOk
  obtain ⟨hb64, hOk⟩ := ex_ite_err hOk
  obtain ⟨tgt, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jpTgt at hOk
  obtain ⟨prod, kTgt, kCap, hNotL2, hNotOut, hOk⟩ :
      ∃ prod kTgt kCap, kTgt ≠ .l2 ∧ (∀ a s, kTgt ≠ .outputSurf a s) ∧ jpTgt (prod, kTgt, kCap) = .ok p := by
    cases tgt with
    | surface _ | scratch _ => exact ⟨_, _, _, (fun hc => by cases hc), (fun _ _ hc => by cases hc), (ex_ite_err hOk).2⟩
    | kernel _ | configZero => cases hOk
  dsimp -zeta only [jpTgt] at hOk; have hOk := (ex_ite_err hOk).2
  dsimp -zeta only at hOk; extract_lets -underBinder +onlyGivenNames jpBs at hOk
  obtain ⟨kBatchSt, hBsGe, hBsMod, hBsLe1, hOk⟩ :
      ∃ kBatchSt, m * alignUp (2 * k) 64 ≤ kBatchSt ∧ kBatchSt % alignUp (2 * k) 64 = 0 ∧
        (b ≤ 1 → kBatchSt = m * alignUp (2 * k) 64) ∧ jpBs kBatchSt = .ok p := by
    by_cases hgt : b > 1 <;> simp only [hgt, ↓reduceIte] at hOk
    · obtain ⟨v, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
      obtain ⟨hInv, hOk⟩ := ex_ite_err hOk
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hInv
      exact ⟨v.toNat, Nat.le_of_not_lt hInv.1, hInv.2, fun hle => absurd hgt (Nat.not_lt.mpr hle), hOk⟩
    · exact ⟨m * alignUp (2 * k) 64, Nat.le_refl _, Nat.mul_mod_left m _, fun _ => rfl, (ex_ite_err hOk).2⟩
  dsimp -zeta only [jpBs] at hOk; extract_lets -underBinder +onlyGivenNames jpRs at hOk
  have hOk : jpRs () = .ok p := by
    by_cases hmb : m * b > 1 <;> simp only [hmb, ↓reduceIte] at hOk
    · exact (ex_ite_err (ProofHelpers.except_bind_ok hOk).choose_spec.2).2
    · exact (ex_ite_err hOk).2
  dsimp -zeta only [jpRs] at hOk
  obtain ⟨⟨⟩, _, hOk⟩ := ProofHelpers.except_bind_ok hOk
  have hOk := (ex_ite_prop_err hOk).2; cases hOk
  exact ⟨⟨bne_eq_false_iff_eq.mp hb64, hNotL2, rfl, hBsGe, hBsMod, hBsLe1⟩, hNotOut⟩

theorem decodeNeMatmulSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {p : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok p) :
    neMatmulSrcStridesOk p b k n ∧ (∀ a s, p.target ≠ .outputSurf a s) :=
  (MachinePortHelpers.decodeNeMatmulSrcPort_props hOk :
    MachinePortHelpers.neMatmulSrcStridesOk p b k n ∧ _)

theorem decodeNeMatmulDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {p : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok p) :
    neMatmulDstStridesOk p b m n ∧ (∀ a s, p.target ≠ .inputSurf a s) :=
  MachinePortHelpers.decodeNeMatmulDstPort_props hOk

theorem decodeNeMatmulSrcStage_props {ws : Array DecodedWrite} {src : NeMatmulSrcPort}
    {k n stripW : Nat} {st? : Option L2Range}
    (hOk : decodeNeMatmulSrcStage ws src k n stripW = .ok st?) :
    (src.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_5 h fun _ _ _ _ _ h =>
      ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => ⟨_, _, _, h⟩

theorem decodeNeMatmulDstStage_props {target : Target} {ws : Array DecodedWrite} {dst : NeMatmulDstPort}
    {m n : Nat} {ctrl : NeMatmulCtrl} {st? : Option L2Range}
    (hOk : decodeNeMatmulDstStage target ws dst m n ctrl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧ (∀ r, st? = some r → r.lo < r.hi) :=
  stage_nonL2_props hOk fun h =>
    ex_bind_skip_2 h fun _ _ h => ex_ite_skip h fun _ h => ex_ite_skip h fun _ h => by
      obtain ⟨_, _, h⟩ := ProofHelpers.except_bind_ok h; exact ⟨_, _, _, h⟩

theorem writeBuf_val_congr (st : ProgState) (tgt : MemTarget) (p : MemPort) (c h w : Nat)
    {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ch < c, ∀ y < h, ∀ x < w, v1 ch y x = v2 ch y x) :
    st.writeBuf tgt p c h w v1 = st.writeBuf tgt p c h w v2 :=
  writeTargetBuf_congr st tgt
    (wr1 := fun buf => writeRegion buf p c h w (p.extent c h w) v1)
    (wr2 := fun buf => writeRegion buf p c h w (p.extent c h w) v2)
    fun _ => writeRegion_val_congr _ _ _ _ _ _ hEq

-- ============================================================================
-- `TaskOpWithinFootprint` & Footprint Coverage Predicates
-- ============================================================================

/-- Maps a `MemTarget` to its `BarResource` under a surface-resolution function `surfRes`. -/
@[expose] def MemTargetRes (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (tgt : MemTarget) (res : BarResource) : Prop :=
  match tgt with
  | .l2 => False
  | .scratch _ => res = .scratch
  | .inputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s
  | .outputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s

/-- Helper: an L2 range `[lo, hi)` is contained in a verified L2 access of `fp` matching
    `role` (with `isWrite` if `needWrite`), touched by micro-op `m`. -/
@[expose] def L2Covered (fp : VerifiedTaskFootprint) (m : MicroOp) (needWrite : Bool) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.l2Accesses.toList,
    l2OpTouches #[] m a ∧ (needWrite = false ∨ a.isWrite = true) ∧ a.lo ≤ lo ∧ hi ≤ a.hi

/-- Helper: a DRAM range `[lo, hi)` on `tgt` is contained in a verified DRAM access of `fp`
    performed by micro-op `m`. -/
@[expose] def DramCovered (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (t : Nat) (m : MicroOp) (needWrite : Bool)
    (tgt : MemTarget) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.dramAccesses.toList,
    m = dramAccessOp t a ∧ MemTargetRes info surfRes tgt a.resource ∧
    a.isWrite = needWrite ∧ a.lo ≤ lo ∧ hi ≤ a.hi

/-- Per-task footprint containment: every L2 resident read/write, L2 staging poison range,
    and DRAM read/write of `op` is contained in a matching entry of `fp`. -/
@[expose] def TaskOpWithinFootprint (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (t : Nat) (op : DecodedTaskOp) (fp : VerifiedTaskFootprint) : Prop :=
  match op with
  | .oneSrc c h w src dst srcStage? dstStage? _ =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent c h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent c h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? _ =>
    (src1.target = .l2 → L2Covered fp (.s1 t) false src1.port.base (src1.port.base + src1.port.extent c1 h1 w1)) ∧
    (src1.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src1.target src1.port.base (src1.port.base + src1.port.extent c1 h1 w1)) ∧
    (∀ r, src1Stage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (src2.target = .l2 → L2Covered fp (.s2 t) false src2.port.base (src2.port.base + src2.port.extent c2 h2 w2)) ∧
    (src2.target ≠ .l2 → DramCovered info surfRes fp t (.s2 t) false src2.target src2.port.base (src2.port.base + src2.port.extent c2 h2 w2)) ∧
    (∀ r, src2Stage? = some r → L2Covered fp (.s2 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neConv cin hin win cout hout wout _ _ _ _ _ _ _ _ src dst srcStage? dstStage? _ _ =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .pePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .nePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .peReduce sN sC sH sD w _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.base (src.base + src.extent sN sC sH sD w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.base (src.base + src.extent sN sC sH sD w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.base (dst.base + dst.extent sN sC)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.base (dst.base + dst.extent sN sC)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neChannelReduce cin h w _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent 1 h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent 1 h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neView batchN c h w transposeCW src dst srcStage? dstStage? =>
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    (src.target = .l2 → L2Covered fp (.s1 t) false src.base (src.base + src.extent batchN c h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.base (src.base + src.extent batchN c h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.base (dst.base + dst.extent batchN outC h outW)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.base (dst.base + dst.extent batchN outC h outW)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neMatmul b m k n _ kern src dst srcStage? dstStage? =>
    (∀ bi < b, ∀ mi < m, ∀ ki < k,
      DramCovered info surfRes fp t (.s1 t) false kern.target (kern.offset bi mi ki) (kern.offset bi mi ki + 2)) ∧
    (src.target = .l2 → L2Covered fp (.s1 t) false src.base (src.base + src.extent b k n)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.base (src.base + src.extent b k n)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.base (dst.base + dst.extent b m n)) ∧
    (dst.target ≠ .l2 → ∀ i, neMatmulDstTouchesCell dst b m n i →
      DramCovered info surfRes fp t (.r t) true dst.target (2 * i) (2 * i + 2)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)

end Vane.Proofs
