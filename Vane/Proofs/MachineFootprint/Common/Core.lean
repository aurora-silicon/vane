module

public import Vane.Spec.Machine
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-! # MachineFootprint Common Infrastructure — `Core` (`Vane.Proofs.MachineFootprint.Common.Core`)

Private pure-Nat arithmetic helpers plus low-level `MemPort`, `writeRegion`, `poisonRange`, `allCoords`, and `ProgState` lemmas; first submodule of `Vane.Proofs.MachineFootprint.Common`. -/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.MachinePortHelpers

-- ============================================================================
-- 0. Private Pure-Nat Arithmetic & Monadic Helpers
-- ============================================================================

private theorem ite_true_eq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) : (if p then a else b) = a := by simp only [h, ↓reduceIte]
private theorem ite_false_eq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp only [h, ↓reduceIte]

theorem mod_of_gt1_or_zero {d s m : Nat}
    (h1 : d > 1 → s % m = 0) (h0 : d ≤ 1 → s = 0) : s % m = 0 :=
  if hgt : d > 1 then h1 hgt else by rw [h0 (Nat.le_of_not_lt hgt), Nat.zero_mod]

theorem add_mod2_zero {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) : (a + b) % 2 = 0 :=
  ProofHelpers.add_mod_zero_of_both ha hb

theorem mul_mod2_zero {a b : Nat} (hb : b % 2 = 0) : (a * b) % 2 = 0 :=
  ProofHelpers.mul_mod_zero_of_right hb

private theorem lt_div2_of_two_mul_lt_even {i e : Nat} (he : e % 2 = 0) (hlt : 2 * i < e) :
    i < e / 2 :=
  Nat.mul_div_right i Nat.two_pos ▸ div2_lt_of_lt_even he hlt

private theorem disj_of_not_in_interval {lo hi x : Nat} (h : ¬(lo ≤ x ∧ x < hi)) :
    x < lo ∨ hi ≤ x :=
  if h1 : x < lo then Or.inl h1 else Or.inr (Nat.le_of_not_lt fun h2 => h ⟨Nat.le_of_not_lt h1, h2⟩)

theorem ex_axis_stride_bound (minS m : Nat) {ext : Nat} {mReg : Except String UInt32}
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

theorem opt_ite_cases {α : Type} {c : Prop} [Decidable c] {t e : Option α} {v : α} {P : Prop}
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

@[expose] def writeTargetBuf (st : ProgState) (target : MemTarget)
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

theorem writeTargetBuf_congr (st : ProgState) (tgt : MemTarget)
    {wr1 wr2 : Surface UInt16 → Surface UInt16} (hEq : ∀ buf, wr1 buf = wr2 buf) :
    writeTargetBuf st tgt wr1 = writeTargetBuf st tgt wr2 :=
  congrArg (writeTargetBuf st tgt) (funext hEq)

theorem writeTargetBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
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

theorem writeTargetBuf_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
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

theorem ofFn_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16) (ext2 : Nat)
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

theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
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


end Vane.Proofs
