module

public import Vane.Alloc
public import Vane.Reach
import Vane.Proofs.ProofHelpers

public section

namespace Vane.Proofs

open Vane.Alloc
open Vane.Reach
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 8. Milestone 4: Vane.Alloc formal disjointness, packing & capacity proofs
-- ============================================================================

private theorem apart_symm {x y : Range} (h : Apart x y) : Apart y x := by
  unfold Apart at *
  exact h.symm

private theorem meets_symm {f1 l1 f2 l2 : Nat} (h : meets f1 l1 f2 l2) : meets f2 l2 f1 l1 :=
  ⟨h.2, h.1⟩

private theorem le_topOf {ps : List PlacedBuf} {p : PlacedBuf} (hp : p ∈ ps) :
    p.hi ≤ topOf ps := by
  induction ps with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [topOf]
    cases hp with
    | head => exact Nat.le_max_left _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Every buffer in any placed list ends by `topOf`. -/
theorem allocate_le_top (firstFit : Bool) (bs : List LiveBuf) :
    ∀ p ∈ allocate firstFit bs, p.hi ≤ topOf (allocate firstFit bs) :=
  fun _ hp => le_topOf hp

private theorem clearFor_topOf (conf : List PlacedBuf) (bytes : Nat) :
    clearFor conf bytes (topOf conf) = true := by
  unfold clearFor
  rw [List.all_eq_true]
  intro p hp
  simp only [decide_eq_true_eq]
  left
  exact le_topOf hp

private theorem pickFirstFit_clear (conf : List PlacedBuf) (bytes : Nat) :
    clearFor conf bytes (pickFirstFit conf bytes) = true := by
  unfold pickFirstFit
  apply foldl_min_preserves (P := fun off => clearFor conf bytes off = true)
  · exact clearFor_topOf conf bytes
  · intro x hx
    rw [List.mem_filter] at hx
    exact hx.2

private theorem placeOne_apart (firstFit : Bool) (acc : List PlacedBuf) (b : LiveBuf) :
    ∀ p ∈ acc, (placeOne firstFit acc b).conflicts p →
      Apart (placeOne firstFit acc b).toRange p.toRange := by
  intro p hp hconf
  unfold placeOne at hconf ⊢
  dsimp only [PlacedBuf.conflicts] at hconf
  have hpConf : p ∈ acc.filter (fun q => decide (meets b.first b.last q.first q.last)) := by
    rw [List.mem_filter]
    exact ⟨hp, by simpa using hconf⟩
  cases firstFit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply apart_symm
    left
    exact le_topOf hpConf
  · simp only [↓reduceIte]
    have hcl := pickFirstFit_clear (acc.filter (fun q => decide (meets b.first b.last q.first q.last))) b.bytes
    unfold clearFor at hcl
    rw [List.all_eq_true] at hcl
    have hpAp := hcl p hpConf
    simp only [decide_eq_true_eq] at hpAp
    exact apart_symm hpAp

private theorem placeAll_disjoint (firstFit : Bool) (bs : List LiveBuf) (acc : List PlacedBuf)
    (hacc : Disjoint acc) : Disjoint (placeAll firstFit bs acc) := by
  induction bs generalizing acc with
  | nil => exact hacc
  | cons b rest ih =>
    unfold placeAll
    apply ih
    exact List.Pairwise.cons (placeOne_apart firstFit acc b) hacc

/-- Any two live-conflicting buffers placed by `allocate` occupy disjoint byte ranges. -/
theorem allocate_disjoint (firstFit : Bool) (bs : List LiveBuf) :
    Disjoint (allocate firstFit bs) :=
  List.pairwise_reverse.mpr
    ((placeAll_disjoint firstFit _ [] List.Pairwise.nil).imp fun hab hba =>
      apart_symm (hab (meets_symm hba)))

/-- Buffers live at any single task `t` are pairwise `Apart`. -/
theorem liveAt_pairwise (ps : List PlacedBuf) (t : Nat) (hd : Disjoint ps) :
    (liveAt ps t).Pairwise Apart := by
  unfold liveAt
  rw [List.pairwise_map]
  have hfilt : (ps.filter (fun p => decide (p.live t))).Pairwise
      (fun a b => a.live t ∧ b.live t ∧ (a.conflicts b → Apart a.toRange b.toRange)) := by
    induction ps with
    | nil => exact List.Pairwise.nil
    | cons p rest ih =>
      have ⟨hp, hrest⟩ := List.pairwise_cons.mp hd
      simp only [List.filter_cons]
      split
      · rename_i hlive
        have hpl : p.live t := by simpa using hlive
        apply List.Pairwise.cons
        · intro q hq
          rw [List.mem_filter] at hq
          have hql : q.live t := by simpa using hq.2
          exact ⟨hpl, hql, hp q hq.1⟩
        · exact ih hrest
      · exact ih hrest
  exact hfilt.imp fun {a b} h =>
    h.2.2 ⟨Nat.le_trans h.1.1 h.2.1.2, Nat.le_trans h.2.1.1 h.1.2⟩

private theorem bytesOf_partition (p : Range → Bool) (rs : List Range) :
    bytesOf rs = bytesOf (rs.filter p) + bytesOf (rs.filter (fun x => !p x)) := by
  induction rs with
  | nil => simp [bytesOf]
  | cons r rest ih =>
    simp only [bytesOf, List.filter_cons]
    cases h : p r
    · simp only [Bool.not_false, bytesOf, Bool.false_eq_true, ↓reduceIte]
      rw [ih, Nat.add_left_comm]
    · simp only [Bool.not_true, bytesOf, Bool.false_eq_true, ↓reduceIte]
      rw [ih, Nat.add_assoc]

private theorem sum_le_of_packed_in (n lo hi : Nat) (rs : List Range)
    (hlen : rs.length ≤ n)
    (hpw : rs.Pairwise Apart)
    (hlo : ∀ r ∈ rs, lo ≤ r.base)
    (hhi : ∀ r ∈ rs, r.hi ≤ hi) :
    bytesOf rs ≤ hi - lo := by
  induction n generalizing lo hi rs with
  | zero =>
    cases rs with
    | nil => simp [bytesOf]
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases rs with
    | nil => simp [bytesOf]
    | cons r rest =>
      have ⟨hrAll, hrestPw⟩ := List.pairwise_cons.mp hpw
      have hrLo : lo ≤ r.base := hlo r List.mem_cons_self
      have hrHi : r.hi ≤ hi := hhi r List.mem_cons_self
      have hrestLen : rest.length ≤ m := Nat.le_of_succ_le_succ hlen
      let p : Range → Bool := fun x => decide (x.hi ≤ r.base)
      let left := rest.filter p
      let right := rest.filter (fun x => !p x)
      have hpart := bytesOf_partition p rest
      have hleftLen : left.length ≤ m := Nat.le_trans (List.length_filter_le p rest) hrestLen
      have hrightLen : right.length ≤ m := Nat.le_trans (List.length_filter_le _ rest) hrestLen
      have hleftPw : left.Pairwise Apart := hrestPw.filter p
      have hrightPw : right.Pairwise Apart := hrestPw.filter (fun x => !p x)
      have hleftLo : ∀ x ∈ left, lo ≤ x.base := fun x hx =>
        hlo x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
      have hleftHi : ∀ x ∈ left, x.hi ≤ r.base := by
        intro x hx
        have hpx := (List.mem_filter.mp hx).2
        simpa [p] using hpx
      have hrightLo : ∀ x ∈ right, r.hi ≤ x.base := by
        intro x hx
        have ⟨hmem, hnpx⟩ := List.mem_filter.mp hx
        have hnot : ¬ (x.hi ≤ r.base) := by
          intro hle
          have : p x = true := by simp [p, hle]
          simp [this] at hnpx
        cases hrAll x hmem with
        | inl hle => exact hle
        | inr hle => exact absurd hle hnot
      have hrightHi : ∀ x ∈ right, x.hi ≤ hi := fun x hx =>
        hhi x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
      have hSumLeft : bytesOf left ≤ r.base - lo := ih lo r.base left hleftLen hleftPw hleftLo hleftHi
      have hSumRight : bytesOf right ≤ hi - r.hi := ih r.hi hi right hrightLen hrightPw hrightLo hrightHi
      dsimp only [left, right] at hSumLeft hSumRight
      simp only [bytesOf, Range.hi] at hrHi hSumRight ⊢
      rw [hpart]
      have hBound : r.bytes + (bytesOf left + bytesOf right) ≤
          (r.base - lo + r.bytes) + (hi - (r.base + r.bytes)) := by
        rw [Nat.add_comm (r.base - lo) r.bytes, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.add_le_add hSumLeft hSumRight) r.bytes
      have hSum : (r.base - lo + r.bytes) + (hi - (r.base + r.bytes)) = hi - lo := by
        rw [← Nat.sub_add_comm hrLo, Nat.add_comm,
            Nat.sub_add_sub_cancel hrHi (Nat.le_trans hrLo (Nat.le_add_right _ _))]
      exact hSum ▸ hBound

/-- Any list of pairwise `Apart` ranges packed within `[0, cap)` has total bytes `≤ cap`. -/
theorem sum_le_of_packed (cap : Nat) (rs : List Range) (hp : Packed cap rs) :
    bytesOf rs ≤ cap :=
  Nat.sub_zero cap ▸ sum_le_of_packed_in rs.length 0 cap rs (Nat.le_refl _) hp.1
    (fun _ _ => Nat.zero_le _) hp.2

/-- Total live footprint at any task `t` is bounded by `cap` whenever placed buffers are
    live-disjoint and end within `cap`. -/
theorem liveAt_sum (ps : List PlacedBuf) (t cap : Nat)
    (hd : Disjoint ps) (hcap : ∀ p ∈ ps, p.hi ≤ cap) :
    bytesOf (liveAt ps t) ≤ cap := by
  apply sum_le_of_packed cap (liveAt ps t)
  refine ⟨liveAt_pairwise ps t hd, ?_⟩
  intro r hr
  unfold liveAt at hr
  rw [List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  rw [List.mem_filter] at hp
  exact hcap p hp.1

/-- Any offset returned by `findFreeOffset` fits inside `cap` and is `Apart` from every occupied range. -/
theorem findFreeOffset_sound (occupied : List Range) (bytes cap off : Nat)
    (h : findFreeOffset occupied bytes cap = some off) :
    off + bytes ≤ cap ∧ ∀ r ∈ occupied, Apart r { base := off, bytes := bytes } := by
  unfold findFreeOffset at h
  dsimp only at h
  generalize hv : (0 :: occupied.map Range.hi).filter (fun o =>
    decide (o + bytes ≤ cap) &&
    occupied.all (fun r => decide (Apart r { base := o, bytes := bytes }))) = valid at h
  cases valid with
  | nil => simp at h
  | cons first rest =>
    simp only [Option.some.injEq] at h
    subst h
    have hpred : ∀ x ∈ first :: rest,
        x + bytes ≤ cap ∧ ∀ r ∈ occupied, Apart r { base := x, bytes := bytes } := by
      intro x hx
      rw [← hv, List.mem_filter] at hx
      have hcond := hx.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
      exact hcond
    exact foldl_min_preserves
      (hpred first List.mem_cons_self)
      (fun x hx => hpred x (List.mem_cons_of_mem _ hx))

-- ============================================================================
-- 9. Milestone 4: Vane.Reach forward-edge transitive closure soundness & completeness
-- ============================================================================

theorem anyLt_iff (p : Nat → Bool) (m : Nat) :
    anyLt p m = true ↔ ∃ j, j < m ∧ p j = true := by
  induction m with
  | zero =>
    simp [anyLt]
  | succ k ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, hp⟩ | hp)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩
      · exact ⟨k, Nat.lt_succ_self k, hp⟩
    · rintro ⟨j, hj, hp⟩
      by_cases hjk : j < k
      · left; exact ⟨j, hjk, hp⟩
      · right
        have hEq : j = k := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hjk) hj
        subst hEq
        exact hp

theorem reachTableAux_size (step : Nat → Nat → Bool) (n m : Nat) :
    (reachTableAux step n m).size = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [reachTableAux, ih]

private theorem reachTableAux_getElem?_lt (step : Nat → Nat → Bool) (n m i : Nat) (hi : i < m) :
    (reachTableAux step n m)[i]? = (reachTableAux step n (i + 1))[i]? := by
  induction m with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    by_cases hik : i = k
    · subst hik; rfl
    · have hlt : i < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik
      conv => lhs; unfold reachTableAux
      dsimp only
      have hsz : (reachTableAux step n k).size = k := reachTableAux_size step n k
      have hne : i ≠ (reachTableAux step n k).size := hsz.symm ▸ Nat.ne_of_lt hlt
      simp only [Array.getElem?_push, hne, ↓reduceIte]
      exact ih hlt

theorem transGen_lt_of_fwd {step : Nat → Nat → Bool}
    (hFwd : ∀ a b, step a b = true → a < b) {k i : Nat}
    (h : Relation.TransGen (fun a b => step a b = true) k i) : k < i := by
  induction h with
  | single hki => exact hFwd _ _ hki
  | tail _ hji ih => exact Nat.lt_trans ih (hFwd _ _ hji)

private theorem ofFn_getD {n : Nat} (f : Fin n → Bool) (k : Nat) :
    (Array.ofFn f).getD k false = if h : k < n then f ⟨k, h⟩ else false := by
  unfold Array.getD
  split
  · rename_i hlt
    have hk : k < n := by simpa [Array.size_ofFn] using hlt
    simp only [hk, ↓reduceDIte]
    exact Array.getElem_ofFn hlt
  · rename_i hnot
    have hk : ¬ k < n := by simpa [Array.size_ofFn] using hnot
    simp only [hk, ↓reduceDIte]

private theorem reachB_aux_iff (step : Nat → Nat → Bool)
    (hFwd : ∀ a b, step a b = true → a < b) (n m : Nat) (hm : m ≤ n) :
    ∀ i < m, ∀ k,
      reachB (reachTableAux step n m) k i = true ↔
      Relation.TransGen (fun a b => step a b = true) k i := by
  induction m with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  | succ p ih =>
    intro i hi k
    have ihp := ih (Nat.le_of_succ_le hm)
    by_cases hip : i < p
    · have hrow : (reachTableAux step n (p + 1))[i]? = (reachTableAux step n p)[i]? := by
        rw [reachTableAux_getElem?_lt step n (p + 1) i hi,
            reachTableAux_getElem?_lt step n p i hip]
      unfold reachB
      rw [hrow]
      exact ihp i hip k
    · have hiEq : i = p := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hip) hi
      subst hiEq
      unfold reachB reachTableAux
      dsimp only
      have hsz : (reachTableAux step n i).size = i := reachTableAux_size step n i
      simp only [Array.getElem?_push, hsz, ↓reduceIte]
      rw [ofFn_getD]
      constructor
      · intro hget
        split at hget
        · simp only [Bool.or_eq_true] at hget
          rcases hget with hstep | hany
          · exact Relation.TransGen.single hstep
          · rw [anyLt_iff] at hany
            obtain ⟨j, hj, hcond⟩ := hany
            simp only [Bool.and_eq_true] at hcond
            have hreachJ : reachB (reachTableAux step n i) k j = true := hcond.2
            have htgJ : Relation.TransGen (fun a b => step a b = true) k j :=
              (ihp j hj k).mp hreachJ
            exact Relation.TransGen.tail htgJ hcond.1
        · cases hget
      · intro htg
        have hki : k < i := transGen_lt_of_fwd hFwd htg
        have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_trans hki (Nat.lt_succ_self i)) hm
        simp only [hkn, ↓reduceDIte, Bool.or_eq_true]
        cases htg with
        | single hstep =>
          left; exact hstep
        | tail hkj hji =>
          right
          rw [anyLt_iff]
          have hjiLt : _ < i := hFwd _ _ hji
          refine ⟨_, hjiLt, ?_⟩
          simp only [Bool.and_eq_true]
          exact ⟨hji, (ihp _ hjiLt k).mpr hkj⟩

/-- Soundness and completeness of the forward-edge transitive-closure table `Vane.Reach.reachTable`:
    for any forward relation (`step a b = true → a < b`) and any `i < n`,
    `reachB (reachTable step n) k i = true` iff `Relation.TransGen (fun a b => step a b = true) k i`. -/
theorem reachB_iff (step : Nat → Nat → Bool)
    (hFwd : ∀ a b, step a b = true → a < b) (n k i : Nat) (hi : i < n) :
    reachB (reachTable step n) k i = true ↔
    Relation.TransGen (fun a b => step a b = true) k i :=
  reachB_aux_iff step hFwd n n (Nat.le_refl n) i hi k

end Vane.Proofs
