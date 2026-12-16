module

public import Vane.Backend.MemoryPlan
import all Vane.View
import all Vane.Backend.MemoryPlan
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs.MemoryPlan

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Alloc
open Vane.Tiling
open Vane.View
open Vane.Ane
open Vane.Machine
open Vane.Backend.MemoryPlan
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Pillar 2: L3 Memory Planner Soundness
-- ============================================================================

private theorem le_topOf {ps : List PlacedBuf} {p : PlacedBuf} (hp : p ∈ ps) : p.hi ≤ topOf ps := by
  induction ps with
  | nil => cases hp
  | cons hd tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

-- ============================================================================
-- 2A. L2 Disjointness, 64-Byte Alignment & Capacity (incl. Rolling Slot Reuse)
-- ============================================================================

/-- Every L2-resident 4D buffer byte size is 64-byte aligned. -/
theorem l2ResidentBytes4D_dvd_64 (s : Shape4D) : l2ResidentBytes4D s % 64 = 0 :=
  alignUp_dvd_64 _

/-- Every BAR 3 DRAM scratch 4D buffer byte size is 64-byte aligned. -/
theorem dramScratchBytes4D_dvd_64 (s : Shape4D) : dramScratchBytes4D s % 64 = 0 :=
  alignUp_dvd_64 _

/-- `topOf ps` is 64-byte aligned whenever every placed buffer in `ps` has 64B-aligned end offset. -/
theorem topOf_dvd_64 (ps : List PlacedBuf) (hAll : ∀ p ∈ ps, p.hi % 64 = 0) :
    topOf ps % 64 = 0 := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have hp := hAll p List.mem_cons_self
    have hr := ih (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
    unfold topOf
    by_cases h : p.hi ≤ topOf rest
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left (Nat.le_of_not_le h)]

/-- `pickFirstFit` returns a 64-byte aligned offset whenever all conflicting buffers have 64B-aligned ends. -/
theorem pickFirstFit_dvd_64 (conf : List PlacedBuf) (bytes : Nat)
    (hConf : ∀ p ∈ conf, p.hi % 64 = 0) :
    pickFirstFit conf bytes % 64 = 0 := by
  refine foldl_min_preserves (P := fun off => off % 64 = 0) (topOf_dvd_64 conf hConf) (fun x hx => ?_)
  rcases List.mem_cons.mp (List.mem_filter.mp hx).1 with rfl | hmap
  · rfl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmap
    exact hConf p hp

/-- `placeAll` preserves 64-byte alignment of both `base` and `hi` for all placed buffers
    whenever every input `LiveBuf` has 64B-aligned `bytes`. -/
theorem placeAll_dvd_64 (firstFit : Bool) (bs : List LiveBuf) (acc : List PlacedBuf)
    (hBs : ∀ b ∈ bs, b.bytes % 64 = 0)
    (hAcc : ∀ p ∈ acc, p.base % 64 = 0 ∧ p.hi % 64 = 0) :
    ∀ p ∈ placeAll firstFit bs acc, p.base % 64 = 0 ∧ p.hi % 64 = 0 := by
  induction bs generalizing acc with
  | nil => exact hAcc
  | cons b rest ih =>
    refine ih (placeOne firstFit acc b :: acc) (fun x hx => hBs x (List.mem_cons_of_mem _ hx)) (fun p hp => ?_)
    rcases List.mem_cons.mp hp with rfl | hOld
    · have hConf64 : ∀ q ∈ acc.filter (fun q => decide (meets b.first b.last q.first q.last)), q.hi % 64 = 0 :=
        fun q hq => (hAcc q (List.mem_filter.mp hq).1).2
      have hOff64 : (placeOne firstFit acc b).base % 64 = 0 := by
        cases firstFit
        · exact topOf_dvd_64 _ hConf64
        · exact pickFirstFit_dvd_64 _ _ hConf64
      exact ⟨hOff64, add_mod_zero_of_both hOff64 (hBs b List.mem_cons_self)⟩
    · exact hAcc p hOld

/-- `Vane.Alloc.allocate` preserves 64-byte alignment of `base` and `hi` whenever every
    input `LiveBuf` has 64B-aligned `bytes` (e.g. `l2ResidentBytes4D` or `dramScratchBytes4D`). -/
theorem allocate_dvd_64 (firstFit : Bool) (bs : List LiveBuf)
    (hBs : ∀ b ∈ bs, b.bytes % 64 = 0) :
    ∀ p ∈ allocate firstFit bs, p.base % 64 = 0 ∧ p.hi % 64 = 0 := fun p hp =>
  placeAll_dvd_64 firstFit _ []
    (fun b hb => hBs b ((List.mergeSort_perm bs liveBufBefore).subset hb))
    (fun _ h => False.elim (List.not_mem_nil h)) p (List.mem_reverse.mp hp)

/-- `Vane.Alloc.allocate` preserves exact buffer count (`(allocate firstFit bs).length = bs.length`). -/
theorem allocate_length (firstFit : Bool) (bs : List LiveBuf) :
    (allocate firstFit bs).length = bs.length := by
  have hPlaceLen : ∀ l acc, (placeAll firstFit l acc).length = l.length + acc.length := by
    intro l
    induction l with
    | nil => intro acc; exact (Nat.zero_add _).symm
    | cons x rest ih =>
      intro acc
      rw [placeAll, ih, List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]
  unfold allocate
  rw [List.length_reverse, hPlaceLen, List.length_nil, Nat.add_zero]
  exact (List.mergeSort_perm bs liveBufBefore).length_eq

/-- Whenever `MemoryPlanWitness.l2WithinCapacity` holds, `l2Peak ≤ l2Capacity`,
    `topOf l2Placed ≤ l2Capacity`, and every live L2 buffer at every task `t` satisfies
    `r.hi ≤ w.l2Capacity`. -/
theorem witness_l2WithinCapacity_sound (w : MemoryPlanWitness)
    (hOk : w.l2WithinCapacity = true) :
    w.l2Peak ≤ w.l2Capacity ∧
    topOf w.l2Placed ≤ w.l2Capacity ∧
    ∀ t, ∀ r ∈ liveAt w.l2Placed t, r.hi ≤ w.l2Capacity := by
  unfold MemoryPlanWitness.l2WithinCapacity at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  refine ⟨hOk.1, hOk.2, fun t r hr => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact Nat.le_trans (le_topOf (List.mem_filter.mp hp).1) hOk.2

/-- Rolling cascade slot reuse soundness: two buffers with non-overlapping live intervals
    (`p1.last < p2.first`) never conflict and are never simultaneously present in `liveAt ps t`
    for any task `t` (enabling zero-overhead ping-pong L2 slot reuse!). -/
theorem rolling_cascade_nonoverlapping_no_conflict (p1 p2 : PlacedBuf)
    (hDisj : p1.last < p2.first) :
    ¬ p1.conflicts p2 ∧ ∀ t, ¬ (p1.live t ∧ p2.live t) :=
  ⟨fun h => Nat.not_le_of_gt hDisj h.2,
   fun _ ⟨h1, h2⟩ => Nat.not_le_of_gt hDisj (Nat.le_trans h2.1 h1.2)⟩

-- ============================================================================
-- 2B. Zero-Copy Subview Bounds & Packed Multi-Output Disjointness
-- ============================================================================

/-- Every canonical 4D shape stride (`rowStride`, `planeStride`, `batchStride`, `span`) is 64B-aligned. -/
theorem shape4D_strides_dvd_64 (s : Shape4D) :
    s.rowStride % 64 = 0 ∧ s.planeStride % 64 = 0 ∧ s.batchStride % 64 = 0 ∧ s.span % 64 = 0 := by
  have hr : s.rowStride % 64 = 0 := alignUp_dvd_64 (2 * s.w)
  have hp : s.planeStride % 64 = 0 := mul_mod_zero_of_right hr
  have hb : s.batchStride % 64 = 0 := mul_mod_zero_of_right hp
  exact ⟨hr, hp, hb, mul_mod_zero_of_right hb⟩

/-- A zero-copy C-axis subview `[c0, c0 + dc)` (`c0 + dc ≤ parent.c`) of a single-batch 4D buffer
    at `byteOffset = c0 * parent.planeStride` is 64B-aligned and lies strictly within
    `[0, parent.span)`. -/
theorem subview_c_axis_within_parent (parent : Shape4D) (c0 dc : Nat)
    (hn : parent.n = 1) (hBound : c0 + dc ≤ parent.c) :
    let byteOff := c0 * parent.planeStride
    let sliceBytes := dc * parent.planeStride
    byteOff % 64 = 0 ∧ sliceBytes % 64 = 0 ∧ byteOff + sliceBytes ≤ parent.span := by
  have hp64 := (shape4D_strides_dvd_64 parent).2.1
  refine ⟨mul_mod_zero_of_right hp64, mul_mod_zero_of_right hp64, ?_⟩
  unfold Shape4D.span Shape4D.batchStride
  rw [hn, Nat.one_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right parent.planeStride hBound

/-- `surfaceDmaWindow` 2D sub-rectangle subview bounds: for any valid window with
    `c > 0`, `h > 0`, `win.rowOffset + h ≤ effFullH`, 64B-aligned `2 * win.colOffset`, and
    `2 * win.colOffset + alignUp (2 * w) 64 ≤ alignUp (2 * effFullW) 64`,
    `baseOff`, `rowStride`, `planeStride`, and `extent` are 64B-aligned, and
    `baseOff + extent ≤ c * effFullH * rowStride` (strictly inside the parent surface span!). -/
theorem surfaceDmaWindow_within_parent (win : SurfaceWindow) (c h w : Nat)
    (hc : c > 0) (hh : h > 0)
    (hBound : win.rowOffset + h ≤ (if win.fullH == 0 then h else win.fullH))
    (hCol64 : (2 * win.colOffset) % 64 = 0)
    (hColBound : 2 * win.colOffset + alignUp (2 * w) 64 ≤ alignUp (2 * (if win.fullW == 0 then w else win.fullW)) 64) :
    let effFullH := if win.fullH == 0 then h else win.fullH
    let (baseOff, rowSt, planeSt, ext) := surfaceDmaWindow win c h w
    baseOff % 64 = 0 ∧ rowSt % 64 = 0 ∧ planeSt % 64 = 0 ∧ ext % 64 = 0 ∧
    baseOff + ext ≤ c * effFullH * rowSt := by
  let effFullW := if win.fullW == 0 then w else win.fullW
  let rSt := alignUp (2 * effFullW) 64
  let rowB := alignUp (2 * w) 64
  have hRow64 : rSt % 64 = 0 := alignUp_dvd_64 (2 * effFullW)
  have hRowB64 : rowB % 64 = 0 := alignUp_dvd_64 (2 * w)
  have hBase64 : (win.rowOffset * rSt + 2 * win.colOffset) % 64 = 0 :=
    add_mod_zero_of_both (mul_mod_zero_of_right hRow64) hCol64
  cases c with
  | zero => exact False.elim (Nat.lt_irrefl 0 hc)
  | succ c' =>
    cases h with
    | zero => exact False.elim (Nat.lt_irrefl 0 hh)
    | succ h' =>
      intro effFullH
      have hPlane64 : (effFullH * rSt) % 64 = 0 := mul_mod_zero_of_right hRow64
      refine ⟨hBase64, hRow64, hPlane64,
        add_mod_zero_of_both (add_mod_zero_of_both (mul_mod_zero_of_right hPlane64) (mul_mod_zero_of_right hRow64)) hRowB64, ?_⟩
      change win.rowOffset * rSt + 2 * win.colOffset + (c' * (effFullH * rSt) + h' * rSt + rowB) ≤
        (c' + 1) * effFullH * rSt
      have hRearr : win.rowOffset * rSt + 2 * win.colOffset + (c' * (effFullH * rSt) + h' * rSt + rowB) =
          (c' * effFullH + (win.rowOffset + h')) * rSt + (2 * win.colOffset + rowB) := by
        rw [Nat.add_mul (c' * effFullH), Nat.add_mul win.rowOffset, Nat.mul_assoc]
        omega
      rw [hRearr]
      have h1 : (c' * effFullH + (win.rowOffset + h')) * rSt + (2 * win.colOffset + rowB) ≤
          (c' * effFullH + (win.rowOffset + h')) * rSt + rSt :=
        Nat.add_le_add_left hColBound _
      have h2 : (c' * effFullH + (win.rowOffset + h')) * rSt + rSt =
          (c' * effFullH + (win.rowOffset + (h' + 1))) * rSt := by
        rw [← Nat.succ_mul]; rfl
      rw [h2] at h1
      exact Nat.le_trans h1 (by rw [Nat.succ_mul]; exact Nat.mul_le_mul_right rSt (Nat.add_le_add_left hBound (c' * effFullH)))

/-- `resolveBufferStorageAux` preserves 64B offset alignment through any finite `subview` chain
    whenever every `.subview`, `.l2`, and `.dramScratch` buffer in `buffers` is 64B-aligned. -/
theorem resolveBufferStorageAux_aligned_64 (buffers : Array BufferStorage)
    (hBufs : ∀ b ∈ buffers.toList, match b with
      | .subview _ off _ _ => off % 64 = 0
      | .dramScratch off bytes _ => off % 64 = 0 ∧ bytes % 64 = 0
      | .l2 base bytes _ => base % 64 = 0 ∧ bytes % 64 = 0
      | .surface _ _ _ _ _ => True) :
    ∀ fuel bid accOff win res,
      accOff % 64 = 0 →
      resolveBufferStorageAux buffers fuel bid accOff win = .ok res →
      match res with
      | .surface _ _ _ bOff _ _ => bOff % 64 = 0
      | .l2 base bytes => base % 64 = 0 ∧ bytes % 64 = 0
      | .dramScratch off bytes => off % 64 = 0 ∧ bytes % 64 = 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f ih =>
    intro bid accOff win res hAcc hRes
    dsimp only [resolveBufferStorageAux] at hRes
    cases hGet : buffers[bid]? with
    | none => rw [hGet] at hRes; cases hRes
    | some b =>
      have hbProp := hBufs b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hGet))
      rw [hGet] at hRes
      cases b with
      | surface _ _ _ _ _ => cases hRes; exact hAcc
      | l2 _ _ _ => cases (except_ite_err_ok hRes).2; exact hbProp
      | dramScratch _ _ _ =>
        cases hRes
        exact ⟨add_mod_zero_of_both hbProp.1 hAcc, hbProp.2⟩
      | subview parent subOff _ _ =>
        exact ih parent (accOff + subOff) _ res (add_mod_zero_of_both hAcc hbProp) hRes

/-- Byte span of a `BufferStorage` entry (physical size for root buffers, logical span for subviews). -/
def storageByteSpan : BufferStorage → Nat
  | .surface _ _ _ sh _ => sh.span
  | .l2 _ bytes _ => bytes
  | .dramScratch _ bytes _ => bytes
  | .subview _ _ sh _ => sh.span

/-- `resolveBufferStorageAux` byte-range containment: whenever every `.subview parent subOff sh _`
    in `buffers` lies within its immediate parent's byte span (`subOff + sh.span ≤ storageByteSpan p`),
    ANY resolved subview chain lies strictly inside its physical root buffer's `[rootBase, rootBase + rootBytes)`! -/
theorem resolveBufferStorageAux_within_parent (buffers : Array BufferStorage)
    (hSubBounds : ∀ b ∈ buffers.toList, match b with
      | .subview parent subOff sh _ =>
        ∃ p, buffers[parent]? = some p ∧ subOff + sh.span ≤ storageByteSpan p
      | _ => True) :
    ∀ fuel bid accOff win res childBytes,
      (∃ b, buffers[bid]? = some b ∧ accOff + childBytes ≤ storageByteSpan b) →
      resolveBufferStorageAux buffers fuel bid accOff win = .ok res →
      match res with
      | .surface _ _ _ bOff _ rootSh => accOff ≤ bOff ∧ bOff + childBytes ≤ rootSh.span
      | .l2 _ bytes => accOff = 0 ∧ childBytes ≤ bytes
      | .dramScratch off bytes => ∃ rootOff, rootOff + accOff ≤ off ∧ off + childBytes ≤ rootOff + bytes := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro bid accOff win res childBytes ⟨b, hGet, hChildLe⟩ hRes
    dsimp only [resolveBufferStorageAux] at hRes
    rw [hGet] at hRes
    have hbMem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hGet)
    cases b with
    | surface _ _ _ _ _ =>
      cases hRes
      exact ⟨Nat.le_refl _, hChildLe⟩
    | l2 _ _ _ =>
      obtain ⟨hZ, hEq⟩ := except_ite_err_ok hRes
      have hZero : accOff = 0 := bne_eq_false_iff_eq.mp hZ
      subst hZero; cases hEq
      exact ⟨rfl, Nat.zero_add childBytes ▸ hChildLe⟩
    | dramScratch rootOff _ _ =>
      cases hRes
      exact ⟨rootOff, Nat.le_refl _, Nat.add_assoc rootOff accOff childBytes ▸ Nat.add_le_add_left hChildLe rootOff⟩
    | subview parent subOff sh sw =>
      obtain ⟨p, hpGet, hSubFit⟩ := hSubBounds (.subview parent subOff sh sw) hbMem
      have hNext : (accOff + subOff) + childBytes ≤ storageByteSpan p := by
        rw [Nat.add_comm accOff subOff, Nat.add_assoc]
        exact Nat.le_trans (Nat.add_le_add_left hChildLe subOff) hSubFit
      have hRec := ih parent (accOff + subOff) _ res childBytes ⟨p, hpGet, hNext⟩ hRes
      cases res with
      | surface _ _ _ _ _ _ => exact ⟨Nat.le_trans (Nat.le_add_right _ _) hRec.1, hRec.2⟩
      | l2 _ _ => exact ⟨(Nat.add_eq_zero_iff.mp hRec.1).1, hRec.2⟩
      | dramScratch _ _ =>
        obtain ⟨rootOff, hLe, hHi⟩ := hRec
        exact ⟨rootOff, Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hLe, hHi⟩

/-- End-to-end subview containment for `resolveBufferStorage`: for any `BufferId` in `buffers`
    whose local subviews fit within their immediate parents, `resolveBufferStorage buffers bid = .ok res`
    guarantees `[bOff, bOff + storageByteSpan buffers[bid])` lies strictly within its physical root buffer! -/
theorem resolveBufferStorage_within_parent (buffers : Array BufferStorage)
    (hSubBounds : ∀ b ∈ buffers.toList, match b with
      | .subview parent subOff sh _ =>
        ∃ p, buffers[parent]? = some p ∧ subOff + sh.span ≤ storageByteSpan p
      | _ => True)
    (bid : BufferId) (hBid : bid < buffers.size) (res : ResolvedStorage)
    (hRes : resolveBufferStorage buffers bid = .ok res) :
    match res with
    | .surface _ _ _ bOff _ rootSh => bOff + storageByteSpan buffers[bid] ≤ rootSh.span
    | .l2 _ bytes => storageByteSpan buffers[bid] ≤ bytes
    | .dramScratch off bytes => ∃ rootOff, rootOff ≤ off ∧ off + storageByteSpan buffers[bid] ≤ rootOff + bytes := by
  have hAux := resolveBufferStorageAux_within_parent buffers hSubBounds
    (buffers.size + 1) bid 0 {} res (storageByteSpan buffers[bid])
    ⟨buffers[bid], Array.getElem?_eq_getElem hBid, Nat.le_of_eq (Nat.zero_add _)⟩ hRes
  cases res with
  | surface _ _ _ _ _ _ => exact hAux.2
  | l2 _ _ => exact hAux.2
  | dramScratch _ _ => exact hAux

/-- Any `.l2` resolution from `resolveBufferStorageAux` forces accumulated subview offset `= 0`. -/
theorem resolveBufferStorageAux_l2_zero_offset (buffers : Array BufferStorage) :
    ∀ fuel bid accOff win base bytes,
      resolveBufferStorageAux buffers fuel bid accOff win = .ok (.l2 base bytes) →
      accOff = 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f ih =>
    intro bid accOff win base bytes h
    dsimp only [resolveBufferStorageAux] at h
    cases hGet : buffers[bid]? with
    | none => rw [hGet] at h; cases h
    | some b =>
      rw [hGet] at h
      cases b with
      | surface _ _ _ _ _ | dramScratch _ _ _ => cases h
      | l2 _ _ _ => exact bne_eq_false_iff_eq.mp (except_ite_err_ok h).1
      | subview parent subOff _ _ =>
        exact (Nat.add_eq_zero_iff.mp (ih parent (accOff + subOff) _ base bytes h)).1

private abbrev slotAlignedBounded (bound : Nat) (s : OutputSlot) : Prop :=
  s.byteOffset % 64 = 0 ∧ s.byteSize % 64 = 0 ∧
  s.rowStride % 64 = 0 ∧ s.planeStride % 64 = 0 ∧
  s.batchStride % 64 = 0 ∧
  s.byteOffset + s.byteSize ≤ bound

private theorem ite_bool_cases {α : Type} {c : Bool} {t f r : α}
    (h : (if c = true then t else f) = r) :
    (c = true ∧ t = r) ∨ (c = false ∧ f = r) := by
  cases c with | true => exact Or.inl ⟨rfl, h⟩ | false => exact Or.inr ⟨rfl, h⟩

private theorem slot_push_inv {acc : Array OutputSlot} {packOffset : Nat}
    {nm : String} {sh : Shape4D} {sz rSt pSt bSt : Nat}
    (hOff64 : packOffset % 64 = 0)
    (hSum : packOffset = acc.foldl (fun a s => a + s.byteSize) 0)
    (hPrev : ∀ k (hk : k < acc.size), slotAlignedBounded packOffset acc[k])
    (hPair : ∀ a b (ha : a < acc.size) (hb : b < acc.size), a < b →
      acc[a].byteOffset + acc[a].byteSize ≤ acc[b].byteOffset)
    (hSz64 : sz % 64 = 0) (hr64 : rSt % 64 = 0) (hp64 : pSt % 64 = 0) (hb64 : bSt % 64 = 0) :
    let slot : OutputSlot := {
      name := nm, shape := sh, byteOffset := packOffset, byteSize := sz,
      rowStride := rSt, planeStride := pSt, batchStride := bSt
    }
    (packOffset + sz) % 64 = 0 ∧
    packOffset + sz = (acc.push slot).foldl (fun a s => a + s.byteSize) 0 ∧
    (∀ k (hk : k < (acc.push slot).size), slotAlignedBounded (packOffset + sz) (acc.push slot)[k]) ∧
    (∀ a b (ha : a < (acc.push slot).size) (hb : b < (acc.push slot).size), a < b →
      (acc.push slot)[a].byteOffset + (acc.push slot)[a].byteSize ≤ (acc.push slot)[b].byteOffset) := by
  intro slot
  refine ⟨add_mod_zero_of_both hOff64 hSz64, by rw [Array.foldl_push, ← hSum],
    fun idx hk => ?_, fun a b ha hb hab => ?_⟩
  · by_cases hkl : idx < acc.size
    · rw [Array.getElem_push_lt hkl]
      have hp := hPrev idx hkl
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
             Nat.le_trans hp.2.2.2.2.2 (Nat.le_add_right _ _)⟩
    · rw [Array.size_push] at hk
      have hkEq : idx = acc.size := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkl)
      subst hkEq
      rw [Array.getElem_push_eq]
      exact ⟨hOff64, hSz64, hr64, hp64, hb64, Nat.le_refl _⟩
  · by_cases hbl : b < acc.size
    · have hal : a < acc.size := Nat.lt_trans hab hbl
      rw [Array.getElem_push_lt hal, Array.getElem_push_lt hbl]
      exact hPair a b hal hbl hab
    · rw [Array.size_push] at hb
      have hbEq : b = acc.size := Nat.le_antisymm (Nat.le_of_lt_succ hb) (Nat.le_of_not_lt hbl)
      subst hbEq
      rw [Array.getElem_push_lt hab, Array.getElem_push_eq]
      exact (hPrev a hab).2.2.2.2.2

/-- Core invariant of `packOutputSlots.go`:
    every packed `OutputSlot` is 64B-aligned (`byteOffset`, `byteSize`, `rowStride`, `planeStride`,
    `batchStride`), lies strictly inside `[0, totalBytes)`, and all packed slots are pairwise
    disjoint (`slots[i].byteOffset + slots[i].byteSize ≤ slots[j].byteOffset` for `i < j`). -/
private theorem packOutputSlots_go_spec (shapes : Array Shape4D) (names : Array String) :
    ∀ rem i packOffset (acc : Array OutputSlot),
      i + rem = shapes.size →
      acc.size = i →
      packOffset % 64 = 0 →
      packOffset = acc.foldl (fun a s => a + s.byteSize) 0 →
      (∀ k (hk : k < acc.size), slotAlignedBounded packOffset acc[k]) →
      (∀ a b (ha : a < acc.size) (hb : b < acc.size), a < b →
        acc[a].byteOffset + acc[a].byteSize ≤ acc[b].byteOffset) →
      let res := packOutputSlots.go shapes names i packOffset acc
      res.1.size = shapes.size ∧
      res.2 % 64 = 0 ∧
      res.2 = res.1.foldl (fun a s => a + s.byteSize) 0 ∧
      (∀ k (hk : k < res.1.size), slotAlignedBounded res.2 res.1[k]) ∧
      (∀ a b (ha : a < res.1.size) (hb : b < res.1.size), a < b →
        res.1[a].byteOffset + res.1[a].byteSize ≤ res.1[b].byteOffset) := by
  intro rem
  induction rem with
  | zero =>
    intro i packOffset acc hrem hsz hOff64 hSum hPrev hPair
    subst hrem
    have hEq : packOutputSlots.go shapes names shapes.size packOffset acc = (acc, packOffset) := by
      rw [packOutputSlots.go, dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
    rw [hEq]; exact ⟨hsz, hOff64, hSum, hPrev, hPair⟩
  | succ r ih =>
    intro i packOffset acc hrem hsz hOff64 hSum hPrev hPair
    have hlt : i < shapes.size := hrem ▸ Nat.lt_add_of_pos_right (Nat.succ_pos r)
    let sh := shapes[i]
    let rSt := alignUp (2 * sh.w) dmaLineBytes
    let pSt := sh.h * rSt
    let bSt := sh.c * pSt
    let sz := alignUp (sh.n * bSt) dmaLineBytes
    let nm := names.getD i (if shapes.size == 1 then "y" else s!"y{i}")
    let slot : OutputSlot := {
      name := nm, shape := sh, byteOffset := packOffset, byteSize := sz,
      rowStride := rSt, planeStride := pSt, batchStride := bSt
    }
    have hEq : packOutputSlots.go shapes names i packOffset acc =
        packOutputSlots.go shapes names (i + 1) (packOffset + sz) (acc.push slot) := by
      rw [packOutputSlots.go, dite_eq_left_of_eq_true (eq_true hlt)]
    rw [hEq]
    have hr64 : rSt % 64 = 0 := alignUp_dvd_64 _
    have hp64 : pSt % 64 = 0 := mul_mod_zero_of_right hr64
    have hb64 : bSt % 64 = 0 := mul_mod_zero_of_right hp64
    have hStep := slot_push_inv (nm := nm) (sh := sh) (sz := sz) hOff64 hSum hPrev hPair (alignUp_dvd_64 _) hr64 hp64 hb64
    exact ih (i + 1) (packOffset + sz) (acc.push slot) ((Nat.succ_add_eq_add_succ i r).trans hrem)
      ((Array.size_push _).trans (congrArg (· + 1) hsz))
      hStep.1 hStep.2.1 hStep.2.2.1 hStep.2.2.2

/-- Packed multi-output soundness: every `OutputSlot` returned by `packOutputSlots` is 64B-aligned,
    strictly within `[0, totalBytes)`, and pairwise disjoint across all logical outputs! -/
theorem packOutputSlots_sound (shapes : Array Shape4D) (names : Array String) :
    let (slots, totalBytes) := packOutputSlots shapes names
    slots.size = shapes.size ∧
    totalBytes % 64 = 0 ∧
    (∀ k (hk : k < slots.size),
      slots[k].byteOffset % 64 = 0 ∧ slots[k].byteSize % 64 = 0 ∧
      slots[k].rowStride % 64 = 0 ∧ slots[k].planeStride % 64 = 0 ∧
      slots[k].batchStride % 64 = 0 ∧
      slots[k].byteOffset + slots[k].byteSize ≤ totalBytes) ∧
    (∀ a b (ha : a < slots.size) (hb : b < slots.size), a < b →
      slots[a].byteOffset + slots[a].byteSize ≤ slots[b].byteOffset) := by
  have h := packOutputSlots_go_spec shapes names shapes.size 0 0 (Array.mkEmpty shapes.size)
    (Nat.zero_add _) rfl rfl rfl (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (fun _ _ ha => False.elim (Nat.not_lt_zero _ ha))
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `packOutputSlots` total packed bytes equals the exact sum of `slot.byteSize` across all slots. -/
theorem packOutputSlots_total_eq_sum (shapes : Array Shape4D) (names : Array String) :
    let (slots, totalBytes) := packOutputSlots shapes names
    totalBytes = slots.foldl (fun acc s => acc + s.byteSize) 0 :=
  (packOutputSlots_go_spec shapes names shapes.size 0 0 (Array.mkEmpty shapes.size)
    (Nat.zero_add _) rfl rfl rfl (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (fun _ _ ha => False.elim (Nat.not_lt_zero _ ha))).2.2.1

/-- Every packed output slot fits strictly inside `hwxOutShape.span` for BOTH homogeneous and
    heterogeneous multi-output packing in `computeHwxOutShape`! -/
theorem computeHwxOutShape_span_covers_packed (outSlots : Array OutputSlot) (packOffset : Nat)
    (hwxShape : Shape4D) (isHomog : Bool)
    (hNonEmpty : outSlots.size > 0)
    (hOff64 : packOffset % 64 = 0)
    (hTotal : packOffset = outSlots.foldl (fun acc s => acc + s.byteSize) 0)
    (hSlots : ∀ k (hk : k < outSlots.size), outSlots[k].byteSize = outSlots[k].shape.span)
    (hOk : computeHwxOutShape outSlots packOffset = .ok (hwxShape, isHomog)) :
    packOffset ≤ hwxShape.span := by
  rcases ite_bool_cases hOk with ⟨h1, hOk'⟩ | ⟨_, hOk1⟩
  · clear hOk
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hOk')
    have hArr := array_eq_singleton_of_size_one (beq_iff_eq.mp h1) (Array.getElem?_eq_getElem hNonEmpty)
    rw [hTotal, getElem!_pos outSlots 0 hNonEmpty, ← hSlots 0 hNonEmpty]
    conv => lhs; rw [hArr]
    rw [← Array.foldl_toList]
    exact Nat.le_of_eq (Nat.zero_add _)
  · clear hOk
    rcases ite_bool_cases hOk1 with ⟨hHom, hOk2⟩ | ⟨_, hOk2⟩
    · clear hOk1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hOk2)
      have hAll := Array.all_eq_true.mp (Bool.and_eq_true_iff.mp hHom).1
      have hFold : ∀ (l : List OutputSlot) (a : Nat),
          (∀ s ∈ l, s.byteSize = s.shape.c * outSlots[0]!.shape.planeStride) →
          l.foldl (fun acc s => acc + s.byteSize) (a * outSlots[0]!.shape.planeStride) =
          (l.foldl (fun acc s => acc + s.shape.c) a) * outSlots[0]!.shape.planeStride := by
        intro l; induction l with
        | nil => exact fun _ _ => rfl
        | cons s _ ih => intro a hm; simp only [List.foldl_cons, hm s List.mem_cons_self, ← Nat.add_mul]; exact ih _ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      have hFull := hFold outSlots.toList 0 fun s hs => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        have hi' : i < outSlots.size := Array.length_toList ▸ hi
        have hm := Bool.and_eq_true_iff.mp (hAll i hi'); have hm1 := Bool.and_eq_true_iff.mp hm.1
        rw [Array.getElem_toList, hSlots i hi']
        unfold Shape4D.span Shape4D.batchStride Shape4D.planeStride Shape4D.rowStride
        rw [beq_iff_eq.mp hm1.1, beq_iff_eq.mp hm1.2, beq_iff_eq.mp hm.2, Nat.one_mul]
      rw [Nat.zero_mul, Array.foldl_toList, Array.foldl_toList] at hFull
      rw [hTotal, hFull]; unfold Shape4D.span Shape4D.batchStride Shape4D.planeStride Shape4D.rowStride
      rw [Nat.one_mul]; exact Nat.le_refl _
    · clear hOk1; dsimp only at hOk2
      generalize hCh : (if packOffset / dmaLineBytes ≤ 65535 then (packOffset / dmaLineBytes, 1)
        else let hp := (packOffset / dmaLineBytes + 65534) / 65535
             ((packOffset / dmaLineBytes + hp - 1) / hp, hp)) = ch at hOk2
      obtain ⟨_, hOk3⟩ := except_ite_err_ok hOk2; clear hOk2
      obtain ⟨rfl, _⟩ := Prod.mk.inj hOk3
      have hPackEq : (packOffset / 64) * 64 = packOffset := by
        rw [← Nat.add_zero ((packOffset / 64) * 64), ← hOff64, Nat.div_add_mod']
      unfold Shape4D.span Shape4D.batchStride Shape4D.planeStride Shape4D.rowStride
      rw [show alignUp (2 * 32) dmaLineBytes = 64 from rfl, Nat.one_mul]
      by_cases hSmall : packOffset / dmaLineBytes ≤ 65535
      · simp only [hSmall, ↓reduceIte] at hCh; subst hCh; rw [Nat.one_mul]; exact Nat.le_of_eq hPackEq.symm
      · simp only [hSmall, ↓reduceIte] at hCh; subst hCh
        let totalLines := packOffset / 64
        let hp := (totalLines + 65534) / 65535
        have hHpPos : hp > 0 := Nat.div_pos (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hSmall)) (Nat.le_add_right _ _)) (Nat.zero_lt_succ _)
        have hGe : totalLines ≤ ((totalLines + hp - 1) / hp) * hp :=
          Nat.le_of_add_le_add_right (b := (totalLines + hp - 1) % hp)
            ((Nat.div_add_mod' (totalLines + hp - 1) hp).symm ▸ Nat.add_sub_assoc hHpPos totalLines ▸
              Nat.add_le_add_left (Nat.le_sub_one_of_lt (Nat.mod_lt (totalLines + hp - 1) hHpPos)) totalLines)
        rw [← Nat.mul_assoc]; exact Nat.le_trans (Nat.le_of_eq hPackEq.symm) (Nat.mul_le_mul_right 64 hGe)

-- ============================================================================
-- 2C. Temp Staging Non-Overlap (`placeTempBuffers`)
-- ============================================================================

/-- Convert `(sizes, offs)` from `placeTempBuffers` into the list of placed temp `Range`s. -/
def tempRangesOf : List Nat → List Nat → List Range
  | sz :: szs, off :: offs => { base := off, bytes := alignUp sz dmaLineBytes } :: tempRangesOf szs offs
  | _, _ => []

private theorem findFreeOffset_spec {occupied : List Range} {bytes cap off : Nat}
    (h : findFreeOffset occupied bytes cap = some off) :
    (off = 0 ∨ ∃ r ∈ occupied, off = r.hi) ∧
    off + bytes ≤ cap ∧
    ∀ r ∈ occupied, Apart r { base := off, bytes := bytes } := by
  unfold findFreeOffset at h; dsimp only at h
  generalize hv : (0 :: occupied.map Range.hi).filter (fun o =>
    decide (o + bytes ≤ cap) &&
    occupied.all (fun r => decide (Apart r { base := o, bytes := bytes }))) = valid at h
  cases valid with
  | nil => cases h
  | cons first rest =>
    obtain rfl := Option.some.inj h
    have hpred : ∀ x ∈ first :: rest,
        (x = 0 ∨ ∃ r ∈ occupied, x = r.hi) ∧
        x + bytes ≤ cap ∧ ∀ r ∈ occupied, Apart r { base := x, bytes := bytes } := by
      intro x hx; rw [← hv, List.mem_filter] at hx
      have hcond := hx.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
      exact ⟨(List.mem_cons.mp hx.1).elim Or.inl (fun hm => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm; exact Or.inr ⟨r, hr, rfl⟩),
             hcond.1, hcond.2⟩
    exact foldl_min_preserves (hpred first List.mem_cons_self) (fun x hx => hpred x (List.mem_cons_of_mem _ hx))

/-- `findFreeOffset` always returns a 64B-aligned offset when all occupied ranges have 64B-aligned ends. -/
theorem findFreeOffset_dvd_64 (occupied : List Range) (bytes cap off : Nat)
    (hOcc : ∀ r ∈ occupied, r.hi % 64 = 0)
    (hFind : findFreeOffset occupied bytes cap = some off) :
    off % 64 = 0 :=
  (findFreeOffset_spec hFind).1.elim (fun h => by rw [h]) fun ⟨r, hr, h⟩ => h ▸ hOcc r hr

private theorem placeTempBuffers_cons_some {occupied : List Range} {sz : Nat} {rest offs : List Nat}
    (h : placeTempBuffers occupied (sz :: rest) = some offs) :
    ∃ off restOffs,
      findFreeOffset occupied (alignUp sz dmaLineBytes) l2CapacityBytes = some off ∧
      placeTempBuffers ({ base := off, bytes := alignUp sz dmaLineBytes } :: occupied) rest = some restOffs ∧
      offs = off :: restOffs := by
  dsimp only [placeTempBuffers] at h
  cases hFind : findFreeOffset occupied (alignUp sz dmaLineBytes) l2CapacityBytes with
  | none => rw [hFind] at h; cases h
  | some off =>
    rw [hFind] at h; dsimp only at h
    cases hRest : placeTempBuffers ({ base := off, bytes := alignUp sz dmaLineBytes } :: occupied) rest with
    | none => rw [hRest] at h; cases h
    | some restOffs => rw [hRest] at h; exact ⟨off, restOffs, rfl, hRest, (Option.some.inj h).symm⟩

/-- Complete temp staging soundness for `placeTempBuffers`:
    whenever `placeTempBuffers occupied sizes = some offs`:
    1. `offs.length = sizes.length`,
    2. every temp staging range lies strictly within `[0, l2CapacityBytes)`,
    3. every temp staging range is disjoint (`Apart`) from EVERY live L2 range in `occupied`,
    4. all temp staging ranges at the task are pairwise disjoint (`Pairwise Apart`)! -/
theorem placeTempBuffers_sound (occupied : List Range) (sizes offs : List Nat)
    (hOk : placeTempBuffers occupied sizes = some offs) :
    offs.length = sizes.length ∧
    (∀ tr ∈ tempRangesOf sizes offs, tr.hi ≤ l2CapacityBytes) ∧
    (∀ tr ∈ tempRangesOf sizes offs, ∀ r ∈ occupied, Apart r tr) ∧
    (tempRangesOf sizes offs).Pairwise Apart := by
  induction sizes generalizing occupied offs with
  | nil => cases hOk; exact ⟨rfl, (fun _ h => False.elim (List.not_mem_nil h)), (fun _ h => False.elim (List.not_mem_nil h)), .nil⟩
  | cons sz rest ih =>
    obtain ⟨off, restOffs, hFind, hRest, rfl⟩ := placeTempBuffers_cons_some hOk
    have hFirst := (findFreeOffset_spec hFind).2
    have hRec := ih ({ base := off, bytes := alignUp sz dmaLineBytes } :: occupied) restOffs hRest
    exact ⟨congrArg (· + 1) hRec.1,
      fun tr htr => (List.mem_cons.mp htr).elim (· ▸ hFirst.1) (hRec.2.1 tr),
      fun tr htr r hr => (List.mem_cons.mp htr).elim (· ▸ hFirst.2 r hr) (fun hm => hRec.2.2.1 tr hm r (List.mem_cons_of_mem _ hr)),
      List.Pairwise.cons (fun tr htr => hRec.2.2.1 tr htr _ List.mem_cons_self) hRec.2.2.2⟩

/-- 64-byte alignment of `placeTempBuffers`: if all live L2 ranges in `occupied` have 64B-aligned
    ends, then every temp buffer range returned by `placeTempBuffers` has 64B-aligned `base` and `hi`. -/
theorem placeTempBuffers_aligned_64 (occupied : List Range) (sizes offs : List Nat)
    (hOcc : ∀ r ∈ occupied, r.hi % 64 = 0)
    (hOk : placeTempBuffers occupied sizes = some offs) :
    ∀ tr ∈ tempRangesOf sizes offs, tr.base % 64 = 0 ∧ tr.hi % 64 = 0 := by
  induction sizes generalizing occupied offs with
  | nil => cases hOk; exact fun _ h => False.elim (List.not_mem_nil h)
  | cons sz rest ih =>
    obtain ⟨off, restOffs, hFind, hRest, rfl⟩ := placeTempBuffers_cons_some hOk
    have hOff64 := findFreeOffset_dvd_64 occupied (alignUp sz dmaLineBytes) l2CapacityBytes off hOcc hFind
    have hHi64 : ({ base := off, bytes := alignUp sz dmaLineBytes } : Range).hi % 64 = 0 :=
      add_mod_zero_of_both hOff64 (alignUp_dvd_64 sz)
    have hRec := ih _ restOffs (fun r hr => (List.mem_cons.mp hr).elim (· ▸ hHi64) (hOcc r)) hRest
    exact fun tr htr => (List.mem_cons.mp htr).elim (· ▸ ⟨hOff64, hHi64⟩) (hRec tr)

/-- Combined live-L2 + temp-staging packing soundness: if `occupied` is `Packed l2CapacityBytes`,
    then `tempRangesOf sizes offs ++ occupied` is ALSO `Packed l2CapacityBytes`! -/
theorem placeTempBuffers_packed (occupied : List Range) (sizes offs : List Nat)
    (hPack : Packed l2CapacityBytes occupied)
    (hOk : placeTempBuffers occupied sizes = some offs) :
    Packed l2CapacityBytes (tempRangesOf sizes offs ++ occupied) := by
  have hS := placeTempBuffers_sound occupied sizes offs hOk
  exact ⟨List.pairwise_append.mpr ⟨hS.2.2.2, hPack.1, fun tr htr r hr => (hS.2.2.1 tr htr r hr).symm⟩,
         fun r hr => (List.mem_append.mp hr).elim (hS.2.1 r) (hPack.2 r)⟩

-- ============================================================================
-- 2D. L2 & BAR 3 Scratch Allocators (`allocateL2Buffers`, `allocateScratchBuffers`)
-- ============================================================================

/-- `allocateL2Buffers` (called directly by `planMemory`) preserves 64B alignment of every
    L2 placement whenever every `LiveBuf` has 64B-aligned size (e.g. `l2ResidentBytes4D`). -/
theorem allocateL2Buffers_aligned_64 (liveBufs : List LiveBuf)
    (h64 : ∀ b ∈ liveBufs, b.bytes % 64 = 0) :
    ∀ p ∈ allocateL2Buffers liveBufs, p.base % 64 = 0 ∧ p.hi % 64 = 0 :=
  allocate_dvd_64 true liveBufs h64

/-- `allocateScratchBuffers` (called directly by `planMemory`) returns 64B-aligned placements
    and a 64B-aligned total `scratchBytes` upper-bounding every placed scratch buffer. -/
theorem allocateScratchBuffers_aligned_and_bounded (dramLiveBufs : List LiveBuf)
    (h64 : ∀ b ∈ dramLiveBufs, b.bytes % 64 = 0) :
    let (placed, scratchBytes) := allocateScratchBuffers dramLiveBufs
    scratchBytes % 64 = 0 ∧
    ∀ p ∈ placed, p.base % 64 = 0 ∧ p.hi % 64 = 0 ∧ p.hi ≤ scratchBytes := by
  have hAlign := allocate_dvd_64 true dramLiveBufs h64
  exact ⟨topOf_dvd_64 _ (fun p hp => (hAlign p hp).2),
         fun p hp => ⟨(hAlign p hp).1, (hAlign p hp).2, le_topOf hp⟩⟩

-- ============================================================================
-- 2E. Real `validateDonations` Safety Invariants (Directly Connected to `planMemory`)
-- ============================================================================

private abbrev donationValid (inputSurfs : Array SurfaceSpec) (outSlots : Array OutputSlot)
    (hwxOutSpanBytes : Nat) (d : BufferDonation) : Prop :=
  ∃ (hin : d.inputSurfIdx < inputSurfs.size) (hout : d.outputSurfIdx < outSlots.size),
    let inS := inputSurfs[d.inputSurfIdx]
    let outSl := outSlots[d.outputSurfIdx]
    inS.channels.toNat = outSl.shape.c ∧ inS.height.toNat = outSl.shape.h ∧
    inS.width.toNat = outSl.shape.w ∧ inS.n.toNat = outSl.shape.n ∧
    inS.batchStride.toNat * inS.n.toNat = hwxOutSpanBytes ∧
    d.lastReadTask < d.firstWriteTask

private theorem nodup_push_map {α β : Type} (acc : Array α) (d : α) (f : α → β) (seen : List β)
    (hNd : (acc.toList.map f).Nodup) (hSeen : ∀ x ∈ acc.toList, f x ∈ seen) (hNot : f d ∉ seen) :
    ((acc.push d).toList.map f).Nodup := by
  rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
  refine ⟨hNd, List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) .nil, fun a ha b hb hab => ?_⟩
  obtain rfl := List.mem_singleton.mp hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact hNot (hab ▸ hSeen x hx)

private theorem validateDonationsAux_sound
    (inputSurfs : Array SurfaceSpec) (outSlots : Array OutputSlot)
    (hwxOutSpanBytes : Nat) (inSurfBufIds : Array BufferId) (outSurfBufId : BufferId)
    (buffers : Array BufferStorage) (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat)) :
    ∀ (raw : List (Nat × Nat)) (seenIn seenOut : List Nat)
      (acc ds : Array BufferDonation),
      (∀ d ∈ acc.toList, d.inputSurfIdx ∈ seenIn ∧ d.outputSurfIdx ∈ seenOut) →
      (acc.toList.map BufferDonation.inputSurfIdx).Nodup →
      (acc.toList.map BufferDonation.outputSurfIdx).Nodup →
      (∀ d ∈ acc.toList, donationValid inputSurfs outSlots hwxOutSpanBytes d) →
      validateDonationsAux inputSurfs outSlots hwxOutSpanBytes inSurfBufIds outSurfBufId
        buffers machineTasks taskOutSurfIdx seenIn seenOut acc raw = .ok ds →
      ds.size = acc.size + raw.length ∧
      (ds.toList.map BufferDonation.inputSurfIdx).Nodup ∧
      (ds.toList.map BufferDonation.outputSurfIdx).Nodup ∧
      (∀ d ∈ ds.toList, donationValid inputSurfs outSlots hwxOutSpanBytes d) := by
  intro raw
  induction raw with
  | nil =>
    intro _ _ _ _ _ hNdIn hNdOut hAll hOk
    obtain rfl := Except.ok.inj hOk
    exact ⟨rfl, hNdIn, hNdOut, hAll⟩
  | cons pair rest ih =>
    rcases pair with ⟨inIdx, outIdx⟩
    intro seenIn seenOut acc ds hSeen hNdIn hNdOut hAll hOk
    obtain ⟨hBnd, hNotSeenIn, hNotSeenOut, hOk⟩ := except_ite_throw_3 hOk
    obtain ⟨hShapeOk, hSpanOk, hOk⟩ := except_ite_throw_2 hOk
    obtain ⟨⟨lr, fw⟩, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨hOrdOk, hOk⟩ := except_ite_prop_throw_ok hOk
    obtain ⟨hInBnd, hOutBnd⟩ := Bool.or_eq_false_iff.mp hBnd
    have hInLt : inIdx < inputSurfs.size := Nat.lt_of_not_ge (decide_eq_false_iff_not.mp hInBnd)
    have hOutLt : outIdx < outSlots.size := Nat.lt_of_not_ge (decide_eq_false_iff_not.mp hOutBnd)
    have hInNotMem : inIdx ∉ seenIn := fun hm => Bool.noConfusion (hNotSeenIn.symm.trans (List.elem_eq_true_of_mem hm))
    have hOutNotMem : outIdx ∉ seenOut := fun hm => Bool.noConfusion (hNotSeenOut.symm.trans (List.elem_eq_true_of_mem hm))
    rw [getElem!_pos inputSurfs inIdx hInLt, getElem!_pos outSlots outIdx hOutLt] at hShapeOk
    obtain ⟨hSh123, hN⟩ := Bool.or_eq_false_iff.mp hShapeOk
    obtain ⟨hSh12, hW⟩ := Bool.or_eq_false_iff.mp hSh123
    obtain ⟨hC, hH⟩ := Bool.or_eq_false_iff.mp hSh12
    rw [getElem!_pos inputSurfs inIdx hInLt] at hSpanOk
    let d : BufferDonation := {
      inputSurfIdx := inIdx, outputSurfIdx := outIdx,
      inputBuf := inSurfBufIds[inIdx]!, outputBuf := outSurfBufId,
      lastReadTask := lr, firstWriteTask := fw
    }
    have hRec := ih (inIdx :: seenIn) (outIdx :: seenOut) (acc.push d) ds
      (fun x hx => by
        rcases List.mem_append.mp (Array.toList_push ▸ hx) with h | h
        · exact ⟨List.mem_cons_of_mem _ (hSeen x h).1, List.mem_cons_of_mem _ (hSeen x h).2⟩
        · obtain rfl := List.mem_singleton.mp h; exact ⟨List.mem_cons_self, List.mem_cons_self⟩)
      (nodup_push_map acc d BufferDonation.inputSurfIdx seenIn hNdIn (fun x hx => (hSeen x hx).1) hInNotMem)
      (nodup_push_map acc d BufferDonation.outputSurfIdx seenOut hNdOut (fun x hx => (hSeen x hx).2) hOutNotMem)
      (fun x hx => by
        rcases List.mem_append.mp (Array.toList_push ▸ hx) with h | h
        · exact hAll x h
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨hInLt, hOutLt, bne_eq_false_iff_eq.mp hC, bne_eq_false_iff_eq.mp hH,
            bne_eq_false_iff_eq.mp hW, bne_eq_false_iff_eq.mp hN,
            bne_eq_false_iff_eq.mp hSpanOk, Nat.lt_of_not_ge hOrdOk⟩) hOk
    refine ⟨?_, hRec.2.1, hRec.2.2.1, hRec.2.2.2⟩
    rw [Array.size_push] at hRec; rw [List.length_cons, Nat.add_succ, ← Nat.succ_add]; exact hRec.1

/-- Complete soundness of `Vane.Backend.MemoryPlan.validateDonations` (called directly by `planMemory`):
    every accepted `BufferDonation` array satisfies:
    1. non-empty donations forbid packed multi-output (`outSlots.size ≤ 1`),
    2. strictly distinct input and output surface indices (injective, no aliasing),
    3. exact `(c, h, w, n)` shape and output-surface span equality,
    4. strict `lastReadTask < firstWriteTask` separation (forbidding same-task or post-write reads). -/
theorem validateDonations_sound
    (rawDonations : Array (Nat × Nat))
    (inputSurfs : Array SurfaceSpec) (outSlots : Array OutputSlot)
    (hwxOutSpanBytes : Nat) (inSurfBufIds : Array BufferId) (outSurfBufId : BufferId)
    (buffers : Array BufferStorage) (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat))
    (ds : Array BufferDonation)
    (hOk : validateDonations rawDonations inputSurfs outSlots hwxOutSpanBytes
             inSurfBufIds outSurfBufId buffers machineTasks taskOutSurfIdx = .ok ds) :
    ds.size = rawDonations.size ∧
    (ds.size > 0 → outSlots.size ≤ 1) ∧
    (∀ (i j : Nat) (hi : i < ds.size) (hj : j < ds.size), i ≠ j →
      ds[i].inputSurfIdx ≠ ds[j].inputSurfIdx ∧ ds[i].outputSurfIdx ≠ ds[j].outputSurfIdx) ∧
    (∀ d ∈ ds.toList,
      ∃ (hin : d.inputSurfIdx < inputSurfs.size) (hout : d.outputSurfIdx < outSlots.size),
        let inS := inputSurfs[d.inputSurfIdx]
        let outSl := outSlots[d.outputSurfIdx]
        inS.channels.toNat = outSl.shape.c ∧ inS.height.toNat = outSl.shape.h ∧
        inS.width.toNat = outSl.shape.w ∧ inS.n.toNat = outSl.shape.n ∧
        inS.batchStride.toNat * inS.n.toNat = hwxOutSpanBytes ∧
        d.lastReadTask < d.firstWriteTask) := by
  obtain ⟨hNotMulti, hOk⟩ := except_ite_throw_ok hOk
  have hAux := validateDonationsAux_sound inputSurfs outSlots hwxOutSpanBytes inSurfBufIds outSurfBufId
    buffers machineTasks taskOutSurfIdx rawDonations.toList [] [] #[] ds
    (fun _ h => False.elim (List.not_mem_nil h)) .nil .nil
    (fun _ h => False.elim (List.not_mem_nil h)) hOk
  have hSz : ds.size = rawDonations.size := (hAux.1.trans (Nat.zero_add _)).trans Array.length_toList
  refine ⟨hSz, ?_, ?_, hAux.2.2.2⟩
  · intro hPos
    rcases Bool.and_eq_false_iff.mp hNotMulti with hEmp | hNotGt
    · have hSzPos : rawDonations.size > 0 := hSz ▸ hPos
      cases rawDonations with | mk l => cases l with
        | nil => exact False.elim (Nat.lt_irrefl 0 hSzPos)
        | cons _ _ => cases hEmp
    · exact Nat.le_of_not_lt (decide_eq_false_iff_not.mp hNotGt)
  · intro i j hi hj hne
    have hMapNe : ∀ (f : BufferDonation → Nat), (ds.toList.map f).Nodup → f ds[i] ≠ f ds[j] :=
      fun f hnd heq => hne (list_nodup_getElem_inj hnd
        (by rw [List.length_map, Array.length_toList]; exact hi)
        (by rw [List.length_map, Array.length_toList]; exact hj)
        (by simpa only [List.getElem_map, Array.getElem_toList] using heq))
    exact ⟨hMapNe BufferDonation.inputSurfIdx hAux.2.1,
           hMapNe BufferDonation.outputSurfIdx hAux.2.2.1⟩

end Vane.Proofs.MemoryPlan
