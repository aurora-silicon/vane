module

public import Vane.Spec.VaneMachine

public section

/-!
# Surface Serialization & Padding-Irrelevance Bridge (`Vane.Proofs.Elf.Padding`)

Connects `Vane.Spec.Drivers.AneH17` / `Vane.Spec.VaneMachine`'s byte-level surface serialization
(`surfaceToBytes`, `bytesToSurface`, `bytesOfSurface`, `surfaceOfBytes`) to
`Vane.Spec.ConcurrentMachine` (`runProgramConcurrent`) and `Vane.Spec.OnnxGraphSem`
(`surfaceAllActivePresent`):

1. Exact `bytesOfSurface` / `surfaceOfBytes` and `surfaceToBytes` / `bytesToSurface` round-trip
   theorems preserving all populated cells and filling `none` padding cells with `0x0000`.
2. `SurfaceRefines` monotonicity & exact padding irrelevance for `machineMicroStep` and
   `runProgramConcurrent`.
-/

namespace Vane.Proofs.Elf.Padding

open Vane.Hwx
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine

-- ============================================================================
-- 1. ByteArray <-> `List (BitVec 8)` and `surfaceToBytes` / `bytesToSurface`
-- ============================================================================

theorem bytesToByteArray_byteArrayToBytes (ba : ByteArray) :
    bytesToByteArray (byteArrayToBytes ba) = ba := by
  cases ba with
  | mk data =>
    unfold bytesToByteArray byteArrayToBytes
    congr 1
    apply Array.ext'
    simp only [List.map_map]
    have hfn : ((fun b : BitVec 8 => b.toNat.toUInt8) ∘ (fun b : UInt8 => BitVec.ofNat 8 b.toNat)) = id := by
      funext b
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hfn, List.map_id]

theorem byteArrayToBytes_length (ba : ByteArray) :
    (byteArrayToBytes ba).length = ba.size := by
  unfold byteArrayToBytes
  rw [List.length_map, Array.length_toList, ByteArray.size]

theorem bytesToByteArray_size (bs : List (BitVec 8)) :
    (bytesToByteArray bs).size = bs.length := by
  unfold bytesToByteArray
  simp [ByteArray.size]

theorem bytesOfSurface_size (s : Surface UInt16) :
    (bytesOfSurface s).size = 2 * s.size := by
  unfold bytesOfSurface
  rw [ByteArray.size, Array.size_ofFn]

theorem surfaceToBytes_length (s : Surface UInt16) :
    (surfaceToBytes s).length = 2 * s.size := by
  unfold surfaceToBytes
  rw [byteArrayToBytes_length, bytesOfSurface_size]

theorem u16_lo_hi_reconstruct (w : UInt16) :
    w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8)).toBitVec =
      (w.toBitVec.setWidth 8).setWidth 16 ||| (((w.toBitVec >>> 8).setWidth 8).setWidth 16 <<< 8) := by
    apply BitVec.eq_of_toNat_eq; rfl
  rw [h1]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases hlt : i < 8
  · simp [hi, hlt]
  · have hsub : i - 8 < 8 := by omega
    have hsub16 : i - 8 < 16 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hi, hlt, hsub, hsub16, hadd]

/-- Canonical total FP16 surface obtained by materializing `none` padding cells as `some 0x0000`. -/
def roundTripSurface (s : Surface UInt16) : Surface UInt16 :=
  Array.ofFn (n := s.size) fun i => some (s[i].getD 0x0000)

theorem roundTripSurface_size (s : Surface UInt16) :
    (roundTripSurface s).size = s.size := by
  simp [roundTripSurface]

theorem roundTripSurface_getElem (s : Surface UInt16) (i : Nat) (hi : i < s.size) :
    (roundTripSurface s)[i]'(by rw [roundTripSurface_size]; exact hi) = some ((s[i]'hi).getD 0x0000) := by
  simp [roundTripSurface]

theorem surfaceOfBytes_bytesOfSurface (s : Surface UInt16) :
    surfaceOfBytes (α := UInt16) (bytesOfSurface s) = .ok (roundTripSurface s) := by
  unfold surfaceOfBytes
  rw [bytesOfSurface_size]
  have heven : (2 * s.size % 2 != 0) = false := by
    have : 2 * s.size % 2 = 0 := Nat.mul_mod_right 2 s.size
    simp [this]
  simp only [heven, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply Array.ext
  · simp [roundTripSurface]
  · intro i hi1 hi2
    have hi : i < s.size := by simpa [roundTripSurface] using hi2
    simp only [Array.getElem_ofFn, roundTripSurface, Fp16Codec.ofF16, id]
    have hlo : (bytesOfSurface s).get! (2 * i) = ((s[i]'hi).getD 0x0000).toUInt8 := by
      unfold ByteArray.get! bytesOfSurface
      dsimp only []
      rw [getElem!_pos _ (2 * i) (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn]
      have hdiv : (2 * i) / 2 = i := Nat.mul_div_cancel_left i (by omega : 0 < 2)
      have hmod : ((2 * i) % 2 == 0) = true := by simp [Nat.mul_mod_right]
      simp only [hdiv, hmod, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      cases s[i]'hi <;> rfl
    have hhi : (bytesOfSurface s).get! (2 * i + 1) = (((s[i]'hi).getD 0x0000) >>> 8).toUInt8 := by
      unfold ByteArray.get! bytesOfSurface
      dsimp only []
      rw [getElem!_pos _ (2 * i + 1) (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn]
      have hdiv : (2 * i + 1) / 2 = i := by omega
      have hmod : ((2 * i + 1) % 2 == 0) = false := by
        have : (2 * i + 1) % 2 = 1 := by omega
        simp [this]
      simp only [hdiv, hmod, Bool.false_eq_true, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      cases s[i]'hi <;> rfl
    rw [hlo, hhi, u16_lo_hi_reconstruct]
    rfl

theorem bytesToSurface_surfaceToBytes (s : Surface UInt16) :
    bytesToSurface (surfaceToBytes s) = .ok (roundTripSurface s) := by
  unfold bytesToSurface surfaceToBytes
  rw [bytesToByteArray_byteArrayToBytes]
  exact surfaceOfBytes_bytesOfSurface s

-- ============================================================================
-- 2. `SurfaceRefines` & Padding Irrelevance for Concurrent HWX Execution
-- ============================================================================

/-- `s2` refines `s1`: same cell count, and every populated cell `some u` in `s1` holds the
    exact same `some u` in `s2` (while `none` padding cells in `s1` may hold anything in `s2`). -/
def SurfaceRefines (s1 s2 : Surface UInt16) : Prop :=
  s1.size = s2.size ∧ ∀ i u, s1.getD i none = some u → s2.getD i none = some u

theorem surfaceRefines_refl (s : Surface UInt16) : SurfaceRefines s s :=
  ⟨rfl, fun _ _ h => h⟩

theorem surfaceRefines_roundTripSurface (s : Surface UInt16) :
    SurfaceRefines s (roundTripSurface s) := by
  refine ⟨(roundTripSurface_size s).symm, fun i u h => ?_⟩
  rw [Array.getD_eq_getD_getElem?] at h ⊢
  by_cases hi : i < s.size
  · have hi' : i < (roundTripSurface s).size := by rw [roundTripSurface_size]; exact hi
    rw [Array.getElem?_eq_getElem hi, Option.getD_some] at h
    rw [Array.getElem?_eq_getElem hi', Option.getD_some, roundTripSurface_getElem s i hi, h]
    rfl
  · rw [Array.getElem?_eq_none (by omega)] at h; cases h

/-- Pointwise `SurfaceRefines` across an array of input surfaces. -/
def ArrayRefines (a1 a2 : Array (Surface UInt16)) : Prop :=
  ∃ hsz : a1.size = a2.size, ∀ i (hi : i < a1.size),
    SurfaceRefines (a1[i]'hi) (a2[i]'(hsz ▸ hi))

private theorem allCoords_true_iff (c h w : Nat) (f : Nat → Nat → Nat → Bool) :
    allCoords c h w f = true ↔ ∀ ch y x, ch < c → y < h → x < w → f ch y x = true := by
  unfold allCoords
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro H ch y x hc hh hw; exact H ch hc y hh x hw
  · intro H ch hc y hh x hw; exact H ch y x hc hh hw

private theorem readFn_eq_of_refines {buf1 buf2 : Surface UInt16}
    (href : SurfaceRefines buf1 buf2) {A B C : Nat} (idx : Nat → Nat → Nat → Nat)
    (hall : allCoords A B C (fun a b c =>
      (if a < A ∧ b < B ∧ c < C then buf1.getD (idx a b c) none else none).isSome) = true) :
    (fun a b c => if a < A ∧ b < B ∧ c < C then buf2.getD (idx a b c) none else none) =
    (fun a b c => if a < A ∧ b < B ∧ c < C then buf1.getD (idx a b c) none else none) := by
  funext a b c
  by_cases h : a < A ∧ b < B ∧ c < C
  · simp only [h, and_self, ↓reduceIte]
    have hsome := (allCoords_true_iff A B C _).mp hall a b c h.1 h.2.1 h.2.2
    simp only [h, and_self, ↓reduceIte] at hsome
    cases hv : buf1.getD (idx a b c) none with
    | none => simp [hv] at hsome
    | some u => exact href.2 (idx a b c) u hv
  · simp [h]

private def ProgRefines (p1 p2 : ProgState) : Prop :=
  p1.outputs = p2.outputs ∧ p1.l2 = p2.l2 ∧ p1.scratch = p2.scratch ∧
  ∃ hsz : p1.inputs.size = p2.inputs.size, ∀ i (hi : i < p1.inputs.size),
    (p1.inputs[i]'hi).1 = (p2.inputs[i]'(hsz ▸ hi)).1 ∧
    SurfaceRefines (p1.inputs[i]'hi).2 (p2.inputs[i]'(hsz ▸ hi)).2

private def MicroProgRefines (s1 s2 : MicroProgState) : Prop :=
  ProgRefines s1.prog s2.prog ∧
  s1.src1Buf = s2.src1Buf ∧ s1.src2Buf = s2.src2Buf ∧ s1.resBuf = s2.resBuf

private theorem list_find?_of_refines {α : Type} {l1 l2 : List (α × Surface UInt16)}
    (p : α → Bool) (hlen : l1.length = l2.length)
    (href : ∀ i (hi : i < l1.length),
      (l1[i]'hi).1 = (l2[i]'(hlen ▸ hi)).1 ∧ SurfaceRefines (l1[i]'hi).2 (l2[i]'(hlen ▸ hi)).2) :
    match l1.find? (fun q => p q.1), l2.find? (fun q => p q.1) with
    | none, none => True
    | some x1, some x2 => x1.1 = x2.1 ∧ SurfaceRefines x1.2 x2.2
    | _, _ => False := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => trivial
    | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      have h0 := href 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [List.find?_cons, h0.1]
      cases p a2.1 with
      | true => exact h0
      | false =>
        exact ih (by simp at hlen; omega) (fun i hi => by
          have hi' := href (i + 1) (by simp; omega)
          simpa using hi')

private theorem readBuf_of_refines {p1 p2 : ProgState} (hp : ProgRefines p1 p2)
    (tgt : MemTarget) {buf1 : Surface UInt16} (hr : p1.readBuf tgt = .ok buf1) :
    ∃ buf2, p2.readBuf tgt = .ok buf2 ∧ SurfaceRefines buf1 buf2 := by
  rcases hp with ⟨houts, hl2, hscr, hsz, hin⟩
  cases tgt with
  | inputSurf addr sz =>
    unfold ProgState.readBuf at hr ⊢
    have hlist := list_find?_of_refines (l1 := p1.inputs.toList) (l2 := p2.inputs.toList)
      (fun s => s.sect.addr == addr) (by simp [hsz]) (fun i hi => by
        simpa using hin i (by simpa using hi))
    have hf1 : p1.inputs.find? (fun q => q.1.sect.addr == addr) =
        p1.inputs.toList.find? (fun q => q.1.sect.addr == addr) := by
      cases p1.inputs; simp
    have hf2 : p2.inputs.find? (fun q => q.1.sect.addr == addr) =
        p2.inputs.toList.find? (fun q => q.1.sect.addr == addr) := by
      cases p2.inputs; simp
    dsimp only [] at hr ⊢
    rw [hf1] at hr; rw [hf2]
    cases h1 : p1.inputs.toList.find? (fun q => q.1.sect.addr == addr) with
    | none => simp [h1] at hr
    | some x1 =>
      rw [h1] at hr hlist
      simp only [Except.ok.injEq] at hr; subst hr
      cases h2 : p2.inputs.toList.find? (fun q => q.1.sect.addr == addr) with
      | none => rw [h2] at hlist; exact False.elim hlist
      | some x2 => rw [h2] at hlist; exact ⟨x2.2, rfl, hlist.2⟩
  | outputSurf addr sz =>
    unfold ProgState.readBuf at hr ⊢
    rw [← houts]; exact ⟨buf1, hr, surfaceRefines_refl _⟩
  | l2 =>
    unfold ProgState.readBuf at hr ⊢
    rw [← hl2]; exact ⟨buf1, hr, surfaceRefines_refl _⟩
  | scratch off =>
    unfold ProgState.readBuf at hr ⊢
    rw [← hscr]; exact ⟨buf1, hr, surfaceRefines_refl _⟩

private theorem writeBuf_of_refines {p1 p2 p1' : ProgState} (hp : ProgRefines p1 p2)
    (tgt : MemTarget) (port : MemPort) (c h w : Nat) (val : Nat → Nat → Nat → Option UInt16)
    (hw : p1.writeBuf tgt port c h w val = .ok p1') :
    ∃ p2', p2.writeBuf tgt port c h w val = .ok p2' ∧ ProgRefines p1' p2' := by
  rcases hp with ⟨houts, hl2, hscr, hsz, hin⟩
  unfold ProgState.writeBuf at hw ⊢
  cases tgt with
  | inputSurf _ _ => cases hw
  | outputSurf addr _ =>
    rw [← houts]; by_cases hany : p1.outputs.any (fun q => q.1.sect.addr == addr) = true
    · simp only [hany, ↓reduceIte, Except.ok.injEq] at hw ⊢; subst hw; exact ⟨_, rfl, rfl, hl2, hscr, hsz, hin⟩
    · simp [hany] at hw
  | l2 => simp only [Except.ok.injEq] at hw; subst hw; rw [← hl2]; exact ⟨_, rfl, houts, rfl, hscr, hsz, hin⟩
  | scratch _ => simp only [Except.ok.injEq] at hw; subst hw; rw [← hscr]; exact ⟨_, rfl, houts, hl2, rfl, hsz, hin⟩

private theorem writePeRedBuf_of_refines {p1 p2 p1' : ProgState} (hp : ProgRefines p1 p2)
    (port : PeRedDstPort) (sN sC : Nat) (val : Nat → Nat → Option UInt16)
    (hw : p1.writePeRedBuf port sN sC val = .ok p1') :
    ∃ p2', p2.writePeRedBuf port sN sC val = .ok p2' ∧ ProgRefines p1' p2' := by
  rcases hp with ⟨houts, hl2, hscr, hsz, hin⟩
  unfold ProgState.writePeRedBuf at hw ⊢
  cases h : port.target with
  | inputSurf _ _ => simp [h] at hw
  | outputSurf addr _ =>
    simp only [h] at hw ⊢; rw [← houts]; by_cases hany : p1.outputs.any (fun q => q.1.sect.addr == addr) = true
    · simp only [hany, ↓reduceIte, Except.ok.injEq] at hw ⊢; subst hw; exact ⟨_, rfl, rfl, hl2, hscr, hsz, hin⟩
    · simp [hany] at hw
  | l2 => simp only [h, Except.ok.injEq] at hw ⊢; subst hw; rw [← hl2]; exact ⟨_, rfl, houts, rfl, hscr, hsz, hin⟩
  | scratch _ => simp only [h, Except.ok.injEq] at hw ⊢; subst hw; rw [← hscr]; exact ⟨_, rfl, houts, hl2, rfl, hsz, hin⟩

private theorem writeNeViewBuf_of_refines {p1 p2 p1' : ProgState} (hp : ProgRefines p1 p2)
    (port : NeViewDstPort) (batchN outC h outW : Nat) (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hw : p1.writeNeViewBuf port batchN outC h outW val = .ok p1') :
    ∃ p2', p2.writeNeViewBuf port batchN outC h outW val = .ok p2' ∧ ProgRefines p1' p2' := by
  rcases hp with ⟨houts, hl2, hscr, hsz, hin⟩
  unfold ProgState.writeNeViewBuf at hw ⊢
  cases ht : port.target with
  | inputSurf _ _ => simp [ht] at hw
  | outputSurf addr _ =>
    simp only [ht] at hw ⊢; rw [← houts]; by_cases hany : p1.outputs.any (fun q => q.1.sect.addr == addr) = true
    · simp only [hany, ↓reduceIte, Except.ok.injEq] at hw ⊢; subst hw; exact ⟨_, rfl, rfl, hl2, hscr, hsz, hin⟩
    · simp [hany] at hw
  | l2 => simp only [ht, Except.ok.injEq] at hw ⊢; subst hw; rw [← hl2]; exact ⟨_, rfl, houts, rfl, hscr, hsz, hin⟩
  | scratch _ => simp only [ht, Except.ok.injEq] at hw ⊢; subst hw; rw [← hscr]; exact ⟨_, rfl, houts, hl2, rfl, hsz, hin⟩

private theorem writeNeMatmulBuf_of_refines {p1 p2 p1' : ProgState} (hp : ProgRefines p1 p2)
    (port : NeMatmulDstPort) (b m n : Nat) (val : Nat → Nat → Nat → Option UInt16)
    (hw : p1.writeNeMatmulBuf port b m n val = .ok p1') :
    ∃ p2', p2.writeNeMatmulBuf port b m n val = .ok p2' ∧ ProgRefines p1' p2' := by
  rcases hp with ⟨houts, hl2, hscr, hsz, hin⟩
  unfold ProgState.writeNeMatmulBuf at hw ⊢
  cases ht : port.target with
  | inputSurf _ _ => simp [ht] at hw
  | outputSurf addr _ =>
    simp only [ht] at hw ⊢; rw [← houts]; by_cases hany : p1.outputs.any (fun q => q.1.sect.addr == addr) = true
    · simp only [hany, ↓reduceIte, Except.ok.injEq] at hw ⊢; subst hw; exact ⟨_, rfl, rfl, hl2, hscr, hsz, hin⟩
    · simp [hany] at hw
  | l2 => simp only [ht, Except.ok.injEq] at hw ⊢; subst hw; rw [← hl2]; exact ⟨_, rfl, houts, rfl, hscr, hsz, hin⟩
  | scratch _ => simp only [ht, Except.ok.injEq] at hw ⊢; subst hw; rw [← hscr]; exact ⟨_, rfl, houts, hl2, rfl, hsz, hin⟩

private theorem progRefines_setL2 {p1 p2 : ProgState} (hp : ProgRefines p1 p2) (l2' : Surface UInt16) :
    ProgRefines { p1 with l2 := l2' } { p2 with l2 := l2' } := by
  rcases hp with ⟨houts, _, hscr, hsz, hin⟩
  exact ⟨houts, rfl, hscr, hsz, hin⟩

private theorem microStep_read1_of_refines {s1 s2 s1' : MicroProgState}
    (hs : MicroProgRefines s1 s2) {tgt : MemTarget} {A B C : Nat}
    {idx : Nat → Nat → Nat → Nat} {poison : List L2Range} {t : Nat}
    (hstep :
      (match s1.prog.readBuf tgt with
       | .error _ => Except.error microOpErr
       | .ok srcBuf =>
         let read (a b c : Nat) : Option UInt16 :=
           if a < A ∧ b < B ∧ c < C then srcBuf.getD (idx a b c) none else none
         if !allCoords A B C (fun a b c => (read a b c).isSome) then Except.error microOpErr
         else Except.ok { s1 with
           prog := { s1.prog with l2 := poisonRanges s1.prog.l2 poison }
           src1Buf := fun k => if k == t then some read else s1.src1Buf k }) = Except.ok s1') :
    ∃ s2',
      (match s2.prog.readBuf tgt with
       | .error _ => Except.error microOpErr
       | .ok srcBuf =>
         let read (a b c : Nat) : Option UInt16 :=
           if a < A ∧ b < B ∧ c < C then srcBuf.getD (idx a b c) none else none
         if !allCoords A B C (fun a b c => (read a b c).isSome) then Except.error microOpErr
         else Except.ok { s2 with
           prog := { s2.prog with l2 := poisonRanges s2.prog.l2 poison }
           src1Buf := fun k => if k == t then some read else s2.src1Buf k }) = Except.ok s2' ∧
      MicroProgRefines s1' s2' := by
  cases hr1 : s1.prog.readBuf tgt with
  | error e => simp [hr1] at hstep
  | ok buf1 =>
    rw [hr1] at hstep
    rcases readBuf_of_refines hs.1 tgt hr1 with ⟨buf2, hr2, href⟩
    rw [hr2]
    dsimp only [] at hstep ⊢
    by_cases hall : allCoords A B C (fun a b c =>
        (if a < A ∧ b < B ∧ c < C then buf1.getD (idx a b c) none else none).isSome) = true
    · have hreadEq := readFn_eq_of_refines href idx hall
      have hreadEqAt : ∀ a b c,
          (if a < A ∧ b < B ∧ c < C then buf2.getD (idx a b c) none else none) =
          (if a < A ∧ b < B ∧ c < C then buf1.getD (idx a b c) none else none) :=
        fun a b c => congrFun (congrFun (congrFun hreadEq a) b) c
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hstep
      subst hstep
      simp only [hreadEqAt, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_, hs.2.2.1, hs.2.2.2⟩
      · rw [hs.1.2.1]; exact progRefines_setL2 hs.1 _
      · rw [hs.2.1]
    · have hf : allCoords A B C (fun a b c =>
          (if a < A ∧ b < B ∧ c < C then buf1.getD (idx a b c) none else none).isSome) = false :=
        Bool.eq_false_iff.mpr hall
      rw [hf] at hstep
      cases hstep

private theorem microStep_retire_of_refines {s1 s2 s1' : MicroProgState} (hs : MicroProgRefines s1 s2)
    {tgt : MemTarget} {t : Nat}
    {writeFn : MemTarget → ProgState → (Nat → Nat → Nat → Option UInt16) → Except String ProgState}
    (hwrite : ∀ tg outVal p1', writeFn tg s1.prog outVal = .ok p1' →
      ∃ p2', writeFn tg s2.prog outVal = .ok p2' ∧ ProgRefines p1' p2')
    (hstep : (match tgt with
      | .l2 => Except.ok s1
      | tg => match s1.resBuf t with
        | none => Except.error microOpErr
        | some outVal => match writeFn tg s1.prog outVal with
          | .error _ => Except.error microOpErr
          | .ok prog' => Except.ok { s1 with prog := prog' }) = Except.ok s1') :
    ∃ s2', (match tgt with
      | .l2 => Except.ok s2
      | tg => match s2.resBuf t with
        | none => Except.error microOpErr
        | some outVal => match writeFn tg s2.prog outVal with
          | .error _ => Except.error microOpErr
          | .ok prog' => Except.ok { s2 with prog := prog' }) = Except.ok s2' ∧
      MicroProgRefines s1' s2' := by
  have hnonl2 : ∀ tg,
      (match s1.resBuf t with
        | none => Except.error microOpErr
        | some outVal => match writeFn tg s1.prog outVal with
          | .error _ => Except.error microOpErr
          | .ok prog' => Except.ok { s1 with prog := prog' }) = Except.ok s1' →
      ∃ s2', (match s2.resBuf t with
        | none => Except.error microOpErr
        | some outVal => match writeFn tg s2.prog outVal with
          | .error _ => Except.error microOpErr
          | .ok prog' => Except.ok { s2 with prog := prog' }) = Except.ok s2' ∧
        MicroProgRefines s1' s2' := by
    intro tg hs1
    rw [← hs.2.2.2]
    cases hr : s1.resBuf t with
    | none => simp [hr] at hs1
    | some outVal =>
      simp only [hr] at hs1 ⊢
      cases hw1 : writeFn tg s1.prog outVal with
      | error _ => simp [hw1] at hs1
      | ok p1' =>
        simp only [hw1, Except.ok.injEq] at hs1; subst hs1
        rcases hwrite tg outVal p1' hw1 with ⟨p2', hw2, hpr⟩
        rw [hw2]; exact ⟨_, rfl, hpr, hs.2.1, hs.2.2.1, rfl⟩
  cases tgt with
  | l2 => simp only [Except.ok.injEq] at hstep; subst hstep; exact ⟨s2, rfl, hs⟩
  | inputSurf a b => exact hnonl2 (.inputSurf a b) hstep
  | outputSurf a b => exact hnonl2 (.outputSurf a b) hstep
  | scratch o => exact hnonl2 (.scratch o) hstep

private theorem machineMicroStep_of_refines (ops : Array DecodedTaskOp) (m : MicroOp)
    {s1 s2 s1' : MicroProgState} (hs : MicroProgRefines s1 s2)
    (hstep : machineMicroStep ops m s1 = .ok s1') :
    ∃ s2', machineMicroStep ops m s2 = .ok s2' ∧ MicroProgRefines s1' s2' := by
  unfold machineMicroStep at hstep ⊢
  cases hops : ops[m.task]? with
  | none => simp [hops] at hstep; subst hstep; exact ⟨s2, rfl, hs⟩
  | some op =>
    simp only [hops] at hstep ⊢
    cases m with
    | s1 t =>
      cases op with
      | oneSrc _ _ _ _ _ _ _ _ | twoSrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | peReduce _ _ _ _ _ _ _ _ _ _
      | neChannelReduce _ _ _ _ _ _ _ _ | neView _ _ _ _ _ _ _ _ _ =>
        exact microStep_read1_of_refines hs hstep
      | neMatmul b m k n _ kern src _ srcStage? _ =>
        dsimp only [] at hstep ⊢
        cases hk1 : s1.prog.readBuf kern.target with
        | error e => simp [hk1] at hstep
        | ok kbuf1 =>
          rw [hk1] at hstep
          rcases readBuf_of_refines hs.1 kern.target hk1 with ⟨kbuf2, hk2, hkref⟩
          rw [hk2]
          dsimp only [] at hstep ⊢
          by_cases hallA : allCoords b m k (fun bi mi ki =>
              (if bi < b ∧ mi < m ∧ ki < k then kbuf1.getD (kern.offset bi mi ki / 2) none else none).isSome) = true
          · have hAEq := readFn_eq_of_refines hkref (fun bi mi ki => kern.offset bi mi ki / 2) hallA
            have hAEqAt : ∀ bi mi ki,
                (if bi < b ∧ mi < m ∧ ki < k then kbuf2.getD (kern.offset bi mi ki / 2) none else none) =
                (if bi < b ∧ mi < m ∧ ki < k then kbuf1.getD (kern.offset bi mi ki / 2) none else none) :=
              fun bi mi ki => congrFun (congrFun (congrFun hAEq bi) mi) ki
            simp only [hallA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            simp only [hAEqAt, hallA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hb1 : s1.prog.readBuf src.target with
            | error e => simp [hb1] at hstep
            | ok sbuf1 =>
              rw [hb1] at hstep
              rcases readBuf_of_refines hs.1 src.target hb1 with ⟨sbuf2, hb2, hsref⟩
              rw [hb2]
              dsimp only [] at hstep ⊢
              by_cases hallB : allCoords b k n (fun bi ki ni =>
                  (if bi < b ∧ ki < k ∧ ni < n then sbuf1.getD (src.offset bi ki ni / 2) none else none).isSome) = true
              · have hBEq := readFn_eq_of_refines hsref (fun bi ki ni => src.offset bi ki ni / 2) hallB
                have hBEqAt : ∀ bi ki ni,
                    (if bi < b ∧ ki < k ∧ ni < n then sbuf2.getD (src.offset bi ki ni / 2) none else none) =
                    (if bi < b ∧ ki < k ∧ ni < n then sbuf1.getD (src.offset bi ki ni / 2) none else none) :=
                  fun bi ki ni => congrFun (congrFun (congrFun hBEq bi) ki) ni
                simp only [hallB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hstep
                subst hstep
                simp only [hBEqAt, hallB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                refine ⟨_, rfl, ?_, ?_, ?_, hs.2.2.2⟩
                · rw [hs.1.2.1]; exact progRefines_setL2 hs.1 _
                · rw [hs.2.1]
                · rw [hs.2.2.1]
              · have hf : allCoords b k n (fun bi ki ni =>
                    (if bi < b ∧ ki < k ∧ ni < n then sbuf1.getD (src.offset bi ki ni / 2) none else none).isSome) = false :=
                  Bool.eq_false_iff.mpr hallB
                rw [hf] at hstep; cases hstep
          · have hf : allCoords b m k (fun bi mi ki =>
                (if bi < b ∧ mi < m ∧ ki < k then kbuf1.getD (kern.offset bi mi ki / 2) none else none).isSome) = false :=
              Bool.eq_false_iff.mpr hallA
            rw [hf] at hstep; cases hstep
    | s2 t =>
      cases op with
      | twoSrc c h w _ _ _ c2 h2 w2 _ src2 _ _ src2Stage? _ _ =>
        dsimp only [] at hstep ⊢
        cases hr1 : s1.prog.readBuf src2.target with
        | error e => simp [hr1] at hstep
        | ok buf1 =>
          rw [hr1] at hstep
          rcases readBuf_of_refines hs.1 src2.target hr1 with ⟨buf2, hr2, href⟩
          rw [hr2]
          dsimp only [] at hstep ⊢
          by_cases hall : allCoords c h w (fun ch y x =>
              (if ch < c ∧ y < h ∧ x < w then buf1.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none else none).isSome) = true
          · have hEq := readFn_eq_of_refines href (fun ch y x => src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) hall
            have hEqAt : ∀ ch y x,
                (if ch < c ∧ y < h ∧ x < w then buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none else none) =
                (if ch < c ∧ y < h ∧ x < w then buf1.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none else none) :=
              fun ch y x => congrFun (congrFun (congrFun hEq ch) y) x
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hstep
            subst hstep
            simp only [hEqAt, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, rfl, ?_, hs.2.1, ?_, hs.2.2.2⟩
            · rw [hs.1.2.1]; exact progRefines_setL2 hs.1 _
            · rw [hs.2.2.1]
          · have hf : allCoords c h w (fun ch y x =>
                (if ch < c ∧ y < h ∧ x < w then buf1.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none else none).isSome) = false :=
              Bool.eq_false_iff.mpr hall
            rw [hf] at hstep; cases hstep
      | oneSrc _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | peReduce _ _ _ _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ _ _ _
      | neView _ _ _ _ _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ =>
        dsimp only [] at hstep ⊢
        simp only [Except.ok.injEq] at hstep; subst hstep; exact ⟨s2, rfl, hs⟩
    | c t =>
      cases op with
      | oneSrc _ _ _ _ dst _ dstStage? _
      | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ dstStage? _ _
      | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ dstStage?
      | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ dstStage?
      | peReduce _ _ _ _ _ _ _ dst _ dstStage?
      | neChannelReduce _ _ _ _ _ dst _ dstStage?
      | neView _ _ _ _ _ _ dst _ dstStage? =>
        dsimp only [] at hstep ⊢
        rw [← hs.2.1]
        cases hb : s1.src1Buf t with
        | none => simp [hb] at hstep
        | some read =>
          simp only [hb] at hstep ⊢
          cases hd : dst.target with
          | l2 =>
            simp only [hd, Except.ok.injEq] at hstep ⊢; subst hstep
            rw [← hs.1.2.1]; exact ⟨_, rfl, progRefines_setL2 hs.1 _, rfl, hs.2.2.1, hs.2.2.2⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [hd, Except.ok.injEq] at hstep ⊢; subst hstep
            rw [← hs.1.2.1, ← hs.2.2.2]
            exact ⟨_, rfl, progRefines_setL2 hs.1 _, rfl, hs.2.2.1, rfl⟩
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ dst _ _ dstStage? _
      | neMatmul _ _ _ _ _ _ _ dst _ dstStage? =>
        dsimp only [] at hstep ⊢
        rw [← hs.2.1, ← hs.2.2.1]
        cases hb1 : s1.src1Buf t <;> cases hb2 : s1.src2Buf t <;> simp only [hb1, hb2] at hstep ⊢
        · cases hstep
        · cases hstep
        · cases hstep
        · cases hd : dst.target with
          | l2 =>
            simp only [hd, Except.ok.injEq] at hstep ⊢; subst hstep
            rw [← hs.1.2.1]; exact ⟨_, rfl, progRefines_setL2 hs.1 _, rfl, rfl, hs.2.2.2⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [hd, Except.ok.injEq] at hstep ⊢; subst hstep
            rw [← hs.1.2.1, ← hs.2.2.2]
            exact ⟨_, rfl, progRefines_setL2 hs.1 _, rfl, rfl, rfl⟩
    | r t =>
      cases op with
      | oneSrc c h w _ dst _ _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun tg p ov => p.writeBuf tg dst.port c h w ov)
          hs (fun tg outVal _ hw => writeBuf_of_refines hs.1 tg dst.port c h w outVal hw) hstep
      | twoSrc c h w _ _ _ _ _ _ _ _ dst _ _ _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun tg p ov => p.writeBuf tg dst.port c h w ov)
          hs (fun tg outVal _ hw => writeBuf_of_refines hs.1 tg dst.port c h w outVal hw) hstep
      | neConv _ _ _ cout hout wout _ _ _ _ _ _ _ _ _ dst _ _ _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun tg p ov => p.writeBuf tg dst.port cout hout wout ov)
          hs (fun tg outVal _ hw => writeBuf_of_refines hs.1 tg dst.port cout hout wout outVal hw) hstep
      | pePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun tg p ov => p.writeBuf tg dst.port cout hout wout ov)
          hs (fun tg outVal _ hw => writeBuf_of_refines hs.1 tg dst.port cout hout wout outVal hw) hstep
      | nePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun tg p ov => p.writeBuf tg dst.port cout hout wout ov)
          hs (fun tg outVal _ hw => writeBuf_of_refines hs.1 tg dst.port cout hout wout outVal hw) hstep
      | neChannelReduce _ h w _ _ dst _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun tg p ov => p.writeBuf tg dst.port 1 h w ov)
          hs (fun tg outVal _ hw => writeBuf_of_refines hs.1 tg dst.port 1 h w outVal hw) hstep
      | peReduce sN sC _ _ _ _ _ dst _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun _ p ov => p.writePeRedBuf dst sN sC (fun n c => ov n c 0))
          hs (fun _ outVal _ hw => writePeRedBuf_of_refines hs.1 dst sN sC (fun n c => outVal n c 0) hw) hstep
      | neView batchN c h w transposeCW _ dst _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines
          (writeFn := fun _ p ov => p.writeNeViewBuf dst batchN
            (if transposeCW then (w, c) else (c, w)).1 h (if transposeCW then (w, c) else (c, w)).2
            (fun ni oc y ox => ov (ni * (if transposeCW then (w, c) else (c, w)).1 + oc) y ox))
          hs (fun _ outVal _ hw => writeNeViewBuf_of_refines hs.1 dst batchN _ h _ _ hw) hstep
      | neMatmul b m _ n _ _ _ dst _ _ =>
        dsimp only [] at hstep ⊢
        exact microStep_retire_of_refines (writeFn := fun _ p ov => p.writeNeMatmulBuf dst b m n ov)
          hs (fun _ outVal _ hw => writeNeMatmulBuf_of_refines hs.1 dst b m n outVal hw) hstep

private theorem evalMicroTrace_of_refines (ops : Array DecodedTaskOp) (tr : List MicroOp)
    {s1 s2 s1' : MicroProgState} (hs : MicroProgRefines s1 s2)
    (heval : evalMicroTrace (machineMicroStep ops) tr s1 = .ok s1') :
    ∃ s2', evalMicroTrace (machineMicroStep ops) tr s2 = .ok s2' ∧ MicroProgRefines s1' s2' := by
  induction tr generalizing s1 s2 with
  | nil => simp [evalMicroTrace] at heval ⊢; subst heval; exact hs
  | cons m rest ih =>
    simp only [evalMicroTrace, bind, Except.bind] at heval ⊢
    cases h1 : machineMicroStep ops m s1 with
    | error e => simp [h1] at heval
    | ok sm1 =>
      rw [h1] at heval
      rcases machineMicroStep_of_refines ops m hs h1 with ⟨sm2, h2, hsm⟩
      rw [h2]
      exact ih hsm heval

/-- Padding irrelevance for `runProgramConcurrent`: refining any input surface (e.g. via
    `surfaceOfBytes ∘ bytesOfSurface`) preserves successful execution with identical outputs. -/
theorem runProgramConcurrent_of_refines (hwx : ByteArray) (info : HwxInfo)
    {inputs1 inputs2 : Array (Surface UInt16)} {tr : List MicroOp} {outs : Array (Surface UInt16)}
    (href : ArrayRefines inputs1 inputs2)
    (hrun : runProgramConcurrent hwx info inputs1 tr = .ok outs) :
    runProgramConcurrent hwx info inputs2 tr = .ok outs := by
  rcases href with ⟨hsz, hget⟩
  unfold runProgramConcurrent at hrun ⊢
  simp only [bind, Except.bind, pure, Except.pure] at hrun ⊢
  cases hslice : Vane.Binary.readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat with
  | error e => simp [hslice] at hrun
  | ok text =>
    simp only [hslice] at hrun ⊢
    cases hdec : Vane.Register.decodeTaskStream info.target text with
    | error e => simp [hdec] at hrun
    | ok tasks =>
      simp only [hdec] at hrun ⊢
      by_cases h1 : tasks.size < 1
      · simp [h1] at hrun
      simp only [h1, ↓reduceIte] at hrun ⊢
      generalize info.surfaces.filter (·.direction == .input) = ins at hrun ⊢
      generalize info.surfaces.filter (·.direction == .output) = outsS at hrun ⊢
      by_cases h2 : (!decide (ins.map (·.sect.addr)).toList.Nodup) = true
      · simp only [h2, ↓reduceIte] at hrun; cases hrun
      simp only [h2] at hrun ⊢
      by_cases h3 : (!decide (outsS.map (·.sect.addr)).toList.Nodup) = true
      · simp only [h3, ↓reduceIte] at hrun; cases hrun
      simp only [h3] at hrun ⊢
      by_cases h4 : (inputs1.size != ins.size) = true
      · simp only [h4, ↓reduceIte] at hrun; cases hrun
      simp only [h4] at hrun
      rw [← hsz]; simp only [h4]
      have hzipEq : (ins.zip inputs2).all (fun p => p.2.size == p.1.span.toNat / 2) =
          (ins.zip inputs1).all (fun p => p.2.size == p.1.span.toNat / 2) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Array.all_eq_true]
        simp only [Array.size_zip, Array.getElem_zip]
        constructor
        · intro H i hi
          have hi1 : i < inputs1.size := by omega
          have hi2 : i < min ins.size inputs2.size := by omega
          have := H i hi2
          simpa [(hget i hi1).1] using this
        · intro H i hi
          have hi1 : i < inputs1.size := by omega
          have hi1' : i < min ins.size inputs1.size := by omega
          have := H i hi1'
          simpa [← (hget i hi1).1] using this
      rw [hzipEq]
      by_cases h5 : (!(ins.zip inputs1).all (fun p => p.2.size == p.1.span.toNat / 2)) = true
      · simp only [h5, ↓reduceIte] at hrun; cases hrun
      simp only [h5] at hrun ⊢
      cases hops : decodeProgramOps hwx info tasks with
      | error e => simp [hops] at hrun
      | ok ops =>
        simp only [hops] at hrun ⊢
        cases hev1 : evalMicroTrace (machineMicroStep ops) tr (initMicroProgState
            { inputs := ins.zip inputs1, outputs := outsS.map fun s => (s, Array.replicate (s.span.toNat / 2) none),
              l2 := #[], scratch := #[] }) with
        | error e => simp [hev1] at hrun
        | ok mst1 =>
          simp only [hev1] at hrun
          cases hrun
          have hinit : MicroProgRefines
              (initMicroProgState { inputs := ins.zip inputs1, outputs := outsS.map fun s => (s, Array.replicate (s.span.toNat / 2) none), l2 := #[], scratch := #[] })
              (initMicroProgState { inputs := ins.zip inputs2, outputs := outsS.map fun s => (s, Array.replicate (s.span.toNat / 2) none), l2 := #[], scratch := #[] }) := by
            refine ⟨⟨rfl, rfl, rfl, by simp [initMicroProgState, hsz], fun i hi => ?_⟩, rfl, rfl, rfl⟩
            have hi1 : i < inputs1.size := by simp [initMicroProgState] at hi; omega
            simp only [initMicroProgState, Array.getElem_zip]
            exact ⟨trivial, hget i hi1⟩
          rcases evalMicroTrace_of_refines ops tr hinit hev1 with ⟨mst2, hev2, hmst⟩
          rw [hev2, hmst.1.1]; simp

theorem sum_take_add_getElem_le :
    ∀ (ls : List (Nat × Nat)) (k : Nat) (hk : k < ls.length),
      ((ls.take k).map Prod.snd).sum + (ls[k]'hk).2 ≤ (ls.map Prod.snd).sum
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: rest, k + 1, hk => by
    have hk' : k < rest.length := by simpa using hk
    have ih := sum_take_add_getElem_le rest k hk'
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

theorem flatMap_surfaceToBytes_props :
    ∀ (xs : List (Surface UInt16)) (ls : List (Nat × Nat))
      (hlen : xs.length = ls.length),
      (∀ k (hk : k < xs.length), (surfaceToBytes (xs[k]'hk)).length = (ls[k]'(hlen ▸ hk)).2) →
      (xs.flatMap surfaceToBytes).length = (ls.map Prod.snd).sum ∧
      ∀ k (hk : k < xs.length),
        ((xs.flatMap surfaceToBytes).drop ((ls.take k).map Prod.snd).sum).take (ls[k]'(hlen ▸ hk)).2 =
          surfaceToBytes (xs[k]'hk)
  | [], [], _, _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: rest, l :: lrest, hlen, hsz => by
    have hlen' : rest.length = lrest.length := by simpa using hlen
    have h0 : (surfaceToBytes x).length = l.2 := hsz 0 (by simp)
    have hrec := flatMap_surfaceToBytes_props rest lrest hlen' (fun k hk =>
      hsz (k + 1) (by simp; omega))
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, h0, hrec.1]
    · cases k with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, List.drop_zero,
          List.flatMap_cons, List.getElem_cons_zero]
        rw [← h0, List.take_left]
      | succ k' =>
        have hk' : k' < rest.length := by simpa using hk
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
          List.flatMap_cons, List.getElem_cons_succ]
        rw [← List.drop_drop, ← h0, List.drop_left]
        exact hrec.2 k' hk'

end Vane.Proofs.Elf.Padding
