module

public import Vane.Spec.FrozenBackendPe
import all Vane.Pe
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
public import Vane.Backend.ValidatePe

public section

/-!
# Verified Translation Validation soundness for C2 single-task Planar Engine compilation

Proves `Vane.Proofs.backend_pe_sound : Vane.Spec.S_c2_pe` (and its unfolded form
`Vane.Proofs.s_c2_pe_unfolded`) by composing:
1. `validateSinglePeHwx_sound`: any `(hwx, info)` accepted by `ValidatePe.validateSinglePeHwx`
   for a `SinglePeAneProgram` executes cleanly under `Vane.Spec.Machine.run` and computes
   `Vane.Spec.peAneSem` at every output coordinate.
2. `compileAneProgram_validated`: every `.ok` return path of `SyncAndEmit.compileAneProgram`
   passes through `finalizeAneCompile`, hence satisfies `ValidatePe.validateSinglePeHwx`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Pe Vane.Proofs.ProofHelpers Vane.Ane Vane.Backend.ValidatePe Vane.Backend.SyncAndEmit
open Vane.Spec Vane.Spec.Machine

-- ============================================================================
-- 0. Compact CPS Monadic & Bool Eliminators
-- ============================================================================

private theorem ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h
private theorem ebind2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ} (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P := ebind h fun a ha h => ebind h fun b hb h => k a b ha hb h
private theorem ebind3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P := ebind2 h fun a b ha hb h => ebind h fun c hc h => k a b c ha hb hc h
private theorem ebind_u {β : Type} {P : Prop} {m : Except String Unit} {f : Unit → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : m = .ok () → f () = .ok r → P) : P := ebind h fun ⟨⟩ hm hf => k hm hf
private theorem ebind_u2 {β : Type} {P : Prop} {m1 m2 : Except String Unit} {f : Except String β} {r : β}
    (h : (m1 >>= fun _ => m2 >>= fun _ => f) = .ok r) (k : m1 = .ok () → m2 = .ok () → f = .ok r → P) : P := ebind_u h fun h1 h => ebind_u h fun h2 h => k h1 h2 h
private theorem ebind_d {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := ebind h fun a _ hf => k a hf
private theorem ebind_d2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ} (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, f a b = .ok r → P) : P := ebind_d h fun a h => ebind_d h fun b h => k a b h
private theorem ebind_g {β : Type} {P : Prop} {c : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P := by cases c with | true => exact k rfl h | false => cases h
private theorem ebind_eq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop} {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β} (h : (guardOk (a == b) msg >>= f) = .ok r)
    (k : a = b → f () = .ok r → P) : P := ebind_g h fun hc hf => k (beq_iff_eq.mp hc) hf
private theorem ebind_eq2 {α1 α2 β : Type} [BEq α1] [LawfulBEq α1] [BEq α2] [LawfulBEq α2] {P : Prop}
    {a1 b1 : α1} {a2 b2 : α2} {m1 m2 : String} {f : Except String β} {r : β}
    (h : (guardOk (a1 == b1) m1 >>= fun _ => guardOk (a2 == b2) m2 >>= fun _ => f) = .ok r)
    (k : a1 = b1 → a2 = b2 → f = .ok r → P) : P := ebind_eq h fun h1 h => ebind_eq h fun h2 h => k h1 h2 h
private theorem ebind_and {β : Type} {P : Prop} {c1 c2 : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk (c1 && c2) msg >>= f) = .ok r) (k : c1 = true → c2 = true → f () = .ok r → P) : P :=
  ebind_g h fun hc hf => by cases c1 with | false => cases hc | true => exact k rfl hc hf
private theorem ebind_dims {β : Type} {P : Prop} {c h w : Nat} {d : TensorDims} {msg : String}
    {f : Unit → Except String β} {r : β} (hG : (guardOk (c == d.c && h == d.h && w == d.w) msg >>= f) = .ok r)
    (k : c = d.c → h = d.h → w = d.w → f () = .ok r → P) : P :=
  ebind_and hG fun h12 h3 hf => by cases hc1 : (c == d.c) with | false => rw [hc1] at h12; cases h12 | true => rw [hc1] at h12; exact k (beq_iff_eq.mp hc1) (beq_iff_eq.mp h12) (beq_iff_eq.mp h3) hf
private theorem ebind_some {α β : Type} {P : Prop} {o : Option α} {msg : String} {f : α → Except String β} {r : β}
    (h : (requireSome o msg >>= f) = .ok r) (k : ∀ a, o = some a → f a = .ok r → P) : P := by cases o with | none => cases h | some a => exact k a rfl h
private theorem ebind_none {α β : Type} {P : Prop} {o : Option α} {msg : α → String} {f : Unit → Except String β} {r : β}
    (h : (requireNone o msg >>= f) = .ok r) (k : o = none → f () = .ok r → P) : P := by cases o with | none => exact k rfl h | some _ => cases h
private theorem bne_eq_false_of_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a = b) : (a != b) = false := by rw [h, bne_self_eq_false]

-- ============================================================================
-- 1. Surface Layout & Coordinate Bijection Lemmas
-- ============================================================================

private theorem surfRow_even (d : TensorDims) : surfRow d % 2 = 0 := by
  rw [← Nat.mod_mod_of_dvd (surfRow d) ⟨32, rfl⟩]; dsimp only [surfRow]; rw [alignUp_dvd_64]
private theorem surfPlane_even (d : TensorDims) : surfPlane d % 2 = 0 := mul_mod_zero_of_right (surfRow_even d)
private theorem surfSpan_even (d : TensorDims) : surfSpan d % 2 = 0 := mul_mod_zero_of_right (surfPlane_even d)
private theorem surfOffset_even (d : TensorDims) (ch r col : Nat) : surfOffset d ch r col % 2 = 0 :=
  add_mod_zero_of_both (add_mod_zero_of_both (mul_mod_zero_of_right (surfPlane_even d))
    (mul_mod_zero_of_right (surfRow_even d))) (Nat.mul_mod_right 2 col)
private theorem row_col_lt_plane {d : TensorDims} {r col : Nat} (hr : r < d.h) (hw : col < d.w) :
    r * surfRow d + 2 * col < surfPlane d :=
  mul_add_lt_mul hr (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw (Nat.zero_lt_succ 1)) (alignUp_ge _ 64))

theorem surfOffset_lt_span {d : TensorDims} {ch r col : Nat}
    (hc : ch < d.c) (hr : r < d.h) (hw : col < d.w) :
    surfOffset d ch r col < surfSpan d := by
  unfold surfOffset surfSpan; rw [Nat.add_assoc]; exact mul_add_lt_mul hc (row_col_lt_plane hr hw)

private theorem surfOffset_div2_props {d : TensorDims} {ch r col : Nat}
    (hc : ch < d.c) (hr : r < d.h) (hw : col < d.w) :
    surfOffset d ch r col / 2 < surfSpan d / 2 ∧ 2 * (surfOffset d ch r col / 2) = surfOffset d ch r col := by
  have h1 : 2 * (surfOffset d ch r col / 2) = surfOffset d ch r col := by
    have hdm := Nat.div_add_mod (surfOffset d ch r col) 2; rw [surfOffset_even d ch r col, Nat.add_zero] at hdm; exact hdm
  have h2 : 2 * (surfSpan d / 2) = surfSpan d := by
    have hdm := Nat.div_add_mod (surfSpan d) 2; rw [surfSpan_even d, Nat.add_zero] at hdm; exact hdm
  exact ⟨Nat.lt_of_mul_lt_mul_left (h1.symm ▸ h2.symm ▸ surfOffset_lt_span hc hr hw), h1⟩

private theorem surfOffset_div_mod (d : TensorDims) (ch : Nat) {r col : Nat}
    (hr : r < d.h) (hw : col < d.w) :
    surfOffset d ch r col / surfPlane d = ch ∧
    surfOffset d ch r col % surfPlane d / surfRow d = r ∧
    surfOffset d ch r col % surfPlane d % surfRow d = 2 * col := by
  have hrc := row_col_lt_plane hr hw
  have hcolLt : 2 * col < surfRow d := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw (Nat.zero_lt_succ 1)) (alignUp_ge _ 64)
  unfold surfOffset; rw [Nat.add_assoc, mul_add_div hrc, mul_add_mod hrc, mul_add_div hcolLt, mul_add_mod hcolLt]
  exact ⟨rfl, rfl, rfl⟩

private theorem canonPort_offset (d : TensorDims) (ch r col : Nat) :
    ({ base := 0, row := surfRow d, plane := surfPlane d } : Machine.Port).offset ch r col = surfOffset d ch r col := by
  dsimp only [Machine.Port.offset, surfOffset]; rw [Nat.zero_add]

private theorem coordOf_surfOffset {d : TensorDims} {ch r col : Nat}
    (hc : ch < d.c) (hr : r < d.h) (hw : col < d.w) :
    ({ base := 0, row := surfRow d, plane := surfPlane d } : Machine.Port).coordOf
      d.c d.h d.w (surfOffset d ch r col) = some (ch, r, col) := by
  rcases surfOffset_div_mod d ch hr hw with ⟨h1, h2, h3⟩; unfold Machine.Port.coordOf
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, h1, h2, h3,
    Nat.mul_mod_right, Nat.mul_div_right col (Nat.zero_lt_succ 1), hc, hr, hw, and_self]

private theorem surfaceOf_size {α : Type} (d : TensorDims) (t : Tensor α d) :
    (surfaceOf d t).size = surfSpan d / 2 := Array.size_ofFn

private theorem surfaceOf_getD_surfOffset {α : Type} (d : TensorDims) (t : Tensor α d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD (surfOffset d ch.val r.val col.val / 2) none = some (t ch r col) := by
  rcases surfOffset_div2_props ch.isLt r.isLt col.isLt with ⟨hIdxLt, hMul⟩
  rcases surfOffset_div_mod d ch.val r.isLt col.isLt with ⟨h1, h2, h3⟩
  rw [Array.getD_eq_getD_getElem?]; dsimp only [surfaceOf]
  simp only [Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul, h1, h2, h3,
    ch.isLt, r.isLt, Nat.mul_div_right col.val (Nat.zero_lt_succ 1), col.isLt, and_self]

theorem allCoords_eq_true (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch < c, ∀ r < h, ∀ col < w, f ch r col = true) :
    Machine.allCoords c h w f = true := by
  unfold Machine.allCoords; simp only [List.all_eq_true, List.mem_range]
  intro ch hc r hr col hw; exact hf ch hc r hr col hw

-- ============================================================================
-- 2. Bridges Between `ValidatePe`, `FrozenBackendPe`, and `Machine`
-- ============================================================================

theorem guardOk_ok {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

theorem guardDims_ok {c h w : Nat} {d : TensorDims} {msg : String}
    (hG : guardOk (c == d.c && h == d.h && w == d.w) msg = .ok ()) :
    c = d.c ∧ h = d.h ∧ w = d.w := by
  have hG := guardOk_ok hG; simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact ⟨hG.1.1, hG.1.2, hG.2⟩

theorem requireSome_ok {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

theorem requireNone_ok {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := by
  unfold requireNone at h; cases o with | some _ => cases h | none => rfl

theorem checkChainReg_sound {α : Type} [PeScalar α]
    {ws : Array DecodedWrite} {addr : Nat} {expected : Option UInt16} {name : String}
    (h : checkChainReg ws addr expected name = .ok ()) :
    Machine.chainConst (α := α) ws addr name =
      .ok (expected.map fun c => PeScalar.const (f16ToF32Bits c)) := by
  unfold checkChainReg at h; unfold Machine.chainConst
  cases expected with
  | none => cases hfind : ws.find? (·.byteAddr == addr) with | none => rfl | some _ => rw [hfind] at h; cases h
  | some c =>
    cases hfind : ws.find? (·.byteAddr == addr) with
    | none => rw [hfind] at h; cases h
    | some w =>
      rw [hfind] at h; dsimp only at h ⊢
      cases hval : (w.value != f16ToF32Bits c) with
      | true => rw [hval] at h; cases h
      | false =>
        rw [hval] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hwid : Machine.isWidenedF16 w.value with
        | false => rw [hwid] at h; cases h
        | true => rw [bne_eq_false_iff_eq.mp hval]; rfl

theorem binaryOp_ofWord_regValue (op : PeBinOp) :
    Machine.BinaryOp.ofWord? op.regValue = some (peBinOpToMachine op) := by cases op <;> rfl

theorem bcastIdx_lt_dim {d dout i : Nat} (hd : 0 < d) (h : d = 1 ∨ d = dout) (hi : i < dout) :
    Machine.bcastIdx d i < d := by
  unfold Machine.bcastIdx
  cases h1 : (d == 1) with | true => exact hd | false => exact (h.resolve_left (beq_eq_false_iff_ne.mp h1)) ▸ hi

private theorem array_eq_pair {α : Type} {a : Array α} (hsz : a.size = 2)
    {x0 x1 : α} (h0 : a[0]? = some x0) (h1 : a[1]? = some x1) : a = #[x0, x1] := by
  cases a with | mk l => rcases l with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> first | (cases h0; cases h1; rfl) | cases hsz

private theorem array_zip_pair {α β : Type} (a0 a1 : α) (b0 b1 : β) :
    (#[a0, a1]).zip #[b0, b1] = #[(a0, b0), (a1, b1)] := by rw [← Array.toList_inj, Array.toList_zip]; rfl

private theorem inputFor_pair_left {α : Type} {in0 in1 s : ValidatedSurface}
    {sx sz : Machine.Surface α} (hs : s.sect.addr = in0.sect.addr) :
    Machine.inputFor #[in0, in1] #[sx, sz] s = .ok sx := by
  unfold Machine.inputFor; rw [array_zip_pair, ← Array.find?_toList]
  change (match List.find? (fun p => p.1.sect.addr == s.sect.addr) [(in0, sx), (in1, sz)] with | some p => pure p.2 | none => _) = _
  dsimp only [List.find?_cons]; rw [hs, beq_self_eq_true]; rfl

private theorem inputFor_pair_right {α : Type} {in0 in1 s : ValidatedSurface}
    {sx sz : Machine.Surface α} (hne : in0.sect.addr ≠ in1.sect.addr) (hs : s.sect.addr = in1.sect.addr) :
    Machine.inputFor #[in0, in1] #[sx, sz] s = .ok sz := by
  unfold Machine.inputFor; rw [array_zip_pair, ← Array.find?_toList]
  change (match List.find? (fun p => p.1.sect.addr == s.sect.addr) [(in0, sx), (in1, sz)] with | some p => pure p.2 | none => _) = _
  dsimp only [List.find?_cons]; rw [hs, beq_eq_false_iff_ne.mpr hne, beq_self_eq_true]; rfl

private theorem checkExpectedPort_elim {s : ValidatedSurface} {p : Machine.Port} {d : TensorDims}
    {name : String} (h : checkExpectedPort s p d name = .ok ()) :
    Machine.checkPort s p d.c d.h d.w name = .ok () ∧
    p = { base := 0, row := surfRow d, plane := surfPlane d } ∧
    s.span.toNat = surfSpan d := by
  unfold checkExpectedPort at h
  apply ebind_u h; clear h; intro hcp h
  apply ebind_eq2 h; clear h; intro hbase hrow h
  apply ebind_eq h; clear h; intro hplane hspan
  exact ⟨hcp, by cases p; dsimp only at hbase hrow hplane; rw [hbase, hrow, hplane],
    beq_iff_eq.mp (guardOk_ok hspan)⟩

-- ============================================================================
-- 3. Soundness of `validateOneSrc`, `validateTwoSrc`, and `validateSinglePeHwx`
-- ============================================================================

theorem validateOneSrc_sound {α : Type}
    (info : HwxInfo) (ws : Array DecodedWrite) (known : List Nat) (d : TensorDims)
    (hVal : validateOneSrc info ws known d = .ok ())
    (f : α → α) (x : Tensor α d) :
    ∃ y, Machine.runOneSrc info ws #[surfaceOf d x] known f = .ok #[y] ∧
      ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
        elem d y ch r col = some (f (x ch r col)) := by
  unfold validateOneSrc at hVal
  apply ebind_none hVal; clear hVal; intro hKnown hVal
  apply ebind hVal; clear hVal; rintro ⟨c, h, w⟩ hDims hVal; dsimp only at hVal
  apply ebind_dims hVal; clear hVal; intro hc hh hw hVal; subst hc; subst hh; subst hw
  apply ebind_u2 hVal; clear hVal; intro hIo hSrc2 hVal
  apply ebind_and hVal; clear hVal; intro hInSz hOutSz hVal
  apply ebind_d2 hVal; clear hVal; intro _ _ hVal
  apply ebind2 hVal; clear hVal; rintro ⟨sIn, src⟩ ⟨sOut, dst⟩ hDecIn hDecOut hVal; dsimp only at hVal
  apply ebind_d2 hVal; clear hVal; intro _ _ hVal
  apply ebind_u hVal; clear hVal; intro hExpIn hExpOut
  have hInSz := beq_iff_eq.mp hInSz; have hOutSz := beq_iff_eq.mp hOutSz
  rcases checkExpectedPort_elim hExpIn with ⟨hChkIn, hSrcEq, hSpanIn⟩
  rcases checkExpectedPort_elim hExpOut with ⟨hChkOut, hDstEq, hSpanOut⟩
  have hAllRead : Machine.allCoords d.c d.h d.w
      (fun ch r col => ((surfaceOf d x).getD (src.offset ch r col / 2) none).isSome) = true :=
    allCoords_eq_true _ _ _ _ fun ch hch r hr col hcol => by
      rw [hSrcEq, canonPort_offset, surfaceOf_getD_surfOffset d x ⟨ch, hch⟩ ⟨r, hr⟩ ⟨col, hcol⟩]; rfl
  have hInpSz : (surfaceOf d x).size = sIn.span.toNat / 2 := by rw [surfaceOf_size, hSpanIn]
  let y : Machine.Surface α := Array.ofFn (n := sOut.span.toNat / 2) fun i =>
    match dst.coordOf d.c d.h d.w (2 * i.val) with
    | some (ch, r, col) => ((surfaceOf d x).getD (src.offset ch r col / 2) none).map f
    | none => none
  refine ⟨y, ?_, fun ch r col => ?_⟩
  · unfold Machine.runOneSrc
    simp only [hKnown, hDims, hIo, hInSz, hOutSz, hDecIn, hDecOut, hChkIn, hChkOut,
      hInpSz, hAllRead, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, Bool.not_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure,
      show #[surfaceOf d x][0]? = some (surfaceOf d x) from rfl,
      show #[surfaceOf d x].size = 1 from rfl]
    unfold checkDisabledSrc2 at hSrc2
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none => rfl
    | some s2 => rw [hs2] at hSrc2; dsimp only at hSrc2 ⊢; rw [bne_eq_false_of_eq (beq_iff_eq.mp (guardOk_ok hSrc2))]; rfl
  · rcases surfOffset_div2_props ch.isLt r.isLt col.isLt with ⟨hIdxLt, hMul⟩
    have hIdxLt : surfOffset d ch.val r.val col.val / 2 < sOut.span.toNat / 2 := hSpanOut.symm ▸ hIdxLt
    dsimp only [elem]; rw [Array.getD_eq_getD_getElem?]
    simp only [y, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul, hDstEq,
      coordOf_surfOffset ch.isLt r.isLt col.isLt, hSrcEq, canonPort_offset,
      surfaceOf_getD_surfOffset d x ch r col]; rfl

private theorem bcast_read_surface {α : Type} {d dout : TensorDims}
    (hb : BcastValid d dout) (t : Tensor α d)
    (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w) :
    (surfaceOf d t).getD
      (({ base := 0, row := surfRow d, plane := surfPlane d } : Machine.Port).offset
        (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val)
        (Machine.bcastIdx d.w col.val) / 2) none =
      some (t.bget hb ch r col) := by
  rw [canonPort_offset, surfaceOf_getD_surfOffset d t
    ⟨_, bcastIdx_lt_dim hb.1 hb.2.2.2.1 ch.isLt⟩
    ⟨_, bcastIdx_lt_dim hb.2.1 hb.2.2.2.2.1 r.isLt⟩
    ⟨_, bcastIdx_lt_dim hb.2.2.1 hb.2.2.2.2.2 col.isLt⟩]; rfl

private theorem validateTwoSrc_sound {α : Type} [PeScalar α]
    (info : HwxInfo) (ws : Array DecodedWrite)
    (binOp : PeBinOp) (rev : Bool) (dx dz : TensorDims)
    (hx : BcastValid dx (bcastDims dx dz)) (hz : BcastValid dz (bcastDims dx dz))
    (hVal : validateTwoSrc info ws binOp rev dx dz (bcastDims dx dz) = .ok ())
    (x : Tensor α dx) (z : Tensor α dz) :
    ∃ y, Machine.runTwoSrc info ws #[surfaceOf dx x, surfaceOf dz z] = .ok #[y] ∧
      ∀ (ch : Fin (bcastDims dx dz).c) (r : Fin (bcastDims dx dz).h)
        (col : Fin (bcastDims dx dz).w),
        elem (bcastDims dx dz) y ch r col = some (peBinarySem binOp rev hx hz x z ch r col) := by
  let dout := bcastDims dx dz
  let hw1 := if rev then dz else dx; let hw2 := if rev then dx else dz
  unfold validateTwoSrc at hVal
  apply ebind_some hVal; clear hVal; intro wOp hOpFind hVal
  apply ebind_eq hVal; clear hVal; intro hOpVal hVal
  apply ebind_none hVal; clear hVal; intro hKnown hVal
  apply ebind hVal; clear hVal; rintro ⟨c, h, w⟩ hDims hVal; dsimp only at hVal
  apply ebind_dims hVal; clear hVal; intro hc hh hw hVal; subst hc; subst hh; subst hw
  apply ebind3 hVal; clear hVal; rintro bcast ⟨c1, h1, w1⟩ ⟨c2, h2, w2⟩ hBcastReg hSrc1Dims hSrc2Dims hVal; dsimp only at hVal
  apply ebind_dims hVal; clear hVal; intro hc1 hh1 hw1_ hVal
  apply ebind_dims hVal; clear hVal; intro hc2 hh2 hw2_ hVal
  subst hc1; subst hh1; subst hw1_; subst hc2; subst hh2; subst hw2_
  apply ebind_u hVal; clear hVal; intro hIo hVal
  apply ebind hVal; clear hVal; intro wS2Cfg hS2CfgReg hVal
  apply ebind_eq hVal; clear hVal; intro hS2CfgVal hVal
  apply ebind hVal; clear hVal; intro wS2Fmt hS2FmtReg hVal
  apply ebind_eq hVal; clear hVal; intro hS2FmtVal hVal
  apply ebind_and hVal; clear hVal; intro hInSz hOutSz hVal
  apply ebind_some hVal; clear hVal; intro in0 hin0 hVal
  apply ebind_some hVal; clear hVal; intro in1 hin1 hVal
  apply ebind_d hVal; clear hVal; intro _ hVal
  apply ebind_g hVal; clear hVal; intro hAddrNeB hVal
  apply ebind_eq2 hVal; clear hVal; intro hSpan0 hSpan1 hVal
  apply ebind3 hVal; clear hVal; rintro ⟨s1, p1⟩ ⟨s2, p2⟩ ⟨sOut, dst⟩ hDec1 hDec2 hDecOut hVal; dsimp only at hVal
  apply ebind_eq2 hVal; clear hVal; intro hS1Addr hS2Addr hVal
  apply ebind_d hVal; clear hVal; intro _ hVal
  apply ebind_u2 hVal; clear hVal; intro hExp1 hExp2 hExpOut
  have hInSz := beq_iff_eq.mp hInSz; have hOutSz := beq_iff_eq.mp hOutSz
  have hAddrNe : in0.sect.addr ≠ in1.sect.addr := bne_iff_ne.mp hAddrNeB
  rcases checkExpectedPort_elim hExp1 with ⟨hChk1, hP1Eq, _⟩
  rcases checkExpectedPort_elim hExp2 with ⟨hChk2, hP2Eq, _⟩
  rcases checkExpectedPort_elim hExpOut with ⟨hChkOut, hDstEq, hSpanOut⟩
  have hInsEq : info.surfaces.filter (·.direction == .input) = #[in0, in1] := array_eq_pair hInSz hin0 hin1
  have hZipAll : ((info.surfaces.filter (·.direction == .input)).zip
      #[surfaceOf dx x, surfaceOf dz z]).all (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [hInsEq, array_zip_pair, Array.all_eq_true_iff_forall_mem]
    intro p hp; rw [List.mem_toArray] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [surfaceOf_size, hSpan0, beq_self_eq_true]
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [surfaceOf_size, hSpan1, beq_self_eq_true]
      · cases hp
  have hInp1 : Machine.inputFor (info.surfaces.filter (·.direction == .input))
      #[surfaceOf dx x, surfaceOf dz z] s1 = .ok (if rev then surfaceOf dz z else surfaceOf dx x) := by
    rw [hInsEq]; cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hS1Addr ⊢; exact inputFor_pair_left hS1Addr
    · simp only [↓reduceIte] at hS1Addr ⊢; exact inputFor_pair_right hAddrNe hS1Addr
  have hInp2 : Machine.inputFor (info.surfaces.filter (·.direction == .input))
      #[surfaceOf dx x, surfaceOf dz z] s2 = .ok (if rev then surfaceOf dx x else surfaceOf dz z) := by
    rw [hInsEq]; cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hS2Addr ⊢; exact inputFor_pair_right hAddrNe hS2Addr
    · simp only [↓reduceIte] at hS2Addr ⊢; exact inputFor_pair_left hS2Addr
  let inp1 := if rev then surfaceOf dz z else surfaceOf dx x
  let inp2 := if rev then surfaceOf dx x else surfaceOf dz z
  have hRead12 : ∀ (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w),
      inp1.getD (p1.offset (Machine.bcastIdx hw1.c ch.val) (Machine.bcastIdx hw1.h r.val)
        (Machine.bcastIdx hw1.w col.val) / 2) none =
        some (if rev then z.bget hz ch r col else x.bget hx ch r col) ∧
      inp2.getD (p2.offset (Machine.bcastIdx hw2.c ch.val) (Machine.bcastIdx hw2.h r.val)
        (Machine.bcastIdx hw2.w col.val) / 2) none =
        some (if rev then x.bget hx ch r col else z.bget hz ch r col) := by
    intro ch r col; cases rev
    · simp only [inp1, inp2, hw1, hw2, Bool.false_eq_true, ↓reduceIte] at hP1Eq hP2Eq ⊢
      rw [hP1Eq, hP2Eq]; exact ⟨bcast_read_surface hx x ch r col, bcast_read_surface hz z ch r col⟩
    · simp only [inp1, inp2, hw1, hw2, ↓reduceIte] at hP1Eq hP2Eq ⊢
      rw [hP1Eq, hP2Eq]; exact ⟨bcast_read_surface hz z ch r col, bcast_read_surface hx x ch r col⟩
  have hAllRead : Machine.allCoords dout.c dout.h dout.w (fun ch r col =>
      (inp1.getD (p1.offset (Machine.bcastIdx hw1.c ch) (Machine.bcastIdx hw1.h r)
        (Machine.bcastIdx hw1.w col) / 2) none).isSome &&
      (inp2.getD (p2.offset (Machine.bcastIdx hw2.c ch) (Machine.bcastIdx hw2.h r)
        (Machine.bcastIdx hw2.w col) / 2) none).isSome) = true :=
    allCoords_eq_true _ _ _ _ fun ch hch r hr col hcol => by
      rcases hRead12 ⟨ch, hch⟩ ⟨r, hr⟩ ⟨col, hcol⟩ with ⟨hr1, hr2⟩; rw [hr1, hr2]; rfl
  let y : Machine.Surface α := Array.ofFn (n := sOut.span.toNat / 2) fun i =>
    match dst.coordOf (bcastDims dx dz).c (bcastDims dx dz).h (bcastDims dx dz).w (2 * i.val) with
    | some (ch, r, col) =>
      ((if rev then surfaceOf dz z else surfaceOf dx x).getD
        (p1.offset (Machine.bcastIdx (if rev then dz else dx).c ch)
          (Machine.bcastIdx (if rev then dz else dx).h r)
          (Machine.bcastIdx (if rev then dz else dx).w col) / 2) none).bind fun a =>
      ((if rev then surfaceOf dx x else surfaceOf dz z).getD
        (p2.offset (Machine.bcastIdx (if rev then dx else dz).c ch)
          (Machine.bcastIdx (if rev then dx else dz).h r)
          (Machine.bcastIdx (if rev then dx else dz).w col) / 2) none).map fun b =>
        (peBinOpToMachine binOp).apply a b
    | none => none
  dsimp only [dout, inp1, inp2, hw1, hw2] at hAllRead hRead12
  refine ⟨y, ?_, fun ch r col => ?_⟩
  · unfold Machine.runTwoSrc
    simp only [hOpFind, hOpVal, binaryOp_ofWord_regValue, hKnown, hDims, hBcastReg,
      hSrc1Dims, hSrc2Dims, hIo, hS2CfgReg, hS2CfgVal, hS2FmtReg, hS2FmtVal,
      hInSz, hOutSz, hDec1, hDec2, hDecOut, hChk1, hChk2, hChkOut, hZipAll,
      hInp1, hInp2, hAllRead, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      Bool.not_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      show #[surfaceOf dx x, surfaceOf dz z].size = 2 from rfl]; rfl
  · rcases surfOffset_div2_props ch.isLt r.isLt col.isLt with ⟨hIdxLt, hMul⟩
    have hIdxLt : surfOffset (bcastDims dx dz) ch.val r.val col.val / 2 < sOut.span.toNat / 2 := hSpanOut.symm ▸ hIdxLt
    rcases hRead12 ch r col with ⟨hr1, hr2⟩
    dsimp only [elem, peBinarySem]; rw [Array.getD_eq_getD_getElem?]
    simp only [y, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul, hDstEq,
      coordOf_surfOffset ch.isLt r.isLt col.isLt, hr1, hr2, Option.bind_some, Option.map_some]
    cases rev <;> rfl

private theorem option_map_isNone {α β : Type} (f : α → β) (o : Option α) :
    (o.map f).isNone = o.isNone := by cases o <;> rfl

private theorem chain_not_all_none (inScale bias scale : Option UInt16)
    (h : (inScale.isSome || bias.isSome || scale.isSome) = true) :
    (inScale.isNone && bias.isNone && scale.isNone) = false := by
  cases inScale <;> cases bias <;> cases scale <;> first | rfl | cases h

private theorem validateSinglePeHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : SinglePeAneDesc) (hValid : desc.Valid)
    (hDesc : extractSinglePeAne? aneIn = some desc)
    (hVal : validateSinglePeHwx aneIn hwx info = .ok ()) :
    ∀ {α : Type} [PeScalar α] (xs : desc.Inputs α),
      ∃ y, Machine.run hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
        ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
          elem desc.outDims y ch r col = desc.sem hValid xs ch r col := by
  intro α inst xs
  unfold validateSinglePeHwx at hVal; rw [hDesc] at hVal; dsimp only at hVal
  apply ebind2 hVal; clear hVal; intro text tasks hSlice hDecode hVal
  apply ebind_some hVal; clear hVal; intro task hT0 hVal
  apply ebind_eq hVal; clear hVal; intro hTsz hVal
  apply ebind_g hVal; clear hVal; intro hNodupB hVal
  apply ebind_g hVal; clear hVal; intro hCls hVal
  apply ebind2 hVal; clear hVal; intro peComW mode hPeComReg hModeDec hVal
  have hCls : (classifyTask task != .peOp) = false := by dsimp only [bne]; rw [hCls]; rfl
  have hRunHead : ∀ (inSurfs : Array (Machine.Surface α)),
      Machine.run hwx info inSurfs =
      (if mode == peCommonTwoSrcValue then Machine.runTwoSrc info task.writes inSurfs
      else if mode != peCommonOneSrcValue then Machine.unsupported s!"PE mode {toHex mode.toNat}"
      else match task.writes.find? (·.byteAddr == regPeOp) with
        | none => do
          let inScale ← Machine.chainConst task.writes regPeInScale "peInScale"
          let bias ← Machine.chainConst task.writes regPeBias "peBias"
          let scale ← Machine.chainConst task.writes regPeScale "peScale"
          if inScale.isNone && bias.isNone && scale.isNone then Except.error "PE chain task without a constant"
          Machine.runOneSrc info task.writes inSurfs Machine.chainRegs (Machine.chainApply inScale bias scale)
        | some w =>
          if w.value == peOpAbsValue then Machine.runOneSrc info task.writes inSurfs Machine.knownRegs UnaryOp.abs.apply
          else if w.value == peOpSquareValue then Machine.runOneSrc info task.writes inSurfs Machine.knownRegs UnaryOp.square.apply
          else Machine.unsupported s!"peOp {toHex w.value.toNat}") := fun inSurfs => by
    unfold Machine.run
    simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hPeComReg, hModeDec,
      bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]; rfl
  clear hDesc hSlice hDecode hT0 hTsz hNodupB hCls hPeComReg hModeDec text tasks peComW
  cases desc with
  | abs d | square d =>
    apply ebind_eq hVal; clear hVal; intro hMode hVal
    apply ebind_some hVal; clear hVal; intro wOp hOp hVal
    apply ebind_eq hVal; clear hVal; intro hOpV hOne
    rcases validateOneSrc_sound info task.writes Machine.knownRegs d hOne _ xs with ⟨y, hyRun, hyElem⟩
    refine ⟨y, ?_, hyElem⟩
    dsimp only [SinglePeAneDesc.inputSurfaces]; rw [hRunHead]
    simp only [hMode, show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hOp, hOpV,
      show (peOpSquareValue == peOpAbsValue) = false from rfl, beq_self_eq_true]
    exact hyRun
  | chain d inScale bias scale =>
    apply ebind_eq hVal; clear hVal; intro hMode hVal
    apply ebind_none hVal; clear hVal; intro hNoOpB hVal
    apply ebind_g hVal; clear hVal; intro hAnyConst hVal
    apply ebind_u2 hVal; clear hVal; intro hInS hBias hVal
    apply ebind_u hVal; clear hVal; intro hScale hOne
    have hNotAllNone :
        ((inScale.map fun h => PeScalar.const (α := α) (f16ToF32Bits h)).isNone &&
         (bias.map fun h => PeScalar.const (α := α) (f16ToF32Bits h)).isNone &&
         (scale.map fun h => PeScalar.const (α := α) (f16ToF32Bits h)).isNone) = false := by
      rw [option_map_isNone, option_map_isNone, option_map_isNone]; exact chain_not_all_none _ _ _ hAnyConst
    rcases validateOneSrc_sound info task.writes Machine.chainRegs d hOne
      (Machine.chainApply (inScale.map fun h => PeScalar.const (f16ToF32Bits h))
        (bias.map fun h => PeScalar.const (f16ToF32Bits h))
        (scale.map fun h => PeScalar.const (f16ToF32Bits h))) xs with ⟨y, hyRun, hyElem⟩
    refine ⟨y, ?_, hyElem⟩
    dsimp only [SinglePeAneDesc.inputSurfaces]; rw [hRunHead]
    simp only [hMode, show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hNoOpB,
      checkChainReg_sound (α := α) hInS, checkChainReg_sound (α := α) hBias,
      checkChainReg_sound (α := α) hScale, hNotAllNone, bind, Except.bind]
    exact hyRun
  | binary binOp rev dx dz =>
    apply ebind_eq hVal; clear hVal; intro hMode hTwo
    rcases validateTwoSrc_sound info task.writes binOp rev dx dz hValid.1 hValid.2 hTwo xs.1 xs.2 with ⟨y, hyRun, hyElem⟩
    refine ⟨y, ?_, hyElem⟩
    dsimp only [SinglePeAneDesc.inputSurfaces]; rw [hRunHead]
    simp only [hMode, beq_self_eq_true, ↓reduceIte]; exact hyRun

/-- Reusable Translation Validator soundness theorem: whenever `validateSinglePeHwx` accepts
    `(aneIn, hwx, info)` and `aneIn` is a `SinglePeAneProgram`, `Machine.run` succeeds and
    computes `peAneSem` at every coordinate. -/
theorem validateSinglePeHwx_sound
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (hVal : validateSinglePeHwx aneIn hwx info = .ok ())
    (h : SinglePeAneProgram aneIn) :
    ∀ {α : Type} [PeScalar α] (xs : PeAneInputs α aneIn h),
      ∃ y, Machine.run hwx info (peAneInputSurfaces aneIn h xs) = .ok #[y] ∧
        ∀ (ch : Fin (peAneOutDims aneIn h).c) (r : Fin (peAneOutDims aneIn h).h)
          (col : Fin (peAneOutDims aneIn h).w),
          elem (peAneOutDims aneIn h) y ch r col = peAneSem aneIn h xs ch r col :=
  validateSinglePeHwx_sound_desc aneIn hwx info
    (singlePeAneDesc aneIn h) (singlePeAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal

-- ============================================================================
-- 4. `compileAneProgram` Validation Gate & End-to-End `S_c2_pe`
-- ============================================================================

private theorem ite_bind_pure_eq {α β : Type} {c : Bool} {m : Except String α} {k : Except String β} {r x : β}
    (h : (if c = true then m >>= fun _ => pure x else k) = .ok r) (hk : k = .ok r → x = r) : x = r := by
  cases c with | true => exact ebind_d h fun _ hp => Except.ok.inj hp | false => exact hk h

private theorem finalizeAneCompile_tail_cm_eq
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : (do
      validateDonationsHwx aneIn c
      Vane.Backend.ValidateDag.validateScratchDepDistFresh c.hwx c.info
      Vane.Backend.ValidateDag.validateNeMatmulKeepLive c.hwx c.info
      if a.stripCount == 1 then Vane.Backend.ValidateDag.validateMultiDagHwx aneIn c.hwx c.info true
      else if a.stripAxis == 2 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size then
        Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info true
      else if a.stripAxis == 3 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size then
        Vane.Backend.ValidateWStripDag.validateWStripDagHwx aneIn a c.hwx c.info true
      else
        throw s!"verified compile: unsupported strip/task configuration (stripAxis={a.stripAxis}, stripCount={a.stripCount}, total={c.verifySummary.total}, nodes={aneIn.graph.nodes.size})"
      pure (a, c)) = .ok (aneOut, cm)) : cm = c :=
  ebind_d2 h fun _ _ h => ebind_d h fun _ h =>
  (Prod.mk.inj <| ite_bind_pure_eq h fun h => ite_bind_pure_eq h fun h =>
    ite_bind_pure_eq h fun h => ebind h fun _ hErr _ => by cases hErr).2.symm

private theorem finalizeAneCompile_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm)) (htot : cm.verifySummary.total = 1) :
    validateSinglePeHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  cases h1 : (c.verifySummary.total == 1) with
  | true =>
    rw [h1] at h; simp only [↓reduceIte] at h
    exact ebind_u h fun hVal h => ebind_d h fun _ h => finalizeAneCompile_tail_cm_eq h ▸ hVal
  | false =>
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hCm := finalizeAneCompile_tail_cm_eq h; rw [hCm] at htot; rw [htot] at h1; cases h1

/-- Every single-task `.ok (aneOut, cm)` returned by `compileAneProgram aneIn` has passed
    `validateSinglePeHwx` against the caller's input program `aneIn`. -/
theorem compileAneProgram_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSinglePeHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h; apply ebind_d h; clear h; intro aneSplit h
  cases stripMode with
  | off => exact ebind_d2 h fun _ _ h => finalizeAneCompile_sound h htot
  | fixed _ => exact ebind_d2 h fun _ _ h => ebind_d h fun _ h => finalizeAneCompile_sound h htot
  | auto =>
    dsimp only at h
    have hFb : ∀ {r : Except String Vane.Machine.MachineProgram},
        (do let mp ← r; let cm0 ← syncAndEmit mp; finalizeAneCompile aneIn aneSplit cm0) = .ok (aneOut, cm) →
        validateSinglePeHwx aneIn cm.hwx cm.info = .ok () := fun h1 =>
      ebind_d2 h1 fun _ _ h1 => finalizeAneCompile_sound h1 htot
    cases hmp : Vane.Backend.MemoryPlan.planMemory aneSplit <;> (rw [hmp] at h; dsimp only at h; clear hmp)
    rotate_left; rename_i mp
    cases hsc : (mp.scratchBytes == 0) <;> (rw [hsc] at h; clear hsc)
    simp only [Bool.false_eq_true, ↓reduceIte] at h; rotate_left
    · simp only [↓reduceIte] at h; exact ebind_d h fun _ h => finalizeAneCompile_sound h htot
    all_goals
      cases hElig : Vane.Backend.Cascade.checkHStripEligible aneSplit with
      | ok tup =>
        rcases tup with ⟨hFull, wFull, radii, maxTasks⟩; rw [hElig] at h; dsimp only at h
        by_cases hMax : maxTasks / aneSplit.graph.nodes.size > 1
        · rw [ite_eq_left hMax] at h
          cases hStart : chooseAutoStripHeightExact aneSplit hFull radii (Vane.Tiling.ceilDiv hFull (maxTasks / aneSplit.graph.nodes.size)) with
          | none => rw [hStart] at h; exact hFb h
          | some startH =>
            rw [hStart] at h; dsimp only at h; apply ebind_d h; clear h; intro r h
            cases hr : r.2 with
            | none => rw [hr] at h; exact hFb h
            | some res =>
              rw [hr] at h; dsimp only at h
              cases hFin : finalizeAneCompile aneIn res.1 res.2 with
              | ok _ => rw [hFin] at h; cases Except.ok.inj h; exact finalizeAneCompile_sound hFin htot
              | error _ => rw [hFin] at h; exact hFb h
        · rw [ite_eq_right hMax] at h; exact hFb h
      | error _ =>
        rw [hElig] at h; dsimp only at h
        cases allowW with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hFb h
        | true =>
          simp only [↓reduceIte] at h
          cases hCasc : Vane.Backend.Cascade.cascadePass aneSplit { stripMode := .auto, allowSequenceWStrip := true } with
          | error _ => rw [hCasc] at h; exact hFb h
          | ok wCasc =>
            rw [hCasc] at h; dsimp only at h
            by_cases hSc : wCasc.stripCount > 1
            · rw [ite_eq_left hSc] at h
              cases hMpW : Vane.Backend.MemoryPlan.planMemory wCasc with
              | error _ => rw [hMpW] at h; exact hFb h
              | ok mpW =>
                rw [hMpW] at h; dsimp only at h
                cases hCmW : syncAndEmit mpW with
                | error _ => rw [hCmW] at h; exact hFb h
                | ok cmW =>
                  rw [hCmW] at h; dsimp only at h
                  cases hFin : finalizeAneCompile aneIn wCasc cmW with
                  | ok _ => rw [hFin] at h; cases Except.ok.inj h; exact finalizeAneCompile_sound hFin htot
                  | error _ => rw [hFin] at h; exact hFb h
            · rw [ite_eq_right hSc] at h; exact hFb h

/-- End-to-end soundness of C2's `compileAneProgram` for single-task PE elementwise programs. -/
theorem backend_pe_sound : Vane.Spec.S_c2_pe := by
  intro aneIn stripMode allowW aneOut cm hComp htot hSingle α _ xs
  exact validateSinglePeHwx_sound aneIn cm.hwx cm.info
    (compileAneProgram_validated aneIn stripMode allowW aneOut cm hComp htot) hSingle xs

/-- Unfolded form of `backend_pe_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_pe_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = 1 →
      (h : SinglePeAneProgram aneIn) →
      ∀ {α : Type} [PeScalar α] (xs : PeAneInputs α aneIn h),
        ∃ y, Machine.run cm.hwx cm.info (peAneInputSurfaces aneIn h xs) = .ok #[y] ∧
          ∀ (ch : Fin (peAneOutDims aneIn h).c) (r : Fin (peAneOutDims aneIn h).h)
            (col : Fin (peAneOutDims aneIn h).w),
            elem (peAneOutDims aneIn h) y ch r col = peAneSem aneIn h xs ch r col :=
  backend_pe_sound

end Vane.Proofs
