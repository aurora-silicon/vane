module

public import Vane.Spec.FrozenBackendPe
import all Vane.Pe
import all Vane.Backend.SyncAndEmit
public import Vane.Backend.ValidatePe

public section

/-!
# Verified Translation Validation soundness for C2 single-task Planar Engine compilation

Proves `Vane.Proofs.V2.backend_pe_sound : Vane.Spec.S_c2_pe` (and its unfolded form
`Vane.Proofs.V2.s_c2_pe_unfolded`) by composing:
1. `validateSinglePeHwx_sound`: any `(hwx, info)` accepted by `ValidatePe.validateSinglePeHwx`
   for a `SinglePeAneProgram` executes cleanly under `Vane.Spec.Machine.run` and computes
   `Vane.Spec.peAneSem` at every output coordinate.
2. `compileAneProgram_validated`: every `.ok` return path of `SyncAndEmit.compileAneProgram`
   passes through `finalizeAneCompile`, hence satisfies `ValidatePe.validateSinglePeHwx`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Pe
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. Surface Layout & Coordinate Bijection Lemmas
-- ============================================================================

private theorem surfRow_dvd_64 (d : TensorDims) : surfRow d % 64 = 0 := by
  unfold surfRow alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => exact beq_iff_eq.mp h
  · next h =>
    have hne : (2 * d.w) % 64 ≠ 0 := by simpa using h
    have hlt : (2 * d.w) % 64 < 64 := Nat.mod_lt _ (by omega)
    omega

private theorem surfRow_ge (d : TensorDims) : 2 * d.w ≤ surfRow d := by
  unfold surfRow alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

private theorem surfRow_even (d : TensorDims) : surfRow d % 2 = 0 := by
  have := surfRow_dvd_64 d; omega

private theorem surfPlane_even (d : TensorDims) : surfPlane d % 2 = 0 := by
  unfold surfPlane; rw [Nat.mul_mod, surfRow_even d]; simp

private theorem surfSpan_even (d : TensorDims) : surfSpan d % 2 = 0 := by
  unfold surfSpan; rw [Nat.mul_mod, surfPlane_even d]; simp

private theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even d]; simp
  have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, surfRow_even d]; simp
  omega

private theorem row_col_lt_plane {d : TensorDims} {r col : Nat} (hr : r < d.h) (hw : col < d.w) :
    r * surfRow d + 2 * col < surfPlane d := by
  have hrow := surfRow_ge d
  have h1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hr)

private theorem surfOffset_lt_span {d : TensorDims} {ch r col : Nat}
    (hc : ch < d.c) (hr : r < d.h) (hw : col < d.w) :
    surfOffset d ch r col < surfSpan d := by
  unfold surfOffset surfSpan
  have hrc := row_col_lt_plane hr hw
  have h1 : ch * surfPlane d + r * surfRow d + 2 * col < (ch + 1) * surfPlane d := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hc)

private theorem surfOffset_div_mod (d : TensorDims) (ch : Nat) {r col : Nat}
    (hr : r < d.h) (hw : col < d.w) :
    surfOffset d ch r col / surfPlane d = ch ∧
    surfOffset d ch r col % surfPlane d / surfRow d = r ∧
    surfOffset d ch r col % surfPlane d % surfRow d = 2 * col := by
  have hrc := row_col_lt_plane hr hw
  have hpPos : 0 < surfPlane d := Nat.lt_of_le_of_lt (Nat.zero_le _) hrc
  have hrowGe := surfRow_ge d
  have hrowPos : 0 < surfRow d := by omega
  have hcolLt : 2 * col < surfRow d := by omega
  have hbEq : surfOffset d ch r col = (r * surfRow d + 2 * col) + surfPlane d * ch := by
    unfold surfOffset; rw [Nat.mul_comm (surfPlane d) ch]; omega
  have hdivP : surfOffset d ch r col / surfPlane d = ch := by
    rw [hbEq, Nat.add_mul_div_left _ _ hpPos, Nat.div_eq_of_lt hrc, Nat.zero_add]
  have hmodP : surfOffset d ch r col % surfPlane d = r * surfRow d + 2 * col := by
    rw [hbEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrc]
  have hrcEq : r * surfRow d + 2 * col = 2 * col + surfRow d * r := by
    rw [Nat.mul_comm (surfRow d) r]; omega
  have hdivR : (r * surfRow d + 2 * col) / surfRow d = r := by
    rw [hrcEq, Nat.add_mul_div_left _ _ hrowPos, Nat.div_eq_of_lt hcolLt, Nat.zero_add]
  have hmodR : (r * surfRow d + 2 * col) % surfRow d = 2 * col := by
    rw [hrcEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcolLt]
  exact ⟨hdivP, by rw [hmodP, hdivR], by rw [hmodP, hmodR]⟩

private theorem coordOf_surfOffset {d : TensorDims} {ch r col : Nat}
    (hc : ch < d.c) (hr : r < d.h) (hw : col < d.w) :
    ({ base := 0, row := surfRow d, plane := surfPlane d } : Machine.Port).coordOf
      d.c d.h d.w (surfOffset d ch r col) = some (ch, r, col) := by
  have ⟨h1, h2, h3⟩ := surfOffset_div_mod d ch hr hw
  unfold Machine.Port.coordOf
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, h1, h2, h3]
  have hev : 2 * col % 2 = 0 := by omega
  have hdiv : 2 * col / 2 = col := by omega
  simp [hc, hr, hev, hdiv, hw]

private theorem surfaceOf_size {α : Type} (d : TensorDims) (t : Tensor α d) :
    (surfaceOf d t).size = surfSpan d / 2 := by
  simp [surfaceOf]

private theorem surfaceOf_getD_surfOffset {α : Type} (d : TensorDims) (t : Tensor α d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD (surfOffset d ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hev := surfOffset_even d ch.val r.val col.val
  have hlt := surfOffset_lt_span ch.isLt r.isLt col.isLt
  have hspEv := surfSpan_even d
  have hIdxLt : surfOffset d ch.val r.val col.val / 2 < surfSpan d / 2 := by omega
  have hMul : 2 * (surfOffset d ch.val r.val col.val / 2) = surfOffset d ch.val r.val col.val := by
    omega
  have ⟨h1, h2, h3⟩ := surfOffset_div_mod d ch.val r.isLt col.isLt
  have hdiv : 2 * col.val / 2 = col.val := by omega
  rw [Array.getD_eq_getD_getElem?]
  simp only [surfaceOf, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul, h1, h2, h3,
    ch.isLt, r.isLt, hdiv, col.isLt, and_self]

private theorem allCoords_eq_true (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch < c, ∀ r < h, ∀ col < w, f ch r col = true) :
    Machine.allCoords c h w f = true := by
  unfold Machine.allCoords
  simp only [List.all_eq_true, List.mem_range]
  intro ch hc r hr col hw
  exact hf ch hc r hr col hw

-- ============================================================================
-- 2. Bridges Between `ValidatePe`, `FrozenBackendPe`, and `Machine`
-- ============================================================================

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_ok {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem guardDims_ok {c h w : Nat} {d : TensorDims} {msg : String}
    (hG : guardOk (c == d.c && h == d.h && w == d.w) msg = .ok ()) :
    c = d.c ∧ h = d.h ∧ w = d.w := by
  have hG := guardOk_ok hG
  simp only [Bool.and_eq_true, beq_iff_eq] at hG
  exact ⟨hG.1.1, hG.1.2, hG.2⟩

private theorem requireSome_ok {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem requireNone_ok {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := by
  unfold requireNone at h; cases o with | some _ => cases h | none => rfl

private theorem checkChainReg_sound {α : Type} [PeScalar α]
    {ws : Array DecodedWrite} {addr : Nat} {expected : Option UInt16} {name : String}
    (h : checkChainReg ws addr expected name = .ok ()) :
    Machine.chainConst (α := α) ws addr name =
      .ok (expected.map fun c => PeScalar.const (f16ToF32Bits c)) := by
  unfold checkChainReg at h
  unfold Machine.chainConst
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

private theorem binaryOp_ofWord_regValue (op : PeBinOp) :
    Machine.BinaryOp.ofWord? op.regValue = some (peBinOpToMachine op) := by
  cases op <;> decide

private theorem array_eq_pair {α : Type} {a : Array α} (hsz : a.size = 2)
    {x0 x1 : α} (h0 : a[0]? = some x0) (h1 : a[1]? = some x1) :
    a = #[x0, x1] := by
  cases a with
  | mk l =>
    cases l with
    | nil => simp at hsz
    | cons a0 t =>
      cases t with
      | nil => simp at hsz
      | cons a1 t2 =>
        cases t2 with
        | nil =>
          have h0' : a0 = x0 := by simpa using h0
          have h1' : a1 = x1 := by simpa using h1
          subst h0'; subst h1'; rfl
        | cons _ _ => simp at hsz

private theorem inputFor_pair_left {α : Type} {in0 in1 s : ValidatedSurface}
    {sx sz : Machine.Surface α} (hs : s.sect.addr = in0.sect.addr) :
    Machine.inputFor #[in0, in1] #[sx, sz] s = .ok sx := by
  unfold Machine.inputFor
  have hzip : (#[in0, in1]).zip #[sx, sz] = #[(in0, sx), (in1, sz)] := by rw [← Array.toList_inj]; simp
  have hfind : (#[(in0, sx), (in1, sz)]).find? (fun p => p.1.sect.addr == s.sect.addr) =
      some (in0, sx) := by simp [hs]
  rw [hzip, hfind]; rfl

private theorem inputFor_pair_right {α : Type} {in0 in1 s : ValidatedSurface}
    {sx sz : Machine.Surface α}
    (hne : in0.sect.addr ≠ in1.sect.addr) (hs : s.sect.addr = in1.sect.addr) :
    Machine.inputFor #[in0, in1] #[sx, sz] s = .ok sz := by
  unfold Machine.inputFor
  have hzip : (#[in0, in1]).zip #[sx, sz] = #[(in0, sx), (in1, sz)] := by rw [← Array.toList_inj]; simp
  have hfind : (#[(in0, sx), (in1, sz)]).find? (fun p => p.1.sect.addr == s.sect.addr) =
      some (in1, sz) := by simp [hs, hne]
  rw [hzip, hfind]; rfl

private theorem checkExpectedPort_elim {s : ValidatedSurface} {p : Machine.Port} {d : TensorDims}
    {name : String} (h : checkExpectedPort s p d name = .ok ()) :
    Machine.checkPort s p d.c d.h d.w name = .ok () ∧
    p = { base := 0, row := surfRow d, plane := surfPlane d } ∧
    s.span.toNat = surfSpan d := by
  unfold checkExpectedPort at h
  obtain ⟨_, hcp, h⟩ := except_bind_ok h
  obtain ⟨_, hbase, h⟩ := except_bind_ok h
  obtain ⟨_, hrow, h⟩ := except_bind_ok h
  obtain ⟨_, hplane, hspan⟩ := except_bind_ok h
  have hbase := beq_iff_eq.mp (guardOk_ok hbase)
  have hrow := beq_iff_eq.mp (guardOk_ok hrow)
  have hplane := beq_iff_eq.mp (guardOk_ok hplane)
  have hspan := beq_iff_eq.mp (guardOk_ok hspan)
  refine ⟨hcp, ?_, hspan⟩
  cases p; simp only at hbase hrow hplane; rw [hbase, hrow, hplane]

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
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok hVal; have hKnown := requireNone_ok hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal⟩ := except_bind_ok hVal; dsimp only at hVal
  obtain ⟨_, hcd, hVal1⟩ := except_bind_ok hVal
  rcases guardDims_ok hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hIo, hVal2⟩ := except_bind_ok hVal1
  obtain ⟨_, hSrc2, hVal3⟩ := except_bind_ok hVal2
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok hSrc2)
  obtain ⟨_, hSizes, hVal4⟩ := except_bind_ok hVal3
  have hSizes := guardOk_ok hSizes; simp only [Bool.and_eq_true, beq_iff_eq] at hSizes
  obtain ⟨_, _, hVal5⟩ := except_bind_ok hVal4
  obtain ⟨_, _, hVal6⟩ := except_bind_ok hVal5
  obtain ⟨⟨sIn, src⟩, hDecIn, hVal7⟩ := except_bind_ok hVal6; dsimp only at hVal7
  obtain ⟨⟨sOut, dst⟩, hDecOut, hVal8⟩ := except_bind_ok hVal7; dsimp only at hVal8
  obtain ⟨_, _, hVal9⟩ := except_bind_ok hVal8
  obtain ⟨_, _, hVal10⟩ := except_bind_ok hVal9
  obtain ⟨_, hExpIn, hExpOut⟩ := except_bind_ok hVal10
  have ⟨hChkIn, hSrcEq, hSpanIn⟩ := checkExpectedPort_elim hExpIn
  have ⟨hChkOut, hDstEq, hSpanOut⟩ := checkExpectedPort_elim hExpOut
  have hAllRead : Machine.allCoords d.c d.h d.w
      (fun ch r col => ((surfaceOf d x).getD (src.offset ch r col / 2) none).isSome) = true := by
    apply allCoords_eq_true
    intro ch hch r hr col hcol
    have hOff : src.offset ch r col = surfOffset d ch r col := by
      rw [hSrcEq]; simp [Machine.Port.offset, surfOffset]
    rw [hOff, surfaceOf_getD_surfOffset d x ⟨ch, hch⟩ ⟨r, hr⟩ ⟨col, hcol⟩]; rfl
  have hInpSz : (surfaceOf d x).size = sIn.span.toNat / 2 := by rw [surfaceOf_size, hSpanIn]
  let y : Machine.Surface α := Array.ofFn (n := sOut.span.toNat / 2) fun i =>
    match dst.coordOf d.c d.h d.w (2 * i.val) with
    | some (ch, r, col) => ((surfaceOf d x).getD (src.offset ch r col / 2) none).map f
    | none => none
  refine ⟨y, ?_, ?_⟩
  · unfold Machine.runOneSrc
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hIo, hSizes.1, hSizes.2, hDecIn, hDecOut, hChkIn, hChkOut,
        hInpSz, hAllRead, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, Bool.not_true,
        ↓reduceIte, bind, Except.bind, pure, Except.pure,
        show #[surfaceOf d x][0]? = some (surfaceOf d x) from rfl,
        show #[surfaceOf d x].size = 1 from rfl]; rfl
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hIo, hv, hSizes.1, hSizes.2, hDecIn, hDecOut, hChkIn, hChkOut,
        hInpSz, hAllRead, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, Bool.not_true,
        ↓reduceIte, bind, Except.bind, pure, Except.pure,
        show #[surfaceOf d x][0]? = some (surfaceOf d x) from rfl,
        show #[surfaceOf d x].size = 1 from rfl]; rfl
  · intro ch r col
    have hev := surfOffset_even d ch.val r.val col.val
    have hlt := surfOffset_lt_span ch.isLt r.isLt col.isLt
    have hspEv := surfSpan_even d
    have hIdxLt : surfOffset d ch.val r.val col.val / 2 < sOut.span.toNat / 2 := by
      rw [hSpanOut]; omega
    have hMul : 2 * (surfOffset d ch.val r.val col.val / 2) =
        surfOffset d ch.val r.val col.val := by omega
    rw [elem, Array.getD_eq_getD_getElem?]
    simp only [y, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul, hDstEq,
      coordOf_surfOffset ch.isLt r.isLt col.isLt]
    have hOff : src.offset ch.val r.val col.val = surfOffset d ch.val r.val col.val := by
      rw [hSrcEq]; simp [Machine.Port.offset, surfOffset]
    rw [hOff, surfaceOf_getD_surfOffset d x ch r col]; rfl

private theorem bcast_read_surface {α : Type} {d dout : TensorDims}
    (hb : BcastValid d dout) (t : Tensor α d)
    (ch : Fin dout.c) (r : Fin dout.h) (col : Fin dout.w) :
    (surfaceOf d t).getD
      (({ base := 0, row := surfRow d, plane := surfPlane d } : Machine.Port).offset
        (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val)
        (Machine.bcastIdx d.w col.val) / 2) none =
      some (t.bget hb ch r col) := by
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
  have hOff : ({ base := 0, row := surfRow d, plane := surfPlane d } : Machine.Port).offset
      (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val) (Machine.bcastIdx d.w col.val) =
      surfOffset d (Machine.bcastIdx d.c ch.val) (Machine.bcastIdx d.h r.val)
        (Machine.bcastIdx d.w col.val) := by
    simp [Machine.Port.offset, surfOffset]
  rw [hOff, surfaceOf_getD_surfOffset d t ⟨_, hcB⟩ ⟨_, hrB⟩ ⟨_, hwB⟩]; rfl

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
  unfold validateTwoSrc at hVal
  obtain ⟨wOp, hOpFind, hVal⟩ := except_bind_ok hVal; have hOpFind := requireSome_ok hOpFind
  obtain ⟨_, hOpVal, hVal⟩ := except_bind_ok hVal; have hOpVal := beq_iff_eq.mp (guardOk_ok hOpVal)
  obtain ⟨_, hKnown, hVal⟩ := except_bind_ok hVal; have hKnown := requireNone_ok hKnown
  obtain ⟨⟨c, h, w⟩, hDims, hVal1⟩ := except_bind_ok hVal; dsimp only at hVal1
  obtain ⟨_, hcd, hVal2⟩ := except_bind_ok hVal1
  rcases guardDims_ok hcd with ⟨rfl, rfl, rfl⟩
  obtain ⟨bcast, hBcastReg, hVal3⟩ := except_bind_ok hVal2
  obtain ⟨⟨c1, h1, w1⟩, hSrc1Dims, hVal4⟩ := except_bind_ok hVal3; dsimp only at hVal4
  obtain ⟨⟨c2, h2, w2⟩, hSrc2Dims, hVal5⟩ := except_bind_ok hVal4; dsimp only at hVal5
  let hw1 := if rev then dz else dx
  let hw2 := if rev then dx else dz
  obtain ⟨_, hc1, hVal6⟩ := except_bind_ok hVal5; rcases guardDims_ok hc1 with ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hc2, hVal7⟩ := except_bind_ok hVal6; rcases guardDims_ok hc2 with ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hIo, hVal8⟩ := except_bind_ok hVal7
  obtain ⟨wS2Cfg, hS2CfgReg, hVal9⟩ := except_bind_ok hVal8
  obtain ⟨_, hS2CfgVal, hVal10⟩ := except_bind_ok hVal9
  have hS2CfgVal := beq_iff_eq.mp (guardOk_ok hS2CfgVal)
  obtain ⟨wS2Fmt, hS2FmtReg, hVal11⟩ := except_bind_ok hVal10
  obtain ⟨_, hS2FmtVal, hVal12⟩ := except_bind_ok hVal11
  have hS2FmtVal := beq_iff_eq.mp (guardOk_ok hS2FmtVal)
  obtain ⟨_, hSizes, hVal13⟩ := except_bind_ok hVal12
  have hSizes := guardOk_ok hSizes; simp only [Bool.and_eq_true, beq_iff_eq] at hSizes
  obtain ⟨in0, hin0, hVal14⟩ := except_bind_ok hVal13; have hin0 := requireSome_ok hin0
  obtain ⟨in1, hin1, hVal15⟩ := except_bind_ok hVal14; have hin1 := requireSome_ok hin1
  obtain ⟨_, _, hVal16⟩ := except_bind_ok hVal15
  obtain ⟨_, hAddrNeB, hVal17⟩ := except_bind_ok hVal16
  have hAddrNe : in0.sect.addr ≠ in1.sect.addr := bne_iff_ne.mp (guardOk_ok hAddrNeB)
  obtain ⟨_, hSpan0, hVal18⟩ := except_bind_ok hVal17; have hSpan0 := beq_iff_eq.mp (guardOk_ok hSpan0)
  obtain ⟨_, hSpan1, hVal19⟩ := except_bind_ok hVal18; have hSpan1 := beq_iff_eq.mp (guardOk_ok hSpan1)
  obtain ⟨⟨s1, p1⟩, hDec1, hVal20⟩ := except_bind_ok hVal19; dsimp only at hVal20
  obtain ⟨⟨s2, p2⟩, hDec2, hVal21⟩ := except_bind_ok hVal20; dsimp only at hVal21
  obtain ⟨⟨sOut, dst⟩, hDecOut, hVal22⟩ := except_bind_ok hVal21; dsimp only at hVal22
  obtain ⟨_, hS1Addr, hVal23⟩ := except_bind_ok hVal22; have hS1Addr := beq_iff_eq.mp (guardOk_ok hS1Addr)
  obtain ⟨_, hS2Addr, hVal24⟩ := except_bind_ok hVal23; have hS2Addr := beq_iff_eq.mp (guardOk_ok hS2Addr)
  obtain ⟨_, _, hVal25⟩ := except_bind_ok hVal24
  obtain ⟨_, hExp1, hVal26⟩ := except_bind_ok hVal25
  obtain ⟨_, hExp2, hExpOut⟩ := except_bind_ok hVal26
  have ⟨hChk1, hP1Eq, _⟩ := checkExpectedPort_elim hExp1
  have ⟨hChk2, hP2Eq, _⟩ := checkExpectedPort_elim hExp2
  have ⟨hChkOut, hDstEq, hSpanOut⟩ := checkExpectedPort_elim hExpOut
  have hInsEq : info.surfaces.filter (·.direction == .input) = #[in0, in1] :=
    array_eq_pair hSizes.1 hin0 hin1
  have hZipAll : ((info.surfaces.filter (·.direction == .input)).zip
      #[surfaceOf dx x, surfaceOf dz z]).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [hInsEq]
    have hzip : (#[in0, in1]).zip #[surfaceOf dx x, surfaceOf dz z] =
        #[(in0, surfaceOf dx x), (in1, surfaceOf dz z)] := by rw [← Array.toList_inj]; simp
    rw [hzip]
    simp [surfaceOf_size, hSpan0, hSpan1]
  have hInp1 : Machine.inputFor (info.surfaces.filter (·.direction == .input))
      #[surfaceOf dx x, surfaceOf dz z] s1 =
      .ok (if rev then surfaceOf dz z else surfaceOf dx x) := by
    rw [hInsEq]; cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hS1Addr ⊢; exact inputFor_pair_left hS1Addr
    · simp only [↓reduceIte] at hS1Addr ⊢; exact inputFor_pair_right hAddrNe hS1Addr
  have hInp2 : Machine.inputFor (info.surfaces.filter (·.direction == .input))
      #[surfaceOf dx x, surfaceOf dz z] s2 =
      .ok (if rev then surfaceOf dx x else surfaceOf dz z) := by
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
        (Machine.bcastIdx hw2.w col) / 2) none).isSome) = true := by
    apply allCoords_eq_true; intro ch hch r hr col hcol
    have ⟨hr1, hr2⟩ := hRead12 ⟨ch, hch⟩ ⟨r, hr⟩ ⟨col, hcol⟩; rw [hr1, hr2]; rfl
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
  refine ⟨y, ?_, ?_⟩
  · unfold Machine.runTwoSrc
    simp only [hOpFind, hOpVal, binaryOp_ofWord_regValue, hKnown, hDims, hBcastReg,
      hSrc1Dims, hSrc2Dims, hIo, hS2CfgReg, hS2CfgVal, hS2FmtReg, hS2FmtVal,
      hSizes.1, hSizes.2, hDec1, hDec2, hDecOut, hChk1, hChk2, hChkOut, hZipAll,
      hInp1, hInp2, hAllRead, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      Bool.not_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      show #[surfaceOf dx x, surfaceOf dz z].size = 2 from rfl]; rfl
  · intro ch r col
    have hev := surfOffset_even (bcastDims dx dz) ch.val r.val col.val
    have hlt := surfOffset_lt_span ch.isLt r.isLt col.isLt
    have hspEv := surfSpan_even (bcastDims dx dz)
    have hIdxLt : surfOffset (bcastDims dx dz) ch.val r.val col.val / 2 < sOut.span.toNat / 2 := by
      rw [hSpanOut]; omega
    have hMul : 2 * (surfOffset (bcastDims dx dz) ch.val r.val col.val / 2) =
        surfOffset (bcastDims dx dz) ch.val r.val col.val := by omega
    have ⟨hr1, hr2⟩ := hRead12 ch r col
    rw [elem, Array.getD_eq_getD_getElem?]
    simp only [y, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul, hDstEq,
      coordOf_surfOffset ch.isLt r.isLt col.isLt, hr1, hr2, Option.bind_some,
      Option.map_some, peBinarySem]
    cases rev <;> rfl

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
  unfold validateSinglePeHwx at hVal
  rw [hDesc] at hVal
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok hVal
  obtain ⟨task, hT0, hVal⟩ := except_bind_ok hVal; have hT0 := requireSome_ok hT0
  obtain ⟨_, hTsz, hVal⟩ := except_bind_ok hVal; have hTsz := beq_iff_eq.mp (guardOk_ok hTsz)
  dsimp only at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok hVal; have hNodupB := guardOk_ok hNodupB
  obtain ⟨_, hCls, hVal⟩ := except_bind_ok hVal
  have hCls : (classifyTask task != .peOp) = false := by simp [bne, guardOk_ok hCls]
  obtain ⟨peComW, hPeComReg, hVal⟩ := except_bind_ok hVal
  obtain ⟨mode, hModeDec, hVal⟩ := except_bind_ok hVal
  cases desc with
  | abs d =>
    obtain ⟨_, hMode, hVal⟩ := except_bind_ok hVal; have hMode := beq_iff_eq.mp (guardOk_ok hMode)
    obtain ⟨wOp, hOp, hVal⟩ := except_bind_ok hVal; have hOp := requireSome_ok hOp
    obtain ⟨_, hOpV, hVal⟩ := except_bind_ok hVal; have hOpV := beq_iff_eq.mp (guardOk_ok hOpV)
    obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.knownRegs d
      hVal UnaryOp.abs.apply xs
    refine ⟨y, ?_, hyElem⟩
    unfold Machine.run
    simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hPeComReg, hModeDec, hMode, hOp, hOpV,
      bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      beq_self_eq_true, bind, Except.bind, SinglePeAneDesc.inputSurfaces]
    exact hyRun
  | square d =>
    obtain ⟨_, hMode, hVal⟩ := except_bind_ok hVal; have hMode := beq_iff_eq.mp (guardOk_ok hMode)
    obtain ⟨wOp, hOp, hVal⟩ := except_bind_ok hVal; have hOp := requireSome_ok hOp
    obtain ⟨_, hOpV, hVal⟩ := except_bind_ok hVal; have hOpV := beq_iff_eq.mp (guardOk_ok hOpV)
    obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.knownRegs d
      hVal UnaryOp.square.apply xs
    refine ⟨y, ?_, hyElem⟩
    unfold Machine.run
    simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hPeComReg, hModeDec, hMode, hOp, hOpV,
      bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      show (peOpSquareValue == peOpAbsValue) = false from rfl,
      beq_self_eq_true, bind, Except.bind, SinglePeAneDesc.inputSurfaces]
    exact hyRun
  | chain d inScale bias scale =>
    obtain ⟨_, hMode, hVal⟩ := except_bind_ok hVal; have hMode := beq_iff_eq.mp (guardOk_ok hMode)
    obtain ⟨_, hNoOpB, hVal⟩ := except_bind_ok hVal; have hNoOpB := requireNone_ok hNoOpB
    obtain ⟨_, hAnyConst, hVal⟩ := except_bind_ok hVal; have hAnyConst := guardOk_ok hAnyConst
    obtain ⟨_, hInS, hVal⟩ := except_bind_ok hVal
    obtain ⟨_, hBias, hVal⟩ := except_bind_ok hVal
    obtain ⟨_, hScale, hOne⟩ := except_bind_ok hVal
    have hcInS := checkChainReg_sound (α := α) hInS
    have hcBias := checkChainReg_sound (α := α) hBias
    have hcScale := checkChainReg_sound (α := α) hScale
    have hNotAllNone :
        ((inScale.map fun h => PeScalar.const (α := α) (f16ToF32Bits h)).isNone &&
         (bias.map fun h => PeScalar.const (α := α) (f16ToF32Bits h)).isNone &&
         (scale.map fun h => PeScalar.const (α := α) (f16ToF32Bits h)).isNone) = false := by
      cases inScale <;> cases bias <;> cases scale <;> simp at hAnyConst ⊢
    obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.chainRegs d
      hOne
      (Machine.chainApply
        (inScale.map fun h => PeScalar.const (f16ToF32Bits h))
        (bias.map fun h => PeScalar.const (f16ToF32Bits h))
        (scale.map fun h => PeScalar.const (f16ToF32Bits h)))
      xs
    refine ⟨y, ?_, hyElem⟩
    unfold Machine.run
    simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hPeComReg, hModeDec, hMode, hNoOpB,
      hcInS, hcBias, hcScale, hNotAllNone,
      bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      bind, Except.bind, SinglePeAneDesc.inputSurfaces]
    exact hyRun
  | binary binOp rev dx dz =>
    obtain ⟨_, hMode, hVal⟩ := except_bind_ok hVal; have hMode := beq_iff_eq.mp (guardOk_ok hMode)
    obtain ⟨y, hyRun, hyElem⟩ := validateTwoSrc_sound info task.writes binOp rev dx dz
      hValid.1 hValid.2 hVal xs.1 xs.2
    refine ⟨y, ?_, hyElem⟩
    unfold Machine.run
    simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hPeComReg, hModeDec, hMode,
      bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, bind, Except.bind, SinglePeAneDesc.inputSurfaces]
    exact hyRun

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

private theorem finalizeAneCompile_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSinglePeHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (c.verifySummary.total == 1) = true
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨_, hVal, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    split at h
    · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok h; cases hPure; exact hVal)
    · split at h
      · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok h; cases hPure; exact hVal)
      · cases h; exact hVal
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok h; cases hPure; simp [htot] at h1)
    · split at h
      · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok h; cases hPure; simp [htot] at h1)
      · cases h; simp [htot] at h1

/-- Every single-task `.ok (aneOut, cm)` returned by `compileAneProgram aneIn` has passed
    `validateSinglePeHwx` against the caller's input program `aneIn`. -/
theorem compileAneProgram_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSinglePeHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    exact finalizeAneCompile_sound h htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    exact finalizeAneCompile_sound h htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_sound h htot
        | (cases h; exact finalizeAneCompile_sound ‹_› htot)
        | (obtain ⟨_, _, h⟩ := except_bind_ok h)
        | split at h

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

end Vane.Proofs.V2
