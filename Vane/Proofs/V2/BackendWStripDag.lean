module

public import Vane.Backend.ValidateWStripDag
public import Vane.Spec.CoreFp16Sem
public import Vane.Proofs.V2.BackendDag.Core
import Vane.Proofs.V2.BackendDag
import Vane.Proofs.V2.BackendNeAct

public section

/-!
# Verified W/Sequence-Strip (`stripAxis == 3`) Multi-Output DAG Soundness Proof

Proves:
1. Non-NaN `neNorm` invariance (`neNorm_eq_of_not_nan`, `evalDagUnaryOp_neNorm`,
   `peF16Binary_neNorm_left`, `peF16Binary_neNorm_right`, `macProd_neNorm`,
   `evalDagNodes_wStrip_neNorm`): for every non-NaN fp16 input, `w_slice`'s `neNorm`
   normalization produces the exact same output tensor across all W-strip-eligible
   `DagAneNode`s (`unary`, non-broadcast `binary`, dense `1x1` `s=(1,1)` `pad=(0,0)` `neConv`).
2. Pointwise W-strip evaluation equivalence (`evalDagNodes_stripNodeW`).
3. `outputWStripSurfRegionAt` column-band & packed-slot disjointness preservation under
   `memRegionEquiv` (`outputWStrip_outside_slot`, `outputWStrip_outside_col`).
4. Strip-level and full-program soundness:
   - `validateWSliceTasks_sound`
   - `validateWStitchTasks_sound`
   - `validateWStripLoop_sound`
   - `validateWStripDagHwx_sound`
   - `validateWStripDagHwx_strict_extract`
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
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.Cascade
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateWStripDag
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 1. Small `Except` / `forIn` / Arithmetic Helpers
-- ============================================================================

private theorem ex_bind_ws {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_ws {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem requireSome_ws {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem forIn_list_except_yield_ws {α : Type} {f : α → Except String (ForInStep Unit)}
    (hYield : ∀ x s, f x = .ok s → s = .yield ()) :
    ∀ (l : List α),
      forIn (m := Except String) l () (fun x _ => f x) = .ok () →
      ∀ x ∈ l, f x = .ok (.yield ())
  | [], _, _, hm => nomatch hm
  | a :: rest, h, x, hm => by
    rw [List.forIn_cons] at h
    obtain ⟨step, hFa, hRest⟩ := ex_bind_ws h
    have hY : step = .yield () := hYield a step hFa
    subst hY
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hFa
    · exact forIn_list_except_yield_ws hYield rest hRest x hm'

private theorem ceilDiv_mul_ge_ws {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hne : (b == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  rw [Nat.mul_comm b] at hdm
  omega

private theorem stripOutBand_lt_full_ws {wFull stripW s : Nat} (hb : 0 < stripW)
    (hs : s < ceilDiv wFull stripW) : s * stripW < wFull := by
  unfold ceilDiv at hs
  have hne : (stripW == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs
  have h1 : s + 1 ≤ (wFull + stripW - 1) / stripW := hs
  have h2 : (s + 1) * stripW ≤ (wFull + stripW - 1) / stripW * stripW := Nat.mul_le_mul_right stripW h1
  have h3 := Nat.div_add_mod (wFull + stripW - 1) stripW
  rw [Nat.mul_comm stripW] at h3
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem surfRow_even_ws (d : TensorDims) : surfRow d % 2 = 0 := by
  have h64 := alignUp64_dvd (2 * d.w)
  unfold surfRow; omega

private theorem surfPlane_even_ws (d : TensorDims) : surfPlane d % 2 = 0 := by
  unfold surfPlane; rw [Nat.mul_mod, surfRow_even_ws d]; simp

private theorem surfOffset_even_ws (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even_ws d]; simp
  have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, surfRow_even_ws d]; simp
  omega

private theorem alignUp64_add_mul64 (a b : Nat) (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hMod : (a + b) % 64 = b % 64 := by rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod]
  rw [hMod]
  split <;> omega

private theorem alignUp64_of_dvd (a : Nat) (ha : a % 64 = 0) : alignUp a 64 = a := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, ha,
    beq_self_eq_true, ↓reduceIte]

private theorem alignUp64_mono {a b : Nat} (hle : a ≤ b) : alignUp a 64 ≤ alignUp b 64 :=
  alignUp64_le_of_le_dvd (Nat.le_trans hle (alignUp64_ge b)) (alignUp64_dvd b)

-- ============================================================================
-- 2. `packedOutOffset` Arithmetic & Disjointness Lemmas
-- ============================================================================

theorem packedOutOffset_go_shift (outs : Array DagAneOutput) (oi : Nat) :
    ∀ (rem j acc : Nat), rem = min oi outs.size - j →
      packedOutOffset.go outs oi j acc = acc + packedOutOffset.go outs oi j 0
  | 0, j, acc, hrem => by
    unfold packedOutOffset.go
    have hnot : ¬ j < min oi outs.size := by omega
    simp [hnot]
  | r + 1, j, acc, hrem => by
    unfold packedOutOffset.go
    have hlt : j < min oi outs.size := by omega
    simp only [hlt, ↓reduceDIte]
    have ih1 := packedOutOffset_go_shift outs oi r (j + 1) (acc + surfSpan outs[j].dims) (by omega)
    have ih2 := packedOutOffset_go_shift outs oi r (j + 1) (0 + surfSpan outs[j].dims) (by omega)
    rw [ih1, ih2]; omega

theorem packedOutOffset_succ {outs : Array DagAneOutput} {oi : Nat} (hoi : oi < outs.size) :
    packedOutOffset outs (oi + 1) = packedOutOffset outs oi + surfSpan outs[oi].dims := by
  have hGo : ∀ (rem j : Nat), rem = oi - j → j ≤ oi →
      packedOutOffset.go outs (oi + 1) j 0 = packedOutOffset.go outs oi j 0 + surfSpan outs[oi].dims := by
    intro rem
    induction rem with
    | zero =>
      intro j hrem hj
      have hjEq : j = oi := by omega
      subst hjEq
      have h1 : j < min (j + 1) outs.size := by omega
      have h2 : ¬ j < min j outs.size := by omega
      have h3 : ¬ j + 1 < min (j + 1) outs.size := by omega
      conv => lhs; unfold packedOutOffset.go
      simp only [h1, ↓reduceDIte]
      conv => lhs; unfold packedOutOffset.go
      simp only [h3, ↓reduceDIte]
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [h2, ↓reduceDIte]
    | succ r ih =>
      intro j hrem hj
      have hlt1 : j < min (oi + 1) outs.size := by omega
      have hlt2 : j < min oi outs.size := by omega
      conv => lhs; unfold packedOutOffset.go
      simp only [hlt1, ↓reduceDIte]
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [hlt2, ↓reduceDIte]
      rw [packedOutOffset_go_shift outs (oi + 1) (min (oi + 1) outs.size - (j + 1)) (j + 1) _ rfl,
          packedOutOffset_go_shift outs oi (min oi outs.size - (j + 1)) (j + 1) _ rfl,
          ih (j + 1) (by omega) (by omega)]
      omega
  unfold packedOutOffset
  exact hGo oi 0 (by omega) (Nat.zero_le _)

theorem packedOutOffset_mono {outs : Array DagAneOutput} {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ outs.size) :
    packedOutOffset outs a ≤ packedOutOffset outs b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact Nat.le_refl _
  | succ k ih =>
    by_cases hEq : a = k + 1
    · subst hEq; exact Nat.le_refl _
    · have h1 := ih (by omega) (by omega)
      rw [packedOutOffset_succ (by omega)]
      omega

theorem packedOutOffset_slot_le {outs : Array DagAneOutput} {oj oi : Nat}
    (hlt : oj < oi) (hoi : oi ≤ outs.size) :
    packedOutOffset outs oj + surfSpan (outs[oj]'(by omega)).dims ≤ packedOutOffset outs oi := by
  have h1 : packedOutOffset outs (oj + 1) = packedOutOffset outs oj + surfSpan (outs[oj]'(by omega)).dims :=
    packedOutOffset_succ (by omega)
  rw [← h1]
  exact packedOutOffset_mono (by omega) hoi

theorem surfOffset_lt_surfSpan {d : TensorDims} {ch r col : Nat}
    (hch : ch < d.c) (hr : r < d.h) (hcol : col < d.w) :
    surfOffset d ch r col < surfSpan d := by
  have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hcolLt : 2 * col < surfRow d := by omega
  have hrcLt : r * surfRow d + 2 * col < surfPlane d := by
    unfold surfPlane
    have h1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (r + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ hr
    omega
  unfold surfOffset surfSpan
  have h1 : ch * surfPlane d + (r * surfRow d + 2 * col) < (ch + 1) * surfPlane d := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (ch + 1) * surfPlane d ≤ d.c * surfPlane d := Nat.mul_le_mul_right _ hch
  omega

-- ============================================================================
-- 3. Non-NaN `neNorm` Invariance Across All W-Strip-Eligible Ops
-- ============================================================================

private theorem uint16_and_fc00_eq_of_low10_zero {u : UInt16} (h : (u &&& 0x03ff) = 0) :
    u &&& 0xfc00 = u := by
  apply UInt16.eq_of_toBitVec_eq
  have hbv : u.toBitVec &&& (0x03ff : BitVec 16) = (0 : BitVec 16) := by
    have := congrArg UInt16.toBitVec h
    simpa using this
  have hOr : (0xfc00 : BitVec 16) ||| (0x03ff : BitVec 16) = BitVec.allOnes 16 := rfl
  calc
    (u &&& 0xfc00).toBitVec
      = u.toBitVec &&& (0xfc00 : BitVec 16) := rfl
    _ = (u.toBitVec &&& (0xfc00 : BitVec 16)) ||| (0 : BitVec 16) := by simp
    _ = (u.toBitVec &&& (0xfc00 : BitVec 16)) ||| (u.toBitVec &&& (0x03ff : BitVec 16)) := by rw [hbv]
    _ = u.toBitVec &&& ((0xfc00 : BitVec 16) ||| (0x03ff : BitVec 16)) := by rw [BitVec.and_or_distrib_left]
    _ = u.toBitVec &&& BitVec.allOnes 16 := by rw [hOr]
    _ = u.toBitVec := BitVec.and_allOnes

/-- For every non-NaN fp16 word `u`, `neNorm u` only maps `-0.0` (`0x8000`) to `+0.0` (`0x0000`)
    and leaves every other bit pattern untouched. -/
theorem neNorm_eq_of_not_nan {u : UInt16} (h : isF16NaN u = false) :
    neNorm u = if u == 0x8000 then 0x0000 else u := by
  unfold neNorm
  by_cases hNeg0 : (u == 0x8000) = true
  · simp [hNeg0]
  · simp only [hNeg0]
    by_cases hExp : ((u &&& 0x7c00) == 0x7c00) = true
    · simp only [hExp, ↓reduceIte]
      unfold isF16NaN at h
      simp only [hExp, Bool.true_and, bne_eq_false_iff_eq] at h
      exact uint16_and_fc00_eq_of_low10_zero h
    · simp [hExp]

private theorem f16Exact_sigAt_zero (neg : Bool) (e e' : Int) :
    F16Exact.sigAt ⟨neg, 0, e⟩ e' = 0 := by
  unfold F16Exact.sigAt
  simp

private theorem f16Exact_round16_zero (neg : Bool) (e : Int) :
    F16Exact.round16 ⟨neg, 0, e⟩ = 0 := by
  unfold F16Exact.round16
  simp

private theorem f16Exact_add_zero_left (neg1 neg2 : Bool) (e : Int) (b : F16Exact) :
    F16Exact.add ⟨neg1, 0, e⟩ b = F16Exact.add ⟨neg2, 0, e⟩ b := by
  unfold F16Exact.add
  simp [f16Exact_sigAt_zero]

private theorem f16Exact_add_zero_right (a : F16Exact) (neg1 neg2 : Bool) (e : Int) :
    F16Exact.add a ⟨neg1, 0, e⟩ = F16Exact.add a ⟨neg2, 0, e⟩ := by
  unfold F16Exact.add
  simp [f16Exact_sigAt_zero]

private theorem f16Exact_le_zero_left (neg1 neg2 : Bool) (e : Int) (b : F16Exact) :
    F16Exact.le ⟨neg1, 0, e⟩ b = F16Exact.le ⟨neg2, 0, e⟩ b := by
  unfold F16Exact.le
  simp [f16Exact_sigAt_zero]

private theorem f16Exact_le_zero_right (a : F16Exact) (neg1 neg2 : Bool) (e : Int) :
    F16Exact.le a ⟨neg1, 0, e⟩ = F16Exact.le a ⟨neg2, 0, e⟩ := by
  unfold F16Exact.le
  simp [f16Exact_sigAt_zero]

private theorem f16Exact_round16_chainApply_zero (inScale bias scale : Option F16Exact)
    (neg1 neg2 : Bool) (e : Int) :
    F16Exact.round16 (chainApply inScale bias scale ⟨neg1, 0, e⟩) =
      F16Exact.round16 (chainApply inScale bias scale ⟨neg2, 0, e⟩) := by
  have hMul0 : ∀ (n : Bool) (e0 : Int) (k : F16Exact),
      PeScalar.step (PeScalar.mul (⟨n, 0, e0⟩ : F16Exact) k) = ⟨n != k.neg, 0, e0 + k.exp⟩ := by
    intro n e0 k
    change F16Exact.round11 ⟨n != k.neg, 0 * k.mag, e0 + k.exp⟩ = _
    simp [F16Exact.round11]
  unfold chainApply
  cases inScale with
  | none =>
    cases bias with
    | some bk =>
      dsimp only
      have hAdd : PeScalar.add (⟨neg1, 0, e⟩ : F16Exact) bk = PeScalar.add (⟨neg2, 0, e⟩ : F16Exact) bk :=
        f16Exact_add_zero_left neg1 neg2 e bk
      rw [hAdd]
    | none =>
      cases scale with
      | none =>
        dsimp only [PeScalar.roundOut]
        rw [f16Exact_round16_zero neg1 e, f16Exact_round16_zero neg2 e]
      | some sk =>
        dsimp only [PeScalar.roundOut]
        rw [hMul0 neg1 e sk, hMul0 neg2 e sk, f16Exact_round16_zero, f16Exact_round16_zero]
  | some k =>
    cases bias with
    | some bk =>
      dsimp only
      rw [hMul0 neg1 e k, hMul0 neg2 e k]
      have hAdd : PeScalar.add (⟨neg1 != k.neg, 0, e + k.exp⟩ : F16Exact) bk =
          PeScalar.add (⟨neg2 != k.neg, 0, e + k.exp⟩ : F16Exact) bk :=
        f16Exact_add_zero_left _ _ _ bk
      rw [hAdd]
    | none =>
      cases scale with
      | none =>
        dsimp only [PeScalar.roundOut]
        rw [hMul0 neg1 e k, hMul0 neg2 e k, f16Exact_round16_zero, f16Exact_round16_zero]
      | some sk =>
        dsimp only [PeScalar.roundOut]
        rw [hMul0 neg1 e k, hMul0 neg2 e k, hMul0 _ _ sk, hMul0 _ _ sk,
            f16Exact_round16_zero, f16Exact_round16_zero]

theorem peF16Unary_neNorm (op : UnaryOp) {u : UInt16} (h : isF16NaN u = false) :
    peF16Unary op (neNorm u) = peF16Unary op u := by
  rw [neNorm_eq_of_not_nan h]
  by_cases h0 : (u == 0x8000) = true
  · have hu : u = 0x8000 := beq_iff_eq.mp h0
    subst hu
    cases op <;> rfl
  · simp [h0]

theorem peF16Chain_neNorm (inScale bias scale : Option F16Exact) {u : UInt16}
    (h : isF16NaN u = false) :
    peF16Chain inScale bias scale (neNorm u) = peF16Chain inScale bias scale u := by
  rw [neNorm_eq_of_not_nan h]
  by_cases h0 : (u == 0x8000) = true
  · have hu : u = 0x8000 := beq_iff_eq.mp h0
    subst hu
    simp only [beq_self_eq_true, ↓reduceIte, peF16Chain]
    exact f16Exact_round16_chainApply_zero inScale bias scale false true (-24)
  · simp [h0]

theorem neActOpDesc_eval_neNorm (op : NeActOpDesc) {u : UInt16} (h : isF16NaN u = false) :
    op.eval (neNorm u) = op.eval u := by
  cases op with
  | generalLut tbl preScale shift? =>
    exact lutTable_eval_neNorm tbl preScale shift? (neNorm_eq_of_not_nan h) false
  | _ => simp only [NeActOpDesc.eval, neRelu, neNorm_neNorm]

theorem evalDagUnaryOp_neNorm (op : DagNodeOp) {u : UInt16} (h : isF16NaN u = false) :
    evalDagUnaryOp op (neNorm u) = evalDagUnaryOp op u := by
  cases op with
  | peAbs => exact peF16Unary_neNorm .abs h
  | peSquare => exact peF16Unary_neNorm .square h
  | peChain inScale bias scale => exact peF16Chain_neNorm _ _ _ h
  | neAct actOp => exact neActOpDesc_eval_neNorm actOp h

private theorem f16Exact_round16_roundOut_eq (a b : F16Exact)
    (h : F16Exact.round16 a = F16Exact.round16 b) :
    F16Exact.round16 (PeScalar.roundOut a) = F16Exact.round16 (PeScalar.roundOut b) := by
  dsimp only [PeScalar.roundOut]
  rw [h]

theorem peF16Binary_neNorm_left (op : Machine.BinaryOp) {a : UInt16} (b : UInt16)
    (ha : isF16NaN a = false) :
    peF16Binary op (neNorm a) b = peF16Binary op a b := by
  rw [neNorm_eq_of_not_nan ha]
  by_cases h0 : (a == 0x8000) = true
  · have haEq : a = 0x8000 := beq_iff_eq.mp h0
    subst haEq
    simp only [beq_self_eq_true, ↓reduceIte, peF16Binary]
    have h00 : F16Exact.ofBits 0x0000 = ⟨false, 0, -24⟩ := rfl
    have h80 : F16Exact.ofBits 0x8000 = ⟨true, 0, -24⟩ := rfl
    rw [h00, h80]
    cases op with
    | add =>
      dsimp only [BinaryOp.apply, PeScalar.add]
      rw [f16Exact_add_zero_left false true (-24) (F16Exact.ofBits b)]
    | sub =>
      dsimp only [BinaryOp.apply, PeScalar.sub]
      rw [f16Exact_add_zero_left false true (-24)]
    | mul =>
      apply f16Exact_round16_roundOut_eq
      dsimp only [PeScalar.mul]; simp [F16Exact.round16]
    | max =>
      apply f16Exact_round16_roundOut_eq
      dsimp only [PeScalar.max]
      rw [f16Exact_le_zero_right (F16Exact.ofBits b) false true (-24)]
      split
      · rw [f16Exact_round16_zero false (-24), f16Exact_round16_zero true (-24)]
      · rfl
    | min =>
      apply f16Exact_round16_roundOut_eq
      dsimp only [PeScalar.min]
      rw [f16Exact_le_zero_left false true (-24) (F16Exact.ofBits b)]
      split
      · rw [f16Exact_round16_zero false (-24), f16Exact_round16_zero true (-24)]
      · rfl
  · simp [h0]

theorem peF16Binary_neNorm_right (op : Machine.BinaryOp) (a : UInt16) {b : UInt16}
    (hb : isF16NaN b = false) :
    peF16Binary op a (neNorm b) = peF16Binary op a b := by
  rw [neNorm_eq_of_not_nan hb]
  by_cases h0 : (b == 0x8000) = true
  · have hbEq : b = 0x8000 := beq_iff_eq.mp h0
    subst hbEq
    simp only [beq_self_eq_true, ↓reduceIte, peF16Binary]
    have h00 : F16Exact.ofBits 0x0000 = ⟨false, 0, -24⟩ := rfl
    have h80 : F16Exact.ofBits 0x8000 = ⟨true, 0, -24⟩ := rfl
    rw [h00, h80]
    cases op with
    | add =>
      dsimp only [BinaryOp.apply, PeScalar.add]
      rw [f16Exact_add_zero_right (F16Exact.ofBits a) false true (-24)]
    | sub =>
      dsimp only [BinaryOp.apply, PeScalar.sub]
      simp only [Bool.not_false, Bool.not_true]
      rw [f16Exact_add_zero_right (F16Exact.ofBits a) true false (-24)]
    | mul =>
      apply f16Exact_round16_roundOut_eq
      dsimp only [PeScalar.mul]; simp [F16Exact.round16]
    | max =>
      apply f16Exact_round16_roundOut_eq
      dsimp only [PeScalar.max]
      rw [f16Exact_le_zero_left false true (-24) (F16Exact.ofBits a)]
      split
      · rfl
      · rw [f16Exact_round16_zero false (-24), f16Exact_round16_zero true (-24)]
    | min =>
      apply f16Exact_round16_roundOut_eq
      dsimp only [PeScalar.min]
      rw [f16Exact_le_zero_right (F16Exact.ofBits a) false true (-24)]
      split
      · rfl
      · rw [f16Exact_round16_zero false (-24), f16Exact_round16_zero true (-24)]
  · simp [h0]

theorem macProd_neNorm {x : UInt16} (w : UInt16) (hx : isF16NaN x = false) :
    macProd (neNorm x) w = macProd x w := by
  rw [neNorm_eq_of_not_nan hx]
  by_cases h0 : (x == 0x8000) = true
  · have hxEq : x = 0x8000 := beq_iff_eq.mp h0
    subst hxEq
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold macProd
    rfl
  · simp [h0]

private theorem list_foldl_congr_ws {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: rest, init, h => by
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact list_foldl_congr_ws fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)

private theorem array_foldl_congr_ws {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr_ws h

private theorem evalNeConvPixel_neNorm
    {hin win cinW kh kw sy sx pt pl : Nat} {isDw : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16}
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hRel : ∀ c y x, read2 c y x = read1 c y x ∨ (isF16NaN (read1 c y x) = false ∧ read2 c y x = neNorm (read1 c y x)))
    (oc oy ox : Nat) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw read2 weightAt biasAt oc oy ox =
      evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw read1 weightAt biasAt oc oy ox := by
  unfold evalNeConvPixel
  dsimp only
  congr 1
  apply list_foldl_congr_ws
  intro accCi ci _
  apply array_foldl_congr_ws
  intro accTp tpOpt _
  cases tpOpt with
  | none => rfl
  | some tp =>
    dsimp only
    congr 1
    split
    · rcases hRel (if isDw then oc else ci) _ _ with hEq | ⟨hNoNaN, hNormEq⟩
      · rw [hEq]
      · rw [hNormEq]; exact macProd_neNorm _ hNoNaN
    · rfl

/-- Relation between full-width `vEnv1` (raw non-NaN inputs) and `vEnv2` (`neNorm`-ed inputs):
    graph inputs are `neNorm`-ed non-NaN copies, while all non-input (computed) values are
    bit-for-bit identical. -/
private def WEnvNormRel (env0 : List (ValueId × TensorDims)) (vEnv1 vEnv2 : DagEnv) : Prop :=
  ∀ v d t1, lookupDagVal vEnv1 v = some ⟨d, t1⟩ →
    ∃ t2, lookupDagVal vEnv2 v = some ⟨d, t2⟩ ∧
      (lookupShape env0 v = none → t2 = t1) ∧
      (∀ ch r col, t2 ch r col = t1 ch r col ∨ (isF16NaN (t1 ch r col) = false ∧ t2 ch r col = neNorm (t1 ch r col)))

private theorem evalDagNode_wStrip_neNorm
    {env0 sEnv : List (ValueId × TensorDims)} {vEnv1 vEnv2 vEnv1' : DagEnv}
    {wFull : Nat} {nd : DagAneNode}
    (_hEnv0Sub : ∀ k, (lookupShape env0 k).isSome = true → (lookupShape sEnv k).isSome = true)
    (hDom1 : ∀ k, (lookupDagVal vEnv1 k).isSome = (lookupShape sEnv k).isSome)
    (hNdV : nd.Valid sEnv)
    (hElig : checkWStripNodeEligible wFull nd = .ok ())
    (hRel : WEnvNormRel env0 vEnv1 vEnv2)
    (hEv1 : evalDagNode vEnv1 nd = some vEnv1') :
    ∃ vEnv2', evalDagNode vEnv2 nd = some vEnv2' ∧
      WEnvNormRel env0 vEnv1' vEnv2' ∧
      (∀ k, (lookupDagVal vEnv1' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) := by
  have hDomExt : ∀ (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) k,
      (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv1) k).isSome =
      (lookupShape ((outId, outDims) :: sEnv) k).isSome := fun outId outDims outT k => by
    unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom1 k]
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨_, _, _, _, _, _⟩
    unfold evalDagNode at hEv1
    cases hlu1 : lookupDagVal vEnv1 inId with
    | none => simp [hlu1] at hEv1
    | some dv1 =>
      rcases dv1 with ⟨d1, t1⟩
      simp only [hlu1] at hEv1
      split at hEv1
      · rename_i hdeq; subst hdeq; cases hEv1
        obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId d1 t1 hlu1
        have hOutEq : (fun ch r col => evalDagUnaryOp op (t2 ch r col)) =
            (fun ch r col => evalDagUnaryOp op (t1 ch r col)) := by
          funext ch r col
          rcases hEl ch r col with hEq | ⟨hNoNaN, hNormEq⟩
          · rw [hEq]
          · rw [hNormEq]; exact evalDagUnaryOp_neNorm op hNoNaN
        refine ⟨(outId, ⟨d1, fun ch r col => evalDagUnaryOp op (t1 ch r col)⟩) :: vEnv2,
          by simp [evalDagNode, hlu2, hOutEq], ?_, hDomExt outId d1 _⟩
        intro v d tv1 hlv1
        unfold lookupDagVal at hlv1 ⊢
        by_cases hk : outId == v
        · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢
          cases hlv1
          exact ⟨_, rfl, fun _ => rfl, fun _ _ _ => Or.inl rfl⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢
          exact hRel v d tv1 hlv1
      · cases hEv1
  | binary xId zId outId xDims zDims outDims binOp rev =>
    unfold evalDagNode at hEv1
    cases hluX1 : lookupDagVal vEnv1 xId with
    | none => simp [hluX1] at hEv1
    | some dvX =>
      cases hluZ1 : lookupDagVal vEnv1 zId with
      | none => simp [hluX1, hluZ1] at hEv1
      | some dvZ =>
        rcases dvX with ⟨dx, tx1⟩; rcases dvZ with ⟨dz, tz1⟩
        simp only [hluX1, hluZ1] at hEv1
        split at hEv1
        · rename_i hCond; rcases hCond with ⟨rfl, rfl, houtEq⟩
          split at hEv1
          · rename_i hb; cases hEv1
            obtain ⟨tx2, hluX2, _, hElX⟩ := hRel xId dx tx1 hluX1
            obtain ⟨tz2, hluZ2, _, hElZ⟩ := hRel zId dz tz1 hluZ1
            have hOutEq :
                (fun ch r col =>
                  let a := tx2.bget hb.1 ch r col
                  let b := tz2.bget hb.2 ch r col
                  if rev then peF16Binary (peBinOpToMachine binOp) b a
                  else peF16Binary (peBinOpToMachine binOp) a b) =
                (fun ch r col =>
                  let a := tx1.bget hb.1 ch r col
                  let b := tz1.bget hb.2 ch r col
                  if rev then peF16Binary (peBinOpToMachine binOp) b a
                  else peF16Binary (peBinOpToMachine binOp) a b) := by
              funext ch r col
              dsimp only [Tensor.bget]
              have hStep : ∀ (opM : Machine.BinaryOp) (u1 u2 v1 v2 : UInt16),
                  (u2 = u1 ∨ (isF16NaN u1 = false ∧ u2 = neNorm u1)) →
                  (v2 = v1 ∨ (isF16NaN v1 = false ∧ v2 = neNorm v1)) →
                  peF16Binary opM u2 v2 = peF16Binary opM u1 v1 := by
                intro opM u1 u2 v1 v2 hu hv
                rcases hu with rfl | ⟨huN, rfl⟩ <;> rcases hv with rfl | ⟨hvN, rfl⟩
                · rfl
                · exact peF16Binary_neNorm_right opM _ hvN
                · exact peF16Binary_neNorm_left opM _ huN
                · rw [peF16Binary_neNorm_left opM _ huN, peF16Binary_neNorm_right opM _ hvN]
              cases rev
              · exact hStep _ _ _ _ _ (hElX _ _ _) (hElZ _ _ _)
              · exact hStep _ _ _ _ _ (hElZ _ _ _) (hElX _ _ _)
            let outT1 : Tensor UInt16 outDims := fun ch r col =>
              let a := tx1.bget hb.1 ch r col
              let b := tz1.bget hb.2 ch r col
              if rev then peF16Binary (peBinOpToMachine binOp) b a
              else peF16Binary (peBinOpToMachine binOp) a b
            have hEv2 : evalDagNode vEnv2 (.binary xId zId outId dx dz outDims binOp rev) =
                some ((outId, ⟨outDims, outT1⟩) :: vEnv2) := by
              dsimp only [evalDagNode]
              rw [hluX2, hluZ2]
              dsimp only
              have hC : dx = dx ∧ dz = dz ∧ outDims = bcastDims dx dz := ⟨rfl, rfl, houtEq⟩
              rw [dite_eq_left_of_eq_true (eq_true hC), dite_eq_left_of_eq_true (eq_true hb)]
              dsimp only at hOutEq ⊢
              rw [hOutEq]
            refine ⟨_, hEv2, ?_, hDomExt outId outDims outT1⟩
            intro v d tv1 hlv1
            unfold lookupDagVal at hlv1 ⊢
            by_cases hk : outId == v
            · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢
              cases hlv1
              exact ⟨_, rfl, fun _ => rfl, fun _ _ _ => Or.inl rfl⟩
            · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢
              exact hRel v d tv1 hlv1
          · cases hEv1
        · cases hEv1
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    unfold evalDagNode at hEv1
    cases hlu1 : lookupDagVal vEnv1 inId with
    | none => simp [hlu1] at hEv1
    | some dv1 =>
      rcases dv1 with ⟨d1, t1⟩
      simp only [hlu1] at hEv1
      cases hEff : effectiveConvBias? outDims.c bias? act with
      | none => simp [hEff] at hEv1
      | some effBias? =>
        simp only [hEff] at hEv1
        split at hEv1
        · rename_i hdeq; subst hdeq; dsimp only at hEv1; cases hEv1
          obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId d1 t1 hlu1
          let cinW := if isDw then 1 else d1.c
          let taps := kh * kw
          let read1 (c y x : Nat) : UInt16 :=
            if hc : c < d1.c ∧ y < d1.h ∧ x < d1.w then t1 ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
          let read2 (c y x : Nat) : UInt16 :=
            if hc : c < d1.c ∧ y < d1.h ∧ x < d1.w then t2 ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
          have hReadRel : ∀ c y x, read2 c y x = read1 c y x ∨ (isF16NaN (read1 c y x) = false ∧ read2 c y x = neNorm (read1 c y x)) := by
            intro c y x
            dsimp only [read1, read2]
            split
            · exact hEl _ _ _
            · exact Or.inl rfl
          let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 :=
            match (generalizing := false) effBias? with
            | none => 0x0000
            | some b => b.getD oc 0x0000
          let outT1 : Tensor UInt16 outDims := fun ch r col =>
            act.eval (evalNeConvPixel d1.h d1.w cinW kh kw sy sx pt pl isDw
              read1 weightAt biasAt ch.val r.val col.val)
          have hEv2 : evalDagNode vEnv2 (.neConv inId outId d1 outDims kh kw sy sx pt pl isDw weights bias? act) =
              some ((outId, ⟨outDims, outT1⟩) :: vEnv2) := by
            dsimp only [evalDagNode]
            rw [hlu2, hEff]
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true rfl)]
            apply congrArg some
            apply congrArg (· :: vEnv2)
            apply congrArg (outId, ·)
            apply congrArg (@Sigma.mk TensorDims (Tensor UInt16) outDims)
            funext ch r col
            dsimp only [outT1]
            congr 1
            exact evalNeConvPixel_neNorm hReadRel ch.val r.val col.val
          refine ⟨_, hEv2, ?_, hDomExt outId outDims outT1⟩
          intro v d tv1 hlv1
          unfold lookupDagVal at hlv1 ⊢
          by_cases hk : outId == v
          · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢
            cases hlv1
            exact ⟨_, rfl, fun _ => rfl, fun _ _ _ => Or.inl rfl⟩
          · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢
            exact hRel v d tv1 hlv1
        · cases hEv1
  | pePool _ _ _ _ _ _ _ _ _ _ _ => cases hElig
  | nePool _ _ _ _ _ _ _ _ _ _ _ => cases hElig
  | cSlice _ _ _ _ _ => cases hElig
  | cConcat _ _ _ _ => cases hElig
  | peReduce _ _ _ _ _ _ _ => cases hElig
  | neChannelReduce _ _ _ _ _ => cases hElig
  | reshape _ _ _ _ _ => cases hElig
  | transpose _ _ _ _ _ => cases hElig
  | matmulTr _ _ _ _ _ => cases hElig
  | neMatmul _ _ _ _ _ _ _ _ _ _ => cases hElig
  | matmulJoin _ _ _ _ _ _ => cases hElig
  | constAnchor _ _ _ => cases hElig
  | slice4D _ _ _ _ _ _ _ _ _ => cases hElig
  | hwConcat _ _ _ _ _ => cases hElig

private theorem evalDagNodes_wStrip_neNorm {env0 : List (ValueId × TensorDims)} {wFull : Nat} :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv1 vEnv2 vEnv1F : DagEnv} {nodes : List DagAneNode},
      (∀ k, (lookupShape env0 k).isSome = true → (lookupShape sEnv k).isSome = true) →
      (∀ k, (lookupDagVal vEnv1 k).isSome = (lookupShape sEnv k).isSome) →
      DagNodesValid sEnv nodes sEnvOut →
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      WEnvNormRel env0 vEnv1 vEnv2 →
      evalDagNodes vEnv1 nodes = some vEnv1F →
      ∃ vEnv2F, evalDagNodes vEnv2 nodes = some vEnv2F ∧ WEnvNormRel env0 vEnv1F vEnv2F
  | _, _, vEnv1, vEnv2, vEnv1F, [], _, _, _, _, hRel, hEv1 => by
    cases hEv1; exact ⟨vEnv2, rfl, hRel⟩
  | sEnv, sEnvOut, vEnv1, vEnv2, vEnv1F, nd :: rest, hSub, hDom1, ⟨hNdV, hRestV⟩, hEligAll, hRel, hEv1 => by
    unfold evalDagNodes at hEv1
    cases h1 : evalDagNode vEnv1 nd with
    | none => simp [h1] at hEv1
    | some vEnv1' =>
      simp only [h1] at hEv1
      obtain ⟨vEnv2', h2, hRel', hDom1'⟩ :=
        evalDagNode_wStrip_neNorm hSub hDom1 hNdV (hEligAll nd (List.mem_cons_self ..)) hRel h1
      have hSub' : ∀ k, (lookupShape env0 k).isSome = true →
          (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome = true := by
        intro k hk
        unfold lookupShape
        by_cases hEq : nd.outId == k
        · simp [hEq]
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact hSub k hk
      obtain ⟨vEnv2F, hRest2, hRelF⟩ :=
        evalDagNodes_wStrip_neNorm hSub' hDom1' hRestV
          (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx)) hRel' hEv1
      exact ⟨vEnv2F, by simp [evalDagNodes, h2, hRest2], hRelF⟩

-- ============================================================================
-- 4. Pointwise W-Strip Evaluation Equivalence (`stripNodeW`)
-- ============================================================================

/-- Slice columns `[w0, w1)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
def sliceTensorW (fullD : TensorDims) (t : Tensor UInt16 fullD) (w0 w1 : Nat)
    (hW1 : w1 ≤ fullD.w) : Tensor UInt16 { fullD with w := w1 - w0 } :=
  fun ch r dx => t ch r ⟨w0 + dx.val, by have := dx.isLt; dsimp only at this; omega⟩

private def stripShapeEnvW (curW : Nat) (sEnv : List (ValueId × TensorDims)) :
    List (ValueId × TensorDims) :=
  sEnv.map fun p => (p.1, { p.2 with w := curW })

private theorem lookupShape_stripShapeEnvW (curW : Nat) (sEnv : List (ValueId × TensorDims))
    (v : ValueId) :
    lookupShape (stripShapeEnvW curW sEnv) v =
      (lookupShape sEnv v).map fun d => { d with w := curW } := by
  induction sEnv with
  | nil => rfl
  | cons p rest ih =>
    unfold stripShapeEnvW
    simp only [List.map_cons, lookupShape]
    by_cases hEq : p.1 == v
    · simp [hEq]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem stripShapeEnvW_dagInputShapeEnv (curW : Nat) (inps : List DagAneInput) :
    stripShapeEnvW curW (dagInputShapeEnv inps) =
      dagInputShapeEnv (inps.map fun inp => { inp with dims := { inp.dims with w := curW } }) := by
  induction inps with
  | nil => rfl
  | cons inp rest ih =>
    unfold stripShapeEnvW
    simp only [dagInputShapeEnv, List.map_cons]
    exact congrArg _ ih

private theorem dagNodeValid_stripNodeW {sEnv : List (ValueId × TensorDims)}
    {wFull curW : Nat} {nd : DagAneNode}
    (hCurW : 0 < curW)
    (hNdV : nd.Valid sEnv)
    (hElig : checkWStripNodeEligible wFull nd = .ok ()) :
    (stripNodeW curW nd).Valid (stripShapeEnvW curW sEnv) := by
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hOpV⟩
    refine ⟨hc0, hh0, hCurW, ?_, ?_, hOpV⟩
    · rw [lookupShape_stripShapeEnvW, hFresh]; rfl
    · rw [lookupShape_stripShapeEnvW, hIn]; rfl
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, _, hFresh, hX, hZ, _, hbx, hbz⟩
    unfold checkWStripNodeEligible at hElig
    have hE := guardOk_ws hElig
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    have hxEq : xDims = outDims := tensorDims_eq_of_beq hE.1.2
    have hzEq : zDims = outDims := tensorDims_eq_of_beq hE.2
    subst xDims; subst zDims
    refine ⟨hc0, hh0, hCurW, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lookupShape_stripShapeEnvW, hFresh]; rfl
    · rw [lookupShape_stripShapeEnvW, hX]; rfl
    · rw [lookupShape_stripShapeEnvW, hZ]; rfl
    · simp [bcastDims]
    · exact ⟨hc0, hh0, hCurW, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
    · exact ⟨hc0, hh0, hCurW, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hic0, hih0, _, hkh1, hkh16, hkw1, hkw8,
      hsy, hsx, hpt, hpl, _, _, _, hwSz, hbSz, hActV, hEff⟩
    unfold checkWStripNodeEligible at hElig
    have hE := guardOk_ws hElig
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hE
    rcases hE with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨hc0, hh0, hCurW, ?_, ?_, hic0, hih0, hCurW, hkh1, hkh16, hkw1, hkw8,
      hsy, hsx, hpt, hpl, (fun hc => by cases hc), (fun hc => by omega), (fun hc => by omega),
      hwSz, hbSz, hActV, hEff⟩
    · rw [lookupShape_stripShapeEnvW, hFresh]; rfl
    · rw [lookupShape_stripShapeEnvW, hIn]; rfl
  | pePool _ _ _ _ _ _ _ _ _ _ _ => cases hElig
  | nePool _ _ _ _ _ _ _ _ _ _ _ => cases hElig
  | cSlice _ _ _ _ _ => cases hElig
  | cConcat _ _ _ _ => cases hElig
  | peReduce _ _ _ _ _ _ _ => cases hElig
  | neChannelReduce _ _ _ _ _ => cases hElig
  | reshape _ _ _ _ _ => cases hElig
  | transpose _ _ _ _ _ => cases hElig
  | matmulTr _ _ _ _ _ => cases hElig
  | neMatmul _ _ _ _ _ _ _ _ _ _ => cases hElig
  | matmulJoin _ _ _ _ _ _ => cases hElig
  | constAnchor _ _ _ => cases hElig
  | slice4D _ _ _ _ _ _ _ _ _ => cases hElig
  | hwConcat _ _ _ _ _ => cases hElig

private theorem dagNodesValid_stripNodeW {wFull curW : Nat} (hCurW : 0 < curW) :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      DagNodesValid (stripShapeEnvW curW sEnv) (nodes.map (stripNodeW curW)) (stripShapeEnvW curW sEnvOut)
  | sEnv, sEnvOut, [], hV, _ => by subst hV; rfl
  | sEnv, sEnvOut, nd :: rest, ⟨hNdV, hRestV⟩, hEligAll => by
    have hEligNd := hEligAll nd (List.mem_cons_self ..)
    have hV1 := dagNodeValid_stripNodeW hCurW hNdV hEligNd
    have hOutId : (stripNodeW curW nd).outId = nd.outId := by
      cases nd <;> rfl
    have hOutDims : (stripNodeW curW nd).outDims = { nd.outDims with w := curW } := by
      cases nd <;> first | rfl | cases hEligNd
    refine ⟨hV1, ?_⟩
    rw [hOutId, hOutDims]
    exact dagNodesValid_stripNodeW hCurW hRestV (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx))

/-- Invariant relating full-width `vEnvFull` and W-sliced `vEnvStrip` on column band `[w0, w1)`. -/
private def WEnvSliceMatch (wFull w0 w1 : Nat) (hW1 : w1 ≤ wFull) (vEnvFull vEnvStrip : DagEnv) : Prop :=
  ∀ v d tFull, lookupDagVal vEnvFull v = some ⟨d, tFull⟩ →
    ∃ (_ : d.h = 1) (hW : d.w = wFull),
      lookupDagVal vEnvStrip v = some ⟨{ d with w := w1 - w0 }, sliceTensorW d tFull w0 w1 (hW.symm ▸ hW1)⟩

private theorem stripW_neConv1x1_eval_eq
    {inDims : TensorDims} {wFull w0 w1 : Nat} (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hInW : inDims.w = wFull) (hW1 : w1 ≤ inDims.w)
    (oc oy dx : Nat) (hdx : dx < w1 - w0) :
    let tSlice := sliceTensorW inDims t w0 w1 hW1
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < w1 - w0 then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvPixel inDims.h (w1 - w0) inDims.c 1 1 1 1 0 0 false readLocal weightAt biasAt oc oy dx =
      evalNeConvPixel inDims.h inDims.w inDims.c 1 1 1 1 0 0 false readGlobal weightAt biasAt oc oy (w0 + dx) := by
  intro tSlice readLocal readGlobal
  unfold evalNeConvPixel
  dsimp only
  congr 1
  apply list_foldl_congr_ws
  intro accCi ci _
  apply array_foldl_congr_ws
  intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, hkx, _⟩ := convPhaseTapSlots_mem_lt htpMem
    have htp0 : tp = 0 := by omega
    subst htp0
    dsimp only
    have h1 : (0 : Int) ≤ ((dx * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
        ((dx * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) < ((w1 - w0 : Nat) : Int) := by omega
    have h2 : (0 : Int) ≤ (((w0 + dx) * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
        (((w0 + dx) * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.w : Int) := by omega
    by_cases hy : (0 : Int) ≤ ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
        ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.h : Int)
    · have hcL : (0 : Int) ≤ ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.h : Int) ∧
          (0 : Int) ≤ ((dx * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          ((dx * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) < ((w1 - w0 : Nat) : Int) := ⟨hy.1, hy.2, h1.1, h1.2⟩
      have hcG : (0 : Int) ≤ ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.h : Int) ∧
          (0 : Int) ≤ (((w0 + dx) * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          (((w0 + dx) * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.w : Int) := ⟨hy.1, hy.2, h2.1, h2.2⟩
      simp only [hcL, hcG, ↓reduceIte, Bool.false_eq_true]
      dsimp only [readLocal, readGlobal, tSlice, sliceTensorW]
      have hyLt : oy < inDims.h := by omega
      have hdxLt : dx < w1 - w0 := hdx
      have hwdxLt : w0 + dx < inDims.w := by omega
      have hNat1 : (((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int)).toNat = oy := by omega
      have hNat2 : (((dx * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int)).toNat = dx := by omega
      have hNat3 : ((((w0 + dx) * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int)).toNat = w0 + dx := by omega
      rw [hNat1, hNat2, hNat3]
      by_cases hch : ci < inDims.c
      · simp only [hch, hyLt, hdxLt, hwdxLt, and_self, ↓reduceDIte]
      · simp only [hch, false_and, ↓reduceDIte]
    · have hcL : ¬((0 : Int) ≤ ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.h : Int) ∧
          (0 : Int) ≤ ((dx * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          ((dx * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) < ((w1 - w0 : Nat) : Int)) := fun h => hy ⟨h.1, h.2.1⟩
      have hcG : ¬((0 : Int) ≤ ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          ((oy * 1 + 0 / 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.h : Int) ∧
          (0 : Int) ≤ (((w0 + dx) * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) ∧
          (((w0 + dx) * 1 + 0 % 1 : Nat) : Int) - ((0 : Nat) : Int) < (inDims.w : Int)) := fun h => hy ⟨h.1, h.2.1⟩
      simp only [hcL, hcG, ↓reduceIte]

private theorem evalDagNode_stripNodeW_neConv
    {wFull w0 w1 : Nat} (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFull' : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    (hElig : checkWStripNodeEligible wFull
      (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act) = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEvFull : evalDagNode vEnvFull
      (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act) = some vEnvFull') :
    ∃ vEnvStrip',
      evalDagNode vEnvStrip (stripNodeW (w1 - w0)
        (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act)) = some vEnvStrip' ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull' vEnvStrip' := by
  unfold checkWStripNodeEligible at hElig
  have hE := guardOk_ws hElig
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hE
  rcases hE with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hInW⟩, hOutH⟩, hOutW⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  unfold evalDagNode at hEvFull
  cases hlu : lookupDagVal vEnvFull inId with
  | none => simp [hlu] at hEvFull
  | some dv =>
    rcases dv with ⟨d, t⟩
    simp only [hlu] at hEvFull
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => simp [hEff] at hEvFull
    | some effBias? =>
      simp only [hEff] at hEvFull
      split at hEvFull
      · rename_i hdeq; subst hdeq; dsimp only at hEvFull; cases hEvFull
        have ⟨_, _, hluS⟩ := hMatch inId d t hlu
        let cinW := if false then 1 else d.c
        let readGlobal (c y x : Nat) : UInt16 :=
          if hc : c < d.c ∧ y < d.h ∧ x < d.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
        let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * cinW + ci) * (1 * 1) + tp) 0x0000
        let biasAt (oc : Nat) : UInt16 :=
          match (generalizing := false) effBias? with
          | none => 0x0000
          | some b => b.getD oc 0x0000
        let outTFull : Tensor UInt16 outDims := fun ch r col =>
          act.eval (evalNeConvPixel d.h d.w cinW 1 1 1 1 0 0 false readGlobal weightAt biasAt ch.val r.val col.val)
        have hEvStrip : evalDagNode vEnvStrip
            (stripNodeW (w1 - w0) (.neConv inId outId d outDims 1 1 1 1 0 0 false weights bias? act)) =
            some ((outId, ⟨{ outDims with w := w1 - w0 }, sliceTensorW outDims outTFull w0 w1 (hOutW.symm ▸ hW1)⟩) :: vEnvStrip) := by
          dsimp only [stripNodeW, evalDagNode]
          rw [hluS, hEff]
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true rfl)]
          apply congrArg some
          apply congrArg (· :: vEnvStrip)
          apply congrArg (outId, ·)
          apply congrArg (@Sigma.mk TensorDims (Tensor UInt16) { outDims with w := w1 - w0 })
          funext ch r dx
          dsimp only [sliceTensorW, outTFull]
          apply congrArg act.eval
          exact stripW_neConv1x1_eval_eq t hInW (hInW.symm ▸ hW1) ch.val r.val dx.val dx.isLt
        refine ⟨_, hEvStrip, ?_⟩
        intro v dv1 tv1 hlv1
        unfold lookupDagVal at hlv1 ⊢
        by_cases hk : outId == v
        · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢
          cases hlv1
          exact ⟨hOutH, hOutW, rfl⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢
          exact hMatch v dv1 tv1 hlv1
      · cases hEvFull

private theorem evalDagNode_stripNodeW
    {wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFull' : DagEnv} {nd : DagAneNode}
    (hElig : checkWStripNodeEligible wFull nd = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEvFull : evalDagNode vEnvFull nd = some vEnvFull') :
    ∃ vEnvStrip', evalDagNode vEnvStrip (stripNodeW (w1 - w0) nd) = some vEnvStrip' ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull' vEnvStrip' := by
  cases nd with
  | unary inId outId dims op =>
    unfold checkWStripNodeEligible at hElig
    have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, beq_iff_eq] at hE
    rcases hE with ⟨hH1, hWF⟩
    unfold evalDagNode at hEvFull
    cases hlu : lookupDagVal vEnvFull inId with
    | none => simp [hlu] at hEvFull
    | some dv =>
      rcases dv with ⟨d, t⟩
      simp only [hlu] at hEvFull
      split at hEvFull
      · rename_i hdeq; subst hdeq; cases hEvFull
        have ⟨_, _, hluS⟩ := hMatch inId d t hlu
        have hEvStrip : evalDagNode vEnvStrip (stripNodeW (w1 - w0) (.unary inId outId d op)) =
            some ((outId, ⟨{ d with w := w1 - w0 },
              sliceTensorW d (fun ch r col => evalDagUnaryOp op (t ch r col)) w0 w1 (hWF.symm ▸ hW1)⟩) :: vEnvStrip) := by
          dsimp only [stripNodeW, evalDagNode]
          rw [hluS]
          simp only [↓reduceDIte]
          rfl
        refine ⟨_, hEvStrip, ?_⟩
        intro v dv1 tv1 hlv1
        unfold lookupDagVal at hlv1 ⊢
        by_cases hk : outId == v
        · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢
          cases hlv1
          exact ⟨hH1, hWF, rfl⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢
          exact hMatch v dv1 tv1 hlv1
      · cases hEvFull
  | binary xId zId outId xDims zDims outDims binOp rev =>
    unfold checkWStripNodeEligible at hElig
    have hE := guardOk_ws hElig; simp only [Bool.and_eq_true, beq_iff_eq] at hE
    have hOutH : outDims.h = 1 := hE.1.1.1.2
    have hOutW : outDims.w = wFull := hE.1.1.2
    have hxEq : xDims = outDims := tensorDims_eq_of_beq hE.1.2
    have hzEq : zDims = outDims := tensorDims_eq_of_beq hE.2
    subst xDims; subst zDims
    unfold evalDagNode at hEvFull
    cases hluX : lookupDagVal vEnvFull xId with
    | none => simp [hluX] at hEvFull
    | some dvX =>
      cases hluZ : lookupDagVal vEnvFull zId with
      | none => simp [hluX, hluZ] at hEvFull
      | some dvZ =>
        rcases dvX with ⟨dx, tx⟩; rcases dvZ with ⟨dz, tz⟩
        simp only [hluX, hluZ] at hEvFull
        split at hEvFull
        · rename_i hCond; rcases hCond with ⟨hdx, hdz, _⟩; subst dx; subst dz
          split at hEvFull
          · rename_i hb; cases hEvFull
            have ⟨_, _, hluXS⟩ := hMatch xId outDims tx hluX
            have ⟨_, _, hluZS⟩ := hMatch zId outDims tz hluZ
            have hbxS : BcastValid { outDims with w := w1 - w0 } { outDims with w := w1 - w0 } :=
              ⟨hb.1.1, hb.1.2.1, by dsimp only; omega, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
            have hbgetEq : ∀ (t : Tensor UInt16 outDims) (ch : Fin outDims.c) (r : Fin outDims.h) (dx : Fin (w1 - w0)),
                (sliceTensorW outDims t w0 w1 (hOutW.symm ▸ hW1)).bget hbxS ch r dx =
                  t.bget hb.1 ch r ⟨w0 + dx.val, by have := dx.isLt; omega⟩ := by
              intro t ch r dx
              unfold Tensor.bget sliceTensorW
              have hr1 : r.val = 0 := by omega
              have hBcW : bcastIdx outDims.w (w0 + dx.val) = w0 + dx.val := by
                unfold bcastIdx
                by_cases hw1 : (outDims.w == 1) = true
                · have hw1' : outDims.w = 1 := beq_iff_eq.mp hw1
                  have : w0 + dx.val = 0 := by omega
                  simp [hw1, this]
                · simp [hw1]
              have hBcWs : bcastIdx (w1 - w0) dx.val = dx.val := by
                unfold bcastIdx
                by_cases hw1 : ((w1 - w0) == 1) = true
                · have hw1' : w1 - w0 = 1 := beq_iff_eq.mp hw1
                  have : dx.val = 0 := by omega
                  simp [hw1, this]
                · simp [hw1]
              congr 1
              apply Fin.ext; dsimp only; rw [hBcW, hBcWs]
            let outTFull : Tensor UInt16 outDims := fun ch r col =>
              let a := tx.bget hb.1 ch r col
              let b := tz.bget hb.2 ch r col
              if rev then peF16Binary (peBinOpToMachine binOp) b a
              else peF16Binary (peBinOpToMachine binOp) a b
            have hOutEq :
                (fun ch r dx =>
                  let a := (sliceTensorW outDims tx w0 w1 (hOutW.symm ▸ hW1)).bget hbxS ch r dx
                  let b := (sliceTensorW outDims tz w0 w1 (hOutW.symm ▸ hW1)).bget hbxS ch r dx
                  if rev then peF16Binary (peBinOpToMachine binOp) b a
                  else peF16Binary (peBinOpToMachine binOp) a b) =
                sliceTensorW outDims outTFull w0 w1 (hOutW.symm ▸ hW1) := by
              funext ch r dx
              dsimp only [sliceTensorW, outTFull]
              rw [hbgetEq tx ch r dx, hbgetEq tz ch r dx]
            have hEvStrip : evalDagNode vEnvStrip
                (stripNodeW (w1 - w0) (.binary xId zId outId outDims outDims outDims binOp rev)) =
                some ((outId, ⟨{ outDims with w := w1 - w0 }, sliceTensorW outDims outTFull w0 w1 (hOutW.symm ▸ hW1)⟩) :: vEnvStrip) := by
              dsimp only [stripNodeW, evalDagNode]
              rw [hluXS, hluZS]
              dsimp only
              have hC : { outDims with w := w1 - w0 } = { outDims with w := w1 - w0 } ∧
                  { outDims with w := w1 - w0 } = { outDims with w := w1 - w0 } ∧
                  { outDims with w := w1 - w0 } = bcastDims { outDims with w := w1 - w0 } { outDims with w := w1 - w0 } :=
                ⟨rfl, rfl, by simp [bcastDims]⟩
              have hB : BcastValid { outDims with w := w1 - w0 } { outDims with w := w1 - w0 } ∧
                  BcastValid { outDims with w := w1 - w0 } { outDims with w := w1 - w0 } := ⟨hbxS, hbxS⟩
              rw [dite_eq_left_of_eq_true (eq_true hC), dite_eq_left_of_eq_true (eq_true hB)]
              exact congrArg (fun f => some ((outId, ⟨{ outDims with w := w1 - w0 }, f⟩) :: vEnvStrip)) hOutEq
            refine ⟨_, hEvStrip, ?_⟩
            intro v dv1 tv1 hlv1
            unfold lookupDagVal at hlv1 ⊢
            by_cases hk : outId == v
            · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢
              cases hlv1
              exact ⟨hOutH, hOutW, rfl⟩
            · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢
              exact hMatch v dv1 tv1 hlv1
          · cases hEvFull
        · cases hEvFull
  | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact evalDagNode_stripNodeW_neConv hW1 hElig hMatch hEvFull
  | pePool _ _ _ _ _ _ _ _ _ _ _ => cases hElig
  | nePool _ _ _ _ _ _ _ _ _ _ _ => cases hElig
  | cSlice _ _ _ _ _ => cases hElig
  | cConcat _ _ _ _ => cases hElig
  | peReduce _ _ _ _ _ _ _ => cases hElig
  | neChannelReduce _ _ _ _ _ => cases hElig
  | reshape _ _ _ _ _ => cases hElig
  | transpose _ _ _ _ _ => cases hElig
  | matmulTr _ _ _ _ _ => cases hElig
  | neMatmul _ _ _ _ _ _ _ _ _ _ => cases hElig
  | matmulJoin _ _ _ _ _ _ => cases hElig
  | constAnchor _ _ _ => cases hElig
  | slice4D _ _ _ _ _ _ _ _ _ => cases hElig
  | hwConcat _ _ _ _ _ => cases hElig

private theorem evalDagNodes_stripNodeW
    {wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull) :
    ∀ {vEnvFull vEnvStrip vEnvFullF : DagEnv} {nodes : List DagAneNode},
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip →
      evalDagNodes vEnvFull nodes = some vEnvFullF →
      ∃ vEnvStripF, evalDagNodes vEnvStrip (nodes.map (stripNodeW (w1 - w0))) = some vEnvStripF ∧
        WEnvSliceMatch wFull w0 w1 hW1 vEnvFullF vEnvStripF
  | vEnvFull, vEnvStrip, vEnvFullF, [], _, hMatch, hEv => by
    cases hEv; exact ⟨vEnvStrip, rfl, hMatch⟩
  | vEnvFull, vEnvStrip, vEnvFullF, nd :: rest, hEligAll, hMatch, hEv => by
    unfold evalDagNodes at hEv
    cases h1 : evalDagNode vEnvFull nd with
    | none => simp [h1] at hEv
    | some vEnvFull' =>
      simp only [h1] at hEv
      obtain ⟨vEnvStrip', h1S, hMatch'⟩ :=
        evalDagNode_stripNodeW hW01 hW1 (hEligAll nd (List.mem_cons_self ..)) hMatch h1
      obtain ⟨vEnvStripF, hRestS, hMatchF⟩ :=
        evalDagNodes_stripNodeW hW01 hW1 (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx)) hMatch' hEv
      exact ⟨vEnvStripF, by simp [evalDagNodes, h1S, hRestS], hMatchF⟩

-- ============================================================================
-- 5. `outputWStripSurfRegionAt` Column-Band & Packed-Slot Preservation
-- ============================================================================

private theorem outputWStrip_extent_bound
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 : Nat}
    (hH1 : d.h = 1) (hcPos : 0 < d.c)
    (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true) :
    dst.port.base = slotOff + 2 * w0 ∧
    dst.port.layout = .chw ∧
    (d.c > 1 → dst.port.chanStride = surfRow d) ∧
    dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ slotOff + surfSpan d := by
  have ⟨_, hLay, hBase, _, hChan⟩ := memRegionEquiv_elim hEquiv
  dsimp only [outputWStripSurfRegionAt] at hLay hBase hChan
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hSpanEq : surfSpan d = d.c * surfRow d := by unfold surfSpan; rw [hPlaneEq]
  have h2w0Dvd : (2 * w0) % 64 = 0 := by omega
  have hSumAlign : 2 * w0 + alignUp (2 * (w1 - w0)) 64 ≤ surfRow d := by
    rw [← alignUp64_add_mul64 (2 * w0) (2 * (w1 - w0)) h2w0Dvd]
    have hEq : 2 * w0 + 2 * (w1 - w0) = 2 * w1 := by omega
    rw [hEq]
    exact alignUp64_mono (by omega)
  have hChanGt1 : d.c > 1 → dst.port.chanStride = surfRow d := by
    intro hc1
    rcases hChan with hcEq1 | hChEq
    · omega
    · rw [hChEq, hPlaneEq]
  refine ⟨hBase, hLay, hChanGt1, ?_⟩
  unfold MemPort.extent
  rw [hLay, hBase]
  dsimp only
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  by_cases hc1 : d.c = 1
  · rw [hSpanEq, hc1]
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    omega
  · have hCh := hChanGt1 (by omega)
    rw [hCh, hSpanEq]
    have hMulDvd : ((d.c - 1) * surfRow d) % 64 = 0 := by
      rw [Nat.mul_mod, surfRow, alignUp64_dvd]; simp
    rw [Nat.add_comm (2 * (w1 - w0)) ((d.c - 1) * surfRow d),
        alignUp64_add_mul64 ((d.c - 1) * surfRow d) (2 * (w1 - w0)) hMulDvd]
    have hDc : (d.c - 1) * surfRow d + surfRow d = d.c * surfRow d := by
      have : (d.c - 1 + 1) * surfRow d = (d.c - 1) * surfRow d + surfRow d := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.sub_add_cancel hcPos] at this; exact this.symm
    omega

private theorem memPort_coordOf_disjoint_ws {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none := by
  unfold MemPort.coordOf
  rcases hDisj with hlt | hge
  · simp [hlt]
  · simp only [show ¬(b < p.base) by omega, ↓reduceIte]
    unfold MemPort.extent memPortStridesOk at *
    cases hl : p.layout <;> simp only [hl] at hs hge ⊢
    · rcases hs with ⟨_, _, _, _, _⟩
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

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` through any `dst` equivalent to
    `outputWStripSurfRegionAt out0 d slotOff w0` leaves every byte outside
    `[slotOff, slotOff + surfSpan d)` completely untouched. -/
theorem outputWStrip_outside_slot
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 b : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hOutSlot : b < slotOff ∨ slotOff + surfSpan d ≤ b) :
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  have ⟨hBase, _, _, hEndLe⟩ := outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv
  have hDisj : b < dst.port.base ∨ dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ b := by omega
  have hs : memPortStridesOk dst.port d.c 1 (w1 - w0) := by simpa [hH1] using hDstV.2.2.2
  exact ⟨memPort_coordOf_disjoint_ws hs hDstV.1 (by omega) (by omega) hDisj,
    memPort_inWrittenRow_false_of_disjoint dst.port d.c 1 (w1 - w0) _ b hDisj⟩

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` preserves every column `col < w0`
    and (when `w1 < d.w → (w1 - w0) % 32 = 0`) every column `col ≥ w1` across all channels. -/
theorem outputWStrip_outside_col
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 ch col : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hTail32 : w1 < d.w → (w1 - w0) % 32 = 0)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hch : ch < d.c) (hcol : col < d.w) (hOther : col < w0 ∨ w1 ≤ col) :
    let b := slotOff + surfOffset d ch 0 col
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  intro b
  have ⟨hBase, hLay, hChanGt1, _⟩ := outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv
  have hs : memPortStridesOk dst.port d.c 1 (w1 - w0) := by simpa [hH1] using hDstV.2.2.2
  rw [memPortStridesOk, hLay] at hs
  rcases hs with ⟨_, _, _, hRowGe2W, _⟩
  have hRowPos : 0 < dst.port.rowStride := by omega
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hbEq : b = slotOff + ch * surfRow d + 2 * col := by
    simp only [b, surfOffset, hPlaneEq, Nat.zero_mul, Nat.add_zero]; omega
  have h2w0Dvd : (2 * w0) % 64 = 0 := by omega
  have hSumAlign : 2 * w0 + alignUp (2 * (w1 - w0)) 64 ≤ surfRow d := by
    rw [← alignUp64_add_mul64 (2 * w0) (2 * (w1 - w0)) h2w0Dvd]
    have hEq : 2 * w0 + 2 * (w1 - w0) = 2 * w1 := by omega
    rw [hEq]
    unfold surfRow
    exact alignUp64_mono (by omega)
  by_cases hltBase : b < dst.port.base
  · constructor
    · unfold MemPort.coordOf; simp [hltBase]
    · unfold MemPort.inWrittenRow; rw [hLay]; simp [hltBase]
  · have hgeBase : dst.port.base ≤ b := by omega
    have hAlignGe : 2 * (w1 - w0) ≤ alignUp (2 * (w1 - w0)) 64 := alignUp64_ge _
    by_cases hc1 : d.c = 1
    · have hch0 : ch = 0 := by omega
      subst hch0
      rcases hOther with hLt | hGe
      · exfalso; omega
      · have hw1Lt : w1 < d.w := by omega
        have hcur32 : (w1 - w0) % 32 = 0 := hTail32 hw1Lt
        have hAlignEq : alignUp (2 * (w1 - w0)) 64 = 2 * (w1 - w0) :=
          alignUp64_of_dvd _ (by omega)
        have hExtEq : dst.port.extent d.c 1 (w1 - w0) = 2 * (w1 - w0) := by
          unfold MemPort.extent; rw [hLay, hc1]
          simp [hAlignEq]
        have hDisj : dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ b := by omega
        have hs' : memPortStridesOk dst.port d.c 1 (w1 - w0) := by simpa [hH1] using hDstV.2.2.2
        exact ⟨memPort_coordOf_disjoint_ws hs' hDstV.1 (by omega) (by omega) (Or.inr hDisj),
          memPort_inWrittenRow_false_of_disjoint dst.port d.c 1 (w1 - w0) _ b (Or.inr hDisj)⟩
    · have hChEq : dst.port.chanStride = surfRow d := hChanGt1 (by omega)
      have hRemGe : alignUp (2 * (w1 - w0)) 64 ≤ (b - dst.port.base) % dst.port.chanStride := by
        rw [hChEq, hBase, hbEq]
        rcases hOther with hLt | hGe
        · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
            subst hc0; simp only [Nat.zero_mul, Nat.add_zero] at hbEq; omega
          have hchMul : ch * surfRow d = (ch - 1) * surfRow d + surfRow d := by
            have h1 : (ch - 1 + 1) * surfRow d = (ch - 1) * surfRow d + surfRow d := by
              rw [Nat.add_mul, Nat.one_mul]
            rwa [Nat.sub_add_cancel hchPos] at h1
          have h2w0Le : 2 * w0 ≤ surfRow d := by omega
          have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) =
              (ch - 1) * surfRow d + (surfRow d - 2 * w0 + 2 * col) := by
            rw [hchMul]
            let a := (ch - 1) * surfRow d
            change slotOff + (a + surfRow d) + 2 * col - (slotOff + 2 * w0) =
              a + (surfRow d - 2 * w0 + 2 * col)
            omega
          have hRemLt : surfRow d - 2 * w0 + 2 * col < surfRow d := by omega
          have ⟨_, hmC⟩ := div_mod_linear (a := ch - 1) hRemLt
          rw [hDiff, hmC]; omega
        · have hw1Lt : w1 < d.w := by omega
          have hcur32 : (w1 - w0) % 32 = 0 := hTail32 hw1Lt
          have hAlignEq : alignUp (2 * (w1 - w0)) 64 = 2 * (w1 - w0) :=
            alignUp64_of_dvd _ (by omega)
          have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) =
              ch * surfRow d + (2 * col - 2 * w0) := by
            let a := ch * surfRow d
            change slotOff + a + 2 * col - (slotOff + 2 * w0) = a + (2 * col - 2 * w0)
            omega
          have hRowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
          have hRemLt : 2 * col - 2 * w0 < surfRow d := by omega
          have ⟨_, hmC⟩ := div_mod_linear (a := ch) hRemLt
          rw [hDiff, hmC, hAlignEq]; omega
      let rem := (b - dst.port.base) % dst.port.chanStride
      have hRemGe' : alignUp (2 * (w1 - w0)) 64 ≤ rem := hRemGe
      have hNotBoth : ¬(rem / dst.port.rowStride < 1 ∧ rem % dst.port.rowStride < alignUp (2 * (w1 - w0)) 64) := by
        intro ⟨hy, hxb⟩
        have hy0 : rem / dst.port.rowStride = 0 := Nat.lt_one_iff.mp hy
        have hdm := Nat.div_add_mod rem dst.port.rowStride
        rw [hy0, Nat.mul_zero, Nat.zero_add] at hdm
        rw [hdm] at hxb
        omega
      constructor
      · unfold MemPort.coordOf
        simp only [hltBase, ↓reduceIte, hLay]
        have hCondFalse : ¬((b - dst.port.base) / dst.port.chanStride < d.c ∧
            rem / dst.port.rowStride < 1 ∧
            rem % dst.port.rowStride % 2 = 0 ∧
            rem % dst.port.rowStride / 2 < w1 - w0) := by
          intro ⟨_, hy, _, hx⟩
          exact hNotBoth ⟨hy, by omega⟩
        change (if (b - dst.port.base) / dst.port.chanStride < d.c ∧
            rem / dst.port.rowStride < 1 ∧
            rem % dst.port.rowStride % 2 = 0 ∧
            rem % dst.port.rowStride / 2 < w1 - w0
          then some _ else none) = none
        simp only [hCondFalse, ↓reduceIte]
      · unfold MemPort.inWrittenRow
        rw [hLay]
        dsimp only
        split
        · rfl
        · change (decide ((b - dst.port.base) / dst.port.chanStride < d.c) &&
            decide (rem / dst.port.rowStride < 1) &&
            decide (rem % dst.port.rowStride < alignUp (2 * (w1 - w0)) 64)) = false
          by_cases hy : rem / dst.port.rowStride < 1
          · have hxb : ¬(rem % dst.port.rowStride < alignUp (2 * (w1 - w0)) 64) := fun h => hNotBoth ⟨hy, h⟩
            simp [hxb]
          · simp [hy]

-- ============================================================================
-- 6. Raw `validateDagViewCopy` Soundness (Producing `neNorm`-ed Output)
-- ============================================================================

private theorem validateDagViewCopy_sound_neNorm
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagViewCopy info out0 task dims srcReg taskId = .ok (dst, stages)) :
    RegionValid dst dims ∧
    ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagViewCopy at hVal
  obtain ⟨_, hNodupB, hVal⟩ := ex_bind_ws hVal; have hNodupB := guardOk_ws hNodupB
  by_cases hView : (classifyTask task == .neView) = true
  · simp only [hView, ↓reduceIte] at hVal
    have hCls : classifyTask task = .neView := taskKind_eq_of_beq hView
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hVal
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  · simp only [hView] at hVal
    obtain ⟨_, hClsRaw, hVal⟩ := ex_bind_ws hVal
    have hCls : classifyTask task = .neAct := taskKind_eq_of_beq (guardOk_ws hClsRaw)
    obtain ⟨_, hDwReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hDwDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hPgi, hVal⟩ := ex_bind_ws hVal; have hPgi := beq_iff_eq.mp (guardOk_ws hPgi)
    obtain ⟨_, hNcReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hKindDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hWideDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hNcOk, hVal⟩ := ex_bind_ws hVal
    have hNcOk := guardOk_ws hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    obtain ⟨_, hNtReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hOcgDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hOcg, hVal⟩ := ex_bind_ws hVal; have hOcg := beq_iff_eq.mp (guardOk_ws hOcg)
    obtain ⟨_, hOpReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hNoShDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hReluDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hLutDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hBits, hVal⟩ := ex_bind_ws hVal
    have hBits := guardOk_ws hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨⟨hNoSh, hLut0⟩, hRelu0⟩
    obtain ⟨_, hScReg, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hScDec, hVal⟩ := ex_bind_ws hVal
    obtain ⟨_, hSc, hOne⟩ := ex_bind_ws hVal; have hSc := beq_iff_eq.mp (guardOk_ws hSc)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
      hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
      hLutDec, hLut0, hRelu0, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
      Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
      show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep

-- ============================================================================
-- 7. `validateWSliceTasks_sound`, `validateWStitchTasks_sound`, & Loop Induction
-- ============================================================================

private theorem surfaceOf_getD_wStripInputPort (s : ValidatedSurface) (fullD : TensorDims)
    (hH1 : fullD.h = 1) (t : Tensor UInt16 fullD) {w0 w1 : Nat} (hW1 : w1 ≤ fullD.w)
    (ch : Fin fullD.c) (r : Fin fullD.h) (dx : Fin (w1 - w0)) :
    (surfaceOf fullD t).getD
      ((inputWStripSurfRegion s fullD w0).port.offset ch.val r.val dx.val / 2) none =
    some (sliceTensorW fullD t w0 w1 hW1 ch r dx) := by
  have hr0 : r.val = 0 := by omega
  have hOffEq : (inputWStripSurfRegion s fullD w0).port.offset ch.val r.val dx.val =
      ({ layout := .chw, base := 0, chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset
        ch.val r.val (w0 + dx.val) := by
    simp only [inputWStripSurfRegion, MemPort.offset, hr0, Nat.zero_add, Nat.zero_mul]
    omega
  rw [hOffEq]
  exact surfaceOf_getD_inputPort fullD t ch r ⟨w0 + dx.val, by omega⟩

private def WInputsMatch (wFull : Nat) (vEnvFull : DagEnv)
    (inPairs : List (ValidatedSurface × DagAneInput)) (st : ProgState) : Prop :=
  ∀ surf inp, (surf, inp) ∈ inPairs →
    0 < inp.dims.c ∧ inp.dims.h = 1 ∧ inp.dims.w = wFull ∧
    ∃ t : Tensor UInt16 inp.dims,
      lookupDagVal vEnvFull inp.id = some ⟨inp.dims, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf inp.dims t)

private theorem validateWSliceTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip : DagEnv}
    (hSliceNorm : ∀ v d t, lookupDagVal vEnvFull v = some ⟨d, t⟩ →
      (hdw : d.w = wFull) →
      lookupDagVal vEnvStrip v =
        some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hW1) ch r dx)⟩) :
    ∀ {inPairs : List (ValidatedSurface × DagAneInput)} {taskId : Nat}
      {tasks remTasks : List DecodedTask} {nextTaskId : Nat}
      {loc locFinal : LiveLocMap} {st : ProgState},
      WInputsMatch wFull vEnvFull inPairs st →
      LiveStateMatch out0 vEnvStrip loc st →
      validateWSliceTasks info out0 w0 (w1 - w0) inPairs taskId tasks loc =
        .ok (locFinal, nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        stFinal.outputs = st.outputs ∧
        LiveStateMatch out0 vEnvStrip locFinal stFinal
  | [], taskId, tasks, remTasks, nextTaskId, loc, locFinal, st, _, hInv, hVal => by
    cases hVal
    exact ⟨st, [], rfl, rfl, rfl, rfl, rfl, hInv⟩
  | (surf, inp) :: restIns, taskId, task :: restTasks, remTasks, nextTaskId, loc, locFinal, st,
      hInM, hInv, hVal => by
    unfold validateWSliceTasks at hVal
    obtain ⟨⟨dst, stages⟩, hCopy, hVal1⟩ := ex_bind_ws hVal; dsimp only at hVal1
    obtain ⟨_, hNotOutB, hVal2⟩ := ex_bind_ws hVal1; have hNotOutB := guardOk_ws hNotOutB
    have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := by
      intro a sp hEq; rw [hEq] at hNotOutB; cases hNotOutB
    obtain ⟨_, hDisjAll, hVal3⟩ := ex_bind_ws hVal2
    obtain ⟨_, hStageAll, hRestVal⟩ := ex_bind_ws hVal3
    obtain ⟨hcPos, hH1, hWF, t, htLookup, hRead⟩ := hInM surf inp (List.mem_cons_self ..)
    have hSrcM : RegionMatches st (inputWStripSurfRegion surf inp.dims w0)
        { inp.dims with w := w1 - w0 } (sliceTensorW inp.dims t w0 w1 (hWF.symm ▸ hW1)) :=
      ⟨surfaceOf inp.dims t, hRead, fun ch r dx =>
        surfaceOf_getD_wStripInputPort surf inp.dims hH1 t (hWF.symm ▸ hW1) ch r dx⟩
    have hPosStrip : 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < w1 - w0 := ⟨hcPos, by omega, by omega⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound_neNorm (hwx := hwx) (totalTasks := totalTasks)
        hPosStrip hInv.1 hSrcM hCopy
    have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 hNotOut
    have hInM1 : WInputsMatch wFull vEnvFull restIns st1 := by
      intro s' inp' hm
      obtain ⟨hc', hh', hw', t', hl', hr'⟩ := hInM s' inp' (List.mem_cons_of_mem _ hm)
      exact ⟨hc', hh', hw', t', hl', by simpa [ProgState.readBuf, hOutPres1.1] using hr'⟩
    have hInv1 : LiveStateMatch out0 vEnvStrip
        ((inp.id, dst, { inp.dims with w := w1 - w0 }, true) :: loc) st1 := by
      refine ⟨hOuts1, fun v reg d normed hm => ?_⟩
      rcases List.mem_cons.mp hm with hEq | hm'
      · cases hEq
        exact ⟨hDstV, _, hSliceNorm inp.id inp.dims t htLookup hWF, hDstM1,
          fun _ ch r dx => neNorm_neNorm _⟩
      · obtain ⟨hRegV, tv, htvLu, hRegM, hRegN⟩ := hInv.2 v reg d normed hm'
        exact ⟨hRegV, tv, htvLu,
          hFrame1 reg d tv hRegV hRegM (checkDisjointAll_elim hDisjAll v reg d normed hm')
            (checkStageDisjointAll_elim hStageAll v reg d normed hm'), hRegN⟩
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutRest, hInvF⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hW01 hW1 hSliceNorm
        hInM1 hInv1 hRestVal
    refine ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutRest.trans hOutEq1, hInvF⟩
  | _ :: _, _, [], _, _, _, _, _, _, _, hVal => by cases hVal

/-- Multi-output W-strip progress invariant: every logical output `j` already matches on all
    columns `col < w0`, and every logical output `j < curOi` also matches on `[w0, w1)`. -/
private def WOutputsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnvFull : DagEnv) (w0 w1 curOi : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (j : Fin allOuts.size) (t : Tensor UInt16 allOuts[j].dims),
      lookupDagVal vEnvFull allOuts[j].id = some ⟨allOuts[j].dims, t⟩ →
      ∀ (ch : Fin allOuts[j].dims.c) (r : Fin allOuts[j].dims.h) (col : Fin allOuts[j].dims.w),
        (col.val < w0 ∨ (j.val < curOi ∧ col.val < w1)) →
        elemAt allOuts[j].dims (packedOutOffset allOuts j.val) y ch r col = some (t ch r col)

private theorem lookupLoc_mem_ws {loc : LiveLocMap} {v : ValueId} {reg : MemRegion}
    {d : TensorDims} {n : Bool} (h : lookupLoc loc v = some (reg, d, n)) :
    (v, reg, d, n) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, rk, dk, nk⟩; unfold lookupLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem validateWStitchTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ wFull)
    (hTail32 : w1 < wFull → (w1 - w0) % 32 = 0)
    {allOuts : Array DagAneOutput} {vEnvFull vEnvStrip : DagEnv}
    (hAllOutsH : ∀ oi : Fin allOuts.size, allOuts[oi].dims.h = 1 ∧ allOuts[oi].dims.w = wFull)
    (hSliceM : WEnvSliceMatch wFull w0 w1 hw1 vEnvFull vEnvStrip) :
    ∀ {oi taskId nextTaskId : Nat} {remOuts : List DagAneOutput}
      {tasks remTasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState}
      (_hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k] = allOuts[oi + k]'(by omega)) →
      LiveStateMatch out0 vEnvStrip loc st →
      WOutputsMatch out0 allOuts vEnvFull w0 w1 oi st →
      validateWStitchTasks info out0 allOuts w0 (w1 - w0) oi remOuts taskId tasks loc =
        .ok (nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        WOutputsMatch out0 allOuts vEnvFull w0 w1 allOuts.size stFinal
  | oi, taskId, nextTaskId, [], tasks, remTasks, loc, st, hLen, _, _, hOutM, hVal => by
    cases hVal
    have hOiEq : oi = allOuts.size := by simp at hLen; exact hLen
    subst hOiEq
    exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | oi, taskId, nextTaskId, outSpec :: restOuts, task :: restTasks, remTasks, loc, st,
      hLen, hIdxEq, hInv, hOutM, hVal => by
    unfold validateWStitchTasks at hVal
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocOut, hVal1⟩ := ex_bind_ws hVal
    have hLocOut := requireSome_ws hLocOut; dsimp only at hVal1
    obtain ⟨_, hDimsEq, hVal2⟩ := ex_bind_ws hVal1
    have hDimsEq : srcD = { outSpec.dims with w := w1 - w0 } := of_decide_eq_true (guardOk_ws hDimsEq)
    subst hDimsEq
    obtain ⟨_, hNormOk, hVal3⟩ := ex_bind_ws hVal2; have hNormOk := guardOk_ws hNormOk
    obtain ⟨⟨dst, stages⟩, hCopy, hVal4⟩ := ex_bind_ws hVal3; dsimp only at hVal4
    obtain ⟨_, hEquiv, hVal5⟩ := ex_bind_ws hVal4; have hEquiv := guardOk_ws hEquiv
    obtain ⟨_, hDisjAll, hVal6⟩ := ex_bind_ws hVal5
    obtain ⟨_, hStageAll, hRestVal⟩ := ex_bind_ws hVal6
    have hOiLt : oi < allOuts.size := by simp at hLen; omega
    have hSpecEq : outSpec = allOuts[oi] := by have h0 := hIdxEq 0 (by simp); simpa using h0
    have ⟨hOutH, hOutW⟩ : outSpec.dims.h = 1 ∧ outSpec.dims.w = wFull := by
      rw [hSpecEq]; exact hAllOutsH ⟨oi, hOiLt⟩
    have ⟨hSrcV, tStrip, htStripLu, hSrcM, hSrcN⟩ :=
      hInv.2 outSpec.id srcReg { outSpec.dims with w := w1 - w0 } srcNorm (lookupLoc_mem_ws hLocOut)
    have hPosStrip : 0 < ({ outSpec.dims with w := w1 - w0 } : TensorDims).c ∧
        0 < ({ outSpec.dims with w := w1 - w0 } : TensorDims).h ∧
        0 < ({ outSpec.dims with w := w1 - w0 } : TensorDims).w :=
      ⟨hSrcV.1, hSrcV.2.1, hSrcV.2.2.1⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        hPosStrip (hSrcN hNormOk) hInv.1 hSrcM hCopy
    let stillNeeded := restOuts.any (·.id == outSpec.id)
    let loc' := if stillNeeded then loc else loc.filter fun e => e.1 != outSpec.id
    have hLoc'Sub : ∀ e ∈ loc', e ∈ loc := by
      intro e he; dsimp only [loc'] at he
      split at he
      · exact he
      · exact (List.mem_filter.mp he).1
    have hInv1 : LiveStateMatch out0 vEnvStrip loc' st1 := by
      refine ⟨hOuts1, fun v r d n hm => ?_⟩
      have hmLoc := hLoc'Sub _ hm
      have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInv.2 v r d n hmLoc
      exact ⟨hrv, tv, htvLu,
        hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n hmLoc)
          (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩
    rcases hOutM with ⟨y, hy, hOutCells⟩
    rcases hOuts1 with ⟨y1, hy1⟩
    have hOutM1 : WOutputsMatch out0 allOuts vEnvFull w0 w1 (oi + 1) st1 := by
      refine ⟨y1, hy1, fun j tj htjLu ch r col hColCond => ?_⟩
      have ⟨hjH, hjW⟩ := hAllOutsH j
      have hr0 : r.val = 0 := by omega
      have hSlotJOff : packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val =
          packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val 0 col.val := by
        rw [hr0]
      have hEvenB : (packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val) % 2 = 0 := by
        have h1 := packedOutOffset_dvd_64 allOuts j.val
        have h2 := surfOffset_even_ws allOuts[j].dims ch.val r.val col.val
        omega
      by_cases hjEq : j.val = oi
      · -- Same output slot `oi`
        let oiFin : Fin allOuts.size := ⟨oi, hOiLt⟩
        have hFinEq : j = oiFin := Fin.ext hjEq
        subst hFinEq
        have hDimEq : allOuts[oiFin].dims = outSpec.dims := by
          simpa [oiFin] using congrArg DagAneOutput.dims hSpecEq.symm
        by_cases hLt0 : col.val < w0
        · -- Column `< w0`: preserved by `outputWStrip_outside_col`
          have ⟨hCoord, hRow⟩ := outputWStrip_outside_col (out0 := out0) (d := outSpec.dims)
            (ch := ch.val) (col := col.val)
            hOutH hw032 hw01 (by omega) (by rw [hOutW]; exact hTail32)
            hDstV hEquiv (by rw [← hDimEq]; exact ch.isLt) (by rw [← hDimEq]; exact col.isLt) (Or.inl hLt0)
          have hPres := hOutPres1.2.2 y y1 hy hy1
            (packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims ch.val r.val col.val) hEvenB
          have hBEq : packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims ch.val r.val col.val =
              packedOutOffset allOuts oi + surfOffset outSpec.dims ch.val 0 col.val := by
            let cv := ch.val; let rv := r.val; let colv := col.val
            have hr0' : rv = 0 := hr0
            change packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims cv rv colv =
              packedOutOffset allOuts oi + surfOffset outSpec.dims cv 0 colv
            rw [hDimEq, hr0']
          have hPres' : y1.getD ((packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims ch.val r.val col.val) / 2) none =
              y.getD ((packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims ch.val r.val col.val) / 2) none := by
            rw [hBEq] at hPres ⊢
            exact hPres (by simpa [hOutH] using hCoord) (by simpa [hOutH] using hRow)
          unfold elemAt
          rw [hPres']
          exact hOutCells oiFin tj htjLu ch r col (Or.inl hLt0)
        · -- Column `w0 ≤ col < w1`: just written by `st1`!
          have hColLt1 : col.val < w1 := by rcases hColCond with h | ⟨_, h⟩ <;> omega
          have hExpM : RegionMatches st1
              (outputWStripSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi) w0)
              { outSpec.dims with w := w1 - w0 } tStrip :=
            memRegionEquiv_regionMatches (memRegionEquiv_symm hEquiv) hDstM1
          rcases hExpM with ⟨bufOut, hReadOut, hElemsOut⟩
          simp only [outputWStripSurfRegionAt, ProgState.readBuf, hy1, beq_self_eq_true,
            Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
          subst hReadOut
          obtain ⟨_, hWFullJ, hStripLu'⟩ := hSliceM allOuts[oiFin].id allOuts[oiFin].dims tj htjLu
          have hSpecId : outSpec.id = allOuts[oiFin].id := by
            simpa [oiFin] using congrArg DagAneOutput.id hSpecEq
          rw [hSpecId] at htStripLu
          have hSigEq : (⟨{ outSpec.dims with w := w1 - w0 }, tStrip⟩ : DagVal) =
              ⟨{ allOuts[oiFin].dims with w := w1 - w0 },
                sliceTensorW allOuts[oiFin].dims tj w0 w1 (hWFullJ.symm ▸ hw1)⟩ :=
            Option.some.inj (htStripLu.symm.trans hStripLu')
          have hE := hElemsOut ⟨ch.val, by rw [← hDimEq]; exact ch.isLt⟩
            ⟨r.val, by rw [← hDimEq]; exact r.isLt⟩ ⟨col.val - w0, by dsimp only; omega⟩
          have hOffEq : (outputWStripSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi) w0).port.offset
              ch.val r.val (col.val - w0) =
              packedOutOffset allOuts oi + surfOffset allOuts[oiFin].dims ch.val r.val col.val := by
            simp only [outputWStripSurfRegionAt, MemPort.offset, surfOffset, hDimEq, hr0, Nat.zero_mul, Nat.add_zero]
            let a := ch.val * surfPlane outSpec.dims
            change packedOutOffset allOuts oi + 2 * w0 + a + 2 * (col.val - w0) =
              packedOutOffset allOuts oi + (a + 2 * col.val)
            omega
          unfold elemAt
          rw [← hOffEq, hE]
          congr 1
          have htValEq : tStrip ⟨ch.val, by rw [← hDimEq]; exact ch.isLt⟩
              ⟨r.val, by rw [← hDimEq]; exact r.isLt⟩ ⟨col.val - w0, by dsimp only; omega⟩ =
              sliceTensorW allOuts[oiFin].dims tj w0 w1 (hWFullJ.symm ▸ hw1) ch r ⟨col.val - w0, by dsimp only; omega⟩ := by
            have hSub : ∀ (d1 d2 : TensorDims) (hd : d1 = d2) (t1 : Tensor UInt16 { d1 with w := w1 - w0 })
                (t2 : Tensor UInt16 { d2 with w := w1 - w0 }),
                (⟨{ d1 with w := w1 - w0 }, t1⟩ : DagVal) = ⟨{ d2 with w := w1 - w0 }, t2⟩ →
                ∀ (c' : Fin d2.c) (r' : Fin d2.h) (x' : Fin (w1 - w0)),
                  t1 ⟨c'.val, hd ▸ c'.isLt⟩ ⟨r'.val, hd ▸ r'.isLt⟩ x' = t2 c' r' x' := by
              intro d1 d2 hd t1 t2 hS c' r' x'
              subst hd
              have htEq : t1 = t2 := eq_of_heq (Sigma.mk.inj hS).2
              subst htEq; rfl
            exact hSub outSpec.dims allOuts[oiFin].dims hDimEq.symm tStrip _ hSigEq ch r ⟨col.val - w0, by omega⟩
          rw [htValEq]
          dsimp only [sliceTensorW]
          congr 1; apply Fin.ext; dsimp only; omega
      · -- Different output slot `j ≠ oi`: preserved by `outputWStrip_outside_slot`
        have hOutSlot :
            packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val <
              packedOutOffset allOuts oi ∨
            packedOutOffset allOuts oi + surfSpan outSpec.dims ≤
              packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val := by
          have hOffLt := surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
          simp only [Fin.getElem_fin] at hOffLt ⊢
          by_cases hjLt : j.val < oi
          · left
            have hLe := packedOutOffset_slot_le (outs := allOuts) hjLt (by omega)
            omega
          · right
            have hLe := packedOutOffset_slot_le (outs := allOuts) (show oi < j.val by omega) (by omega)
            rw [← hSpecEq] at hLe
            omega
        have ⟨hCoord, hRow⟩ := outputWStrip_outside_slot (out0 := out0) (d := outSpec.dims)
          hOutH hw032 hw01 (by omega) hDstV hEquiv hOutSlot
        have hPres := hOutPres1.2.2 y y1 hy hy1
          (packedOutOffset allOuts j.val + surfOffset allOuts[j].dims ch.val r.val col.val) hEvenB
          (by simpa [hOutH] using hCoord) (by simpa [hOutH] using hRow)
        unfold elemAt
        rw [hPres]
        have hPrevCond : col.val < w0 ∨ (j.val < oi ∧ col.val < w1) := by
          rcases hColCond with h | ⟨hjLt1, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h⟩
        exact hOutCells j tj htjLu ch r col hPrevCond
    have hLenRest : oi + 1 + restOuts.length = allOuts.size := by simp at hLen; omega
    have hIdxRest : ∀ k (hk : k < restOuts.length), restOuts[k] = allOuts[oi + 1 + k]'(by omega) := by
      intro k hk
      have hk1 := hIdxEq (k + 1) (by simp; omega)
      have hAdd : oi + (k + 1) = oi + 1 + k := by omega
      simpa [hAdd] using hk1
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hw032 hw01 hw1 hTail32 hAllOutsH hSliceM hLenRest hIdxRest hInv1 hOutM1 hRestVal
    refine ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutF⟩
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

private theorem initMultiDagEnv_dom_ws (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

private theorem initMultiDagEnv_shapesMatch_ws (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims)
      (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
          some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
    | succ _ ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
      rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢; subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList] at hl; exact hAux (fun i => desc.inputs[i]) xs v d hl

private theorem validateWStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {inPairs : List (ValidatedSurface × DagAneInput)}
    {lastUse : ValueId → Nat} {wFull stripW sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvNormOut : DagEnv}
    (hStripWPos : 0 < stripW) (hStripW32 : stripW % 32 = 0)
    (hSCountEq : sCount = ceilDiv wFull stripW)
    (hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = wFull)
    (hAllOutsH : ∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = 1 ∧ desc.outputs[oi].dims.w = wFull)
    (hEligAll : ∀ nd ∈ desc.nodes.toList, checkWStripNodeEligible wFull nd = .ok ())
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvNorm : evalDagNodes (initMultiDagEnv desc (fun i ch r col => neNorm (xs i ch r col)))
      desc.nodes.toList = some vEnvNormOut) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      WInputsMatch wFull (initMultiDagEnv desc xs) inPairs st →
      WOutputsMatch out0 desc.outputs vEnvNormOut (min wFull (s * stripW)) (min wFull (s * stripW)) 0 st →
      validateWStripLoop hwx info out0 desc inPairs lastUse wFull stripW sCount totalTasks
        s taskId tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        WOutputsMatch out0 desc.outputs vEnvNormOut
          (min wFull (sCount * stripW)) (min wFull (sCount * stripW)) 0 stFinal
  | 0, s, taskId, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := by omega
    unfold validateWStripLoop at hLoop
    simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ws hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => simp at hEmpty
    subst hNil
    have hMinEq : min wFull (s * stripW) = min wFull (sCount * stripW) := by
      have h1 : wFull ≤ sCount * stripW := hSCountEq ▸ ceilDiv_mul_ge_ws hStripWPos
      have h2 : sCount * stripW ≤ s * stripW := Nat.mul_le_mul_right stripW hsGe
      omega
    rw [hMinEq] at hOutM
    exact ⟨st, rfl, hOutM⟩
  | rem + 1, s, taskId, tasks, st, hRem, hInM, hOutM, hLoop => by
    have hsLt : s < sCount := by omega
    have hNotGe : ¬(s ≥ sCount) := by omega
    unfold validateWStripLoop at hLoop
    simp only [hNotGe, ↓reduceIte] at hLoop
    obtain ⟨_, hBandOk, hLoop1⟩ := ex_bind_ws hLoop
    have hBandOk := guardOk_ws hBandOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨locAfterSlice, afterSliceId, afterSliceTasks⟩, hSliceVal, hLoop2⟩ := ex_bind_ws hLoop1
    dsimp only at hLoop2
    obtain ⟨⟨afterStitchId, remTasks⟩, hStepsVal, hRestLoop⟩ := ex_bind_ws hLoop2
    dsimp only at hRestLoop
    let w0 := (stripOutBand wFull stripW s).1
    let w1 := (stripOutBand wFull stripW s).2
    have hw0Eq : w0 = s * stripW := rfl
    have hw1Eq : w1 = min wFull (s * stripW + stripW) := rfl
    have hw01 : w0 < w1 := hBandOk.1
    have hw1Le : w1 ≤ wFull := hBandOk.2
    have hw032 : w0 % 32 = 0 := by rw [hw0Eq, Nat.mul_mod, hStripW32]; simp
    have hTail32 : w1 < wFull → (w1 - w0) % 32 = 0 := by
      intro hlt
      have h1 : w1 = s * stripW + stripW := by rw [hw1Eq]; omega
      have hDiff : w1 - w0 = stripW := by omega
      rw [hDiff]; exact hStripW32
    -- Build strip-sliced normalized input environment `vEnvStrip0`
    let xsNorm : desc.Inputs := fun i ch r col => neNorm (xs i ch r col)
    let xsStrip : (i : Fin desc.inputs.size) → Tensor UInt16 { desc.inputs[i].dims with w := w1 - w0 } :=
      fun i =>
        have hWIn : desc.inputs[i].dims.w = wFull :=
          (hAllInsH desc.inputs[i] (Array.getElem_mem_toList i.isLt)).2
        sliceTensorW desc.inputs[i].dims (xsNorm i) w0 w1 (by omega)
    let vEnvStrip0 : DagEnv :=
      List.ofFn fun i : Fin desc.inputs.size =>
        (desc.inputs[i].id, ⟨{ desc.inputs[i].dims with w := w1 - w0 }, xsStrip i⟩)
    -- Relate `initMultiDagEnv desc xs` to `vEnvStrip0` for `validateWSliceTasks_sound`
    have hSliceNorm : ∀ v d t, lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩ →
        (hdw : d.w = wFull) →
        lookupDagVal vEnvStrip0 v =
          some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hw1Le) ch r dx)⟩ := by
      have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput)
          (g : (i : Fin n) → Tensor UInt16 (f i).dims)
          (hW : ∀ i, (f i).dims.w = wFull) (v : ValueId) (d : TensorDims) (t : Tensor UInt16 d),
          lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t⟩ →
          (hdw : d.w = wFull) →
          lookupDagVal (List.ofFn fun i : Fin n =>
            ((f i).id, (⟨{ (f i).dims with w := w1 - w0 },
              sliceTensorW (f i).dims (fun ch r col => neNorm (g i ch r col)) w0 w1 ((hW i).symm ▸ hw1Le)⟩ : DagVal))) v =
            some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hw1Le) ch r dx)⟩ := by
        intro n; induction n with
        | zero => intro _ _ _ _ _ _ hl; simp [List.ofFn, lookupDagVal] at hl
        | succ k ih =>
          intro f g hW v d t hl hdw
          rw [List.ofFn_succ, lookupDagVal] at hl
          rw [List.ofFn_succ, lookupDagVal]
          by_cases hEq : (f 0).id == v
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
            cases hl; rfl
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
            exact ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hW i.succ) v d t hl hdw
      intro v d t hl hdw
      exact hAux (fun i => desc.inputs[i]) xs
        (fun i => (hAllInsH desc.inputs[i] (Array.getElem_mem_toList i.isLt)).2) v d t hl hdw
    -- Relate `initMultiDagEnv desc xsNorm` to `vEnvStrip0` via `WEnvSliceMatch`
    have hSliceMatch0 : WEnvSliceMatch wFull w0 w1 hw1Le (initMultiDagEnv desc xsNorm) vEnvStrip0 := by
      have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput)
          (g : (i : Fin n) → Tensor UInt16 (f i).dims)
          (hHW : ∀ i, (f i).dims.h = 1 ∧ (f i).dims.w = wFull) (v : ValueId) (d : TensorDims) (t : Tensor UInt16 d),
          lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t⟩ →
          ∃ (_ : d.h = 1) (hW : d.w = wFull),
            lookupDagVal (List.ofFn fun i : Fin n =>
              ((f i).id, (⟨{ (f i).dims with w := w1 - w0 },
                sliceTensorW (f i).dims (g i) w0 w1 ((hHW i).2.symm ▸ hw1Le)⟩ : DagVal))) v =
              some ⟨{ d with w := w1 - w0 }, sliceTensorW d t w0 w1 (hW.symm ▸ hw1Le)⟩ := by
        intro n; induction n with
        | zero => intro _ _ _ _ _ _ hl; simp [List.ofFn, lookupDagVal] at hl
        | succ k ih =>
          intro f g hHW v d t hl
          rw [List.ofFn_succ, lookupDagVal] at hl
          rw [List.ofFn_succ, lookupDagVal]
          by_cases hEq : (f 0).id == v
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
            cases hl
            exact ⟨(hHW 0).1, (hHW 0).2, rfl⟩
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
            exact ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hHW i.succ) v d t hl
      intro v d t hl
      exact hAux (fun i => desc.inputs[i]) xsNorm
        (fun i => hAllInsH desc.inputs[i] (Array.getElem_mem_toList i.isLt)) v d t hl
    -- Domain equality for `vEnvStrip0` vs `stripShapeEnvW (w1 - w0) (dagInputShapeEnv desc.inputs.toList)`
    have hDomStrip0 : ∀ k, (lookupDagVal vEnvStrip0 k).isSome =
        (lookupShape (stripShapeEnvW (w1 - w0) (dagInputShapeEnv desc.inputs.toList)) k).isSome := by
      intro k
      rw [lookupShape_stripShapeEnvW]
      have h1 := initMultiDagEnv_dom_ws desc xsNorm k
      cases hl : lookupDagVal (initMultiDagEnv desc xsNorm) k with
      | none =>
        have hS : lookupShape (dagInputShapeEnv desc.inputs.toList) k = none := by
          rw [hl] at h1; cases h2 : lookupShape (dagInputShapeEnv desc.inputs.toList) k <;> simp [h2] at h1 ⊢
        rw [hS]
        cases hlS : lookupDagVal vEnvStrip0 k with
        | none => rfl
        | some _ =>
          -- impossible since `vEnvStrip0` and `initMultiDagEnv` have identical keys
          have hKeys : (vEnvStrip0.map Prod.fst) = ((initMultiDagEnv desc xsNorm).map Prod.fst) := by
            apply List.ext_getElem <;> simp [vEnvStrip0, initMultiDagEnv]
          have hSameDom : ∀ (l1 l2 : DagEnv), l1.map Prod.fst = l2.map Prod.fst →
              (lookupDagVal l1 k).isSome = (lookupDagVal l2 k).isSome := by
            intro l1; induction l1 with
            | nil => intro l2 hm; cases l2 with | nil => rfl | cons _ _ => simp at hm
            | cons a r1 ih1 =>
              intro l2 hm; cases l2 with
              | nil => simp at hm
              | cons b r2 =>
                simp only [List.map_cons, List.cons.injEq] at hm
                unfold lookupDagVal; rw [hm.1]
                by_cases hEq : b.1 == k
                · simp [hEq]
                · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih1 r2 hm.2
          have hD := hSameDom vEnvStrip0 (initMultiDagEnv desc xsNorm) hKeys
          rw [hl, hlS] at hD; cases hD
      | some dv =>
        rcases dv with ⟨d, t⟩
        have hLuS := (hSliceMatch0 k d t hl).2.2
        rw [hLuS]
        rw [hl] at h1
        cases h2 : lookupShape (dagInputShapeEnv desc.inputs.toList) k <;> simp [h2] at h1 ⊢
    -- Step 1: `validateWSliceTasks_sound`
    have hInv0 : LiveStateMatch out0 vEnvStrip0 [] st :=
      ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, fun _ _ _ _ hm => by cases hm⟩
    obtain ⟨stAfterSlice, tsSlice, hSplitSlice, hAfterSliceId, hRunSlice, hInSlice, hOutSlice, hInvAfterSlice⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hw01 hw1Le hSliceNorm
        hInM hInv0 hSliceVal
    -- Step 2: `validateDagStepsWithCont_sound` (with `forbidOutputSurf = true`)
    have hNodesVStrip := dagNodesValid_stripNodeW (wFull := wFull) (curW := w1 - w0) (by omega) hNodesV hEligAll
    obtain ⟨vEnvStripF, stAfterNodes, tsNodes, remAfterNodes, afterNodesId, locAfterNodes,
        hSplitNodes, hAfterNodesId, hEvStrip, hRunNodes, hInvAfterNodes, hContVal, hInNodes, hOutNodes⟩ :=
      validateDagStepsWithCont_sound (forbidOutputSurf := true) hNodesVStrip hDomStrip0 hInvAfterSlice hStepsVal
    have hOutNodesEq : stAfterNodes.outputs = stAfterSlice.outputs := hOutNodes rfl
    obtain ⟨vEnvStripF', hEvStrip', hSliceMatchF⟩ :=
      evalDagNodes_stripNodeW hw01 hw1Le hEligAll hSliceMatch0 hEvNorm
    have hStripFEq : vEnvStripF = vEnvStripF' := Option.some.inj (hEvStrip.symm.trans hEvStrip')
    subst hStripFEq
    -- Step 3: `validateWStitchTasks_sound`
    obtain ⟨_, _, hStitchVal⟩ := ex_bind_ws hContVal
    have hMinPrev : min wFull (s * stripW) = w0 := by
      have hw0Lt : w0 < wFull := stripOutBand_lt_full_ws hStripWPos (hSCountEq ▸ hsLt)
      rw [hw0Eq]; omega
    have hOutMNodes : WOutputsMatch out0 desc.outputs vEnvNormOut w0 w1 0 stAfterNodes := by
      rcases hOutM with ⟨y, hy, hCells⟩
      refine ⟨y, by rw [hOutNodesEq, hOutSlice, hy], fun j tj hLu ch r col hCond => ?_⟩
      rcases hCond with hLt0 | ⟨hLt0', _⟩
      · exact hCells j tj hLu ch r col (Or.inl (by rw [hMinPrev]; exact hLt0))
      · omega
    obtain ⟨stAfterStitch, tsStitch, hSplitStitch, hAfterStitchId, hRunStitch, hInStitch, hOutAfterStitch⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hw032 hw01 hw1Le hTail32 hAllOutsH hSliceMatchF
        (by simp) (fun k hk => by simp) hInvAfterNodes hOutMNodes hStitchVal
    -- Step 4: Recurse on strip `s + 1`
    have hInNext : WInputsMatch wFull (initMultiDagEnv desc xs) inPairs stAfterStitch := by
      intro surf inp hm
      obtain ⟨hc, hh, hw, t, hl, hr⟩ := hInM surf inp hm
      exact ⟨hc, hh, hw, t, hl, by simpa [ProgState.readBuf, hInStitch, hInNodes, hInSlice] using hr⟩
    have hMinNext : min wFull ((s + 1) * stripW) = w1 := by
      have hMul : (s + 1) * stripW = s * stripW + stripW := by rw [Nat.add_mul, Nat.one_mul]
      rw [hMul, hw1Eq]
    have hOutNext : WOutputsMatch out0 desc.outputs vEnvNormOut
        (min wFull ((s + 1) * stripW)) (min wFull ((s + 1) * stripW)) 0 stAfterStitch := by
      rcases hOutAfterStitch with ⟨y', hy', hCells'⟩
      refine ⟨y', hy', fun j tj hLu ch r col hCond => ?_⟩
      have hColLt1 : col.val < w1 := by
        rw [hMinNext] at hCond; rcases hCond with h | ⟨_, h⟩ <;> exact h
      exact hCells' j tj hLu ch r col (Or.inr ⟨j.isLt, hColLt1⟩)
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateWStripLoop_sound hStripWPos hStripW32 hSCountEq hAllInsH hAllOutsH hEligAll
        hNodesV hEvNorm rem (s + 1) afterStitchId remTasks stAfterStitch (by omega)
        hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    have hTaskSplitAll : tasks = tsSlice ++ (tsNodes ++ (tsStitch ++ remTasks)) := by
      rw [hSplitSlice, hSplitNodes, hSplitStitch]
    rw [hTaskSplitAll, runTasksFrom_append_dag, hRunSlice]
    simp only [bind, Except.bind, ← hAfterSliceId]
    rw [runTasksFrom_append_dag, hRunNodes]
    simp only [bind, Except.bind, ← hAfterNodesId]
    rw [runTasksFrom_append_dag, hRunStitch]
    simp only [bind, Except.bind, ← hAfterStitchId]
    exact hRunRest

-- ============================================================================
-- 8. Top-Level W-Strip Soundness Theorems
-- ============================================================================

private theorem wStrip_init_inputs_match
    {info : HwxInfo} {desc : MultiDagAneDesc} {xs : desc.Inputs} {wFull : Nat}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (desc.inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = wFull) :
    WInputsMatch wFull (initMultiDagEnv desc xs)
      ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := outs0, l2 := #[], scratch := #[] } := by
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [MultiDagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  intro s inp hm
  rcases inp with ⟨vIn, dIn⟩
  have hMemOfFn : (s, ({ id := vIn, dims := dIn } : DagAneInput)) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip
        (List.ofFn (fun j : Fin desc.inputs.size => desc.inputs[j])) := by
    rwa [← hInpToList]
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
      (fun j : Fin desc.inputs.size => desc.inputs[j]) xs
      (by rw [Array.length_toList]; exact hInSz) hMemOfFn
  have hPosI := hInPos desc.inputs[i] (Array.getElem_mem_toList i.isLt)
  have hHWI := hAllInsH desc.inputs[i] (Array.getElem_mem_toList i.isLt)
  have hEnvNd : ((initMultiDagEnv desc xs).map Prod.fst).Nodup := by
    have hmap : (initMultiDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
      apply List.ext_getElem <;> simp [initMultiDagEnv]
    rw [hmap]; exact hIdNd
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) =
      .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
    have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
        (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
      apply List.ext_getElem <;> simp
    have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
      cases a; simp
    dsimp only [ProgState.readBuf]
    rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
  have hInpEq : ({ id := vIn, dims := dIn } : DagAneInput) = desc.inputs[i] := by
    cases hDi : desc.inputs[i]; simp [hDi] at hd hid; simp [hd, hid]
  rw [hInpEq]
  exact ⟨hPosI.1, hHWI.1, hHWI.2, xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩

private theorem wStrip_init_norm_rel
    {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hNonNaN : ∀ (ii : Fin desc.inputs.size)
      (ch : Fin desc.inputs[ii].dims.c) (r : Fin desc.inputs[ii].dims.h)
      (col : Fin desc.inputs[ii].dims.w), isF16NaN (xs ii ch r col) = false) :
    WEnvNormRel (dagInputShapeEnv desc.inputs.toList)
      (initMultiDagEnv desc xs)
      (initMultiDagEnv desc (fun i ch r col => neNorm (xs i ch r col))) := by
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput)
      (g : (i : Fin n) → Tensor UInt16 (f i).dims)
      (hN : ∀ i ch r col, isF16NaN (g i ch r col) = false)
      (v : ValueId) (d : TensorDims) (t1 : Tensor UInt16 d),
      lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t1⟩ →
      ∃ t2, lookupDagVal (List.ofFn fun i : Fin n =>
        ((f i).id, (⟨(f i).dims, fun ch r col => neNorm (g i ch r col)⟩ : DagVal))) v = some ⟨d, t2⟩ ∧
        (lookupShape (dagInputShapeEnv (List.ofFn f)) v = none → t2 = t1) ∧
        (∀ ch r col, t2 ch r col = t1 ch r col ∨ (isF16NaN (t1 ch r col) = false ∧ t2 ch r col = neNorm (t1 ch r col))) := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ _ hl; simp [List.ofFn, lookupDagVal] at hl
    | succ k ih =>
      intro f g hN v d t1 hl
      rw [List.ofFn_succ, lookupDagVal] at hl
      rw [List.ofFn_succ, lookupDagVal, List.ofFn_succ, dagInputShapeEnv, lookupShape]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        cases hl
        exact ⟨_, rfl, (fun hContra => by cases hContra), fun ch r col => Or.inr ⟨hN 0 ch r col, rfl⟩⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hN i.succ) v d t1 hl
  intro v d t1 hl
  rw [hInpToList]
  exact hAux (fun i => desc.inputs[i]) xs hNonNaN v d t1 hl

private theorem wStrip_runProgram_of_runTasksFrom
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {tasks : Array DecodedTask}
    {inputs : Array (Machine.Surface UInt16)} {out0 : ValidatedSurface}
    {y : Machine.Surface UInt16} {stFinal : ProgState}
    (hSlice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDecode : decodeTaskStream info.target text = .ok tasks)
    (hTGe : 1 ≤ tasks.size)
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hOutNdB : decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true)
    (hInSurfSz : inputs.size = (info.surfaces.filter (·.direction == .input)).size)
    (hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal)
    (hyEq : stFinal.outputs = #[(out0, y)]) :
    Machine.runProgram hwx info inputs = .ok #[y] := by
  unfold Machine.runProgram
  simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
    hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hRunAll]
  simp only [hyEq, Array.map_singleton]

private theorem wStrip_unpack_header
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo} {strict : Bool}
    {desc : MultiDagAneDesc}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateWStripDagHwx aneIn aneOut hwx info strict = .ok ()) :
    ∃ (out0Spec : DagAneOutput) (text : ByteArray) (tasks : Array DecodedTask) (out0 : ValidatedSurface),
      0 < aneOut.stripHeight ∧
      aneOut.stripHeight % 32 = 0 ∧
      aneOut.stripCount = ceilDiv out0Spec.dims.w aneOut.stripHeight ∧
      (∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = out0Spec.dims.w) ∧
      (∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = 1 ∧ desc.outputs[oi].dims.w = out0Spec.dims.w) ∧
      (∀ nd ∈ desc.nodes.toList, checkWStripNodeEligible out0Spec.dims.w nd = .ok ()) ∧
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      1 ≤ tasks.size ∧
      (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size ∧
      info.surfaces.filter (·.direction == .output) = #[out0] ∧
      decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true ∧
      decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true ∧
      (∀ (s : ValidatedSurface) (inp : DagAneInput),
        (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList →
        s.span.toNat = surfSpan inp.dims) ∧
      validateWStripLoop hwx info out0 desc
        ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)
        (lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size)
        out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList = .ok () := by
  unfold validateWStripDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨_, _, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, _, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, hStripWOk, hVal⟩ := ex_bind_ws hVal
  have hStripWOk := guardOk_ws hStripWOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hStripWOk
  obtain ⟨_, _, hVal⟩ := ex_bind_ws hVal
  obtain ⟨out0Spec, _, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, _, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, hSCountEqB, hVal⟩ := ex_bind_ws hVal
  have hSCountEq : aneOut.stripCount = ceilDiv out0Spec.dims.w aneOut.stripHeight :=
    beq_iff_eq.mp (guardOk_ws hSCountEqB)
  obtain ⟨_, hInsLoop, hVal⟩ := ex_bind_ws hVal
  rw [← Array.forIn_toList] at hInsLoop
  have hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ inp.dims.w = out0Spec.dims.w := by
    have hAll := forIn_list_except_yield_ws (fun x s h => by
      obtain ⟨_, _, h⟩ := ex_bind_ws h; cases h; rfl) desc.inputs.toList hInsLoop
    intro inp hm
    obtain ⟨_, hg, _⟩ := ex_bind_ws (hAll inp hm)
    have hg := guardOk_ws hg; simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact hg
  obtain ⟨_, hOutsLoop, hVal⟩ := ex_bind_ws hVal
  rw [← Array.forIn_toList] at hOutsLoop
  have hAllOutsH : ∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = 1 ∧ desc.outputs[oi].dims.w = out0Spec.dims.w := by
    have hAll := forIn_list_except_yield_ws (fun x s h => by
      obtain ⟨_, _, h⟩ := ex_bind_ws h; cases h; rfl) desc.outputs.toList hOutsLoop
    intro oi
    obtain ⟨_, hg, _⟩ := ex_bind_ws (hAll desc.outputs[oi] (Array.getElem_mem_toList oi.isLt))
    have hg := guardOk_ws hg; simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact hg
  obtain ⟨_, hNodesLoop, hVal⟩ := ex_bind_ws hVal
  rw [← Array.forIn_toList] at hNodesLoop
  have hEligAll : ∀ nd ∈ desc.nodes.toList, checkWStripNodeEligible out0Spec.dims.w nd = .ok () := by
    have hAll := forIn_list_except_yield_ws (fun x s h => by
      obtain ⟨_, _, h⟩ := ex_bind_ws h; cases h; rfl) desc.nodes.toList hNodesLoop
    intro nd hm
    obtain ⟨_, hE, _⟩ := ex_bind_ws (hAll nd hm)
    exact hE
  obtain ⟨text, hSlice, hVal⟩ := ex_bind_ws hVal
  obtain ⟨tasks, hDecode, hVal⟩ := ex_bind_ws hVal
  obtain ⟨_, hTGe, hVal⟩ := ex_bind_ws hVal; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_ws hTGe
  obtain ⟨_, hInSz, hVal⟩ := ex_bind_ws hVal; have hInSz := beq_iff_eq.mp (guardOk_ws hInSz)
  obtain ⟨_, hOutSz, hVal⟩ := ex_bind_ws hVal; have hOutSz := beq_iff_eq.mp (guardOk_ws hOutSz)
  obtain ⟨_, hInNdB, hVal⟩ := ex_bind_ws hVal; have hInNdB := guardOk_ws hInNdB
  obtain ⟨_, hOutNdB, hVal⟩ := ex_bind_ws hVal; have hOutNdB := guardOk_ws hOutNdB
  obtain ⟨out0, hOut0, hVal⟩ := ex_bind_ws hVal; have hOut0 := requireSome_ws hOut0
  have hAfterSpan :
      (do
        for (surf, inp) in (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList.zip desc.inputs.toList do
          guardOk ((ValidatedSurface.span surf).toNat == surfSpan (DagAneInput.dims inp))
            s!"W-strip DAG validator: input surface '{ValidatedSurface.shortName surf}' span {(ValidatedSurface.span surf).toNat} != expected {surfSpan (DagAneInput.dims inp)}"
        let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
        validateWStripLoop hwx info out0 desc
          ((info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList.zip desc.inputs.toList)
          lastUse out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList) = .ok () := by
    dsimp only at hVal
    split at hVal
    · obtain ⟨_, _, hRest⟩ := ex_bind_ws hVal; exact hRest
    · obtain ⟨_, _, hRest⟩ := ex_bind_ws hVal; exact hRest
  obtain ⟨_, hSpanLoop, hLoop⟩ := ex_bind_ws hAfterSpan
  have hSpans : ∀ (s : ValidatedSurface) (inp : DagAneInput),
      (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList →
      s.span.toNat = surfSpan inp.dims := by
    have hAll := forIn_list_except_yield_ws (fun x s h => by
      obtain ⟨_, _, h⟩ := ex_bind_ws h; cases h; rfl) _ hSpanLoop
    intro s inp hm
    obtain ⟨_, hg, _⟩ := ex_bind_ws (hAll (s, inp) hm)
    exact beq_iff_eq.mp (guardOk_ws hg)
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  exact ⟨out0Spec, text, tasks, out0, hStripWOk.1, hStripWOk.2, hSCountEq,
    hAllInsH, hAllOutsH, hEligAll, hSlice, hDecode, hTGe, hInSz, hOutsEq, hInNdB, hOutNdB, hSpans, hLoop⟩

/-- Reusable Translation Validator soundness theorem for W/sequence-stripped (`stripAxis = 3`)
    multi-output DAGs (`validateWStripDagHwx`), under the non-NaN input precondition required by
    `w_slice` (`neNorm`). -/
theorem validateWStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateWStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs)
    (hNonNaN : ∀ (ii : Fin desc.inputs.size)
      (ch : Fin desc.inputs[ii].dims.c) (r : Fin desc.inputs[ii].dims.h) (col : Fin desc.inputs[ii].dims.w),
      isF16NaN (xs ii ch r col) = false) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  obtain ⟨out0Spec, text, tasks, out0, hStripWPos, hStripW32, hSCountEq,
    hAllInsH, hAllOutsH, hEligAll, hSlice, hDecode, hTGe, hInSz, hOutsEq,
    hInNdB, hOutNdB, hSpans, hLoop⟩ := wStrip_unpack_header hDesc hVal
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [MultiDagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  -- Evaluate full DAG on raw `xs` AND on `neNorm`-ed `xsNorm`
  let xsNorm : desc.Inputs := fun i ch r col => neNorm (xs i ch r col)
  obtain ⟨vEnvRawOut, hEvRaw, hShapesRaw⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch_ws desc xs) hNodesV
  have hRel0 : WEnvNormRel (dagInputShapeEnv desc.inputs.toList)
      (initMultiDagEnv desc xs) (initMultiDagEnv desc xsNorm) :=
    wStrip_init_norm_rel hNonNaN
  obtain ⟨vEnvNormOut, hEvNorm, hRelFinal⟩ :=
    evalDagNodes_wStrip_neNorm (fun _ h => h) (initMultiDagEnv_dom_ws desc xs) hNodesV hEligAll hRel0 hEvRaw
  have hInM0 : WInputsMatch out0Spec.dims.w (initMultiDagEnv desc xs)
      ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList) st0 :=
    wStrip_init_inputs_match hInSz hInNdList hIdNd hInPos hAllInsH
  have hOutM0 : WOutputsMatch out0 desc.outputs vEnvNormOut
      (min out0Spec.dims.w (0 * aneOut.stripHeight))
      (min out0Spec.dims.w (0 * aneOut.stripHeight)) 0 st0 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq],
      fun _ _ _ _ _ _ hCond => by rcases hCond with h | ⟨h, _⟩ <;> simp at h⟩
  obtain ⟨stFinal, hRunAll, hOutFinal⟩ :=
    validateWStripLoop_sound hStripWPos hStripW32 hSCountEq hAllInsH hAllOutsH hEligAll
      hNodesV hEvNorm aneOut.stripCount 0 0 tasks.toList st0 (by omega) hInM0 hOutM0 hLoop
  rcases hOutFinal with ⟨y, hyEq, hAllCols⟩
  have hCover : min out0Spec.dims.w (aneOut.stripCount * aneOut.stripHeight) = out0Spec.dims.w :=
    Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge_ws hStripWPos)
  rw [hCover] at hAllCols
  refine ⟨y, ?_, fun oi ch r col => ?_⟩
  · have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
      simp [MultiDagAneDesc.inputSurfaces, hInSz]
    exact wStrip_runProgram_of_runTasksFrom hSlice hDecode hTGe hInNdB hOutNdB hInSurfSz
      hAllSurfSize hRunAll hyEq
  · have hOutMem : desc.outputs[oi] ∈ desc.outputs.toList := Array.getElem_mem_toList oi.isLt
    have ⟨hOutNone0, hOutShape⟩ := hOutsSpec desc.outputs[oi] hOutMem
    obtain ⟨tRaw, htRawLu⟩ := hShapesRaw desc.outputs[oi].id desc.outputs[oi].dims hOutShape
    obtain ⟨tNorm, htNormLu, htEqOfNone, _⟩ := hRelFinal desc.outputs[oi].id desc.outputs[oi].dims tRaw htRawLu
    have hEqT : tNorm = tRaw := htEqOfNone hOutNone0
    subst hEqT
    have hEvalEq : desc.evalTensor xs oi = some tNorm := by
      unfold MultiDagAneDesc.evalTensor
      rw [hEvRaw]; dsimp only; rw [htRawLu]; simp
    have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tNorm := by
      unfold MultiDagAneDesc.eval; simp [hEvalEq]
    rw [hEvalGet]
    have hColLt : col.val < out0Spec.dims.w := (hAllOutsH oi).2 ▸ col.isLt
    exact hAllCols oi tNorm htNormLu ch r col (Or.inl hColLt)

/-- When `validateWStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateWStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateWStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateWStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => simp [hExt] at hVal
  | some _ => simp [MultiDagAneProgram, hExt]

end Vane.Proofs.V2
