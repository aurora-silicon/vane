module

import Vane.Backend.SyncAndEmit -- shake: keep
public import Vane.Proofs.V2.BackendDag.Core

@[expose] public section

/-!
# Soundness of Verified NE MatMul Validators (`validateDagNeMatmulRaw`, `validateDagNeMatmulSingle`, `validateMatmulSlices`)

Proves soundness of both single-slice and multi-slice `.neMatmul` + `.matmulJoin` validation
against `Vane.Spec.Machine.stepNeMatmul`:
- `neNorm_evalNeMatmulCell`
- `validateDagNeMatmulRaw_sound`
- `validateDagNeMatmulSingle_sound`
- `validateMatmulSlices_sound`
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
-- 1. `evalNeMatmulCell` Normalization & Congruence
-- ============================================================================

theorem neNorm_evalNeMatmulCell (k : Nat) (scaleBits : UInt16)
    (readA readB : Nat → UInt16) :
    neNorm (evalNeMatmulCell k scaleBits readA readB) = evalNeMatmulCell k scaleBits readA readB := by
  unfold evalNeMatmulCell
  exact neNorm_nePoolScaleMul _ _

private theorem evalNeMatmulCell_congr {k : Nat} {scaleBits : UInt16}
    {readA1 readA2 readB1 readB2 : Nat → UInt16}
    (hA : ∀ ki < k, readA1 ki = readA2 ki)
    (hB : ∀ ki < k, readB1 ki = readB2 ki) :
    evalNeMatmulCell k scaleBits readA1 readB1 = evalNeMatmulCell k scaleBits readA2 readB2 := by
  unfold evalNeMatmulCell
  have hFold :
      List.foldl (fun acc ki => macAdd acc (macProd (readA1 ki) (readB1 ki)))
        { val := 0, posInf := false, negInf := false } (List.range k) =
      List.foldl (fun acc ki => macAdd acc (macProd (readA2 ki) (readB2 ki)))
        { val := 0, posInf := false, negInf := false } (List.range k) :=
    list_foldl_congr fun acc ki hki => by
      have hlt : ki < k := List.mem_range.mp hki
      rw [hA ki hlt, hB ki hlt]
  rw [hFold]

-- ============================================================================
-- 2. `NeMatmulDstPort` Decoding, Coord-Inverse, Disjointness & Write Lemmas
-- ============================================================================

private theorem alignUp64_add_mul64_mm (a m : Nat) (hm : m % 64 = 0) :
    alignUp (a + m) 64 = alignUp a 64 + m := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hmod : (a + m) % 64 = a % 64 := by omega
  rw [hmod]
  split
  · rfl
  · omega

/-- Invariant guaranteed by `decodeNeMatmulDstPort info ws b m n = .ok dst`. -/
def NeMatmulDstPortValid (dst : NeMatmulDstPort) (_b m n : Nat) : Prop :=
  dst.base % 64 = 0 ∧
  (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
  if dst.isL2 then
    dst.target = .l2 ∧
    dst.mStride = 2 * alignUp n 8 ∧
    dst.nStride = m * dst.mStride
  else
    dst.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ dst.mStride ∧ dst.mStride % 64 = 0 ∧
    m * dst.mStride ≤ dst.nStride ∧ dst.nStride % 64 = 0

private theorem ex_opt_guard_ok {α β : Type} {o : Option α} {p : α → Bool} {e : α → String}
    {k : Except String β} {r : β}
    (h : (match o with | some x => if p x = true then (Except.error (e x) >>= fun (_ : Unit) => k) else k | none => k) = .ok r) :
    k = .ok r := by
  cases o with
  | none => exact h
  | some x =>
    dsimp only at h
    split at h
    · simp [bind, Except.bind] at h
    · exact h

private theorem ex_opt_two_guard_ok {α β : Type} {o : Option α} {p : α → Bool} {q : Prop}
    [Decidable q] {e1 : α → String} {e2 : String} {k : Except String β} {r : β}
    (h : (match o with
      | some x => if p x = true then (Except.error (e1 x) >>= fun (_ : Unit) => k) else k
      | none => if q then (Except.error e2 >>= fun (_ : Unit) => k) else k) = .ok r) :
    k = .ok r := by
  cases o with
  | some x =>
    dsimp only at h
    split at h
    · simp [bind, Except.bind] at h
    · exact h
  | none =>
    dsimp only at h
    split at h
    · simp [bind, Except.bind] at h
    · exact h

private theorem ex_ite_bool_val_k {α β : Type} {c : Bool} {e : String} {v : α}
    {k : α → Except String β} {r : β}
    (h : (if c = true then (Except.error e >>= k) else (pure v >>= k)) = .ok r) :
    c = false ∧ k v = .ok r := by
  cases c with
  | true => simp only [bind, Except.bind] at h; cases h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h; exact ⟨rfl, h⟩

private theorem ex_ite_prop_val_k {α β : Type} {p : Prop} [Decidable p] {e : String} {v : α}
    {k : α → Except String β} {r : β}
    (h : (if p then (Except.error e >>= k) else (pure v >>= k)) = .ok r) :
    ¬p ∧ k v = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, bind, Except.bind] at h; cases h
  · simp only [hp, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h; exact ⟨hp, h⟩

private theorem decodeNeMatmulDstPort_valid {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {dst : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok dst) :
    NeMatmulDstPortValid dst b m n := by
  unfold decodeNeMatmulDstPort at hOk
  obtain ⟨_, _, hOk1⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk2⟩ := except_bind_ok_dag hOk1
  obtain ⟨_, _, hOk3⟩ := except_bind_ok_dag hOk2
  have ⟨_, hOk4⟩ := ex_ite_bind_err_dag hOk3
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    simp only [hModeL2, ↓reduceIte] at hOk4
    have ⟨_, hOk4⟩ := ex_ite_prop_bind_err_dag hOk4
    obtain ⟨wBase, _, hOk5⟩ := except_bind_ok_dag hOk4
    have ⟨hBaseModB, hOk6⟩ := ex_ite_bind_err_dag hOk5
    have hBaseMod : wBase.toNat % 64 = 0 := by simpa [bne_iff_ne] using hBaseModB
    split at hOk6
    all_goals
      first | (have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk6) | (have ⟨_, hOk6⟩ := ex_ite_prop_bind_err_dag hOk6)
      cases hRow : ws.find? (·.byteAddr == regResRowStride) <;> simp only [hRow] at hOk6
      · have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk6
        have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk6
        have ⟨_, hOk6⟩ := ex_ite_prop_bind_err_dag hOk6
        cases hOk6; exact ⟨hBaseMod, fun _ _ => by simp, rfl, rfl, rfl⟩
      · have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk6
        have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk6
        have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk6
        have ⟨_, hOk6⟩ := ex_ite_prop_bind_err_dag hOk6
        cases hOk6; exact ⟨hBaseMod, fun _ _ => by simp, rfl, rfl, rfl⟩
  | false =>
    simp only [hModeL2, Bool.false_eq_true, ↓reduceIte] at hOk4
    cases hModeDma : (mode == portModeDma) with
    | false => simp only [hModeDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk4; cases hOk4
    | true =>
      simp only [hModeDma, ↓reduceIte] at hOk4
      obtain ⟨_, _, hOk5⟩ := except_bind_ok_dag hOk4
      have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk5
      cases hLo : ws.find? (·.byteAddr == regResBaseLo) with
      | none => simp only [hLo] at hOk6; cases hOk6
      | some wLo =>
        simp only [hLo] at hOk6
        cases hHi : ws.find? (·.byteAddr == regResBaseHi) with
        | none => simp only [hHi] at hOk6; cases hOk6
        | some wHi =>
          simp only [hHi] at hOk6
          cases hSl : wLo.barSlot with
          | none => simp only [hSl] at hOk6; cases hOk6
          | some slot =>
            simp only [hSl] at hOk6
            have ⟨_, hOk7⟩ := ex_ite_bind_err_dag hOk6
            have ⟨hBaseModB, hOk8⟩ := ex_ite_bind_err_dag hOk7
            have hBaseMod : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 = 0 := by
              simpa [bne_iff_ne] using hBaseModB
            have hFinish : ∀ (outPlaneSt outNSt : Nat),
                alignUp (2 * n) 64 ≤ outPlaneSt → outPlaneSt % 64 = 0 →
                m * outPlaneSt ≤ outNSt → outNSt % 64 = 0 →
                ((do
                  let outExt := (b - 1) * outNSt + (m - 1) * outPlaneSt + alignUp (2 * n) 64
                  match ← resolveBarTarget info slot with
                  | .surface s =>
                    if s.direction != SurfaceDirection.output then
                      unsupported "neMatmul result port bound to a non-output surface"
                    if s.height.toNat != 1 || s.width.toNat != n then
                      .error s!"neMatmul result port: surface '{s.shortName}' dims incompatible with (H=1, W={n})"
                    if ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + outExt > min s.span.toNat s.sect.size.toNat then
                      .error s!"neMatmul result port: out of bounds [{((wHi.value.toNat <<< 32) ||| wLo.value.toNat)}, {((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + outExt}) exceeds surface '{s.shortName}'"
                    pure { target := .outputSurf s.sect.addr s.span.toNat, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := outNSt, mStride := outPlaneSt, isL2 := false }
                  | .scratch sc =>
                    if slot != barSlotScratch then
                      .error s!"neMatmul result port: scratch BAR slot {slot} != {barSlotScratch}"
                    if ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + outExt > sc.size.toNat then
                      .error s!"neMatmul result port: out of bounds [{((wHi.value.toNat <<< 32) ||| wLo.value.toNat)}, {((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + outExt}) exceeds scratch size {sc.size}"
                    pure { target := .scratch sc.size.toNat, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := outNSt, mStride := outPlaneSt, isL2 := false }
                  | .kernel _ => unsupported "neMatmul result port bound to the kernel section"
                  | .configZero => .error s!"neMatmul result port: BAR slot {slot} has zero base") : Except String NeMatmulDstPort) = .ok dst →
                NeMatmulDstPortValid dst b m n := by
              intro outPlaneSt outNSt hp1 hp2 hn1 hn2 hOk10
              obtain ⟨bt, _, hOk12⟩ := except_bind_ok_dag hOk10
              cases bt with
              | surface s =>
                simp only [unsupported] at hOk12
                have ⟨_, hOk13⟩ := ex_ite_bind_err_dag hOk12
                have ⟨_, hOk14⟩ := ex_ite_bind_err_dag hOk13
                have ⟨_, hOk15⟩ := ex_ite_prop_bind_err_dag hOk14
                cases hOk15
                exact ⟨hBaseMod, fun _ _ => by simp, by simp, hp1, hp2, hn1, hn2⟩
              | scratch sc =>
                have ⟨_, hOk13⟩ := ex_ite_bind_err_dag hOk12
                have ⟨_, hOk14⟩ := ex_ite_prop_bind_err_dag hOk13
                cases hOk14
                exact ⟨hBaseMod, fun _ _ => by simp, by simp, hp1, hp2, hn1, hn2⟩
              | kernel _ => simp only [unsupported] at hOk12; cases hOk12
              | configZero => cases hOk12
            cases hDr : ws.find? (·.byteAddr == regResDmaRowStride) <;> simp only [hDr] at hOk8
            all_goals
              (try have ⟨_, hOk8⟩ := ex_ite_bind_err_dag hOk8)
              cases hwp : ws.find? (·.byteAddr == regResDmaPlaneStride) with
              | some wp =>
                simp only [hwp] at hOk8
                have ⟨hPlF, hOk9⟩ := ex_ite_bool_val_k hOk8
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq, Nat.not_lt] at hPlF
                cases hwn : ws.find? (·.byteAddr == regResDmaNStride) with
                | some wn =>
                  simp only [hwn] at hOk9
                  have ⟨hNF, hOk10⟩ := ex_ite_bool_val_k hOk9
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq, Nat.not_lt] at hNF
                  have hRow64 : alignUp (2 * n) 64 % 64 = 0 := alignUp64_dvd _
                  have h64 : wn.value.toNat % 64 = 0 := by
                    have hdm := Nat.div_add_mod wn.value.toNat (alignUp (2 * n) 64)
                    rw [hNF.2, Nat.add_zero] at hdm; rw [← hdm, Nat.mul_mod, hRow64]; simp
                  exact hFinish wp.value.toNat wn.value.toNat hPlF.1 hPlF.2 hNF.1 h64 hOk10
                | none =>
                  simp only [hwn] at hOk9
                  have ⟨_, hOk10⟩ := ex_ite_prop_val_k hOk9
                  exact hFinish wp.value.toNat (m * wp.value.toNat) hPlF.1 hPlF.2 (Nat.le_refl _)
                    (by rw [Nat.mul_mod, hPlF.2]; simp) hOk10
              | none =>
                simp only [hwp] at hOk8
                have ⟨_, hOk9⟩ := ex_ite_prop_val_k hOk8
                cases hwn : ws.find? (·.byteAddr == regResDmaNStride) with
                | some wn =>
                  simp only [hwn] at hOk9
                  have ⟨hNF, hOk10⟩ := ex_ite_bool_val_k hOk9
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq, Nat.not_lt] at hNF
                  have hRow64 : alignUp (2 * n) 64 % 64 = 0 := alignUp64_dvd _
                  have h64 : wn.value.toNat % 64 = 0 := by
                    have hdm := Nat.div_add_mod wn.value.toNat (alignUp (2 * n) 64)
                    rw [hNF.2, Nat.add_zero] at hdm; rw [← hdm, Nat.mul_mod, hRow64]; simp
                  exact hFinish (alignUp (2 * n) 64) wn.value.toNat (Nat.le_refl _) (alignUp64_dvd _) hNF.1 h64 hOk10
                | none =>
                  simp only [hwn] at hOk9
                  have ⟨_, hOk10⟩ := ex_ite_prop_val_k hOk9
                  exact hFinish (alignUp (2 * n) 64) (m * alignUp (2 * n) 64) (Nat.le_refl _) (alignUp64_dvd _)
                    (Nat.le_refl _) (by rw [Nat.mul_mod, alignUp64_dvd]; simp) hOk10

private theorem decodeNeMatmulDstStage_none_of_l2 {target : Target} {ws : Array DecodedWrite}
    {dst : NeMatmulDstPort} {m n : Nat} {ctrl : NeMatmulCtrl} {r? : Option L2Range}
    (hOk : decodeNeMatmulDstStage target ws dst m n ctrl = .ok r?)
    (hL2 : dst.target = .l2) : r? = none := by
  unfold decodeNeMatmulDstStage at hOk; rw [hL2] at hOk; cases hOk; rfl

private theorem neMatmulDstPort_even_and_bounds {dst : NeMatmulDstPort} {b m n bi mi ni : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hbi : bi < b) (hmi : mi < m) (hni : ni < n) :
    dst.offset bi mi ni % 2 = 0 ∧
    (dst.base + dst.extent b m n) % 2 = 0 ∧
    dst.offset bi mi ni + 1 < dst.base + dst.extent b m n ∧
    dst.coordOf b m n (dst.offset bi mi ni) = some (bi, mi, ni) := by
  rcases hV with ⟨hBase64, _, hMode⟩
  have hStrides : dst.mStride % 2 = 0 ∧ dst.nStride % 2 = 0 ∧
      2 * n ≤ dst.mStride ∧ m * dst.mStride ≤ dst.nStride ∧
      dst.extent b m n % 2 = 0 ∧
      bi * dst.nStride + mi * dst.mStride + 2 * ni + 1 < dst.extent b m n := by
    cases hL2 : dst.isL2 with
    | true =>
      simp only [hL2, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmSt, hnSt⟩
      have hGe8 := alignUp8_ge_dag n
      have hExtGe := alignUp64_ge (b * (m * (2 * alignUp n 8)))
      have hExt64 := alignUp64_dvd (b * (m * (2 * alignUp n 8)))
      have hmPos : 0 < dst.mStride := by omega
      have h1 : mi * dst.mStride + 2 * ni + 1 < (mi + 1) * dst.mStride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (mi + 1) * dst.mStride ≤ m * dst.mStride := Nat.mul_le_mul_right _ hmi
      have h3 : bi * (m * dst.mStride) + (mi * dst.mStride + 2 * ni + 1) < (bi + 1) * (m * dst.mStride) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h4 : (bi + 1) * (m * dst.mStride) ≤ b * (m * dst.mStride) := Nat.mul_le_mul_right _ hbi
      have hm2 : dst.mStride % 2 = 0 := by omega
      refine ⟨hm2, by rw [hnSt, Nat.mul_mod, hm2]; simp, by omega, by omega,
        by unfold NeMatmulDstPort.extent; simp [hL2]; omega, ?_⟩
      unfold NeMatmulDstPort.extent; simp only [hL2, ↓reduceIte]
      rw [hnSt]; rw [hmSt] at h3 h4 ⊢; omega
    | false =>
      simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmGe, hm64, hnGe, hn64⟩
      have hRowGe := alignUp64_ge (2 * n)
      have hRow64 := alignUp64_dvd (2 * n)
      have h1 : bi * dst.nStride ≤ (b - 1) * dst.nStride := Nat.mul_le_mul_right _ (by omega)
      have h2 : mi * dst.mStride ≤ (m - 1) * dst.mStride := Nat.mul_le_mul_right _ (by omega)
      refine ⟨by omega, by omega, by omega, hnGe, ?_, ?_⟩
      · unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
        have hn2 : dst.nStride % 2 = 0 := by omega
        have hm2 : dst.mStride % 2 = 0 := by omega
        have ha : ((b - 1) * dst.nStride) % 2 = 0 := by rw [Nat.mul_mod, hn2]; simp
        have hb : ((m - 1) * dst.mStride) % 2 = 0 := by rw [Nat.mul_mod, hm2]; simp
        omega
      · unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]; omega
  rcases hStrides with ⟨hm2, hn2, hmGe, hnGe, hExt2, hOffLt⟩
  have hOffEv : dst.offset bi mi ni % 2 = 0 := by
    unfold NeMatmulDstPort.offset
    have ha : (bi * dst.nStride) % 2 = 0 := by rw [Nat.mul_mod, hn2]; simp
    have hb : (mi * dst.mStride) % 2 = 0 := by rw [Nat.mul_mod, hm2]; simp
    omega
  refine ⟨hOffEv, by omega, by unfold NeMatmulDstPort.offset; omega, ?_⟩
  unfold NeMatmulDstPort.coordOf NeMatmulDstPort.offset
  have hNotLt : ¬(dst.base + bi * dst.nStride + mi * dst.mStride + 2 * ni < dst.base) := by omega
  simp only [hNotLt, ↓reduceIte]
  have hSub : dst.base + bi * dst.nStride + mi * dst.mStride + 2 * ni - dst.base =
      (mi * dst.mStride + 2 * ni) + bi * dst.nStride := by omega
  rw [hSub]
  have hmPos : 0 < dst.mStride := by omega
  have hRem1Lt : mi * dst.mStride + 2 * ni < dst.nStride := by
    have h1 : mi * dst.mStride + 2 * ni < (mi + 1) * dst.mStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (mi + 1) * dst.mStride ≤ m * dst.mStride := Nat.mul_le_mul_right _ hmi
    omega
  have hnPos : 0 < dst.nStride := Nat.lt_of_le_of_lt (Nat.zero_le _) hRem1Lt
  have hDivN : ((mi * dst.mStride + 2 * ni) + bi * dst.nStride) / dst.nStride = bi := by
    rw [Nat.add_mul_div_right _ _ hnPos, Nat.div_eq_of_lt hRem1Lt, Nat.zero_add]
  have hModN : ((mi * dst.mStride + 2 * ni) + bi * dst.nStride) % dst.nStride = mi * dst.mStride + 2 * ni := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRem1Lt]
  have h2niLt : 2 * ni < dst.mStride := by omega
  have hDivM : (mi * dst.mStride + 2 * ni) / dst.mStride = mi := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmPos, Nat.div_eq_of_lt h2niLt, Nat.zero_add]
  have hModM : (mi * dst.mStride + 2 * ni) % dst.mStride = 2 * ni := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2niLt]
  simp only [hDivN, hModN, hDivM, hModM, hbi, hmi, hni, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
    and_self, ↓reduceIte]

private theorem neMatmulDstPort_disjoint_outside {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hDisj : byteOff < dst.base ∨ dst.base + dst.extent b m n ≤ byteOff) :
    dst.coordOf b m n byteOff = none ∧ dst.inWrittenRow b m n byteOff = false := by
  by_cases hlt : byteOff < dst.base
  · simp [NeMatmulDstPort.coordOf, NeMatmulDstPort.inWrittenRow, hlt]
  · have hge : dst.base + dst.extent b m n ≤ byteOff := hDisj.resolve_left hlt
    rcases hV with ⟨_, _, hMode⟩
    cases hL2 : dst.isL2 with
    | true =>
      simp only [hL2, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmSt, hnSt⟩
      have hGe8 := alignUp8_ge_dag n
      have hExtGe := alignUp64_ge (b * (m * (2 * alignUp n 8)))
      have hInRowF : dst.inWrittenRow b m n byteOff = false := by
        unfold NeMatmulDstPort.inWrittenRow
        simp only [hlt, hL2, ↓reduceIte, decide_eq_false_iff_not]; omega
      refine ⟨?_, hInRowF⟩
      unfold NeMatmulDstPort.coordOf
      simp only [hlt, ↓reduceIte]
      split
      · rename_i hc
        rcases hc with ⟨hbi, hmi, _, hni⟩
        have hj := Nat.div_add_mod (byteOff - dst.base) dst.nStride
        have hrem := Nat.div_add_mod ((byteOff - dst.base) % dst.nStride) dst.mStride
        rw [Nat.mul_comm dst.nStride] at hj
        rw [Nat.mul_comm dst.mStride] at hrem
        have hxb : (byteOff - dst.base) % dst.nStride % dst.mStride < dst.mStride := by omega
        have h1 : (byteOff - dst.base) % dst.nStride / dst.mStride * dst.mStride +
            (byteOff - dst.base) % dst.nStride % dst.mStride < m * dst.mStride := by
          have ha : ((byteOff - dst.base) % dst.nStride / dst.mStride + 1) * dst.mStride ≤ m * dst.mStride :=
            Nat.mul_le_mul_right _ hmi
          rw [Nat.add_mul, Nat.one_mul] at ha; omega
        have h2 : (byteOff - dst.base) / dst.nStride * dst.nStride + (byteOff - dst.base) % dst.nStride <
            b * dst.nStride := by
          have hb : ((byteOff - dst.base) / dst.nStride + 1) * dst.nStride ≤ b * dst.nStride :=
            Nat.mul_le_mul_right _ hbi
          rw [Nat.add_mul, Nat.one_mul] at hb; omega
        unfold NeMatmulDstPort.extent at hge; simp only [hL2, ↓reduceIte] at hge
        have h3 : (byteOff - dst.base) / dst.nStride * dst.nStride + (byteOff - dst.base) % dst.nStride <
            b * (m * (2 * alignUp n 8)) :=
          calc (byteOff - dst.base) / dst.nStride * dst.nStride + (byteOff - dst.base) % dst.nStride
              < b * dst.nStride := h2
            _ = b * (m * (2 * alignUp n 8)) := by rw [hnSt, hmSt]
        omega
      · rfl
    | false =>
      simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmGe, _, hnGe, _⟩
      have hRowGe := alignUp64_ge (2 * n)
      have hNo : ¬((byteOff - dst.base) / dst.nStride < b ∧
          (byteOff - dst.base) % dst.nStride / dst.mStride < m ∧
          (byteOff - dst.base) % dst.nStride % dst.mStride < alignUp (2 * n) 64) := by
        rintro ⟨hbi, hmi, hxb⟩
        have hj := Nat.div_add_mod (byteOff - dst.base) dst.nStride
        have hrem := Nat.div_add_mod ((byteOff - dst.base) % dst.nStride) dst.mStride
        rw [Nat.mul_comm dst.nStride] at hj
        rw [Nat.mul_comm dst.mStride] at hrem
        have h1 : (byteOff - dst.base) / dst.nStride * dst.nStride ≤ (b - 1) * dst.nStride :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (byteOff - dst.base) % dst.nStride / dst.mStride * dst.mStride ≤ (m - 1) * dst.mStride :=
          Nat.mul_le_mul_right _ (by omega)
        unfold NeMatmulDstPort.extent at hge; simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hge
        omega
      constructor
      · unfold NeMatmulDstPort.coordOf
        simp only [hlt, ↓reduceIte]
        split
        · rename_i hc
          rcases hc with ⟨hbi, hmi, _, hni⟩
          exact absurd ⟨hbi, hmi, by omega⟩ hNo
        · rfl
      · unfold NeMatmulDstPort.inWrittenRow
        simp only [hlt, hL2, Bool.false_eq_true, ↓reduceIte]
        cases hB : (decide ((byteOff - dst.base) / dst.nStride < b) &&
            decide ((byteOff - dst.base) % dst.nStride / dst.mStride < m) &&
            decide ((byteOff - dst.base) % dst.nStride % dst.mStride < alignUp (2 * n) 64)) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
          exact absurd ⟨hB.1.1, hB.1.2, hB.2⟩ hNo

private theorem read_writeNeMatmulDstRegion_same (buf : Surface UInt16) {dst : NeMatmulDstPort}
    {b m n bi mi ni : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hbi : bi < b) (hmi : mi < m) (hni : ni < n)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (dst.offset bi mi ni / 2) none =
      val bi mi ni := by
  have ⟨hEv, hExtEv, hLt, hCo⟩ := neMatmulDstPort_even_and_bounds hV hbi hmi hni
  have hIdxLt : dst.offset bi mi ni / 2 < max buf.size ((dst.base + dst.extent b m n) / 2) := by omega
  have hMul : 2 * (dst.offset bi mi ni / 2) = dst.offset bi mi ni := by omega
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeNeMatmulDstRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some,
    hMul, hCo]

private theorem read_writeNeMatmulDstRegion_outside_cell (buf : Surface UInt16)
    {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hbEv : byteOff % 2 = 0)
    (hCo : dst.coordOf b m n byteOff = none)
    (hRow : dst.inWrittenRow b m n byteOff = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (byteOff / 2) none =
      buf.getD (byteOff / 2) none := by
  have hMul : 2 * (byteOff / 2) = byteOff := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : byteOff / 2 < max buf.size ((dst.base + dst.extent b m n) / 2)
  · simp only [writeNeMatmulDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      hMul, hCo, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeNeMatmulDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem read_writeNeMatmulDstRegion_disjoint (buf : Surface UInt16)
    {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hbEv : byteOff % 2 = 0)
    (hDisj : byteOff < dst.base ∨ dst.base + dst.extent b m n ≤ byteOff)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (byteOff / 2) none =
      buf.getD (byteOff / 2) none := by
  have ⟨hCo, hRow⟩ := neMatmulDstPort_disjoint_outside hV hDisj
  exact read_writeNeMatmulDstRegion_outside_cell buf hbEv hCo hRow val

/-- Key inter-slice preservation lemma: a DMA matmul slice writing rows `[m0, m0 + m)` of every
    head into `parentBase` preserves any earlier row `row' < m0` of ANY head `bi' < heads`,
    even when `heads ≥ 2` and `byteOff` falls inside `[dst.base, dst.base + dst.extent)`. -/
private theorem neMatmulDstPort_disjoint_earlier_row {dst : NeMatmulDstPort}
    {heads m n m0 totalM parentBase bi' row' col' : Nat}
    (hV : NeMatmulDstPortValid dst heads m n)
    (hDma : dst.isL2 = false)
    (hBase : dst.base = parentBase + m0 * alignUp (2 * n) 64)
    (hMSt : m = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hNSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64)
    (hmPos : 0 < m) (hBound : m0 + m ≤ totalM)
    (hbi' : bi' < heads) (hrow' : row' < m0) (hcol' : col' < n) :
    let rowBN := alignUp (2 * n) 64
    let byteOff := parentBase + (bi' * totalM + row') * rowBN + 2 * col'
    dst.coordOf heads m n byteOff = none ∧ dst.inWrittenRow heads m n byteOff = false := by
  intro rowBN byteOff
  have hRowGe : 2 * n ≤ rowBN := alignUp64_ge _
  have hRowPos : 0 < rowBN := by omega
  rcases hV with ⟨_, _, hMode⟩
  simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hMode
  rcases hMode with ⟨_, hmGe, _, _, _⟩
  by_cases hbi0 : bi' = 0
  · -- Head 0: `byteOff < dst.base`
    have hlt : byteOff < dst.base := by
      dsimp only [byteOff, rowBN]
      rw [hbi0, Nat.zero_mul, Nat.zero_add, hBase]
      have h1 : (row' + 1) * alignUp (2 * n) 64 ≤ m0 * alignUp (2 * n) 64 := Nat.mul_le_mul_right _ hrow'
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simp [NeMatmulDstPort.coordOf, NeMatmulDstPort.inWrittenRow, hlt]
  · -- Head `bi' ≥ 1`: so `heads > 1`, hence `dst.nStride = totalM * rowBN`
    have hNStEq : dst.nStride = totalM * rowBN := hNSt.resolve_left (by omega)
    have hGeBase : dst.base ≤ byteOff := by
      dsimp only [byteOff, rowBN]
      rw [hBase]
      have h1 : m0 ≤ totalM := by omega
      have h2 : totalM ≤ bi' * totalM := Nat.le_mul_of_pos_left totalM (by omega)
      have h3 : m0 * alignUp (2 * n) 64 ≤ (bi' * totalM + row') * alignUp (2 * n) 64 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hNotLt : ¬(byteOff < dst.base) := by omega
    have hjEq : byteOff - dst.base =
        ((totalM - m0 + row') * rowBN + 2 * col') + (bi' - 1) * (totalM * rowBN) := by
      have h1 : bi' * totalM = (bi' - 1) * totalM + totalM := by
        have hbiEq : bi' = (bi' - 1) + 1 := by omega
        calc bi' * totalM = ((bi' - 1) + 1) * totalM := by rw [← hbiEq]
          _ = (bi' - 1) * totalM + totalM := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (bi' * totalM + row') * rowBN =
          m0 * rowBN + ((totalM - m0 + row') * rowBN + (bi' - 1) * (totalM * rowBN)) := by
        rw [← Nat.mul_assoc (bi' - 1), ← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      dsimp only [byteOff]; rw [h2, hBase]; dsimp only [rowBN]; omega
    have hRem1Lt : (totalM - m0 + row') * rowBN + 2 * col' < totalM * rowBN := by
      have h1 : (totalM - m0 + row' + 1) * rowBN ≤ totalM * rowBN :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hNPos : 0 < totalM * rowBN := Nat.lt_of_le_of_lt (Nat.zero_le _) hRem1Lt
    have hModN : (byteOff - dst.base) % dst.nStride = (totalM - m0 + row') * rowBN + 2 * col' := by
      rw [hNStEq, hjEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRem1Lt]
    have hNo : ¬((byteOff - dst.base) % dst.nStride / dst.mStride < m ∧
        (byteOff - dst.base) % dst.nStride % dst.mStride < rowBN) := by
      rw [hModN]
      rcases hMSt with rfl | hMEq
      · -- `m = 1`: `rem1 / dst.mStride < 1` forces `rem1 < dst.mStride`, so `rem1 % dst.mStride = rem1 ≥ rowBN`!
        rintro ⟨hdiv, hmod⟩
        have hdiv0 : ((totalM - m0 + row') * rowBN + 2 * col') / dst.mStride = 0 := Nat.lt_one_iff.mp hdiv
        have hmPos : 0 < dst.mStride := Nat.lt_of_lt_of_le hRowPos hmGe
        have hltM : (totalM - m0 + row') * rowBN + 2 * col' < dst.mStride := by
          have hdm := Nat.div_add_mod ((totalM - m0 + row') * rowBN + 2 * col') dst.mStride
          have hml := Nat.mod_lt ((totalM - m0 + row') * rowBN + 2 * col') hmPos
          rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm; omega
        rw [Nat.mod_eq_of_lt hltM] at hmod
        have hGeRow : rowBN ≤ (totalM - m0 + row') * rowBN :=
          Nat.le_mul_of_pos_left rowBN (by omega)
        omega
      · -- `dst.mStride = rowBN`: `rem1 / rowBN = totalM - m0 + row' ≥ m`!
        rintro ⟨hdiv, _⟩
        rw [hMEq, Nat.add_comm, Nat.add_mul_div_right _ _ hRowPos,
          Nat.div_eq_of_lt (by omega : 2 * col' < rowBN), Nat.zero_add] at hdiv
        omega
    constructor
    · unfold NeMatmulDstPort.coordOf
      simp only [hNotLt, ↓reduceIte]
      split
      · rename_i hc
        rcases hc with ⟨_, hmi, _, hni⟩
        exact absurd ⟨hmi, by omega⟩ hNo
      · rfl
    · unfold NeMatmulDstPort.inWrittenRow
      simp only [hNotLt, hDma, Bool.false_eq_true, ↓reduceIte]
      cases hB : (decide ((byteOff - dst.base) / dst.nStride < heads) &&
          decide ((byteOff - dst.base) % dst.nStride / dst.mStride < m) &&
          decide ((byteOff - dst.base) % dst.nStride % dst.mStride < alignUp (2 * n) 64)) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
        exact absurd ⟨hB.1.2, hB.2⟩ hNo

-- ============================================================================
-- 3. `validateDagNeMatmulRaw_sound`
-- ============================================================================

theorem validateDagNeMatmulRaw_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite}
    {heads m k n m0 totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {dst : NeMatmulDstPort} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧ m0 + m ≤ totalM)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hVal : validateDagNeMatmulRaw info out0 totalTasks taskId ws heads m k n m0 totalM scaleBits
      aReg bReg = .ok (dst, stages)) :
    let cellVal (bi mi ni : Nat) : UInt16 :=
      if h : bi < heads ∧ mi < m ∧ ni < n then
        have hACh : bi * totalM + (m0 + mi) < heads * totalM :=
          calc bi * totalM + (m0 + mi) < bi * totalM + totalM := Nat.add_lt_add_left (by omega) _
            _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + (m0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then
            have hBCh : bi * k + ki < heads * k :=
              calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k h.1
            tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩
          else 0x0000)
      else 0x0000
    NeMatmulDstPortValid dst heads m n ∧
    (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true ∧
    (dst.target = .l2 → ∀ r ∈ stages,
      r.disjoint { lo := dst.base, hi := dst.base + dst.extent heads m n } = true) ∧
    ∃ stRaw,
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) = .ok stRaw ∧
      Machine.stepNeMatmul info totalTasks taskId ws st =
        .ok { stRaw with l2 := poisonRanges stRaw.l2 stages } := by
  intro cellVal
  rcases hPos with ⟨hHPos, hMPos, hKPos, hNPos, hM0B⟩
  unfold validateDagNeMatmulRaw at hVal
  obtain ⟨_, hKnown, hVal1⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨_, hReloc, hVal2⟩ := except_bind_ok_dag hVal1; have hReloc := requireNone_ok_dag hReloc
  obtain ⟨⟨db, dm, dk, dn⟩, hDims, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hDimsEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨hdb, hdm⟩, hdk⟩, hdn⟩
  subst db dm dk dn
  obtain ⟨ctrl, hCtrl, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hScEq, hVal6⟩ := except_bind_ok_dag hVal5
  have hScEq : ctrl.scaleBits = scaleBits := beq_iff_eq.mp (guardOk_ok_dag hScEq)
  obtain ⟨_, hSrc2, hVal7⟩ := except_bind_ok_dag hVal6
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨kern, hDecKern, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨src, hDecSrc, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨dst', hDecDst, hVal10⟩ := except_bind_ok_dag hVal9
  obtain ⟨_, _, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨_, hCanonA, hVal12⟩ := except_bind_ok_dag hVal11; have hCanonA := guardOk_ok_dag hCanonA
  obtain ⟨_, hKernMatch, hVal13⟩ := except_bind_ok_dag hVal12
  have hKernMatch := guardOk_ok_dag hKernMatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hKernMatch
  have hKernTgt : kern.target = aReg.target := memTarget_eq_of_beq (by simpa using hKernMatch.1.1.1)
  have hKernBase : kern.base = aReg.port.base + m0 * surfRow { c := heads * totalM, h := 1, w := k } :=
    hKernMatch.1.1.2
  have hKernChunk : kern.chunkSize = surfRow { c := heads * totalM, h := 1, w := k } := hKernMatch.1.2
  have hKernBatch : heads = 1 ∨ kern.batchStride = totalM * surfRow { c := heads * totalM, h := 1, w := k } :=
    hKernMatch.2
  -- Extract source B match (L2 or DMA) + trailing checks
  have hSrcBAndTail :
      (∃ srcBuf, st.readBuf src.target = .ok srcBuf ∧
        ∀ (bi : Fin heads) (ki : Fin k) (ni : Fin n),
          srcBuf.getD (src.offset bi.val ki.val ni.val / 2) none =
            some (tb ⟨bi.val * k + ki.val, by
              calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
                _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni)) ∧
      (match dst'.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true ∧
      checkNeMatmulDisjoint kern src dst' heads m k n = .ok () ∧
      ∃ srcStage? dstStage?,
        decodeNeMatmulSrcStage ws src k n ctrl.stripW = .ok srcStage? ∧
        decodeNeMatmulDstStage info.target ws dst' m n ctrl = .ok dstStage? ∧
        checkIntraTaskL2 (neMatmulL2Accesses src dst' heads m k n srcStage? dstStage?) = .ok () ∧
        dst' = dst ∧ stages = srcStage?.toList ++ dstStage?.toList := by
    have hExtractTail : ∀ {hT : (do
          guardOk (match dst'.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
            s!"DAG validator (task {taskId}): neMatmul result port targets unknown output surface"
          checkNeMatmulDisjoint kern src dst' heads m k n
          let srcStage? ← decodeNeMatmulSrcStage ws src k n ctrl.stripW
          let dstStage? ← decodeNeMatmulDstStage info.target ws dst' m n ctrl
          checkIntraTaskL2 (neMatmulL2Accesses src dst' heads m k n srcStage? dstStage?)
          pure (dst', srcStage?.toList ++ dstStage?.toList)) = .ok (dst, stages)},
        (match dst'.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true ∧
        checkNeMatmulDisjoint kern src dst' heads m k n = .ok () ∧
        ∃ srcStage? dstStage?,
          decodeNeMatmulSrcStage ws src k n ctrl.stripW = .ok srcStage? ∧
          decodeNeMatmulDstStage info.target ws dst' m n ctrl = .ok dstStage? ∧
          checkIntraTaskL2 (neMatmulL2Accesses src dst' heads m k n srcStage? dstStage?) = .ok () ∧
          dst' = dst ∧ stages = srcStage?.toList ++ dstStage?.toList := by
      intro hT
      obtain ⟨_, hOM, hT⟩ := except_bind_ok_dag hT; have hOM := guardOk_ok_dag hOM
      obtain ⟨_, hDisj, hT⟩ := except_bind_ok_dag hT
      obtain ⟨ss, hSS, hT⟩ := except_bind_ok_dag hT
      obtain ⟨ds, hDS, hT⟩ := except_bind_ok_dag hT
      obtain ⟨_, hL2, hPure⟩ := except_bind_ok_dag hT
      cases hPure
      exact ⟨hOM, hDisj, ss, ds, hSS, hDS, hL2, rfl, rfl⟩
    cases hSrcL2 : src.isL2 with
    | true =>
      simp only [hSrcL2, ↓reduceIte] at hVal13
      obtain ⟨_, hL2Match, hTail⟩ := except_bind_ok_dag hVal13
      have hL2Match := guardOk_ok_dag hL2Match
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hL2Match
      have hbTgt : bReg.target = .l2 := memTarget_eq_of_beq (by simpa using hL2Match.1.1.1)
      have hbLay : bReg.port.layout = .hcw := memLayout_eq_of_beq (by simpa using hL2Match.1.1.2)
      have hbBase : src.base = bReg.port.base := hL2Match.1.2
      have hbChSt : heads * k = 1 ∨ bReg.port.chanStride = src.kStride := hL2Match.2
      have hSrcL2Props : src.target = .l2 ∧ src.nStride = k * src.kStride := by
        unfold decodeNeMatmulSrcPort at hDecSrc
        obtain ⟨_, _, hD1⟩ := except_bind_ok_dag hDecSrc
        obtain ⟨mode, _, hD2⟩ := except_bind_ok_dag hD1
        obtain ⟨_, _, hD3⟩ := except_bind_ok_dag hD2
        have ⟨_, hD4⟩ := ex_ite_bind_err_dag hD3
        cases hM : (mode == portModeL2) with
        | true =>
          simp only [hM, ↓reduceIte] at hD4
          have ⟨_, hD4⟩ := ex_ite_prop_bind_err_dag hD4
          obtain ⟨_, _, hD5⟩ := except_bind_ok_dag hD4
          have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD5
          split at hD6
          all_goals
            first | (have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD6) | (have ⟨_, hD6⟩ := ex_ite_prop_bind_err_dag hD6)
            cases hRow : ws.find? (·.byteAddr == regSrc1RowStride) <;> simp only [hRow] at hD6
            · have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD6
              have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD6
              have ⟨_, hD6⟩ := ex_ite_prop_bind_err_dag hD6
              cases hD6; exact ⟨rfl, rfl⟩
            · have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD6
              have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD6
              have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD6
              have ⟨_, hD6⟩ := ex_ite_prop_bind_err_dag hD6
              cases hD6; exact ⟨rfl, rfl⟩
        | false =>
          simp only [hM, Bool.false_eq_true, ↓reduceIte] at hD4
          cases hD : (mode == portModeDma) with
          | false => simp only [hD, Bool.false_eq_true, ↓reduceIte, unsupported] at hD4; cases hD4
          | true =>
            simp only [hD, ↓reduceIte] at hD4
            obtain ⟨_, _, hD5⟩ := except_bind_ok_dag hD4
            have ⟨_, hD6⟩ := ex_ite_bind_err_dag hD5
            cases hLo : ws.find? (·.byteAddr == regSrc1BaseLo) with
            | none => simp only [hLo] at hD6; cases hD6
            | some wLo =>
              simp only [hLo] at hD6
              cases hHi : ws.find? (·.byteAddr == regSrc1BaseHi) with
              | none => simp only [hHi] at hD6; cases hD6
              | some wHi =>
                simp only [hHi] at hD6
                cases hBar : wLo.barSlot with
                | none => simp only [hBar] at hD6; cases hD6
                | some slot =>
                  simp only [hBar] at hD6
                  have ⟨_, hD7⟩ := ex_ite_bind_err_dag hD6
                  have ⟨_, hD8⟩ := ex_ite_bind_err_dag hD7
                  have hFinSrc : ∀ (inPlaneSt inNSt : Nat),
                      ((do
                        let inExt := (heads - 1) * inNSt + (k - 1) * inPlaneSt + alignUp (2 * n) 64
                        match ← resolveBarTarget info slot with
                        | .surface s =>
                          if s.direction != SurfaceDirection.input then
                            unsupported "neMatmul source port bound to a non-input surface"
                          if s.height.toNat != 1 || s.width.toNat != n then
                            .error s!"neMatmul source port: surface '{s.shortName}' dims incompatible with (H=1, W={n})"
                          if ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + inExt > min s.span.toNat s.sect.size.toNat then
                            .error s!"neMatmul source port: out of bounds [{((wHi.value.toNat <<< 32) ||| wLo.value.toNat)}, {((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + inExt}) exceeds surface '{s.shortName}'"
                          pure { target := .inputSurf s.sect.addr s.span.toNat, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := inNSt, kStride := inPlaneSt, isL2 := false }
                        | .scratch sc =>
                          if slot != barSlotScratch then
                            .error s!"neMatmul source port: scratch BAR slot {slot} != {barSlotScratch}"
                          if ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + inExt > sc.size.toNat then
                            .error s!"neMatmul source port: out of bounds [{((wHi.value.toNat <<< 32) ||| wLo.value.toNat)}, {((wHi.value.toNat <<< 32) ||| wLo.value.toNat) + inExt}) exceeds scratch size {sc.size}"
                          pure { target := .scratch sc.size.toNat, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := inNSt, kStride := inPlaneSt, isL2 := false }
                        | .kernel _ => unsupported "neMatmul source port bound to the kernel section"
                        | .configZero => .error s!"neMatmul source port: BAR slot {slot} has zero base") : Except String NeMatmulSrcPort) = .ok src →
                      src.target = .l2 ∧ src.nStride = k * src.kStride := by
                    intro inPlaneSt inNSt hD11
                    obtain ⟨bt, _, hD12⟩ := except_bind_ok_dag hD11
                    cases bt with
                    | surface _ =>
                      simp only [unsupported] at hD12
                      have ⟨_, hD13⟩ := ex_ite_bind_err_dag hD12
                      have ⟨_, hD14⟩ := ex_ite_bind_err_dag hD13
                      have ⟨_, hD15⟩ := ex_ite_prop_bind_err_dag hD14
                      cases hD15; simp at hSrcL2
                    | scratch _ =>
                      have ⟨_, hD13⟩ := ex_ite_bind_err_dag hD12
                      have ⟨_, hD14⟩ := ex_ite_prop_bind_err_dag hD13
                      cases hD14; simp at hSrcL2
                    | kernel _ => simp only [unsupported] at hD12; cases hD12
                    | configZero => cases hD12
                  cases hSr : ws.find? (·.byteAddr == regSrc1DmaRowStride) <;> simp only [hSr] at hD8
                  all_goals
                    (try have ⟨_, hD8⟩ := ex_ite_bind_err_dag hD8)
                    cases hwp : ws.find? (·.byteAddr == regSrc1DmaPlaneStride) with
                    | some wp =>
                      simp only [hwp] at hD8
                      have ⟨_, hD9⟩ := ex_ite_bool_val_k hD8
                      cases hwn : ws.find? (·.byteAddr == regSrc1DmaNStride) with
                      | some wn =>
                        simp only [hwn] at hD9
                        exact hFinSrc wp.value.toNat wn.value.toNat (ex_ite_bool_val_k hD9).2
                      | none =>
                        simp only [hwn] at hD9
                        exact hFinSrc wp.value.toNat (k * wp.value.toNat) (ex_ite_prop_val_k hD9).2
                    | none =>
                      simp only [hwp] at hD8
                      have ⟨_, hD9⟩ := ex_ite_prop_val_k hD8
                      cases hwn : ws.find? (·.byteAddr == regSrc1DmaNStride) with
                      | some wn =>
                        simp only [hwn] at hD9
                        exact hFinSrc (alignUp (2 * n) 64) wn.value.toNat (ex_ite_bool_val_k hD9).2
                      | none =>
                        simp only [hwn] at hD9
                        exact hFinSrc (alignUp (2 * n) 64) (k * alignUp (2 * n) 64) (ex_ite_prop_val_k hD9).2
      rcases hBM with ⟨bBuf, hReadB0, hElemB0⟩
      refine ⟨⟨bBuf, by rw [hSrcL2Props.1, ← hbTgt]; exact hReadB0, fun bi ki ni => ?_⟩,
        hExtractTail (hT := hTail)⟩
      have hOff : src.offset bi.val ki.val ni.val = bReg.port.offset (bi.val * k + ki.val) 0 ni.val := by
        unfold NeMatmulSrcPort.offset MemPort.offset
        rw [hbBase, hSrcL2Props.2]
        simp only [Nat.zero_mul, Nat.add_zero]
        have hChMul : (bi.val * k + ki.val) * bReg.port.chanStride = (bi.val * k + ki.val) * src.kStride := by
          rcases hbChSt with h1 | hEq
          · have hlt : bi.val * k + ki.val < heads * k :=
              calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
                _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt
            have hz : bi.val * k + ki.val = 0 := by omega
            simp [hz]
          · rw [hEq]
        rw [hChMul, Nat.add_mul, Nat.mul_assoc]; omega
      rw [hOff]
      exact hElemB0 ⟨bi.val * k + ki.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ni
    | false =>
      simp only [hSrcL2, Bool.false_eq_true, ↓reduceIte] at hVal13
      obtain ⟨_, _, hVal14⟩ := except_bind_ok_dag hVal13
      obtain ⟨_, hCanonB, hVal15⟩ := except_bind_ok_dag hVal14; have hCanonB := guardOk_ok_dag hCanonB
      obtain ⟨_, hSrcMatch, hTail⟩ := except_bind_ok_dag hVal15
      have hSrcMatch := guardOk_ok_dag hSrcMatch
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcMatch
      have hSrcTgt : src.target = bReg.target := memTarget_eq_of_beq (by simpa using hSrcMatch.1.1.1)
      have hSrcBase : src.base = bReg.port.base := hSrcMatch.1.1.2
      have hSrcK : k = 1 ∨ src.kStride = surfRow { c := heads * k, h := 1, w := n } := hSrcMatch.1.2
      have hSrcN : heads = 1 ∨ src.nStride = k * surfRow { c := heads * k, h := 1, w := n } := hSrcMatch.2
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonB) hBM with ⟨bBuf, hReadB0, hElemB0⟩
      refine ⟨⟨bBuf, by rw [hSrcTgt]; exact hReadB0, fun bi ki ni => ?_⟩,
        hExtractTail (hT := hTail)⟩
      have hOff : src.offset bi.val ki.val ni.val =
          ({ layout := .chw, base := bReg.port.base,
             chanStride := surfRow { c := heads * k, h := 1, w := n },
             rowStride := surfRow { c := heads * k, h := 1, w := n } } : MemPort).offset
            (bi.val * k + ki.val) 0 ni.val := by
        unfold NeMatmulSrcPort.offset MemPort.offset
        rw [hSrcBase]
        simp only [Nat.zero_mul, Nat.add_zero]
        have h1 : bi.val * src.nStride = bi.val * (k * surfRow { c := heads * k, h := 1, w := n }) := by
          rcases hSrcN with h1 | hEq
          · have : bi.val = 0 := by omega
            simp [this]
          · rw [hEq]
        have h2 : ki.val * src.kStride = ki.val * surfRow { c := heads * k, h := 1, w := n } := by
          rcases hSrcK with h1 | hEq
          · have : ki.val = 0 := by omega
            simp [this]
          · rw [hEq]
        rw [h1, h2, Nat.add_mul, Nat.mul_assoc]; omega
      rw [hOff]
      exact hElemB0 ⟨bi.val * k + ki.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ni
  rcases hSrcBAndTail with ⟨⟨bBuf, hReadB, hElemB⟩, hOutMatch, hDisj, srcStage?, dstStage?,
    hDecSrcSt, hDecDstSt, hL2Ok, hDstEq, hStEq⟩
  subst dst' stages
  have hDstV := decodeNeMatmulDstPort_valid hDecDst
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonA) hAM with ⟨aBuf, hReadA0, hElemA0⟩
  have hReadA : st.readBuf kern.target = .ok aBuf := by rw [hKernTgt]; exact hReadA0
  have hElemA : ∀ (bi : Fin heads) (mi : Fin m) (ki : Fin k),
      aBuf.getD (kern.offset bi.val mi.val ki.val / 2) none =
        some (ta ⟨bi.val * totalM + (m0 + mi.val), by
          calc bi.val * totalM + (m0 + mi.val) < bi.val * totalM + totalM := Nat.add_lt_add_left (by omega) _
            _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ki) := by
    intro bi mi ki
    have hOff : kern.offset bi.val mi.val ki.val =
        ({ layout := .chw, base := aReg.port.base,
           chanStride := surfRow { c := heads * totalM, h := 1, w := k },
           rowStride := surfRow { c := heads * totalM, h := 1, w := k } } : MemPort).offset
          (bi.val * totalM + (m0 + mi.val)) 0 ki.val := by
      unfold NeMatmulKernPort.offset MemPort.offset
      rw [hKernBase, hKernChunk]
      simp only [Nat.zero_mul, Nat.add_zero]
      have h1 : bi.val * kern.batchStride =
          bi.val * (totalM * surfRow { c := heads * totalM, h := 1, w := k }) := by
        rcases hKernBatch with h1 | hEq
        · have : bi.val = 0 := by omega
          simp [this]
        · rw [hEq]
      rw [h1, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
    rw [hOff]
    exact hElemA0 ⟨bi.val * totalM + (m0 + mi.val), _⟩ ⟨0, Nat.zero_lt_one⟩ ki
  have hAllA : allCoords heads m k (fun bi mi ki => (aBuf.getD (kern.offset bi mi ki / 2) none).isSome) = true :=
    allCoords_true_dag heads m k _ fun bi hbi mi hmi ki hki => by
      rw [hElemA ⟨bi, hbi⟩ ⟨mi, hmi⟩ ⟨ki, hki⟩]; rfl
  have hAllB : allCoords heads k n (fun bi ki ni => (bBuf.getD (src.offset bi ki ni / 2) none).isSome) = true :=
    allCoords_true_dag heads k n _ fun bi hbi ki hki ni hni => by
      rw [hElemB ⟨bi, hbi⟩ ⟨ki, hki⟩ ⟨ni, hni⟩]; rfl
  -- Prove `writeNeMatmulBuf` succeeds and matches `cellVal`
  have hWbEq :
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni =>
        some (evalNeMatmulCell k ctrl.scaleBits
          (fun ki => (aBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
          (fun ki => (bBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000))) =
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) := by
    have hRegEq : ∀ buf,
        writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n) (fun bi mi ni =>
          some (evalNeMatmulCell k ctrl.scaleBits
            (fun ki => (aBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
            (fun ki => (bBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000))) =
        writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n)
          (fun bi mi ni => some (cellVal bi mi ni)) := by
      intro buf; unfold writeNeMatmulDstRegion; congr 1; funext i
      cases hCo : dst.coordOf heads m n (2 * i.val) with
      | none => rfl
      | some triple =>
        rcases triple with ⟨bi, mi, ni⟩
        have hBounds : bi < heads ∧ mi < m ∧ ni < n := by
          unfold NeMatmulDstPort.coordOf at hCo
          split at hCo
          · cases hCo
          · dsimp only at hCo
            split at hCo
            · rename_i hc; cases hCo; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
            · cases hCo
        dsimp only [cellVal]
        rw [dite_eq_left_of_eq_true (eq_true hBounds), hScEq]
        congr 1
        exact evalNeMatmulCell_congr
          (fun ki hki => by
            rw [hElemA ⟨bi, hBounds.1⟩ ⟨mi, hBounds.2.1⟩ ⟨ki, hki⟩]
            simp [hki])
          (fun ki hki => by
            rw [hElemB ⟨bi, hBounds.1⟩ ⟨ki, hki⟩ ⟨ni, hBounds.2.2⟩]
            simp [hki])
    unfold ProgState.writeNeMatmulBuf
    cases dst.target with
    | inputSurf _ _ => rfl
    | outputSurf _ _ => simp only [hRegEq]
    | l2 => simp only [hRegEq]
    | scratch _ => simp only [hRegEq]
  have hWbOk : ∃ stRaw, st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) = .ok stRaw := by
    rcases hOuts with ⟨y0, hy0⟩
    cases ht : dst.target with
    | inputSurf a sp => exact absurd ht (hDstV.2.1 a sp)
    | outputSurf addr sp =>
      simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
      have hAny : (#[(out0, y0)] : Array (ValidatedSurface × Surface UInt16)).any
          (fun p => p.1.sect.addr == out0.sect.addr) = true := by simp
      exact ⟨_, by unfold ProgState.writeNeMatmulBuf; rw [ht, hy0]; dsimp only; rw [hAny]; rfl⟩
    | l2 => exact ⟨_, by unfold ProgState.writeNeMatmulBuf; rw [ht]⟩
    | scratch _ => exact ⟨_, by unfold ProgState.writeNeMatmulBuf; rw [ht]⟩
  obtain ⟨stRaw, hWb⟩ := hWbOk
  -- L2 intra-task disjointness for L2-resident dst
  have hDstStageDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
      r.disjoint { lo := dst.base, hi := dst.base + dst.extent heads m n } = true := by
    intro hL2 r hr
    have hDstNone := decodeNeMatmulDstStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit :
          neMatmulL2Accesses src dst heads m k n (some r) none =
          ((match src.target with
            | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent heads k n }, isWrite := false }]
            | _ => []) ++ [L2Access.mk r true]) ++
          [{ range := { lo := dst.base, hi := dst.base + dst.extent heads m n }, isWrite := true }] := by
        simp [neMatmulL2Accesses, hL2, List.append_assoc]; rfl
      rw [hss, hSplit] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, hOutMatch, hDstStageDisj, stRaw, hWb, ?_⟩
  unfold Machine.stepNeMatmul
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
  | none =>
    simp only [hKnown, hReloc, hDims, hCtrl, hDecKern, hDecSrc, hDecDst, hDisj, hDecSrcSt,
      hDecDstSt, hL2Ok, hReadA, hAllA, hReadB, hAllB, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, hWbEq, hWb]
  | some s2 =>
    have hv := hSrc2Val s2 hs2
    simp only [hKnown, hReloc, hDims, hCtrl, hv, bne_self_eq_false, hDecKern, hDecSrc, hDecDst,
      hDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadA, hAllA, hReadB, hAllB, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWbEq, hWb]

-- ============================================================================
-- 4. `validateDagNeMatmulSingle_sound`
-- ============================================================================

private theorem canonChw_h1_inWrittenRow_false_imp_disjoint {base c w b : Nat}
    (hcPos : 0 < c) (hwPos : 0 < w)
    (hRowF : (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).inWrittenRow
      c 1 w ((MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w) b = false) :
    b < base ∨ base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w ≤ b := by
  by_cases hlt : b < base
  · exact Or.inl hlt
  · right
    by_cases hGe : base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w ≤ b
    · exact hGe
    · exfalso
      have hRowW := alignUp64_ge (2 * w)
      have hRowDvd := alignUp64_dvd (2 * w)
      have hRowPos : 0 < alignUp (2 * w) 64 := by omega
      have hExtEq : (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w =
          c * alignUp (2 * w) 64 := by
        unfold MemPort.extent; dsimp only
        simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        have hM64 : ((c - 1) * alignUp (2 * w) 64) % 64 = 0 := by rw [Nat.mul_mod, hRowDvd]; simp
        rw [alignUp64_add_mul64_mm _ _ hM64]
        cases hc : c with | zero => omega | succ c' => simp [Nat.succ_mul, Nat.add_comm]
      have hjLt : b - base < c * alignUp (2 * w) 64 := by omega
      have hchLt : (b - base) / alignUp (2 * w) 64 < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hremLt : (b - base) % alignUp (2 * w) 64 < alignUp (2 * w) 64 := Nat.mod_lt _ hRowPos
      have hdiv0 : (b - base) % alignUp (2 * w) 64 / alignUp (2 * w) 64 = 0 := Nat.div_eq_of_lt hremLt
      have hmod0 : (b - base) % alignUp (2 * w) 64 % alignUp (2 * w) 64 = (b - base) % alignUp (2 * w) 64 :=
        Nat.mod_eq_of_lt hremLt
      have hNotGe : ¬(b ≥ base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w) := by omega
      unfold MemPort.inWrittenRow at hRowF
      simp only [hlt, hNotGe, hchLt, hdiv0, hmod0, Nat.zero_lt_one, hremLt,
        decide_true, Bool.and_self] at hRowF
      cases hRowF

theorem validateDagNeMatmulSingle_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite}
    {heads m k n : Nat} {scaleBits : UInt16}
    {aReg bReg dstReg : MemRegion} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * m, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hAM : RegionMatches st aReg { c := heads * m, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hVal : validateDagNeMatmulSingle info out0 totalTasks taskId ws heads m k n scaleBits aReg bReg =
      .ok (dstReg, stages)) :
    let outDims : TensorDims := { c := heads * m, h := 1, w := n }
    let outT : Tensor UInt16 outDims := fun outCh _ ni =>
      let bi := outCh.val / m
      let mi := outCh.val % m
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hmi : mi < m := Nat.mod_lt _ hPos.2.1
      have hACh : bi * m + mi < heads * m :=
        calc bi * m + mi < bi * m + m := Nat.add_lt_add_left hmi _
          _ = (bi + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * m := Nat.mul_le_mul_right m hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * m + mi, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeMatmul info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outDims outT
  rcases hPos with ⟨hHPos, hMPos, hKPos, hNPos⟩
  unfold validateDagNeMatmulSingle at hVal
  obtain ⟨⟨dst, stages'⟩, hRaw, hAfter⟩ := except_bind_ok_dag hVal; dsimp only at hAfter
  obtain ⟨hDstPortV, hOutMatch, hDstStageDisj, stRaw, hWb, hStepRaw⟩ :=
    validateDagNeMatmulRaw_sound ⟨hHPos, hMPos, hKPos, hNPos, by omega⟩ hOuts hAM hBM hRaw
  let cellVal : Nat → Nat → Nat → UInt16 := fun bi mi ni =>
    if h : bi < heads ∧ mi < m ∧ ni < n then
      have hACh : bi * m + (0 + mi) < heads * m :=
        calc bi * m + (0 + mi) < bi * m + m := Nat.add_lt_add_left (by omega) _
          _ = (bi + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * m := Nat.mul_le_mul_right m h.1
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * m + (0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k h.1
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩
        else 0x0000)
    else 0x0000
  have hCellEq : ∀ (outCh : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
      cellVal (outCh.val / m) (outCh.val % m) ni.val = outT outCh r ni := by
    intro outCh r ni
    have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
    have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
    have hni : ni.val < n := ni.isLt
    simp only [cellVal, outT, hbi, hmi, hni, and_self, ↓reduceDIte]
    exact evalNeMatmulCell_congr
      (fun ki hki => by simp only [hki, ↓reduceDIte, Nat.zero_add])
      (fun ki hki => by simp only [hki, ↓reduceDIte, Fin.eta])
  have hOutNorm : TensorNormed outDims outT := fun _ _ _ => neNorm_evalNeMatmulCell _ _ _ _
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w :=
    ⟨Nat.mul_pos hHPos hMPos, Nat.zero_lt_one, hNPos⟩
  -- Split L2 vs DMA destination
  cases hL2 : dst.isL2 with
  | true =>
    simp only [hL2, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAfter
    rcases hAfter with ⟨rfl, rfl⟩
    rcases hDstPortV with ⟨hBase64, hNotIn, hMode⟩
    simp only [hL2, ↓reduceIte] at hMode
    rcases hMode with ⟨hTgtL2, hmSt, hnSt⟩
    have hGe8 := alignUp8_ge_dag n
    have hDvd8 := alignUp8_dvd_dag n
    have hm16 : dst.mStride % 16 = 0 := by rw [hmSt]; omega
    have hr16 : (heads * m * dst.mStride) % 16 = 0 := by rw [Nat.mul_mod, hm16]; simp
    have hDstV : RegionValid
        (MemRegion.mk .l2 (MemPort.mk .hcw dst.base dst.mStride (heads * m * dst.mStride))) outDims :=
      ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase64, hm16, hr16, by dsimp only [outDims]; rw [hmSt]; omega, Nat.le_refl _⟩⟩
    have hExtEq : dst.extent heads m n =
        (MemPort.mk .hcw dst.base dst.mStride (heads * m * dst.mStride)).extent outDims.c outDims.h outDims.w := by
      unfold NeMatmulDstPort.extent MemPort.extent
      simp only [hL2, ↓reduceIte, outDims, hmSt, Nat.one_mul, Nat.mul_assoc]
    rcases hOuts with ⟨y0, hy0⟩
    unfold ProgState.writeNeMatmulBuf at hWb
    rw [hTgtL2] at hWb; cases hWb
    have hDstPortV' : NeMatmulDstPortValid dst heads m n := ⟨hBase64, hNotIn, by simp [hL2, hTgtL2, hmSt, hnSt]⟩
    have hDstMRaw : RegionMatches
        { st with l2 := (writeNeMatmulDstRegion st.l2 dst heads m n (dst.extent heads m n)
            (fun bi mi ni => some (cellVal bi mi ni))) }
        (MemRegion.mk .l2 (MemPort.mk .hcw dst.base dst.mStride (heads * m * dst.mStride))) outDims outT := by
      refine ⟨_, rfl, fun outCh r ni => ?_⟩
      have hr0 : r.val = 0 := by have := r.isLt; dsimp only [outDims] at this; omega
      have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
      have hOff : (MemPort.mk .hcw dst.base dst.mStride (heads * m * dst.mStride)).offset outCh.val r.val ni.val =
          dst.offset (outCh.val / m) (outCh.val % m) ni.val := by
        unfold MemPort.offset NeMatmulDstPort.offset
        simp only [hr0, Nat.zero_mul, Nat.add_zero, hnSt]
        have hRec : outCh.val / m * m + outCh.val % m = outCh.val := by rw [Nat.mul_comm, Nat.div_add_mod]
        calc dst.base + outCh.val * dst.mStride + 2 * ni.val
            = dst.base + (outCh.val / m * m + outCh.val % m) * dst.mStride + 2 * ni.val := by rw [hRec]
          _ = dst.base + outCh.val / m * (m * dst.mStride) + outCh.val % m * dst.mStride + 2 * ni.val := by
              rw [Nat.add_mul, Nat.mul_assoc]; omega
      rw [hOff, read_writeNeMatmulDstRegion_same st.l2 hDstPortV' hbi hmi ni.isLt, hCellEq outCh r ni]
    have hStageDisj3 : (MemRegion.mk .l2 (MemPort.mk .hcw dst.base dst.mStride (heads * m * dst.mStride))).target = .l2 →
        ∀ r ∈ stages', r.disjoint { lo := dst.base, hi := dst.base +
          (MemPort.mk .hcw dst.base dst.mStride (heads * m * dst.mStride)).extent outDims.c outDims.h outDims.w } = true := by
      intro _ r hr; rw [← hExtEq]; exact hDstStageDisj hTgtL2 r hr
    refine ⟨hDstV, hOutNorm, _, hStepRaw, ⟨y0, hy0⟩,
      regionMatches_poisonL2 hDstV hDstMRaw hStageDisj3,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        rw [hy0] at hy1 hy2
        have h1 : y0 = y1 := by simpa using hy1
        have h2 : y0 = y2 := by simpa using hy2
        rw [← h1, ← h2]⟩, ?_⟩
    intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    apply regionMatches_poisonL2 hLiveV _ hStDisj
    rcases hLiveM with ⟨buf, hRead, hElem⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
    | l2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      rw [← hExtEq] at hDisj
      refine ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt], fun ch r col => ?_⟩
      have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
      have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
      have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
          dst.base + dst.extent heads m n ≤ liveReg.port.offset ch.val r.val col.val := by omega
      rw [read_writeNeMatmulDstRegion_disjoint st.l2 hDstPortV' hbEv hDisjB]
      exact hElem ch r col
  | false =>
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hAfter
    obtain ⟨_, hStOk, hPure⟩ := except_bind_ok_dag hAfter
    have hStOk := guardOk_ok_dag hStOk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    rcases hPure with ⟨rfl, rfl⟩
    rcases hDstPortV with ⟨hBase64, hNotIn, hMode⟩
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hMode
    rcases hMode with ⟨hNotL2, hmGe, hm64, hnGe, hn64⟩
    have hDstPortV' : NeMatmulDstPortValid dst heads m n :=
      ⟨hBase64, hNotIn, by simp [hL2, hNotL2, hmGe, hm64, hnGe, hn64]⟩
    have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
    have hDstV : RegionValid
        (MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims))) outDims :=
      ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase64, hr64, hr64, alignUp64_ge _, by simp [outDims]⟩⟩
    have hExtEq : dst.extent heads m n =
        (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w := by
      unfold NeMatmulDstPort.extent MemPort.extent
      simp only [hL2, Bool.false_eq_true, ↓reduceIte, outDims, surfRow, Nat.sub_self, Nat.zero_mul,
        Nat.add_zero]
      have hM1 : (m - 1) * dst.mStride = (m - 1) * alignUp (2 * n) 64 := by
        rcases hStOk.1 with rfl | hEq
        · simp
        · rw [hEq]; rfl
      have hN1 : (heads - 1) * dst.nStride = (heads - 1) * (m * alignUp (2 * n) 64) := by
        rcases hStOk.2 with rfl | hEq
        · simp
        · rw [hEq]; rfl
      rw [hM1, hN1]
      have hM64 : ((heads * m - 1) * alignUp (2 * n) 64) % 64 = 0 := by
        rw [Nat.mul_mod, alignUp64_dvd]; simp
      rw [alignUp64_add_mul64_mm _ _ hM64]
      have hSum : (heads - 1) * (m * alignUp (2 * n) 64) + (m - 1) * alignUp (2 * n) 64 =
          (heads * m - 1) * alignUp (2 * n) 64 := by
        rw [← Nat.mul_assoc, ← Nat.add_mul]
        congr 1
        have h1 : (heads - 1) * m + m = heads * m := by
          cases hh : heads with | zero => omega | succ h' => simp [Nat.succ_mul]
        omega
      omega
    have hReadSame : ∀ buf (outCh : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
        (writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n)
          (fun bi mi ni => some (cellVal bi mi ni))).getD
          ((MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)).offset outCh.val r.val ni.val / 2) none =
        some (outT outCh r ni) := by
      intro buf outCh r ni
      have hr0 : r.val = 0 := by have := r.isLt; dsimp only [outDims] at this; omega
      have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
      have hOff : (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)).offset outCh.val r.val ni.val =
          dst.offset (outCh.val / m) (outCh.val % m) ni.val := by
        unfold MemPort.offset NeMatmulDstPort.offset
        simp only [hr0, Nat.zero_mul, Nat.add_zero]
        have h1 : (outCh.val / m) * dst.nStride = (outCh.val / m) * (m * surfRow outDims) := by
          rcases hStOk.2 with h1 | hEq
          · have : outCh.val / m = 0 := Nat.lt_one_iff.mp (h1 ▸ hbi)
            simp [this]
          · rw [hEq]
        have h2 : (outCh.val % m) * dst.mStride = (outCh.val % m) * surfRow outDims := by
          rcases hStOk.1 with h1 | hEq
          · have : outCh.val % m = 0 := Nat.lt_one_iff.mp (h1 ▸ hmi)
            simp [this]
          · rw [hEq]
        have hRec : outCh.val / m * m + outCh.val % m = outCh.val := by rw [Nat.mul_comm, Nat.div_add_mod]
        rw [h1, h2]
        calc dst.base + outCh.val * surfRow outDims + 2 * ni.val
            = dst.base + (outCh.val / m * m + outCh.val % m) * surfRow outDims + 2 * ni.val := by rw [hRec]
          _ = dst.base + outCh.val / m * (m * surfRow outDims) + outCh.val % m * surfRow outDims + 2 * ni.val := by
              rw [Nat.add_mul, Nat.mul_assoc]; omega
      rw [hOff, read_writeNeMatmulDstRegion_same buf hDstPortV' hbi hmi ni.isLt, hCellEq outCh r ni]
    have hReadLive : ∀ buf (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
        RegionValid liveReg liveD →
        (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
          buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
        (dst.base + (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
          liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dst.base) →
        ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
          (writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n)
            (fun bi mi ni => some (cellVal bi mi ni))).getD
            (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
      intro buf liveReg liveD liveT hLiveV hLiveElem hRange ch r col
      have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
      have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
      rw [← hExtEq] at hRange
      have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
          dst.base + dst.extent heads m n ≤ liveReg.port.offset ch.val r.val col.val := by omega
      rw [read_writeNeMatmulDstRegion_disjoint buf hDstPortV' hbEv hDisjB]
      exact hLiveElem ch r col
    rcases hOuts with ⟨y0, hy0⟩
    cases ht : dst.target with
    | inputSurf a sp => exact absurd ht (hNotIn a sp)
    | l2 => exact absurd ht hNotL2
    | outputSurf addr sp =>
      simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
      have hAny : (#[(out0, y0)] : Array (ValidatedSurface × Surface UInt16)).any
          (fun p => p.1.sect.addr == out0.sect.addr) = true := by simp
      unfold ProgState.writeNeMatmulBuf at hWb
      rw [ht, hy0] at hWb; dsimp only at hWb
      rw [hAny] at hWb
      simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, Except.ok.injEq] at hWb
      subst hWb
      refine ⟨hDstV, hOutNorm, _, hStepRaw, ⟨_, rfl⟩,
        regionMatches_poisonL2 hDstV ⟨_, by dsimp only [ProgState.readBuf]; simp only [Array.find?_singleton, beq_self_eq_true, ↓reduceIte]; rfl, hReadSame y0⟩
          (fun hL2' => by cases hL2'),
        ⟨rfl, fun hne => absurd rfl (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
          rw [hy0] at hy1
          have h1 : y0 = y1 := by simpa using hy1
          have h2 : writeNeMatmulDstRegion y0 dst heads m n (dst.extent heads m n)
              (fun bi mi ni => some (cellVal bi mi ni)) = y2 := by
            simp only [Array.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hy2
            exact hy2
          rw [← h1, ← h2]
          dsimp only [outDims, surfRow] at hRowF
          have hDisj0 := canonChw_h1_inWrittenRow_false_imp_disjoint (Nat.mul_pos hHPos hMPos) hNPos hRowF
          dsimp only [outDims, surfRow] at hExtEq
          rw [← hExtEq] at hDisj0
          exact read_writeNeMatmulDstRegion_disjoint y0 hDstPortV' hbEv hDisj0 _⟩, ?_⟩
      intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
      apply regionMatches_poisonL2 hLiveV _ hStDisj
      rcases hLiveM with ⟨buf, hRead, hElem⟩
      cases hlt : liveReg.target with
      | inputSurf _ _ | l2 | scratch _ =>
        exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
      | outputSurf a2 sp2 =>
        by_cases ha : a2 = out0.sect.addr
        · subst ha
          simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton,
            ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
          unfold regionDisjointFromWrite at hDisj
          simp only [hlt, targetsAlias, beq_self_eq_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
          exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt]; simp only [Array.find?_singleton, beq_self_eq_true, ↓reduceIte]; rfl,
            hReadLive y0 liveReg liveD liveT hLiveV hElem hDisj⟩
        · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton,
            beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead
          cases hRead
    | scratch scSz =>
      unfold ProgState.writeNeMatmulBuf at hWb
      rw [ht] at hWb; cases hWb
      refine ⟨hDstV, hOutNorm, _, hStepRaw, ⟨y0, by simp [hy0]⟩,
        regionMatches_poisonL2 hDstV ⟨_, by dsimp only [ProgState.readBuf], hReadSame st.scratch⟩
          (fun hL2' => by cases hL2'),
        ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
          rw [hy0] at hy1 hy2
          have h1 : y0 = y1 := by simpa using hy1
          have h2 : y0 = y2 := by simpa using hy2
          rw [← h1, ← h2]⟩, ?_⟩
      intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
      apply regionMatches_poisonL2 hLiveV _ hStDisj
      rcases hLiveM with ⟨buf, hRead, hElem⟩
      cases hlt : liveReg.target with
      | inputSurf _ _ | outputSurf _ _ | l2 =>
        exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
      | scratch sc2 =>
        simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt],
          hReadLive st.scratch liveReg liveD liveT hLiveV hElem hDisj⟩

-- ============================================================================
-- 5. Multi-Slice MatMul (`splitMatmulSliceGroup` + `validateMatmulSlices_sound`)
-- ============================================================================

/-- Partition invariant for a list of matmul row-slices `(sliceOutId, m0, mi)` covering `[curM0, totalM)`. -/
def MatmulSlicePartition (curM0 totalM : Nat) : List (ValueId × Nat × Nat) → Prop
  | [] => curM0 = totalM
  | (_, m0, mi) :: rest =>
    m0 = curM0 ∧ 1 ≤ mi ∧ mi ≤ 16 ∧ curM0 + mi ≤ totalM ∧ MatmulSlicePartition (curM0 + mi) totalM rest

private theorem matmulSlicePartition_snoc {curM0 mEnd : Nat}
    {xs : List (ValueId × Nat × Nat)} {s : ValueId × Nat × Nat}
    (hPart : MatmulSlicePartition curM0 mEnd xs)
    (hm0 : s.2.1 = mEnd) (hmi1 : 1 ≤ s.2.2) (hmi16 : s.2.2 ≤ 16) :
    MatmulSlicePartition curM0 (mEnd + s.2.2) (xs ++ [s]) := by
  induction xs generalizing curM0 with
  | nil =>
    unfold MatmulSlicePartition at hPart ⊢
    rcases s with ⟨id, m0, mi⟩; dsimp only at hm0 hmi1 hmi16 ⊢
    unfold MatmulSlicePartition
    exact ⟨by omega, hmi1, hmi16, by omega, by omega⟩
  | cons x rest ih =>
    rcases x with ⟨id, m0, mi⟩
    rcases hPart with ⟨rfl, h1, h16, hB, hR⟩
    exact ⟨rfl, h1, h16, by omega, ih hR⟩

/-- Pure structural/semantic specification of `splitMatmulSliceGroup`. -/
theorem splitMatmulSliceGroup_props
    {aId bId : ValueId} {heads k n totalM : Nat} {scaleBits : UInt16} :
    ∀ {expM0 : Nat} {acc : List (ValueId × Nat × Nat)} {nds remNds : List DagAneNode}
      {slices : List (ValueId × Nat × Nat)} {joinOutId : ValueId},
      MatmulSlicePartition 0 expM0 acc.reverse →
      splitMatmulSliceGroup aId bId heads k n totalM scaleBits expM0 acc nds =
        some (slices, joinOutId, remNds) →
      ∃ preSlices : List (ValueId × Nat × Nat),
        slices = acc.reverse ++ preSlices ∧
        slices.length ≥ 2 ∧
        MatmulSlicePartition 0 totalM slices ∧
        nds = (preSlices.map fun s =>
          DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) ++
          (.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2)) :: remNds)
  | _, _, [], _, _, _, _, h => by simp [splitMatmulSliceGroup] at h
  | expM0, acc, nd :: rest, remNds, slices, joinOutId, hAccPart, h => by
    cases nd with
    | neMatmul aId' bId' sOutId heads' mi k' n' m0' totalM' sc' =>
      unfold splitMatmulSliceGroup at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha', hb'⟩, hh'⟩, hk'⟩, hn'⟩, ht'⟩, hs'⟩, hm0'⟩, hmi1⟩, hmi16⟩, hBound⟩
        subst aId' bId' heads' k' n' totalM' sc' m0'
        have hAccPart' : MatmulSlicePartition 0 (expM0 + mi) ((sOutId, expM0, mi) :: acc).reverse := by
          rw [List.reverse_cons]
          exact matmulSlicePartition_snoc (s := (sOutId, expM0, mi)) hAccPart rfl hmi1 hmi16
        obtain ⟨preRest, hSlEq, hLen, hPart, hRestEq⟩ :=
          splitMatmulSliceGroup_props hAccPart' h
        refine ⟨(sOutId, expM0, mi) :: preRest, ?_, hLen, hPart, ?_⟩
        · rw [hSlEq, List.reverse_cons, List.append_assoc]; rfl
        · rw [hRestEq]; rfl
      · cases h
    | matmulJoin jInIds jOutId jHeads jTotalM jN jSliceMs =>
      unfold splitMatmulSliceGroup at h
      dsimp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨hEnd, hLen⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨[], by simp, hLen, hEnd ▸ hAccPart, rfl⟩
      · cases h
    | _ => simp [splitMatmulSliceGroup] at h

/-- Pure mathematical evaluation of the slice-run + `.matmulJoin` produces the exact full
    `heads × totalM × n` matmul tensor. -/
theorem evalDagNodes_matmulSliceGroup
    {aId bId joinOutId : ValueId} {heads k n totalM : Nat} {scaleBits : UInt16}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n) :
    ∀ {sEnv sEnvAfter : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {slices : List (ValueId × Nat × Nat)},
      let sliceNodes := slices.map fun s =>
        DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
      let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
      DagNodesValid sEnv (sliceNodes ++ [joinNode]) sEnvAfter →
      (∀ v, (lookupDagVal vEnv v).isSome = (lookupShape sEnv v).isSome) →
      lookupDagVal vEnv aId = some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ →
      lookupDagVal vEnv bId = some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ →
      MatmulSlicePartition 0 totalM slices →
      ∃ vEnvMid,
        let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
        let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
          let bi := outCh.val / totalM
          let row := outCh.val % totalM
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
          have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
          have hACh : bi * totalM + row < heads * totalM :=
            calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
              _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
          evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then
              have hBCh : bi * k + ki < heads * k :=
                calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                  _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k hbi
              tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
            else 0x0000)
        evalDagNodes vEnv (sliceNodes ++ [joinNode]) = some ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) ∧
        (∀ v, (lookupDagVal ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) v).isSome =
          (lookupShape sEnvAfter v).isSome) ∧
        (∀ v, (∀ s ∈ slices, s.1 ≠ v) → joinOutId ≠ v →
          lookupDagVal ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) v = lookupDagVal vEnv v) := by
  intro sEnv sEnvAfter vEnv slices sliceNodes joinNode hValid hDom hLuA hLuB hPart
  let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
  let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
    let bi := outCh.val / totalM
    let row := outCh.val % totalM
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
    have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
    have hACh : bi * totalM + row < heads * totalM :=
      calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
        _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
    evalNeMatmulCell k scaleBits
      (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
      (fun ki => if hki : ki < k then
        have hBCh : bi * k + ki < heads * k :=
          calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
            _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * k := Nat.mul_le_mul_right k hbi
        tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
      else 0x0000)
  -- Helper: evaluate a suffix of slice nodes starting at `curM0`
  have hEvalSlices :
      ∀ {curM0 : Nat} {sl : List (ValueId × Nat × Nat)}
        {se0 se1 : List (ValueId × TensorDims)} {ve0 : DagEnv},
        DagNodesValid se0 (sl.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) se1 →
        (∀ v, (lookupDagVal ve0 v).isSome = (lookupShape se0 v).isSome) →
        lookupDagVal ve0 aId = some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ →
        lookupDagVal ve0 bId = some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ →
        MatmulSlicePartition curM0 totalM sl →
        ∃ ve1 ts,
          evalDagNodes ve0 (sl.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) = some ve1 ∧
          (∀ v, (lookupDagVal ve1 v).isSome = (lookupShape se1 v).isSome) ∧
          (∀ v, (∀ s ∈ sl, s.1 ≠ v) → lookupDagVal ve1 v = lookupDagVal ve0 v) ∧
          lookupDagMatmulJoinInputs ve1 heads n (sl.map (·.1)) (sl.map (·.2.2)) = some ts ∧
          (∀ (bi : Fin heads) (remM : Nat) (hrem : curM0 + remM < totalM) (ni : Fin n),
            evalMatmulJoinPixel heads n ts bi.val remM ni =
              fullOutT ⟨bi.val * totalM + (curM0 + remM), by
                calc bi.val * totalM + (curM0 + remM) < bi.val * totalM + totalM := Nat.add_lt_add_left hrem _
                  _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni) := by
    intro curM0 sl
    induction sl generalizing curM0 with
    | nil =>
      intro se0 se1 ve0 hV hD _ _ hP
      dsimp only [List.map, DagNodesValid] at hV
      dsimp only [MatmulSlicePartition] at hP
      subst hV
      exact ⟨ve0, [], rfl, hD, fun _ _ => rfl, rfl, fun _ _ hrem => by omega⟩
    | cons s rest ih =>
      rcases s with ⟨sOutId, m0, mi⟩
      intro se0 se1 ve0 hV hD hA hB hP
      rcases hV with ⟨hNdV, hRestV⟩
      rcases hP with ⟨hm0Eq, hmi1, hmi16, hBound, hPRest⟩
      subst m0
      have hFreshS : lookupShape se0 sOutId = none := hNdV.2.2.2.2.2.2.2.1
      have hFreshV : lookupDagVal ve0 sOutId = none := lookupDagVal_none_of_shape_none hD hFreshS
      have hNeA : sOutId ≠ aId := fun hEq => by subst hEq; rw [hFreshV] at hA; cases hA
      have hNeB : sOutId ≠ bId := fun hEq => by subst hEq; rw [hFreshV] at hB; cases hB
      let sliceT : Tensor UInt16 { c := heads * mi, h := 1, w := n } := fun outCh _ ni =>
        let bi := outCh.val / mi
        let mi' := outCh.val % mi
        have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads mi ▸ (outCh.isLt : outCh.val < heads * mi))
        have hmi' : mi' < mi := Nat.mod_lt _ (by omega)
        have hACh : bi * totalM + (curM0 + mi') < heads * totalM :=
          calc bi * totalM + (curM0 + mi') < bi * totalM + totalM := Nat.add_lt_add_left (by omega) _
            _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + (curM0 + mi'), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then
            have hBCh : bi * k + ki < heads * k :=
              calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k hbi
            tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
          else 0x0000)
      have hEv1 : evalDagNode ve0 (.neMatmul aId bId sOutId heads mi k n curM0 totalM scaleBits) =
          some ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) := by
        have hc : ({ c := heads * totalM, h := 1, w := k } : TensorDims) = { c := heads * totalM, h := 1, w := k } ∧
            ({ c := heads * k, h := 1, w := n } : TensorDims) = { c := heads * k, h := 1, w := n } ∧
            0 < heads ∧ 0 < mi ∧ curM0 + mi ≤ totalM := ⟨rfl, rfl, hPos.1, by omega, hBound⟩
        dsimp only [evalDagNode]; rw [hA, hB]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hc)]
      have hD1 : ∀ v, (lookupDagVal ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) v).isSome =
          (lookupShape ((sOutId, { c := heads * mi, h := 1, w := n }) :: se0) v).isSome := fun v => by
        unfold lookupDagVal lookupShape; by_cases hv : sOutId == v <;> simp [hv, hD v]
      have hA1 : lookupDagVal ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) aId =
          some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ := by
        unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNeA, hA]
      have hB1 : lookupDagVal ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) bId =
          some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ := by
        unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNeB, hB]
      obtain ⟨ve1, tsRest, hEvRest, hD1', hPresRest, hLuRest, hPixRest⟩ :=
        ih hRestV hD1 hA1 hB1 hPRest
      have hNotInRest : ∀ s' ∈ rest, s'.1 ≠ sOutId := by
        have hAux : ∀ {l : List (ValueId × Nat × Nat)} {se se' : List (ValueId × TensorDims)},
            DagNodesValid se (l.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) se' →
            (lookupShape se sOutId).isSome = true →
            ∀ s' ∈ l, s'.1 ≠ sOutId := by
          intro l
          induction l with
          | nil => intro _ _ _ _ _ hm; cases hm
          | cons x xs ih2 =>
            intro se se' ⟨hxV, hxsV⟩ hSome s' hm
            have hxFresh : lookupShape se x.1 = none := hxV.2.2.2.2.2.2.2.1
            have hxNe : x.1 ≠ sOutId := fun hEq => by subst hEq; rw [hxFresh] at hSome; cases hSome
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hxNe
            · apply ih2 hxsV _ s' hm'
              change (lookupShape ((x.1, { c := heads * x.2.2, h := 1, w := n }) :: se) sOutId).isSome = true
              unfold lookupShape; simp [beq_eq_false_iff_ne.mpr hxNe, hSome]
        exact hAux hRestV (by simp [lookupShape, DagAneNode.outId, DagAneNode.outDims])
      have hLuS0 : lookupDagVal ve1 sOutId = some ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩ := by
        rw [hPresRest sOutId hNotInRest]
        simp [lookupDagVal]
      refine ⟨ve1, ⟨mi, sliceT⟩ :: tsRest,
        by rw [List.map_cons]
           change (match evalDagNode ve0 (.neMatmul aId bId sOutId heads mi k n curM0 totalM scaleBits) with
             | none => none | some env' => evalDagNodes env' _) = some ve1
           rw [hEv1]; dsimp only; exact hEvRest, hD1', ?_, ?_, ?_⟩
      · intro v hAllNe
        rw [hPresRest v (fun s' hs' => hAllNe s' (List.mem_cons_of_mem _ hs'))]
        have hNe0 : sOutId ≠ v := hAllNe (sOutId, curM0, mi) (List.mem_cons_self ..)
        change (if (sOutId == v) = true then _ else lookupDagVal ve0 v) = lookupDagVal ve0 v
        simp [beq_eq_false_iff_ne.mpr hNe0]
      · simp [List.map, lookupDagMatmulJoinInputs, hLuS0, hLuRest]
      · intro bi remM hrem ni
        unfold evalMatmulJoinPixel
        by_cases hlt : remM < mi
        · have hc : remM < mi ∧ bi.val < heads := ⟨hlt, bi.isLt⟩
          rw [dite_eq_left_of_eq_true (eq_true hc)]
          have hDivMi : (bi.val * mi + remM) / mi = bi.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
          have hModMi : (bi.val * mi + remM) % mi = remM := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          have hDivTot : (bi.val * totalM + (curM0 + remM)) / totalM = bi.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos.2.1, Nat.div_eq_of_lt hrem, Nat.zero_add]
          have hModTot : (bi.val * totalM + (curM0 + remM)) % totalM = curM0 + remM := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
          simp only [sliceT, fullOutT, hDivMi, hModMi, hDivTot, hModTot]
        · have hc : ¬(remM < mi ∧ bi.val < heads) := fun h => hlt h.1
          rw [dite_eq_right_of_eq_false (eq_false hc)]
          have hrem' : (curM0 + mi) + (remM - mi) < totalM := by omega
          have hIdx : (curM0 + mi) + (remM - mi) = curM0 + remM := by omega
          simpa [hIdx] using hPixRest bi (remM - mi) hrem' ni
  -- Split `DagNodesValid` at `sliceNodes ++ [joinNode]`
  have hSplitValid : ∀ {l1 l2 : List DagAneNode} {se0 se2 : List (ValueId × TensorDims)},
      DagNodesValid se0 (l1 ++ l2) se2 →
      ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2 := by
    intro l1
    induction l1 with
    | nil => intro _ se0 _ h; exact ⟨se0, rfl, h⟩
    | cons x xs ih =>
      intro l2 se0 se2 ⟨hx, hrest⟩
      obtain ⟨se1, h1, h2⟩ := ih hrest
      exact ⟨se1, ⟨hx, h1⟩, h2⟩
  have hEvalAppend : ∀ {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv},
      evalDagNodes ve0 l1 = some ve1 →
      evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2 := by
    intro l1
    induction l1 with
    | nil => intro _ _ _ h; cases h; rfl
    | cons x xs ih =>
      intro l2 ve0 ve1 h
      unfold evalDagNodes at h
      cases hx : evalDagNode ve0 x with
      | none => simp [hx] at h
      | some ve' =>
        simp only [hx] at h
        rw [List.cons_append]
        change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) =
          evalDagNodes ve1 l2
        rw [hx]
        exact ih (l2 := l2) h
  obtain ⟨sEnvMid, hSlValid, ⟨hJoinV, hAfterEq⟩⟩ := hSplitValid hValid
  dsimp only [DagNodesValid] at hAfterEq
  obtain ⟨vEnvMid, ts, hEvSl, hDomMid, hPresSl, hLuJoin, hPixJoin⟩ :=
    hEvalSlices hSlValid hDom hLuA hLuB hPart
  have hEvJoin : evalDagNode vEnvMid joinNode = some ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) := by
    dsimp only [joinNode, evalDagNode]
    rw [hLuJoin]
    simp only [hPos.2.1, ↓reduceDIte]
    have hFunEq : (fun (outCh : Fin outDims.c) (_ : Fin outDims.h) (ni : Fin outDims.w) =>
        evalMatmulJoinPixel heads n ts (outCh.val / totalM) (outCh.val % totalM) ni) = fullOutT := by
      funext outCh r ni
      have hbi : outCh.val / totalM < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hrow : outCh.val % totalM < totalM := Nat.mod_lt _ hPos.2.1
      have hRec : (outCh.val / totalM) * totalM + (0 + outCh.val % totalM) = outCh.val := by
        simp only [Nat.zero_add]; rw [Nat.mul_comm, Nat.div_add_mod]
      have h1 := hPixJoin ⟨outCh.val / totalM, hbi⟩ (outCh.val % totalM) (by omega) ni
      have hChEq : (⟨outCh.val / totalM * totalM + (0 + outCh.val % totalM), by
          calc outCh.val / totalM * totalM + (0 + outCh.val % totalM) < outCh.val / totalM * totalM + totalM :=
                Nat.add_lt_add_left (by omega) _
            _ = (outCh.val / totalM + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi⟩ : Fin outDims.c) = outCh := by
        apply Fin.ext; exact hRec
      have hrEq : (⟨0, Nat.zero_lt_one⟩ : Fin outDims.h) = r := by
        apply Fin.ext; exact (Nat.lt_one_iff.mp r.isLt).symm
      rw [h1, hChEq, hrEq]
    rw [hFunEq]
  refine ⟨vEnvMid, ?_, ?_, ?_⟩
  · rw [hEvalAppend hEvSl]; simp only [evalDagNodes, hEvJoin]; rfl
  · intro v
    rw [hAfterEq]
    unfold lookupDagVal lookupShape
    by_cases hv : joinOutId == v <;> simp [hv, hDomMid v, joinNode, DagAneNode.outId, DagAneNode.outDims]
  · intro v hNotSl hNeJoin
    change (if (joinOutId == v) = true then some ⟨outDims, fullOutT⟩ else lookupDagVal vEnvMid v) = lookupDagVal vEnv v
    simp only [beq_eq_false_iff_ne.mpr hNeJoin, Bool.false_eq_true, ↓reduceIte]
    exact hPresSl v hNotSl

private theorem validateMatmulSlicesRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId0 : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {parentTgt : MemTarget} {parentBase : Nat}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (hNotL2 : parentTgt ≠ .l2)
    (hNotIn : ∀ a sp, parentTgt ≠ .inputSurf a sp)
    (hParentDisj : checkDisjointAll
      (MemRegion.mk parentTgt (MemPort.mk .chw parentBase (alignUp (2 * n) 64) (alignUp (2 * n) 64)))
      { c := heads * totalM, h := 1, w := n } taskId0 loc = .ok ()) :
    let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
    let rowBN := alignUp (2 * n) 64
    let parentPort : MemPort := { layout := .chw, base := parentBase, chanStride := rowBN, rowStride := rowBN }
    let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
      let bi := outCh.val / totalM
      let row := outCh.val % totalM
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
      have hACh : bi * totalM + row < heads * totalM :=
        calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
          _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    ∀ {curM0 taskId nextTaskId : Nat}
      {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
      {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv loc st →
      RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta →
      RegionMatches st bReg { c := heads * k, h := 1, w := n } tb →
      RegionValid aReg { c := heads * totalM, h := 1, w := k } →
      RegionValid bReg { c := heads * k, h := 1, w := n } →
      (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) →
      (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) →
      MatmulSlicePartition curM0 totalM slices →
      st.readBuf parentTgt = .ok buf0 →
      (∀ (bi : Fin heads) (row : Nat) (_hrow : row < curM0) (hrowTot : row < totalM) (ni : Fin n),
        buf0.getD (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
          some (fullOutT ⟨bi.val * totalM + row, by
            calc bi.val * totalM + row < bi.val * totalM + totalM := Nat.add_lt_add_left hrowTot _
              _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni)) →
      validateMatmulSlicesRest info out0 totalTasks heads k n totalM scaleBits aReg bReg
        loc parentTgt parentBase rowBN taskId slices tasks = .ok (nextTaskId, remTasks) →
      ∃ tsConsumed stFinal bufF,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf parentTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
          bufF.getD (parentPort.offset ch.val r.val ni.val / 2) none = some (fullOutT ch r ni)) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, parentTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs) := by
  intro outDims rowBN parentPort fullOutT
  intro curM0 taskId nextTaskId slices
  induction slices generalizing curM0 taskId with
  | nil =>
    intro tasks remTasks st buf0 hInv _ _ _ _ _ _ hPart hRead0 hPrev hVal
    cases hVal
    dsimp only [MatmulSlicePartition] at hPart
    refine ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0, fun ch r ni => ?_, rfl, fun _ => rfl⟩
    have hr0 : r.val = 0 := by have := r.isLt; dsimp only [outDims] at this; omega
    have hbi : ch.val / totalM < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ch.isLt)
    have hrow : ch.val % totalM < totalM := Nat.mod_lt _ hPos.2.1
    have hRec : ch.val / totalM * totalM + ch.val % totalM = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    have h1 := hPrev ⟨ch.val / totalM, hbi⟩ (ch.val % totalM) (hPart.symm ▸ hrow) hrow ni
    have hChEq : (⟨ch.val / totalM * totalM + ch.val % totalM, by
        calc ch.val / totalM * totalM + ch.val % totalM < ch.val / totalM * totalM + totalM :=
              Nat.add_lt_add_left hrow _
          _ = (ch.val / totalM + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi⟩ : Fin outDims.c) = ch := Fin.ext hRec
    have hrEq : (⟨0, Nat.zero_lt_one⟩ : Fin outDims.h) = r := Fin.ext hr0.symm
    simpa [hr0, hRec, hChEq, hrEq] using h1
  | cons s restSlices ih =>
    rcases s with ⟨sOutId, m0, mi⟩
    intro tasks remTasks st buf0 hInv hAM hBM hAV hBV hAMem hBMem hPart hRead0 hPrev hVal
    cases tasks with
    | nil => cases hVal
    | cons task restTasks =>
      rcases hPart with ⟨hm0Eq, hmi1, hmi16, hBound, hPartRest⟩
      subst m0
      unfold validateMatmulSlicesRest at hVal
      obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
      obtain ⟨_, hClsRaw, hVal⟩ := except_bind_ok_dag hVal
      have hCls : classifyTask task = .neMatmul := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
      obtain ⟨⟨dst, stages⟩, hRaw, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
      obtain ⟨_, hDstMatch, hVal⟩ := except_bind_ok_dag hVal
      have hDstMatch := guardOk_ok_dag hDstMatch
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hDstMatch
      have hDstDma : dst.isL2 = false := hDstMatch.1.1.1.1
      have hDstTgt : dst.target = parentTgt := memTarget_eq_of_beq (by simpa using hDstMatch.1.1.1.2)
      have hDstBase : dst.base = parentBase + curM0 * rowBN := hDstMatch.1.1.2
      have hDstMSt : mi = 1 ∨ dst.mStride = rowBN := hDstMatch.1.2
      have hDstNSt : heads = 1 ∨ dst.nStride = totalM * rowBN := hDstMatch.2
      obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal
      obtain ⟨hDstPortV, hOutMatch, _, stRaw, hWb, hStepRaw⟩ :=
        validateDagNeMatmulRaw_sound ⟨hPos.1, by omega, hPos.2.2.1, hPos.2.2.2, hBound⟩
          hInv.1 hAM hBM hRaw
      let st1 : ProgState := { stRaw with l2 := poisonRanges stRaw.l2 stages }
      have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
        unfold Machine.stepTask
        simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hStepRaw
      -- Slice range `[dst.base, dst.base + dst.extent)` is contained in `parentPort` range
      have hSliceInParent :
          parentBase ≤ dst.base ∧
          dst.base + dst.extent heads mi n ≤ parentBase + parentPort.extent outDims.c outDims.h outDims.w := by
        have hExtParent : parentPort.extent outDims.c outDims.h outDims.w = heads * totalM * rowBN := by
          unfold MemPort.extent
          simp only [parentPort, outDims, rowBN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          have hM64 : ((heads * totalM - 1) * alignUp (2 * n) 64) % 64 = 0 := by
            rw [Nat.mul_mod, alignUp64_dvd]; simp
          rw [alignUp64_add_mul64_mm _ _ hM64]
          have hPosTot : 0 < heads * totalM := Nat.mul_pos hPos.1 hPos.2.1
          cases hc : heads * totalM with | zero => omega | succ c' => simp [Nat.succ_mul, Nat.add_comm]
        have hExtSlice : dst.extent heads mi n = (heads - 1) * (totalM * rowBN) + (mi - 1) * rowBN + rowBN := by
          unfold NeMatmulDstPort.extent
          simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, rowBN]
          have h1 : (heads - 1) * dst.nStride = (heads - 1) * (totalM * rowBN) := by
            rcases hDstNSt with h1 | hEq
            · simp [h1]
            · rw [hEq]
          have h2 : (mi - 1) * dst.mStride = (mi - 1) * rowBN := by
            rcases hDstMSt with h1 | hEq
            · simp [h1]
            · rw [hEq]
          rw [h1, h2]
        rw [hDstBase, hExtParent, hExtSlice]
        constructor
        · omega
        · have h1 : (heads - 1) * (totalM * rowBN) + totalM * rowBN = heads * totalM * rowBN := by
            rw [← Nat.mul_assoc, ← Nat.add_mul]
            congr 1
            cases hh : heads with | zero => omega | succ h' => simp [Nat.succ_mul]
          have h2 : (curM0 + (mi - 1) + 1) * rowBN ≤ totalM * rowBN :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h2
          omega
      -- Helper to unpack `stRaw` and show frame + new buffer `buf1`
      have hStepEffects :
          (∃ y1, st1.outputs = #[(out0, y1)]) ∧
          st1.inputs = st.inputs ∧
          ((∀ a sp, parentTgt ≠ .outputSurf a sp) → st1.outputs = st.outputs) ∧
          (∃ buf1, st1.readBuf parentTgt = .ok buf1 ∧
            (∀ (bi : Fin heads) (row : Nat) (hrow : row < curM0 + mi) (hrowTot : row < totalM) (ni : Fin n),
              buf1.getD (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
                some (fullOutT ⟨bi.val * totalM + row, by
                  calc bi.val * totalM + row < bi.val * totalM + totalM := Nat.add_lt_add_left hrowTot _
                    _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni))) ∧
          (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
            regionDisjointFromWrite { target := parentTgt, port := parentPort } outDims liveReg liveD = true →
            (liveReg.target = .l2 →
              ∀ r ∈ stages,
                r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
            RegionMatches st1 liveReg liveD liveT) := by
        have hWriteBufProps : ∀ (buf : Surface UInt16),
            (∀ (bi : Fin heads) (row : Nat) (_hrow : row < curM0) (hrowTot : row < totalM) (ni : Fin n),
              buf.getD (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
                some (fullOutT ⟨bi.val * totalM + row, by
                  calc bi.val * totalM + row < bi.val * totalM + totalM := Nat.add_lt_add_left hrowTot _
                    _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni)) →
            ∀ (bi : Fin heads) (row : Nat) (hrow : row < curM0 + mi) (hrowTot : row < totalM) (ni : Fin n),
              (writeNeMatmulDstRegion buf dst heads mi n (dst.extent heads mi n) (fun bi mi' ni => some (
                if h : bi < heads ∧ mi' < mi ∧ ni < n then
                  have hACh : bi * totalM + (curM0 + mi') < heads * totalM :=
                    calc bi * totalM + (curM0 + mi') < bi * totalM + totalM := Nat.add_lt_add_left (by omega) _
                      _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                      _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
                  evalNeMatmulCell k scaleBits
                    (fun ki => if hki : ki < k then ta ⟨bi * totalM + (curM0 + mi'), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
                    (fun ki => if hki : ki < k then
                      have hBCh : bi * k + ki < heads * k :=
                        calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                          _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                          _ ≤ heads * k := Nat.mul_le_mul_right k h.1
                      tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩
                    else 0x0000)
                else 0x0000))).getD (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
                some (fullOutT ⟨bi.val * totalM + row, by
                  calc bi.val * totalM + row < bi.val * totalM + totalM := Nat.add_lt_add_left hrowTot _
                    _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni) := by
          intro buf hPrevB bi row hrow hrowTot ni
          by_cases hEarly : row < curM0
          · -- Earlier slice's row preserved!
            have hDisjEarly := neMatmulDstPort_disjoint_earlier_row hDstPortV hDstDma hDstBase hDstMSt hDstNSt
              (by omega) hBound bi.isLt hEarly ni.isLt
            have hBase64 : parentBase % 64 = 0 := by
              have h1 := hDstPortV.1; rw [hDstBase] at h1
              have h2 : (curM0 * rowBN) % 64 = 0 := by rw [Nat.mul_mod, alignUp64_dvd]; simp
              omega
            have hbEv : (parentBase + (bi.val * totalM + row) * rowBN + 2 * ni.val) % 2 = 0 := by
              have h1 : ((bi.val * totalM + row) * rowBN) % 2 = 0 := by
                have h64 : rowBN % 64 = 0 := alignUp64_dvd (2 * n)
                have h2 : rowBN % 2 = 0 := by omega
                rw [Nat.mul_mod, h2]; simp
              omega
            have hOffEq : parentPort.offset (bi.val * totalM + row) 0 ni.val =
                parentBase + (bi.val * totalM + row) * rowBN + 2 * ni.val := by
              simp [parentPort, MemPort.offset]
            rw [hOffEq, read_writeNeMatmulDstRegion_outside_cell buf hbEv hDisjEarly.1 hDisjEarly.2]
            rw [← hOffEq]; exact hPrevB bi row hEarly hrowTot ni
          · -- Current slice's row `[curM0, curM0 + mi)`!
            have hmi' : row - curM0 < mi := by omega
            have hOffEq : parentPort.offset (bi.val * totalM + row) 0 ni.val =
                dst.offset bi.val (row - curM0) ni.val := by
              unfold MemPort.offset NeMatmulDstPort.offset
              simp only [parentPort, Nat.zero_mul, Nat.add_zero, hDstBase]
              have h1 : bi.val * dst.nStride = bi.val * (totalM * rowBN) := by
                rcases hDstNSt with h1 | hEq
                · have : bi.val = 0 := by have := bi.isLt; omega
                  simp [this]
                · rw [hEq]
              have h2 : (row - curM0) * dst.mStride = (row - curM0) * rowBN := by
                rcases hDstMSt with h1 | hEq
                · have : row - curM0 = 0 := by omega
                  simp [this]
                · rw [hEq]
              rw [h1, h2]
              have hrowSplit : curM0 + (row - curM0) = row := by omega
              calc parentBase + (bi.val * totalM + row) * rowBN + 2 * ni.val
                  = parentBase + (bi.val * totalM + (curM0 + (row - curM0))) * rowBN + 2 * ni.val := by rw [hrowSplit]
                _ = parentBase + curM0 * rowBN + bi.val * (totalM * rowBN) + (row - curM0) * rowBN + 2 * ni.val := by
                    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
            rw [hOffEq, read_writeNeMatmulDstRegion_same buf hDstPortV bi.isLt hmi' ni.isLt]
            have hDivT : (bi.val * totalM + row) / totalM = bi.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos.2.1, Nat.div_eq_of_lt hrowTot, Nat.zero_add]
            have hModT : (bi.val * totalM + row) % totalM = row := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrowTot]
            have hRowAdd : curM0 + (row - curM0) = row := by omega
            simp only [bi.isLt, hmi', ni.isLt, and_self, ↓reduceDIte, fullOutT, hDivT, hModT, hRowAdd]
        let valFnCur : Nat → Nat → Nat → Option UInt16 := fun bi mi' ni => some (
          if h : bi < heads ∧ mi' < mi ∧ ni < n then
            have hACh : bi * totalM + (curM0 + mi') < heads * totalM :=
              calc bi * totalM + (curM0 + mi') < bi * totalM + totalM := Nat.add_lt_add_left (by omega) _
                _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
            evalNeMatmulCell k scaleBits
              (fun ki => if hki : ki < k then ta ⟨bi * totalM + (curM0 + mi'), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
              (fun ki => if hki : ki < k then
                have hBCh : bi * k + ki < heads * k :=
                  calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                    _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * k := Nat.mul_le_mul_right k h.1
                tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩
              else 0x0000)
          else 0x0000)
        have hLivePresBuf : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims)
            (liveT : Tensor UInt16 liveD),
            RegionValid liveReg liveD →
            (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
              buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
            (parentBase + parentPort.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
              liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ parentBase) →
            ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
              (writeNeMatmulDstRegion buf dst heads mi n (dst.extent heads mi n) valFnCur).getD
                (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
          intro buf liveReg liveD liveT hLiveV hElem hRange ch r col
          have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
          have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
          have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
              dst.base + dst.extent heads mi n ≤ liveReg.port.offset ch.val r.val col.val := by omega
          rw [read_writeNeMatmulDstRegion_disjoint buf hDstPortV hbEv hDisjB]
          exact hElem ch r col
        rcases hInv.1 with ⟨y0, hy0⟩
        cases ht : parentTgt with
        | inputSurf a sp => exact absurd ht (hNotIn a sp)
        | l2 => exact absurd ht hNotL2
        | outputSurf addr sp =>
          have hTgtEq : dst.target = .outputSurf addr sp := hDstTgt.trans ht
          simp only [hTgtEq, beq_iff_eq] at hOutMatch; subst hOutMatch
          have hAny : (#[(out0, y0)] : Array (ValidatedSurface × Surface UInt16)).any
              (fun p => p.1.sect.addr == out0.sect.addr) = true := by simp
          unfold ProgState.writeNeMatmulBuf at hWb
          rw [hTgtEq, hy0] at hWb; dsimp only at hWb
          rw [hAny] at hWb
          simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, Except.ok.injEq] at hWb
          subst hWb
          simp only [ProgState.readBuf, ht, hy0, beq_self_eq_true, Array.find?_singleton,
            ↓reduceIte, Except.ok.injEq] at hRead0; subst hRead0
          refine ⟨⟨_, rfl⟩, rfl, fun hne => absurd rfl (hne _ _),
            ⟨_, by dsimp only [st1, ProgState.readBuf]; simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte]; rfl, hWriteBufProps y0 hPrev⟩, ?_⟩
          intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
          apply regionMatches_poisonL2 hLiveV _ hStDisj
          rcases hLiveM with ⟨buf, hRead, hElem⟩
          cases hlt : liveReg.target with
          | inputSurf _ _ | l2 | scratch _ =>
            exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
          | outputSurf a2 sp2 =>
            by_cases ha : a2 = out0.sect.addr
            · subst ha
              simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton,
                ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
              unfold regionDisjointFromWrite at hDisj
              simp only [hlt, targetsAlias, beq_self_eq_true, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
              exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt]; simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte]; rfl,
                hLivePresBuf y0 liveReg liveD liveT hLiveV hElem hDisj⟩
            · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton,
                beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead
              cases hRead
        | scratch scSz =>
          have hTgtEq : dst.target = .scratch scSz := hDstTgt.trans ht
          unfold ProgState.writeNeMatmulBuf at hWb
          rw [hTgtEq] at hWb; cases hWb
          simp only [ProgState.readBuf, ht, Except.ok.injEq] at hRead0; subst hRead0
          refine ⟨⟨y0, by simp [st1, hy0]⟩, rfl, fun _ => rfl,
            ⟨_, by dsimp only [st1, ProgState.readBuf], hWriteBufProps st.scratch hPrev⟩, ?_⟩
          intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
          apply regionMatches_poisonL2 hLiveV _ hStDisj
          rcases hLiveM with ⟨buf, hRead, hElem⟩
          cases hlt : liveReg.target with
          | inputSurf _ _ | outputSurf _ _ | l2 =>
            exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
          | scratch sc2 =>
            simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
            unfold regionDisjointFromWrite at hDisj
            simp only [hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.or_eq_true, decide_eq_true_eq] at hDisj
            exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt],
              hLivePresBuf st.scratch liveReg liveD liveT hLiveV hElem hDisj⟩
      rcases hStepEffects with ⟨hOuts1, hIn1, hOut1, ⟨buf1, hRead1, hPrev1⟩, hFrame1⟩
      have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
        refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
        have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
        exact ⟨hrv, tk, htk,
          hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hParentDisj vk rk dk nk hmk)
            (checkStageDisjointAll_elim hStageAll vk rk dk nk hmk), hrn⟩
      -- Preserve `aReg` and `bReg` from `loc` membership
      have hAM1 : RegionMatches st1 aReg { c := heads * totalM, h := 1, w := k } ta := by
        rw [List.mem_map] at hAMem
        rcases hAMem with ⟨⟨va, ra, da, na⟩, hma, heq⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hra, hda⟩; subst ra da
        exact hFrame1 aReg { c := heads * totalM, h := 1, w := k } ta hAV hAM
          (checkDisjointAll_elim hParentDisj va aReg { c := heads * totalM, h := 1, w := k } na hma)
          (checkStageDisjointAll_elim hStageAll va aReg { c := heads * totalM, h := 1, w := k } na hma)
      have hBM1 : RegionMatches st1 bReg { c := heads * k, h := 1, w := n } tb := by
        rw [List.mem_map] at hBMem
        rcases hBMem with ⟨⟨vb, rb, db, nb⟩, hmb, heq⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hrb, hdb⟩; subst rb db
        exact hFrame1 bReg { c := heads * k, h := 1, w := n } tb hBV hBM
          (checkDisjointAll_elim hParentDisj vb bReg { c := heads * k, h := 1, w := n } nb hmb)
          (checkStageDisjointAll_elim hStageAll vb bReg { c := heads * k, h := 1, w := n } nb hmb)
      obtain ⟨tsRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
        ih hInv1 hAM1 hBM1 hAV hBV hAMem hBMem hPartRest hRead1 hPrev1 hRestVal
      exact ⟨task :: tsRest, stFinal, bufF, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInvF, hReadF, hElemF, hInF.trans hIn1, fun hne => (hOutF hne).trans (hOut1 hne)⟩

theorem validateMatmulSlices_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg parentReg : MemRegion} {taskId nextTaskId : Nat}
    {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
    {st : ProgState} {forbidOutputSurf : Bool}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hAV : RegionValid aReg { c := heads * totalM, h := 1, w := k })
    (hBV : RegionValid bReg { c := heads * k, h := 1, w := n })
    (hAMem : (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hBMem : (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hPart : MatmulSlicePartition 0 totalM slices)
    (hVal : validateMatmulSlices info out0 totalTasks heads k n totalM scaleBits aReg bReg
      loc taskId slices tasks forbidOutputSurf = .ok (parentReg, nextTaskId, remTasks)) :
    let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
    let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
      let bi := outCh.val / totalM
      let row := outCh.val % totalM
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
      have hACh : bi * totalM + row < heads * totalM :=
        calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
          _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    RegionValid parentReg outDims ∧
    TensorNormed outDims fullOutT ∧
    ∃ tsConsumed stFinal,
      tasks = tsConsumed ++ remTasks ∧
      nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
      LiveStateMatch out0 vEnv loc stFinal ∧
      RegionMatches stFinal parentReg outDims fullOutT ∧
      stFinal.inputs = st.inputs ∧
      (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro outDims fullOutT
  unfold validateMatmulSlices at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 restSlices =>
    rcases s0 with ⟨sOut0, m0, mi0⟩
    cases tasks with
    | nil => cases hVal
    | cons task0 restTasks =>
      rcases hPart with ⟨hm0Eq, hmi1, hmi16, hBound, hPartRest⟩
      subst m0
      obtain ⟨_, _, hVal⟩ := except_bind_ok_dag hVal
      obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
      obtain ⟨_, hClsRaw, hVal⟩ := except_bind_ok_dag hVal
      have hCls : classifyTask task0 = .neMatmul := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
      obtain ⟨⟨dst0, stages0⟩, hRaw0, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
      obtain ⟨_, hDmaB, hVal⟩ := except_bind_ok_dag hVal
      have hDmaB := guardOk_ok_dag hDmaB
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
      have hDst0Dma : dst0.isL2 = false := hDmaB.1
      have hDst0NotL2 : dst0.target ≠ .l2 := fun hEq => by have := hDmaB.2; rw [hEq] at this; cases this
      obtain ⟨hNoOutF, hVal⟩ := guardForbidOutputSurf_ok
        (dst := { target := dst0.target, port := { layout := .chw, base := dst0.base, chanStride := 0, rowStride := 0 } })
        hVal
      obtain ⟨_, hSt0, hVal⟩ := except_bind_ok_dag hVal
      have hSt0 := guardOk_ok_dag hSt0
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSt0
      obtain ⟨_, hDisjAll, hVal⟩ := except_bind_ok_dag hVal
      obtain ⟨_, hStage0, hVal⟩ := except_bind_ok_dag hVal
      obtain ⟨⟨nextTaskId', remTasks'⟩, hRestVal, hPure⟩ := except_bind_ok_dag hVal
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨hParentEq, rfl, rfl⟩
      obtain ⟨hDst0PortV, hOutMatch0, _, stRaw0, hWb0, hStepRaw0⟩ :=
        validateDagNeMatmulRaw_sound ⟨hPos.1, by omega, hPos.2.2.1, hPos.2.2.2, hBound⟩
          hInv.1 hAM hBM hRaw0
      let st1 : ProgState := { stRaw0 with l2 := poisonRanges stRaw0.l2 stages0 }
      have hStep0 : Machine.stepTask hwx info totalTasks taskId task0 st = .ok st1 := by
        unfold Machine.stepTask
        simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hStepRaw0
      let rowBN := alignUp (2 * n) 64
      let parentPort : MemPort := { layout := .chw, base := dst0.base, chanStride := rowBN, rowStride := rowBN }
      have hParentV : RegionValid { target := dst0.target, port := parentPort } outDims :=
        ⟨Nat.mul_pos hPos.1 hPos.2.1, Nat.zero_lt_one, hPos.2.2.2,
          ⟨hDst0PortV.1, alignUp64_dvd _, alignUp64_dvd _, alignUp64_ge _, by simp [parentPort, outDims]⟩⟩
      have hSlice0InParent :
          dst0.base + dst0.extent heads mi0 n ≤ dst0.base + parentPort.extent outDims.c outDims.h outDims.w := by
        have hExtParent : parentPort.extent outDims.c outDims.h outDims.w = heads * totalM * rowBN := by
          unfold MemPort.extent
          simp only [parentPort, outDims, rowBN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          have hM64 : ((heads * totalM - 1) * alignUp (2 * n) 64) % 64 = 0 := by
            rw [Nat.mul_mod, alignUp64_dvd]; simp
          rw [alignUp64_add_mul64_mm _ _ hM64]
          have hPosTot : 0 < heads * totalM := Nat.mul_pos hPos.1 hPos.2.1
          cases hc : heads * totalM with | zero => omega | succ c' => simp [Nat.succ_mul, Nat.add_comm]
        have hExtSlice : dst0.extent heads mi0 n = (heads - 1) * (totalM * rowBN) + (mi0 - 1) * rowBN + rowBN := by
          unfold NeMatmulDstPort.extent
          simp only [hDst0Dma, Bool.false_eq_true, ↓reduceIte, rowBN]
          have h1 : (heads - 1) * dst0.nStride = (heads - 1) * (totalM * rowBN) := by
            rcases hSt0.2 with h1 | hEq
            · simp [h1]
            · rw [hEq]; rfl
          have h2 : (mi0 - 1) * dst0.mStride = (mi0 - 1) * rowBN := by
            rcases hSt0.1 with h1 | hEq
            · simp [h1]
            · rw [hEq]; rfl
          rw [h1, h2]
        rw [hExtParent, hExtSlice]
        have h1 : (heads - 1) * (totalM * rowBN) + totalM * rowBN = heads * totalM * rowBN := by
          rw [← Nat.mul_assoc, ← Nat.add_mul]
          congr 1
          cases hh : heads with | zero => omega | succ h' => simp [Nat.succ_mul]
        have h2 : ((mi0 - 1) + 1) * rowBN ≤ totalM * rowBN := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      -- Effects of slice 0
      have hSlice0Effects :
          (∃ y1, st1.outputs = #[(out0, y1)]) ∧
          st1.inputs = st.inputs ∧
          ((∀ a sp, dst0.target ≠ .outputSurf a sp) → st1.outputs = st.outputs) ∧
          (∃ buf1, st1.readBuf dst0.target = .ok buf1 ∧
            (∀ (bi : Fin heads) (row : Nat) (hrow : row < mi0) (hrowTot : row < totalM) (ni : Fin n),
              buf1.getD (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
                some (fullOutT ⟨bi.val * totalM + row, by
                  calc bi.val * totalM + row < bi.val * totalM + totalM := Nat.add_lt_add_left hrowTot _
                    _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni))) ∧
          (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
            regionDisjointFromWrite { target := dst0.target, port := parentPort } outDims liveReg liveD = true →
            (liveReg.target = .l2 →
              ∀ r ∈ stages0,
                r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
            RegionMatches st1 liveReg liveD liveT) := by
        let valFn0 : Nat → Nat → Nat → Option UInt16 := fun bi mi' ni => some (
          if h : bi < heads ∧ mi' < mi0 ∧ ni < n then
            have hACh : bi * totalM + (0 + mi') < heads * totalM :=
              calc bi * totalM + (0 + mi') < bi * totalM + totalM := Nat.add_lt_add_left (by omega) _
                _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
            evalNeMatmulCell k scaleBits
              (fun ki => if hki : ki < k then ta ⟨bi * totalM + (0 + mi'), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
              (fun ki => if hki : ki < k then
                have hBCh : bi * k + ki < heads * k :=
                  calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                    _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * k := Nat.mul_le_mul_right k h.1
                tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩
              else 0x0000)
          else 0x0000)
        have hRow0 : ∀ (buf : Surface UInt16) (bi : Fin heads) (row : Nat) (hrow : row < mi0)
            (hrowTot : row < totalM) (ni : Fin n),
            (writeNeMatmulDstRegion buf dst0 heads mi0 n (dst0.extent heads mi0 n) valFn0).getD
              (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
              some (fullOutT ⟨bi.val * totalM + row, by
                calc bi.val * totalM + row < bi.val * totalM + totalM := Nat.add_lt_add_left hrowTot _
                  _ = (bi.val + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * totalM := Nat.mul_le_mul_right totalM bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni) := by
          intro buf bi row hrow hrowTot ni
          have hOffEq : parentPort.offset (bi.val * totalM + row) 0 ni.val =
              dst0.offset bi.val row ni.val := by
            unfold MemPort.offset NeMatmulDstPort.offset
            simp only [parentPort, Nat.zero_mul, Nat.add_zero]
            have h1 : bi.val * dst0.nStride = bi.val * (totalM * rowBN) := by
              rcases hSt0.2 with h1 | hEq
              · have : bi.val = 0 := by omega
                simp [this]
              · rw [hEq]; rfl
            have h2 : row * dst0.mStride = row * rowBN := by
              rcases hSt0.1 with h1 | hEq
              · have : row = 0 := by omega
                simp [this]
              · rw [hEq]; rfl
            rw [h1, h2, Nat.add_mul, Nat.mul_assoc]; omega
          rw [hOffEq, read_writeNeMatmulDstRegion_same buf hDst0PortV bi.isLt hrow ni.isLt]
          have hDivT : (bi.val * totalM + row) / totalM = bi.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos.2.1, Nat.div_eq_of_lt hrowTot, Nat.zero_add]
          have hModT : (bi.val * totalM + row) % totalM = row := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrowTot]
          simp only [valFn0, bi.isLt, hrow, ni.isLt, and_self, ↓reduceDIte, fullOutT, hDivT, hModT, Nat.zero_add]
        have hLive0 : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims)
            (liveT : Tensor UInt16 liveD),
            RegionValid liveReg liveD →
            (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
              buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
            (dst0.base + parentPort.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
              liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dst0.base) →
            ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
              (writeNeMatmulDstRegion buf dst0 heads mi0 n (dst0.extent heads mi0 n) valFn0).getD
                (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
          intro buf liveReg liveD liveT hLiveV hElem hRange ch r col
          have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
          have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
          have hDisjB : liveReg.port.offset ch.val r.val col.val < dst0.base ∨
              dst0.base + dst0.extent heads mi0 n ≤ liveReg.port.offset ch.val r.val col.val := by omega
          rw [read_writeNeMatmulDstRegion_disjoint buf hDst0PortV hbEv hDisjB]
          exact hElem ch r col
        rcases hInv.1 with ⟨y0, hy0⟩
        cases ht : dst0.target with
        | inputSurf a sp => exact absurd ht (hDst0PortV.2.1 a sp)
        | l2 => exact absurd ht hDst0NotL2
        | outputSurf addr sp =>
          simp only [ht, beq_iff_eq] at hOutMatch0; subst hOutMatch0
          have hAny : (#[(out0, y0)] : Array (ValidatedSurface × Surface UInt16)).any
              (fun p => p.1.sect.addr == out0.sect.addr) = true := by simp
          unfold ProgState.writeNeMatmulBuf at hWb0
          rw [ht, hy0] at hWb0; dsimp only at hWb0
          rw [hAny] at hWb0
          simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, Except.ok.injEq] at hWb0
          subst hWb0
          refine ⟨⟨_, rfl⟩, rfl, fun hne => absurd rfl (hne _ _),
            ⟨_, by dsimp only [st1, ProgState.readBuf]; simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte]; rfl, hRow0 y0⟩, ?_⟩
          intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
          apply regionMatches_poisonL2 hLiveV _ hStDisj
          rcases hLiveM with ⟨buf, hRead, hElem⟩
          cases hlt : liveReg.target with
          | inputSurf _ _ | l2 | scratch _ =>
            exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
          | outputSurf a2 sp2 =>
            by_cases ha : a2 = out0.sect.addr
            · subst ha
              simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton,
                ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
              unfold regionDisjointFromWrite at hDisj
              simp only [hlt, targetsAlias, beq_self_eq_true, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
              exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt]; simp only [beq_self_eq_true, Array.find?_singleton, ↓reduceIte]; rfl,
                hLive0 y0 liveReg liveD liveT hLiveV hElem hDisj⟩
            · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton,
                beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead
              cases hRead
        | scratch scSz =>
          unfold ProgState.writeNeMatmulBuf at hWb0
          rw [ht] at hWb0; cases hWb0
          refine ⟨⟨y0, by simp [st1, hy0]⟩, rfl, fun _ => rfl,
            ⟨_, by dsimp only [st1, ProgState.readBuf], hRow0 st.scratch⟩, ?_⟩
          intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
          apply regionMatches_poisonL2 hLiveV _ hStDisj
          rcases hLiveM with ⟨buf, hRead, hElem⟩
          cases hlt : liveReg.target with
          | inputSurf _ _ | outputSurf _ _ | l2 =>
            exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
          | scratch sc2 =>
            simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
            unfold regionDisjointFromWrite at hDisj
            simp only [hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.or_eq_true, decide_eq_true_eq] at hDisj
            exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt],
              hLive0 st.scratch liveReg liveD liveT hLiveV hElem hDisj⟩
      rcases hSlice0Effects with ⟨hOuts1, hIn1, hOut1, ⟨buf1, hRead1, hPrev1⟩, hFrame1⟩
      have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
        refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
        have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
        exact ⟨hrv, tk, htk,
          hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hmk)
            (checkStageDisjointAll_elim hStage0 vk rk dk nk hmk), hrn⟩
      have hAM1 : RegionMatches st1 aReg { c := heads * totalM, h := 1, w := k } ta := by
        rw [List.mem_map] at hAMem
        rcases hAMem with ⟨⟨va, ra, da, na⟩, hma, heq⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hra, hda⟩; subst ra da
        exact hFrame1 aReg { c := heads * totalM, h := 1, w := k } ta hAV hAM
          (checkDisjointAll_elim hDisjAll va aReg { c := heads * totalM, h := 1, w := k } na hma)
          (checkStageDisjointAll_elim hStage0 va aReg { c := heads * totalM, h := 1, w := k } na hma)
      have hBM1 : RegionMatches st1 bReg { c := heads * k, h := 1, w := n } tb := by
        rw [List.mem_map] at hBMem
        rcases hBMem with ⟨⟨vb, rb, db, nb⟩, hmb, heq⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hrb, hdb⟩; subst rb db
        exact hFrame1 bReg { c := heads * k, h := 1, w := n } tb hBV hBM
          (checkDisjointAll_elim hDisjAll vb bReg { c := heads * k, h := 1, w := n } nb hmb)
          (checkStageDisjointAll_elim hStage0 vb bReg { c := heads * k, h := 1, w := n } nb hmb)
      obtain ⟨tsRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
        validateMatmulSlicesRest_sound (hwx := hwx) (taskId0 := taskId) hPos hDst0NotL2 hDst0PortV.2.1
          hDisjAll hInv1 hAM1 hBM1 hAV hBV hAMem hBMem (by simpa using hPartRest) hRead1 hPrev1 hRestVal
      have hOutNorm : TensorNormed outDims fullOutT := fun _ _ _ => neNorm_evalNeMatmulCell _ _ _ _
      rw [← hParentEq]
      refine ⟨hParentV, hOutNorm, task0 :: tsRest, stFinal, by simp [hTasksRest],
        by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest,
        hInvF, ⟨bufF, hReadF, hElemF⟩, hInF.trans hIn1,
        fun hF => (hOutF (hNoOutF hF)).trans (hOut1 (hNoOutF hF))⟩

end Vane.Proofs.V2
