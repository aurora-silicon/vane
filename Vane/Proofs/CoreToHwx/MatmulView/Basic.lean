module

public import Vane.Backend.ValidateCoreToAne
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers

public section

/-!
# CoreIR → `DagAneNode` Semantic Equivalence — Basic (`Vane.Proofs.CoreToHwx.MatmulView.Basic`)

Local arithmetic, `neNorm`, and permutation helpers; decidable matcher specifications
(`matchesCore*_spec`); and `CoreNodeSatisfied` predicates for the five new node
constructors. First submodule of `Vane.Proofs.CoreToHwx.MatmulView`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.IR
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Local Arithmetic, `neNorm`, and Permutation Helpers
-- ============================================================================

private theorem nat_lt_of_ble {a b : Nat} (h : (a + 1).ble b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

theorem div_mul_decomp {x r c ci : Nat} (hr : 0 < r) (hci : ci < c) :
    (x * c + ci) / (r * c) = x / r ∧ (x * c + ci) % (r * c) = (x % r) * c + ci := by
  have h1 : x * c + ci = (x / r) * (r * c) + ((x % r) * c + ci) := by
    have hrec : x / r * r + x % r = x := by rw [Nat.mul_comm, Nat.div_add_mod]
    calc x * c + ci = (x / r * r + x % r) * c + ci := by rw [hrec]
      _ = x / r * (r * c) + (x % r * c + ci) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hlt := mul_add_lt_mul (Nat.mod_lt x hr) hci
  rw [h1]
  exact ⟨mul_add_div hlt, mul_add_mod hlt⟩

theorem tensorVal_eq_of_dims {d1 d2 : TensorDims} {tv : TensorVal UInt16}
    (hd : d1 = d2) (h1 : logicalToDims? tv.shape = some d1) (h2 : logicalToDims? tv.shape = some d2)
    {ch1 : Fin d1.c} {r1 : Fin d1.h} {col1 : Fin d1.w}
    {ch2 : Fin d2.c} {r2 : Fin d2.h} {col2 : Fin d2.w}
    (hc : ch1.val = ch2.val) (hr : r1.val = r2.val) (hw : col1.val = col2.val) :
    tensorValToTensorLogical d1 tv h1 ch1 r1 col1 = tensorValToTensorLogical d2 tv h2 ch2 r2 col2 := by
  subst hd
  cases Fin.ext hc; cases Fin.ext hr; cases Fin.ext hw
  rfl

theorem neNorm_idem_mv (u : UInt16) : neNorm (neNorm u) = neNorm u :=
  neNorm_idem u

private theorem lt4_ne0 {n : Nat} (h : n < 4) (h0 : 0 ≠ n) : n = 1 ∨ n = 2 ∨ n = 3 := by
  rcases n with _ | (_ | (_ | (_ | n)))
  · exact absurd rfl h0
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

theorem validPerm4_cases_mv {perm : Array Nat}
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true) :
    perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
    perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1] := by
  rcases perm with ⟨l⟩
  cases l with | nil => cases hSz | cons a l1 =>
  cases l1 with | nil => cases hSz | cons b l2 =>
  cases l2 with | nil => cases hSz | cons c l3 =>
  cases l3 with | nil => cases hSz | cons d l4 =>
  cases l4 with | cons _ _ => cases hSz | nil =>
  have ha0 : a = 0 := h0
  subst ha0
  simp only [isValidPerm, Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hV
  have hb : b < 4 := hV.1 1 (nat_lt_of_ble rfl)
  have hc : c < 4 := hV.1 2 (nat_lt_of_ble rfl)
  have hd : d < 4 := hV.1 3 (nat_lt_of_ble rfl)
  have hnd := hV.2
  simp only [listNodupB, List.elem_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
    decide_false, Bool.not_false, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_or] at hnd
  rcases hnd with ⟨⟨h0b, h0c, h0d⟩, ⟨hbc, hbd⟩, hcd⟩
  rcases lt4_ne0 hb h0b with rfl | rfl | rfl <;> rcases lt4_ne0 hc h0c with rfl | rfl | rfl <;>
    rcases lt4_ne0 hd h0d with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem transposeReadCoord_eq_of_axisEquiv
    {inDims : TensorDims} {p1 p2 : Array Nat} {ch r col ax : Nat}
    (h1 : dimAt inDims (p1.getD 1 0) = dimAt inDims (p2.getD 1 0) ∧ (dimAt inDims (p1.getD 1 0) ≤ 1 ∨ p1.getD 1 0 = p2.getD 1 0))
    (h2 : dimAt inDims (p1.getD 2 0) = dimAt inDims (p2.getD 2 0) ∧ (dimAt inDims (p1.getD 2 0) ≤ 1 ∨ p1.getD 2 0 = p2.getD 2 0))
    (h3 : dimAt inDims (p1.getD 3 0) = dimAt inDims (p2.getD 3 0) ∧ (dimAt inDims (p1.getD 3 0) ≤ 1 ∨ p1.getD 3 0 = p2.getD 3 0))
    (hch : ch < dimAt inDims (p1.getD 1 0)) (hr : r < dimAt inDims (p1.getD 2 0)) (hcol : col < dimAt inDims (p1.getD 3 0)) :
    transposeReadCoord p1 ch r col ax = transposeReadCoord p2 ch r col ax := by
  have step : ∀ {a b val : Nat},
      dimAt inDims a = dimAt inDims b → (dimAt inDims a ≤ 1 ∨ a = b) → val < dimAt inDims a →
      (dimAt inDims ax ≤ 1 → (a = ax → val = 0) ∧ (b = ax → val = 0)) ∧
      (¬ dimAt inDims ax ≤ 1 → (a == ax) = (b == ax)) := fun hd hor hlt =>
    ⟨fun hax => ⟨fun ha => Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hlt (ha ▸ hax)),
      fun hb => Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le (hd ▸ hlt) (hb ▸ hax))⟩, fun hgt => by
      rcases hor with hle | rfl
      · rw [beq_false_of_ne (fun h => hgt (by rw [← h]; exact hle)),
            beq_false_of_ne (fun h => hgt (by rw [← h, ← hd]; exact hle))]
      · rfl⟩
  have s1 := step h1.1 h1.2 hch; have s2 := step h2.1 h2.2 hr; have s3 := step h3.1 h3.2 hcol
  unfold transposeReadCoord
  by_cases hax : dimAt inDims ax ≤ 1
  · have z : ∀ {x1 x2 x3 : Bool}, (x1 = true → ch = 0) → (x2 = true → r = 0) → (x3 = true → col = 0) →
        (if x1 = true then ch else if x2 = true then r else if x3 = true then col else 0) = 0 := by
      intro x1 x2 x3 f1 f2 f3
      cases x1 with | true => exact f1 rfl | false =>
        cases x2 with | true => exact f2 rfl | false => cases x3 with | true => exact f3 rfl | false => rfl
    rw [z (fun h => (s1.1 hax).1 (beq_iff_eq.mp h)) (fun h => (s2.1 hax).1 (beq_iff_eq.mp h)) (fun h => (s3.1 hax).1 (beq_iff_eq.mp h)),
        z (fun h => (s1.1 hax).2 (beq_iff_eq.mp h)) (fun h => (s2.1 hax).2 (beq_iff_eq.mp h)) (fun h => (s3.1 hax).2 (beq_iff_eq.mp h))]
  · rw [s1.2 hax, s2.2 hax, s3.2 hax]

theorem permsEquivOnDims_transposeReadCoord
    {inDims outDims : TensorDims} {p1 p2 : Array Nat}
    (hEq : permsEquivOnDims inDims p1 p2 = true)
    (hOutC : outDims.c = dimAt inDims p1[1]!)
    (hOutH : outDims.h = dimAt inDims p1[2]!)
    (hOutW : outDims.w = dimAt inDims p1[3]!)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    transposeReadCoord p1 ch.val r.val col.val 1 = transposeReadCoord p2 ch.val r.val col.val 1 ∧
    transposeReadCoord p1 ch.val r.val col.val 2 = transposeReadCoord p2 ch.val r.val col.val 2 ∧
    transposeReadCoord p1 ch.val r.val col.val 3 = transposeReadCoord p2 ch.val r.val col.val 3 := by
  unfold permsEquivOnDims at hEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    Bool.or_eq_true, decide_eq_true_eq] at hEq
  rcases hEq with ⟨_, hA1, hA2, hA3⟩
  rw [Array.getElem!_eq_getD] at hOutC hOutH hOutW
  exact ⟨transposeReadCoord_eq_of_axisEquiv hA1 hA2 hA3 (hOutC ▸ ch.isLt) (hOutH ▸ r.isLt) (hOutW ▸ col.isLt),
         transposeReadCoord_eq_of_axisEquiv hA1 hA2 hA3 (hOutC ▸ ch.isLt) (hOutH ▸ r.isLt) (hOutW ▸ col.isLt),
         transposeReadCoord_eq_of_axisEquiv hA1 hA2 hA3 (hOutC ▸ ch.isLt) (hOutH ▸ r.isLt) (hOutW ▸ col.isLt)⟩

-- ============================================================================
-- 2. Matcher Specifications (`matchesCore*_spec`)
-- ============================================================================

theorem matchesCoreReshape_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aApplyNorm : Bool} {cn : DagAneNode}
    (h : matchesCoreReshape rel aIn aInDims aOutDims aApplyNorm cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .reshape cIn cn.outId aInDims aOutDims aApplyNorm := by
  cases cn with
  | reshape cIn' _ _ _ _ =>
    unfold matchesCoreReshape at h; dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩; rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod]; exact ⟨cIn', hInRel, rfl⟩
  | _ => cases h

theorem matchesCoreTranspose_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aPerm : Array Nat} {cn : DagAneNode}
    (h : matchesCoreTranspose rel aIn aInDims aOutDims aPerm cn = true) :
    ∃ cIn cPerm, isRelated rel aIn cIn = true ∧
      permsEquivOnDims aInDims aPerm cPerm = true ∧
      cn = .transpose cIn cn.outId aInDims aOutDims cPerm := by
  cases cn with
  | transpose cIn' _ _ _ cPerm =>
    unfold matchesCoreTranspose at h; dsimp only at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hpEq⟩; rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod]; exact ⟨cIn', cPerm, hInRel, hpEq, rfl⟩
  | _ => cases h

theorem matchesCoreMatmulTr_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aHeads aRows aCols : Nat} {cn : DagAneNode}
    (h : matchesCoreMatmulTr rel aIn aHeads aRows aCols cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .matmulTr cIn cn.outId aHeads aRows aCols := by
  cases cn with
  | matmulTr cIn' _ _ _ _ =>
    unfold matchesCoreMatmulTr at h; dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hInRel, rfl⟩, rfl⟩, rfl⟩; exact ⟨cIn', hInRel, rfl⟩
  | _ => cases h

theorem matchesCoreNeMatmul_spec {rel : List (ValueId × ValueId)} {aA aB : ValueId}
    {aHeads aM aK aN aM0 aTotalM : Nat} {aScaleBits : UInt16} {cn : DagAneNode}
    (h : matchesCoreNeMatmul rel aA aB aHeads aM aK aN aM0 aTotalM aScaleBits cn = true) :
    ∃ cA cB, isRelated rel aA cA = true ∧ isRelated rel aB cB = true ∧
      cn = .neMatmul cA cB cn.outId aHeads aM aK aN aM0 aTotalM aScaleBits := by
  cases cn with
  | neMatmul cA' cB' _ _ _ _ _ _ _ _ =>
    unfold matchesCoreNeMatmul at h; dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hARel, hBRel⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cA', cB', hARel, hBRel, rfl⟩
  | _ => cases h

theorem matchesCoreMatmulJoin_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aHeads aTotalM aN : Nat} {aSliceMs : List Nat} {cn : DagAneNode}
    (h : matchesCoreMatmulJoin rel aInIds aHeads aTotalM aN aSliceMs cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .matmulJoin cInIds cn.outId aHeads aTotalM aN aSliceMs := by
  cases cn with
  | matmulJoin cInIds _ _ _ _ _ =>
    unfold matchesCoreMatmulJoin at h; dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hAllR, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨cInIds, hAllR, rfl⟩
  | _ => cases h

-- ============================================================================
-- 3. `CoreNodeSatisfied` Predicates for the 5 New Node Constructors
-- ============================================================================

theorem tensorValToTensorLogical_tensorToTensorVal (d : TensorDims)
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (t : Tensor UInt16 d) :
    tensorValToTensorLogical d (tensorToTensorVal d t) (logicalToDims_of_4D hPos) = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

@[expose] def CoreMatmulJoinInputs (cEnv : Env UInt16) (heads n : Nat) :
    List ValueId → List Nat → List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n }) → Prop
  | [], [], [] => True
  | v :: vs, mi :: ms, ⟨mi', t⟩ :: ts =>
    mi' = mi ∧
    (∃ (tVal : TensorVal UInt16) (hsh : logicalToDims? tVal.shape = some { c := heads * mi', h := 1, w := n }),
      cEnv v = some tVal ∧
      ∀ ch r col, t ch r col = tensorValToTensorLogical { c := heads * mi', h := 1, w := n } tVal hsh ch r col) ∧
    CoreMatmulJoinInputs cEnv heads n vs ms ts
  | _, _, _ => False

theorem coreMatmulJoinInputs_of_agree {cEnv1 cEnv2 : Env UInt16} {heads n : Nat} :
    ∀ {vs : List ValueId} {ms : List Nat}
      {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      CoreMatmulJoinInputs cEnv1 heads n vs ms ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreMatmulJoinInputs cEnv2 heads n vs ms ts := by
  intro vs
  induction vs with
  | nil => intro ms ts h _; cases ms with | cons _ _ => exact False.elim h | nil => cases ts with | nil => trivial | cons _ _ => exact False.elim h
  | cons v vs ih =>
    intro ms ts h hAgree
    cases ms with | nil => exact False.elim h | cons mi ms =>
    cases ts with | nil => exact False.elim h | cons elem ts =>
    rcases elem with ⟨mi', t⟩; rcases h with ⟨hmi, ⟨tVal, hsh, h1, heq⟩, hrest⟩
    exact ⟨hmi, ⟨tVal, hsh, (hAgree v List.mem_cons_self).trans h1, heq⟩,
      ih hrest (fun w hw => hAgree w (List.mem_cons_of_mem _ hw))⟩

theorem evalMatmulJoinPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : ∀ aVid cVid, isRelated rel aVid cVid = true →
      ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
        ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some d),
          cEnvFinal cVid = some cVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            t ch r col = tensorValToTensorLogical d cVal hsh ch r col) :
    ∀ {heads n : Nat} {aInIds cInIds : List ValueId} {sliceMs : List Nat}
      {tsA tsC : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      allRelated rel aInIds cInIds = true →
      lookupDagMatmulJoinInputs vEnv heads n aInIds sliceMs = some tsA →
      CoreMatmulJoinInputs cEnvFinal heads n cInIds sliceMs tsC →
      ∀ bi row (ni : Fin n),
        evalMatmulJoinPixel heads n tsA bi row ni = evalMatmulJoinPixel heads n tsC bi row ni := by
  intro heads n aInIds
  induction aInIds with
  | nil =>
    intro cInIds sliceMs tsA tsC hAllR hLuA hCmi bi row ni
    cases cInIds with | cons _ _ => cases hAllR | nil =>
    cases sliceMs with | cons _ _ => cases hLuA | nil =>
    cases hLuA; cases tsC with | nil => rfl | cons _ _ => exact False.elim hCmi
  | cons a as ih =>
    intro cInIds sliceMs tsA tsC hAllR hLuA hCmi bi row ni
    cases cInIds with | nil => cases hAllR | cons c cs =>
    cases sliceMs with | nil => cases hLuA | cons mi ms =>
    unfold allRelated at hAllR; simp only [Bool.and_eq_true] at hAllR
    unfold lookupDagMatmulJoinInputs at hLuA
    cases hLu0 : lookupDagVal vEnv a with | none => rw [hLu0] at hLuA; cases hLuA | some val0 =>
    rcases val0 with ⟨dA0, tA0⟩
    cases hLuRest : lookupDagMatmulJoinInputs vEnv heads n as ms with
    | none => rw [hLu0, hLuRest] at hLuA; cases hLuA
    | some tsARest =>
      simp only [hLu0, hLuRest] at hLuA
      rcases option_dite_some hLuA with ⟨hCond0, hLuA⟩
      subst hCond0; cases hLuA
      cases tsC with | nil => exact False.elim hCmi | cons elemC tsCRest =>
      rcases elemC with ⟨miC, tC0⟩
      rcases hCmi with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCmiRest⟩
      obtain ⟨cVal0', hsh0', hcEnv0', htA0Eq⟩ := hRel a c hAllR.1 { c := heads * miC, h := 1, w := n } tA0 hLu0
      obtain rfl := some_eq_of_eq_some hcEnv0' hcEnv0
      unfold evalMatmulJoinPixel
      by_cases hc : row < miC ∧ bi < heads
      · simp only [hc, and_self, ↓reduceDIte]
        have hIdx := mul_add_lt_mul hc.2 hc.1
        rw [htA0Eq ⟨bi * miC + row, hIdx⟩ ⟨0, Nat.zero_lt_one⟩ ni, htC0Eq ⟨bi * miC + row, hIdx⟩ ⟨0, Nat.zero_lt_one⟩ ni]
      · simp only [hc, ↓reduceDIte]; exact ih hAllR.2 hLuRest hCmiRest bi (row - miC) ni

@[expose] def ReshapeSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId)
    (inDims outDims : TensorDims) (applyNorm : Bool) : Prop :=
  ∃ (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (txVal tyVal : TensorVal UInt16)
    (hx : logicalToDims? txVal.shape = some inDims)
    (hy : logicalToDims? tyVal.shape = some outDims),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let inHw := inDims.h * inDims.w
      have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
      have hFlatLt : flat < inDims.c * inHw := by
        have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
            (Nat.succ_mul ch.val outDims.h ▸ Nat.mul_le_mul_right outDims.h ch.isLt)
        have hB : flat < outDims.c * outDims.h * outDims.w :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _)
            (Nat.succ_mul _ outDims.w ▸ Nat.mul_le_mul_right outDims.w hA)
        exact (Nat.mul_assoc ..).symm ▸ hCount ▸ hB
      let v := tensorValToTensorLogical inDims txVal hx
        ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      tensorValToTensorLogical outDims tyVal hy ch r col = if applyNorm then neNorm v else v

@[expose] def TransposeSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId)
    (inDims outDims : TensorDims) (perm : Array Nat) : Prop :=
  ∃ (txVal tyVal : TensorVal UInt16)
    (hx : logicalToDims? txVal.shape = some inDims)
    (hy : logicalToDims? tyVal.shape = some outDims),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      tensorValToTensorLogical outDims tyVal hy ch r col =
        if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
          tensorValToTensorLogical inDims txVal hx ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
        else 0x0000

@[expose] def MatmulTrSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId) (heads rows cols : Nat) : Prop :=
  ∃ (hPos : 0 < heads ∧ 0 < rows ∧ 0 < cols)
    (txVal tyVal : TensorVal UInt16)
    (hx : logicalToDims? txVal.shape = some { c := heads * rows, h := 1, w := cols })
    (hy : logicalToDims? tyVal.shape = some { c := heads * cols, h := 1, w := rows }),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (outCh : Fin (heads * cols)) (r : Fin 1) (outW : Fin rows),
      let bi := outCh.val / cols
      let ci := outCh.val % cols
      let ri := outW.val
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads cols ▸ (outCh.isLt : outCh.val < heads * cols))
      have hci : ci < cols := Nat.mod_lt _ hPos.2.2
      have hri : ri < rows := outW.isLt
      have hInCh : bi * rows + ri < heads * rows :=
        calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
          _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
      tensorValToTensorLogical { c := heads * cols, h := 1, w := rows } tyVal hy outCh r outW =
        neNorm (tensorValToTensorLogical { c := heads * rows, h := 1, w := cols } txVal hx
          ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)

@[expose] def NeMatmulSatisfied (cEnv : Env UInt16) (cA cB cOut : ValueId)
    (heads m k n m0 totalM : Nat) (scaleBits : UInt16) : Prop :=
  ∃ (hPos : 0 < heads ∧ 0 < m ∧ m0 + m ≤ totalM)
    (taVal tbVal tyVal : TensorVal UInt16)
    (ha : logicalToDims? taVal.shape = some { c := heads * totalM, h := 1, w := k })
    (hb : logicalToDims? tbVal.shape = some { c := heads * k, h := 1, w := n })
    (hy : logicalToDims? tyVal.shape = some { c := heads * m, h := 1, w := n }),
    cEnv cA = some taVal ∧
    cEnv cB = some tbVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
      let bi := outCh.val / m
      let mi := outCh.val % m
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ (outCh.isLt : outCh.val < heads * m))
      have hmi : mi < m := Nat.mod_lt _ hPos.2.1
      have hm0mi : m0 + mi < totalM := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmi m0) hPos.2.2
      have hACh : bi * totalM + (m0 + mi) < heads * totalM :=
        calc bi * totalM + (m0 + mi) < bi * totalM + totalM := Nat.add_lt_add_left hm0mi _
          _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
      tensorValToTensorLogical { c := heads * m, h := 1, w := n } tyVal hy outCh r ni =
        evalNeMatmulCell k scaleBits
          (fun ki =>
            if hki : ki < k then
              tensorValToTensorLogical { c := heads * totalM, h := 1, w := k } taVal ha
                ⟨bi * totalM + (m0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩
            else 0x0000)
          (fun ki =>
            if hki : ki < k then
              have hBCh : bi * k + ki < heads * k :=
                calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                  _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k hbi
              tensorValToTensorLogical { c := heads * k, h := 1, w := n } tbVal hb
                ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
            else 0x0000)

@[expose] def MatmulJoinSatisfied (cEnv : Env UInt16) (cInIds : List ValueId) (cOut : ValueId)
    (heads totalM n : Nat) (sliceMs : List Nat) : Prop :=
  ∃ (_hTotPos : 0 < totalM)
    (tyVal : TensorVal UInt16)
    (hy : logicalToDims? tyVal.shape = some { c := heads * totalM, h := 1, w := n })
    (ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })),
    cEnv cOut = some tyVal ∧
    CoreMatmulJoinInputs cEnv heads n cInIds sliceMs ts ∧
    ∀ (outCh : Fin (heads * totalM)) (r : Fin 1) (ni : Fin n),
      tensorValToTensorLogical { c := heads * totalM, h := 1, w := n } tyVal hy outCh r ni =
        evalMatmulJoinPixel heads n ts (outCh.val / totalM) (outCh.val % totalM) ni


end Vane.Proofs
