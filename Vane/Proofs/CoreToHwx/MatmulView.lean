module

public import Vane.Backend.ValidateCoreToAne
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers

public section

/-!
# CoreIR → `DagAneNode` Semantic Equivalence & Matcher Specs for `reshape`, `transpose`, `matmul`

Helper submodule for `Vane.Proofs.CoreToHwx` proving:
1. Decidable matcher specifications: `matchesCoreReshape_spec`, `matchesCoreTranspose_spec`,
   `matchesCoreMatmulTr_spec`, `matchesCoreNeMatmul_spec`, `matchesCoreMatmulJoin_spec`.
2. `permsEquivOnDims` soundness (`permsEquivOnDims_transposeReadCoord`).
3. Pure semantic equivalence of `evalReshape`, `evalTranspose`, and `evalCoreMatmulVal`
   (both 4D and head-stacked modes, optional `packA`/`packB`, `trA`/`trB`, single-slice or
   multi-slice `buildMatmulSliceNodes` + `matmulJoin`, optional `unpack`) against the extracted
   `DagAneNode` sequence from `buildCoreMatmulDagNodes`.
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

private theorem div_mul_decomp {x r c ci : Nat} (hr : 0 < r) (hci : ci < c) :
    (x * c + ci) / (r * c) = x / r ∧ (x * c + ci) % (r * c) = (x % r) * c + ci := by
  have h1 : x * c + ci = (x / r) * (r * c) + ((x % r) * c + ci) := by
    have hrec : x / r * r + x % r = x := by rw [Nat.mul_comm, Nat.div_add_mod]
    calc x * c + ci = (x / r * r + x % r) * c + ci := by rw [hrec]
      _ = x / r * (r * c) + (x % r * c + ci) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hlt := mul_add_lt_mul (Nat.mod_lt x hr) hci
  rw [h1]
  exact ⟨mul_add_div hlt, mul_add_mod hlt⟩

private theorem tensorVal_eq_of_dims {d1 d2 : TensorDims} {tv : TensorVal UInt16}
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

-- ============================================================================
-- 4. Semantic Equivalence of `evalReshape` and `evalTranspose`
-- ============================================================================

theorem flatIdx4D_recomb (d : TensorDims) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    {flat : Nat} (hLt : flat < d.c * (d.h * d.w)) :
    flatIdx4D d (flat / (d.h * d.w)) ((flat % (d.h * d.w)) / d.w) ((flat % (d.h * d.w)) % d.w) = flat := by
  have _ := hPos; have _ := hLt
  unfold flatIdx4D
  rw [Nat.add_assoc, Nat.mul_comm ((flat % (d.h * d.w)) / d.w) d.w, Nat.div_add_mod,
    Nat.mul_comm (flat / (d.h * d.w)) (d.h * d.w), Nat.div_add_mod]

theorem evalReshape_pixel_eq
    {inDims outDims : TensorDims} {targetShape : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hx : logicalToDims? txVal.shape = some inDims)
    (hy : logicalToDims? tyVal.shape = some outDims)
    (hEv : evalReshape targetShape txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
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
    tensorValToTensorLogical outDims tyVal hy ch r col =
      tensorValToTensorLogical inDims txVal hx
        ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩ := by
  unfold evalReshape at hEv
  rcases option_dite_some hEv with ⟨_, hEv⟩
  rcases option_ite_some_none hEv with ⟨_, hEv⟩
  cases hEv
  dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext; dsimp only
  have hFlatEq : flatIdx4D outDims ch.val r.val col.val = (ch.val * outDims.h + r.val) * outDims.w + col.val := by
    unfold flatIdx4D; rw [Nat.add_mul, Nat.mul_assoc]
  have hFlatLt : (ch.val * outDims.h + r.val) * outDims.w + col.val < inDims.c * (inDims.h * inDims.w) := by
    rw [← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt
  rw [hFlatEq, flatIdx4D_recomb inDims hInPos hFlatLt]

private theorem unflatten_cons {d : Nat} {ds : List Nat} {i rem : Nat} (hrem : rem < shapeProd ds) :
    unflatten (d :: ds) (i * shapeProd ds + rem) = i :: unflatten ds rem := by
  simp only [unflatten, mul_add_div hrem, mul_add_mod hrem]
private theorem unflatten_singleton (d i : Nat) : unflatten [d] i = [i] := by simp only [unflatten, shapeProd, Nat.div_one]
private theorem unflatten_flatIdx4D_mv (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have h1 : r.val * d.w + col.val < d.h * (d.w * 1) := by rw [Nat.mul_one]; exact mul_add_lt_mul r.isLt col.isLt
  have h2 : ch.val * (d.h * d.w) + (r.val * d.w + col.val) < d.c * (d.h * (d.w * 1)) := by
    rw [Nat.mul_one]; exact mul_add_lt_mul ch.isLt (mul_add_lt_mul r.isLt col.isLt)
  rw [show flatIdx4D d ch.val r.val col.val = 0 * shapeProd [d.c, d.h, d.w] + (ch.val * (d.h * d.w) + (r.val * d.w + col.val)) by
    simp only [flatIdx4D, Nat.zero_mul, Nat.zero_add, Nat.add_assoc],
    unflatten_cons h2, show ch.val * (d.h * d.w) = ch.val * shapeProd [d.h, d.w] by simp only [shapeProd, Nat.mul_one],
    unflatten_cons h1, show r.val * d.w = r.val * shapeProd [d.w] by simp only [shapeProd, Nat.mul_one],
    unflatten_cons (by simp only [shapeProd, Nat.mul_one]; exact col.isLt), unflatten_singleton]

theorem unflatten_flatIdx4D_3d_mv {h0 r0 c0 : Nat} (bi : Fin h0) (ri : Fin r0) (ci : Fin c0) :
    unflatten [h0, r0, c0] (flatIdx4D { c := h0 * r0, h := 1, w := c0 } (bi.val * r0 + ri.val) 0 ci.val) =
      [bi.val, ri.val, ci.val] := by
  have h1 : ri.val * c0 + ci.val < r0 * (c0 * 1) := by rw [Nat.mul_one]; exact mul_add_lt_mul ri.isLt ci.isLt
  rw [show flatIdx4D { c := h0 * r0, h := 1, w := c0 } (bi.val * r0 + ri.val) 0 ci.val =
      bi.val * shapeProd [r0, c0] + (ri.val * c0 + ci.val) by
    simp only [flatIdx4D, shapeProd, Nat.one_mul, Nat.zero_mul, Nat.mul_one, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc],
    unflatten_cons h1, show ri.val * c0 = ri.val * shapeProd [c0] by simp only [shapeProd, Nat.mul_one],
    unflatten_cons (by simp only [shapeProd, Nat.mul_one]; exact ci.isLt), unflatten_singleton]

theorem unflatten_flatIdx4D_2d_mv {c0 : Nat} (ci : Fin c0) :
    unflatten [1, c0] (flatIdx4D { c := c0, h := 1, w := 1 } ci.val 0 0) = [0, ci.val] := by
  rw [show flatIdx4D { c := c0, h := 1, w := 1 } ci.val 0 0 = 0 * shapeProd [c0] + ci.val by
    simp only [flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero],
    unflatten_cons (by simp only [shapeProd, Nat.mul_one]; exact ci.isLt), unflatten_singleton]

private theorem evalTranspose_pixel_general
    {inDims outDims : TensorDims} {perm : Array Nat} {txVal tyVal : TensorVal UInt16}
    (hxL : logicalToDims? txVal.shape = some inDims) (hyL : logicalToDims? tyVal.shape = some outDims)
    (hEv : evalTranspose perm txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
    (outCoords inCoords : List Nat)
    (hUnf : unflatten tyVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hMap : (List.range txVal.shape.length).map (fun a => outCoords.getD ((invPerm perm).getD a 0) 0) = inCoords)
    (inCh : Fin inDims.c) (inR : Fin inDims.h) (inCol : Fin inDims.w)
    (hFlat : flatIndex txVal.shape inCoords = flatIdx4D inDims inCh.val inR.val inCol.val) :
    tensorValToTensorLogical outDims tyVal hyL ch r col =
      tensorValToTensorLogical inDims txVal hxL inCh inR inCol := by
  unfold evalTranspose at hEv
  rcases option_ite_some_none hEv with ⟨_, hEv⟩
  rcases option_dite_some hEv with ⟨_, hEv⟩
  cases hEv
  have hFlt : flatIndex txVal.shape inCoords < shapeProd txVal.shape :=
    hFlat ▸ flatIdx4D_lt_of_logicalToDims hxL inCh inR inCol
  dsimp only [tensorValToTensorLogical]; rw [hUnf, hMap]; simp only [hFlt, ↓reduceDIte]
  congr 1; exact Fin.ext hFlat

theorem evalTranspose_pixel_eq
    {inDims outDims : TensorDims} {perm : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
    (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
    (hxL : logicalToDims? txVal.shape = some inDims)
    (hyL : logicalToDims? tyVal.shape = some outDims)
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true)
    (hOutC : outDims.c = dimAt inDims perm[1]!)
    (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hEv : evalTranspose perm txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let inC := transposeReadCoord perm ch.val r.val col.val 1
    let inH := transposeReadCoord perm ch.val r.val col.val 2
    let inW := transposeReadCoord perm ch.val r.val col.val 3
    tensorValToTensorLogical outDims tyVal hyL ch r col =
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        tensorValToTensorLogical inDims txVal hxL ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000 := by
  have hCases := validPerm4_cases_mv hSz h0 hV
  have hBounds : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
      transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
      transposeReadCoord perm ch.val r.val col.val 3 < inDims.w := by
    have ltEq : ∀ {a b c : Nat}, a < b → b = c → a < c := fun h he => he ▸ h
    have hch := ch.isLt; have hr := r.isLt; have hcol := col.isLt
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨ltEq (by assumption) (by assumption), ltEq (by assumption) (by assumption), ltEq (by assumption) (by assumption)⟩
  simp only [hBounds, and_self, ↓reduceDIte]
  exact evalTranspose_pixel_general hxL hyL hEv ch r col
    [0, ch.val, r.val, col.val]
    [0, transposeReadCoord perm ch.val r.val col.val 1, transposeReadCoord perm ch.val r.val col.val 2, transposeReadCoord perm ch.val r.val col.val 3]
    (by rw [hy]; exact unflatten_flatIdx4D_mv outDims ch r col)
    (by rw [hx]; rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    ⟨_, hBounds.1⟩ ⟨_, hBounds.2.1⟩ ⟨_, hBounds.2.2⟩
    (by rw [hx]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc])

theorem evalTranspose_2d_id_pixel_eq
    {c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [1, c0]) (hy : tyVal.shape = [1, c0])
    (hxL : logicalToDims? txVal.shape = some { c := c0, h := 1, w := 1 })
    (hyL : logicalToDims? tyVal.shape = some { c := c0, h := 1, w := 1 })
    (hEv : evalTranspose #[0, 1] txVal = some tyVal)
    (ch : Fin c0) (r : Fin 1) (col : Fin 1) :
    tensorValToTensorLogical { c := c0, h := 1, w := 1 } tyVal hyL ch r col =
      tensorValToTensorLogical { c := c0, h := 1, w := 1 } txVal hxL ch r col := by
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hcol0 : col.val = 0 := Nat.lt_one_iff.mp col.isLt
  exact evalTranspose_pixel_general hxL hyL hEv ch r col [0, ch.val] [0, ch.val]
    (by rw [hy, hr0, hcol0]; exact unflatten_flatIdx4D_2d_mv ch)
    (by rw [hx]; rfl) ch r col
    (by rw [hx, hr0, hcol0]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero])

theorem evalTranspose_3d_id_pixel_eq
    {h0 r0 c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [h0, r0, c0]) (hy : tyVal.shape = [h0, r0, c0])
    (hxL : logicalToDims? txVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hyL : logicalToDims? tyVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hEv : evalTranspose #[0, 1, 2] txVal = some tyVal)
    (ch : Fin (h0 * r0)) (r : Fin 1) (col : Fin c0) :
    tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } tyVal hyL ch r col =
      tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } txVal hxL ch r col := by
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hRPos : 0 < r0 := Nat.pos_of_ne_zero fun h => by
    have h0' : h0 * r0 = 0 := by rw [h, Nat.mul_zero]
    exact Nat.not_lt_zero ch.val (h0' ▸ ch.isLt)
  have hRec : ch.val / r0 * r0 + ch.val % r0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  exact evalTranspose_pixel_general hxL hyL hEv ch r col
    [ch.val / r0, ch.val % r0, col.val] [ch.val / r0, ch.val % r0, col.val]
    (by rw [hy, hr0]; have h0' := unflatten_flatIdx4D_3d_mv ⟨ch.val / r0, (Nat.div_lt_iff_lt_mul hRPos).mpr ch.isLt⟩ ⟨ch.val % r0, Nat.mod_lt _ hRPos⟩ col; rwa [hRec] at h0')
    (by rw [hx]; rfl) ch r col
    (by rw [hx, hr0]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, hRec])

theorem evalTranspose_3d_021_pixel_eq
    {h0 r0 c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [h0, r0, c0]) (hy : tyVal.shape = [h0, c0, r0])
    (hxL : logicalToDims? txVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hyL : logicalToDims? tyVal.shape = some { c := h0 * c0, h := 1, w := r0 })
    (hEv : evalTranspose #[0, 2, 1] txVal = some tyVal)
    (bi : Fin h0) (ci : Fin c0) (ri : Fin r0) :
    have hOutCh : bi.val * c0 + ci.val < h0 * c0 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ci.isLt _) (Nat.succ_mul bi.val c0 ▸ Nat.mul_le_mul_right c0 bi.isLt)
    have hInCh : bi.val * r0 + ri.val < h0 * r0 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ri.isLt _) (Nat.succ_mul bi.val r0 ▸ Nat.mul_le_mul_right r0 bi.isLt)
    tensorValToTensorLogical { c := h0 * c0, h := 1, w := r0 } tyVal hyL ⟨bi.val * c0 + ci.val, hOutCh⟩ ⟨0, Nat.zero_lt_one⟩ ri =
      tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } txVal hxL ⟨bi.val * r0 + ri.val, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ci :=
  evalTranspose_pixel_general hxL hyL hEv ⟨bi.val * c0 + ci.val, mul_add_lt_mul bi.isLt ci.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ri
    [bi.val, ci.val, ri.val] [bi.val, ri.val, ci.val]
    (by rw [hy]; exact unflatten_flatIdx4D_3d_mv bi ci ri)
    (by rw [hx]; rfl) ⟨bi.val * r0 + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci
    (by rw [hx]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])

-- ============================================================================
-- 5. `parseCoreMatmulMode?`, `buildMatmulSliceNodes`, & `buildCoreMatmulDagNodes`
-- ============================================================================

private theorem f16IsFinite_of_not_bad {s : UInt16} {b : Bool} (h : (!f16IsFinite s || b) = false) : f16IsFinite s = true := by
  cases hf : f16IsFinite s with | true => rfl | false => rw [hf] at h; cases h
private theorem tensorDims_mk_eq {d : TensorDims} {c h w : Nat} (hc : d.c = c) (hh : d.h = h) (hw : d.w = w) :
    d = { c := c, h := h, w := w } := by cases d; cases hc; cases hh; cases hw; rfl
private abbrev matmulCheckBounds (trA trB : Bool) : Nat → Nat → Nat → Nat → Bool := fun heads m k n =>
  decide (heads > 0) && decide (heads ≤ 65535) && decide (m > 0) && decide (m ≤ 2048) &&
  decide (k > 0) && decide (k ≤ 65535) && decide (n > 0) && decide (n ≤ 65535) &&
  decide (Binary.alignUp (2 * k) 64 ≤ 65536) && (!trA || decide (k ≤ 128)) && (!trB || decide (n ≤ 128))
private theorem matmulCheckBounds_pos {trA trB : Bool} {heads m k n : Nat} (hb : matmulCheckBounds trA trB heads m k n = true) :
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n := by
  simp only [matmulCheckBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1.1.1.1.1.1.1.1.1.1, hb.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.2, hb.1.1.1.1.2⟩
private theorem option_ite_some_eq {α : Type} {c : Bool} {x y : α} (h : (if c = true then some x else none) = some y) :
    c = true ∧ x = y := ⟨(option_ite_some_none h).1, Option.some.inj (option_ite_some_none h).2⟩

theorem parseCoreMatmulMode_props
    {trA trB : Bool} {scaleBits : UInt16} {aD bD outD : TensorDims}
    {is4D : Bool} {heads m k n : Nat}
    (haPos : 0 < aD.c ∧ 0 < aD.h ∧ 0 < aD.w)
    (hbPos : 0 < bD.c ∧ 0 < bD.h ∧ 0 < bD.w)
    (h : parseCoreMatmulMode? trA trB scaleBits aD bD outD = some (is4D, heads, m, k, n)) :
    f16IsFinite scaleBits = true ∧
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    (let rA := if trA then k else m
     let cA := if trA then m else k
     let rB := if trB then n else k
     let cB := if trB then k else n
     if is4D then
       aD = { c := heads, h := rA, w := cA } ∧
       bD = { c := heads, h := rB, w := cB } ∧
       outD = { c := heads, h := m, w := n }
     else
       aD = { c := heads * rA, h := 1, w := cA } ∧
       bD = { c := heads * rB, h := 1, w := cB } ∧
       outD = { c := heads * m, h := 1, w := n }) := by
  unfold parseCoreMatmulMode? at h
  obtain ⟨hScOk, h1⟩ := option_ite_none_some h; clear h
  have hFin := f16IsFinite_of_not_bad hScOk; clear hScOk
  dsimp only at h1
  generalize hpA : (if trA then (aD.w, aD.h) else (aD.h, aD.w)) = pA at h1
  generalize hpB : (if trB then (bD.w, bD.h) else (bD.h, bD.w)) = pB at h1
  rcases pA with ⟨m4, ka4⟩; rcases pB with ⟨kb4, n4⟩; dsimp only at h1
  generalize h4Def : (decide (aD.h > 1) || decide (bD.h > 1) ||
      (aD.c == bD.c && ka4 == kb4 && outD.c == aD.c && outD.h == m4 && outD.w == n4)) = is4 at h1
  cases is4 with
  | true =>
    obtain ⟨hCond, hEq⟩ := option_ite_some_eq h1; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩; clear h1
    rcases (Bool.and_eq_true ..).mp hCond with ⟨hMatch, hBnd⟩
    rcases matmulCheckBounds_pos hBnd with ⟨hHp, hMp, hKp, hNp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch; rcases hMatch with ⟨⟨⟨⟨hCab, hKeq⟩, hOc⟩, hOh⟩, hOw⟩
    refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩
    clear h4Def hCond hBnd hFin hHp hMp hKp hNp haPos hbPos
    cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpA hpB ⊢ <;>
      rcases hpA with ⟨rfl, rfl⟩ <;> rcases hpB with ⟨rfl, rfl⟩ <;>
      exact ⟨tensorDims_mk_eq rfl rfl rfl,
             tensorDims_mk_eq hCab.symm (by first | rfl | exact hKeq.symm) (by first | rfl | exact hKeq.symm),
             tensorDims_mk_eq hOc hOh hOw⟩
  | false =>
    have h4a := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h4Def).1
    have haH1 : aD.h = 1 := Nat.le_antisymm (Nat.not_lt.mp (of_decide_eq_false h4a.1)) haPos.2.1
    have hbH1 : bD.h = 1 := Nat.le_antisymm (Nat.not_lt.mp (of_decide_eq_false h4a.2)) hbPos.2.1
    clear h4Def h4a hpA hpB haPos hbPos
    generalize hDimsDef : (if (!trA && !trB) = true then
        if (decide (aD.w > 0) && bD.c % aD.w == 0) = true then
          if (decide (bD.c / aD.w > 0) && aD.c % (bD.c / aD.w) == 0) = true then
            some (bD.c / aD.w, aD.c / (bD.c / aD.w), aD.w, bD.w) else none else none
      else if (trA && !trB) = true then if (aD.c == bD.c) = true then some (1, aD.w, aD.c, bD.w) else none
      else if (!trA && trB) = true then if (aD.w == bD.w) = true then some (1, aD.c, aD.w, bD.c) else none
      else if (aD.c == bD.w) = true then some (1, aD.w, aD.c, bD.c) else none) = dims? at h1
    cases dims? with | none => cases h1 | some quad =>
      rcases quad with ⟨h', m', k', n'⟩
      obtain ⟨hCond, hEq⟩ := option_ite_some_eq h1; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩; clear h1
      rcases (Bool.and_eq_true ..).mp hCond with ⟨hOut, hBnd⟩
      rcases matmulCheckBounds_pos hBnd with ⟨hHp, hMp, hKp, hNp⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hOut; rcases hOut with ⟨⟨hOc, hOh⟩, hOw⟩
      refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩
      clear hCond hBnd hFin hHp hMp hKp hNp
      cases trA <;> cases trB <;>
        simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hDimsDef ⊢
      · obtain ⟨hD1, hD1'⟩ := option_ite_some_none hDimsDef
        obtain ⟨hD2, hD2'⟩ := option_ite_some_none hD1'
        simp only [Bool.and_eq_true, beq_iff_eq] at hD1 hD2
        simp only [Option.some.injEq, Prod.mk.injEq] at hD2'; rcases hD2' with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨tensorDims_mk_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hD2.2)).symm haH1 rfl,
               tensorDims_mk_eq ((Nat.mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hD1.2))).symm hbH1 rfl,
               tensorDims_mk_eq hOc hOh hOw⟩
      all_goals
        obtain ⟨hD1, hD1'⟩ := option_ite_some_none hDimsDef
        simp only [Option.some.injEq, Prod.mk.injEq] at hD1'; rcases hD1' with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨tensorDims_mk_eq (Nat.one_mul _).symm haH1 rfl,
               tensorDims_mk_eq (by first | exact (Nat.one_mul _).symm | exact (beq_iff_eq.mp hD1).symm.trans (Nat.one_mul _).symm)
                 hbH1 (by first | rfl | exact (beq_iff_eq.mp hD1).symm), tensorDims_mk_eq hOc hOh hOw⟩

theorem parseCoreMatmulModeLogical_props
    {trA trB : Bool} {scaleBits : UInt16} {aSh bSh outSh : List Nat} {aD bD outD : TensorDims}
    {is4D : Bool} {heads m k n : Nat}
    (haPos : 0 < aD.c ∧ 0 < aD.h ∧ 0 < aD.w)
    (hbPos : 0 < bD.c ∧ 0 < bD.h ∧ 0 < bD.w)
    (h : parseCoreMatmulModeLogical? trA trB scaleBits aSh bSh outSh aD bD outD = some (is4D, heads, m, k, n)) :
    f16IsFinite scaleBits = true ∧
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    (let rA := if trA then k else m
     let cA := if trA then m else k
     let rB := if trB then n else k
     let cB := if trB then k else n
     if is4D then
       aD = { c := heads, h := rA, w := cA } ∧
       bD = { c := heads, h := rB, w := cB } ∧
       outD = { c := heads, h := m, w := n }
     else
       aD = { c := heads * rA, h := 1, w := cA } ∧
       bD = { c := heads * rB, h := 1, w := cB } ∧
       outD = { c := heads * m, h := 1, w := n }) := by
  unfold parseCoreMatmulModeLogical? at h
  obtain ⟨hScOk, h1⟩ := option_ite_none_some h; clear h
  have hFin := f16IsFinite_of_not_bad hScOk; clear hScOk
  dsimp only at h1
  rcases aSh with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (change none = _ at h1; cases h1)
  · rcases bSh with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> try (change none = _ at h1; cases h1)
    rcases outSh with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | _⟩⟩⟩ <;> try (change none = _ at h1; cases h1)
    dsimp only at h1
    obtain ⟨hCond, hEq⟩ := option_ite_some_eq h1; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩; clear h1
    rcases (Bool.and_eq_true ..).mp hCond with ⟨hMatch, hBnd⟩
    rcases matmulCheckBounds_pos hBnd with ⟨hHp, hMp, hKp, hNp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    rcases hMatch with ⟨⟨⟨⟨⟨⟨⟨hHab, hKeq⟩, hOh⟩, hOm⟩, hOn⟩, haD⟩, hbD⟩, houtD⟩
    refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩
    clear hCond hBnd hFin hHp hMp hKp hNp haPos hbPos
    cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hKeq hOm hOn ⊢ <;>
      exact ⟨tensorDims_eq_of_beq haD, hHab ▸ hKeq ▸ tensorDims_eq_of_beq hbD, hOh ▸ hOm ▸ hOn ▸ tensorDims_eq_of_beq houtD⟩
  · cases a0 with | zero => cases h1 | succ a0 => cases a0 with | succ _ => cases h1 | zero =>
    rcases bSh with _ | ⟨b0, bTail⟩; · cases h1
    cases b0 with | zero => cases h1 | succ b0 => cases b0 with | succ _ => cases h1 | zero =>
    rcases bTail with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases h1
    rcases outSh with _ | ⟨o0, oTail⟩; · cases h1
    cases o0 with | zero => cases h1 | succ o0 => cases o0 with | succ _ => cases h1 | zero =>
    rcases oTail with _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | _⟩⟩⟩ <;> try cases h1
    exact parseCoreMatmulMode_props haPos hbPos h1

/-- Satisfaction predicate for the 4 node kinds emitted by `buildCoreMatmulDagNodes`. -/
@[expose] def MatmulSubNodeSatisfied (cEnv : Env UInt16) : DagAneNode → Prop
  | .reshape cIn cOut inD outD an => ReshapeSatisfied cEnv cIn cOut inD outD an
  | .matmulTr cIn cOut h r c => MatmulTrSatisfied cEnv cIn cOut h r c
  | .neMatmul cA cB cOut h m k n m0 tot sc => NeMatmulSatisfied cEnv cA cB cOut h m k n m0 tot sc
  | .matmulJoin cIns cOut h tot n ms => MatmulJoinSatisfied cEnv cIns cOut h tot n ms
  | _ => False

theorem matmulSubNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : MatmulSubNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    MatmulSubNodeSatisfied cEnv2 cn := by
  cases cn with
  | reshape cIn _ _ _ _ =>
    rcases hsat with ⟨hp, hc, tx, ty, hx, hy, h1, h2, heq⟩
    exact ⟨hp, hc, tx, ty, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | matmulTr cIn _ _ _ _ =>
    rcases hsat with ⟨hp, tx, ty, hx, hy, h1, h2, heq⟩
    exact ⟨hp, tx, ty, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | neMatmul cA cB _ _ _ _ _ _ _ _ =>
    rcases hsat with ⟨hp, ta, tb, ty, ha, hb, hy, h1, h2, h3, heq⟩
    exact ⟨hp, ta, tb, ty, ha, hb, hy,
      (hIn cA List.mem_cons_self).trans h1,
      (hIn cB (List.mem_cons_of_mem _ List.mem_cons_self)).trans h2, hOut.trans h3, heq⟩
  | matmulJoin _ _ _ _ _ _ =>
    rcases hsat with ⟨hp, ty, hy, ts, h1, h2, heq⟩
    exact ⟨hp, ty, hy, ts, hOut.trans h1, coreMatmulJoinInputs_of_agree h2 hIn, heq⟩
  | _ => exact False.elim hsat

private theorem evalNeMatmulCell_congr_mv {k : Nat} {sc : UInt16} {a1 a2 b1 b2 : Nat → UInt16}
    (ha : ∀ ki < k, a1 ki = a2 ki) (hb : ∀ ki < k, b1 ki = b2 ki) :
    evalNeMatmulCell k sc a1 b1 = evalNeMatmulCell k sc a2 b2 := by
  unfold evalNeMatmulCell
  rw [list_foldl_congr fun _ ki hki => by have hlt := List.mem_range.mp hki; rw [ha ki hlt, hb ki hlt]]
private theorem envSet_ne {env : Env UInt16} {k v : Nat} {val : TensorVal UInt16} (h : v ≠ k) :
    Env.set env k val v = env v := by unfold Env.set; rw [beq_false_of_ne h]; rfl
private theorem envSet_eq {env : Env UInt16} {k : Nat} {val : TensorVal UInt16} :
    Env.set env k val k = some val := by unfold Env.set; rw [beq_self_eq_true]; rfl

/-- Soundness of `buildMatmulSliceNodes`: constructs an extended environment on `[nextId, nextId + rem)`
    satisfying every slice `.neMatmul` node and producing `CoreMatmulJoinInputs` whose
    `evalMatmulJoinPixel` matches the full matmul tensor on `[si * 16, min totalM ((si + rem) * 16))`. -/
theorem buildMatmulSliceNodes_sound
    {curA curB : Nat} {heads totalM k n : Nat} {scaleBits : UInt16}
    {taVal tbVal : TensorVal UInt16}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (ha : logicalToDims? taVal.shape = some { c := heads * totalM, h := 1, w := k })
    (hb : logicalToDims? tbVal.shape = some { c := heads * k, h := 1, w := n }) :
    let ta := tensorValToTensorLogical { c := heads * totalM, h := 1, w := k } taVal ha
    let tb := tensorValToTensorLogical { c := heads * k, h := 1, w := n } tbVal hb
    let fullT (bi row : Nat) (ni : Fin n) : UInt16 :=
      if h : bi < heads ∧ row < totalM then
        have hACh : bi * totalM + row < heads * totalM :=
          calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left h.2 _
            _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then
            have hBCh : bi * k + ki < heads * k :=
              calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k h.1
            tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
          else 0x0000)
      else 0x0000
    ∀ (rem si nextId : Nat) (cEnv0 : Env UInt16),
      curA < nextId → curB < nextId →
      cEnv0 curA = some taVal → cEnv0 curB = some tbVal →
      (rem = 0 ∨ (si + rem - 1) * 16 < totalM) →
      let res := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nextId
      res.2.2.2 = nextId + rem ∧
      (∀ v ∈ res.2.1, nextId ≤ v ∧ v < nextId + rem) ∧
      ∃ (cEnv1 : Env UInt16) (ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })),
        (∀ v < nextId, cEnv1 v = cEnv0 v) ∧
        (∀ cn ∈ res.1,
          MatmulSubNodeSatisfied cEnv1 cn ∧
          nextId ≤ cn.outId ∧ cn.outId < nextId + rem ∧
          cn.inIds = [curA, curB]) ∧
        CoreMatmulJoinInputs cEnv1 heads n res.2.1 res.2.2.1 ts ∧
        (∀ (bi : Fin heads) (remM : Nat) (ni : Fin n),
          si * 16 + remM < totalM → remM < rem * 16 →
          evalMatmulJoinPixel heads n ts bi.val remM ni = fullT bi.val (si * 16 + remM) ni) := by
  intro ta tb fullT rem
  induction rem with
  | zero =>
    intro si nextId cEnv0 _ _ _ _ _
    refine ⟨(Nat.add_zero nextId).symm, (fun _ hm => by cases hm), cEnv0, [],
      (fun _ _ => rfl), (fun _ hm => by cases hm), trivial,
      (fun _ _ _ _ hlt => absurd (Nat.zero_mul 16 ▸ hlt) (Nat.not_lt_zero _))⟩
  | succ rem' ih =>
    intro si nextId cEnv0 hALt hBLt hAEnv hBEnv hLim
    have hM0Lt : si * 16 < totalM := by
      rcases hLim with h0 | hlt
      · cases h0
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 (Nat.add_sub_cancel (si + rem') 1 ▸ Nat.le_add_right si rem')) hlt
    let m0 := si * 16; let mi := min 16 (totalM - m0)
    have hmiPos : 0 < mi := Nat.lt_min.mpr ⟨Nat.zero_lt_succ 15, Nat.sub_pos_of_lt hM0Lt⟩
    have hmiBound : m0 + mi ≤ totalM :=
      Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right 16 _) m0) (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hM0Lt)))
    let sliceT : Tensor UInt16 { c := heads * mi, h := 1, w := n } := fun outCh _ ni =>
      have hbi : outCh.val / mi < heads := (Nat.div_lt_iff_lt_mul hmiPos).mpr outCh.isLt
      have hm0mi' : m0 + outCh.val % mi < totalM := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hmiPos) m0) hmiBound
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨outCh.val / mi * totalM + (m0 + outCh.val % mi), mul_add_lt_mul hbi hm0mi'⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then tb ⟨outCh.val / mi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
    have hSlicePos : 0 < heads * mi ∧ 0 < 1 ∧ 0 < n := ⟨Nat.mul_pos hPos.1 hmiPos, Nat.zero_lt_one, hPos.2.2.2⟩
    let tvSlice := tensorToTensorVal { c := heads * mi, h := 1, w := n } sliceT
    have htvSliceLog : logicalToDims? tvSlice.shape = some { c := heads * mi, h := 1, w := n } := logicalToDims_of_4D hSlicePos
    let cEnvMid := Env.set cEnv0 nextId tvSlice
    have hAMid : cEnvMid curA = some taVal := (envSet_ne (Nat.ne_of_lt hALt)).trans hAEnv
    have hBMid : cEnvMid curB = some tbVal := (envSet_ne (Nat.ne_of_lt hBLt)).trans hBEnv
    have hLimRest : rem' = 0 ∨ (si + 1 + rem' - 1) * 16 < totalM := by
      cases rem' with | zero => exact Or.inl rfl | succ r'' =>
      rcases hLim with h0 | hlt; · cases h0
      exact Or.inr (Nat.add_right_comm si 1 (r'' + 1) ▸ hlt)
    obtain ⟨hNidRest, hIdsRest, cEnv1, tsRest, hPresRest, hNodesRest, hJoinRest, hPixRest⟩ :=
      ih (si + 1) (nextId + 1) cEnvMid (Nat.lt_succ_of_lt hALt) (Nat.lt_succ_of_lt hBLt) hAMid hBMid hLimRest
    have hSelfEnv : cEnv1 nextId = some tvSlice := (hPresRest nextId (Nat.lt_succ_self _)).trans envSet_eq
    have hAEnv1 : cEnv1 curA = some taVal := (hPresRest curA (Nat.lt_succ_of_lt hALt)).trans hAMid
    have hBEnv1 : cEnv1 curB = some tbVal := (hPresRest curB (Nat.lt_succ_of_lt hBLt)).trans hBMid
    dsimp only [buildMatmulSliceNodes]
    have hAddEq : nextId + 1 + rem' = nextId + (rem' + 1) := Nat.add_right_comm nextId 1 rem'
    refine ⟨by rw [hNidRest, hAddEq], fun v hv => ?_, cEnv1, ⟨mi, sliceT⟩ :: tsRest,
      fun v hv => (hPresRest v (Nat.lt_succ_of_lt hv)).trans (envSet_ne (Nat.ne_of_lt hv)),
      fun cn hcn => ?_,
      ⟨rfl, ⟨tvSlice, htvSliceLog, hSelfEnv, fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hSlicePos]⟩, hJoinRest⟩,
      fun bi remM ni hTotLt hRemLt => ?_⟩
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      · have hR := hIdsRest v hv'; exact ⟨Nat.le_trans (Nat.le_succ _) hR.1, hAddEq ▸ hR.2⟩
    · rcases List.mem_cons.mp hcn with rfl | hcn'
      · exact ⟨⟨⟨hPos.1, hmiPos, hmiBound⟩, taVal, tbVal, tvSlice, ha, hb, htvSliceLog, hAEnv1, hBEnv1, hSelfEnv,
            fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hSlicePos]⟩,
          Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _), rfl⟩
      · rcases hNodesRest cn hcn' with ⟨hsat, hlo, hhi, hins⟩
        exact ⟨hsat, Nat.le_trans (Nat.le_succ _) hlo, hAddEq ▸ hhi, hins⟩
    · unfold evalMatmulJoinPixel
      by_cases hlt : remM < mi
      · simp only [hlt, bi.isLt, and_self, ↓reduceDIte, sliceT, fullT, hTotLt, mul_add_div hlt, mul_add_mod hlt, m0]
      · have hc : ¬(remM < mi ∧ bi.val < heads) := fun h => hlt h.1
        simp only [hc, ↓reduceDIte]
        have hmiLeRem : mi ≤ remM := Nat.le_of_not_lt hlt
        have hmiEq16 : mi = 16 := by
          by_cases h16 : 16 ≤ totalM - m0
          · exact Nat.min_eq_left h16
          · exfalso
            have hGe : totalM ≤ m0 + remM := by
              rw [← Nat.add_sub_of_le (Nat.le_of_lt hM0Lt)]
              exact Nat.add_le_add_left (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h16)) ▸ hmiLeRem) m0
            exact Nat.not_lt_of_ge hGe hTotLt
        have h16LeRem : 16 ≤ remM := hmiEq16 ▸ hmiLeRem
        have hShiftEq : (si + 1) * 16 + (remM - mi) = si * 16 + remM := by
          rw [hmiEq16, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_sub_of_le h16LeRem]
        have hRemSub : remM - mi < rem' * 16 := by
          rw [hmiEq16]; exact Nat.sub_lt_left_of_lt_add h16LeRem (by rw [Nat.add_comm, ← Nat.succ_mul]; exact hRemLt)
        rw [← hShiftEq]
        exact hPixRest bi (remM - mi) ni (hShiftEq.symm ▸ hTotLt) hRemSub

-- Private stage helpers for `buildCoreMatmulDagNodes_sound`

private def NodeOk (cEnv : Env UInt16) (nid synthBase aId bId outId : Nat) (cn : DagAneNode) : Prop :=
  MatmulSubNodeSatisfied cEnv cn ∧ cn.outId < nid ∧ (cn.outId < synthBase → cn.outId = outId) ∧
  (∀ v ∈ cn.inIds, v < nid ∧ (v < synthBase → v = aId ∨ v = bId))
private theorem nodeOk_mono {cEnv1 cEnv2 : Env UInt16} {nid1 nid2 synthBase aId bId outId : Nat}
    {ns : List DagAneNode} (hle : nid1 ≤ nid2) (hAg : ∀ v < nid1, cEnv2 v = cEnv1 v)
    (hAll : ∀ cn ∈ ns, NodeOk cEnv1 nid1 synthBase aId bId outId cn) :
    ∀ cn ∈ ns, NodeOk cEnv2 nid2 synthBase aId bId outId cn := fun cn hcn => by
  rcases hAll cn hcn with ⟨hsat, hoLt, hoBase, hins⟩
  exact ⟨matmulSubNodeSatisfied_of_agree hsat (hAg cn.outId hoLt) (fun v hv => hAg v (hins v hv).1),
    Nat.lt_of_lt_of_le hoLt hle, hoBase, fun v hv => ⟨Nat.lt_of_lt_of_le (hins v hv).1 hle, (hins v hv).2⟩⟩
private def rawMatmulIn (is4D : Bool) (rX : Nat) (xDims : TensorDims) (tx : Tensor UInt16 xDims) (bi ri ci : Nat) : UInt16 :=
  if is4D then if hc : bi < xDims.c ∧ ri < xDims.h ∧ ci < xDims.w then tx ⟨bi, hc.1⟩ ⟨ri, hc.2.1⟩ ⟨ci, hc.2.2⟩ else 0x0000
  else if hc : bi * rX + ri < xDims.c ∧ 0 < xDims.h ∧ ci < xDims.w then tx ⟨bi * rX + ri, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ci, hc.2.2⟩ else 0x0000

private theorem packMatmulInput_sound
    {is4D : Bool} {heads rX cX xId nid synthBase aId bId outId : Nat}
    {xDims : TensorDims} {txVal : TensorVal UInt16} {cEnv0 : Env UInt16} {nodes : List DagAneNode} {curOut nidOut : Nat}
    (hHPos : 0 < heads) (hrPos : 0 < rX) (hcPos : 0 < cX) (hxPos : 0 < xDims.c ∧ 0 < xDims.h ∧ 0 < xDims.w)
    (hxSh : logicalToDims? txVal.shape = some xDims)
    (hxMode : if is4D then xDims = { c := heads, h := rX, w := cX } else xDims = { c := heads * rX, h := 1, w := cX })
    (hBaseLe : synthBase ≤ nid) (hxLt : xId < synthBase) (hxIsAB : xId = aId ∨ xId = bId) (hxEnv : cEnv0 xId = some txVal)
    (hRes : (if is4D && rX != 1 then ([.reshape xId nid xDims { c := heads * rX, h := 1, w := cX } true], nid, nid + 1)
      else ([], xId, nid)) = (nodes, curOut, nidOut)) :
    ∃ (cEnv1 : Env UInt16) (tv1 : TensorVal UInt16) (hsh1 : logicalToDims? tv1.shape = some { c := heads * rX, h := 1, w := cX }),
      nid ≤ nidOut ∧ curOut < nidOut ∧ (curOut < synthBase → curOut = xId) ∧
      (∀ v < nid, cEnv1 v = cEnv0 v) ∧ cEnv1 curOut = some tv1 ∧
      (∀ (ch : Fin (heads * rX)) (r : Fin 1) (ci : Fin cX),
        tensorValToTensorLogical { c := heads * rX, h := 1, w := cX } tv1 hsh1 ch r ci =
          let v := rawMatmulIn is4D rX xDims (tensorValToTensorLogical xDims txVal hxSh) (ch.val / rX) (ch.val % rX) ci.val
          if is4D && rX != 1 then neNorm v else v) ∧
      (∀ cn ∈ nodes, NodeOk cEnv1 nidOut synthBase aId bId outId cn) := by
  have hPos1 : 0 < heads * rX ∧ 0 < 1 ∧ 0 < cX := ⟨Nat.mul_pos hHPos hrPos, Nat.zero_lt_one, hcPos⟩
  by_cases hP : (is4D && rX != 1) = true
  · simp only [hP, ↓reduceIte, Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl, rfl, rfl⟩
    have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hP).1
    have hxEq : xDims = { c := heads, h := rX, w := cX } := by
      simp only [h4, ↓reduceIte] at hxMode; exact hxMode
    let t1 : Tensor UInt16 { c := heads * rX, h := 1, w := cX } := fun ch _ ci =>
      neNorm (rawMatmulIn is4D rX xDims (tensorValToTensorLogical xDims txVal hxSh) (ch.val / rX) (ch.val % rX) ci.val)
    let tv1 := tensorToTensorVal { c := heads * rX, h := 1, w := cX } t1
    have hsh1 : logicalToDims? tv1.shape = some { c := heads * rX, h := 1, w := cX } := logicalToDims_of_4D hPos1
    refine ⟨Env.set cEnv0 nid tv1, tv1, hsh1, Nat.le_succ _, Nat.lt_succ_self _,
      fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe), fun v hv => envSet_ne (Nat.ne_of_lt hv), envSet_eq,
      fun ch r ci => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPos1]; simp only [hP, ↓reduceIte]; rfl,
      fun cn hcn => ?_⟩
    simp only [List.mem_singleton] at hcn; subst hcn
    refine ⟨⟨hxPos, by rw [hxEq]; dsimp only; rw [Nat.mul_one], txVal, tv1, hxSh, hsh1,
        (envSet_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hxLt hBaseLe))).trans hxEnv, envSet_eq, fun ch r ci => ?_⟩,
      Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe),
      fun v hv => by cases List.mem_singleton.mp hv; exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hxLt hBaseLe), fun _ => hxIsAB⟩⟩
    rw [tensorValToTensorLogical_tensorToTensorVal _ hPos1]; dsimp only [t1, rawMatmulIn]
    have hFlat : (ch.val * 1 + r.val) * cX + ci.val = ch.val * cX + ci.val := by
      simp only [Nat.lt_one_iff.mp r.isLt, Nat.mul_one, Nat.add_zero]
    rcases div_mul_decomp (x := ch.val) hrPos ci.isLt with ⟨hDiv1, hMod1⟩
    have hBnd : ch.val / rX < xDims.c ∧ ch.val % rX < xDims.h ∧ ci.val < xDims.w := by
      rw [hxEq]; exact ⟨(Nat.div_lt_iff_lt_mul hrPos).mpr ch.isLt, Nat.mod_lt _ hrPos, ci.isLt⟩
    simp only [h4, ↓reduceIte]; rw [dite_eq_left hBnd]
    simp only [hFlat, congrArg TensorDims.h hxEq, congrArg TensorDims.w hxEq, hDiv1, hMod1, mul_add_div ci.isLt, mul_add_mod ci.isLt]
  · rw [ite_eq_right (fun hp => absurd hp hP)] at hRes; simp only [Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl, rfl, rfl⟩
    have hxEq : xDims = { c := heads * rX, h := 1, w := cX } := by
      cases h4 : is4D with
      | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at hxMode; exact hxMode
      | true =>
        have hr1 : rX = 1 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr fun h => hP (by rw [h4, h]; rfl))
        simp only [h4, ↓reduceIte] at hxMode; rw [hxMode, hr1, Nat.mul_one]
    have hsh1 : logicalToDims? txVal.shape = some { c := heads * rX, h := 1, w := cX } := by rw [hxSh, hxEq]
    refine ⟨cEnv0, txVal, hsh1, Nat.le_refl _, Nat.lt_of_lt_of_le hxLt hBaseLe, fun _ => rfl, fun _ _ => rfl, hxEnv, fun ch r ci => ?_, fun _ hcn => by cases hcn⟩
    dsimp only; rw [ite_eq_right (fun hp => absurd hp hP)]; simp only [rawMatmulIn]
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    cases h4 : is4D with
    | false =>
      have hRec : ch.val / rX * rX + ch.val % rX = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
      have hBnd : ch.val / rX * rX + ch.val % rX < xDims.c ∧ 0 < xDims.h ∧ ci.val < xDims.w := by rw [hRec, hxEq]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hBnd, and_self, ↓reduceDIte]
      exact tensorVal_eq_of_dims hxEq.symm hsh1 hxSh hRec.symm hr0 rfl
    | true =>
      have hr1 : rX = 1 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr fun h => hP (by rw [h4, h]; rfl))
      have hDiv1 : ch.val / rX = ch.val := (congrArg (ch.val / ·) hr1).trans (Nat.div_one _)
      have hMod1 : ch.val % rX = 0 := (congrArg (ch.val % ·) hr1).trans (Nat.mod_one _)
      have hBnd : ch.val / rX < xDims.c ∧ ch.val % rX < xDims.h ∧ ci.val < xDims.w := by rw [hxEq, hDiv1, hMod1]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
      simp only [↓reduceIte, hBnd, and_self, ↓reduceDIte]
      exact tensorVal_eq_of_dims hxEq.symm hsh1 hxSh hDiv1.symm (hr0.trans hMod1.symm) rfl

private theorem trMatmulInput_sound
    {tr packFlag : Bool} {heads outR outC rIn cIn curIn nid synthBase aId bId outId origId : Nat}
    {raw : Nat → Nat → Nat → UInt16} {tvIn : TensorVal UInt16} {cEnv0 : Env UInt16}
    {nodes : List DagAneNode} {curOut nidOut : Nat}
    (hHPos : 0 < heads) (hRPos : 0 < outR) (hCPos : 0 < outC)
    (hrIn : rIn = if tr then outC else outR) (hcIn : cIn = if tr then outR else outC)
    (hshIn : logicalToDims? tvIn.shape = some { c := heads * rIn, h := 1, w := cIn })
    (hBaseLe : synthBase ≤ nid) (hInLt : curIn < nid) (hInBase : curIn < synthBase → curIn = origId)
    (hOrigAB : origId = aId ∨ origId = bId) (hEnvIn : cEnv0 curIn = some tvIn)
    (hValIn : ∀ (ch : Fin (heads * rIn)) (r : Fin 1) (ci : Fin cIn),
      tensorValToTensorLogical { c := heads * rIn, h := 1, w := cIn } tvIn hshIn ch r ci =
        let v := raw (ch.val / rIn) (ch.val % rIn) ci.val
        if packFlag then neNorm v else v)
    (hRes : (if tr then ([.matmulTr curIn nid heads outC outR], nid, nid + 1) else ([], curIn, nid)) =
      (nodes, curOut, nidOut)) :
    ∃ (cEnv1 : Env UInt16) (tvOut : TensorVal UInt16) (hshOut : logicalToDims? tvOut.shape = some { c := heads * outR, h := 1, w := outC }),
      nid ≤ nidOut ∧ curOut < nidOut ∧ (curOut < synthBase → curOut = origId) ∧
      (∀ v < nid, cEnv1 v = cEnv0 v) ∧ cEnv1 curOut = some tvOut ∧
      (∀ (bi : Fin heads) (ri : Fin outR) (ci : Fin outC),
        tensorValToTensorLogical { c := heads * outR, h := 1, w := outC } tvOut hshOut
          ⟨bi.val * outR + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci =
          let v := raw bi.val (if tr then ci.val else ri.val) (if tr then ri.val else ci.val)
          if packFlag || tr then neNorm v else v) ∧
      (∀ cn ∈ nodes, NodeOk cEnv1 nidOut synthBase aId bId outId cn) := by
  cases tr with
  | true =>
    simp only [↓reduceIte, Prod.mk.injEq] at hrIn hcIn hRes; rcases hRes with ⟨rfl, rfl, rfl⟩; subst rIn; subst cIn
    have hPosOut : 0 < heads * outR ∧ 0 < 1 ∧ 0 < outC := ⟨Nat.mul_pos hHPos hRPos, Nat.zero_lt_one, hCPos⟩
    let tOut : Tensor UInt16 { c := heads * outR, h := 1, w := outC } := fun outCh _ ci =>
      neNorm (tensorValToTensorLogical { c := heads * outC, h := 1, w := outR } tvIn hshIn
        ⟨outCh.val / outR * outC + ci.val, mul_add_lt_mul ((Nat.div_lt_iff_lt_mul hRPos).mpr outCh.isLt) ci.isLt⟩
        ⟨0, Nat.zero_lt_one⟩ ⟨outCh.val % outR, Nat.mod_lt _ hRPos⟩)
    let tvOut := tensorToTensorVal { c := heads * outR, h := 1, w := outC } tOut
    have hshOut : logicalToDims? tvOut.shape = some { c := heads * outR, h := 1, w := outC } := logicalToDims_of_4D hPosOut
    refine ⟨Env.set cEnv0 nid tvOut, tvOut, hshOut, Nat.le_succ _, Nat.lt_succ_self _,
      fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe), fun v hv => envSet_ne (Nat.ne_of_lt hv), envSet_eq,
      fun bi ri ci => by
        rw [tensorValToTensorLogical_tensorToTensorVal _ hPosOut]; dsimp only [tOut]
        simp only [mul_add_div ri.isLt, mul_add_mod ri.isLt]
        rw [hValIn ⟨bi.val * outC + ci.val, mul_add_lt_mul bi.isLt ci.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ri]
        simp only [mul_add_div ci.isLt, mul_add_mod ci.isLt, Bool.or_true, ↓reduceIte]
        cases packFlag
        · rfl
        · exact neNorm_idem_mv _,
      fun cn hcn => by
        simp only [List.mem_singleton] at hcn; subst hcn
        exact ⟨⟨⟨hHPos, hCPos, hRPos⟩, tvIn, tvOut, hshIn, hshOut, (envSet_ne (Nat.ne_of_lt hInLt)).trans hEnvIn,
            envSet_eq, fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPosOut]⟩,
          Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe),
          fun v hv => by cases List.mem_singleton.mp hv; exact ⟨Nat.lt_succ_of_lt hInLt, fun h => by rw [hInBase h]; exact hOrigAB⟩⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hrIn hcIn hRes; rcases hRes with ⟨rfl, rfl, rfl⟩; subst rIn; subst cIn
    refine ⟨cEnv0, tvIn, hshIn, Nat.le_refl _, hInLt, hInBase, fun _ _ => rfl, hEnvIn, fun bi ri ci => ?_, fun _ hcn => by cases hcn⟩
    rw [hValIn ⟨bi.val * outR + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci]
    simp only [mul_add_div ri.isLt, mul_add_mod ri.isLt, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

private theorem condNeNorm_congr {b1 b2 : Bool} {x y : UInt16} (hb : b1 = b2) (hxy : x = y) :
    (if b1 then neNorm x else x) = (if b2 then neNorm y else y) := by rw [hb, hxy]
private theorem rawMatmulIn_congr_pixel {is4D : Bool} {rX1 rX2 : Nat} {d : TensorDims} {t1 t2 : Tensor UInt16 d}
    (hr : rX1 = rX2) (h : ∀ ch r col, t1 ch r col = t2 ch r col) (bi ri ci : Nat) :
    rawMatmulIn is4D rX1 d t1 bi ri ci = rawMatmulIn is4D rX2 d t2 bi ri ci := by
  subst hr; unfold rawMatmulIn
  cases is4D with
  | true =>
    simp only [↓reduceIte]; by_cases hc : bi < d.c ∧ ri < d.h ∧ ci < d.w
    · simp only [hc, and_self, ↓reduceDIte, h]
    · simp only [hc, ↓reduceDIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; by_cases hc : bi * rX1 + ri < d.c ∧ 0 < d.h ∧ ci < d.w
    · simp only [hc, and_self, ↓reduceDIte, h]
    · simp only [hc, ↓reduceDIte]
private theorem tensorValToTensorLogical_eq_of_mk {sh : List Nat} {d : TensorDims} {tv : TensorVal UInt16} {t : Tensor UInt16 d}
    (hsh : logicalToDims? sh = some d) (htv : logicalToDims? tv.shape = some d) (heq : tensorToTensorValLogical sh d hsh t = tv) :
    tensorValToTensorLogical d tv htv = t := by subst heq; exact tensorValToTensorLogical_tensorToTensorValLogical sh d hsh t
private theorem eval_opt3_dep_match_eq {α β γ δ : Type}
    {M : ∀ (o1 : Option α) (o2 : Option β) (o3 : Option γ),
      ((a : α) → (b : β) → (c : γ) → o1 = some a → o2 = some b → o3 = some c → δ) →
      ((x1 : Option α) → (x2 : Option β) → (x3 : Option γ) → o1 = x1 → o2 = x2 → o3 = x3 → δ) → δ}
    {x : Option α} {y : Option β} {z : Option γ} {a : α} {b : β} {c : γ} {r : δ}
    {f1 : (a' : α) → (b' : β) → (c' : γ) → x = some a' → y = some b' → z = some c' → δ}
    {f0 : (x1 : Option α) → (x2 : Option β) → (x3 : Option γ) → x = x1 → y = x2 → z = x3 → δ}
    (hx : x = some a) (hy : y = some b) (hz : z = some c) (h : M x y z f1 f0 = r) :
    M (some a) (some b) (some c) (fun a' b' c' h1 h2 h3 => f1 a' b' c' (hx.trans h1) (hy.trans h2) (hz.trans h3))
      (fun x1 x2 x3 h1 h2 h3 => f0 x1 x2 x3 (hx.trans h1) (hy.trans h2) (hz.trans h3)) = r := by subst hx; subst hy; subst hz; exact h

/-- Full soundness of `buildCoreMatmulDagNodes` against `evalCoreMatmulVal` over 3D and 4D shapes
    (allowing cross-rank aliased input tensors `taVal`/`tbVal` that agree pixel-for-pixel with the
    CoreIR inputs `taOrig`/`tbOrig`). -/
theorem buildCoreMatmulDagNodes_sound
    {aId bId outId synthBase nextSynthId : Nat}
    {aDims bDims outDims : TensorDims} {outTy : TensorType}
    {is4D trA trB : Bool} {heads m k n : Nat} {scaleBits : UInt16}
    {taVal tbVal taOrig tbOrig tyVal : TensorVal UInt16} {envBase : Env UInt16}
    (haPos : 0 < aDims.c ∧ 0 < aDims.h ∧ 0 < aDims.w)
    (hbPos : 0 < bDims.c ∧ 0 < bDims.h ∧ 0 < bDims.w)
    (haSh : logicalToDims? taVal.shape = some aDims)
    (hbSh : logicalToDims? tbVal.shape = some bDims)
    (haOrig : logicalToDims? taOrig.shape = some aDims)
    (hbOrig : logicalToDims? tbOrig.shape = some bDims)
    (hAPix : ∀ ch r col, tensorValToTensorLogical aDims taVal haSh ch r col =
      tensorValToTensorLogical aDims taOrig haOrig ch r col)
    (hBPix : ∀ ch r col, tensorValToTensorLogical bDims tbVal hbSh ch r col =
      tensorValToTensorLogical bDims tbOrig hbOrig ch r col)
    (hySh : logicalToDims? tyVal.shape = some outDims)
    (hOutTy : outTy.dtype = .fp16 ∧ logicalToDims? outTy.shape.toList = some outDims ∧ tyVal.shape = outTy.shape.toList)
    (hMode : parseCoreMatmulModeLogical? trA trB scaleBits taOrig.shape tbOrig.shape outTy.shape.toList aDims bDims outDims =
      some (is4D, heads, m, k, n))
    (hEval : evalCoreMatmulVal trA trB scaleBits taOrig tbOrig outTy = some [tyVal])
    (hBaseLe : synthBase ≤ nextSynthId)
    (hALt : aId < synthBase) (hBLt : bId < synthBase) (hOutLt : outId < synthBase)
    (hAEnv : envBase aId = some taVal) (hBEnv : envBase bId = some tbVal) (hOutEnv : envBase outId = some tyVal) :
    let res := buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ res.2 ∧
      (∀ v < nextSynthId, cEnvExt' v = envBase v) ∧
      (∀ cn ∈ res.1,
        MatmulSubNodeSatisfied cEnvExt' cn ∧
        cn.outId < res.2 ∧
        (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < res.2 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
  rcases parseCoreMatmulModeLogical_props haPos hbPos hMode with ⟨_, hHPos, hMPos, hKPos, hNPos, hDimsMode⟩
  let rA := if trA then k else m; let cA := if trA then m else k
  let rB := if trB then n else k; let cB := if trB then k else n
  have hrAPos : 0 < rA := by cases trA; exact hMPos; exact hKPos
  have hcAPos : 0 < cA := by cases trA; exact hKPos; exact hMPos
  have hrBPos : 0 < rB := by cases trB; exact hKPos; exact hNPos
  have hcBPos : 0 < cB := by cases trB; exact hNPos; exact hKPos
  let rawA := rawMatmulIn is4D rA aDims (tensorValToTensorLogical aDims taVal haSh)
  let rawB := rawMatmulIn is4D rB bDims (tensorValToTensorLogical bDims tbVal hbSh)
  let readA (bi mi ki : Nat) : UInt16 :=
    let v := rawA bi (if trA then ki else mi) (if trA then mi else ki)
    if ((is4D && rA != 1) || trA) then neNorm v else v
  let readB (bi ki ni : Nat) : UInt16 :=
    let v := rawB bi (if trB then ni else ki) (if trB then ki else ni)
    if ((is4D && rB != 1) || trB) then neNorm v else v
  have hAMode : if is4D then aDims = { c := heads, h := rA, w := cA } else aDims = { c := heads * rA, h := 1, w := cA } := by
    cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢; exact hDimsMode.1)
  have hBMode : if is4D then bDims = { c := heads, h := rB, w := cB } else bDims = { c := heads * rB, h := 1, w := cB } := by
    cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢; exact hDimsMode.2.1)
  have hOutMode : if is4D then outDims = { c := heads, h := m, w := n } else outDims = { c := heads * m, h := 1, w := n } := by
    cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢; exact hDimsMode.2.2)
  have hTyPixel : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal hySh ch r col =
        evalNeMatmulCell k scaleBits
          (fun ki => readA (if is4D then ch.val else ch.val / m) (if is4D then r.val else ch.val % m) ki)
          (fun ki => readB (if is4D then ch.val else ch.val / m) ki col.val) := fun ch r col => by
    have hNormAEq : ((is4D && aDims.h != 1) || trA) = ((is4D && rA != 1) || trA) := by
      cases h4 : is4D with | false => rfl | true => simp only [h4, ↓reduceIte] at hAMode; rw [hAMode]
    have hNormBEq : ((is4D && bDims.h != 1) || trB) = ((is4D && rB != 1) || trB) := by
      cases h4 : is4D with | false => rfl | true => simp only [h4, ↓reduceIte] at hBMode; rw [hBMode]
    have hRBEq : (if trB then outDims.w else k) = rB := by
      have hw : outDims.w = n := by cases h4 : is4D <;> (simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOutMode; rw [hOutMode])
      cases trB with | false => rfl | true => exact hw
    unfold evalCoreMatmulVal at hEval
    simp only [show (outTy.dtype != .fp16) = false by rw [hOutTy.1]; rfl, Bool.false_eq_true, ↓reduceIte] at hEval
    have hEval := eval_opt3_dep_match_eq haOrig hbOrig hOutTy.2.1 hEval
    dsimp only at hEval
    rw [hMode] at hEval; dsimp only at hEval
    have hEq := (List.cons.inj (Option.some.inj hEval)).1
    rw [tensorValToTensorLogical_eq_of_mk hOutTy.2.1 hySh hEq]
    exact evalNeMatmulCell_congr_mv
      (fun _ _ => condNeNorm_congr hNormAEq (rawMatmulIn_congr_pixel rfl (fun c' r' w' => (hAPix c' r' w').symm) _ _ _))
      (fun _ _ => condNeNorm_congr hNormBEq (rawMatmulIn_congr_pixel hRBEq (fun c' r' w' => (hBPix c' r' w').symm) _ _ _))
  clear hEval hMode hAPix hBPix haOrig hbOrig hOutTy hDimsMode
  -- Stages 1–4: generalize each stage tuple to atomic fvars to avoid exponential `if` nesting
  unfold buildCoreMatmulDagNodes; dsimp only
  generalize hpA : (if (is4D && (if trA then k else m) != 1) = true then ([DagAneNode.reshape aId nextSynthId aDims { c := heads * (if trA then k else m), h := 1, w := if trA then m else k } true], nextSynthId, nextSynthId + 1) else ([], aId, nextSynthId)) = pA
  rcases pA with ⟨packANodes, curA1, nid1⟩; dsimp only
  obtain ⟨cEnv1, tvA1, hshA1, hNid1Ge, hCurA1Lt, hCurA1Base, hPres1, hEnvA1, hValA1, hSat1⟩ :=
    packMatmulInput_sound (nid := nextSynthId) (aId := aId) (bId := bId) (outId := outId)
      hHPos hrAPos hcAPos haPos haSh hAMode hBaseLe hALt (Or.inl rfl) hAEnv hpA
  generalize hpB : (if (is4D && (if trB then n else k) != 1) = true then ([DagAneNode.reshape bId nid1 bDims { c := heads * (if trB then n else k), h := 1, w := if trB then k else n } true], nid1, nid1 + 1) else ([], bId, nid1)) = pB
  rcases pB with ⟨packBNodes, curB1, nid2⟩; dsimp only
  have hBaseLe1 : synthBase ≤ nid1 := Nat.le_trans hBaseLe hNid1Ge
  obtain ⟨cEnv2, tvB1, hshB1, hNid2Ge, hCurB1Lt, hCurB1Base, hPres2, hEnvB1, hValB1, hSat2⟩ :=
    packMatmulInput_sound (nid := nid1) (aId := aId) (bId := bId) (outId := outId)
      hHPos hrBPos hcBPos hbPos hbSh hBMode hBaseLe1 hBLt (Or.inr rfl)
      ((hPres1 bId (Nat.lt_of_lt_of_le hBLt hBaseLe)).trans hBEnv) hpB
  generalize htA : (if trA = true then ([DagAneNode.matmulTr curA1 nid2 heads k m], nid2, nid2 + 1) else ([], curA1, nid2)) = tA
  rcases tA with ⟨trANodes, curA2, nid3⟩; dsimp only
  have hBaseLe2 : synthBase ≤ nid2 := Nat.le_trans hBaseLe1 hNid2Ge
  obtain ⟨cEnv3, tvA2, hshA2, hNid3Ge, hCurA2Lt, hCurA2Base, hPres3, hEnvA2, hValA2, hSat3⟩ :=
    trMatmulInput_sound (tr := trA) (packFlag := is4D && rA != 1) (outR := m) (outC := k) (nid := nid2)
      (aId := aId) (bId := bId) (outId := outId) (origId := aId) (raw := rawA)
      hHPos hMPos hKPos rfl rfl hshA1 hBaseLe2 (Nat.lt_of_lt_of_le hCurA1Lt hNid2Ge) hCurA1Base (Or.inl rfl)
      ((hPres2 curA1 hCurA1Lt).trans hEnvA1) hValA1 htA
  generalize htB : (if trB = true then ([DagAneNode.matmulTr curB1 nid3 heads n k], nid3, nid3 + 1) else ([], curB1, nid3)) = tB
  rcases tB with ⟨trBNodes, curB2, nid4⟩; dsimp only
  have hBaseLe3 : synthBase ≤ nid3 := Nat.le_trans hBaseLe2 hNid3Ge
  obtain ⟨cEnv4, tvB2, hshB2, hNid4Ge, hCurB2Lt, hCurB2Base, hPres4, hEnvB2, hValB2, hSat4⟩ :=
    trMatmulInput_sound (tr := trB) (packFlag := is4D && rB != 1) (outR := k) (outC := n) (nid := nid3)
      (aId := aId) (bId := bId) (outId := outId) (origId := bId) (raw := rawB)
      hHPos hKPos hNPos rfl rfl hshB1 hBaseLe3 (Nat.lt_of_lt_of_le hCurB1Lt hNid3Ge) hCurB1Base (Or.inr rfl)
      ((hPres3 curB1 hCurB1Lt).trans hEnvB1) hValB1 htB
  clear hpA hpB htA htB
  have hBaseLe4 : synthBase ≤ nid4 := Nat.le_trans hBaseLe3 hNid4Ge
  have hNid14 : nid1 ≤ nid4 := Nat.le_trans hNid2Ge (Nat.le_trans hNid3Ge hNid4Ge)
  have hNid24 : nid2 ≤ nid4 := Nat.le_trans hNid3Ge hNid4Ge
  have hNid04 : nextSynthId ≤ nid4 := Nat.le_trans hNid1Ge hNid14
  have hEnvA2_4 : cEnv4 curA2 = some tvA2 := (hPres4 curA2 hCurA2Lt).trans hEnvA2
  have hPres24 : ∀ v < nid2, cEnv4 v = cEnv2 v := fun v hv => (hPres4 v (Nat.lt_of_lt_of_le hv hNid3Ge)).trans (hPres3 v hv)
  have hPres14 : ∀ v < nid1, cEnv4 v = cEnv1 v := fun v hv => (hPres24 v (Nat.lt_of_lt_of_le hv hNid2Ge)).trans (hPres2 v hv)
  have hPres4Base : ∀ v < nextSynthId, cEnv4 v = envBase v := fun v hv => (hPres14 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hPres1 v hv)
  have hOutEnv4 : cEnv4 outId = some tyVal := (hPres4Base outId (Nat.lt_of_lt_of_le hOutLt hBaseLe)).trans hOutEnv
  clear hNid1Ge hNid2Ge hNid3Ge hCurA1Lt hCurA1Base hCurB1Lt hCurB1Base hPres1 hPres2 hPres3 hEnvA1 hEnvB1
    hValA1 hValB1 hAEnv hBEnv hALt hBLt hrAPos hcAPos hrBPos hcBPos hBaseLe1 hBaseLe2 hBaseLe3
    haPos hbPos hAMode hBMode
  -- Stage 5: mmNodes (single `.neMatmul` or multi-slice + `.matmulJoin`)
  let needUnpack := is4D && m != 1
  have hPosMm : 0 < heads * m ∧ 0 < 1 ∧ 0 < n := ⟨Nat.mul_pos hHPos hMPos, Nat.zero_lt_one, hNPos⟩
  let tMm : Tensor UInt16 { c := heads * m, h := 1, w := n } := fun outCh _ ni =>
    evalNeMatmulCell k scaleBits (fun ki => readA (outCh.val / m) (outCh.val % m) ki) (fun ki => readB (outCh.val / m) ki ni.val)
  have hTMmEqCell : ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
      tMm outCh r ni =
        have hbi : outCh.val / m < heads := (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then tensorValToTensorLogical { c := heads * m, h := 1, w := k } tvA2 hshA2
              ⟨outCh.val / m * m + outCh.val % m, mul_add_lt_mul hbi (Nat.mod_lt _ hMPos)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then tensorValToTensorLogical { c := heads * k, h := 1, w := n } tvB2 hshB2
              ⟨outCh.val / m * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000) := fun outCh _ ni =>
    evalNeMatmulCell_congr_mv
      (fun ki hki => by simp only [hki, ↓reduceDIte]; exact (hValA2 ⟨outCh.val / m, (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt⟩ ⟨outCh.val % m, Nat.mod_lt _ hMPos⟩ ⟨ki, hki⟩).symm)
      (fun ki hki => by simp only [hki, ↓reduceDIte]; exact (hValB2 ⟨outCh.val / m, (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt⟩ ⟨ki, hki⟩ ni).symm)
  have hChooseMm : ∀ (cEnvPre : Env UInt16) (nidPre : Nat), synthBase ≤ nidPre → cEnvPre outId = some tyVal →
      let mmId := if needUnpack then nidPre else outId; let nidNext := if needUnpack then nidPre + 1 else nidPre
      ∃ (cEnvOut : Env UInt16) (tvOut : TensorVal UInt16) (hshOut : logicalToDims? tvOut.shape = some { c := heads * m, h := 1, w := n }),
        nidPre ≤ nidNext ∧ mmId < nidNext ∧ (needUnpack = true → synthBase ≤ mmId) ∧ (mmId < synthBase → mmId = outId) ∧
        (∀ v < nidPre, cEnvOut v = cEnvPre v) ∧ cEnvOut mmId = some tvOut ∧
        (∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
          tensorValToTensorLogical { c := heads * m, h := 1, w := n } tvOut hshOut outCh r ni = tMm outCh r ni) := by
    intro cEnvPre nidPre hPreGe hOutPre
    cases hNU : needUnpack with
    | true =>
      simp only [↓reduceIte]; let tvMm := tensorToTensorVal { c := heads * m, h := 1, w := n } tMm
      exact ⟨Env.set cEnvPre nidPre tvMm, tvMm, logicalToDims_of_4D hPosMm, Nat.le_succ _, Nat.lt_succ_self _,
        fun _ => hPreGe, fun hc => absurd hc (Nat.not_lt_of_ge hPreGe), fun v hv => envSet_ne (Nat.ne_of_lt hv),
        envSet_eq, fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPosMm]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hOutD : outDims = { c := heads * m, h := 1, w := n } := by
        cases h4 : is4D with
        | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOutMode; exact hOutMode
        | true =>
          have hm1 : m = 1 := bne_eq_false_iff_eq.mp (by dsimp only [needUnpack] at hNU; rwa [h4, Bool.true_and] at hNU)
          simp only [h4, ↓reduceIte] at hOutMode; rw [hOutMode, hm1, Nat.mul_one]
      have hySh' : logicalToDims? tyVal.shape = some { c := heads * m, h := 1, w := n } := by rw [hySh, hOutD]
      refine ⟨cEnvPre, tyVal, hySh', Nat.le_refl _, Nat.lt_of_lt_of_le hOutLt hPreGe, (fun hc => False.elim hc),
        fun _ => trivial, fun _ _ => rfl, hOutPre, fun outCh r ni => ?_⟩
      rw [tensorVal_eq_of_dims hOutD.symm hySh' hySh (ch2 := ⟨outCh.val, hOutD ▸ outCh.isLt⟩)
            (r2 := ⟨r.val, hOutD ▸ r.isLt⟩) (col2 := ⟨ni.val, hOutD ▸ ni.isLt⟩) rfl rfl rfl, hTyPixel]
      cases h4 : is4D with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, tMm]
      | true =>
        have hm1 : m = 1 := bne_eq_false_iff_eq.mp (by dsimp only [needUnpack] at hNU; rwa [h4, Bool.true_and] at hNU)
        simp only [↓reduceIte, hm1, Nat.div_one, Nat.mod_one, Nat.lt_one_iff.mp r.isLt, tMm]
  generalize hmmRes :
    (if m <= 16 then
      let mmId := if needUnpack then nid4 else outId; let nidNext := if needUnpack then nid4 + 1 else nid4
      ([DagAneNode.neMatmul curA2 curB2 mmId heads m k n 0 m scaleBits], mmId, nidNext)
    else
      let (slNodes, slIds, slMs, nidS) :=
        buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) nid4
      let mmId := if needUnpack then nidS else outId; let nidNext := if needUnpack then nidS + 1 else nidS
      (slNodes ++ [.matmulJoin slIds mmId heads m n slMs], mmId, nidNext)) = mmRes
  rcases mmRes with ⟨mmNodes, mmId, nid5⟩; dsimp only
  have hStage5 : ∃ (cEnv5 : Env UInt16) (tvMm : TensorVal UInt16)
      (hshMm : logicalToDims? tvMm.shape = some { c := heads * m, h := 1, w := n }),
      nid4 ≤ nid5 ∧ mmId < nid5 ∧ (needUnpack = true → synthBase ≤ mmId) ∧
      (∀ v < nid4, cEnv5 v = cEnv4 v) ∧ cEnv5 mmId = some tvMm ∧
      (∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
        tensorValToTensorLogical { c := heads * m, h := 1, w := n } tvMm hshMm outCh r ni = tMm outCh r ni) ∧
      (∀ cn ∈ mmNodes, NodeOk cEnv5 nid5 synthBase aId bId outId cn) := by
    have hCurA2Lt4 : curA2 < nid4 := Nat.lt_of_lt_of_le hCurA2Lt hNid4Ge
    have hABInOk : ∀ {nidX : Nat} (hle : nid4 ≤ nidX) (v : Nat), v ∈ [curA2, curB2] →
        v < nidX ∧ (v < synthBase → v = aId ∨ v = bId) := fun hle v hv => by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨Nat.lt_of_lt_of_le hCurA2Lt4 hle, fun h => Or.inl (hCurA2Base h)⟩
      · cases List.mem_singleton.mp hv'
        exact ⟨Nat.lt_of_lt_of_le hCurB2Lt hle, fun h => Or.inr (hCurB2Base h)⟩
    by_cases hm16 : m ≤ 16
    · simp only [hm16, ↓reduceIte, Prod.mk.injEq] at hmmRes; rcases hmmRes with ⟨rfl, rfl, rfl⟩
      obtain ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hMmBase, hPres5, hEnvMm, hValMm⟩ := hChooseMm cEnv4 nid4 hBaseLe4 hOutEnv4
      refine ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hPres5, hEnvMm, hValMm, fun cn hcn => ?_⟩
      cases List.mem_singleton.mp hcn
      exact ⟨⟨⟨hHPos, hMPos, by rw [Nat.zero_add]; exact Nat.le_refl m⟩, tvA2, tvB2, tvMm, hshA2, hshB2, hshMm,
          (hPres5 curA2 hCurA2Lt4).trans hEnvA2_4, (hPres5 curB2 hCurB2Lt).trans hEnvB2, hEnvMm, fun outCh r ni => by
            rw [hValMm outCh r ni, hTMmEqCell outCh r ni]; apply evalNeMatmulCell_congr_mv
            · intro ki hki; simp only [hki, ↓reduceDIte, Nat.zero_add]
            · intro ki hki; simp only [hki, ↓reduceDIte]⟩,
        hMmLt, hMmBase, hABInOk hNidLe⟩
    · simp only [hm16, ↓reduceIte] at hmmRes
      have hSlSound := buildMatmulSliceNodes_sound (curA := curA2) (curB := curB2) (heads := heads) (totalM := m)
        (k := k) (n := n) (scaleBits := scaleBits) ⟨hHPos, hMPos, hKPos, hNPos⟩ hshA2 hshB2
        (Vane.Tiling.ceilDiv m 16) 0 nid4 cEnv4 hCurA2Lt4 hCurB2Lt hEnvA2_4 hEnvB2
        (Or.inr (Nat.zero_add _ ▸ StripHelpers.ceilDiv_pred_mul_lt hMPos (Nat.zero_lt_succ 15)))
      generalize hslRes : buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) nid4 = slRes at hmmRes hSlSound
      rcases slRes with ⟨slNodes, slIds, slMs, nidS⟩; dsimp only at hmmRes hSlSound
      simp only [Prod.mk.injEq] at hmmRes; rcases hmmRes with ⟨rfl, rfl, rfl⟩
      obtain ⟨hSlNidEq, hSlIdsRange, cEnvS, tsSl, hPresS, hSlNodesSat, hJoinInputsS, hJoinPixS⟩ := hSlSound
      have hSlNidGe4 : nid4 ≤ nidS := hSlNidEq.symm ▸ Nat.le_add_right _ _
      obtain ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hMmBase, hPres5S, hEnvMm, hValMm⟩ :=
        hChooseMm cEnvS nidS (Nat.le_trans hBaseLe4 hSlNidGe4) ((hPresS outId (Nat.lt_of_lt_of_le hOutLt hBaseLe4)).trans hOutEnv4)
      have hSlNodesOk : ∀ cn ∈ slNodes, NodeOk cEnvS nidS synthBase aId bId outId cn := fun cn hSl => by
        rcases hSlNodesSat cn hSl with ⟨hsat, hlo, hhi, hins⟩
        exact ⟨hsat, hSlNidEq.symm ▸ hhi, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hlo)),
          fun v hv => hABInOk hSlNidGe4 v (hins ▸ hv)⟩
      refine ⟨cEnv5, tvMm, hshMm, Nat.le_trans hSlNidGe4 hNidLe, hMmLt, hMmGe,
        fun v hv => (hPres5S v (Nat.lt_of_lt_of_le hv hSlNidGe4)).trans (hPresS v hv), hEnvMm, hValMm, fun cn hcn => ?_⟩
      rcases List.mem_append.mp hcn with hSl | hJn
      · exact nodeOk_mono hNidLe hPres5S hSlNodesOk cn hSl
      · cases List.mem_singleton.mp hJn
        refine ⟨⟨hMPos, tvMm, hshMm, tsSl, hEnvMm,
            coreMatmulJoinInputs_of_agree hJoinInputsS (fun v hv => hPres5S v (hSlNidEq.symm ▸ (hSlIdsRange v hv).2)),
            fun outCh r ni => by
              rw [hValMm outCh r ni, hTMmEqCell outCh r ni]
              have hbi : outCh.val / m < heads := (Nat.div_lt_iff_lt_mul hMPos).mpr outCh.isLt; have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
              have h1 := hJoinPixS ⟨outCh.val / m, hbi⟩ (outCh.val % m) ni
                (Nat.zero_mul 16 ▸ Nat.zero_add _ ▸ hmi) (StripHelpers.lt_of_lt_ceilDiv_mul hmi (Nat.zero_lt_succ 15))
              simp only [Nat.zero_mul, Nat.zero_add, hbi, hmi, and_self, ↓reduceDIte] at h1; exact h1.symm⟩,
          hMmLt, hMmBase, fun v hv =>
            ⟨Nat.lt_of_lt_of_le (hSlNidEq.symm ▸ (hSlIdsRange v hv).2) hNidLe,
             fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 (hSlIdsRange v hv).1))⟩⟩
  clear hmmRes hTMmEqCell hChooseMm hOutEnv4 hEnvA2_4 hEnvB2 hValA2 hValB2 hCurA2Lt hCurA2Base hCurB2Lt hCurB2Base hBaseLe4
  obtain ⟨cEnv5, tvMm, hshMm, hNid5Ge, hMmOutLt, hMmOutGe, hPres5, hEnvMm, hValMm, hSat5⟩ := hStage5
  have hNid05 : nextSynthId ≤ nid5 := Nat.le_trans hNid04 hNid5Ge
  have hPres5_all : ∀ v < nextSynthId, cEnv5 v = envBase v := fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid04)).trans (hPres4Base v hv)
  refine ⟨cEnv5, hNid05, hPres5_all, fun cn hcn => ?_⟩
  simp only [List.mem_append] at hcn
  rcases hcn with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact nodeOk_mono (Nat.le_trans hNid14 hNid5Ge) (fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid14)).trans (hPres14 v hv)) hSat1 cn h1
  · exact nodeOk_mono (Nat.le_trans hNid24 hNid5Ge) (fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid24)).trans (hPres24 v hv)) hSat2 cn h2
  · exact nodeOk_mono (Nat.le_trans hNid4Ge hNid5Ge) (fun v hv => (hPres5 v (Nat.lt_of_lt_of_le hv hNid4Ge)).trans (hPres4 v hv)) hSat3 cn h3
  · exact nodeOk_mono hNid5Ge hPres5 hSat4 cn h4
  · exact hSat5 cn h5
  · by_cases hNU : needUnpack = true
    · simp only [show (is4D && m != 1) = true from hNU, ↓reduceIte, List.mem_singleton] at h6; subst h6
      have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hNU).1
      have hOut4D : outDims = { c := heads, h := m, w := n } := by
        simp only [h4, ↓reduceIte] at hOutMode; exact hOutMode
      refine ⟨⟨hPosMm, by rw [hOut4D]; dsimp only; rw [Nat.mul_one], tvMm, tyVal, hshMm, hySh,
          hEnvMm, (hPres5_all outId (Nat.lt_of_lt_of_le hOutLt hBaseLe)).trans hOutEnv, fun ch r col => ?_⟩,
        Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hBaseLe hNid05), fun _ => rfl,
        fun v hv => by cases List.mem_singleton.mp hv; exact ⟨hMmOutLt, fun hc => absurd hc (Nat.not_lt_of_ge (hMmOutGe hNU))⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hTyPixel ch r col, hValMm]
      have hOutH : outDims.h = m := congrArg TensorDims.h hOut4D
      have hOutW : outDims.w = n := congrArg TensorDims.w hOut4D
      have hrLtM : r.val < m := hOutH ▸ r.isLt; have hcolLtN : col.val < n := hOutW ▸ col.isLt
      have hDivMod : ((ch.val * outDims.h + r.val) * outDims.w + col.val) / (1 * n) = ch.val * m + r.val ∧
          ((ch.val * outDims.h + r.val) * outDims.w + col.val) % (1 * n) = col.val := by
        have hEq : (ch.val * outDims.h + r.val) * outDims.w + col.val = (ch.val * m + r.val) * n + col.val :=
          (congrArg (fun x => (ch.val * x + r.val) * outDims.w + col.val) hOutH).trans
            (congrArg (fun x => (ch.val * m + r.val) * x + col.val) hOutW)
        rw [hEq, Nat.one_mul]; exact ⟨mul_add_div (a := ch.val * m + r.val) hcolLtN, mul_add_mod (a := ch.val * m + r.val) hcolLtN⟩
      simp only [h4, ↓reduceIte, hDivMod.1, hDivMod.2, mul_add_div hrLtM, mul_add_mod hrLtM, Nat.mod_eq_of_lt hcolLtN,
        tMm, readA, readB, rA, rB, rawA, rawB]
    · rw [ite_eq_right (fun hp => absurd hp hNU)] at h6; cases h6

end Vane.Proofs
