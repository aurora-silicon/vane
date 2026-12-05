module

public import Vane.Spec.CoreFp16Sem
public import Vane.Spec.DagAneDesc
public import Vane.Backend.ValidateCoreToAne

@[expose] public section

/-!
# CoreIR → `DagAneNode` Semantic Equivalence & Matcher Specs for `reshape`, `transpose`, `matmul`

Helper submodule for `Vane.Proofs.V2.CoreToHwx` proving:
1. Decidable matcher specifications: `matchesCoreReshape_spec`, `matchesCoreTranspose_spec`,
   `matchesCoreMatmulTr_spec`, `matchesCoreNeMatmul_spec`, `matchesCoreMatmulJoin_spec`.
2. `permsEquivOnDims` soundness (`permsEquivOnDims_transposeReadCoord`).
3. Pure semantic equivalence of `evalReshape`, `evalTranspose`, and `evalCoreMatmulVal`
   (both 4D and head-stacked modes, optional `packA`/`packB`, `trA`/`trB`, single-slice or
   multi-slice `buildMatmulSliceNodes` + `matmulJoin`, optional `unpack`) against the extracted
   `DagAneNode` sequence from `buildCoreMatmulDagNodes`.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.IR
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. Local Arithmetic, `neNorm`, and Permutation Helpers
-- ============================================================================

theorem neNorm_idem_mv (u : UInt16) : neNorm (neNorm u) = neNorm u := by
  unfold neNorm
  by_cases h1 : u == 0x8000
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (u &&& 0x7c00) == 0x7c00
    · simp only [h2, ↓reduceIte]
      have h2eq : u &&& 0x7c00 = 0x7c00 := beq_iff_eq.mp h2
      have hne : u &&& 0xfc00 ≠ 0x8000 := by
        intro heq
        have hc : (u &&& 0xfc00) &&& 0x7c00 = 0x8000 &&& 0x7c00 := congrArg (· &&& 0x7c00) heq
        rw [UInt16.and_assoc] at hc
        change u &&& 0x7c00 = 0x0000 at hc
        rw [h2eq] at hc; cases hc
      have hfc : (u &&& 0xfc00) &&& 0x7c00 = 0x7c00 := by
        rw [UInt16.and_assoc]; exact h2eq
      have hfc2 : (u &&& 0xfc00) &&& 0xfc00 = u &&& 0xfc00 := by
        rw [UInt16.and_assoc]; rfl
      simp [beq_eq_false_iff_ne.mpr hne, hfc, hfc2]
    · simp [h1, h2]

theorem validPerm4_cases_mv {perm : Array Nat}
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true) :
    perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
    perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1] := by
  cases perm with
  | mk l =>
    cases l with
    | nil => simp at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp at hSz
      | cons b l2 =>
        cases l2 with
        | nil => simp at hSz
        | cons c l3 =>
          cases l3 with
          | nil => simp at hSz
          | cons d l4 =>
            cases l4 with
            | cons _ _ => simp at hSz
            | nil =>
              have ha0 : a = 0 := by simpa using h0
              subst ha0
              unfold isValidPerm at hV
              simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hV
              have hb : b < 4 := by have := hV.1 1 (by simp); simpa using this
              have hc : c < 4 := by have := hV.1 2 (by simp); simpa using this
              have hd : d < 4 := by have := hV.1 3 (by simp); simpa using this
              have hnd := hV.2
              simp [listNodupB] at hnd
              match b, c, d with
              | 1, 2, 3 => exact Or.inl rfl
              | 1, 3, 2 => exact Or.inr (Or.inl rfl)
              | 2, 1, 3 => exact Or.inr (Or.inr (Or.inl rfl))
              | 2, 3, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              | 3, 1, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              | 3, 2, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              | 0, _, _ | _, 0, _ | _, _, 0
              | 1, 1, _ | 1, _, 1 | _, 1, 1
              | 2, 2, _ | 2, _, 2 | _, 2, 2
              | 3, 3, _ | 3, _, 3 | _, 3, 3
              | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4 =>
                exfalso; omega

private theorem arr4_getD1_mv (a b c d : Nat) : (#[a, b, c, d]).getD 1 0 = b := rfl
private theorem arr4_getD2_mv (a b c d : Nat) : (#[a, b, c, d]).getD 2 0 = c := rfl
private theorem arr4_getD3_mv (a b c d : Nat) : (#[a, b, c, d]).getD 3 0 = d := rfl
private theorem arr4_getBang1_mv (a b c d : Nat) : (#[a, b, c, d])[1]! = b := rfl
private theorem arr4_getBang2_mv (a b c d : Nat) : (#[a, b, c, d])[2]! = c := rfl
private theorem arr4_getBang3_mv (a b c d : Nat) : (#[a, b, c, d])[3]! = d := rfl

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
  rcases hEq with ⟨⟨⟨⟨⟨⟨hSz1, hSz2⟩, h01⟩, h02⟩, hV1⟩, hV2⟩, hA1, hA2, hA3⟩
  have h1 := validPerm4_cases_mv hSz1 h01 hV1
  have h2 := validPerm4_cases_mv hSz2 h02 hV2
  have hchLt := ch.isLt
  have hrLt := r.isLt
  have hcolLt := col.isLt
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [dimAt, transposeReadCoord] at hA1 hA2 hA3 hOutC hOutH hOutW ⊢
    repeat (first | constructor | omega)

-- ============================================================================
-- 2. Matcher Specifications (`matchesCore*_spec`)
-- ============================================================================

private theorem list_nat_eq_of_beq : ∀ {a b : List Nat}, (a == b) = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have h1 : (x == y) = true ∧ (xs == ys) = true := by
      simpa [BEq.beq, List.beq, Bool.and_eq_true] using h
    rw [beq_iff_eq.mp h1.1, list_nat_eq_of_beq h1.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem matchesCoreReshape_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aApplyNorm : Bool} {cn : DagAneNode}
    (h : matchesCoreReshape rel aIn aInDims aOutDims aApplyNorm cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .reshape cIn cn.outId aInDims aOutDims aApplyNorm := by
  cases cn with
  | reshape cIn' cOut cInDims cOutDims cApplyNorm =>
    simp only [matchesCoreReshape, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, han⟩
    have h1 := tensorDims_eq_of_beq hid
    have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp han
    subst h1 h2 h3
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreReshape] at h

theorem matchesCoreTranspose_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aPerm : Array Nat} {cn : DagAneNode}
    (h : matchesCoreTranspose rel aIn aInDims aOutDims aPerm cn = true) :
    ∃ cIn cPerm, isRelated rel aIn cIn = true ∧
      permsEquivOnDims aInDims aPerm cPerm = true ∧
      cn = .transpose cIn cn.outId aInDims aOutDims cPerm := by
  cases cn with
  | transpose cIn' cOut cInDims cOutDims cPerm =>
    simp only [matchesCoreTranspose, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hpEq⟩
    have h1 := tensorDims_eq_of_beq hid
    have h2 := tensorDims_eq_of_beq hod
    subst h1 h2
    exact ⟨cIn', cPerm, hInRel, hpEq, rfl⟩
  | _ => simp [matchesCoreTranspose] at h

theorem matchesCoreMatmulTr_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aHeads aRows aCols : Nat} {cn : DagAneNode}
    (h : matchesCoreMatmulTr rel aIn aHeads aRows aCols cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .matmulTr cIn cn.outId aHeads aRows aCols := by
  cases cn with
  | matmulTr cIn' cOut cHeads cRows cCols =>
    simp only [matchesCoreMatmulTr, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hInRel, hh⟩, hr⟩, hc⟩
    subst hh hr hc
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreMatmulTr] at h

theorem matchesCoreNeMatmul_spec {rel : List (ValueId × ValueId)} {aA aB : ValueId}
    {aHeads aM aK aN aM0 aTotalM : Nat} {aScaleBits : UInt16} {cn : DagAneNode}
    (h : matchesCoreNeMatmul rel aA aB aHeads aM aK aN aM0 aTotalM aScaleBits cn = true) :
    ∃ cA cB, isRelated rel aA cA = true ∧ isRelated rel aB cB = true ∧
      cn = .neMatmul cA cB cn.outId aHeads aM aK aN aM0 aTotalM aScaleBits := by
  cases cn with
  | neMatmul cA' cB' cOut cHeads cM cK cN cM0 cTotalM cScaleBits =>
    simp only [matchesCoreNeMatmul, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hARel, hBRel⟩, hh⟩, hm⟩, hk⟩, hn⟩, hm0⟩, htm⟩, hsc⟩
    subst hh hm hk hn hm0 htm hsc
    exact ⟨cA', cB', hARel, hBRel, rfl⟩
  | _ => simp [matchesCoreNeMatmul] at h

theorem matchesCoreMatmulJoin_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aHeads aTotalM aN : Nat} {aSliceMs : List Nat} {cn : DagAneNode}
    (h : matchesCoreMatmulJoin rel aInIds aHeads aTotalM aN aSliceMs cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .matmulJoin cInIds cn.outId aHeads aTotalM aN aSliceMs := by
  cases cn with
  | matmulJoin cInIds cOut cHeads cTotalM cN cSliceMs =>
    simp only [matchesCoreMatmulJoin, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hAllR, hh⟩, htm⟩, hn⟩, hms⟩
    have h1 := beq_iff_eq.mp hh
    have h2 := beq_iff_eq.mp htm
    have h3 := beq_iff_eq.mp hn
    have h4 := list_nat_eq_of_beq hms
    subst h1 h2 h3 h4
    exact ⟨cInIds, hAllR, rfl⟩
  | _ => simp [matchesCoreMatmulJoin] at h

-- ============================================================================
-- 3. `CoreNodeSatisfied` Predicates for the 5 New Node Constructors
-- ============================================================================

def CoreMatmulJoinInputs (cEnv : Env UInt16) (heads n : Nat) :
    List ValueId → List Nat → List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n }) → Prop
  | [], [], [] => True
  | v :: vs, mi :: ms, ⟨mi', t⟩ :: ts =>
    mi' = mi ∧
    (∃ (tVal : TensorVal UInt16) (hsh : tVal.shape = [1, heads * mi', 1, n]),
      cEnv v = some tVal ∧
      ∀ ch r col, t ch r col = tensorValToTensor { c := heads * mi', h := 1, w := n } tVal hsh ch r col) ∧
    CoreMatmulJoinInputs cEnv heads n vs ms ts
  | _, _, _ => False

theorem coreMatmulJoinInputs_of_agree {cEnv1 cEnv2 : Env UInt16} {heads n : Nat} :
    ∀ {vs : List ValueId} {ms : List Nat}
      {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      CoreMatmulJoinInputs cEnv1 heads n vs ms ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreMatmulJoinInputs cEnv2 heads n vs ms ts
  | [], [], [], _, _ => trivial
  | v :: vs, mi :: ms, ⟨mi', t⟩ :: ts, ⟨hmi, ⟨tVal, hsh, h1, heq⟩, hrest⟩, hAgree =>
    ⟨hmi, ⟨tVal, hsh, by rw [hAgree v (List.mem_cons_self ..)]; exact h1, heq⟩,
      coreMatmulJoinInputs_of_agree hrest (fun w hw => hAgree w (List.mem_cons_of_mem _ hw))⟩
  | [], [], _ :: _, h, _ | [], _ :: _, [], h, _ | _ :: _, [], [], h, _
  | [], _ :: _, _ :: _, h, _ | _ :: _, [], _ :: _, h, _ | _ :: _, _ :: _, [], h, _ => False.elim h

theorem evalMatmulJoinPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : ∀ aVid cVid, isRelated rel aVid cVid = true →
      ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
        ∃ (cVal : TensorVal UInt16) (hsh : cVal.shape = [1, d.c, d.h, d.w]),
          cEnvFinal cVid = some cVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            t ch r col = tensorValToTensor d cVal hsh ch r col) :
    ∀ {heads n : Nat} {aInIds cInIds : List ValueId} {sliceMs : List Nat}
      {tsA tsC : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      allRelated rel aInIds cInIds = true →
      lookupDagMatmulJoinInputs vEnv heads n aInIds sliceMs = some tsA →
      CoreMatmulJoinInputs cEnvFinal heads n cInIds sliceMs tsC →
      ∀ bi row (ni : Fin n),
        evalMatmulJoinPixel heads n tsA bi row ni = evalMatmulJoinPixel heads n tsC bi row ni
  | _, _, [], [], [], [], [], _, _, _, _, _, _ => rfl
  | heads, n, a :: as, c :: cs, mi :: ms, tsA, tsC, hAllR, hLuA, hCmi, bi, row, ni => by
    simp only [allRelated, Bool.and_eq_true] at hAllR
    unfold lookupDagMatmulJoinInputs at hLuA
    cases hLu0 : lookupDagVal vEnv a with
    | none => simp [hLu0] at hLuA
    | some val0 =>
      rcases val0 with ⟨dA0, tA0⟩
      cases hLuRest : lookupDagMatmulJoinInputs vEnv heads n as ms with
      | none => simp [hLu0, hLuRest] at hLuA
      | some tsARest =>
        simp only [hLu0, hLuRest] at hLuA
        split at hLuA
        · rename_i hCond0
          subst hCond0
          cases hLuA
          cases tsC with
          | nil => exact False.elim hCmi
          | cons elemC tsCRest =>
            rcases elemC with ⟨miC, tC0⟩
            rcases hCmi with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCmiRest⟩
            obtain ⟨cVal0', hsh0', hcEnv0', htA0Eq⟩ :=
              hRel a c hAllR.1 { c := heads * miC, h := 1, w := n } tA0 hLu0
            have hValEq : cVal0' = cVal0 := Option.some.inj (hcEnv0'.symm.trans hcEnv0)
            subst hValEq
            unfold evalMatmulJoinPixel
            by_cases hc : row < miC ∧ bi < heads
            · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
              dsimp only
              have hA := htA0Eq ⟨bi * miC + row, by
                calc bi * miC + row < bi * miC + miC := Nat.add_lt_add_left hc.1 _
                  _ = (bi + 1) * miC := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * miC := Nat.mul_le_mul_right miC hc.2⟩ ⟨0, Nat.zero_lt_one⟩ ni
              have hC := htC0Eq ⟨bi * miC + row, by
                calc bi * miC + row < bi * miC + miC := Nat.add_lt_add_left hc.1 _
                  _ = (bi + 1) * miC := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * miC := Nat.mul_le_mul_right miC hc.2⟩ ⟨0, Nat.zero_lt_one⟩ ni
              rw [hA, hC]
            · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
              exact evalMatmulJoinPixel_of_allRelated hRel hAllR.2 hLuRest hCmiRest bi (row - miC) ni
        · cases hLuA
  | _, _, [], _ :: _, _, _, _, hAllR, _, _, _, _, _ | _, _, _ :: _, [], _, _, _, hAllR, _, _, _, _, _ => by
    cases hAllR
  | _, _, _ :: _, _ :: _, [], _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], _ :: _, _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], _ :: _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], [], _ :: _, _, _, hCmi, _, _, _ => False.elim hCmi

def ReshapeSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId)
    (inDims outDims : TensorDims) (applyNorm : Bool) : Prop :=
  ∃ (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (txVal tyVal : TensorVal UInt16)
    (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
    (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let inHw := inDims.h * inDims.w
      have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
      have hFlatLt : flat < inDims.c * inHw := by
        have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
          have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
          Nat.mul_le_mul_right _ hA
        rw [Nat.add_mul, Nat.one_mul] at hB
        have hcol := col.isLt
        have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
        omega
      let v := tensorValToTensor inDims txVal hx
        ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      tensorValToTensor outDims tyVal hy ch r col = if applyNorm then neNorm v else v

def TransposeSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId)
    (inDims outDims : TensorDims) (perm : Array Nat) : Prop :=
  ∃ (txVal tyVal : TensorVal UInt16)
    (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
    (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      tensorValToTensor outDims tyVal hy ch r col =
        if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
          tensorValToTensor inDims txVal hx ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
        else 0x0000

def MatmulTrSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId) (heads rows cols : Nat) : Prop :=
  ∃ (hPos : 0 < heads ∧ 0 < rows ∧ 0 < cols)
    (txVal tyVal : TensorVal UInt16)
    (hx : txVal.shape = [1, heads * rows, 1, cols])
    (hy : tyVal.shape = [1, heads * cols, 1, rows]),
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
      tensorValToTensor { c := heads * cols, h := 1, w := rows } tyVal hy outCh r outW =
        neNorm (tensorValToTensor { c := heads * rows, h := 1, w := cols } txVal hx
          ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)

def NeMatmulSatisfied (cEnv : Env UInt16) (cA cB cOut : ValueId)
    (heads m k n m0 totalM : Nat) (scaleBits : UInt16) : Prop :=
  ∃ (hPos : 0 < heads ∧ 0 < m ∧ m0 + m ≤ totalM)
    (taVal tbVal tyVal : TensorVal UInt16)
    (ha : taVal.shape = [1, heads * totalM, 1, k])
    (hb : tbVal.shape = [1, heads * k, 1, n])
    (hy : tyVal.shape = [1, heads * m, 1, n]),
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
      tensorValToTensor { c := heads * m, h := 1, w := n } tyVal hy outCh r ni =
        evalNeMatmulCell k scaleBits
          (fun ki =>
            if hki : ki < k then
              tensorValToTensor { c := heads * totalM, h := 1, w := k } taVal ha
                ⟨bi * totalM + (m0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩
            else 0x0000)
          (fun ki =>
            if hki : ki < k then
              have hBCh : bi * k + ki < heads * k :=
                calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                  _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k hbi
              tensorValToTensor { c := heads * k, h := 1, w := n } tbVal hb
                ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
            else 0x0000)

def MatmulJoinSatisfied (cEnv : Env UInt16) (cInIds : List ValueId) (cOut : ValueId)
    (heads totalM n : Nat) (sliceMs : List Nat) : Prop :=
  ∃ (_hTotPos : 0 < totalM)
    (tyVal : TensorVal UInt16)
    (hy : tyVal.shape = [1, heads * totalM, 1, n])
    (ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })),
    cEnv cOut = some tyVal ∧
    CoreMatmulJoinInputs cEnv heads n cInIds sliceMs ts ∧
    ∀ (outCh : Fin (heads * totalM)) (r : Fin 1) (ni : Fin n),
      tensorValToTensor { c := heads * totalM, h := 1, w := n } tyVal hy outCh r ni =
        evalMatmulJoinPixel heads n ts (outCh.val / totalM) (outCh.val % totalM) ni

-- ============================================================================
-- 4. Semantic Equivalence of `evalReshape` and `evalTranspose`
-- ============================================================================

theorem flatIdx4D_recomb (d : TensorDims) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    {flat : Nat} (hLt : flat < d.c * (d.h * d.w)) :
    flatIdx4D d (flat / (d.h * d.w)) ((flat % (d.h * d.w)) / d.w) ((flat % (d.h * d.w)) % d.w) = flat := by
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hPos.2.1 hPos.2.2
  unfold flatIdx4D
  have h1 : (flat % (d.h * d.w)) / d.w * d.w + (flat % (d.h * d.w)) % d.w = flat % (d.h * d.w) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : flat / (d.h * d.w) * (d.h * d.w) + flat % (d.h * d.w) = flat := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have _ := hLt; have _ := hHwPos
  omega

theorem evalReshape_pixel_eq
    {inDims outDims : TensorDims} {targetShape : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
    (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
    (hEv : evalReshape targetShape txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
    have hFlatLt : flat < inDims.c * inHw := by
      have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
        have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
        Nat.mul_le_mul_right _ hA
      rw [Nat.add_mul, Nat.one_mul] at hB
      have hcol := col.isLt
      have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
      omega
    tensorValToTensor outDims tyVal hy ch r col =
      tensorValToTensor inDims txVal hx
        ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩ := by
  unfold evalReshape at hEv
  split at hEv
  · split at hEv
    · simp only [Option.some.injEq] at hEv
      subst hEv
      dsimp only [tensorValToTensor]
      congr 1
      apply Fin.ext
      dsimp only
      have hFlatEq : flatIdx4D outDims ch.val r.val col.val =
          (ch.val * outDims.h + r.val) * outDims.w + col.val := by
        unfold flatIdx4D; rw [Nat.add_mul, Nat.mul_assoc]
      have hFlatLt : ((ch.val * outDims.h + r.val) * outDims.w + col.val) < inDims.c * (inDims.h * inDims.w) := by
        have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
          have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
          Nat.mul_le_mul_right _ hA
        rw [Nat.add_mul, Nat.one_mul] at hB
        have hcol := col.isLt
        have hAssoc : inDims.c * (inDims.h * inDims.w) = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
        omega
      rw [hFlatEq, flatIdx4D_recomb inDims hInPos hFlatLt]
    · cases hEv
  · cases hEv

private theorem unflatten_flatIdx4D_mv (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have hwPos : 0 < d.w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hhwPos : 0 < d.h * d.w := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwPos
  have hidxLt : flatIdx4D d ch.val r.val col.val < d.c * (d.h * d.w) := by
    have := flatIdx4D_lt d ch r col
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using this
  have hremLt : r.val * d.w + col.val < d.h * d.w := by
    have h1 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right d.w r.isLt)
  have hflatEq : flatIdx4D d ch.val r.val col.val = (r.val * d.w + col.val) + ch.val * (d.h * d.w) := by
    unfold flatIdx4D; rw [Nat.add_assoc, Nat.add_comm]
  have hdiv0 : flatIdx4D d ch.val r.val col.val / (d.c * (d.h * d.w)) = 0 := Nat.div_eq_of_lt hidxLt
  have hmod0 : flatIdx4D d ch.val r.val col.val % (d.c * (d.h * d.w)) = flatIdx4D d ch.val r.val col.val :=
    Nat.mod_eq_of_lt hidxLt
  have hdiv1 : flatIdx4D d ch.val r.val col.val / (d.h * d.w) = ch.val := by
    rw [hflatEq, Nat.add_mul_div_right _ _ hhwPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
  have hmod1 : flatIdx4D d ch.val r.val col.val % (d.h * d.w) = r.val * d.w + col.val := by
    rw [hflatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
  have hdiv2 : (r.val * d.w + col.val) / d.w = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwPos, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
  have hmod2 : (r.val * d.w + col.val) % d.w = col.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  simp only [unflatten, shapeProd, Nat.mul_one, hdiv0, hmod0, hdiv1, hmod1, hdiv2, hmod2,
    Nat.div_one]

theorem evalTranspose_pixel_eq
    {inDims outDims : TensorDims} {perm : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
    (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true)
    (hOutC : outDims.c = dimAt inDims perm[1]!)
    (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hEv : evalTranspose perm txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let inC := transposeReadCoord perm ch.val r.val col.val 1
    let inH := transposeReadCoord perm ch.val r.val col.val 2
    let inW := transposeReadCoord perm ch.val r.val col.val 3
    tensorValToTensor outDims tyVal hy ch r col =
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        tensorValToTensor inDims txVal hx ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000 := by
  unfold evalTranspose at hEv
  split at hEv
  · dsimp only at hEv
    split at hEv
    · simp only [Option.some.injEq] at hEv
      have hCases := validPerm4_cases_mv hSz h0 hV
      have hOutSh : transposeShape txVal.shape perm = [1, outDims.c, outDims.h, outDims.w] := by
        rw [← hEv] at hy; exact hy
      have hUnf : unflatten (transposeShape txVal.shape perm) (flatIdx4D outDims ch.val r.val col.val) =
          [0, ch.val, r.val, col.val] := by
        rw [hOutSh]; exact unflatten_flatIdx4D_mv outDims ch r col
      have hTxLen : txVal.shape.length = 4 := by rw [hx]; rfl
      have hFIdxEq : ∀ a b c, flatIndex txVal.shape [0, a, b, c] = flatIdx4D inDims a b c := fun a b c => by
        rw [hx]
        simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        rw [Nat.add_assoc]
      have hInCoords : (List.range 4).map (fun a => [0, ch.val, r.val, col.val].getD ((invPerm perm).getD a 0) 0) =
          [0, transposeReadCoord perm ch.val r.val col.val 1,
              transposeReadCoord perm ch.val r.val col.val 2,
              transposeReadCoord perm ch.val r.val col.val 3] := by
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hBounds : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
          transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
          transposeReadCoord perm ch.val r.val col.val 3 < inDims.w := by
        have hch := ch.isLt; have hr := r.isLt; have hcol := col.isLt
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [dimAt, transposeReadCoord] at hOutC hOutH hOutW ⊢; omega
      have hFlt : flatIdx4D inDims (transposeReadCoord perm ch.val r.val col.val 1)
          (transposeReadCoord perm ch.val r.val col.val 2)
          (transposeReadCoord perm ch.val r.val col.val 3) < shapeProd txVal.shape := by
        rw [hx]
        exact flatIdx4D_lt inDims ⟨_, hBounds.1⟩ ⟨_, hBounds.2.1⟩ ⟨_, hBounds.2.2⟩
      subst hEv
      dsimp only [tensorValToTensor]
      rw [hUnf, hTxLen, hInCoords, hFIdxEq]
      simp only [hFlt, hBounds, and_self, ↓reduceDIte]
    · cases hEv
  · cases hEv

-- ============================================================================
-- 5. `parseCoreMatmulMode?`, `buildMatmulSliceNodes`, & `buildCoreMatmulDagNodes`
-- ============================================================================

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
  split at h
  · cases h
  · rename_i hScOk
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hScOk
    have hFin : f16IsFinite scaleBits = true := by
      cases hf : f16IsFinite scaleBits with | true => rfl | false => exact absurd hf hScOk.1
    cases htrA : trA <;> cases htrB : trB <;>
      simp only [htrA, htrB, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    · -- trA = false, trB = false
      split at h
      · split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨hCab, hKeq⟩, hOc⟩, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
          refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
        · cases h
      · rename_i hNot4D
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNot4D
        have haH1 : aD.h = 1 := by omega
        have hbH1 : bD.h = 1 := by omega
        split at h
        · rename_i h' m' k' n' hDims
          split at h
          · rename_i hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
            split at hDims
            · rename_i hDiv1
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hDiv1
              split at hDims
              · rename_i hDiv2
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hDiv2
                simp only [Option.some.injEq, Prod.mk.injEq] at hDims
                rcases hDims with ⟨rfl, rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                rcases hCond with ⟨⟨⟨hOc, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
                have hBcEq : bD.c / aD.w * aD.w = bD.c := by
                  have := Nat.div_add_mod bD.c aD.w; rw [hDiv1.2, Nat.add_zero] at this; rwa [Nat.mul_comm]
                have hAcEq : bD.c / aD.w * (aD.c / (bD.c / aD.w)) = aD.c := by
                  have := Nat.div_add_mod aD.c (bD.c / aD.w); rw [hDiv2.2, Nat.add_zero] at this; exact this
                refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
              · cases hDims
            · cases hDims
          · cases h
        · cases h
    · -- trA = false, trB = true
      split at h
      · split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨hCab, hKeq⟩, hOc⟩, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
          refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
        · cases h
      · rename_i hNot4D
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNot4D
        have haH1 : aD.h = 1 := by omega
        have hbH1 : bD.h = 1 := by omega
        split at h
        · rename_i h' m' k' n' hDims
          split at h
          · rename_i hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
            split at hDims
            · rename_i hW
              have hW : aD.w = bD.w := beq_iff_eq.mp hW
              simp only [Option.some.injEq, Prod.mk.injEq] at hDims
              rcases hDims with ⟨rfl, rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
              rcases hCond with ⟨⟨⟨hOc, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
              refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
            · cases hDims
          · cases h
        · cases h
    · -- trA = true, trB = false
      split at h
      · split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨hCab, hKeq⟩, hOc⟩, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
          refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
        · cases h
      · rename_i hNot4D
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNot4D
        have haH1 : aD.h = 1 := by omega
        have hbH1 : bD.h = 1 := by omega
        split at h
        · rename_i h' m' k' n' hDims
          split at h
          · rename_i hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
            split at hDims
            · rename_i hC
              have hC : aD.c = bD.c := beq_iff_eq.mp hC
              simp only [Option.some.injEq, Prod.mk.injEq] at hDims
              rcases hDims with ⟨rfl, rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
              rcases hCond with ⟨⟨⟨hOc, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
              refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
            · cases hDims
          · cases h
        · cases h
    · -- trA = true, trB = true
      split at h
      · split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨hCab, hKeq⟩, hOc⟩, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
          refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
        · cases h
      · rename_i hNot4D
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNot4D
        have haH1 : aD.h = 1 := by omega
        have hbH1 : bD.h = 1 := by omega
        split at h
        · rename_i h' m' k' n' hDims
          split at h
          · rename_i hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h4d, hH, hM, hK, hN⟩; subst h4d hH hM hK hN
            split at hDims
            · rename_i hCW
              have hCW : aD.c = bD.w := beq_iff_eq.mp hCW
              simp only [Option.some.injEq, Prod.mk.injEq] at hDims
              rcases hDims with ⟨rfl, rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
              rcases hCond with ⟨⟨⟨hOc, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
              refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
            · cases hDims
          · cases h
        · cases h

/-- Satisfaction predicate for the 4 node kinds emitted by `buildCoreMatmulDagNodes`. -/
def MatmulSubNodeSatisfied (cEnv : Env UInt16) : DagAneNode → Prop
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
  | reshape cIn cOut inD outD an =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, hc, tx, ty, hx, hy, h1, h2, heq⟩
    have hIn1 : cEnv2 cIn = cEnv1 cIn := hIn cIn (by simp [DagAneNode.inIds])
    exact ⟨hp, hc, tx, ty, hx, hy, by rw [hIn1]; exact h1, by rw [hOut]; exact h2, heq⟩
  | matmulTr cIn cOut h r c =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, tx, ty, hx, hy, h1, h2, heq⟩
    have hIn1 : cEnv2 cIn = cEnv1 cIn := hIn cIn (by simp [DagAneNode.inIds])
    exact ⟨hp, tx, ty, hx, hy, by rw [hIn1]; exact h1, by rw [hOut]; exact h2, heq⟩
  | neMatmul cA cB cOut h m k n m0 tot sc =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, ta, tb, ty, ha, hb, hy, h1, h2, h3, heq⟩
    have hInA : cEnv2 cA = cEnv1 cA := hIn cA (by simp [DagAneNode.inIds])
    have hInB : cEnv2 cB = cEnv1 cB := hIn cB (by simp [DagAneNode.inIds])
    exact ⟨hp, ta, tb, ty, ha, hb, hy, by rw [hInA]; exact h1, by rw [hInB]; exact h2, by rw [hOut]; exact h3, heq⟩
  | matmulJoin cIns cOut h tot n ms =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, ty, hy, ts, h1, h2, heq⟩
    exact ⟨hp, ty, hy, ts, by rw [hOut]; exact h1, coreMatmulJoinInputs_of_agree h2 hIn, heq⟩
  | _ => exact False.elim hsat

private theorem tensorValToTensor_tensorToTensorVal_mv (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

private theorem evalNeMatmulCell_congr_mv {k : Nat} {sc : UInt16}
    {a1 a2 b1 b2 : Nat → UInt16}
    (ha : ∀ ki < k, a1 ki = a2 ki) (hb : ∀ ki < k, b1 ki = b2 ki) :
    evalNeMatmulCell k sc a1 b1 = evalNeMatmulCell k sc a2 b2 := by
  unfold evalNeMatmulCell
  have hFold : ∀ (l : List Nat) (acc : MacAcc), (∀ ki ∈ l, ki < k) →
      l.foldl (fun a ki => macAdd a (macProd (a1 ki) (b1 ki))) acc =
      l.foldl (fun a ki => macAdd a (macProd (a2 ki) (b2 ki))) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hx : x < k := hlt x (List.mem_cons_self ..)
      rw [ha x hx, hb x hx]
      exact ih _ (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
  rw [hFold (List.range k) { val := 0, posInf := false, negInf := false } (fun ki hki => List.mem_range.mp hki)]

private theorem envSet_ne {env : Env UInt16} {k v : Nat} {val : TensorVal UInt16} (h : v ≠ k) :
    Env.set env k val v = env v := by
  simp [Env.set, beq_false_of_ne h]

private theorem envSet_eq {env : Env UInt16} {k : Nat} {val : TensorVal UInt16} :
    Env.set env k val k = some val := by
  simp [Env.set]

/-- Soundness of `buildMatmulSliceNodes`: constructs an extended environment on `[nextId, nextId + rem)`
    satisfying every slice `.neMatmul` node and producing `CoreMatmulJoinInputs` whose
    `evalMatmulJoinPixel` matches the full matmul tensor on `[si * 16, min totalM ((si + rem) * 16))`. -/
theorem buildMatmulSliceNodes_sound
    {curA curB : Nat} {heads totalM k n : Nat} {scaleBits : UInt16}
    {taVal tbVal : TensorVal UInt16}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (ha : taVal.shape = [1, heads * totalM, 1, k])
    (hb : tbVal.shape = [1, heads * k, 1, n]) :
    let ta := tensorValToTensor { c := heads * totalM, h := 1, w := k } taVal ha
    let tb := tensorValToTensor { c := heads * k, h := 1, w := n } tbVal hb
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
    refine ⟨by simp [buildMatmulSliceNodes], (fun _ hm => by cases hm), cEnv0, [],
      (fun _ _ => rfl), (fun _ hm => by cases hm), trivial, (fun _ _ _ _ hlt => by omega)⟩
  | succ rem' ih =>
    intro si nextId cEnv0 hALt hBLt hAEnv hBEnv hLim
    have hM0Lt : si * 16 < totalM := by
      rcases hLim with h0 | hlt
      · omega
      · have : si ≤ si + (rem' + 1) - 1 := by omega
        have : si * 16 ≤ (si + (rem' + 1) - 1) * 16 := Nat.mul_le_mul_right 16 this
        omega
    let m0 := si * 16
    let mi := min 16 (totalM - m0)
    have hmiPos : 0 < mi := by dsimp only [mi]; omega
    have hmiBound : m0 + mi ≤ totalM := by dsimp only [mi]; omega
    let sliceT : Tensor UInt16 { c := heads * mi, h := 1, w := n } := fun outCh _ ni =>
      let bi := outCh.val / mi
      let mi' := outCh.val % mi
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads mi ▸ (outCh.isLt : outCh.val < heads * mi))
      have hmi' : mi' < mi := Nat.mod_lt _ hmiPos
      have hm0mi : m0 + mi' < totalM := by omega
      have hACh : bi * totalM + (m0 + mi') < heads * totalM :=
        calc bi * totalM + (m0 + mi') < bi * totalM + totalM := Nat.add_lt_add_left hm0mi _
          _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * totalM + (m0 + mi'), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    let tvSlice := tensorToTensorVal { c := heads * mi, h := 1, w := n } sliceT
    let cEnvMid := Env.set cEnv0 nextId tvSlice
    have hAMid : cEnvMid curA = some taVal := by dsimp only [cEnvMid]; rw [envSet_ne (by omega)]; exact hAEnv
    have hBMid : cEnvMid curB = some tbVal := by dsimp only [cEnvMid]; rw [envSet_ne (by omega)]; exact hBEnv
    have hLimRest : rem' = 0 ∨ (si + 1 + rem' - 1) * 16 < totalM := by
      cases rem' with
      | zero => exact Or.inl rfl
      | succ r'' =>
        rcases hLim with h0 | hlt
        · omega
        · have hEqIdx : si + 1 + (r'' + 1) - 1 = si + (r'' + 1 + 1) - 1 := by omega
          exact Or.inr (hEqIdx ▸ hlt)
    obtain ⟨hNidRest, hIdsRest, cEnv1, tsRest, hPresRest, hNodesRest, hJoinRest, hPixRest⟩ :=
      ih (si + 1) (nextId + 1) cEnvMid (by omega) (by omega) hAMid hBMid hLimRest
    have hSelfEnv : cEnv1 nextId = some tvSlice := by
      rw [hPresRest nextId (Nat.lt_succ_self _)]; dsimp only [cEnvMid]; exact envSet_eq
    have hAEnv1 : cEnv1 curA = some taVal := by rw [hPresRest curA (by omega)]; exact hAMid
    have hBEnv1 : cEnv1 curB = some tbVal := by rw [hPresRest curB (by omega)]; exact hBMid
    dsimp only [buildMatmulSliceNodes]
    have hAddEq : nextId + 1 + rem' = nextId + (rem' + 1) := by omega
    have hNidEq : (buildMatmulSliceNodes curA curB heads totalM k n scaleBits (si + 1) rem' (nextId + 1)).2.2.2 = nextId + (rem' + 1) := by
      rw [hNidRest, hAddEq]
    refine ⟨hNidEq, ?_, cEnv1, ⟨mi, sliceT⟩ :: tsRest, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      · have hR := hIdsRest v hv'
        exact ⟨Nat.le_trans (Nat.le_succ _) hR.1, hAddEq ▸ hR.2⟩
    · intro v hv
      rw [hPresRest v (by omega)]; dsimp only [cEnvMid]; exact envSet_ne (by omega)
    · intro cn hcn
      rcases List.mem_cons.mp hcn with rfl | hcn'
      · refine ⟨⟨⟨hPos.1, hmiPos, hmiBound⟩, taVal, tbVal, tvSlice, ha, hb, rfl, hAEnv1, hBEnv1, hSelfEnv,
            fun outCh r ni => by
              rw [tensorValToTensor_tensorToTensorVal_mv]⟩,
          Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _), rfl⟩
      · have ⟨hsat, hlo, hhi, hins⟩ := hNodesRest cn hcn'
        exact ⟨hsat, Nat.le_trans (Nat.le_succ _) hlo, hAddEq ▸ hhi, hins⟩
    · exact ⟨rfl, ⟨tvSlice, rfl, hSelfEnv, fun ch r col => by rw [tensorValToTensor_tensorToTensorVal_mv]⟩, hJoinRest⟩
    · intro bi remM ni hTotLt hRemLt
      unfold evalMatmulJoinPixel
      by_cases hlt : remM < mi
      · have hc : remM < mi ∧ bi.val < heads := ⟨hlt, bi.isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        have hDivMi : (bi.val * mi + remM) / mi = bi.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmiPos, Nat.div_eq_of_lt hlt, Nat.zero_add]
        have hModMi : (bi.val * mi + remM) % mi = remM := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        simp only [sliceT, fullT, bi.isLt, hTotLt, and_self, ↓reduceDIte, hDivMi, hModMi, m0]
      · have hc : ¬(remM < mi ∧ bi.val < heads) := fun h => hlt h.1
        rw [dite_eq_right_of_eq_false (eq_false hc)]
        have hmiEq16 : mi = 16 := by dsimp only [mi]; omega
        have h1 : (si + 1) * 16 + (remM - mi) = si * 16 + remM := by omega
        have h2 : remM - mi < rem' * 16 := by omega
        simpa [h1] using hPixRest bi (remM - mi) ni (by omega) h2

/-- Full soundness of `buildCoreMatmulDagNodes` against `evalCoreMatmulVal`. -/
theorem buildCoreMatmulDagNodes_sound
    {aId bId outId synthBase nextSynthId : Nat}
    {aDims bDims outDims : TensorDims} {outTy : TensorType}
    {is4D trA trB : Bool} {heads m k n : Nat} {scaleBits : UInt16}
    {taVal tbVal tyVal : TensorVal UInt16} {envBase : Env UInt16}
    (haPos : 0 < aDims.c ∧ 0 < aDims.h ∧ 0 < aDims.w)
    (hbPos : 0 < bDims.c ∧ 0 < bDims.h ∧ 0 < bDims.w)
    (haSh : taVal.shape = [1, aDims.c, aDims.h, aDims.w])
    (hbSh : tbVal.shape = [1, bDims.c, bDims.h, bDims.w])
    (hySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
    (hOutTy : outTy.dtype = .fp16 ∧ parseDims4D? outTy.shape = some outDims)
    (hMode : parseCoreMatmulMode? trA trB scaleBits aDims bDims outDims = some (is4D, heads, m, k, n))
    (hEval : evalCoreMatmulVal trA trB scaleBits taVal tbVal outTy = some [tyVal])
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
  have ⟨_, hHPos, hMPos, hKPos, hNPos, hDimsMode⟩ := parseCoreMatmulMode_props haPos hbPos hMode
  let rA := if trA then k else m
  let cA := if trA then m else k
  let rB := if trB then n else k
  let cB := if trB then k else n
  have hrAPos : 0 < rA := by cases trA <;> simpa [rA]
  have hcAPos : 0 < cA := by cases trA <;> simpa [cA]
  have hrBPos : 0 < rB := by cases trB <;> simpa [rB]
  have hcBPos : 0 < cB := by cases trB <;> simpa [cB]
  -- Extract the exact pixel formula of `tyVal` from `hEval`
  have hParseA : parseDims4DList? taVal.shape = some aDims := by
    rw [haSh]; unfold parseDims4DList?
    have hc : (aDims.c > 0 && aDims.h > 0 && aDims.w > 0) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨haPos.1, haPos.2.1⟩, haPos.2.2⟩
    simp [hc]
  have hParseB : parseDims4DList? tbVal.shape = some bDims := by
    rw [hbSh]; unfold parseDims4DList?
    have hc : (bDims.c > 0 && bDims.h > 0 && bDims.w > 0) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hbPos.1, hbPos.2.1⟩, hbPos.2.2⟩
    simp [hc]
  have hFp16F : (outTy.dtype != .fp16) = false := by rw [hOutTy.1]; rfl
  unfold evalCoreMatmulVal at hEval
  simp only [hFp16F, Bool.false_eq_true, ↓reduceIte] at hEval
  rw [hParseA, hParseB, hOutTy.2] at hEval
  dsimp only at hEval
  rw [dite_eq_left_of_eq_true (eq_true haSh), dite_eq_left_of_eq_true (eq_true hbSh), hMode] at hEval
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hEval
  let ta := tensorValToTensor aDims taVal haSh
  let tb := tensorValToTensor bDims tbVal hbSh
  let rawA (bi ri ci : Nat) : UInt16 :=
    if is4D then
      if hc : bi < aDims.c ∧ ri < aDims.h ∧ ci < aDims.w then
        ta ⟨bi, hc.1⟩ ⟨ri, hc.2.1⟩ ⟨ci, hc.2.2⟩
      else 0x0000
    else
      if hc : bi * rA + ri < aDims.c ∧ 0 < aDims.h ∧ ci < aDims.w then
        ta ⟨bi * rA + ri, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ci, hc.2.2⟩
      else 0x0000
  let rawB (bi ri ci : Nat) : UInt16 :=
    if is4D then
      if hc : bi < bDims.c ∧ ri < bDims.h ∧ ci < bDims.w then
        tb ⟨bi, hc.1⟩ ⟨ri, hc.2.1⟩ ⟨ci, hc.2.2⟩
      else 0x0000
    else
      if hc : bi * rB + ri < bDims.c ∧ 0 < bDims.h ∧ ci < bDims.w then
        tb ⟨bi * rB + ri, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ci, hc.2.2⟩
      else 0x0000
  let normA : Bool := (is4D && rA != 1) || trA
  let normB : Bool := (is4D && rB != 1) || trB
  let readA (bi mi ki : Nat) : UInt16 :=
    let v := rawA bi (if trA then ki else mi) (if trA then mi else ki)
    if normA then neNorm v else v
  let readB (bi ni ki : Nat) : UInt16 :=
    let v := rawB bi (if trB then ni else ki) (if trB then ki else ni)
    if normB then neNorm v else v
  have haH_eq_rA : is4D = true → aDims.h = rA := fun h4 => by
    simp only [h4, ↓reduceIte] at hDimsMode; rw [hDimsMode.1]
  have hbH_eq_rB : is4D = true → bDims.h = rB := fun h4 => by
    simp only [h4, ↓reduceIte] at hDimsMode; rw [hDimsMode.2.1]
  have houtW_eq_n : outDims.w = n := by
    cases h4 : is4D <;> simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode <;> rw [hDimsMode.2.2]
  have hTyPixel : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensor outDims tyVal hySh ch r col =
        evalNeMatmulCell k scaleBits
          (readA (if is4D then ch.val else ch.val / m) (if is4D then r.val else ch.val % m))
          (readB (if is4D then ch.val else ch.val / m) col.val) := by
    intro ch r col
    have hNormAEq : ((is4D && aDims.h != 1) || trA) = normA := by
      cases h4 : is4D with
      | false => simp [normA, h4]
      | true => simp [normA, h4, haH_eq_rA h4]
    have hNormBEq : ((is4D && bDims.h != 1) || trB) = normB := by
      cases h4 : is4D with
      | false => simp [normB, h4]
      | true => simp [normB, h4, hbH_eq_rB h4]
    have hRBEq : (if trB then outDims.w else k) = rB := by
      cases trB <;> simp [rB, houtW_eq_n]
    have hEq := congrFun (congrFun (congrFun (congrArg (fun tv =>
      if h : tv.shape = [1, outDims.c, outDims.h, outDims.w] then tensorValToTensor outDims tv h else fun _ _ _ => 0) hEval) ch) r) col
    have hTtvSh : ∀ t, (tensorToTensorVal outDims t).shape = [1, outDims.c, outDims.h, outDims.w] := fun _ => rfl
    simp only [hySh, hTtvSh, ↓reduceDIte, tensorValToTensor_tensorToTensorVal_mv] at hEq
    rw [← hEq]
    apply evalNeMatmulCell_congr_mv
    · intro ki _; simp only [readA, rawA, hNormAEq]; cases is4D <;> rfl
    · intro ki _; simp only [readB, rawB, hNormBEq, hRBEq]; cases is4D <;> rfl
  -- Stage helper: prove each of the 6 stages sequentially!
  -- Stage 1: packA
  let packAFlag := is4D && rA != 1
  let packANodes : List DagAneNode :=
    if packAFlag then [.reshape aId nextSynthId aDims { c := heads * rA, h := 1, w := cA } true] else []
  let curA1 : Nat := if packAFlag then nextSynthId else aId
  let nid1 : Nat := if packAFlag then nextSynthId + 1 else nextSynthId
  have hStage1 : ∃ (cEnv1 : Env UInt16) (tvA1 : TensorVal UInt16) (hshA1 : tvA1.shape = [1, heads * rA, 1, cA]),
      nextSynthId ≤ nid1 ∧ curA1 < nid1 ∧ (curA1 < synthBase → curA1 = aId) ∧
      (∀ v < nextSynthId, cEnv1 v = envBase v) ∧
      cEnv1 curA1 = some tvA1 ∧
      (∀ (ch : Fin (heads * rA)) (r : Fin 1) (ci : Fin cA),
        tensorValToTensor { c := heads * rA, h := 1, w := cA } tvA1 hshA1 ch r ci =
          let v := rawA (ch.val / rA) (ch.val % rA) ci.val
          if packAFlag then neNorm v else v) ∧
      (∀ cn ∈ packANodes,
        MatmulSubNodeSatisfied cEnv1 cn ∧
        cn.outId < nid1 ∧ (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < nid1 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
    by_cases hPA : packAFlag = true
    · have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hPA).1
      have haEq : aDims = { c := heads, h := rA, w := cA } := by
        simp only [h4, ↓reduceIte] at hDimsMode; exact hDimsMode.1
      let tA1 : Tensor UInt16 { c := heads * rA, h := 1, w := cA } := fun ch _ ci =>
        neNorm (rawA (ch.val / rA) (ch.val % rA) ci.val)
      let tvA1 := tensorToTensorVal { c := heads * rA, h := 1, w := cA } tA1
      let cEnv1 := Env.set envBase nextSynthId tvA1
      have hCountA : aDims.c * aDims.h * aDims.w = (heads * rA) * 1 * cA := by
        rw [haEq]; simp [Nat.mul_one]
      refine ⟨cEnv1, tvA1, rfl, by simp [nid1, hPA], by simp [curA1, nid1, hPA],
        fun hc => by simp [curA1, hPA] at hc; omega,
        fun v hv => envSet_ne (by omega),
        by simp [curA1, hPA, cEnv1, envSet_eq],
        fun ch r ci => by rw [tensorValToTensor_tensorToTensorVal_mv]; simp [tA1, hPA],
        fun cn hcn => ?_⟩
      simp only [packANodes, hPA, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
      refine ⟨⟨haPos, hCountA, taVal, tvA1, haSh, rfl,
          by dsimp only [cEnv1]; rw [envSet_ne (by omega)]; exact hAEnv,
          by dsimp only [cEnv1]; exact envSet_eq, fun ch r ci => ?_⟩,
        by simp [DagAneNode.outId, nid1, hPA], fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge hBaseLe),
        fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; exact ⟨by dsimp only [nid1]; simp only [hPA, ↓reduceIte]; exact Nat.lt_of_lt_of_le hALt (Nat.le_trans hBaseLe (Nat.le_succ _)), fun _ => Or.inl rfl⟩⟩
      rw [tensorValToTensor_tensorToTensorVal_mv]
      dsimp only [tA1, rawA]
      have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
      have hbi : ch.val / rA < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads rA ▸ ch.isLt)
      have hri : ch.val % rA < rA := Nat.mod_lt _ hrAPos
      have hFlat : (ch.val * 1 + r.val) * cA + ci.val = ch.val * cA + ci.val := by
        simp only [hr0, Nat.mul_one, Nat.add_zero]
      have hInHw : aDims.h * aDims.w = rA * cA := by rw [haEq]
      have hDiv1 : (ch.val * cA + ci.val) / (rA * cA) = ch.val / rA := by
        have h1 : ch.val * cA + ci.val = (ch.val / rA) * (rA * cA) + ((ch.val % rA) * cA + ci.val) := by
          have hrec : ch.val / rA * rA + ch.val % rA = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
          calc ch.val * cA + ci.val = (ch.val / rA * rA + ch.val % rA) * cA + ci.val := by rw [hrec]
            _ = ch.val / rA * (rA * cA) + (ch.val % rA * cA + ci.val) := by rw [Nat.add_mul, Nat.mul_assoc]; omega
        have hlt : (ch.val % rA) * cA + ci.val < rA * cA := by
          have h2 : (ch.val % rA + 1) * cA ≤ rA * cA := Nat.mul_le_mul_right _ hri
          rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ci.isLt _) h2
        rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hrAPos hcAPos), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hMod1 : (ch.val * cA + ci.val) % (rA * cA) = (ch.val % rA) * cA + ci.val := by
        have h1 : ch.val * cA + ci.val = (ch.val / rA) * (rA * cA) + ((ch.val % rA) * cA + ci.val) := by
          have hrec : ch.val / rA * rA + ch.val % rA = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
          calc ch.val * cA + ci.val = (ch.val / rA * rA + ch.val % rA) * cA + ci.val := by rw [hrec]
            _ = ch.val / rA * (rA * cA) + (ch.val % rA * cA + ci.val) := by rw [Nat.add_mul, Nat.mul_assoc]; omega
        have hlt : (ch.val % rA) * cA + ci.val < rA * cA := by
          have h2 : (ch.val % rA + 1) * cA ≤ rA * cA := Nat.mul_le_mul_right _ hri
          rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ci.isLt _) h2
        rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hDiv2 : ((ch.val % rA) * cA + ci.val) / cA = ch.val % rA := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hcAPos, Nat.div_eq_of_lt ci.isLt, Nat.zero_add]
      have hMod2 : ((ch.val % rA) * cA + ci.val) % cA = ci.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ci.isLt]
      have haH : aDims.h = rA := by rw [haEq]
      have haW : aDims.w = cA := by rw [haEq]
      have hBnd : ch.val / rA < aDims.c ∧ ch.val % rA < aDims.h ∧ ci.val < aDims.w := by
        rw [haEq]; exact ⟨hbi, hri, ci.isLt⟩
      simp only [h4, ↓reduceIte]
      rw [dite_eq_left hBnd]
      simp only [hFlat, haH, haW, hDiv1, hMod1, hDiv2, hMod2, ta]
    · have haEq : aDims = { c := heads * rA, h := 1, w := cA } := by
        cases h4 : is4D with
        | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode; exact hDimsMode.1
        | true =>
          have hrA1 : rA = 1 := by
            simp only [packAFlag, h4, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hPA; exact hPA
          simp only [h4, ↓reduceIte] at hDimsMode
          dsimp only [rA, cA] at hrA1 ⊢
          rw [hDimsMode.1, hrA1, Nat.mul_one]
      have hshA1 : taVal.shape = [1, heads * rA, 1, cA] := by rw [haSh, haEq]
      refine ⟨envBase, taVal, hshA1, by simp [nid1, hPA], by simp [curA1, nid1, hPA]; omega,
        fun _ => by simp [curA1, hPA], fun _ _ => rfl, by simp [curA1, hPA, hAEnv], ?_,
        fun cn hcn => by simp [packANodes, hPA] at hcn⟩
      intro ch r ci
      simp only [hPA, rawA]
      have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
      have hbi : ch.val / rA < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads rA ▸ ch.isLt)
      have hri : ch.val % rA < rA := Nat.mod_lt _ hrAPos
      have hRec : ch.val / rA * rA + ch.val % rA = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
      cases h4 : is4D with
      | false =>
        have hBnd : ch.val / rA * rA + ch.val % rA < aDims.c ∧ 0 < aDims.h ∧ ci.val < aDims.w := by
          rw [hRec, haEq]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hBnd, and_self, ↓reduceDIte, ta]
        dsimp only [tensorValToTensor]; congr 1; apply Fin.ext; simp [flatIdx4D, haEq, hRec]
      | true =>
        have hrA1 : rA = 1 := by
          simp only [packAFlag, h4, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hPA; exact hPA
        have hDivA1 : ch.val / rA = ch.val := (congrArg (ch.val / ·) hrA1).trans (Nat.div_one _)
        have hModA1 : ch.val % rA = 0 := (congrArg (ch.val % ·) hrA1).trans (Nat.mod_one _)
        have hBnd : ch.val / rA < aDims.c ∧ ch.val % rA < aDims.h ∧ ci.val < aDims.w := by
          rw [haEq, hDivA1, hModA1]
          exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
        simp only [↓reduceIte, hBnd, and_self, ↓reduceDIte, ta]
        dsimp only [tensorValToTensor]; congr 1; apply Fin.ext
        simp [flatIdx4D, haEq, hDivA1, hModA1]
  obtain ⟨cEnv1, tvA1, hshA1, hNid1Ge, hCurA1Lt, hCurA1Base, hPres1, hEnvA1, hValA1, hSat1⟩ := hStage1
  -- Stage 2: packB
  let packBFlag := is4D && rB != 1
  let packBNodes : List DagAneNode :=
    if packBFlag then [.reshape bId nid1 bDims { c := heads * rB, h := 1, w := cB } true] else []
  let curB1 : Nat := if packBFlag then nid1 else bId
  let nid2 : Nat := if packBFlag then nid1 + 1 else nid1
  have hStage2 : ∃ (cEnv2 : Env UInt16) (tvB1 : TensorVal UInt16) (hshB1 : tvB1.shape = [1, heads * rB, 1, cB]),
      nid1 ≤ nid2 ∧ curB1 < nid2 ∧ (curB1 < synthBase → curB1 = bId) ∧
      (∀ v < nid1, cEnv2 v = cEnv1 v) ∧
      cEnv2 curB1 = some tvB1 ∧
      (∀ (ch : Fin (heads * rB)) (r : Fin 1) (ci : Fin cB),
        tensorValToTensor { c := heads * rB, h := 1, w := cB } tvB1 hshB1 ch r ci =
          let v := rawB (ch.val / rB) (ch.val % rB) ci.val
          if packBFlag then neNorm v else v) ∧
      (∀ cn ∈ packBNodes,
        MatmulSubNodeSatisfied cEnv2 cn ∧
        cn.outId < nid2 ∧ (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < nid2 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
    by_cases hPB : packBFlag = true
    · have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hPB).1
      have hbEq : bDims = { c := heads, h := rB, w := cB } := by
        simp only [h4, ↓reduceIte] at hDimsMode; exact hDimsMode.2.1
      let tB1 : Tensor UInt16 { c := heads * rB, h := 1, w := cB } := fun ch _ ci =>
        neNorm (rawB (ch.val / rB) (ch.val % rB) ci.val)
      let tvB1 := tensorToTensorVal { c := heads * rB, h := 1, w := cB } tB1
      let cEnv2 := Env.set cEnv1 nid1 tvB1
      have hCountB : bDims.c * bDims.h * bDims.w = (heads * rB) * 1 * cB := by
        rw [hbEq]; simp [Nat.mul_one]
      have hBEnv1 : cEnv1 bId = some tbVal := by rw [hPres1 bId (by omega)]; exact hBEnv
      refine ⟨cEnv2, tvB1, rfl, by simp [nid2, hPB], by simp [curB1, nid2, hPB],
        fun hc => by simp [curB1, hPB] at hc; omega,
        fun v hv => envSet_ne (by omega),
        by simp [curB1, hPB, cEnv2, envSet_eq],
        fun ch r ci => by rw [tensorValToTensor_tensorToTensorVal_mv]; simp [tB1, hPB],
        fun cn hcn => ?_⟩
      simp only [packBNodes, hPB, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
      refine ⟨⟨hbPos, hCountB, tbVal, tvB1, hbSh, rfl,
          by dsimp only [cEnv2]; rw [envSet_ne (by omega)]; exact hBEnv1,
          by dsimp only [cEnv2]; exact envSet_eq, fun ch r ci => ?_⟩,
        by simp [DagAneNode.outId, nid2, hPB], fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe hNid1Ge)),
        fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; exact ⟨by dsimp only [nid2]; simp only [hPB, ↓reduceIte]; exact Nat.lt_of_lt_of_le hBLt (Nat.le_trans hBaseLe (Nat.le_trans hNid1Ge (Nat.le_succ _))), fun _ => Or.inr rfl⟩⟩
      rw [tensorValToTensor_tensorToTensorVal_mv]
      dsimp only [tB1, rawB]
      have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
      have hbi : ch.val / rB < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads rB ▸ ch.isLt)
      have hri : ch.val % rB < rB := Nat.mod_lt _ hrBPos
      have hFlat : (ch.val * 1 + r.val) * cB + ci.val = ch.val * cB + ci.val := by
        simp only [hr0, Nat.mul_one, Nat.add_zero]
      have hInHw : bDims.h * bDims.w = rB * cB := by rw [hbEq]
      have hDiv1 : (ch.val * cB + ci.val) / (rB * cB) = ch.val / rB := by
        have h1 : ch.val * cB + ci.val = (ch.val / rB) * (rB * cB) + ((ch.val % rB) * cB + ci.val) := by
          have hrec : ch.val / rB * rB + ch.val % rB = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
          calc ch.val * cB + ci.val = (ch.val / rB * rB + ch.val % rB) * cB + ci.val := by rw [hrec]
            _ = ch.val / rB * (rB * cB) + (ch.val % rB * cB + ci.val) := by rw [Nat.add_mul, Nat.mul_assoc]; omega
        have hlt : (ch.val % rB) * cB + ci.val < rB * cB := by
          have h2 : (ch.val % rB + 1) * cB ≤ rB * cB := Nat.mul_le_mul_right _ hri
          rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ci.isLt _) h2
        rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hrBPos hcBPos), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hMod1 : (ch.val * cB + ci.val) % (rB * cB) = (ch.val % rB) * cB + ci.val := by
        have h1 : ch.val * cB + ci.val = (ch.val / rB) * (rB * cB) + ((ch.val % rB) * cB + ci.val) := by
          have hrec : ch.val / rB * rB + ch.val % rB = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
          calc ch.val * cB + ci.val = (ch.val / rB * rB + ch.val % rB) * cB + ci.val := by rw [hrec]
            _ = ch.val / rB * (rB * cB) + (ch.val % rB * cB + ci.val) := by rw [Nat.add_mul, Nat.mul_assoc]; omega
        have hlt : (ch.val % rB) * cB + ci.val < rB * cB := by
          have h2 : (ch.val % rB + 1) * cB ≤ rB * cB := Nat.mul_le_mul_right _ hri
          rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ci.isLt _) h2
        rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hDiv2 : ((ch.val % rB) * cB + ci.val) / cB = ch.val % rB := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hcBPos, Nat.div_eq_of_lt ci.isLt, Nat.zero_add]
      have hMod2 : ((ch.val % rB) * cB + ci.val) % cB = ci.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ci.isLt]
      have hbH : bDims.h = rB := by rw [hbEq]
      have hbW : bDims.w = cB := by rw [hbEq]
      have hBnd : ch.val / rB < bDims.c ∧ ch.val % rB < bDims.h ∧ ci.val < bDims.w := by
        rw [hbEq]; exact ⟨hbi, hri, ci.isLt⟩
      simp only [h4, ↓reduceIte]
      rw [dite_eq_left hBnd]
      simp only [hFlat, hbH, hbW, hDiv1, hMod1, hDiv2, hMod2, tb]
    · have hbEq : bDims = { c := heads * rB, h := 1, w := cB } := by
        cases h4 : is4D with
        | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode; exact hDimsMode.2.1
        | true =>
          have hrB1 : rB = 1 := by
            simp only [packBFlag, h4, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hPB; exact hPB
          simp only [h4, ↓reduceIte] at hDimsMode
          dsimp only [rB, cB] at hrB1 ⊢
          rw [hDimsMode.2.1, hrB1, Nat.mul_one]
      have hshB1 : tbVal.shape = [1, heads * rB, 1, cB] := by rw [hbSh, hbEq]
      have hBEnv1 : cEnv1 bId = some tbVal := by rw [hPres1 bId (by omega)]; exact hBEnv
      refine ⟨cEnv1, tbVal, hshB1, by simp [nid2, hPB], by simp [curB1, nid2, hPB]; omega,
        fun _ => by simp [curB1, hPB], fun _ _ => rfl, by simp [curB1, hPB, hBEnv1], ?_,
        fun cn hcn => by simp [packBNodes, hPB] at hcn⟩
      intro ch r ci
      simp only [hPB, rawB]
      have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
      have hbi : ch.val / rB < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads rB ▸ ch.isLt)
      have hri : ch.val % rB < rB := Nat.mod_lt _ hrBPos
      have hRec : ch.val / rB * rB + ch.val % rB = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
      cases h4 : is4D with
      | false =>
        have hBnd : ch.val / rB * rB + ch.val % rB < bDims.c ∧ 0 < bDims.h ∧ ci.val < bDims.w := by
          rw [hRec, hbEq]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hBnd, and_self, ↓reduceDIte, tb]
        dsimp only [tensorValToTensor]; congr 1; apply Fin.ext; simp [flatIdx4D, hbEq, hRec]
      | true =>
        have hrB1 : rB = 1 := by
          simp only [packBFlag, h4, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hPB; exact hPB
        have hDivB1 : ch.val / rB = ch.val := (congrArg (ch.val / ·) hrB1).trans (Nat.div_one _)
        have hModB1 : ch.val % rB = 0 := (congrArg (ch.val % ·) hrB1).trans (Nat.mod_one _)
        have hBnd : ch.val / rB < bDims.c ∧ ch.val % rB < bDims.h ∧ ci.val < bDims.w := by
          rw [hbEq, hDivB1, hModB1]
          exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
        simp only [↓reduceIte, hBnd, and_self, ↓reduceDIte, tb]
        dsimp only [tensorValToTensor]; congr 1; apply Fin.ext
        simp [flatIdx4D, hbEq, hDivB1, hModB1]
  obtain ⟨cEnv2, tvB1, hshB1, hNid2Ge, hCurB1Lt, hCurB1Base, hPres2, hEnvB1, hValB1, hSat2⟩ := hStage2
  -- Stage 3: trA
  let trANodes : List DagAneNode := if trA then [.matmulTr curA1 nid2 heads k m] else []
  let curA2 : Nat := if trA then nid2 else curA1
  let nid3 : Nat := if trA then nid2 + 1 else nid2
  have hStage3 : ∃ (cEnv3 : Env UInt16) (tvA2 : TensorVal UInt16) (hshA2 : tvA2.shape = [1, heads * m, 1, k]),
      nid2 ≤ nid3 ∧ curA2 < nid3 ∧ (curA2 < synthBase → curA2 = aId) ∧
      (∀ v < nid2, cEnv3 v = cEnv2 v) ∧
      cEnv3 curA2 = some tvA2 ∧
      (∀ (bi : Fin heads) (mi : Fin m) (ki : Fin k),
        have hCh : bi.val * m + mi.val < heads * m :=
          calc bi.val * m + mi.val < bi.val * m + m := Nat.add_lt_add_left mi.isLt _
            _ = (bi.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * m := Nat.mul_le_mul_right m bi.isLt
        tensorValToTensor { c := heads * m, h := 1, w := k } tvA2 hshA2 ⟨bi.val * m + mi.val, hCh⟩ ⟨0, Nat.zero_lt_one⟩ ki =
          readA bi.val mi.val ki.val) ∧
      (∀ cn ∈ trANodes,
        MatmulSubNodeSatisfied cEnv3 cn ∧
        cn.outId < nid3 ∧ (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < nid3 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
    cases htrA : trA with
    | true =>
      have hrAEq : rA = k := by simp [rA, htrA]
      have hcAEq : cA = m := by simp [cA, htrA]
      have hshA1' : tvA1.shape = [1, heads * k, 1, m] := by rw [hshA1, hrAEq, hcAEq]
      let tA2 : Tensor UInt16 { c := heads * m, h := 1, w := k } := fun outCh _ ki =>
        let bi := outCh.val / m
        let mi := outCh.val % m
        have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ outCh.isLt)
        have hmi : mi < m := Nat.mod_lt _ hMPos
        have hInCh : bi * k + ki.val < heads * k :=
          calc bi * k + ki.val < bi * k + k := Nat.add_lt_add_left ki.isLt _
            _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * k := Nat.mul_le_mul_right k hbi
        neNorm (tensorValToTensor { c := heads * k, h := 1, w := m } tvA1 hshA1' ⟨bi * k + ki.val, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨mi, hmi⟩)
      let tvA2 := tensorToTensorVal { c := heads * m, h := 1, w := k } tA2
      let cEnv3 := Env.set cEnv2 nid2 tvA2
      have hEnvA1_2 : cEnv2 curA1 = some tvA1 := by rw [hPres2 curA1 hCurA1Lt]; exact hEnvA1
      refine ⟨cEnv3, tvA2, rfl, by simp [nid3, htrA], by simp [curA2, nid3, htrA],
        fun hc => by simp [curA2, htrA] at hc; omega,
        fun v hv => envSet_ne (by omega),
        by simp [curA2, htrA, cEnv3, envSet_eq], ?_, fun cn hcn => ?_⟩
      · intro bi mi ki
        rw [tensorValToTensor_tensorToTensorVal_mv]
        have hDivM : (bi.val * m + mi.val) / m = bi.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMPos, Nat.div_eq_of_lt mi.isLt, Nat.zero_add]
        have hModM : (bi.val * m + mi.val) % m = mi.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt mi.isLt]
        have hDivK : (bi.val * k + ki.val) / k = bi.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKPos, Nat.div_eq_of_lt ki.isLt, Nat.zero_add]
        have hModK : (bi.val * k + ki.val) % k = ki.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ki.isLt]
        have hV := hValA1 ⟨bi.val * rA + ki.val, by
            rw [hrAEq]
            calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
              _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨mi.val, by rw [hcAEq]; exact mi.isLt⟩
        have hCast : tensorValToTensor { c := heads * k, h := 1, w := m } tvA1 hshA1'
            ⟨bi.val * k + ki.val, by
              calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
                _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ mi =
            tensorValToTensor { c := heads * rA, h := 1, w := cA } tvA1 hshA1
              ⟨bi.val * rA + ki.val, by
                rw [hrAEq]
                calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
                  _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨mi.val, by rw [hcAEq]; exact mi.isLt⟩ := by
          dsimp only [tensorValToTensor]; congr 1; apply Fin.ext; simp [flatIdx4D, hrAEq, hcAEq]
        dsimp only [tA2]; simp only [hDivM, hModM]
        rw [hCast, hV]
        simp only [hrAEq, hDivK, hModK, readA, normA, htrA, Bool.or_true, ↓reduceIte]
        cases packAFlag <;> simp [neNorm_idem_mv]
      · simp only [trANodes, htrA, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
        refine ⟨⟨⟨hHPos, hKPos, hMPos⟩, tvA1, tvA2, hshA1', rfl,
            by dsimp only [cEnv3]; rw [envSet_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hCurA1Lt hNid2Ge))]; exact hEnvA1_2,
            by dsimp only [cEnv3]; exact envSet_eq,
            fun outCh r ki => by rw [tensorValToTensor_tensorToTensorVal_mv]⟩,
          by simp [DagAneNode.outId, nid3, htrA], fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_trans hNid1Ge hNid2Ge))),
          fun v hv => by
            simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
            exact ⟨by dsimp only [nid3]; simp [htrA]; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hCurA1Lt hNid2Ge), fun hlt => Or.inl (hCurA1Base hlt)⟩⟩
    | false =>
      have hrAEq : rA = m := by simp [rA, htrA]
      have hcAEq : cA = k := by simp [cA, htrA]
      have hshA2 : tvA1.shape = [1, heads * m, 1, k] := by rw [hshA1, hrAEq, hcAEq]
      have hEnvA1_2 : cEnv2 curA1 = some tvA1 := by rw [hPres2 curA1 hCurA1Lt]; exact hEnvA1
      refine ⟨cEnv2, tvA1, hshA2, by simp [nid3, htrA], by simp [curA2, nid3, htrA]; exact Nat.lt_of_lt_of_le hCurA1Lt hNid2Ge,
        fun hc => by simp only [curA2, htrA, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hCurA1Base hc,
        fun _ _ => rfl, by simp [curA2, htrA, hEnvA1_2], ?_,
        fun cn hcn => by simp [trANodes, htrA] at hcn⟩
      intro bi mi ki
      have hDivM : (bi.val * m + mi.val) / m = bi.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMPos, Nat.div_eq_of_lt mi.isLt, Nat.zero_add]
      have hModM : (bi.val * m + mi.val) % m = mi.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt mi.isLt]
      have hV := hValA1 ⟨bi.val * rA + mi.val, by
          rw [hrAEq]
          calc bi.val * m + mi.val < bi.val * m + m := Nat.add_lt_add_left mi.isLt _
            _ = (bi.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * m := Nat.mul_le_mul_right m bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki.val, by rw [hcAEq]; exact ki.isLt⟩
      have hCast : tensorValToTensor { c := heads * m, h := 1, w := k } tvA1 hshA2
          ⟨bi.val * m + mi.val, by
            calc bi.val * m + mi.val < bi.val * m + m := Nat.add_lt_add_left mi.isLt _
              _ = (bi.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * m := Nat.mul_le_mul_right m bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ki =
          tensorValToTensor { c := heads * rA, h := 1, w := cA } tvA1 hshA1
            ⟨bi.val * rA + mi.val, by
              rw [hrAEq]
              calc bi.val * m + mi.val < bi.val * m + m := Nat.add_lt_add_left mi.isLt _
                _ = (bi.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * m := Nat.mul_le_mul_right m bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki.val, by rw [hcAEq]; exact ki.isLt⟩ := by
        dsimp only [tensorValToTensor]; congr 1; apply Fin.ext; simp [flatIdx4D, hrAEq, hcAEq]
      dsimp only
      rw [hCast, hV]
      simp only [hrAEq, hDivM, hModM, readA, normA, packAFlag, htrA, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨cEnv3, tvA2, hshA2, hNid3Ge, hCurA2Lt, hCurA2Base, hPres3, hEnvA2, hValA2, hSat3⟩ := hStage3
  -- Stage 4: trB
  let trBNodes : List DagAneNode := if trB then [.matmulTr curB1 nid3 heads n k] else []
  let curB2 : Nat := if trB then nid3 else curB1
  let nid4 : Nat := if trB then nid3 + 1 else nid3
  have hStage4 : ∃ (cEnv4 : Env UInt16) (tvB2 : TensorVal UInt16) (hshB2 : tvB2.shape = [1, heads * k, 1, n]),
      nid3 ≤ nid4 ∧ curB2 < nid4 ∧ (curB2 < synthBase → curB2 = bId) ∧
      (∀ v < nid3, cEnv4 v = cEnv3 v) ∧
      cEnv4 curB2 = some tvB2 ∧
      (∀ (bi : Fin heads) (ki : Fin k) (ni : Fin n),
        have hCh : bi.val * k + ki.val < heads * k :=
          calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
            _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt
        tensorValToTensor { c := heads * k, h := 1, w := n } tvB2 hshB2 ⟨bi.val * k + ki.val, hCh⟩ ⟨0, Nat.zero_lt_one⟩ ni =
          readB bi.val ni.val ki.val) ∧
      (∀ cn ∈ trBNodes,
        MatmulSubNodeSatisfied cEnv4 cn ∧
        cn.outId < nid4 ∧ (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < nid4 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
    cases htrB : trB with
    | true =>
      have hrBEq : rB = n := by simp [rB, htrB]
      have hcBEq : cB = k := by simp [cB, htrB]
      have hshB1' : tvB1.shape = [1, heads * n, 1, k] := by rw [hshB1, hrBEq, hcBEq]
      let tB2 : Tensor UInt16 { c := heads * k, h := 1, w := n } := fun outCh _ ni =>
        let bi := outCh.val / k
        let ki := outCh.val % k
        have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads k ▸ outCh.isLt)
        have hki : ki < k := Nat.mod_lt _ hKPos
        have hInCh : bi * n + ni.val < heads * n :=
          calc bi * n + ni.val < bi * n + n := Nat.add_lt_add_left ni.isLt _
            _ = (bi + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * n := Nat.mul_le_mul_right n hbi
        neNorm (tensorValToTensor { c := heads * n, h := 1, w := k } tvB1 hshB1' ⟨bi * n + ni.val, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩)
      let tvB2 := tensorToTensorVal { c := heads * k, h := 1, w := n } tB2
      let cEnv4 := Env.set cEnv3 nid3 tvB2
      have hEnvB1_3 : cEnv3 curB1 = some tvB1 := by rw [hPres3 curB1 hCurB1Lt]; exact hEnvB1
      refine ⟨cEnv4, tvB2, rfl, by simp [nid4, htrB], by simp [curB2, nid4, htrB],
        fun hc => by simp [curB2, htrB] at hc; omega,
        fun v hv => envSet_ne (by omega),
        by simp only [curB2, htrB, ↓reduceIte, cEnv4]; exact envSet_eq, ?_, fun cn hcn => ?_⟩
      · intro bi ki ni
        rw [tensorValToTensor_tensorToTensorVal_mv]
        have hDivK : (bi.val * k + ki.val) / k = bi.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKPos, Nat.div_eq_of_lt ki.isLt, Nat.zero_add]
        have hModK : (bi.val * k + ki.val) % k = ki.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ki.isLt]
        have hDivN : (bi.val * n + ni.val) / n = bi.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNPos, Nat.div_eq_of_lt ni.isLt, Nat.zero_add]
        have hModN : (bi.val * n + ni.val) % n = ni.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ni.isLt]
        have hV := hValB1 ⟨bi.val * rB + ni.val, by
            rw [hrBEq]
            calc bi.val * n + ni.val < bi.val * n + n := Nat.add_lt_add_left ni.isLt _
              _ = (bi.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * n := Nat.mul_le_mul_right n bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki.val, by rw [hcBEq]; exact ki.isLt⟩
        have hCast : tensorValToTensor { c := heads * n, h := 1, w := k } tvB1 hshB1'
            ⟨bi.val * n + ni.val, by
              calc bi.val * n + ni.val < bi.val * n + n := Nat.add_lt_add_left ni.isLt _
                _ = (bi.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * n := Nat.mul_le_mul_right n bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ki =
            tensorValToTensor { c := heads * rB, h := 1, w := cB } tvB1 hshB1
              ⟨bi.val * rB + ni.val, by
                rw [hrBEq]
                calc bi.val * n + ni.val < bi.val * n + n := Nat.add_lt_add_left ni.isLt _
                  _ = (bi.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * n := Nat.mul_le_mul_right n bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki.val, by rw [hcBEq]; exact ki.isLt⟩ := by
          dsimp only [tensorValToTensor]; congr 1; apply Fin.ext; simp [flatIdx4D, hrBEq, hcBEq]
        dsimp only [tB2]; simp only [hDivK, hModK]
        rw [hCast, hV]
        simp only [hrBEq, hDivN, hModN, readB, normB, htrB, Bool.or_true, ↓reduceIte]
        cases packBFlag <;> simp [neNorm_idem_mv]
      · simp only [trBNodes, htrB, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
        refine ⟨⟨⟨hHPos, hNPos, hKPos⟩, tvB1, tvB2, hshB1', rfl,
            by dsimp only [cEnv4]; rw [envSet_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hCurB1Lt hNid3Ge))]; exact hEnvB1_3,
            by dsimp only [cEnv4]; exact envSet_eq,
            fun outCh r ni => by rw [tensorValToTensor_tensorToTensorVal_mv]⟩,
          by simp [DagAneNode.outId, nid4, htrB], fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_trans hNid1Ge (Nat.le_trans hNid2Ge hNid3Ge)))),
          fun v hv => by
            simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
            exact ⟨by dsimp only [nid4]; simp [htrB]; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hCurB1Lt hNid3Ge), fun hlt => Or.inr (hCurB1Base hlt)⟩⟩
    | false =>
      have hrBEq : rB = k := by simp [rB, htrB]
      have hcBEq : cB = n := by simp [cB, htrB]
      have hshB2 : tvB1.shape = [1, heads * k, 1, n] := by rw [hshB1, hrBEq, hcBEq]
      have hEnvB1_3 : cEnv3 curB1 = some tvB1 := by rw [hPres3 curB1 hCurB1Lt]; exact hEnvB1
      refine ⟨cEnv3, tvB1, hshB2, by simp [nid4, htrB], by simp [curB2, nid4, htrB]; exact Nat.lt_of_lt_of_le hCurB1Lt hNid3Ge,
        fun hc => by simp only [curB2, htrB, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hCurB1Base hc,
        fun _ _ => rfl, by simp [curB2, htrB, hEnvB1_3], ?_,
        fun cn hcn => by simp [trBNodes, htrB] at hcn⟩
      intro bi ki ni
      have hDivK : (bi.val * k + ki.val) / k = bi.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKPos, Nat.div_eq_of_lt ki.isLt, Nat.zero_add]
      have hModK : (bi.val * k + ki.val) % k = ki.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ki.isLt]
      have hV := hValB1 ⟨bi.val * rB + ki.val, by
          rw [hrBEq]
          calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
            _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni.val, by rw [hcBEq]; exact ni.isLt⟩
      have hCast : tensorValToTensor { c := heads * k, h := 1, w := n } tvB1 hshB2
          ⟨bi.val * k + ki.val, by
            calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
              _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni =
          tensorValToTensor { c := heads * rB, h := 1, w := cB } tvB1 hshB1
            ⟨bi.val * rB + ki.val, by
              rw [hrBEq]
              calc bi.val * k + ki.val < bi.val * k + k := Nat.add_lt_add_left ki.isLt _
                _ = (bi.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k bi.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni.val, by rw [hcBEq]; exact ni.isLt⟩ := by
        dsimp only [tensorValToTensor]; congr 1; apply Fin.ext; simp [flatIdx4D, hrBEq, hcBEq]
      dsimp only
      rw [hCast, hV]
      simp only [hrBEq, hDivK, hModK, readB, normB, packBFlag, htrB, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨cEnv4, tvB2, hshB2, hNid4Ge, hCurB2Lt, hCurB2Base, hPres4, hEnvB2, hValB2, hSat4⟩ := hStage4
  have hEnvA2_4 : cEnv4 curA2 = some tvA2 := by rw [hPres4 curA2 hCurA2Lt]; exact hEnvA2
  have hPres4Base : ∀ v < nextSynthId, cEnv4 v = envBase v := fun v hv => by
    rw [hPres4 v (by omega), hPres3 v (by omega), hPres2 v (by omega), hPres1 v hv]
  have hOutEnv4 : cEnv4 outId = some tyVal := by rw [hPres4Base outId (by omega)]; exact hOutEnv
  -- Stage 5 & 6: mmNodes + unpackNodes
  let needUnpack := is4D && m != 1
  let tMm : Tensor UInt16 { c := heads * m, h := 1, w := n } := fun outCh _ ni =>
    let bi := outCh.val / m
    let mi := outCh.val % m
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ outCh.isLt)
    have hmi : mi < m := Nat.mod_lt _ hMPos
    have hACh : bi * m + mi < heads * m :=
      calc bi * m + mi < bi * m + m := Nat.add_lt_add_left hmi _
        _ = (bi + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ heads * m := Nat.mul_le_mul_right m hbi
    evalNeMatmulCell k scaleBits
      (fun ki => if hki : ki < k then tensorValToTensor { c := heads * m, h := 1, w := k } tvA2 hshA2
          ⟨bi * m + mi, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
      (fun ki => if hki : ki < k then
        have hBCh : bi * k + ki < heads * k :=
          calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
            _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * k := Nat.mul_le_mul_right k hbi
        tensorValToTensor { c := heads * k, h := 1, w := n } tvB2 hshB2
          ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
      else 0x0000)
  have hTMmEqRead : ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
      tMm outCh r ni = evalNeMatmulCell k scaleBits
        (readA (outCh.val / m) (outCh.val % m)) (readB (outCh.val / m) ni.val) := fun outCh r ni => by
    have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ outCh.isLt)
    have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
    apply evalNeMatmulCell_congr_mv
    · intro ki hki; simp only [hki, ↓reduceDIte]
      exact hValA2 ⟨outCh.val / m, hbi⟩ ⟨outCh.val % m, hmi⟩ ⟨ki, hki⟩
    · intro ki hki; simp only [hki, ↓reduceDIte]
      exact hValB2 ⟨outCh.val / m, hbi⟩ ⟨ki, hki⟩ ni
  have hNoUnpackEq : needUnpack = false →
      ∃ (hOutD : outDims = { c := heads * m, h := 1, w := n }) (hySh' : tyVal.shape = [1, heads * m, 1, n]),
        ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
          tensorValToTensor { c := heads * m, h := 1, w := n } tyVal hySh' outCh r ni = tMm outCh r ni := by
    intro hNoU
    have hOutD : outDims = { c := heads * m, h := 1, w := n } := by
      cases h4 : is4D with
      | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode; exact hDimsMode.2.2
      | true =>
        have hm1 : m = 1 := by
          simp only [needUnpack, h4, Bool.true_and, bne_eq_false_iff_eq] at hNoU; exact hNoU
        simp only [h4, ↓reduceIte] at hDimsMode; rw [hDimsMode.2.2, hm1, Nat.mul_one]
    have hySh' : tyVal.shape = [1, heads * m, 1, n] := by rw [hySh, hOutD]
    refine ⟨hOutD, hySh', fun outCh r ni => ?_⟩
    have hEq1 : tensorValToTensor { c := heads * m, h := 1, w := n } tyVal hySh' outCh r ni =
        tensorValToTensor outDims tyVal hySh
          ⟨outCh.val, by rw [hOutD]; exact outCh.isLt⟩
          ⟨r.val, by rw [hOutD]; exact r.isLt⟩
          ⟨ni.val, by rw [hOutD]; exact ni.isLt⟩ := by
      dsimp only [tensorValToTensor]; congr 1; apply Fin.ext; simp [flatIdx4D, hOutD]
    rw [hEq1, hTyPixel, hTMmEqRead outCh r ni]
    cases h4 : is4D with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      have hm1 : m = 1 := by
        simp only [needUnpack, h4, Bool.true_and, bne_eq_false_iff_eq] at hNoU; exact hNoU
      have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
      simp only [↓reduceIte, hm1, Nat.div_one, Nat.mod_one, hr0]
  -- Helper to finalize Stage 5+6 given `cEnvMm`, `mmOutId`, `nid5`, `mmNodes`
  let mmRes :=
    if m <= 16 then
      let mmId := if needUnpack then nid4 else outId
      let nidNext := if needUnpack then nid4 + 1 else nid4
      ([DagAneNode.neMatmul curA2 curB2 mmId heads m k n 0 m scaleBits], mmId, nidNext)
    else
      let numSlices := Vane.Tiling.ceilDiv m 16
      let (slNodes, slIds, slMs, nidS) :=
        buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 numSlices nid4
      let mmId := if needUnpack then nidS else outId
      let nidNext := if needUnpack then nidS + 1 else nidS
      (slNodes ++ [.matmulJoin slIds mmId heads m n slMs], mmId, nidNext)
  have hStage5 : ∃ (cEnv5 : Env UInt16) (tvMm : TensorVal UInt16) (hshMm : tvMm.shape = [1, heads * m, 1, n]),
      nid4 ≤ mmRes.2.2 ∧ mmRes.2.1 < mmRes.2.2 ∧ (mmRes.2.1 < synthBase → mmRes.2.1 = outId) ∧
      (∀ v < nid4, cEnv5 v = cEnv4 v) ∧
      cEnv5 mmRes.2.1 = some tvMm ∧
      (∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
        tensorValToTensor { c := heads * m, h := 1, w := n } tvMm hshMm outCh r ni = tMm outCh r ni) ∧
      (∀ cn ∈ mmRes.1,
        MatmulSubNodeSatisfied cEnv5 cn ∧
        cn.outId < mmRes.2.2 ∧ (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < mmRes.2.2 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
    have hCurA2Lt4 : curA2 < nid4 := Nat.lt_of_lt_of_le hCurA2Lt hNid4Ge
    have hBaseLe4 : synthBase ≤ nid4 := Nat.le_trans hBaseLe (Nat.le_trans hNid1Ge (Nat.le_trans hNid2Ge (Nat.le_trans hNid3Ge hNid4Ge)))
    by_cases hm16 : m ≤ 16
    · simp only [mmRes, hm16, ↓reduceIte]
      cases hNU : needUnpack with
      | true =>
        simp only [↓reduceIte]
        let tvMm := tensorToTensorVal { c := heads * m, h := 1, w := n } tMm
        let cEnv5 := Env.set cEnv4 nid4 tvMm
        refine ⟨cEnv5, tvMm, rfl, Nat.le_succ _, Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hBaseLe4),
          fun v hv => envSet_ne (by omega),
          envSet_eq,
          fun outCh r ni => by rw [tensorValToTensor_tensorToTensorVal_mv],
          fun cn hcn => ?_⟩
        simp only [List.mem_singleton] at hcn; subst hcn
        refine ⟨⟨⟨hHPos, hMPos, by omega⟩, tvA2, tvB2, tvMm, hshA2, hshB2, rfl,
            by dsimp only [cEnv5]; rw [envSet_ne (Nat.ne_of_lt hCurA2Lt4)]; exact hEnvA2_4,
            by dsimp only [cEnv5]; rw [envSet_ne (Nat.ne_of_lt hCurB2Lt)]; exact hEnvB2,
            by dsimp only [cEnv5]; exact envSet_eq, fun outCh r ni => by
              rw [tensorValToTensor_tensorToTensorVal_mv]
              apply evalNeMatmulCell_congr_mv
              · intro ki hki; simp only [hki, ↓reduceDIte, Nat.zero_add]
              · intro ki hki; simp only [hki, ↓reduceDIte]⟩,
          by simp [DagAneNode.outId], fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge hBaseLe4),
          fun v hv => by
            simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨Nat.lt_succ_of_lt hCurA2Lt4, fun h => Or.inl (hCurA2Base h)⟩
            · exact ⟨Nat.lt_succ_of_lt hCurB2Lt, fun h => Or.inr (hCurB2Base h)⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨_, hySh', hTyMm⟩ := hNoUnpackEq hNU
        refine ⟨cEnv4, tyVal, hySh', Nat.le_refl _, Nat.lt_of_lt_of_le hOutLt hBaseLe4, fun _ => trivial,
          fun _ _ => rfl, hOutEnv4, hTyMm, fun cn hcn => ?_⟩
        simp only [List.mem_singleton] at hcn; subst hcn
        refine ⟨⟨⟨hHPos, hMPos, by omega⟩, tvA2, tvB2, tyVal, hshA2, hshB2, hySh',
            hEnvA2_4, hEnvB2, hOutEnv4, fun outCh r ni => by
              rw [hTyMm outCh r ni]
              apply evalNeMatmulCell_congr_mv
              · intro ki hki; simp only [hki, ↓reduceDIte, Nat.zero_add]
              · intro ki hki; simp only [hki, ↓reduceDIte]⟩,
          by dsimp only [DagAneNode.outId]; exact Nat.lt_of_lt_of_le hOutLt hBaseLe4, fun _ => rfl,
          fun v hv => by
            simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨hCurA2Lt4, fun h => Or.inl (hCurA2Base h)⟩
            · exact ⟨hCurB2Lt, fun h => Or.inr (hCurB2Base h)⟩⟩
    · simp only [mmRes, hm16, ↓reduceIte]
      have hNumSlicesLim : Vane.Tiling.ceilDiv m 16 = 0 ∨ (0 + Vane.Tiling.ceilDiv m 16 - 1) * 16 < m := by
        unfold Vane.Tiling.ceilDiv; simp only [show (16 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (by omega)
      have hNumSlicesCover : m ≤ Vane.Tiling.ceilDiv m 16 * 16 := by
        unfold Vane.Tiling.ceilDiv; simp only [show (16 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
      obtain ⟨hNidSEq, hSlIdsRange, cEnvS, tsSl, hPresS, hSlNodesSat, hJoinInputsS, hJoinPixS⟩ :=
        buildMatmulSliceNodes_sound (curA := curA2) (curB := curB2) (heads := heads) (totalM := m)
          (k := k) (n := n) (scaleBits := scaleBits) ⟨hHPos, hMPos, hKPos, hNPos⟩ hshA2 hshB2
          (Vane.Tiling.ceilDiv m 16) 0 nid4 cEnv4 hCurA2Lt4 hCurB2Lt hEnvA2_4 hEnvB2 hNumSlicesLim
      let slRes := buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) nid4
      have hSlNidGe4 : nid4 ≤ slRes.2.2.2 := by rw [show slRes.2.2.2 = nid4 + Vane.Tiling.ceilDiv m 16 from hNidSEq]; exact Nat.le_add_right _ _
      have hSlBaseLe : synthBase ≤ slRes.2.2.2 := Nat.le_trans hBaseLe4 hSlNidGe4
      have hJoinEqTMm : ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
          tMm outCh r ni = evalMatmulJoinPixel heads n tsSl (outCh.val / m) (outCh.val % m) ni := fun outCh r ni => by
        have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ outCh.isLt)
        have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
        have h1 := hJoinPixS ⟨outCh.val / m, hbi⟩ (outCh.val % m) ni (by omega) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add, hbi, hmi, and_self, ↓reduceDIte] at h1
        exact h1.symm
      cases hNU : needUnpack with
      | true =>
        simp only [↓reduceIte]
        let tvMm := tensorToTensorVal { c := heads * m, h := 1, w := n } tMm
        let cEnv5 := Env.set cEnvS slRes.2.2.2 tvMm
        have hPres5S : ∀ v < slRes.2.2.2, cEnv5 v = cEnvS v := fun v hv => envSet_ne (Nat.ne_of_lt hv)
        refine ⟨cEnv5, tvMm, rfl, Nat.le_trans hSlNidGe4 (Nat.le_succ _), Nat.lt_succ_self _,
          fun hc => absurd hc (Nat.not_lt_of_ge hSlBaseLe),
          fun v hv => by rw [hPres5S v (Nat.lt_of_lt_of_le hv hSlNidGe4), hPresS v hv],
          envSet_eq,
          fun outCh r ni => by rw [tensorValToTensor_tensorToTensorVal_mv],
          fun cn hcn => ?_⟩
        rcases List.mem_append.mp hcn with hSl | hJn
        · have ⟨hsat, hlo, hhi, hins⟩ := hSlNodesSat cn hSl
          have hOutLtS : cn.outId < slRes.2.2.2 := by rw [show slRes.2.2.2 = nid4 + Vane.Tiling.ceilDiv m 16 from hNidSEq]; exact hhi
          refine ⟨matmulSubNodeSatisfied_of_agree hsat (hPres5S cn.outId hOutLtS) (fun v hv => by
              rw [hins] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact hPres5S _ (Nat.lt_of_lt_of_le hCurA2Lt4 hSlNidGe4)
              · exact hPres5S _ (Nat.lt_of_lt_of_le hCurB2Lt hSlNidGe4)),
            Nat.lt_succ_of_lt hOutLtS, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hlo)), fun v hv => by
              rw [hins] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hCurA2Lt4 hSlNidGe4), fun h => Or.inl (hCurA2Base h)⟩
              · exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hCurB2Lt hSlNidGe4), fun h => Or.inr (hCurB2Base h)⟩⟩
        · simp only [List.mem_singleton] at hJn; subst hJn
          refine ⟨⟨hMPos, tvMm, rfl, tsSl, envSet_eq,
              coreMatmulJoinInputs_of_agree hJoinInputsS (fun v hv => hPres5S v (by have := (hSlIdsRange v hv).2; rw [show slRes.2.2.2 = nid4 + Vane.Tiling.ceilDiv m 16 from hNidSEq]; exact this)),
              fun outCh r ni => by rw [tensorValToTensor_tensorToTensorVal_mv]; exact hJoinEqTMm outCh r ni⟩,
            by simp [DagAneNode.outId], fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge hSlBaseLe),
            fun v hv => by
              have hRange := hSlIdsRange v hv
              have hvLtS : v < slRes.2.2.2 := by rw [show slRes.2.2.2 = nid4 + Vane.Tiling.ceilDiv m 16 from hNidSEq]; exact hRange.2
              exact ⟨Nat.lt_succ_of_lt hvLtS, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hRange.1))⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨_, hySh', hTyMm⟩ := hNoUnpackEq hNU
        have hOutEnvS : cEnvS outId = some tyVal := by rw [hPresS outId (Nat.lt_of_lt_of_le hOutLt hBaseLe4)]; exact hOutEnv4
        refine ⟨cEnvS, tyVal, hySh', hSlNidGe4, Nat.lt_of_lt_of_le hOutLt hSlBaseLe, fun _ => trivial,
          hPresS, hOutEnvS, hTyMm, fun cn hcn => ?_⟩
        rcases List.mem_append.mp hcn with hSl | hJn
        · have ⟨hsat, hlo, hhi, hins⟩ := hSlNodesSat cn hSl
          have hOutLtS : cn.outId < slRes.2.2.2 := by rw [show slRes.2.2.2 = nid4 + Vane.Tiling.ceilDiv m 16 from hNidSEq]; exact hhi
          refine ⟨hsat, hOutLtS, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hlo)), fun v hv => by
            rw [hins] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨Nat.lt_of_lt_of_le hCurA2Lt4 hSlNidGe4, fun h => Or.inl (hCurA2Base h)⟩
            · exact ⟨Nat.lt_of_lt_of_le hCurB2Lt hSlNidGe4, fun h => Or.inr (hCurB2Base h)⟩⟩
        · simp only [List.mem_singleton] at hJn; subst hJn
          refine ⟨⟨hMPos, tyVal, hySh', tsSl, hOutEnvS, hJoinInputsS,
              fun outCh r ni => by rw [hTyMm outCh r ni]; exact hJoinEqTMm outCh r ni⟩,
            by dsimp only [DagAneNode.outId]; exact Nat.lt_of_lt_of_le hOutLt hSlBaseLe, fun _ => rfl,
            fun v hv => by
              have hRange := hSlIdsRange v hv
              have hvLtS : v < slRes.2.2.2 := by rw [show slRes.2.2.2 = nid4 + Vane.Tiling.ceilDiv m 16 from hNidSEq]; exact hRange.2
              exact ⟨hvLtS, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hRange.1))⟩⟩
  obtain ⟨cEnv5, tvMm, hshMm, hNid5Ge, hMmOutLt, hMmOutBase, hPres5, hEnvMm, hValMm, hSat5⟩ := hStage5
  -- Combine all 6 stages into `cEnv5`!
  have hPres5_all : ∀ v < nextSynthId, cEnv5 v = envBase v := fun v hv => by
    rw [hPres5 v (by omega), hPres4Base v hv]
  have hPres_to_5 : ∀ (nid : Nat) (cEnvK : Env UInt16),
      nid ≤ mmRes.2.2 → (∀ v < nid, cEnv5 v = cEnvK v) →
      ∀ (ns : List DagAneNode),
        (∀ cn ∈ ns, MatmulSubNodeSatisfied cEnvK cn ∧ cn.outId < nid ∧
          (cn.outId < synthBase → cn.outId = outId) ∧
          (∀ v ∈ cn.inIds, v < nid ∧ (v < synthBase → v = aId ∨ v = bId))) →
        ∀ cn ∈ ns, MatmulSubNodeSatisfied cEnv5 cn ∧ cn.outId < mmRes.2.2 ∧
          (cn.outId < synthBase → cn.outId = outId) ∧
          (∀ v ∈ cn.inIds, v < mmRes.2.2 ∧ (v < synthBase → v = aId ∨ v = bId)) := by
    intro nid cEnvK hle hAg ns hAll cn hcn
    have ⟨hsat, hoLt, hoBase, hins⟩ := hAll cn hcn
    refine ⟨matmulSubNodeSatisfied_of_agree hsat (hAg cn.outId hoLt) (fun v hv => hAg v (hins v hv).1),
      Nat.lt_of_lt_of_le hoLt hle, hoBase, fun v hv => ⟨Nat.lt_of_lt_of_le (hins v hv).1 hle, (hins v hv).2⟩⟩
  have hSat1_5 := hPres_to_5 nid1 cEnv1 (by omega)
    (fun v hv => by rw [hPres5 v (by omega), hPres4 v (by omega), hPres3 v (by omega), hPres2 v hv]) packANodes hSat1
  have hSat2_5 := hPres_to_5 nid2 cEnv2 (by omega)
    (fun v hv => by rw [hPres5 v (by omega), hPres4 v (by omega), hPres3 v hv]) packBNodes hSat2
  have hSat3_5 := hPres_to_5 nid3 cEnv3 (by omega)
    (fun v hv => by rw [hPres5 v (by omega), hPres4 v hv]) trANodes hSat3
  have hSat4_5 := hPres_to_5 nid4 cEnv4 hNid5Ge hPres5 trBNodes hSat4
  let unpackNodes : List DagAneNode :=
    if needUnpack then [.reshape mmRes.2.1 outId { c := heads * m, h := 1, w := n } outDims false] else []
  have hSat6_5 : ∀ cn ∈ unpackNodes,
      MatmulSubNodeSatisfied cEnv5 cn ∧ cn.outId < mmRes.2.2 ∧
      (cn.outId < synthBase → cn.outId = outId) ∧
      (∀ v ∈ cn.inIds, v < mmRes.2.2 ∧ (v < synthBase → v = aId ∨ v = bId)) := by
    intro cn hcn
    cases hNU : needUnpack with
    | false => simp [unpackNodes, hNU] at hcn
    | true =>
      simp only [unpackNodes, hNU, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
      have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hNU).1
      have hOut4D : outDims = { c := heads, h := m, w := n } := by
        simp only [h4, ↓reduceIte] at hDimsMode; exact hDimsMode.2.2
      have hCountOut : (heads * m) * 1 * n = outDims.c * outDims.h * outDims.w := by
        rw [hOut4D]; simp [Nat.mul_one]
      have hOutEnv5 : cEnv5 outId = some tyVal := by rw [hPres5_all outId (by omega)]; exact hOutEnv
      have hBaseLe4' : synthBase ≤ nid4 := Nat.le_trans hBaseLe (Nat.le_trans hNid1Ge (Nat.le_trans hNid2Ge (Nat.le_trans hNid3Ge hNid4Ge)))
      have hMmOutGe : synthBase ≤ mmRes.2.1 := by
        by_cases hm16 : m ≤ 16
        · simp only [mmRes, hm16, hNU, ↓reduceIte]; exact hBaseLe4'
        · simp only [mmRes, hm16, hNU, ↓reduceIte]
          have hNidSGe : nid4 ≤ (buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) nid4).2.2.2 := by
            have hAux : ∀ rem si (nid : Nat), nid ≤ (buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits si rem nid).2.2.2 := by
              intro rem; induction rem with
              | zero => intro _ _; exact Nat.le_refl _
              | succ r' ih => intro si nid; dsimp [buildMatmulSliceNodes]; exact Nat.le_trans (Nat.le_succ _) (ih (si + 1) (nid + 1))
            exact hAux _ _ _
          exact Nat.le_trans hBaseLe4' hNidSGe
      refine ⟨⟨⟨Nat.mul_pos hHPos hMPos, Nat.zero_lt_one, hNPos⟩, hCountOut, tvMm, tyVal, hshMm, hySh,
          hEnvMm, hOutEnv5, fun ch r col => ?_⟩,
        by dsimp only [DagAneNode.outId]; exact Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hBaseLe4' hNid5Ge), fun _ => rfl,
        fun v hv => by
          simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
          exact ⟨hMmOutLt, fun hc => absurd hc (Nat.not_lt_of_ge hMmOutGe)⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hTyPixel ch r col, hValMm, hTMmEqRead _ ⟨0, Nat.zero_lt_one⟩ _]
      have hOutH : outDims.h = m := by rw [hOut4D]
      have hOutW : outDims.w = n := by rw [hOut4D]
      have hrLtM : r.val < m := hOutH ▸ r.isLt
      have hcolLtN : col.val < n := hOutW ▸ col.isLt
      have hDivN : ((ch.val * outDims.h + r.val) * outDims.w + col.val) / (1 * n) = ch.val * m + r.val := by
        have h1 : ((ch.val * m + r.val) * n + col.val) / (1 * n) = ch.val * m + r.val := by
          rw [Nat.one_mul, Nat.add_comm, Nat.add_mul_div_right _ _ hNPos, Nat.div_eq_of_lt hcolLtN, Nat.zero_add]
        simpa [hOutH, hOutW] using h1
      have hModN : ((ch.val * outDims.h + r.val) * outDims.w + col.val) % (1 * n) = col.val := by
        have h1 : ((ch.val * m + r.val) * n + col.val) % (1 * n) = col.val := by
          rw [Nat.one_mul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcolLtN]
        simpa [hOutH, hOutW] using h1
      have hDivM : (ch.val * m + r.val) / m = ch.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMPos, Nat.div_eq_of_lt hrLtM, Nat.zero_add]
      have hModM : (ch.val * m + r.val) % m = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLtM]
      simp only [h4, ↓reduceIte, hDivN, hModN, hDivM, hModM]
      rw [Nat.mod_eq_of_lt hcolLtN]
  have hBuildEq : buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId =
      (packANodes ++ packBNodes ++ trANodes ++ trBNodes ++ mmRes.1 ++ unpackNodes, mmRes.2.2) := by
    have hStepA : (if packAFlag then ([DagAneNode.reshape aId nextSynthId aDims { c := heads * rA, h := 1, w := cA } true], nextSynthId, nextSynthId + 1) else ([], aId, nextSynthId)) = (packANodes, curA1, nid1) := by
      by_cases h : packAFlag = true <;> simp [h, packANodes, curA1, nid1]
    have hStepB : (if packBFlag then ([DagAneNode.reshape bId nid1 bDims { c := heads * rB, h := 1, w := cB } true], nid1, nid1 + 1) else ([], bId, nid1)) = (packBNodes, curB1, nid2) := by
      by_cases h : packBFlag = true <;> simp [h, packBNodes, curB1, nid2]
    have hStepTA : (if trA then ([DagAneNode.matmulTr curA1 nid2 heads k m], nid2, nid2 + 1) else ([], curA1, nid2)) = (trANodes, curA2, nid3) := by
      by_cases h : trA = true <;> simp [h, trANodes, curA2, nid3]
    have hStepTB : (if trB then ([DagAneNode.matmulTr curB1 nid3 heads n k], nid3, nid3 + 1) else ([], curB1, nid3)) = (trBNodes, curB2, nid4) := by
      by_cases h : trB = true <;> simp [h, trBNodes, curB2, nid4]
    unfold buildCoreMatmulDagNodes
    change (let (pa, ca1, n1) := if packAFlag then ([DagAneNode.reshape aId nextSynthId aDims { c := heads * rA, h := 1, w := cA } true], nextSynthId, nextSynthId + 1) else ([], aId, nextSynthId)
            let (pb, cb1, n2) := if packBFlag then ([DagAneNode.reshape bId n1 bDims { c := heads * rB, h := 1, w := cB } true], n1, n1 + 1) else ([], bId, n1)
            let (taN, ca2, n3) := if trA then ([DagAneNode.matmulTr ca1 n2 heads k m], n2, n2 + 1) else ([], ca1, n2)
            let (tbN, cb2, n4) := if trB then ([DagAneNode.matmulTr cb1 n3 heads n k], n3, n3 + 1) else ([], cb1, n3)
            let (mmN, mmId, n5) :=
              if m ≤ 16 then
                let mid := if needUnpack then n4 else outId
                let nn := if needUnpack then n4 + 1 else n4
                ([DagAneNode.neMatmul ca2 cb2 mid heads m k n 0 m scaleBits], mid, nn)
              else
                let ns := Vane.Tiling.ceilDiv m 16
                let (sN, sIds, sMs, nS) := buildMatmulSliceNodes ca2 cb2 heads m k n scaleBits 0 ns n4
                let mid := if needUnpack then nS else outId
                let nn := if needUnpack then nS + 1 else nS
                (sN ++ [DagAneNode.matmulJoin sIds mid heads m n sMs], mid, nn)
            let uN := if needUnpack then [DagAneNode.reshape mmId outId { c := heads * m, h := 1, w := n } outDims false] else []
            (pa ++ pb ++ taN ++ tbN ++ mmN ++ uN, n5)) = _
    rw [hStepA]; dsimp only
    rw [hStepB]; dsimp only
    rw [hStepTA]; dsimp only
    rw [hStepTB]
  rw [hBuildEq]
  refine ⟨cEnv5, by omega, hPres5_all, fun cn hcn => ?_⟩
  simp only [List.mem_append] at hcn
  rcases hcn with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact hSat1_5 cn h1
  · exact hSat2_5 cn h2
  · exact hSat3_5 cn h3
  · exact hSat4_5 cn h4
  · exact hSat5 cn h5
  · exact hSat6_5 cn h6

end Vane.Proofs.V2
