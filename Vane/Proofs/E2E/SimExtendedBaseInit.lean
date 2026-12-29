module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseInit.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 2. Initializer extraction properties & `evalOnnxGraph_of_extended`
-- ============================================================================

theorem extractOnnxAllInitSpecsWithF32Aux_props
    (ts : List OnnxTensor) (seen : List String)
    {fp16 : List OnnxInitSpec} {i64 : OnnxInt64InitMap}
    {q : OnnxQuantInitMap} {f32 : OnnxF32InitMap}
    (hOk : extractOnnxAllInitSpecsWithF32Aux ts seen = .ok (fp16, i64, q, f32)) :
    (fp16.map (·.name)).Nodup ∧
    (∀ nm, nm ∈ seen → nm ∉ fp16.map (·.name) ∧ nm ∉ i64.map (·.1) ∧
      nm ∉ q.map (·.1) ∧ nm ∉ f32.map (·.1)) ∧
    (∀ nm, nm ∈ fp16.map (·.name) → nm ∉ i64.map (·.1)) := by
  induction ts generalizing seen fp16 i64 q f32 with
  | nil =>
    cases hOk
    exact ⟨List.nodup_nil, fun _ _ => ⟨by simp, by simp, by simp, by simp⟩, fun _ h => by cases h⟩
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithF32Aux at hOk
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at hOk
      ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
      ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
      obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
      cases hPure
      obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
      have hSpecNotIn : spec.name ∉ fp16T.map (·.name) ∧ spec.name ∉ i64T.map (·.1) :=
        ⟨(hSeenT spec.name (by simp)).1, (hSeenT spec.name (by simp)).2.1⟩
      refine ⟨List.nodup_cons.mpr ⟨hSpecNotIn.1, hNodupT⟩, ?_, ?_⟩
      · intro nm hNm
        have hNe : nm ≠ spec.name := by
          intro hEq
          have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
          rw [hC] at hNotSeen; cases hNotSeen
        have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
        exact ⟨by simp [hNe, hT.1], hT.2.1, hT.2.2.1, hT.2.2.2⟩
      · intro nm hNm
        rcases List.mem_cons.mp hNm with rfl | hTl
        · exact hSpecNotIn.2
        · exact hDisjT nm hTl
    · simp only [Bool.eq_false_iff.mpr h16, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hI64 : (t.dataType == onnxInt64) = true
      · simp only [hI64, ↓reduceIte] at hOk
        ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
        ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
        obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
        cases hPure
        obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
        refine ⟨hNodupT, ?_, ?_⟩
        · intro nm hNm
          have hNe : nm ≠ spec.name := by
            intro hEq
            have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
            rw [hC] at hNotSeen; cases hNotSeen
          have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
          exact ⟨hT.1, by simp [hNe, hT.2.1], hT.2.2.1, hT.2.2.2⟩
        · intro nm hNm
          have hNe : nm ≠ spec.name := by
            intro hEq; exact (hSeenT spec.name (by simp)).1 (hEq ▸ hNm)
          simp [hNe, hDisjT nm hNm]
      · simp only [Bool.eq_false_iff.mpr hI64, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at hOk
          ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
          ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
          obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
          cases hPure
          obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
          refine ⟨hNodupT, ?_, hDisjT⟩
          intro nm hNm
          have hNe : nm ≠ spec.name := by
            intro hEq
            have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
            rw [hC] at hNotSeen; cases hNotSeen
          have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
          exact ⟨hT.1, hT.2.1, by simp [hNe, hT.2.2.1], hT.2.2.2⟩
        · simp only [Bool.eq_false_iff.mpr hQ, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases hF32 : (t.dataType == onnxFloat32) = true
          · simp only [hF32, ↓reduceIte] at hOk
            ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
            ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
            obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
            cases hPure
            obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
            refine ⟨hNodupT, ?_, hDisjT⟩
            intro nm hNm
            have hNe : nm ≠ spec.name := by
              intro hEq
              have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
              rw [hC] at hNotSeen; cases hNotSeen
            have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
            exact ⟨hT.1, hT.2.1, hT.2.2.1, by simp [hNe, hT.2.2.2]⟩
          · simp [Bool.eq_false_iff.mpr hF32] at hOk

theorem extractOnnxAllInitSpecsWithF32_nodup {g : OnnxGraph}
    {fp16 : Array OnnxInitSpec} {i64 : OnnxInt64InitMap}
    {q : OnnxQuantInitMap} {f32 : OnnxF32InitMap}
    (hOk : extractOnnxAllInitSpecsWithF32 g = .ok (fp16, i64, q, f32)) :
    (fp16.toList.map (·.name)).Nodup := by
  unfold extractOnnxAllInitSpecsWithF32 at hOk
  obtain ⟨⟨fp16L, i64L, qL, f32L⟩, hAux, hPure⟩ := except_bind_ok hOk
  cases hPure
  exact (extractOnnxAllInitSpecsWithF32Aux_props g.initializers.toList [] hAux).1

private theorem extractOnnxAllInitSpecsWithQuantAux_implies_f32
    (ts : List OnnxTensor) (seen : List String)
    {fp16 : List OnnxInitSpec} {i64 : OnnxInt64InitMap} {q : OnnxQuantInitMap}
    (hOk : extractOnnxAllInitSpecsWithQuantAux ts seen = .ok (fp16, i64, q)) :
    extractOnnxAllInitSpecsWithF32Aux ts seen = .ok (fp16, i64, q, []) := by
  induction ts generalizing seen fp16 i64 q with
  | nil => cases hOk; rfl
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithQuantAux at hOk
    unfold extractOnnxAllInitSpecsWithF32Aux
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at hOk ⊢
      ((try dsimp only at hOk); obtain ⟨spec, hP, h1⟩ := except_bind_ok hOk)
      ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
      obtain ⟨⟨fp16T, i64T, qT⟩, hRec, hPure⟩ := except_bind_ok h2
      cases hPure
      simp only [bind, Except.bind, pure, Except.pure, hP, hNotSeen, Bool.false_eq_true, ↓reduceIte,
        ih (spec.name :: seen) hRec]
    · simp only [Bool.eq_false_iff.mpr h16, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      by_cases hI64 : (t.dataType == onnxInt64) = true
      · simp only [hI64, ↓reduceIte] at hOk ⊢
        ((try dsimp only at hOk); obtain ⟨spec, hP, h1⟩ := except_bind_ok hOk)
        ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
        obtain ⟨⟨fp16T, i64T, qT⟩, hRec, hPure⟩ := except_bind_ok h2
        cases hPure
        simp only [bind, Except.bind, pure, Except.pure, hP, hNotSeen, Bool.false_eq_true, ↓reduceIte,
          ih (spec.name :: seen) hRec]
      · simp only [Bool.eq_false_iff.mpr hI64, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at hOk ⊢
          ((try dsimp only at hOk); obtain ⟨spec, hP, h1⟩ := except_bind_ok hOk)
          ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
          obtain ⟨⟨fp16T, i64T, qT⟩, hRec, hPure⟩ := except_bind_ok h2
          cases hPure
          simp only [bind, Except.bind, pure, Except.pure, hP, hNotSeen, Bool.false_eq_true, ↓reduceIte,
            ih (spec.name :: seen) hRec]
        · simp [Bool.eq_false_iff.mpr hQ] at hOk

theorem extractOnnxAllInitSpecsWithQuant_implies_f32 {g : OnnxGraph}
    {fp16 : Array OnnxInitSpec} {i64 : OnnxInt64InitMap} {q : OnnxQuantInitMap}
    (hOk : extractOnnxAllInitSpecsWithQuant g = .ok (fp16, i64, q)) :
    extractOnnxAllInitSpecsWithF32 g = .ok (fp16, i64, q, []) := by
  unfold extractOnnxAllInitSpecsWithQuant at hOk
  obtain ⟨⟨fp16L, i64L, qL⟩, hAux, hPure⟩ := except_bind_ok hOk
  cases hPure
  unfold extractOnnxAllInitSpecsWithF32
  simp only [bind, Except.bind, pure, Except.pure, extractOnnxAllInitSpecsWithQuantAux_implies_f32 _ _ hAux]

theorem extractOnnxInputSpecsAux_disjoint
    (vis : List OnnxValueInfo) (seen : List String) {specs : List OnnxInputSpec}
    (hOk : extractOnnxInputSpecsAux vis seen = .ok specs) :
    ∀ nm, nm ∈ seen → nm ∉ specs.map (·.name) := by
  induction vis generalizing seen specs with
  | nil => cases hOk; intro _ _ h; cases h
  | cons vi rest ih =>
    unfold extractOnnxInputSpecsAux at hOk
    ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
    ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
    ((try dsimp only at h2); obtain ⟨tail, hRec, hPure⟩ := except_bind_ok h2)
    cases hPure
    intro nm hNm
    have hNe : nm ≠ spec.name := by
      intro hEq
      have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
      rw [hC] at hNotSeen; cases hNotSeen
    have hTl := ih (spec.name :: seen) hRec nm (List.mem_cons_of_mem _ hNm)
    simp [hNe, hTl]

theorem onnxValEnvLookup_buildOnnxInputEnv_none
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16)) (env : OnnxValEnv)
    {env' : OnnxValEnv} (hOk : buildOnnxInputEnv specs surfs env = .ok env')
    {nm : String} (hNotInEnv : onnxValEnvLookup env nm = none)
    (hNotInSpecs : nm ∉ specs.map (·.name)) :
    onnxValEnvLookup env' nm = none := by
  induction specs generalizing surfs env env' with
  | nil =>
    cases surfs with
    | nil => cases hOk; exact hNotInEnv
    | cons _ _ => cases hOk
  | cons sp rest ih =>
    cases surfs with
    | nil => cases hOk
    | cons s sRest =>
      unfold buildOnnxInputEnv at hOk
      by_cases hPres : surfaceAllActivePresent sp.dims s = true
      · simp only [hPres, ↓reduceIte] at hOk
        have hNe : (sp.name == nm) = false := by
          apply beq_false_of_ne
          intro hEq; apply hNotInSpecs; simp [hEq]
        apply ih sRest ((sp.name, _) :: env) hOk
        · simp [onnxValEnvLookup, hNe, hNotInEnv]
        · intro hMem; apply hNotInSpecs; simp [hMem]
      · simp [Bool.eq_false_iff.mpr hPres] at hOk

theorem onnxValEnvLookup_buildOnnxInitEnv_none
    (inits : List OnnxInitSpec) (env : OnnxValEnv) {nm : String}
    (hNotInEnv : onnxValEnvLookup env nm = none)
    (hNotInInits : nm ∉ inits.map (·.name)) :
    onnxValEnvLookup (buildOnnxInitEnv inits env) nm = none := by
  induction inits generalizing env with
  | nil => exact hNotInEnv
  | cons sp rest ih =>
    unfold buildOnnxInitEnv
    have hNe : (sp.name == nm) = false := by
      apply beq_false_of_ne
      intro hEq; apply hNotInInits; simp [hEq]
    apply ih ((sp.name, _) :: env)
    · simp [onnxValEnvLookup, hNe, hNotInEnv]
    · intro hMem; apply hNotInInits; simp [hMem]

theorem onnxValEnvLookup_buildOnnxInitEnv_isSome_of_mem
    (inits : List OnnxInitSpec) (env : OnnxValEnv) (nm : String)
    (hMem : (onnxFp16InitLookup inits nm).isSome = true) :
    (onnxValEnvLookup (buildOnnxInitEnv inits env) nm).isSome = true := by
  induction inits generalizing env with
  | nil => simp [onnxFp16InitLookup] at hMem
  | cons sp rest ih =>
    unfold onnxFp16InitLookup at hMem
    unfold buildOnnxInitEnv
    let tvSp : TensorVal UInt16 := {
      shape := sp.shape
      data := fun idx => (f16BytesToWords sp.fp16Bytes).getD idx.val 0x0000
    }
    by_cases hEq : (sp.name == nm) = true
    · have hHead : (onnxValEnvLookup ((sp.name, tvSp) :: env) nm).isSome = true := by
        simp [onnxValEnvLookup, hEq]
      have hMono : ∀ (ls : List OnnxInitSpec) (e : OnnxValEnv),
          (onnxValEnvLookup e nm).isSome = true →
          (onnxValEnvLookup (buildOnnxInitEnv ls e) nm).isSome = true := by
        intro ls; induction ls with
        | nil => intro _ h; exact h
        | cons s r ihr =>
          intro e h
          unfold buildOnnxInitEnv
          apply ihr
          by_cases hS : (s.name == nm) = true
          · simp [onnxValEnvLookup, hS]
          · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hS, h]
      exact hMono rest ((sp.name, tvSp) :: env) hHead
    · simp only [Bool.eq_false_iff.mpr hEq, Bool.false_eq_true, ↓reduceIte] at hMem
      exact ih ((sp.name, tvSp) :: env) hMem

theorem onnxInt64EnvLookup_isSome_mem (i64 : OnnxInt64InitMap) (nm : String) :
    (onnxInt64EnvLookup i64 nm).isSome = true → nm ∈ i64.map (·.1) := by
  induction i64 with
  | nil => simp [onnxInt64EnvLookup]
  | cons p rest ih =>
    unfold onnxInt64EnvLookup
    by_cases h : (p.1 == nm) = true
    · intro _; have hEq := beq_iff_eq.mp h; simp [hEq]
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      intro hRec; exact List.mem_cons_of_mem _ (ih hRec)

theorem checkOutputsFreshInState_singleton {st : OnnxEvalState} {outName : String}
    (hNe : outName.isEmpty = false)
    (hEnv : (onnxValEnvLookup st.env outName).isSome = false)
    (hI64 : (onnxInt64EnvLookup st.int64Inits outName).isSome = false)
    (hQ : (onnxQuantInitLookup st.quantInits outName).isSome = false)
    (hF32 : (onnxF32EnvLookup st.f32Inits outName).isSome = false)
    (hDeq : (onnxDeqWeightLookup st.deqEnv outName).isSome = false) :
    checkOutputsFreshInState st [] [outName] = .ok () := by
  simp [checkOutputsFreshInState, isNameBoundInState, hNe, hEnv, hI64, hQ, hF32, hDeq]

theorem checkOutputsDisjointFromInt64_mem {i64 : OnnxInt64InitMap} {outs : List String}
    (hOk : checkOutputsDisjointFromInt64 i64 outs = .ok ()) :
    ∀ nm ∈ outs, nm.isEmpty = false → (onnxInt64EnvLookup i64 nm).isSome = false := by
  induction outs with
  | nil => intro _ h; cases h
  | cons o rest ih =>
    unfold checkOutputsDisjointFromInt64 at hOk
    by_cases hBad : (!o.isEmpty && (onnxInt64EnvLookup i64 o).isSome) = true
    · simp [hBad] at hOk
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      intro nm hMem hNe
      rcases List.mem_cons.mp hMem with rfl | hTl
      · simp only [hNe, Bool.not_false, Bool.true_and] at hBadF; exact hBadF
      · exact ih hOk nm hTl hNe

theorem checkOutputsDisjointFromQuant_mem {q : OnnxQuantInitMap} {outs : List String}
    (hOk : checkOutputsDisjointFromQuant q outs = .ok ()) :
    ∀ nm ∈ outs, nm.isEmpty = false → (onnxQuantInitLookup q nm).isSome = false := by
  induction outs with
  | nil => intro _ h; cases h
  | cons o rest ih =>
    unfold checkOutputsDisjointFromQuant at hOk
    by_cases hBad : (!o.isEmpty && (onnxQuantInitLookup q o).isSome) = true
    · simp [hBad] at hOk
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      intro nm hMem hNe
      rcases List.mem_cons.mp hMem with rfl | hTl
      · simp only [hNe, Bool.not_false, Bool.true_and] at hBadF; exact hBadF
      · exact ih hOk nm hTl hNe

theorem checkOutputsDisjointFromDeq_mem {d : OnnxDeqWeightMap} {outs : List String}
    (hOk : checkOutputsDisjointFromDeq d outs = .ok ()) :
    ∀ nm ∈ outs, nm.isEmpty = false → (onnxDeqWeightLookup d nm).isSome = false := by
  induction outs with
  | nil => intro _ h; cases h
  | cons o rest ih =>
    unfold checkOutputsDisjointFromDeq at hOk
    by_cases hBad : (!o.isEmpty && (onnxDeqWeightLookup d o).isSome) = true
    · simp [hBad] at hOk
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      intro nm hMem hNe
      rcases List.mem_cons.mp hMem with rfl | hTl
      · simp only [hNe, Bool.not_false, Bool.true_and] at hBadF; exact hBadF
      · exact ih hOk nm hTl hNe

theorem checkSplitOutputsFresh_implies_state
    {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 : OnnxInt64InitMap} {deq : OnnxDeqWeightMap} {env : OnnxValEnv}
    (seen outs : List String)
    (hOk : checkSplitOutputsFresh i64 q deq env seen outs = .ok ()) :
    checkOutputsFreshInState
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState)
      seen outs = .ok () ∧
    (∀ nm ∈ outs, nm.isEmpty = false ∧ (onnxInt64EnvLookup i64 nm).isSome = false) := by
  induction outs generalizing seen with
  | nil => exact ⟨rfl, fun _ h => by cases h⟩
  | cons o rest ih =>
    unfold checkSplitOutputsFresh at hOk
    by_cases hE : o.isEmpty = true
    · simp [hE] at hOk
    · have hEF := Bool.eq_false_iff.mpr hE
      simp only [hEF, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hB : (seen.contains o || (onnxValEnvLookup env o).isSome ||
          (onnxInt64EnvLookup i64 o).isSome || (onnxQuantInitLookup q o).isSome ||
          (onnxDeqWeightLookup deq o).isSome) = true
      · simp only [hB, ↓reduceIte] at hOk; cases hOk
      · have hBF := Bool.eq_false_iff.mpr hB
        simp only [hBF, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨hRecFr, hRecMem⟩ := ih (o :: seen) hOk
        simp only [Bool.or_eq_false_iff] at hBF
        obtain ⟨⟨⟨⟨hS, hEv⟩, hI⟩, hQ⟩, hD⟩ := hBF
        refine ⟨?_, ?_⟩
        · unfold checkOutputsFreshInState
          simp only [isNameBoundInState, hEF, hS, hEv, hI, hQ, onnxF32EnvLookup, hD,
            Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hRecFr]
        · intro nm hMem
          rcases List.mem_cons.mp hMem with rfl | hTl
          · exact ⟨hEF, hI⟩
          · exact hRecMem nm hTl

theorem evalOnnxSplitOutputsAux_eq_extended
    (x : TensorVal UInt16) (ax offset : Nat) (env : OnnxValEnv)
    (names : List String) (sizes : List Nat) {env' : OnnxValEnv}
    (hOk : evalOnnxSplitOutputsAux x ax offset env names sizes = .ok env') :
    evalOnnxSplitOutputsExtendedAux x ax offset env names sizes = .ok env' ∧
    (∀ nm, (onnxValEnvLookup env' nm).isSome = true →
      (onnxValEnvLookup env nm).isSome = true ∨ nm ∈ names) ∧
    (∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
  induction names generalizing offset env sizes env' with
  | nil =>
    cases sizes with
    | nil => cases hOk; exact ⟨rfl, fun _ h => Or.inl h, fun _ h => h⟩
    | cons _ _ => cases hOk
  | cons outName rest ih =>
    cases sizes with
    | nil => cases hOk
    | cons sz restSz =>
      unfold evalOnnxSplitOutputsAux at hOk
      dsimp only at hOk
      cases hSl : evalSlice ((Array.replicate x.shape.length 0).set! ax offset)
          (x.shape.toArray.set! ax (offset + sz)) (Array.replicate x.shape.length 1) x with
      | none => rw [hSl] at hOk; cases hOk
      | some y =>
        rw [hSl] at hOk; dsimp only at hOk
        ((try dsimp only at hOk); obtain ⟨_, h1⟩ := except_ite_throw_any hOk)
        obtain ⟨hExtR, hDomR, hMonoR⟩ := ih (offset + sz) ((outName, y) :: env) restSz h1
        refine ⟨?_, ?_, ?_⟩
        · unfold evalOnnxSplitOutputsExtendedAux
          have hSl' : evalSlice ((Array.replicate x.shape.length 0).setIfInBounds ax offset)
              (x.shape.set ax (offset + sz)).toArray (Array.replicate x.shape.length 1) x = some y := by
            simpa [Array.set!_eq_setIfInBounds, split_slice_args_eq] using hSl
          simp [hSl', hExtR]
        · intro nm hLook
          rcases hDomR nm hLook with hE | hTl
          · by_cases hEq : (outName == nm) = true
            · exact Or.inr (List.mem_cons.mpr (Or.inl (beq_iff_eq.mp hEq).symm))
            · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq] at hE
              exact Or.inl hE
          · exact Or.inr (List.mem_cons_of_mem _ hTl)
        · intro nm hLook
          apply hMonoR
          by_cases hEq : (outName == nm) = true
          · simp [onnxValEnvLookup, hEq]
          · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq, hLook]


end Vane.Proofs.E2E
