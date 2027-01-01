module

public import Test.Harness
public import Vane.Spec.FrozenE2E

@[expose] public section

/-!
# ONNX E2E Spec-Mutation Suite (`Test.SpecMutation.Onnx`)

Kernel-checked historical-bug mutant refutations for `S_compileOnnxBytes_e2e_sound`
(0 `sorry`, `[propext, Classical.choice, Quot.sound]` only, 0 `Vane.Proofs.*` imports,
0 pinned files touched):

- Parametric `S_compileOnnxBytes_e2e_sound_of` and definitional equality
  `S_compileOnnxBytes_e2e_sound_eq`.
- **Mutant 1 (`c8eb63a`):** ignored `Swish` `alpha ≠ 1.0` (`alpha = 2.0f`).
- **Mutant 2 (`3d47557`):** multi-attribute `Constant` (2 `value_*` attributes).
- **Mutant 3 (`e690a74`):** `Transpose` zero-copy elision on non-symmetric `[1, 1, 2, 2]`.
- **Mutant 4 (`c7f1b29`):** `Resize(nearest)` Q15.16 overflow (`0x7bff → 0x7c00`) and
  subnormal flush (`0x0001 → 0x0000`) drift.
- **Mutant 5 (`1993c1d`):** dropped NE `src1Dma` `depKind = 1` barrier on 2-task NE→NE
  (`ConcTrace` racing `.s1 1` while `rDone 0 = false` with `depKind = 2`, vs blocked &
  completing `allDone 2` with `depKind = 1`, paired with runtime `verifyProgramHazards`).
- **Mutant 6a/6b (`a730d52` / `7eb70ec`):** illegal `.nePool` `ocg = 3` and `neConv` `ocg = 5`
  rejected in the frozen machine micro-op decoder (`decodeNePoolOp` / `decodeNeConvOp`) and
  `validateConvOcgSafety`, paired with runtime `verifyNePoolTaskMulti` / `verifyConvTaskMulti`.
-/

namespace SpecMutationOnnxTests

open Vane.TaskStream Vane.Float16 Vane.Pe Vane.Hwx Vane.Register Vane.Verify Vane.Tiling Vane.IR
open Vane.UnifiedChain Vane.Frontend.Onnx Vane.Frontend.Lower Vane.Spec Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine Vane.Spec.MachineMicroOp

-- ============================================================================
-- 0. Shared Surface, ONNX Model, and Cleanliness Helpers
-- ============================================================================

def mkOnnxDim (v : Int) : OnnxDim := { value := v, hasValue := true }

def mkFp16VI (name : String) (ds : Array Int) : OnnxValueInfo :=
  { name := name, elemType := onnxFloat16, hasShape := true, dims := ds.map mkOnnxDim }

def mkSimpleModel (opset : Int) (g : OnnxGraph) : OnnxModel :=
  { irVersion := 9, opsetImports := #[{ domain := "", version := opset }], graph := g, hasGraph := true }

theorem surfaceOf_ext {d : TensorDims} {t1 t2 : Tensor UInt16 d}
    (h : ∀ ch r col, t1 ch r col = t2 ch r col) : surfaceOf d t1 = surfaceOf d t2 := by
  unfold surfaceOf; congr 1; funext i; dsimp only; split
  · rw [h]
  · rfl

theorem surfaceOf_clean {d : TensorDims} {t : Tensor UInt16 d}
    (hN : ∀ ch r col, isF16NaN (t ch r col) = false)
    (hE : ∀ ch r col, neNorm (t ch r col) = t ch r col) :
    (∀ (j : Fin (surfaceOf d t).size) (u : UInt16),
      (surfaceOf d t)[j.val]'j.isLt = some u → isF16NaN u = false) ∧
    (∀ (j : Fin (surfaceOf d t).size) (u : UInt16),
      (surfaceOf d t)[j.val]'j.isLt = some u → neNorm u = u) :=
  ⟨fun j u hj => by unfold surfaceOf at hj; simp only [Array.getElem_ofFn] at hj; split at hj <;> cases hj; exact hN _ _ _,
   fun j u hj => by unfold surfaceOf at hj; simp only [Array.getElem_ofFn] at hj; split at hj <;> cases hj; exact hE _ _ _⟩

theorem singleton_clean {d : TensorDims} {t : Tensor UInt16 d}
    (hN : ∀ ch r col, isF16NaN (t ch r col) = false)
    (hE : ∀ ch r col, neNorm (t ch r col) = t ch r col) :
    InputsNonNaN #[surfaceOf d t] ∧ InputsNeNorm #[surfaceOf d t] := by
  have hC := surfaceOf_clean hN hE
  have h0 : ∀ i : Fin (#[surfaceOf d t] : Array (Machine.Surface UInt16)).size, i.val = 0 := fun i => by
    have h := i.isLt; change i.val < 1 at h; omega
  exact ⟨fun i j u hj => by have hi := h0 i; cases i; subst hi; exact hC.1 j u hj,
         fun i j u hj => by have hi := h0 i; cases i; subst hi; exact hC.2 j u hj⟩

theorem surfaceOf_elem_eq {d : TensorDims} (t : Tensor UInt16 d)
    (ch r col : Nat) (hCh : ch < d.c) (hR : r < d.h) (hCol : col < d.w) :
    (surfaceOf d t).getD (surfOffset d ch r col / 2) none = some (t ⟨ch, hCh⟩ ⟨r, hR⟩ ⟨col, hCol⟩) := by
  have hRowGe : 2 * d.w ≤ surfRow d := by
    unfold surfRow Vane.Binary.alignUp
    simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (2 * d.w % 64 == 0) = true
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; omega
  have hRowMod : surfRow d % 2 = 0 := by
    unfold surfRow Vane.Binary.alignUp
    simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (2 * d.w % 64 == 0) = true
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; omega
  have hRowPos : 0 < surfRow d := by omega
  have hPlaneMod : surfPlane d % 2 = 0 := by
    unfold surfPlane; rw [Nat.mul_mod, hRowMod]; simp
  have hPlanePos : 0 < surfPlane d := by
    unfold surfPlane; exact Nat.mul_pos (by omega) hRowPos
  have hSpanMod : surfSpan d % 2 = 0 := by
    unfold surfSpan; rw [Nat.mul_mod, hPlaneMod]; simp
  have hOffMod : surfOffset d ch r col % 2 = 0 := by
    unfold surfOffset
    have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, hPlaneMod]; simp
    have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, hRowMod]; simp
    omega
  have hOffLtPlane : r * surfRow d + 2 * col < surfPlane d := by
    unfold surfPlane
    calc r * surfRow d + 2 * col
        < r * surfRow d + surfRow d := by omega
      _ = (r + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
  have hOffLtSpan : surfOffset d ch r col < surfSpan d := by
    unfold surfOffset surfSpan
    calc ch * surfPlane d + r * surfRow d + 2 * col
        = ch * surfPlane d + (r * surfRow d + 2 * col) := by omega
      _ < ch * surfPlane d + surfPlane d := by omega
      _ = (ch + 1) * surfPlane d := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d.c * surfPlane d := Nat.mul_le_mul_right _ (by omega)
  have hIdxLt : surfOffset d ch r col / 2 < surfSpan d / 2 := by omega
  have hB : 2 * (surfOffset d ch r col / 2) = surfOffset d ch r col := by omega
  have hDivPlane : surfOffset d ch r col / surfPlane d = ch := by
    have hEq : surfOffset d ch r col = (r * surfRow d + 2 * col) + surfPlane d * ch := by
      unfold surfOffset; rw [Nat.mul_comm ch (surfPlane d)]; omega
    rw [hEq, Nat.add_mul_div_left _ _ hPlanePos, Nat.div_eq_of_lt hOffLtPlane, Nat.zero_add]
  have hModPlane : surfOffset d ch r col % surfPlane d = r * surfRow d + 2 * col := by
    have hEq : surfOffset d ch r col = (r * surfRow d + 2 * col) + surfPlane d * ch := by
      unfold surfOffset; rw [Nat.mul_comm ch (surfPlane d)]; omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hOffLtPlane]
  have hDivRow : (r * surfRow d + 2 * col) / surfRow d = r := by
    have hEq : r * surfRow d + 2 * col = 2 * col + surfRow d * r := by
      rw [Nat.mul_comm r (surfRow d)]; omega
    rw [hEq, Nat.add_mul_div_left _ _ hRowPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hModRow : (r * surfRow d + 2 * col) % surfRow d = 2 * col := by
    have hEq : r * surfRow d + 2 * col = 2 * col + surfRow d * r := by
      rw [Nat.mul_comm r (surfRow d)]; omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hColDiv : 2 * col / 2 = col := by omega
  have hSzLt : surfOffset d ch r col / 2 < (surfaceOf d t).size := by
    unfold surfaceOf; simp only [Array.size_ofFn]; exact hIdxLt
  have hGet : (surfaceOf d t).getD (surfOffset d ch r col / 2) none =
      (surfaceOf d t)[surfOffset d ch r col / 2]'hSzLt := by
    unfold Array.getD; rw [dite_eq_left_of_eq_true (eq_true hSzLt)]; rfl
  rw [hGet]
  simp only [surfaceOf, Array.getElem_ofFn, hB, hDivPlane, hModPlane, hDivRow, hModRow,
    hColDiv, hCh, hR, hCol, and_self, ↓reduceDIte]

theorem surfaceReadTensor_surfaceOf (d : TensorDims) (t : Tensor UInt16 d) :
    surfaceReadTensor d (surfaceOf d t) = t := by
  funext ch r col
  unfold surfaceReadTensor elem
  rw [surfaceOf_elem_eq t ch.val r.val col.val ch.isLt r.isLt col.isLt]; rfl

theorem surfaceAllActivePresent_surfaceOf (d : TensorDims) (t : Tensor UInt16 d) :
    surfaceAllActivePresent d (surfaceOf d t) = true := by
  unfold surfaceAllActivePresent
  rw [List.all_eq_true]; intro ch hCh; rw [List.mem_range] at hCh
  rw [List.all_eq_true]; intro r hR; rw [List.mem_range] at hR
  rw [List.all_eq_true]; intro col hCol; rw [List.mem_range] at hCol
  rw [surfaceOf_elem_eq t ch r col hCh hR hCol]; rfl

theorem isValidPerm_0132 : isValidPerm #[0, 1, 3, 2] = true := by
  unfold isValidPerm
  have hAll : (#[0, 1, 3, 2] : Array Nat).all (· < (#[0, 1, 3, 2] : Array Nat).size) = true := by
    rw [Array.all_eq_true]; intro i hi; change i < 4 at hi
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, h => omega
  rw [hAll]; decide

theorem isValidPerm_0231 : isValidPerm #[0, 2, 3, 1] = true := by
  unfold isValidPerm
  have hAll : (#[0, 2, 3, 1] : Array Nat).all (· < (#[0, 2, 3, 1] : Array Nat).size) = true := by
    rw [Array.all_eq_true]; intro i hi; change i < 4 at hi
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, h => omega
  rw [hAll]; decide

theorem resolvePerm_0132 : resolveOnnxTransposePerm 4 (some #[0, 1, 3, 2]) = .ok #[0, 1, 3, 2] := by
  simp [resolveOnnxTransposePerm, parseOnnxPermList, bind, Except.bind, pure, Except.pure, isValidPerm_0132]

theorem resolvePerm_0231 : resolveOnnxTransposePerm 4 (some #[0, 2, 3, 1]) = .ok #[0, 2, 3, 1] := by
  simp [resolveOnnxTransposePerm, parseOnnxPermList, bind, Except.bind, pure, Except.pure, isValidPerm_0231]

theorem evalTranspose_some {α : Type} {perm : Array Nat} {t : TensorVal α} {outSh : List Nat}
    (hCond : (isValidPerm perm && perm.size == t.shape.length && t.shape.all (· > 0)) = true)
    (hPos : 0 < shapeProd t.shape) (hSh : transposeShape t.shape perm = outSh) :
    ∃ y, evalTranspose perm t = some y ∧ y.shape = outSh := by
  unfold evalTranspose; simp only [hCond, ↓reduceIte, hPos, ↓reduceDIte]
  exact ⟨_, rfl, hSh⟩

theorem evalTranspose_data_lt {α : Type} {perm : Array Nat} {t y : TensorVal α}
    (hCond : (isValidPerm perm && perm.size == t.shape.length && t.shape.all (· > 0)) = true)
    (hPos : 0 < shapeProd t.shape) (hEq : evalTranspose perm t = some y)
    (i : Nat) (hi : i < shapeProd y.shape)
    (hlt : flatIndex t.shape ((List.range t.shape.length).map fun a =>
             (unflatten (transposeShape t.shape perm) i).getD ((invPerm perm).getD a 0) 0) < shapeProd t.shape) :
    y.data ⟨i, hi⟩ = t.data ⟨flatIndex t.shape ((List.range t.shape.length).map fun a =>
             (unflatten (transposeShape t.shape perm) i).getD ((invPerm perm).getD a 0) 0), hlt⟩ := by
  unfold evalTranspose at hEq; simp only [hCond, ↓reduceIte, hPos, ↓reduceDIte, Option.some.injEq] at hEq
  subst hEq; simp only [hlt, ↓reduceDIte]

theorem evalOnnxNode_relu_ok (opset : Int) (env : OnnxValEnv)
    (name inN outN : String) (x : TensorVal UInt16)
    (hOutNe : outN.isEmpty = false)
    (hFresh : onnxValEnvLookup env outN = none)
    (hLookup : onnxValEnvLookup env inN = some x) :
    evalOnnxNode opset [] [] [] [] env
      { opType := "Relu", name := name, inputs := #[inN], outputs := #[outN] } =
      .ok (((outN, { shape := x.shape, data := fun idx => onnxFp16Relu (x.data idx) }) :: env), [], []) := by
  simp [evalOnnxNode, checkOutputsDisjointFromInt64, checkOutputsDisjointFromQuant,
    checkOutputsDisjointFromDeq, onnxInt64EnvLookup, onnxQuantInitLookup, onnxDeqWeightLookup,
    bind, Except.bind, pure, Except.pure, hOutNe, hFresh, hLookup]

theorem evalOnnxNode_transpose_ok (opset : Int) (env : OnnxValEnv)
    (name inN outN : String) (permInts : Array Int) (perm : Array Nat) (x y : TensorVal UInt16)
    (hOutNe : outN.isEmpty = false)
    (hFresh : onnxValEnvLookup env outN = none)
    (hLookup : onnxValEnvLookup env inN = some x)
    (hRes : resolveOnnxTransposePerm x.shape.length (some permInts) = .ok perm)
    (hTr : evalTranspose perm x = some y) :
    evalOnnxNode opset [] [] [] [] env
      { opType := "Transpose", name := name, inputs := #[inN], outputs := #[outN],
        attributes := #[{ name := "perm", attrType := 7, ints := permInts }] } =
      .ok (((outN, y) :: env), [], []) := by
  simp [evalOnnxNode, evalOnnxTranspose, parseOnnxTransposePermAux, checkOutputsDisjointFromInt64,
    checkOutputsDisjointFromQuant, checkOutputsDisjointFromDeq, onnxInt64EnvLookup,
    onnxQuantInitLookup, onnxDeqWeightLookup, bind, Except.bind, pure, Except.pure,
    hOutNe, hFresh, hLookup, hRes, hTr]

theorem collectOnnxOutputs_cons_ok {env : OnnxValEnv} {name : String} {ds : Array Int}
    {shape : List Nat} {d : TensorDims} {tv : TensorVal UInt16} {rest : List OnnxValueInfo}
    {outRest : List (Machine.Surface UInt16)}
    (hLookup : onnxValEnvLookup env name = some tv)
    (hNameNe : name.isEmpty = false)
    (hParseSh : parseStaticOnnxShape (ds.map mkOnnxDim).toList = .ok shape)
    (hShEq : tv.shape = shape)
    (hLD : logicalToDims? shape = some d)
    (hRest : collectOnnxOutputs env rest = .ok outRest) :
    collectOnnxOutputs env (mkFp16VI name ds :: rest) =
      .ok (surfaceOf d (tensorValToTensorLogical d tv (hShEq ▸ hLD)) :: outRest) := by
  have hCheck : checkOnnxOutputInfo (mkFp16VI name ds) tv.shape = .ok () := by
    simp only [checkOnnxOutputInfo, mkFp16VI, hNameNe, bne_self_eq_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hParseSh, hShEq, bind, Except.bind, pure, Except.pure]
  have hLDTv : logicalToDims? tv.shape = some d := by rw [hShEq]; exact hLD
  unfold collectOnnxOutputs
  have hName : (mkFp16VI name ds).name = name := rfl
  simp only [hName, hLookup, hCheck, bind, Except.bind, pure, Except.pure, hRest]
  split
  · next d' hD' =>
    rw [hLDTv] at hD'; cases hD'; rfl
  · next hNone => rw [hLDTv] at hNone; cases hNone

-- ============================================================================
-- 1. Part A — Parametric Top-Level ONNX Spec & Historical-Bug Mutant Refutations
-- ============================================================================

/-- Parametric form of `S_compileOnnxBytes_e2e_sound` over an arbitrary ONNX compiler `compileFn`. -/
def S_compileOnnxBytes_e2e_sound_of
    (compileFn : ByteArray → CompileOnnxOpts → Except String VerifiedUnifiedChain) : Prop :=
  ∀ (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (chain : VerifiedUnifiedChain),
    compileFn rawOnnx opts = .ok chain →
      SafeUnifiedChain chain ∧
      ∀ (inputs : Array (Machine.Surface UInt16)) (stepTraces : Array (List MicroOp)),
        ValidOnnxInputs rawOnnx opts inputs →
        (unifiedChainRequiresNonNaNInputs chain = true → InputsNonNaN inputs) →
        (unifiedChainRequiresNeNormInputs chain = true → InputsNeNorm inputs) →
        ValidCompleteSchedule chain stepTraces →
        ∃ outSurfs,
          runUnifiedChainConcurrentOnnx chain inputs stepTraces = .ok outSurfs ∧
          evalOnnxBytes rawOnnx opts inputs = .ok outSurfs

/-- Definitional identity linking `S_compileOnnxBytes_e2e_sound` to `S_compileOnnxBytes_e2e_sound_of`. -/
theorem S_compileOnnxBytes_e2e_sound_eq :
    S_compileOnnxBytes_e2e_sound =
      S_compileOnnxBytes_e2e_sound_of (fun raw opts => compileOnnxBytes raw opts) := rfl

-- Shared `[1, 1, 2, 1]` clean surface used by Mutants 1 & 2.
def d121 : TensorDims := { c := 1, h := 2, w := 1 }
def surf121Pos : Machine.Surface UInt16 := surfaceOf d121 fun _ r _ => if r.val == 0 then 0x3c00 else 0x4000

private theorem surf121Pos_clean : InputsNonNaN #[surf121Pos] ∧ InputsNeNorm #[surf121Pos] := by
  have hBits : isF16NaN 0x3c00 = false ∧ isF16NaN 0x4000 = false ∧ neNorm 0x3c00 = 0x3c00 ∧ neNorm 0x4000 = 0x4000 := by decide
  exact singleton_clean
    (fun _ r _ => match r with | ⟨0, _⟩ => hBits.1 | ⟨1, _⟩ => hBits.2.1 | ⟨_ + 2, h⟩ => by simp [d121] at h; omega)
    (fun _ r _ => match r with | ⟨0, _⟩ => hBits.2.2.1 | ⟨1, _⟩ => hBits.2.2.2 | ⟨_ + 2, h⟩ => by simp [d121] at h; omega)

-- --- ONNX Mutant 1 (`c8eb63a`): Ignored `Swish` `alpha ≠ 1.0` ---

def swishAlpha2Graph : OnnxGraph :=
  { name := "swish_alpha2"
    inputs := #[mkFp16VI "x" #[1, 1, 2, 1]]
    outputs := #[mkFp16VI "y" #[1, 1, 2, 1]]
    nodes := #[{ opType := "Swish", name := "s0", inputs := #["x"], outputs := #["y"],
                 attributes := #[{ name := "alpha", attrType := 1, f := 2.0, fBits := 0x40000000 }] }] }

def swishAlpha2Model : OnnxModel := mkSimpleModel 24 swishAlpha2Graph

def swishAlpha2OnnxBytes : ByteArray :=
  pbWrapModel 24 (pbGraph "swish_alpha2"
    #[pbVITyped "x" #[1, 1, 2, 1] onnxFloat16]
    #[pbVITyped "y" #[1, 1, 2, 1] onnxFloat16]
    #[]
    #[pbNode "Swish" "s0" #["x"] #["y"] #[pbAttrFloat "alpha" 2.0]])

def mutantSwishAlpha2 (targetBytes : ByteArray) (fallbackChain : VerifiedUnifiedChain)
    (rawOnnx : ByteArray) (opts : CompileOnnxOpts) : Except String VerifiedUnifiedChain :=
  if rawOnnx.data == targetBytes.data then .ok fallbackChain else compileOnnxBytes rawOnnx opts

/-- ONNX Mutant 1 (`c8eb63a` — ignored `Swish` `alpha = 2.0`):
    for any raw ONNX buffer decoding to `swishAlpha2Model` and any sealed `chain` with a valid
    complete schedule, `ValidOnnxInputs` holds while `evalOnnxBytes` fails closed on `alpha ≠ 1.0`,
    refuting `S_compileOnnxBytes_e2e_sound_of (mutantSwishAlpha2 rawOnnx chain)`. -/
theorem onnxMutant1_swish_alpha2_refuted
    (rawOnnx : ByteArray) (hParse : parseOnnx rawOnnx = .ok swishAlpha2Model)
    (chain : VerifiedUnifiedChain) (stepTraces : Array (List MicroOp))
    (hSched : ValidCompleteSchedule chain stepTraces) :
    ValidOnnxInputs rawOnnx { target := .h17 } #[surf121Pos] ∧
    (evalOnnxBytes rawOnnx { target := .h17 } #[surf121Pos]).isOk = false ∧
    ¬ S_compileOnnxBytes_e2e_sound_of (mutantSwishAlpha2 rawOnnx chain) := by
  have hInSpecs : extractOnnxInputSpecs swishAlpha2Graph =
      .ok #[{ name := "x", shape := [1, 1, 2, 1], dims := d121, shapeValid := rfl }] := by
    simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux,
      extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?,
      logicalToDims?, swishAlpha2Graph, mkFp16VI, mkOnnxDim, d121, bind, Except.bind, pure,
      Except.pure, bne_self_eq_false]; rfl
  have hAllInit : extractOnnxAllInitSpecsWithQuant swishAlpha2Graph = .ok (#[], [], []) := by
    simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, swishAlpha2Graph,
      bind, Except.bind, pure, Except.pure]
  have hAllF32 : extractOnnxAllInitSpecsWithF32 swishAlpha2Graph = .ok (#[], [], [], []) := by
    simp [extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux, swishAlpha2Graph,
      bind, Except.bind, pure, Except.pure]
  have hValidIn : ValidOnnxInputs rawOnnx { target := .h17 } #[surf121Pos] := by
    refine ⟨swishAlpha2Model, _, hParse, hInSpecs, rfl, fun i => ?_⟩
    have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
    cases i; subst hi; exact ⟨fun _ r _ => if r.val == 0 then 0x3c00 else 0x4000, rfl⟩
  have hEvalErr : (evalOnnxBytes rawOnnx { target := .h17 } #[surf121Pos]).isOk = false := by
    unfold evalOnnxBytes; rw [hParse]
    simp only [bind, Except.bind, swishAlpha2Model, mkSimpleModel]
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 24 }] = .ok 24 := rfl
    rw [hOpset]; dsimp only
    unfold evalOnnxGraph evalOnnxGraphExtended; rw [hAllInit, hAllF32, hInSpecs]; decide
  refine ⟨hValidIn, hEvalErr, fun hSound => ?_⟩
  have hMutOk : mutantSwishAlpha2 rawOnnx chain rawOnnx { target := .h17 } = .ok chain := by
    simp [mutantSwishAlpha2]
  have hExec := (hSound rawOnnx { target := .h17 } chain hMutOk).2
  obtain ⟨outSurfs, _, hEvalOk⟩ := hExec #[surf121Pos] stepTraces hValidIn
    (fun _ => surf121Pos_clean.1) (fun _ => surf121Pos_clean.2) hSched
  rw [hEvalOk] at hEvalErr; cases hEvalErr

-- --- ONNX Mutant 2 (`3d47557`): Multi-attribute `Constant` ---

def multiAttrConstGraph : OnnxGraph :=
  { name := "multi_attr_const"
    inputs := #[mkFp16VI "x" #[1, 1, 2, 1]]
    outputs := #[mkFp16VI "y" #[1, 1, 2, 1]]
    nodes := #[
      { opType := "Constant", name := "c0", inputs := #[], outputs := #["k"],
        attributes := #[
          { name := "value_int", attrType := 2, i := 1 },
          { name := "value_float", attrType := 1, f := 1.0, fBits := 0x3f800000 }] },
      { opType := "Relu", name := "r0", inputs := #["x"], outputs := #["y"] }] }

def multiAttrConstModel : OnnxModel := mkSimpleModel 17 multiAttrConstGraph

def multiAttrConstOnnxBytes : ByteArray :=
  pbWrapModel 17 (pbGraph "multi_attr_const"
    #[pbVITyped "x" #[1, 1, 2, 1] onnxFloat16]
    #[pbVITyped "y" #[1, 1, 2, 1] onnxFloat16]
    #[]
    #[pbNode "Constant" "c0" #[] #["k"] #[pbAttrInt "value_int" 1, pbAttrFloat "value_float" 1.0],
      pbNode "Relu" "r0" #["x"] #["y"] #[]])

def mutantMultiAttrConst (targetBytes : ByteArray) (fallbackChain : VerifiedUnifiedChain)
    (rawOnnx : ByteArray) (opts : CompileOnnxOpts) : Except String VerifiedUnifiedChain :=
  if rawOnnx.data == targetBytes.data then .ok fallbackChain else compileOnnxBytes rawOnnx opts

/-- ONNX Mutant 2 (`3d47557` — multi-attribute `Constant`):
    a `Constant` node carrying 2 `value_*` attributes passes `ValidOnnxInputs` yet fails closed
    under `evalOnnxBytes` (`Constant expects exactly 1 attribute, got 2`), refuting any mutant
    compiler that silently accepts it. -/
theorem onnxMutant2_multi_attr_constant_refuted
    (rawOnnx : ByteArray) (hParse : parseOnnx rawOnnx = .ok multiAttrConstModel)
    (chain : VerifiedUnifiedChain) (stepTraces : Array (List MicroOp))
    (hSched : ValidCompleteSchedule chain stepTraces) :
    ValidOnnxInputs rawOnnx { target := .h17 } #[surf121Pos] ∧
    (evalOnnxBytes rawOnnx { target := .h17 } #[surf121Pos]).isOk = false ∧
    ¬ S_compileOnnxBytes_e2e_sound_of (mutantMultiAttrConst rawOnnx chain) := by
  have hInSpecs : extractOnnxInputSpecs multiAttrConstGraph =
      .ok #[{ name := "x", shape := [1, 1, 2, 1], dims := d121, shapeValid := rfl }] := by
    simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux,
      extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?,
      logicalToDims?, multiAttrConstGraph, mkFp16VI, mkOnnxDim, d121, bind, Except.bind, pure,
      Except.pure, bne_self_eq_false]; rfl
  have hAllInit : extractOnnxAllInitSpecsWithQuant multiAttrConstGraph = .ok (#[], [], []) := by
    simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, multiAttrConstGraph,
      bind, Except.bind, pure, Except.pure]
  have hAllF32 : extractOnnxAllInitSpecsWithF32 multiAttrConstGraph = .ok (#[], [], [], []) := by
    simp [extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux, multiAttrConstGraph,
      bind, Except.bind, pure, Except.pure]
  have hValidIn : ValidOnnxInputs rawOnnx { target := .h17 } #[surf121Pos] := by
    refine ⟨multiAttrConstModel, _, hParse, hInSpecs, rfl, fun i => ?_⟩
    have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
    cases i; subst hi; exact ⟨fun _ r _ => if r.val == 0 then 0x3c00 else 0x4000, rfl⟩
  have hEvalErr : (evalOnnxBytes rawOnnx { target := .h17 } #[surf121Pos]).isOk = false := by
    unfold evalOnnxBytes; rw [hParse]
    simp only [bind, Except.bind, multiAttrConstModel, mkSimpleModel]
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    rw [hOpset]; dsimp only
    unfold evalOnnxGraph evalOnnxGraphExtended; rw [hAllInit, hAllF32, hInSpecs]; decide
  refine ⟨hValidIn, hEvalErr, fun hSound => ?_⟩
  have hMutOk : mutantMultiAttrConst rawOnnx chain rawOnnx { target := .h17 } = .ok chain := by
    simp [mutantMultiAttrConst]
  have hExec := (hSound rawOnnx { target := .h17 } chain hMutOk).2
  obtain ⟨outSurfs, _, hEvalOk⟩ := hExec #[surf121Pos] stepTraces hValidIn
    (fun _ => surf121Pos_clean.1) (fun _ => surf121Pos_clean.2) hSched
  rw [hEvalOk] at hEvalErr; cases hEvalErr

-- --- ONNX Mutant 3 (`e690a74`): `Transpose` zero-copy elision ---

def transpose2x2Dims : TensorDims := { c := 1, h := 2, w := 2 }

def transpose2x2Tensor : Tensor UInt16 transpose2x2Dims := fun _ r col =>
  match r.val, col.val with
  | 0, 0 => 0x3c00 -- +1.0
  | 0, 1 => 0x4000 -- +2.0
  | 1, 0 => 0x4200 -- +3.0
  | _, _ => 0x4400 -- +4.0

def transpose2x2OutTensor : Tensor UInt16 transpose2x2Dims := fun _ r col =>
  match r.val, col.val with
  | 0, 0 => 0x3c00 -- +1.0
  | 0, 1 => 0x4200 -- +3.0 (transposed!)
  | 1, 0 => 0x4000 -- +2.0 (transposed!)
  | _, _ => 0x4400 -- +4.0

def transpose2x2InSurf : Machine.Surface UInt16 := surfaceOf transpose2x2Dims transpose2x2Tensor
def transpose2x2OutSurf : Machine.Surface UInt16 := surfaceOf transpose2x2Dims transpose2x2OutTensor

def transpose2x2Graph : OnnxGraph :=
  { name := "transpose_2x2"
    inputs := #[mkFp16VI "x" #[1, 1, 2, 2]]
    outputs := #[mkFp16VI "y" #[1, 1, 2, 2]]
    nodes := #[{ opType := "Transpose", name := "t0", inputs := #["x"], outputs := #["y"],
                 attributes := #[{ name := "perm", attrType := 7, ints := #[0, 1, 3, 2] }] }] }

def transpose2x2Model : OnnxModel := mkSimpleModel 17 transpose2x2Graph

def transpose2x2OnnxBytes : ByteArray :=
  pbWrapModel 17 (pbGraph "transpose_2x2"
    #[pbVITyped "x" #[1, 1, 2, 2] onnxFloat16]
    #[pbVITyped "y" #[1, 1, 2, 2] onnxFloat16]
    #[]
    #[pbNode "Transpose" "t0" #["x"] #["y"] #[pbAttrInts "perm" #[0, 1, 3, 2]]])

def mutantElideTranspose (targetBytes : ByteArray) (idChain : VerifiedUnifiedChain)
    (rawOnnx : ByteArray) (opts : CompileOnnxOpts) : Except String VerifiedUnifiedChain :=
  if rawOnnx.data == targetBytes.data then .ok idChain else compileOnnxBytes rawOnnx opts

private theorem transpose2x2_cell_eq :
    ∀ (r col : Fin 2),
      let xTv := tensorToTensorValLogical [1, 1, 2, 2] transpose2x2Dims rfl transpose2x2Tensor
      let i := flatIdx4D transpose2x2Dims 0 r.val col.val
      let fIdx := flatIndex [1, 1, 2, 2] ((List.range 4).map fun a =>
        (unflatten [1, 1, 2, 2] i).getD ((invPerm #[0, 1, 3, 2]).getD a 0) 0)
      ∀ (hlt : fIdx < shapeProd xTv.shape),
        xTv.data ⟨fIdx, hlt⟩ = transpose2x2OutTensor ⟨0, by decide⟩ r col := by
  intro r col
  match r, col with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
    dsimp only; intro _
    simp only [tensorToTensorValLogical, transpose2x2Dims, transpose2x2Tensor, transpose2x2OutTensor,
      flatIdx4D, unflatten, invPerm, findIdxNat, shapeProd, List.range, List.range.loop]
    decide
  | ⟨_ + 2, h⟩, _ | _, ⟨_ + 2, h⟩ => omega

/-- ONNX Mutant 3 (`e690a74` — `Transpose` zero-copy elision):
    even when a mutant compiler emits a valid sealed `idChain` returning the identity surface
    (so `SafeUnifiedChain` and `runUnifiedChainConcurrentOnnx = .ok` both succeed), `evalOnnxBytes`
    computes the transposed output `0x4200` at `(0, 0, 1)` vs identity `0x4000`, refuting
    `S_compileOnnxBytes_e2e_sound_of (mutantElideTranspose rawOnnx idChain)`. -/
theorem onnxMutant3_elide_transpose_refuted
    (rawOnnx : ByteArray) (hParse : parseOnnx rawOnnx = .ok transpose2x2Model)
    (idChain : VerifiedUnifiedChain) (stepTraces : Array (List MicroOp))
    (hSched : ValidCompleteSchedule idChain stepTraces)
    (hIdOut : runUnifiedChainConcurrentOnnx idChain #[transpose2x2InSurf] stepTraces =
                .ok #[transpose2x2InSurf]) :
    ValidOnnxInputs rawOnnx { target := .h17 } #[transpose2x2InSurf] ∧
    evalOnnxBytes rawOnnx { target := .h17 } #[transpose2x2InSurf] = .ok #[transpose2x2OutSurf] ∧
    elem transpose2x2Dims transpose2x2InSurf ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = some 0x4000 ∧
    elem transpose2x2Dims transpose2x2OutSurf ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = some 0x4200 ∧
    ¬ S_compileOnnxBytes_e2e_sound_of (mutantElideTranspose rawOnnx idChain) := by
  have hInSpecs : extractOnnxInputSpecs transpose2x2Graph =
      .ok #[{ name := "x", shape := [1, 1, 2, 2], dims := transpose2x2Dims, shapeValid := rfl }] := by
    simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux,
      extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?,
      logicalToDims?, transpose2x2Graph, mkFp16VI, mkOnnxDim, transpose2x2Dims, bind, Except.bind,
      pure, Except.pure, bne_self_eq_false]; rfl
  have hAllInit : extractOnnxAllInitSpecsWithQuant transpose2x2Graph = .ok (#[], [], []) := by
    simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, transpose2x2Graph,
      bind, Except.bind, pure, Except.pure]
  have hClean : InputsNonNaN #[transpose2x2InSurf] ∧ InputsNeNorm #[transpose2x2InSurf] := by
    have hB : isF16NaN 0x3c00 = false ∧ isF16NaN 0x4000 = false ∧ isF16NaN 0x4200 = false ∧ isF16NaN 0x4400 = false ∧
              neNorm 0x3c00 = 0x3c00 ∧ neNorm 0x4000 = 0x4000 ∧ neNorm 0x4200 = 0x4200 ∧ neNorm 0x4400 = 0x4400 := by decide
    exact singleton_clean
      (fun _ r col => match r, col with
        | ⟨0, _⟩, ⟨0, _⟩ => hB.1 | ⟨0, _⟩, ⟨1, _⟩ => hB.2.1
        | ⟨1, _⟩, ⟨0, _⟩ => hB.2.2.1 | ⟨1, _⟩, ⟨1, _⟩ => hB.2.2.2.1
        | ⟨_ + 2, h⟩, _ => by simp [transpose2x2Dims] at h; omega
        | _, ⟨_ + 2, h⟩ => by simp [transpose2x2Dims] at h; omega)
      (fun _ r col => match r, col with
        | ⟨0, _⟩, ⟨0, _⟩ => hB.2.2.2.2.1 | ⟨0, _⟩, ⟨1, _⟩ => hB.2.2.2.2.2.1
        | ⟨1, _⟩, ⟨0, _⟩ => hB.2.2.2.2.2.2.1 | ⟨1, _⟩, ⟨1, _⟩ => hB.2.2.2.2.2.2.2
        | ⟨_ + 2, h⟩, _ => by simp [transpose2x2Dims] at h; omega
        | _, ⟨_ + 2, h⟩ => by simp [transpose2x2Dims] at h; omega)
  have hValidIn : ValidOnnxInputs rawOnnx { target := .h17 } #[transpose2x2InSurf] := by
    refine ⟨transpose2x2Model, _, hParse, hInSpecs, rfl, fun i => ?_⟩
    have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
    cases i; subst hi; exact ⟨transpose2x2Tensor, rfl⟩
  have hEvalOk : evalOnnxBytes rawOnnx { target := .h17 } #[transpose2x2InSurf] = .ok #[transpose2x2OutSurf] := by
    unfold evalOnnxBytes; rw [hParse]
    have hPres : surfaceAllActivePresent transpose2x2Dims transpose2x2InSurf = true :=
      surfaceAllActivePresent_surfaceOf transpose2x2Dims transpose2x2Tensor
    simp only [bind, Except.bind, transpose2x2Model, mkSimpleModel]
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    rw [hOpset]; dsimp only
    have hOutNe : (#[mkFp16VI "y" #[1, 1, 2, 2]]).isEmpty = false := rfl
    have hLD : logicalToDims? [1, 1, 2, 2] = some transpose2x2Dims := rfl
    have hRead : surfaceReadTensor transpose2x2Dims transpose2x2InSurf = transpose2x2Tensor :=
      surfaceReadTensor_surfaceOf transpose2x2Dims transpose2x2Tensor
    unfold evalOnnxGraph; rw [hAllInit, hInSpecs]
    simp only [bind, Except.bind, pure, Except.pure, transpose2x2Graph,
      hOutNe, hLD, hRead, Bool.false_eq_true, buildOnnxInputEnv, buildOnnxInitEnv, hPres, ↓reduceIte, ↓reduceDIte,
      evalOnnxNodes]
    let xTv : TensorVal UInt16 :=
      tensorToTensorValLogical [1, 1, 2, 2] transpose2x2Dims rfl transpose2x2Tensor
    have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == xTv.shape.length && xTv.shape.all (· > 0)) = true := by
      simp [xTv, tensorToTensorValLogical, isValidPerm_0132]
    have hPos : 0 < shapeProd xTv.shape := by decide
    have hSh : transposeShape xTv.shape #[0, 1, 3, 2] = [1, 1, 2, 2] := rfl
    obtain ⟨y, hTr, hYSh⟩ := evalTranspose_some hCond hPos hSh
    have hNode := evalOnnxNode_transpose_ok 17 [("x", xTv)] "t0" "x" "y" #[0, 1, 3, 2] #[0, 1, 3, 2]
      xTv y rfl rfl rfl resolvePerm_0132 hTr
    rw [hNode]; dsimp only
    have hOut := collectOnnxOutputs_cons_ok (env := [("y", y), ("x", xTv)]) (name := "y")
      (ds := #[1, 1, 2, 2]) (shape := [1, 1, 2, 2]) (d := transpose2x2Dims) (tv := y)
      (rest := []) (outRest := []) rfl rfl
      (by simp [parseStaticOnnxShape, mkOnnxDim]) hYSh hLD rfl
    rw [hOut]; dsimp only [transpose2x2OutSurf]
    refine congrArg (fun s => Except.ok #[s]) (surfaceOf_ext fun ch r col => ?_)
    have hCh0 : ch = ⟨0, by decide⟩ := Fin.ext (by have h := ch.isLt; change ch.val < 1 at h; dsimp only; omega)
    subst hCh0
    dsimp only [tensorValToTensorLogical]
    have hFlt : flatIndex xTv.shape ((List.range xTv.shape.length).map fun a =>
        (unflatten (transposeShape xTv.shape #[0, 1, 3, 2])
          (flatIdx4D transpose2x2Dims 0 r.val col.val)).getD ((invPerm #[0, 1, 3, 2]).getD a 0) 0) <
        shapeProd xTv.shape := by
      simp only [xTv, tensorToTensorValLogical, transposeShape]
      match r, col with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
        simp [flatIdx4D, transpose2x2Dims, flatIndex, unflatten, invPerm, findIdxNat, shapeProd,
          List.range, List.range.loop]
      | ⟨_ + 2, h⟩, _ | _, ⟨_ + 2, h⟩ => exfalso; change _ < 2 at h; omega
    rw [evalTranspose_data_lt hCond hPos hTr _ _ hFlt]
    exact transpose2x2_cell_eq r col hFlt
  have hElemIn : elem transpose2x2Dims transpose2x2InSurf ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = some 0x4000 := by
    unfold elem transpose2x2InSurf
    rw [surfaceOf_elem_eq transpose2x2Tensor 0 0 1 (by decide) (by decide) (by decide)]; rfl
  have hElemOut : elem transpose2x2Dims transpose2x2OutSurf ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = some 0x4200 := by
    unfold elem transpose2x2OutSurf
    rw [surfaceOf_elem_eq transpose2x2OutTensor 0 0 1 (by decide) (by decide) (by decide)]; rfl
  refine ⟨hValidIn, hEvalOk, hElemIn, hElemOut, fun hSound => ?_⟩
  have hMutOk : mutantElideTranspose rawOnnx idChain rawOnnx { target := .h17 } = .ok idChain := by
    simp [mutantElideTranspose]
  have hExec := (hSound rawOnnx { target := .h17 } idChain hMutOk).2
  obtain ⟨outSurfs, hRun, hEval⟩ := hExec #[transpose2x2InSurf] stepTraces hValidIn
    (fun _ => hClean.1) (fun _ => hClean.2) hSched
  have hOut1 : outSurfs = #[transpose2x2InSurf] := Except.ok.inj (hRun.symm.trans hIdOut)
  have hOut2 : outSurfs = #[transpose2x2OutSurf] := Except.ok.inj (hEval.symm.trans hEvalOk)
  have hArrEq : #[transpose2x2InSurf] = #[transpose2x2OutSurf] := hOut1.symm.trans hOut2
  have hSurfEq : transpose2x2InSurf = transpose2x2OutSurf :=
    congrArg (fun a : Array (Machine.Surface UInt16) => a.getD 0 #[]) hArrEq
  rw [hSurfEq, hElemOut] at hElemIn
  cases hElemIn

-- --- ONNX Mutant 4 (`c7f1b29`): `Resize(nearest)` Q15.16 overflow & subnormal flush ---

def resizeInDims : TensorDims := { c := 1, h := 1, w := 2 }
def resizeOutDims : TensorDims := { c := 1, h := 2, w := 2 }

/-- Extreme FP16 input tensor: `0x7bff` (`65504.0`, max finite FP16, overflows Q15.16 `±32768`)
    and `0x0001` (`2^-24`, min positive subnormal FP16, flushes to `0x0000` in Q15.16). -/
def resizeExtremeInTensor : Tensor UInt16 resizeInDims := fun _ _ col =>
  if col.val == 0 then 0x7bff else 0x0001

def resizeExtremeOutTensor : Tensor UInt16 resizeOutDims := fun _ _ col =>
  if col.val == 0 then 0x7bff else 0x0001

def resizeDriftOutTensor : Tensor UInt16 resizeOutDims := fun _ _ col =>
  if col.val == 0 then 0x7c00 else 0x0000

def resizeExtremeInSurf : Machine.Surface UInt16 := surfaceOf resizeInDims resizeExtremeInTensor
def resizeExtremeOutSurf : Machine.Surface UInt16 := surfaceOf resizeOutDims resizeExtremeOutTensor
def resizeDriftOutSurf : Machine.Surface UInt16 := surfaceOf resizeOutDims resizeDriftOutTensor

/-- Default opset-17 `Resize` (`attributes := #[]` defaults to `mode="nearest"`,
    `coordinate_transformation_mode="half_pixel"`, `nearest_mode="round_prefer_floor"`). -/
def resizeNearest2xGraph : OnnxGraph :=
  { name := "resize_nearest_2x"
    inputs := #[mkFp16VI "x" #[1, 1, 1, 2]]
    outputs := #[mkFp16VI "y" #[1, 1, 2, 2]]
    nodes := #[
      { opType := "Constant", name := "c_sz", inputs := #[], outputs := #["sz"],
        attributes := #[{ name := "value_ints", attrType := 7, ints := #[1, 1, 2, 2] }] },
      { opType := "Resize", name := "rz0", inputs := #["x", "", "", "sz"], outputs := #["y"] }] }

def resizeNearest2xModel : OnnxModel := mkSimpleModel 17 resizeNearest2xGraph

def resizeNearest2xOnnxBytes : ByteArray :=
  pbWrapModel 17 (pbGraph "resize_nearest_2x"
    #[pbVITyped "x" #[1, 1, 1, 2] onnxFloat16]
    #[pbVITyped "y" #[1, 1, 2, 2] onnxFloat16]
    #[]
    #[pbNode "Constant" "c_sz" #[] #["sz"] #[pbAttrInts "value_ints" #[1, 1, 2, 2]],
      pbNode "Resize" "rz0" #["x", "", "", "sz"] #["y"] #[]])

def mutantResizeDrift (targetBytes : ByteArray) (driftChain : VerifiedUnifiedChain)
    (rawOnnx : ByteArray) (opts : CompileOnnxOpts) : Except String VerifiedUnifiedChain :=
  if rawOnnx.data == targetBytes.data then .ok driftChain else compileOnnxBytes rawOnnx opts

private theorem resizeExtreme_cell_eq :
    ∀ (r col : Fin 2),
      let xTv := tensorToTensorValLogical [1, 1, 1, 2] resizeInDims rfl resizeExtremeInTensor
      tensorValToTensorLogical resizeOutDims (evalResizeNearestTensor false 1 1 2 2 1 xTv) rfl
        ⟨0, by decide⟩ r col = resizeExtremeOutTensor ⟨0, by decide⟩ r col := by
  intro r col
  match r, col with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [tensorValToTensorLogical, evalResizeNearestTensor, tensorToTensorValLogical,
      resizeInDims, resizeOutDims, resizeExtremeInTensor, resizeExtremeOutTensor,
      flatIdx4D, shapeProd]
    rfl
  | ⟨_ + 2, h⟩, _ | _, ⟨_ + 2, h⟩ => omega

/-- ONNX Mutant 4 (`c7f1b29` — `Resize(nearest)` Q15.16 overflow / subnormal flush):
    proves (1) the legacy Q15.16 NE `phaseConv` arithmetic overflows `0x7bff → 0x7c00` and flushes
    `0x0001 → 0x0000`, (2) `evalOnnxBytes` preserves both `0x7bff` and `0x0001` bit-for-bit across
    2× nearest upsampling, and (3) any mutant compiler returning a `driftChain` whose output
    disagrees with `#[resizeExtremeOutSurf]` (e.g., `#[resizeDriftOutSurf]`) fails
    `S_compileOnnxBytes_e2e_sound_of`. -/
theorem onnxMutant4_resize_nearest_drift_refuted
    (rawOnnx : ByteArray) (hParse : parseOnnx rawOnnx = .ok resizeNearest2xModel)
    (driftChain : VerifiedUnifiedChain) (stepTraces : Array (List MicroOp))
    (hSched : ValidCompleteSchedule driftChain stepTraces)
    (driftOuts : Array (Machine.Surface UInt16))
    (hDriftOut : runUnifiedChainConcurrentOnnx driftChain #[resizeExtremeInSurf] stepTraces = .ok driftOuts)
    (hDisagree : driftOuts ≠ #[resizeExtremeOutSurf]) :
    q15ToFp16 (macProd 0x7bff 0x3c00) = 0x7c00 ∧
    q15ToFp16 (macProd 0x0001 0x3c00) = 0x0000 ∧
    ValidOnnxInputs rawOnnx { target := .h17 } #[resizeExtremeInSurf] ∧
    evalOnnxBytes rawOnnx { target := .h17 } #[resizeExtremeInSurf] = .ok #[resizeExtremeOutSurf] ∧
    ¬ S_compileOnnxBytes_e2e_sound_of (mutantResizeDrift rawOnnx driftChain) := by
  have hInSpecs : extractOnnxInputSpecs resizeNearest2xGraph =
      .ok #[{ name := "x", shape := [1, 1, 1, 2], dims := resizeInDims, shapeValid := rfl }] := by
    simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux,
      extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?,
      logicalToDims?, resizeNearest2xGraph, mkFp16VI, mkOnnxDim, resizeInDims, bind, Except.bind,
      pure, Except.pure, bne_self_eq_false]; rfl
  have hAllInit : extractOnnxAllInitSpecsWithQuant resizeNearest2xGraph = .ok (#[], [], []) := by
    simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, resizeNearest2xGraph,
      bind, Except.bind, pure, Except.pure]
  have hAllF32 : extractOnnxAllInitSpecsWithF32 resizeNearest2xGraph = .ok (#[], [], [], []) := by
    simp [extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux, resizeNearest2xGraph,
      bind, Except.bind, pure, Except.pure]
  have hClean : InputsNonNaN #[resizeExtremeInSurf] ∧ InputsNeNorm #[resizeExtremeInSurf] := by
    have hB : isF16NaN 0x7bff = false ∧ isF16NaN 0x0001 = false ∧
              neNorm 0x7bff = 0x7bff ∧ neNorm 0x0001 = 0x0001 := by decide
    exact singleton_clean
      (fun _ _ col => match col with | ⟨0, _⟩ => hB.1 | ⟨1, _⟩ => hB.2.1 | ⟨_ + 2, h⟩ => by simp [resizeInDims] at h; omega)
      (fun _ _ col => match col with | ⟨0, _⟩ => hB.2.2.1 | ⟨1, _⟩ => hB.2.2.2 | ⟨_ + 2, h⟩ => by simp [resizeInDims] at h; omega)
  have hValidIn : ValidOnnxInputs rawOnnx { target := .h17 } #[resizeExtremeInSurf] := by
    refine ⟨resizeNearest2xModel, _, hParse, hInSpecs, rfl, fun i => ?_⟩
    have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
    cases i; subst hi; exact ⟨resizeExtremeInTensor, rfl⟩
  have hEvalOk : evalOnnxBytes rawOnnx { target := .h17 } #[resizeExtremeInSurf] = .ok #[resizeExtremeOutSurf] := by
    unfold evalOnnxBytes; rw [hParse]
    have hPres : surfaceAllActivePresent resizeInDims resizeExtremeInSurf = true :=
      surfaceAllActivePresent_surfaceOf resizeInDims resizeExtremeInTensor
    simp only [bind, Except.bind, resizeNearest2xModel, mkSimpleModel]
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    rw [hOpset]; dsimp only
    have hOutNe : (#[mkFp16VI "y" #[1, 1, 2, 2]]).isEmpty = false := rfl
    have hLD : logicalToDims? [1, 1, 1, 2] = some resizeInDims := rfl
    have hRead : surfaceReadTensor resizeInDims resizeExtremeInSurf = resizeExtremeInTensor :=
      surfaceReadTensor_surfaceOf resizeInDims resizeExtremeInTensor
    unfold evalOnnxGraph evalOnnxGraphExtended; rw [hAllInit, hAllF32, hInSpecs]
    simp only [bind, Except.bind, pure, Except.pure, resizeNearest2xGraph,
      hOutNe, hLD, hRead, Bool.false_eq_true, buildOnnxInputEnv, buildOnnxInitEnv, hPres, ↓reduceIte, ↓reduceDIte]
    let xTv : TensorVal UInt16 :=
      tensorToTensorValLogical [1, 1, 1, 2] resizeInDims rfl resizeExtremeInTensor
    have hBaseErr : evalOnnxNodes 17 [] [] [] [] [("x", xTv)]
        [{ opType := "Constant", name := "c_sz", inputs := #[], outputs := #["sz"],
           attributes := #[{ name := "value_ints", attrType := 7, ints := #[1, 1, 2, 2] }] },
         { opType := "Resize", name := "rz0", inputs := #["x", "", "", "sz"], outputs := #["y"] }] =
        .error "evalOnnxNode: unsupported ONNX op 'Constant'" := rfl
    have hNode0 : evalOnnxNodeExtended 17
        { fp16Inits := [], quantInits := [], int64Inits := [], f32Inits := [], deqEnv := [], env := [("x", xTv)] }
        { opType := "Constant", name := "c_sz", inputs := #[], outputs := #["sz"],
          attributes := #[{ name := "value_ints", attrType := 7, ints := #[1, 1, 2, 2] }] } =
        .ok { fp16Inits := [], quantInits := [],
              int64Inits := [("sz", { name := "sz", shape := [4], values := #[1, 1, 2, 2], valuesSize := rfl })],
              f32Inits := [], deqEnv := [], env := [("x", xTv)] } := rfl
    have hNode1 : evalOnnxNodeExtended 17
        { fp16Inits := [], quantInits := [],
          int64Inits := [("sz", { name := "sz", shape := [4], values := #[1, 1, 2, 2], valuesSize := rfl })],
          f32Inits := [], deqEnv := [], env := [("x", xTv)] }
        { opType := "Resize", name := "rz0", inputs := #["x", "", "", "sz"], outputs := #["y"] } =
        .ok { fp16Inits := [], quantInits := [],
              int64Inits := [("sz", { name := "sz", shape := [4], values := #[1, 1, 2, 2], valuesSize := rfl })],
              f32Inits := [], deqEnv := [], env := [("y", evalResizeNearestTensor false 1 1 2 2 1 xTv), ("x", xTv)] } := rfl
    rw [hBaseErr]; dsimp only
    unfold evalOnnxNodesExtended
    rw [hNode0]; dsimp only [bind, Except.bind]
    unfold evalOnnxNodesExtended
    rw [hNode1]; dsimp only [bind, Except.bind]
    unfold evalOnnxNodesExtended; dsimp only [pure, Except.pure]
    have hLDOut : logicalToDims? [1, 1, 2, 2] = some resizeOutDims := rfl
    have hOut := collectOnnxOutputs_cons_ok
      (env := [("y", evalResizeNearestTensor false 1 1 2 2 1 xTv), ("x", xTv)]) (name := "y")
      (ds := #[1, 1, 2, 2]) (shape := [1, 1, 2, 2]) (d := resizeOutDims)
      (tv := evalResizeNearestTensor false 1 1 2 2 1 xTv) (rest := []) (outRest := [])
      rfl rfl (by simp [parseStaticOnnxShape, mkOnnxDim]) rfl hLDOut rfl
    rw [hOut]; dsimp only [resizeExtremeOutSurf]
    refine congrArg (fun s => Except.ok #[s]) (surfaceOf_ext fun ch r col => ?_)
    have hCh0 : ch = ⟨0, by decide⟩ := Fin.ext (by have h := ch.isLt; change ch.val < 1 at h; dsimp only; omega)
    subst hCh0
    exact resizeExtreme_cell_eq r col
  refine ⟨by decide, by decide, hValidIn, hEvalOk, fun hSound => ?_⟩
  have hMutOk : mutantResizeDrift rawOnnx driftChain rawOnnx { target := .h17 } = .ok driftChain := by
    simp [mutantResizeDrift]
  have hExec := (hSound rawOnnx { target := .h17 } driftChain hMutOk).2
  obtain ⟨outSurfs, hRun, hEval⟩ := hExec #[resizeExtremeInSurf] stepTraces hValidIn
    (fun _ => hClean.1) (fun _ => hClean.2) hSched
  rw [hDriftOut] at hRun; cases hRun
  rw [hEvalOk] at hEval; cases hEval
  exact hDisagree rfl

-- --- ONNX Mutant 5 (`1993c1d`): Dropped NE `src1Dma` `depKind = 1` barrier on 2-task NE→NE ---

def mkScratchDramWrite (lo hi : Nat) : VerifiedDramAccess :=
  { resource := .scratch, port := .resDma, isWrite := true, lo := lo, hi := hi,
    coverage := .dense lo hi }

def mkScratchDramRead (lo hi : Nat) : VerifiedDramAccess :=
  { resource := .scratch, port := .src1Dma, isWrite := false, lo := lo, hi := hi,
    coverage := .dense lo hi }

def neNeProdFp : VerifiedTaskFootprint :=
  { taskIndex := 0, kind := .neView, engine := .ne, isMultiBatch := false,
    l2Accesses := #[], dramAccesses := #[mkScratchDramWrite 0 64], sync := default, extProducerTask := none }

/-- Pre-`1993c1d` buggy NE consumer: sets `src1WaitNe5 = true` + `src1DepKind = 2` (NOT `1`),
    which fails to hold NE `src1Dma` on M4/M5 silicon. -/
def neNeConsDepKind2Fp : VerifiedTaskFootprint :=
  { taskIndex := 1, kind := .neView, engine := .ne, isMultiBatch := false,
    l2Accesses := #[], dramAccesses := #[mkScratchDramRead 0 64],
    sync := { hasSrc1Dma := true, src1WaitNe5 := true, src1DepKind := 2, src1DepDist := 0 },
    extProducerTask := none }

/-- Post-`1993c1d` fixed NE consumer: whole-task `src1DepKind = 1, src1DepDist = 0` barrier. -/
def neNeConsDepKind1Fp : VerifiedTaskFootprint :=
  { neNeConsDepKind2Fp with sync := { hasSrc1Dma := true, src1WaitNe5 := true, src1DepKind := 1, src1DepDist := 0 } }

def neNeDepKind2Fps : Array VerifiedTaskFootprint := #[neNeProdFp, neNeConsDepKind2Fp]
def neNeDepKind1Fps : Array VerifiedTaskFootprint := #[neNeProdFp, neNeConsDepKind1Fp]

/-- ONNX Mutant 5 (`1993c1d` — dropped NE `src1Dma` `depKind = 1` barrier):
    unconditionally proves in the Lean kernel that on a 2-task NE→NE scratch DRAM RAW pair:
    1. `ConcTrace` reaches `stMid` (after `[s1 0, s2 0, c 0]`, while `stMid.rDone 0 = false`)
       where `depKind = 2` permits `canStartOp neNeDepKind2Fps stMid (.s1 1)` (an immediate
       physical DRAM RAW race on BAR 3 scratch `[0, 64)`), violating `NoDramDataRace` whenever
       `vIntervalsOverlap 0 64 0 64 = true`;
    2. flipping only `src1DepKind := 1` blocks `.s1 1` at `stMid` AND completes `seqTrace 2`
       with `allDone 2`. -/
theorem onnxMutant5_dropped_ne_src1dma_barrier_refuted :
    (∃ stMid,
      ConcTrace neNeDepKind2Fps initConcState [.s1 0, .s2 0, .c 0] stMid ∧
      stMid.rDone 0 = false ∧
      canStartOp neNeDepKind2Fps stMid (.s1 1) ∧
      (vIntervalsOverlap 0 64 0 64 = true → ¬ NoDramDataRace neNeDepKind2Fps stMid) ∧
      ¬ canStartOp neNeDepKind1Fps stMid (.s1 1)) ∧
    (∃ stEnd,
      ConcTrace neNeDepKind1Fps initConcState (seqTrace 2) stEnd ∧
      allDone 2 stEnd) := by
  have hS1_0 : canStartOp neNeDepKind2Fps initConcState (.s1 0) :=
    ⟨by decide, rfl, fun _ => ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by cases h),
     (fun h => by simp [neNeDepKind2Fps, neNeProdFp] at h),
     (fun h => by simp [neNeDepKind2Fps, neNeProdFp] at h),
     (fun h => by simp [neNeDepKind2Fps, neNeProdFp] at h),
     (fun _ h => by simp [neNeDepKind2Fps, neNeProdFp] at h)⟩
  let st1 := setMicroOpDone initConcState (.s1 0)
  have hS2_0 : canStartOp neNeDepKind2Fps st1 (.s2 0) :=
    ⟨by decide, rfl, ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by simp [neNeDepKind2Fps, neNeProdFp] at h), fun _ => rfl⟩
  let st2 := setMicroOpDone st1 (.s2 0)
  have hC_0 : canStartOp neNeDepKind2Fps st2 (.c 0) :=
    ⟨by decide, rfl, rfl, rfl, (fun h => by simp [neNeDepKind2Fps, neNeProdFp] at h),
     ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩⟩
  let stMid := setMicroOpDone st2 (.c 0)
  have hTrMid2 : ConcTrace neNeDepKind2Fps initConcState [.s1 0, .s2 0, .c 0] stMid :=
    .cons (.step hS1_0) (.cons (.step hS2_0) (.cons (.step hC_0) (.nil _)))
  have hRaceS1_1 : canStartOp neNeDepKind2Fps stMid (.s1 1) :=
    ⟨by decide, rfl,
     fun hNot => absurd ⟨rfl, rfl⟩ hNot,
     (fun h => by simp [neNeDepKind2Fps, neNeConsDepKind2Fp] at h),
     (fun h => by simp [neNeDepKind2Fps, neNeConsDepKind2Fp] at h),
     (fun h => by simp [neNeDepKind2Fps, neNeConsDepKind2Fp] at h),
     (fun h => by simp [neNeDepKind2Fps, neNeConsDepKind2Fp] at h),
     (fun _ h => by simp [neNeDepKind2Fps, neNeConsDepKind2Fp] at h)⟩
  have hNoRaceFalse : vIntervalsOverlap 0 64 0 64 = true → ¬ NoDramDataRace neNeDepKind2Fps stMid := by
    intro hOvl hNR
    have hDone := hNR 0 1 (by decide) (by decide) (mkScratchDramWrite 0 64) (List.Mem.head _)
      (mkScratchDramRead 0 64) (List.Mem.head _) rfl (.inl rfl) hOvl hRaceS1_1
    simp [dramAccessDone, dramAccessOp, microOpDone, mkScratchDramWrite, stMid, st2, st1,
      setMicroOpDone, initConcState] at hDone
  have hFixedBlocked : ¬ canStartOp neNeDepKind1Fps stMid (.s1 1) := by
    intro hStart
    have hR0 := hStart.2.2.2.2.1 ⟨rfl, rfl, rfl, rfl, Nat.zero_lt_one⟩
    simp [stMid, st2, st1, setMicroOpDone, initConcState] at hR0
  have hS1_0f : canStartOp neNeDepKind1Fps initConcState (.s1 0) :=
    ⟨by decide, rfl, fun _ => ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by cases h),
     (fun h => by simp [neNeDepKind1Fps, neNeProdFp] at h),
     (fun h => by simp [neNeDepKind1Fps, neNeProdFp] at h),
     (fun h => by simp [neNeDepKind1Fps, neNeProdFp] at h),
     (fun _ h => by simp [neNeDepKind1Fps, neNeProdFp] at h)⟩
  have hS2_0f : canStartOp neNeDepKind1Fps st1 (.s2 0) :=
    ⟨by decide, rfl, ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by simp [neNeDepKind1Fps, neNeProdFp] at h), fun _ => rfl⟩
  have hC_0f : canStartOp neNeDepKind1Fps st2 (.c 0) :=
    ⟨by decide, rfl, rfl, rfl, (fun h => by simp [neNeDepKind1Fps, neNeProdFp] at h),
     ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩⟩
  have hR_0f : canStartOp neNeDepKind1Fps stMid (.r 0) := ⟨by decide, rfl, rfl⟩
  let st4 := setMicroOpDone stMid (.r 0)
  have hS1_1f : canStartOp neNeDepKind1Fps st4 (.s1 1) :=
    ⟨by decide, rfl,
     fun hNot => absurd ⟨rfl, rfl⟩ hNot,
     (fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp, neNeConsDepKind2Fp] at h),
     (fun _ => rfl),
     (fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp, neNeConsDepKind2Fp] at h),
     (fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp, neNeConsDepKind2Fp] at h),
     (fun _ h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp, neNeConsDepKind2Fp] at h)⟩
  let st5 := setMicroOpDone st4 (.s1 1)
  have hS2_1f : canStartOp neNeDepKind1Fps st5 (.s2 1) :=
    ⟨by decide, rfl,
     ⟨fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp] at h,
      fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp] at h⟩,
     (fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp, neNeConsDepKind2Fp] at h),
     fun _ => rfl⟩
  let st6 := setMicroOpDone st5 (.s2 1)
  have hC_1f : canStartOp neNeDepKind1Fps st6 (.c 1) :=
    ⟨by decide, rfl, rfl, rfl,
     (fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp, neNeConsDepKind2Fp] at h),
     ⟨fun _ j hj _ => by have hj0 : j = 0 := (by omega); subst hj0; simp [st6, st5, st4, setMicroOpDone],
      (fun h => by simp [neNeDepKind1Fps, neNeConsDepKind1Fp] at h)⟩⟩
  let st7 := setMicroOpDone st6 (.c 1)
  have hR_1f : canStartOp neNeDepKind1Fps st7 (.r 1) := ⟨by decide, rfl, rfl⟩
  let stEnd := setMicroOpDone st7 (.r 1)
  have hTrEnd : ConcTrace neNeDepKind1Fps initConcState (seqTrace 2) stEnd :=
    .cons (.step hS1_0f) (.cons (.step hS2_0f) (.cons (.step hC_0f) (.cons (.step hR_0f)
      (.cons (.step hS1_1f) (.cons (.step hS2_1f) (.cons (.step hC_1f) (.cons (.step hR_1f) (.nil _))))))))
  have hDone : allDone 2 stEnd := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [stEnd, st7, st6, st5, st4, stMid, st2, st1, setMicroOpDone]
  exact ⟨⟨stMid, hTrMid2, rfl, hRaceS1_1, hNoRaceFalse, hFixedBlocked⟩, ⟨stEnd, hTrEnd, hDone⟩⟩

-- --- ONNX Mutant 6 (`a730d52` / `7eb70ec`): Illegal `.nePool` `ocg = 3` and `neConv` `ocg = 5` ---

def mkW (addr : Nat) (val : UInt32) (bar : Option UInt8 := none) : DecodedWrite :=
  { byteAddr := addr, value := val, barSlot := bar, payloadOffset := 0 }

def dummySect : SectionInfo :=
  { ordinal := 0, sectName := "__text", segName := "__TEXT", addr := 0, size := 0,
    offset := 0, align := 0, reloff := 0, nreloc := 0, flags := 0 }

def mkSurfInfo (name : String) (dir : SurfaceDirection) (addr : UInt64) : ValidatedSurface :=
  { shortName := name, symbolName := name, direction := dir, n := 1, channels := 1, height := 1,
    width := 1, rowStride := 64, planeStride := 64, batchStride := 64, span := 64,
    sect := { dummySect with addr := addr, size := 0x1000 }, vmSize := 16384 }

def u64LEBytes (v : UInt64) : Array UInt8 :=
  #[ (v &&& 0xff).toUInt8, ((v >>> 8) &&& 0xff).toUInt8,
     ((v >>> 16) &&& 0xff).toUInt8, ((v >>> 24) &&& 0xff).toUInt8,
     ((v >>> 32) &&& 0xff).toUInt8, ((v >>> 40) &&& 0xff).toUInt8,
     ((v >>> 48) &&& 0xff).toUInt8, ((v >>> 56) &&& 0xff).toUInt8 ]

/-- 144-byte minimal program descriptor table with BAR slot 4 = 0, slot 6 = `0x10000` (`in0`),
    and slot 7 = `0x20000` (`out0`). -/
def minimalH17ProgramDescBytes : ByteArray :=
  let zero16 : Array UInt8 := Array.replicate 16 0
  let slot6 : Array UInt8 := u64LEBytes 0x10000 ++ Array.replicate 8 0
  let slot7 : Array UInt8 := u64LEBytes 0x20000 ++ Array.replicate 8 0
  ByteArray.mk (zero16 ++ zero16 ++ zero16 ++ zero16 ++ zero16 ++ zero16 ++ zero16 ++ slot6 ++ slot7)

def minimalH17HwxInfo : HwxInfo :=
  { target := .h17, textSection := dummySect, constSection := dummySect,
    kernelSection := none, scratchSection := none, scratchVmSize := none, scratchUsable := none,
    surfaces := #[mkSurfInfo "in0" .input 0x10000, mkSurfInfo "out0" .output 0x20000],
    programDescOffset := 0, programDescSize := minimalH17ProgramDescBytes.size,
    programDescBytes := minimalH17ProgramDescBytes,
    barTableOffset := 0,
    taskStream := { prologue := 0, taskCount := 1, recordCount := 1, recordLimit := 16,
                    barSlots := #[], payloadSites := #[] },
    records := 1, workHint := 1, relocCount := 0, relocPatchOffsets := #[],
    ident := none, noteVersion := none }

/-- Single-task H17 NE 9-word header with `ene = 5` (`logNE = 4`). -/
def minimalH17NeHeader : Array UInt32 :=
  #[0x00090000, 0, 0x04000068, 0, taskHeaderWord4Multi .h17 true true, 0, 0, 0, 0x00050009]

/-- Weightless `.nePool` task carrying illegal `neTile.ocg = 3` (`0x0040 = 3`, `F=4, fat=0, WU=0`,
    reproducing historical H17 hang `a730d52`). -/
def badNePoolOcg3Task : DecodedTask :=
  { taskIndex := 0, startOffset := 0, header := minimalH17NeHeader,
    writes := #[
      mkW regDwGroups 0x00014000,
      mkW regWin 1, mkW regHin 1, mkW regCin 1,
      mkW regWout 1, mkW regHout 1, mkW regCout 1, mkW regTH 1,
      mkW regConvCfg 0x5000a041,
      mkW regTargetCfg (targetCfgValue .h17),
      mkW regNeCommon 0x00200000,
      mkW regNeTile 0x00000003] }

/-- Minimal first-task 1×1 dense `neConv` task with valid `src1Cfg`/`src2Cfg`/`resCfg`, BAR slots
    6/7 (`in0`/`out0`), `neCfg` (`wKind=fp16, wWidth=8, h17Flag=1`), and `neOp`, parameterized by
    `neTileVal` (`ocg` in bits 3:0). -/
def mkMinimalNeConvTask (neTileVal : UInt32) : DecodedTask :=
  { taskIndex := 0, startOffset := 0, header := minimalH17NeHeader,
    writes := #[
      mkW regWin 1, mkW regHin 1, mkW regCin 1, mkW regWout 1, mkW regHout 1, mkW regCout 1, mkW regTH 1,
      mkW regConvCfg 0x5000a041, mkW regTargetCfg (targetCfgValue .h17),
      mkW regNeCommon 0x00200000, mkW regNeTile neTileVal,
      mkW regSrc1Cfg 0x00500172, mkW regSrc2Cfg src2CfgValue, mkW regResCfg 0x00500172,
      mkW regSrc1BaseLo 0 (some 6), mkW regSrc1BaseHi 0 (some 6),
      mkW regResBaseLo 0 (some 7), mkW regResBaseHi 0 (some 7),
      mkW regNeCfg 0x10000082, mkW regNeOp 0x00103c00] }

/-- 1×1 dense `neConv` task with illegal `neTile.ocg = 5` (historical H17 timeout `7eb70ec`). -/
def badNeConvOcg5Task : DecodedTask := mkMinimalNeConvTask 0x00000005

/-- Control 1×1 dense `neConv` task differing from `badNeConvOcg5Task` ONLY by `ocg = 0`. -/
def ctrlNeConvOcg0Task : DecodedTask := mkMinimalNeConvTask 0x00000000

/-- Depthwise 3×3 `neConv` task carrying illegal `neTile.ocg = 5` (rejected in `decodeNeConvOp`). -/
def badNeConvDwOcg5Writes : Array DecodedWrite := #[
  mkW regDwGroups 0x00014000, mkW regWin 3, mkW regHin 3, mkW regCin 2,
  mkW regWout 3, mkW regHout 3, mkW regCout 2, mkW regTH 3, mkW regConvCfg 0x5042a0c3,
  mkW regTargetCfg (targetCfgValue .h17), mkW regNeCommon 0x00200000, mkW regNeTile 0x00000005]

private theorem eq_error_of_errMsg {α : Type} {x : Except String α} {msg : String}
    (h : (match x with | .error e => some e | .ok _ => none) = some msg) : x = .error msg := by
  cases x with | error e => simpa using h | ok _ => cases h

/-- ONNX Mutant 6a (`a730d52` — illegal `.nePool` `ocg = 3`):
    unconditionally proves the frozen machine micro-op decoder `decodeNePoolOp` rejects
    `ocg = 3` with the exact `NE pool neTile ocg != 0` diagnostic. -/
theorem onnxMutant6a_nePool_ocg3_refuted :
    decodeNePoolOp minimalH17HwxInfo badNePoolOcg3Task.writes =
      .error "unsupported by the core machine model: NE pool neTile ocg != 0" :=
  eq_error_of_errMsg (by decide)

/-- ONNX Mutant 6b (`7eb70ec` — illegal `neConv` `ocg = 5`):
    unconditionally proves BOTH `validateConvOcgSafety` (exact `(8x8, Cin=64, Cout=600, ocg=5)`
    H17 witness from `7eb70ec`) AND `decodeNeConvOp` (depthwise `ocg = 5`) reject illegal `ocg`
    with their exact `ocg` error diagnostics. -/
theorem onnxMutant6b_neConv_ocg5_refuted :
    validateConvOcgSafety .h17 ({ cin := 64, cout := 600, h := 8, w := 8 } : Conv1x1Shape).toConvSpec
      { f := 4, ocg := 5, fat := 0, logNE := 4, shPref := 0, shMax := 0, tileHeight := 8 } =
      .error s!"illegal tiling: h17 ocg={(5 : Nat)} exceeds maximum {(4 : Nat)}" ∧
    decodeNeConvOp ByteArray.empty minimalH17HwxInfo 1 0 badNeConvDwOcg5Writes =
      .error s!"NE conv depthwise requires ocg = 0 (got {(5 : Nat)})" := by
  refine ⟨?_, ?_⟩
  · simp [validateConvOcgSafety, Conv1x1Shape.toConvSpec, ConvSpec.effMode, ConvSpec.is1x1,
      ConvSpec.kh, ConvSpec.kw, ConvSpec.sy, ConvSpec.sx, Target.name, Target.profile]; rfl
  · have h1 : (badNeConvDwOcg5Writes.find? fun w => !neConvRegs.contains w.byteAddr) = none := by decide
    have h2 : decodeNeConvDims badNeConvDwOcg5Writes = .ok (2, 3, 3, 2, 3, 3) := rfl
    have h3 : decodeNeConvCfg badNeConvDwOcg5Writes 3 3 3 3 = .ok (3, 3, 1, 1, 1, 1, 1, 1) := rfl
    have h4 : decodeTh badNeConvDwOcg5Writes 3 = .ok 3 := rfl
    have h5 : (badNeConvDwOcg5Writes.find? (·.byteAddr == regSrc2Cfg)) = none := rfl
    have h6 : reg badNeConvDwOcg5Writes regNeCommon "neCommon" = .ok 0x00200000 := rfl
    have h7 : decodeFieldChecked neCommonLayout 0x00200000 "kind" = .ok 0 := rfl
    have h8 : decodeFieldChecked neCommonLayout 0x00200000 "wide3x3" = .ok 0 := rfl
    have h9 : decodeFieldChecked neCommonLayout 0x00200000 "F" = .ok 4 := rfl
    have h10 : reg badNeConvDwOcg5Writes regNeTile "neTile" = .ok 0x00000005 := rfl
    have h11 : decodeFieldChecked neTileLayout 0x00000005 "ocg" = .ok 5 := rfl
    have h12 : decodeFieldChecked neTileLayout 0x00000005 "fat" = .ok 0 := rfl
    have h13 : decodeFieldChecked neTileLayout 0x00000005 "WU" = .ok 0 := rfl
    have h14 : (badNeConvDwOcg5Writes.find? (·.byteAddr == regDwGroups)) = some (mkW regDwGroups 0x00014000) := rfl
    rw [decodeNeConvOp, h1]
    simp only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, bind, Except.bind, pure, Except.pure]; rfl

end SpecMutationOnnxTests
