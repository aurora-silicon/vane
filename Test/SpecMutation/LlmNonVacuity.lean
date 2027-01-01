module

public import Test.SpecMutation.Onnx
public import Vane.Spec.LlmServer

@[expose] public section

/-!
# Full `LlmServer` Decode (`flags = 0`) Non-Vacuity Witness (`Test.SpecMutation.LlmNonVacuity`)

Kernel-checked `LlmServer` non-vacuity upgrade closing Audit 1 F5 (0 `sorry`,
`[propext, Classical.choice, Quot.sound]` only, 0 `Vane.Proofs.*` imports,
0 pinned files touched):

- Concrete `fullTinyLlmSpec` backed by 4 real ONNX chunks (`prefill`, `decode`, `finalNorm`,
  `lmHead`).
- `nonvac_fullTinyLlmSpec_valid_and_total`: proves `Valid ∧ ValidFor ∧ LlmModelChunksTotal`
  directly from the 4 chunk `parseOnnx` equations (eliminating the unproved `hTotal` assumption).
- `nonvac_llmServer_decode_flags0_full_topk`: full `flags = 0` `.decodeBatch` witness exercising
  `finalNorm`, `lmHeadChunks`, non-trivial `exactTopKFromLogits` (`tokenId = 1, logitFp16 = 0x4000`),
  `encodeSlotTopKBytes` (64 bytes), `expectedExecs = 3 > 0`, and `llmServerShmPost` on concrete
  initial & post-decode SHM states.
-/

namespace SpecMutationLlmNonVacuityTests

open Vane.Float16 Vane.Pe Vane.IR Vane.Frontend.Onnx Vane.Spec Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17 Vane.Spec.VaneMachine SpecMutationOnnxTests

-- ============================================================================
-- 0. Surface NaN & Negative-Zero Cleanliness Helpers
-- ============================================================================

private theorem firstNaNInSurfaceAux_none {s : Machine.Surface UInt16}
    (hClean : ∀ (j : Fin s.size) (u : UInt16), s[j.val]'j.isLt = some u → isF16NaN u = false)
    (idx : Nat) : firstNaNInSurfaceAux s idx = none := by
  unfold firstNaNInSurfaceAux
  split
  · next hLt =>
    cases hCell : s[idx]'hLt with
    | none => exact firstNaNInSurfaceAux_none hClean (idx + 1)
    | some u =>
      have hN := hClean ⟨idx, hLt⟩ u hCell
      simp only [hN, Bool.false_eq_true, ↓reduceIte]
      exact firstNaNInSurfaceAux_none hClean (idx + 1)
  · rfl
termination_by s.size - idx

private theorem firstNaNInSurface_of_clean {d : TensorDims} {t : Tensor UInt16 d}
    (hN : ∀ ch r col, isF16NaN (t ch r col) = false) :
    firstNaNInSurface (surfaceOf d t) = none :=
  firstNaNInSurfaceAux_none (fun j u hj => by
    unfold surfaceOf at hj; simp only [Array.getElem_ofFn] at hj; split at hj <;> cases hj; exact hN _ _ _) 0

private theorem canonicalizeNegZeroSurface_of_neNorm {d : TensorDims} {t : Tensor UInt16 d}
    (hNz : ∀ ch r col, t ch r col ≠ 0x8000) :
    canonicalizeNegZeroSurface (surfaceOf d t) = surfaceOf d t := by
  unfold canonicalizeNegZeroSurface surfaceOf
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Array.getElem_ofFn]
    split
    · next h =>
      simp only [Option.map_some, canonicalizeNegZeroU16]
      have hNe : (t ⟨2 * i / surfPlane d, h.1⟩ ⟨2 * i % surfPlane d / surfRow d, h.2.1⟩
                    ⟨2 * i % surfPlane d % surfRow d / 2, h.2.2⟩ == 0x8000) = false :=
        beq_false_of_ne (hNz _ _ _)
      simp [hNe]
    · rfl

-- ============================================================================
-- 1. Concrete `LlmModelSpec` & 4 Real Serialized ONNX Chunks
-- ============================================================================

/-- Token 0 embedding `[+1.0 (0x3c00), +2.0 (0x4000)]`, token 1 embedding `[+3.0 (0x4200), +1.0 (0x3c00)]`. -/
def fullTinyEmbedTable : ByteArray :=
  ByteArray.mk #[0x00, 0x3c, 0x00, 0x40, 0x00, 0x42, 0x00, 0x3c]

def fullTinyZeroTable8 : ByteArray :=
  ByteArray.mk (Array.replicate 8 0)

def fullTinyLlmSpec (preOnnx decOnnx fnOnnx lmOnnx : ByteArray) : LlmModelSpec :=
  { hiddenSize := 2, numLayers := 1, numKVHeads := 1, headDim := 2, vocabSize := 2,
    ctxLen := 4, prefillLen := 2, maxSlots := 2, topK := 1, maxPrefillTokens := 4,
    embedTable := fullTinyEmbedTable,
    cosTable := fullTinyZeroTable8,
    sinTable := fullTinyZeroTable8,
    maskFP16 := 0x0000,
    prefillChunks := #[{ rawOnnx := preOnnx, layerStart := 0, layerCount := 1 }],
    decodeChunks := #[{ rawOnnx := decOnnx, layerStart := 0, layerCount := 1 }],
    finalNorm := some fnOnnx,
    lmHeadChunks := #[{ rawOnnx := lmOnnx, vocabStart := 0, vocabCount := 2 }] }

def fullTinyLlmCounts : LlmExecPlanCounts :=
  { prefillSteps := #[1], decodeSteps := #[1], finalNormSteps := 1, lmHeadSteps := #[1] }

def llmPrefillGraph : OnnxGraph :=
  { name := "llm_prefill"
    inputs := #[
      mkFp16VI "x" #[1, 2, 1, 2], mkFp16VI "cos" #[1, 1, 1, 2], mkFp16VI "sin" #[1, 1, 1, 2],
      mkFp16VI "mask" #[1, 1, 2, 4], mkFp16VI "k0" #[1, 1, 2, 2], mkFp16VI "v0" #[1, 1, 2, 2]]
    outputs := #[
      mkFp16VI "x_out" #[1, 2, 1, 2], mkFp16VI "k_new" #[1, 1, 2, 2], mkFp16VI "v_new" #[1, 1, 2, 2]]
    nodes := #[
      { opType := "Relu", name := "rx", inputs := #["x"], outputs := #["x_out"] },
      { opType := "Relu", name := "rk", inputs := #["k0"], outputs := #["k_new"] },
      { opType := "Relu", name := "rv", inputs := #["v0"], outputs := #["v_new"] }] }

def llmDecodeGraph : OnnxGraph :=
  { name := "llm_decode"
    inputs := #[
      mkFp16VI "x" #[1, 2, 1, 1], mkFp16VI "cos" #[1, 1, 1, 1], mkFp16VI "sin" #[1, 1, 1, 1],
      mkFp16VI "mask" #[1, 1, 1, 4], mkFp16VI "k0" #[1, 1, 3, 2], mkFp16VI "v0" #[1, 1, 3, 2]]
    outputs := #[
      mkFp16VI "x_out" #[1, 2, 1, 1], mkFp16VI "k_new" #[1, 1, 1, 2], mkFp16VI "v_new" #[1, 1, 1, 2]]
    nodes := #[
      { opType := "Relu", name := "rx", inputs := #["x"], outputs := #["x_out"] },
      { opType := "Transpose", name := "tk", inputs := #["x"], outputs := #["k_new"],
        attributes := #[{ name := "perm", attrType := 7, ints := #[0, 2, 3, 1] }] },
      { opType := "Transpose", name := "tv", inputs := #["x"], outputs := #["v_new"],
        attributes := #[{ name := "perm", attrType := 7, ints := #[0, 2, 3, 1] }] }] }

def llmHiddenReluGraph (gName : String) : OnnxGraph :=
  { name := gName
    inputs := #[mkFp16VI "x" #[1, 2, 1, 1]]
    outputs := #[mkFp16VI "y" #[1, 2, 1, 1]]
    nodes := #[{ opType := "Relu", name := "r0", inputs := #["x"], outputs := #["y"] }] }

def llmPrefillModel : OnnxModel := mkSimpleModel 17 llmPrefillGraph
def llmDecodeModel : OnnxModel := mkSimpleModel 17 llmDecodeGraph
def llmFinalNormModel : OnnxModel := mkSimpleModel 17 (llmHiddenReluGraph "llm_final_norm")
def llmLmHeadModel : OnnxModel := mkSimpleModel 17 (llmHiddenReluGraph "llm_lm_head")

def llmPrefillOnnxBytes : ByteArray :=
  pbWrapModel 17 (pbGraph "llm_prefill"
    #[pbVITyped "x" #[1, 2, 1, 2] onnxFloat16, pbVITyped "cos" #[1, 1, 1, 2] onnxFloat16,
      pbVITyped "sin" #[1, 1, 1, 2] onnxFloat16, pbVITyped "mask" #[1, 1, 2, 4] onnxFloat16,
      pbVITyped "k0" #[1, 1, 2, 2] onnxFloat16, pbVITyped "v0" #[1, 1, 2, 2] onnxFloat16]
    #[pbVITyped "x_out" #[1, 2, 1, 2] onnxFloat16, pbVITyped "k_new" #[1, 1, 2, 2] onnxFloat16,
      pbVITyped "v_new" #[1, 1, 2, 2] onnxFloat16]
    #[]
    #[pbNode "Relu" "rx" #["x"] #["x_out"] #[],
      pbNode "Relu" "rk" #["k0"] #["k_new"] #[],
      pbNode "Relu" "rv" #["v0"] #["v_new"] #[]])

def llmDecodeOnnxBytes : ByteArray :=
  pbWrapModel 17 (pbGraph "llm_decode"
    #[pbVITyped "x" #[1, 2, 1, 1] onnxFloat16, pbVITyped "cos" #[1, 1, 1, 1] onnxFloat16,
      pbVITyped "sin" #[1, 1, 1, 1] onnxFloat16, pbVITyped "mask" #[1, 1, 1, 4] onnxFloat16,
      pbVITyped "k0" #[1, 1, 3, 2] onnxFloat16, pbVITyped "v0" #[1, 1, 3, 2] onnxFloat16]
    #[pbVITyped "x_out" #[1, 2, 1, 1] onnxFloat16, pbVITyped "k_new" #[1, 1, 1, 2] onnxFloat16,
      pbVITyped "v_new" #[1, 1, 1, 2] onnxFloat16]
    #[]
    #[pbNode "Relu" "rx" #["x"] #["x_out"] #[],
      pbNode "Transpose" "tk" #["x"] #["k_new"] #[pbAttrInts "perm" #[0, 2, 3, 1]],
      pbNode "Transpose" "tv" #["x"] #["v_new"] #[pbAttrInts "perm" #[0, 2, 3, 1]]])

def llmFinalNormOnnxBytes : ByteArray :=
  pbWrapModel 17 (pbGraph "llm_final_norm"
    #[pbVITyped "x" #[1, 2, 1, 1] onnxFloat16]
    #[pbVITyped "y" #[1, 2, 1, 1] onnxFloat16]
    #[] #[pbNode "Relu" "r0" #["x"] #["y"] #[]])

def llmLmHeadOnnxBytes : ByteArray :=
  pbWrapModel 17 (pbGraph "llm_lm_head"
    #[pbVITyped "x" #[1, 2, 1, 1] onnxFloat16]
    #[pbVITyped "y" #[1, 2, 1, 1] onnxFloat16]
    #[] #[pbNode "Relu" "r0" #["x"] #["y"] #[]])

-- ============================================================================
-- 2. Chunk Totality Proofs (`LlmModelChunksTotal`)
-- ============================================================================

private theorem specs_has_dims_1 {a0 : OnnxInputSpec} {s0 : Machine.Surface UInt16}
    (h0 : ∃ t, s0 = surfaceOf a0.dims t) :
    ∀ (i : Fin (#[a0]).size),
      ∃ (t : Tensor UInt16 (#[a0][i]).dims),
        (#[s0][i.val]'i.isLt) = surfaceOf (#[a0][i]).dims t := fun ⟨v, h⟩ =>
  match v, h with | 0, _ => h0 | _ + 1, h => by exfalso; change _ < 1 at h; omega

private theorem surfaces_has_dims_1 {d0 : TensorDims} {s0 : Machine.Surface UInt16}
    (h0 : SurfaceHasDims d0 s0) :
    ∀ (i : Fin ([d0].length)),
      SurfaceHasDims [d0][i] (#[s0][i.val]'i.isLt) := fun ⟨v, h⟩ =>
  match v, h with | 0, _ => h0 | _ + 1, h => by exfalso; change _ < 1 at h; omega

private theorem surfaces_has_dims_3 {d0 d1 d2 : TensorDims}
    {s0 s1 s2 : Machine.Surface UInt16}
    (h0 : SurfaceHasDims d0 s0) (h1 : SurfaceHasDims d1 s1) (h2 : SurfaceHasDims d2 s2) :
    ∀ (i : Fin ([d0, d1, d2].length)),
      SurfaceHasDims [d0, d1, d2][i] (#[s0, s1, s2][i.val]'i.isLt) := fun ⟨v, h⟩ =>
  match v, h with
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2
  | _ + 3, h => by exfalso; change _ < 3 at h; omega

private theorem specs_has_dims_6 {a0 a1 a2 a3 a4 a5 : OnnxInputSpec}
    {s0 s1 s2 s3 s4 s5 : Machine.Surface UInt16}
    (h0 : ∃ t, s0 = surfaceOf a0.dims t) (h1 : ∃ t, s1 = surfaceOf a1.dims t)
    (h2 : ∃ t, s2 = surfaceOf a2.dims t) (h3 : ∃ t, s3 = surfaceOf a3.dims t)
    (h4 : ∃ t, s4 = surfaceOf a4.dims t) (h5 : ∃ t, s5 = surfaceOf a5.dims t) :
    ∀ (i : Fin (#[a0, a1, a2, a3, a4, a5]).size),
      ∃ (t : Tensor UInt16 (#[a0, a1, a2, a3, a4, a5][i]).dims),
        (#[s0, s1, s2, s3, s4, s5][i.val]'i.isLt) =
        surfaceOf (#[a0, a1, a2, a3, a4, a5][i]).dims t := fun ⟨v, h⟩ =>
  match v, h with
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2
  | 3, _ => h3 | 4, _ => h4 | 5, _ => h5
  | _ + 6, h => by exfalso; change _ < 6 at h; omega

abbrev dLlmH : TensorDims := { c := 2, h := 1, w := 1 }
abbrev dLlm111 : TensorDims := { c := 1, h := 1, w := 1 }
abbrev dLlm114 : TensorDims := { c := 1, h := 1, w := 4 }
abbrev dLlm132 : TensorDims := { c := 1, h := 3, w := 2 }
abbrev dLlm112 : TensorDims := { c := 1, h := 1, w := 2 }

private theorem llmHiddenRelu_inSpecs (gName : String) :
    extractOnnxInputSpecs (llmHiddenReluGraph gName) =
      .ok #[{ name := "x", shape := [1, 2, 1, 1], dims := dLlmH, shapeValid := rfl }] ∧
    extractOnnxAllInitSpecsWithQuant (llmHiddenReluGraph gName) = .ok (#[], [], []) :=
  ⟨by simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux,
        extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?,
        logicalToDims?, llmHiddenReluGraph, mkFp16VI, mkOnnxDim, dLlmH, bind, Except.bind, pure,
        Except.pure, bne_self_eq_false]; rfl,
   by simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, llmHiddenReluGraph,
        bind, Except.bind, pure, Except.pure]⟩

private theorem llmDecode_inSpecs :
    extractOnnxInputSpecs llmDecodeGraph = .ok #[
      { name := "x", shape := [1, 2, 1, 1], dims := dLlmH, shapeValid := rfl },
      { name := "cos", shape := [1, 1, 1, 1], dims := dLlm111, shapeValid := rfl },
      { name := "sin", shape := [1, 1, 1, 1], dims := dLlm111, shapeValid := rfl },
      { name := "mask", shape := [1, 1, 1, 4], dims := dLlm114, shapeValid := rfl },
      { name := "k0", shape := [1, 1, 3, 2], dims := dLlm132, shapeValid := rfl },
      { name := "v0", shape := [1, 1, 3, 2], dims := dLlm132, shapeValid := rfl }] ∧
    extractOnnxAllInitSpecsWithQuant llmDecodeGraph = .ok (#[], [], []) :=
  ⟨by simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux,
        extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?,
        logicalToDims?, llmDecodeGraph, mkFp16VI, mkOnnxDim, dLlmH, dLlm111, dLlm114, dLlm132,
        bind, Except.bind, pure, Except.pure, bne_self_eq_false]; rfl,
   by simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, llmDecodeGraph,
        bind, Except.bind, pure, Except.pure]⟩

private theorem llmHiddenRelu_chunk_total (gName : String) (rawOnnx : ByteArray)
    (hParse : parseOnnx rawOnnx = .ok (mkSimpleModel 17 (llmHiddenReluGraph gName))) :
    LlmChunkTotal rawOnnx { target := .h17, partitionMode := .auto }
      [{ c := 2, h := 1, w := 1 }] [{ c := 2, h := 1, w := 1 }] := by
  have ⟨hInSpecs, hAllInit⟩ := llmHiddenRelu_inSpecs gName
  intro inputs hDims _ _
  rcases hDims with ⟨hSz, hElem⟩
  obtain ⟨t0, ht0⟩ := hElem ⟨0, Nat.zero_lt_one⟩
  have hArr : inputs = #[surfaceOf dLlmH t0] := by
    cases inputs with
    | mk l =>
      match l with
      | [s0] => change s0 = surfaceOf dLlmH t0 at ht0; rw [ht0]
      | [] | _ :: _ :: _ => simp at hSz
  subst hArr
  refine ⟨⟨mkSimpleModel 17 (llmHiddenReluGraph gName), _, hParse, hInSpecs, rfl,
    specs_has_dims_1 ⟨t0, rfl⟩⟩, ?_⟩
  · have hPres := surfaceAllActivePresent_surfaceOf dLlmH t0
    have hRead0 := surfaceReadTensor_surfaceOf dLlmH t0
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    let tvX : TensorVal UInt16 := tensorToTensorValLogical [1, 2, 1, 1] dLlmH rfl t0
    let tvY : TensorVal UInt16 := { shape := tvX.shape, data := fun idx => onnxFp16Relu (tvX.data idx) }
    have hEval : evalOnnxBytes rawOnnx { target := .h17, partitionMode := .auto } #[surfaceOf dLlmH t0] =
        .ok #[surfaceOf dLlmH (tensorValToTensorLogical dLlmH tvY rfl)] := by
      unfold evalOnnxBytes; rw [hParse]
      simp only [bind, Except.bind, mkSimpleModel]
      rw [hOpset]; dsimp only
      have hOutNe : (#[mkFp16VI "y" #[1, 2, 1, 1]]).isEmpty = false := rfl
      have hLD : logicalToDims? [1, 2, 1, 1] = some dLlmH := rfl
      unfold evalOnnxGraph; rw [hAllInit, hInSpecs]
      simp only [bind, Except.bind, pure, Except.pure, llmHiddenReluGraph,
        hOutNe, hLD, hRead0, Bool.false_eq_true, buildOnnxInputEnv, buildOnnxInitEnv, hPres, ↓reduceIte, ↓reduceDIte,
        evalOnnxNodes]
      have hN := evalOnnxNode_relu_ok 17 [("x", tvX)] "r0" "x" "y" tvX rfl rfl rfl
      rw [hN]; dsimp only
      have hOut := collectOnnxOutputs_cons_ok (env := [("y", tvY), ("x", tvX)]) (name := "y")
        (ds := #[1, 2, 1, 1]) (shape := [1, 2, 1, 1]) (d := dLlmH) (tv := tvY)
        (rest := []) (outRest := []) rfl rfl
        (by simp [parseStaticOnnxShape, mkOnnxDim]) rfl hLD rfl
      rw [hOut]
    exact ⟨#[surfaceOf dLlmH (tensorValToTensorLogical dLlmH tvY rfl)], hEval, rfl,
      surfaces_has_dims_1 ⟨tensorValToTensorLogical dLlmH tvY rfl, rfl⟩⟩

private theorem llmPrefill_chunk_total (preOnnx : ByteArray)
    (hParse : parseOnnx preOnnx = .ok llmPrefillModel) :
    LlmChunkTotal preOnnx { target := .h17, partitionMode := .auto }
      [{ c := 2, h := 1, w := 2 }, { c := 1, h := 1, w := 2 }, { c := 1, h := 1, w := 2 },
       { c := 1, h := 2, w := 4 }, { c := 1, h := 2, w := 2 }, { c := 1, h := 2, w := 2 }]
      [{ c := 2, h := 1, w := 2 }, { c := 1, h := 2, w := 2 }, { c := 1, h := 2, w := 2 }] := by
  let d0 : TensorDims := { c := 2, h := 1, w := 2 }
  let d1 : TensorDims := { c := 1, h := 1, w := 2 }
  let d3 : TensorDims := { c := 1, h := 2, w := 4 }
  let d4 : TensorDims := { c := 1, h := 2, w := 2 }
  have hInSpecs : extractOnnxInputSpecs llmPrefillGraph = .ok #[
      { name := "x", shape := [1, 2, 1, 2], dims := d0, shapeValid := rfl },
      { name := "cos", shape := [1, 1, 1, 2], dims := d1, shapeValid := rfl },
      { name := "sin", shape := [1, 1, 1, 2], dims := d1, shapeValid := rfl },
      { name := "mask", shape := [1, 1, 2, 4], dims := d3, shapeValid := rfl },
      { name := "k0", shape := [1, 1, 2, 2], dims := d4, shapeValid := rfl },
      { name := "v0", shape := [1, 1, 2, 2], dims := d4, shapeValid := rfl }] := by
    simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux,
      extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?,
      logicalToDims?, llmPrefillGraph, mkFp16VI, mkOnnxDim, d0, d1, d3, d4, bind, Except.bind,
      pure, Except.pure, bne_self_eq_false]; rfl
  have hAllInit : extractOnnxAllInitSpecsWithQuant llmPrefillGraph = .ok (#[], [], []) := by
    simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, llmPrefillGraph,
      bind, Except.bind, pure, Except.pure]
  intro inputs hDims _ _
  rcases hDims with ⟨hSz, hElem⟩
  obtain ⟨t0, ht0⟩ := hElem ⟨0, by decide⟩; obtain ⟨t1, ht1⟩ := hElem ⟨1, by decide⟩
  obtain ⟨t2, ht2⟩ := hElem ⟨2, by decide⟩; obtain ⟨t3, ht3⟩ := hElem ⟨3, by decide⟩
  obtain ⟨t4, ht4⟩ := hElem ⟨4, by decide⟩; obtain ⟨t5, ht5⟩ := hElem ⟨5, by decide⟩
  have hArr : inputs = #[surfaceOf d0 t0, surfaceOf d1 t1, surfaceOf d1 t2,
                         surfaceOf d3 t3, surfaceOf d4 t4, surfaceOf d4 t5] := by
    cases inputs with
    | mk l =>
      match l with
      | [s0, s1, s2, s3, s4, s5] =>
        change s0 = surfaceOf d0 t0 at ht0; change s1 = surfaceOf d1 t1 at ht1
        change s2 = surfaceOf d1 t2 at ht2; change s3 = surfaceOf d3 t3 at ht3
        change s4 = surfaceOf d4 t4 at ht4; change s5 = surfaceOf d4 t5 at ht5
        rw [ht0, ht1, ht2, ht3, ht4, ht5]
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp at hSz
  subst hArr
  refine ⟨⟨llmPrefillModel, _, hParse, hInSpecs, rfl,
    specs_has_dims_6 ⟨t0, rfl⟩ ⟨t1, rfl⟩ ⟨t2, rfl⟩ ⟨t3, rfl⟩ ⟨t4, rfl⟩ ⟨t5, rfl⟩⟩, ?_⟩
  · have hp0 := surfaceAllActivePresent_surfaceOf d0 t0
    have hp1 := surfaceAllActivePresent_surfaceOf d1 t1
    have hp2 := surfaceAllActivePresent_surfaceOf d1 t2
    have hp3 := surfaceAllActivePresent_surfaceOf d3 t3
    have hp4 := surfaceAllActivePresent_surfaceOf d4 t4
    have hp5 := surfaceAllActivePresent_surfaceOf d4 t5
    have hr0 := surfaceReadTensor_surfaceOf d0 t0; have hr1 := surfaceReadTensor_surfaceOf d1 t1
    have hr2 := surfaceReadTensor_surfaceOf d1 t2; have hr3 := surfaceReadTensor_surfaceOf d3 t3
    have hr4 := surfaceReadTensor_surfaceOf d4 t4; have hr5 := surfaceReadTensor_surfaceOf d4 t5
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    let tvX := tensorToTensorValLogical [1, 2, 1, 2] d0 rfl t0
    let tvCos := tensorToTensorValLogical [1, 1, 1, 2] d1 rfl t1
    let tvSin := tensorToTensorValLogical [1, 1, 1, 2] d1 rfl t2
    let tvMask := tensorToTensorValLogical [1, 1, 2, 4] d3 rfl t3
    let tvK := tensorToTensorValLogical [1, 1, 2, 2] d4 rfl t4
    let tvV := tensorToTensorValLogical [1, 1, 2, 2] d4 rfl t5
    let env0 : OnnxValEnv := [("v0", tvV), ("k0", tvK), ("mask", tvMask), ("sin", tvSin), ("cos", tvCos), ("x", tvX)]
    let tvXOut : TensorVal UInt16 := { shape := tvX.shape, data := fun idx => onnxFp16Relu (tvX.data idx) }
    let tvKNew : TensorVal UInt16 := { shape := tvK.shape, data := fun idx => onnxFp16Relu (tvK.data idx) }
    let tvVNew : TensorVal UInt16 := { shape := tvV.shape, data := fun idx => onnxFp16Relu (tvV.data idx) }
    have hEval : evalOnnxBytes preOnnx { target := .h17, partitionMode := .auto }
        #[surfaceOf d0 t0, surfaceOf d1 t1, surfaceOf d1 t2,
          surfaceOf d3 t3, surfaceOf d4 t4, surfaceOf d4 t5] =
        .ok #[surfaceOf d0 (tensorValToTensorLogical d0 tvXOut rfl),
              surfaceOf d4 (tensorValToTensorLogical d4 tvKNew rfl),
              surfaceOf d4 (tensorValToTensorLogical d4 tvVNew rfl)] := by
      unfold evalOnnxBytes; rw [hParse]
      simp only [bind, Except.bind, llmPrefillModel, mkSimpleModel]
      rw [hOpset]; dsimp only
      have hOutNe : (#[mkFp16VI "x_out" #[1, 2, 1, 2], mkFp16VI "k_new" #[1, 1, 2, 2], mkFp16VI "v_new" #[1, 1, 2, 2]]).isEmpty = false := rfl
      have hLD0 : logicalToDims? [1, 2, 1, 2] = some d0 := rfl
      have hLD1 : logicalToDims? [1, 1, 1, 2] = some d1 := rfl
      have hLD3 : logicalToDims? [1, 1, 2, 4] = some d3 := rfl
      have hLD4 : logicalToDims? [1, 1, 2, 2] = some d4 := rfl
      unfold evalOnnxGraph; rw [hAllInit, hInSpecs]
      simp only [bind, Except.bind, pure, Except.pure, llmPrefillGraph,
        hOutNe, hLD0, hLD1, hLD3, hLD4, hr0, hr1, hr2, hr3, hr4, hr5,
        Bool.false_eq_true, buildOnnxInputEnv, buildOnnxInitEnv,
        hp0, hp1, hp2, hp3, hp4, hp5, ↓reduceIte, ↓reduceDIte, evalOnnxNodes]
      have hN0 := evalOnnxNode_relu_ok 17 env0 "rx" "x" "x_out" tvX rfl rfl rfl
      have hN1 := evalOnnxNode_relu_ok 17 (("x_out", tvXOut) :: env0) "rk" "k0" "k_new" tvK rfl rfl rfl
      have hN2 := evalOnnxNode_relu_ok 17 (("k_new", tvKNew) :: ("x_out", tvXOut) :: env0) "rv" "v0" "v_new" tvV rfl rfl rfl
      rw [hN0]; dsimp only; rw [hN1]; dsimp only; rw [hN2]; dsimp only
      let envF := ("v_new", tvVNew) :: ("k_new", tvKNew) :: ("x_out", tvXOut) :: env0
      have hP4 : parseStaticOnnxShape ((#[1, 1, 2, 2] : Array Int).map mkOnnxDim).toList = .ok [1, 1, 2, 2] := by
        simp [parseStaticOnnxShape, mkOnnxDim]
      have hP0 : parseStaticOnnxShape ((#[1, 2, 1, 2] : Array Int).map mkOnnxDim).toList = .ok [1, 2, 1, 2] := by
        simp [parseStaticOnnxShape, mkOnnxDim]
      have hO2 := collectOnnxOutputs_cons_ok (env := envF) (name := "v_new") (ds := #[1, 1, 2, 2])
        (shape := [1, 1, 2, 2]) (d := d4) (tv := tvVNew) (rest := []) (outRest := []) rfl rfl hP4 rfl hLD4 rfl
      have hO1 := collectOnnxOutputs_cons_ok (env := envF) (name := "k_new") (ds := #[1, 1, 2, 2])
        (shape := [1, 1, 2, 2]) (d := d4) (tv := tvKNew) (rest := _) (outRest := _) rfl rfl hP4 rfl hLD4 hO2
      have hO0 := collectOnnxOutputs_cons_ok (env := envF) (name := "x_out") (ds := #[1, 2, 1, 2])
        (shape := [1, 2, 1, 2]) (d := d0) (tv := tvXOut) (rest := _) (outRest := _) rfl rfl hP0 rfl hLD0 hO1
      rw [hO0]
    exact ⟨_, hEval, rfl, surfaces_has_dims_3 ⟨tensorValToTensorLogical d0 tvXOut rfl, rfl⟩
      ⟨tensorValToTensorLogical d4 tvKNew rfl, rfl⟩ ⟨tensorValToTensorLogical d4 tvVNew rfl, rfl⟩⟩

private theorem llmDecode_chunk_total (decOnnx : ByteArray)
    (hParse : parseOnnx decOnnx = .ok llmDecodeModel) :
    LlmChunkTotal decOnnx { target := .h17, partitionMode := .auto }
      [{ c := 2, h := 1, w := 1 }, { c := 1, h := 1, w := 1 }, { c := 1, h := 1, w := 1 },
       { c := 1, h := 1, w := 4 }, { c := 1, h := 3, w := 2 }, { c := 1, h := 3, w := 2 }]
      [{ c := 2, h := 1, w := 1 }, { c := 1, h := 1, w := 2 }, { c := 1, h := 1, w := 2 }] := by
  have ⟨hInSpecs, hAllInit⟩ := llmDecode_inSpecs
  intro inputs hDims _ _
  rcases hDims with ⟨hSz, hElem⟩
  obtain ⟨t0, ht0⟩ := hElem ⟨0, by decide⟩; obtain ⟨t1, ht1⟩ := hElem ⟨1, by decide⟩
  obtain ⟨t2, ht2⟩ := hElem ⟨2, by decide⟩; obtain ⟨t3, ht3⟩ := hElem ⟨3, by decide⟩
  obtain ⟨t4, ht4⟩ := hElem ⟨4, by decide⟩; obtain ⟨t5, ht5⟩ := hElem ⟨5, by decide⟩
  have hArr : inputs = #[surfaceOf dLlmH t0, surfaceOf dLlm111 t1, surfaceOf dLlm111 t2,
                         surfaceOf dLlm114 t3, surfaceOf dLlm132 t4, surfaceOf dLlm132 t5] := by
    cases inputs with
    | mk l =>
      match l with
      | [s0, s1, s2, s3, s4, s5] =>
        change s0 = surfaceOf dLlmH t0 at ht0; change s1 = surfaceOf dLlm111 t1 at ht1
        change s2 = surfaceOf dLlm111 t2 at ht2; change s3 = surfaceOf dLlm114 t3 at ht3
        change s4 = surfaceOf dLlm132 t4 at ht4; change s5 = surfaceOf dLlm132 t5 at ht5
        rw [ht0, ht1, ht2, ht3, ht4, ht5]
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp at hSz
  subst hArr
  refine ⟨⟨llmDecodeModel, _, hParse, hInSpecs, rfl,
    specs_has_dims_6 ⟨t0, rfl⟩ ⟨t1, rfl⟩ ⟨t2, rfl⟩ ⟨t3, rfl⟩ ⟨t4, rfl⟩ ⟨t5, rfl⟩⟩, ?_⟩
  · have hp0 := surfaceAllActivePresent_surfaceOf dLlmH t0
    have hp1 := surfaceAllActivePresent_surfaceOf dLlm111 t1
    have hp2 := surfaceAllActivePresent_surfaceOf dLlm111 t2
    have hp3 := surfaceAllActivePresent_surfaceOf dLlm114 t3
    have hp4 := surfaceAllActivePresent_surfaceOf dLlm132 t4
    have hp5 := surfaceAllActivePresent_surfaceOf dLlm132 t5
    have hr0 := surfaceReadTensor_surfaceOf dLlmH t0; have hr1 := surfaceReadTensor_surfaceOf dLlm111 t1
    have hr2 := surfaceReadTensor_surfaceOf dLlm111 t2; have hr3 := surfaceReadTensor_surfaceOf dLlm114 t3
    have hr4 := surfaceReadTensor_surfaceOf dLlm132 t4; have hr5 := surfaceReadTensor_surfaceOf dLlm132 t5
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    let tvX := tensorToTensorValLogical [1, 2, 1, 1] dLlmH rfl t0
    let tvCos := tensorToTensorValLogical [1, 1, 1, 1] dLlm111 rfl t1
    let tvSin := tensorToTensorValLogical [1, 1, 1, 1] dLlm111 rfl t2
    let tvMask := tensorToTensorValLogical [1, 1, 1, 4] dLlm114 rfl t3
    let tvK := tensorToTensorValLogical [1, 1, 3, 2] dLlm132 rfl t4
    let tvV := tensorToTensorValLogical [1, 1, 3, 2] dLlm132 rfl t5
    let env0 : OnnxValEnv := [("v0", tvV), ("k0", tvK), ("mask", tvMask), ("sin", tvSin), ("cos", tvCos), ("x", tvX)]
    let tvXOut : TensorVal UInt16 := { shape := tvX.shape, data := fun idx => onnxFp16Relu (tvX.data idx) }
    have hCond : (isValidPerm #[0, 2, 3, 1] && (#[0, 2, 3, 1] : Array Nat).size == tvX.shape.length && tvX.shape.all (· > 0)) = true := by
      simp [tvX, tensorToTensorValLogical, isValidPerm_0231]
    have hPos : 0 < shapeProd tvX.shape := by simp [tvX, tensorToTensorValLogical, shapeProd]
    have hSh : transposeShape tvX.shape #[0, 2, 3, 1] = [1, 1, 1, 2] := rfl
    obtain ⟨tvKV, hTr, hKVSh⟩ := evalTranspose_some hCond hPos hSh
    have hLogKV : logicalToDims? tvKV.shape = some dLlm112 := by rw [hKVSh]; rfl
    have hEval : evalOnnxBytes decOnnx { target := .h17, partitionMode := .auto }
        #[surfaceOf dLlmH t0, surfaceOf dLlm111 t1, surfaceOf dLlm111 t2,
          surfaceOf dLlm114 t3, surfaceOf dLlm132 t4, surfaceOf dLlm132 t5] =
        .ok #[surfaceOf dLlmH (tensorValToTensorLogical dLlmH tvXOut rfl),
              surfaceOf dLlm112 (tensorValToTensorLogical dLlm112 tvKV hLogKV),
              surfaceOf dLlm112 (tensorValToTensorLogical dLlm112 tvKV hLogKV)] := by
      unfold evalOnnxBytes; rw [hParse]
      simp only [bind, Except.bind, llmDecodeModel, mkSimpleModel]
      rw [hOpset]; dsimp only
      have hOutNe : (#[mkFp16VI "x_out" #[1, 2, 1, 1], mkFp16VI "k_new" #[1, 1, 1, 2], mkFp16VI "v_new" #[1, 1, 1, 2]]).isEmpty = false := rfl
      have hLD0 : logicalToDims? [1, 2, 1, 1] = some dLlmH := rfl
      have hLD1 : logicalToDims? [1, 1, 1, 1] = some dLlm111 := rfl
      have hLD3 : logicalToDims? [1, 1, 1, 4] = some dLlm114 := rfl
      have hLD4 : logicalToDims? [1, 1, 3, 2] = some dLlm132 := rfl
      have hLDKV : logicalToDims? [1, 1, 1, 2] = some dLlm112 := rfl
      unfold evalOnnxGraph; rw [hAllInit, hInSpecs]
      simp only [bind, Except.bind, pure, Except.pure, llmDecodeGraph,
        hOutNe, hLD0, hLD1, hLD3, hLD4, hr0, hr1, hr2, hr3, hr4, hr5,
        Bool.false_eq_true, buildOnnxInputEnv, buildOnnxInitEnv,
        hp0, hp1, hp2, hp3, hp4, hp5, ↓reduceIte, ↓reduceDIte, evalOnnxNodes]
      have hN0 := evalOnnxNode_relu_ok 17 env0 "rx" "x" "x_out" tvX rfl rfl rfl
      have hN1 := evalOnnxNode_transpose_ok 17 (("x_out", tvXOut) :: env0) "tk" "x" "k_new"
        #[0, 2, 3, 1] #[0, 2, 3, 1] tvX tvKV rfl rfl rfl resolvePerm_0231 hTr
      have hN2 := evalOnnxNode_transpose_ok 17 (("k_new", tvKV) :: ("x_out", tvXOut) :: env0) "tv" "x" "v_new"
        #[0, 2, 3, 1] #[0, 2, 3, 1] tvX tvKV rfl rfl rfl resolvePerm_0231 hTr
      rw [hN0]; dsimp only; rw [hN1]; dsimp only; rw [hN2]; dsimp only
      let envF := ("v_new", tvKV) :: ("k_new", tvKV) :: ("x_out", tvXOut) :: env0
      have hPKV : parseStaticOnnxShape ((#[1, 1, 1, 2] : Array Int).map mkOnnxDim).toList = .ok [1, 1, 1, 2] := by
        simp [parseStaticOnnxShape, mkOnnxDim]
      have hP0 : parseStaticOnnxShape ((#[1, 2, 1, 1] : Array Int).map mkOnnxDim).toList = .ok [1, 2, 1, 1] := by
        simp [parseStaticOnnxShape, mkOnnxDim]
      have hO2 := collectOnnxOutputs_cons_ok (env := envF) (name := "v_new") (ds := #[1, 1, 1, 2])
        (shape := [1, 1, 1, 2]) (d := dLlm112) (tv := tvKV) (rest := []) (outRest := []) rfl rfl hPKV hKVSh hLDKV rfl
      have hO1 := collectOnnxOutputs_cons_ok (env := envF) (name := "k_new") (ds := #[1, 1, 1, 2])
        (shape := [1, 1, 1, 2]) (d := dLlm112) (tv := tvKV) (rest := _) (outRest := _) rfl rfl hPKV hKVSh hLDKV hO2
      have hO0 := collectOnnxOutputs_cons_ok (env := envF) (name := "x_out") (ds := #[1, 2, 1, 1])
        (shape := [1, 2, 1, 1]) (d := dLlmH) (tv := tvXOut) (rest := _) (outRest := _) rfl rfl hP0 rfl hLD0 hO1
      rw [hO0]
    exact ⟨_, hEval, rfl, surfaces_has_dims_3 ⟨tensorValToTensorLogical dLlmH tvXOut rfl, rfl⟩
      ⟨tensorValToTensorLogical dLlm112 tvKV hLogKV, rfl⟩ ⟨tensorValToTensorLogical dLlm112 tvKV hLogKV, rfl⟩⟩

/-- Upgraded `LlmModelSpec` non-vacuity witness: proves `Valid`, `LlmExecPlanCounts.ValidFor`,
    AND **proves `LlmModelChunksTotal`** directly from the 4 concrete ONNX chunk models
    (eliminating the unproved `hTotal` assumption of `nonvac_llmServer_prefill_and_decode_execs`). -/
theorem nonvac_fullTinyLlmSpec_valid_and_total
    (preOnnx decOnnx fnOnnx lmOnnx : ByteArray)
    (hPre : parseOnnx preOnnx = .ok llmPrefillModel)
    (hDec : parseOnnx decOnnx = .ok llmDecodeModel)
    (hFn  : parseOnnx fnOnnx  = .ok llmFinalNormModel)
    (hLm  : parseOnnx lmOnnx  = .ok llmLmHeadModel) :
    let spec := fullTinyLlmSpec preOnnx decOnnx fnOnnx lmOnnx
    spec.Valid ∧ fullTinyLlmCounts.ValidFor spec ∧ LlmModelChunksTotal spec := by
  intro spec
  have hEmbClean : fp16TableClean fullTinyEmbedTable :=
    ⟨rfl, fun i hi => match i with | 0 | 1 | 2 | 3 => by decide | _ + 4 => by simp [fullTinyEmbedTable, ByteArray.size] at hi; omega⟩
  have hZeroClean : fp16TableClean fullTinyZeroTable8 :=
    ⟨rfl, fun i hi => match i with | 0 | 1 | 2 | 3 => by decide | _ + 4 => by simp [fullTinyZeroTable8, ByteArray.size] at hi; omega⟩
  have h1 : ∀ i : Fin 1, 0 < (#[1] : Array Nat)[i]'i.isLt := fun i => match i with | ⟨0, _⟩ => Nat.zero_lt_one
  have hValid : spec.Valid := by
    dsimp only [LlmModelSpec.Valid, spec, fullTinyLlmSpec]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide, by decide, by decide,
           by simp [layerChunksContiguous], by simp, by simp [layerChunksContiguous], by simp,
           by simp [lmHeadChunksContiguous], rfl, rfl, rfl, hEmbClean, hZeroClean, hZeroClean, rfl, rfl⟩
  have hCounts : fullTinyLlmCounts.ValidFor spec :=
    ⟨rfl, h1, rfl, h1, Nat.zero_lt_one, rfl, h1⟩
  have hTotal : LlmModelChunksTotal spec := by
    refine ⟨fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
    · have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
      cases i; subst hi
      dsimp only [spec, fullTinyLlmSpec, llmLayerChunkInDims, llmLayerChunkOutDims]
      exact llmPrefill_chunk_total preOnnx hPre
    · have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
      cases i; subst hi
      dsimp only [spec, fullTinyLlmSpec, llmLayerChunkInDims, llmLayerChunkOutDims]
      exact llmDecode_chunk_total decOnnx hDec
    · exact llmHiddenRelu_chunk_total "llm_final_norm" fnOnnx hFn
    · have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
      cases i; subst hi; exact llmHiddenRelu_chunk_total "llm_lm_head" lmOnnx hLm
  exact ⟨hValid, hCounts, hTotal⟩

-- ============================================================================
-- 3. Full `flags = 0` Decode + `finalNorm` + `lmHead` + Top-K + `llmServerShmPost`
-- ============================================================================

def tok0HiddenTensor : Tensor UInt16 { c := 2, h := 1, w := 1 } :=
  fun ch _ _ => if ch.val == 0 then 0x3c00 else 0x4000

def tok0KvNewTensor : Tensor UInt16 { c := 1, h := 1, w := 2 } :=
  fun _ _ col => if col.val == 0 then 0x3c00 else 0x4000

def tok0HiddenSurf : Machine.Surface UInt16 := surfaceOf { c := 2, h := 1, w := 1 } tok0HiddenTensor
def tok0KvNewSurf : Machine.Surface UInt16 := surfaceOf { c := 1, h := 1, w := 2 } tok0KvNewTensor

def expectedTopKEntries : Array TopKEntry := #[{ tokenId := 1, logitFp16 := 0x4000 }]
def expectedTopKBytes : List (BitVec 8) := encodeSlotTopKBytes 1 (.ok expectedTopKEntries)

def mkShmVaneState (bytes : List (BitVec 8)) : VaneState :=
  let lay := llmShmSlotLayout 2 1
  { cpu := default
    dev := { ane := AneDeviceState.empty.setShm (some {
      fd := 3#64, totalSize := lay.totalSize, numSlots := lay.numSlots,
      slotStride := lay.slotStride, mappedBase := none, mappedLen := 0, bytes := bytes }) } }

private theorem tok0HiddenTensor_noNaN :
    ∀ (ch : Fin 2) (r : Fin 1) (col : Fin 1), isF16NaN (tok0HiddenTensor ch r col) = false := fun ch _ _ => by
  match ch with
  | ⟨0, _⟩ => exact (by decide : isF16NaN 0x3c00 = false)
  | ⟨1, _⟩ => exact (by decide : isF16NaN 0x4000 = false)
  | ⟨_ + 2, h⟩ => omega

private theorem tok0KvNewTensor_noNaN :
    ∀ (ch : Fin 1) (r : Fin 1) (col : Fin 2), isF16NaN (tok0KvNewTensor ch r col) = false := fun _ _ col => by
  match col with
  | ⟨0, _⟩ => exact (by decide : isF16NaN 0x3c00 = false)
  | ⟨1, _⟩ => exact (by decide : isF16NaN 0x4000 = false)
  | ⟨_ + 2, h⟩ => omega

private theorem tok0HiddenTensor_neNegZero :
    ∀ (ch : Fin 2) (r : Fin 1) (col : Fin 1), tok0HiddenTensor ch r col ≠ 0x8000 := fun ch _ _ => by
  match ch with
  | ⟨0, _⟩ => intro h; cases h
  | ⟨1, _⟩ => intro h; cases h
  | ⟨_ + 2, h⟩ => omega

private theorem packEmbed_tok0_eq :
    packEmbedDecode fullTinyEmbedTable 2 0 = tok0HiddenSurf := by
  unfold packEmbedDecode tok0HiddenSurf; apply surfaceOf_ext; intro ch _ _
  match ch with
  | ⟨0, _⟩ => exact (by decide : canonicalizeNegZeroU16 (readU16LE fullTinyEmbedTable 0) = 0x3c00)
  | ⟨1, _⟩ => exact (by decide : canonicalizeNegZeroU16 (readU16LE fullTinyEmbedTable 2) = 0x4000)
  | ⟨_ + 2, h⟩ => exfalso; change _ < 2 at h; omega

private theorem packRoPE_zero_eq :
    packRoPETableDecode fullTinyZeroTable8 0 2 = llmZeroSurface 1 1 1 := by
  unfold packRoPETableDecode llmZeroSurface; apply surfaceOf_ext; intro _ j _
  match j with
  | ⟨0, _⟩ => exact (by decide : canonicalizeNegZeroU16 (readU16LE fullTinyZeroTable8 0) = 0x0000)
  | ⟨_ + 1, h⟩ => exfalso; change _ < 1 at h; omega

private theorem fillMask_zero_eq :
    fillDecodeMask 0 4 0x0000 = llmZeroSurface 1 1 4 := by
  unfold fillDecodeMask llmZeroSurface; apply surfaceOf_ext; intro _ _ _
  simp [canonicalizeNegZeroU16]

private theorem unpackLmHead_tok0_eq :
    unpackLmHeadChunkLogits tok0HiddenSurf 0 2 = #[(0, 0x3c00), (1, 0x4000)] := by
  unfold unpackLmHeadChunkLogits tok0HiddenSurf
  apply Array.ext
  · simp
  · intro i hi1 _
    simp only [Array.getElem_ofFn]
    change i < 2 at hi1
    match i, hi1 with
    | 0, _ =>
      dsimp only [elem]
      rw [surfaceOf_elem_eq tok0HiddenTensor 0 0 0 (by decide) (by decide) (by decide)]; rfl
    | 1, _ =>
      dsimp only [elem]
      rw [surfaceOf_elem_eq tok0HiddenTensor 1 0 0 (by decide) (by decide) (by decide)]; rfl
    | _ + 2, h => omega

private theorem tok0Kv_cell_eq :
    ∀ (col : Fin 2),
      let d0 : TensorDims := { c := 2, h := 1, w := 1 }
      let dOutKV : TensorDims := { c := 1, h := 1, w := 2 }
      let tvX := tensorToTensorValLogical [1, 2, 1, 1] d0 rfl tok0HiddenTensor
      let i := flatIdx4D dOutKV 0 0 col.val
      let fIdx := flatIndex [1, 2, 1, 1] ((List.range 4).map fun a =>
        (unflatten [1, 1, 1, 2] i).getD ((invPerm #[0, 2, 3, 1]).getD a 0) 0)
      ∀ (hlt : fIdx < shapeProd tvX.shape),
        tvX.data ⟨fIdx, hlt⟩ = tok0KvNewTensor ⟨0, by decide⟩ ⟨0, by decide⟩ col := by
  intro col
  match col with
  | ⟨0, _⟩ | ⟨1, _⟩ =>
    dsimp only; intro _
    simp [tensorToTensorValLogical, tok0HiddenTensor, tok0KvNewTensor, flatIdx4D, flatIndex,
      unflatten, invPerm, findIdxNat, shapeProd, List.range, List.range.loop]
  | ⟨_ + 2, h⟩ => omega

private theorem tok0HiddenRelu_cell_eq :
    ∀ (ch : Fin 2),
      let d0 : TensorDims := { c := 2, h := 1, w := 1 }
      let tvX := tensorToTensorValLogical [1, 2, 1, 1] d0 rfl tok0HiddenTensor
      let tvY : TensorVal UInt16 := { shape := [1, 2, 1, 1], data := fun idx => onnxFp16Relu (tvX.data idx) }
      tensorValToTensorLogical d0 tvY rfl ch ⟨0, by decide⟩ ⟨0, by decide⟩ =
        tok0HiddenTensor ch ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  intro ch
  match ch with
  | ⟨0, _⟩ | ⟨1, _⟩ =>
    simp [tensorValToTensorLogical, tensorToTensorValLogical, tok0HiddenTensor, flatIdx4D,
      onnxFp16Relu, isF16NaN]
    intro _; rfl
  | ⟨_ + 2, h⟩ => omega

/-- Upgraded `LlmServer` non-vacuity witness with **`flags = 0`** (NOT `DECODE_FLAG_NO_LOGITS`):
    using the concrete `fullTinyLlmSpec` (with `finalNorm = some fnOnnx` and `LlmModelChunksTotal`
    proved above), proves unconditionally from the 4 chunk `parseOnnx` equations that:
    1. `validLlmServerReq` holds for `.decodeBatch 7 0 [{ kvSlot := 0, pos := 0, token := 0, flags := 0 }]`;
    2. `llmServerSpecStep` succeeds with `expectedExecs = 3 > 0` (`decode(1) + finalNorm(1) + lmHead(1)`)
       and non-trivial top token `1` (from logit `+2.0 = 0x4000 > +1.0 = 0x3c00`);
    3. `exactTopKFromLogits` produces `#[{ tokenId := 1, logitFp16 := 0x4000 }]` and
       `encodeSlotTopKBytes` produces 64 concrete Top-K bytes;
    4. `llmServerShmPost` holds between concrete initial (`s0`) and post-decode (`s1`) SHM states. -/
theorem nonvac_llmServer_decode_flags0_full_topk
    (preOnnx decOnnx fnOnnx lmOnnx : ByteArray)
    (hPre : parseOnnx preOnnx = .ok llmPrefillModel)
    (hDec : parseOnnx decOnnx = .ok llmDecodeModel)
    (hFn  : parseOnnx fnOnnx  = .ok llmFinalNormModel)
    (hLm  : parseOnnx lmOnnx  = .ok llmLmHeadModel) :
    let spec := fullTinyLlmSpec preOnnx decOnnx fnOnnx lmOnnx
    let σ0 := initLlmServerState spec
    let req : LlmServerReq := .decodeBatch 7 0 [{ kvSlot := 0, pos := 0, token := 0, flags := 0 }]
    let lay := llmShmSlotLayout 2 1
    let s0 := mkShmVaneState (List.replicate lay.totalSize 0#8)
    let s1 := mkShmVaneState (List.replicate 64 0#8 ++ expectedTopKBytes ++ List.replicate (lay.totalSize - 128) 0#8)
    LlmModelChunksTotal spec ∧
    validLlmServerReq spec σ0 req ∧
    exactTopKFromLogits 1 #[(0, 0x3c00), (1, 0x4000)] = .ok expectedTopKEntries ∧
    expectedTopKBytes.length = 64 ∧
    ∃ σ1,
      llmServerSpecStep spec fullTinyLlmCounts σ0 req = .ok σ1 (.decodeTokens 7 [1]) 3 ∧
      (∃ slot0', σ1.getSlot? 0 = some slot0' ∧ slot0'.pos = 1 ∧ slot0'.lastTopK = some (.ok expectedTopKEntries)) ∧
      llmServerShmPost spec fullTinyLlmCounts lay σ0 req (.decodeTokens 7 [1]) s0 s1 := by
  intro spec σ0 req lay s0 s1
  have hTotal := (nonvac_fullTinyLlmSpec_valid_and_total preOnnx decOnnx fnOnnx lmOnnx hPre hDec hFn hLm).2.2
  have hPackX : packEmbedDecode spec.embedTable spec.hiddenSize 0 = tok0HiddenSurf := packEmbed_tok0_eq
  have hDecInEq : buildDecodeChunkInputsAux (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache 0 0 1
      #[tok0HiddenSurf, (packRoPEDecode spec.cosTable spec.sinTable 0 spec.headDim).1,
        (packRoPEDecode spec.cosTable spec.sinTable 0 spec.headDim).2,
        fillDecodeMask 0 spec.ctxLen spec.maskFP16] =
      #[tok0HiddenSurf, llmZeroSurface 1 1 1, llmZeroSurface 1 1 1, llmZeroSurface 1 1 4,
        llmZeroSurface 1 3 2, llmZeroSurface 1 3 2] := by
    dsimp only [spec, fullTinyLlmSpec, packRoPEDecode]
    rw [packRoPE_zero_eq, fillMask_zero_eq]
    have hAux : ∀ (a b c d e f : Machine.Surface UInt16),
        buildDecodeChunkInputsAux (Array.replicate 1 e) (Array.replicate 1 f) 0 0 1 #[a, b, c, d] =
          #[a, b, c, d, e, f] := fun _ _ _ _ _ _ => rfl
    exact hAux _ _ _ _ _ _
  have hEvalDec : evalOnnxBytes decOnnx spec.compileOpts
      #[tok0HiddenSurf, llmZeroSurface 1 1 1, llmZeroSurface 1 1 1, llmZeroSurface 1 1 4,
        llmZeroSurface 1 3 2, llmZeroSurface 1 3 2] = .ok #[tok0HiddenSurf, tok0KvNewSurf, tok0KvNewSurf] := by
    have ⟨hInSpecs, hAllInit⟩ := llmDecode_inSpecs
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    have hp0 : surfaceAllActivePresent dLlmH tok0HiddenSurf = true := surfaceAllActivePresent_surfaceOf dLlmH _
    have hp1 : surfaceAllActivePresent dLlm111 (llmZeroSurface 1 1 1) = true := surfaceAllActivePresent_surfaceOf dLlm111 _
    have hp3 : surfaceAllActivePresent dLlm114 (llmZeroSurface 1 1 4) = true := surfaceAllActivePresent_surfaceOf dLlm114 _
    have hp4 : surfaceAllActivePresent dLlm132 (llmZeroSurface 1 3 2) = true := surfaceAllActivePresent_surfaceOf dLlm132 _
    have hReadX : surfaceReadTensor dLlmH tok0HiddenSurf = tok0HiddenTensor := surfaceReadTensor_surfaceOf dLlmH tok0HiddenTensor
    let tvX := tensorToTensorValLogical [1, 2, 1, 1] dLlmH rfl tok0HiddenTensor
    let tvCos := tensorToTensorValLogical [1, 1, 1, 1] dLlm111 rfl (surfaceReadTensor dLlm111 (llmZeroSurface 1 1 1))
    let tvSin := tvCos
    let tvMask := tensorToTensorValLogical [1, 1, 1, 4] dLlm114 rfl (surfaceReadTensor dLlm114 (llmZeroSurface 1 1 4))
    let tvK := tensorToTensorValLogical [1, 1, 3, 2] dLlm132 rfl (surfaceReadTensor dLlm132 (llmZeroSurface 1 3 2))
    let tvV := tvK
    let env0 : OnnxValEnv := [("v0", tvV), ("k0", tvK), ("mask", tvMask), ("sin", tvSin), ("cos", tvCos), ("x", tvX)]
    let tvXOut : TensorVal UInt16 := { shape := tvX.shape, data := fun idx => onnxFp16Relu (tvX.data idx) }
    have hCond : (isValidPerm #[0, 2, 3, 1] && (#[0, 2, 3, 1] : Array Nat).size == tvX.shape.length && tvX.shape.all (· > 0)) = true := by
      simp [tvX, tensorToTensorValLogical, isValidPerm_0231]
    have hPos : 0 < shapeProd tvX.shape := by simp [tvX, tensorToTensorValLogical, shapeProd]
    have hSh : transposeShape tvX.shape #[0, 2, 3, 1] = [1, 1, 1, 2] := rfl
    obtain ⟨tvKV, hTr, hKVSh⟩ := evalTranspose_some hCond hPos hSh
    unfold evalOnnxBytes; rw [hDec]
    simp only [bind, Except.bind, llmDecodeModel, mkSimpleModel]
    rw [hOpset]; dsimp only
    have hOutNe : (#[mkFp16VI "x_out" #[1, 2, 1, 1], mkFp16VI "k_new" #[1, 1, 1, 2], mkFp16VI "v_new" #[1, 1, 1, 2]]).isEmpty = false := rfl
    have hLD0 : logicalToDims? [1, 2, 1, 1] = some dLlmH := rfl
    have hLD1 : logicalToDims? [1, 1, 1, 1] = some dLlm111 := rfl
    have hLD3 : logicalToDims? [1, 1, 1, 4] = some dLlm114 := rfl
    have hLD4 : logicalToDims? [1, 1, 3, 2] = some dLlm132 := rfl
    have hLDKV : logicalToDims? [1, 1, 1, 2] = some dLlm112 := rfl
    unfold evalOnnxGraph; rw [hAllInit, hInSpecs]
    simp only [bind, Except.bind, pure, Except.pure, llmDecodeGraph,
      hOutNe, hLD0, hLD1, hLD3, hLD4, hReadX, Bool.false_eq_true, buildOnnxInputEnv, buildOnnxInitEnv,
      hp0, hp1, hp3, hp4, ↓reduceIte, ↓reduceDIte, evalOnnxNodes]
    have hN0 := evalOnnxNode_relu_ok 17 env0 "rx" "x" "x_out" tvX rfl rfl rfl
    have hN1 := evalOnnxNode_transpose_ok 17 (("x_out", tvXOut) :: env0) "tk" "x" "k_new"
      #[0, 2, 3, 1] #[0, 2, 3, 1] tvX tvKV rfl rfl rfl resolvePerm_0231 hTr
    have hN2 := evalOnnxNode_transpose_ok 17 (("k_new", tvKV) :: ("x_out", tvXOut) :: env0) "tv" "x" "v_new"
      #[0, 2, 3, 1] #[0, 2, 3, 1] tvX tvKV rfl rfl rfl resolvePerm_0231 hTr
    rw [hN0]; dsimp only; rw [hN1]; dsimp only; rw [hN2]; dsimp only
    let envF := ("v_new", tvKV) :: ("k_new", tvKV) :: ("x_out", tvXOut) :: env0
    have hPKV : parseStaticOnnxShape ((#[1, 1, 1, 2] : Array Int).map mkOnnxDim).toList = .ok [1, 1, 1, 2] := by
      simp [parseStaticOnnxShape, mkOnnxDim]
    have hP0 : parseStaticOnnxShape ((#[1, 2, 1, 1] : Array Int).map mkOnnxDim).toList = .ok [1, 2, 1, 1] := by
      simp [parseStaticOnnxShape, mkOnnxDim]
    have hO2 := collectOnnxOutputs_cons_ok (env := envF) (name := "v_new") (ds := #[1, 1, 1, 2])
      (shape := [1, 1, 1, 2]) (d := dLlm112) (tv := tvKV) (rest := []) (outRest := []) rfl rfl hPKV hKVSh hLDKV rfl
    have hO1 := collectOnnxOutputs_cons_ok (env := envF) (name := "k_new") (ds := #[1, 1, 1, 2])
      (shape := [1, 1, 1, 2]) (d := dLlm112) (tv := tvKV) (rest := _) (outRest := _) rfl rfl hPKV hKVSh hLDKV hO2
    have hO0 := collectOnnxOutputs_cons_ok (env := envF) (name := "x_out") (ds := #[1, 2, 1, 1])
      (shape := [1, 2, 1, 1]) (d := dLlmH) (tv := tvXOut) (rest := _) (outRest := _) rfl rfl hP0 rfl hLD0 hO1
    rw [hO0]; dsimp only
    have hSurfX : surfaceOf dLlmH (tensorValToTensorLogical dLlmH tvXOut rfl) = tok0HiddenSurf := by
      unfold tok0HiddenSurf; apply surfaceOf_ext; intro ch r col
      have hR0 : r = ⟨0, by decide⟩ := Fin.ext (by have h := r.isLt; change r.val < 1 at h; dsimp only; omega)
      have hC0 : col = ⟨0, by decide⟩ := Fin.ext (by have h := col.isLt; change col.val < 1 at h; dsimp only; omega)
      subst hR0; subst hC0; exact tok0HiddenRelu_cell_eq ch
    have hSurfKV : surfaceOf dLlm112 (tensorValToTensorLogical dLlm112 tvKV (hKVSh ▸ hLDKV)) = tok0KvNewSurf := by
      unfold tok0KvNewSurf; apply surfaceOf_ext; intro ch r col
      have hCh0 : ch = ⟨0, by decide⟩ := Fin.ext (by have h := ch.isLt; change ch.val < 1 at h; dsimp only; omega)
      have hR0 : r = ⟨0, by decide⟩ := Fin.ext (by have h := r.isLt; change r.val < 1 at h; dsimp only; omega)
      subst hCh0; subst hR0
      dsimp only [tensorValToTensorLogical]
      have hFlt : flatIndex tvX.shape ((List.range tvX.shape.length).map fun a =>
          (unflatten (transposeShape tvX.shape #[0, 2, 3, 1])
            (flatIdx4D dLlm112 0 0 col.val)).getD ((invPerm #[0, 2, 3, 1]).getD a 0) 0) <
          shapeProd tvX.shape := by
        simp only [tvX, tensorToTensorValLogical, transposeShape]
        match col with
        | ⟨0, _⟩ | ⟨1, _⟩ => simp [flatIdx4D, flatIndex, unflatten, invPerm, findIdxNat, shapeProd, List.range, List.range.loop]
        | ⟨_ + 2, h⟩ => exfalso; change _ < 2 at h; omega
      rw [evalTranspose_data_lt hCond hPos hTr _ _ hFlt]
      exact tok0Kv_cell_eq col hFlt
    rw [hSurfX, hSurfKV]
  have hEvalHidden : ∀ (gName : String) (raw : ByteArray),
      parseOnnx raw = .ok (mkSimpleModel 17 (llmHiddenReluGraph gName)) →
      evalOnnxBytes raw spec.compileOpts #[tok0HiddenSurf] = .ok #[tok0HiddenSurf] := by
    intro gName raw hP
    have ⟨hInSpecs, hAllInit⟩ := llmHiddenRelu_inSpecs gName
    have hOpset : extractDefaultOnnxOpset [{ domain := "", version := 17 }] = .ok 17 := rfl
    have hp0 : surfaceAllActivePresent dLlmH tok0HiddenSurf = true := surfaceAllActivePresent_surfaceOf dLlmH _
    have hReadX : surfaceReadTensor dLlmH tok0HiddenSurf = tok0HiddenTensor := surfaceReadTensor_surfaceOf dLlmH tok0HiddenTensor
    let tvX := tensorToTensorValLogical [1, 2, 1, 1] dLlmH rfl tok0HiddenTensor
    let tvY : TensorVal UInt16 := { shape := tvX.shape, data := fun idx => onnxFp16Relu (tvX.data idx) }
    unfold evalOnnxBytes; rw [hP]
    simp only [bind, Except.bind, mkSimpleModel]
    rw [hOpset]; dsimp only
    have hOutNe : (#[mkFp16VI "y" #[1, 2, 1, 1]]).isEmpty = false := rfl
    have hLD0 : logicalToDims? [1, 2, 1, 1] = some dLlmH := rfl
    unfold evalOnnxGraph; rw [hAllInit, hInSpecs]
    simp only [bind, Except.bind, pure, Except.pure, llmHiddenReluGraph,
      hOutNe, hLD0, hReadX, Bool.false_eq_true, buildOnnxInputEnv, buildOnnxInitEnv, hp0, ↓reduceIte, ↓reduceDIte,
      evalOnnxNodes]
    have hN0 := evalOnnxNode_relu_ok 17 [("x", tvX)] "r0" "x" "y" tvX rfl rfl rfl
    rw [hN0]; dsimp only
    have hOut := collectOnnxOutputs_cons_ok (env := [("y", tvY), ("x", tvX)]) (name := "y")
      (ds := #[1, 2, 1, 1]) (shape := [1, 2, 1, 1]) (d := dLlmH) (tv := tvY)
      (rest := []) (outRest := []) rfl rfl
      (by simp [parseStaticOnnxShape, mkOnnxDim]) rfl hLD0 rfl
    rw [hOut]; dsimp only
    have hSurfY : surfaceOf dLlmH (tensorValToTensorLogical dLlmH tvY rfl) = tok0HiddenSurf := by
      unfold tok0HiddenSurf; apply surfaceOf_ext; intro ch r col
      have hR0 : r = ⟨0, by decide⟩ := Fin.ext (by have h := r.isLt; change r.val < 1 at h; dsimp only; omega)
      have hC0 : col = ⟨0, by decide⟩ := Fin.ext (by have h := col.isLt; change col.val < 1 at h; dsimp only; omega)
      subst hR0; subst hC0; exact tok0HiddenRelu_cell_eq ch
    rw [hSurfY]
  have hEvalFn : evalOnnxBytes fnOnnx spec.compileOpts #[tok0HiddenSurf] = .ok #[tok0HiddenSurf] :=
    hEvalHidden "llm_final_norm" fnOnnx hFn
  have hEvalLm : evalOnnxBytes lmOnnx spec.compileOpts #[tok0HiddenSurf] = .ok #[tok0HiddenSurf] :=
    hEvalHidden "llm_lm_head" lmOnnx hLm
  have hNoNaN1 : firstNaNInSurface tok0HiddenSurf = none := firstNaNInSurface_of_clean tok0HiddenTensor_noNaN
  have hNoNaNKv : firstNaNInSurface tok0KvNewSurf = none := firstNaNInSurface_of_clean tok0KvNewTensor_noNaN
  have hNoNaN3 : firstNaNInSurfaces #[tok0HiddenSurf, tok0KvNewSurf, tok0KvNewSurf] = none := by
    simp [firstNaNInSurfaces, firstNaNInSurfacesAux, hNoNaN1, hNoNaNKv]
  have hCanonX : canonicalizeNegZeroSurface tok0HiddenSurf = tok0HiddenSurf :=
    canonicalizeNegZeroSurface_of_neNorm tok0HiddenTensor_neNegZero
  have hUnpack : unpackLmHeadChunkLogits tok0HiddenSurf 0 2 = #[(0, 0x3c00), (1, 0x4000)] := unpackLmHead_tok0_eq
  have hTopKStep : exactTopKStepList (initTopKAcc 1) (#[(0, 0x3c00), (1, 0x4000)] : Array (UInt32 × UInt16)).toList =
      .ok [(fp16OrderKey 0x4000, { tokenId := 1, logitFp16 := 0x4000 })] := rfl
  have hDecAux :
      runDecodeChunksAux spec fullTinyLlmCounts
        (packRoPEDecode spec.cosTable spec.sinTable 0 spec.headDim).1
        (packRoPEDecode spec.cosTable spec.sinTable 0 spec.headDim).2
        (fillDecodeMask 0 spec.ctxLen spec.maskFP16) 0 0 tok0HiddenSurf
        (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache 0 =
      some (.ok tok0HiddenSurf
        (applyDecodeKVUpdatesAux spec #[tok0HiddenSurf, tok0KvNewSurf, tok0KvNewSurf] 0 0 0 1
          (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache).1
        (applyDecodeKVUpdatesAux spec #[tok0HiddenSurf, tok0KvNewSurf, tok0KvNewSurf] 0 0 0 1
          (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache).2 1) := by
    unfold runDecodeChunksAux
    have hLt0 : 0 < spec.decodeChunks.size := Nat.zero_lt_one
    rw [dite_eq_left_of_eq_true (eq_true hLt0)]
    have hChunk0 : spec.decodeChunks[0]'hLt0 = { rawOnnx := decOnnx, layerStart := 0, layerCount := 1 } := rfl
    simp only [hChunk0]
    rw [hDecInEq, hEvalDec]
    simp only [hNoNaN3, show (#[tok0HiddenSurf, tok0KvNewSurf, tok0KvNewSurf].size != 1 + 2 * 1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hGet0 : (#[tok0HiddenSurf, tok0KvNewSurf, tok0KvNewSurf] : Array (Machine.Surface UInt16)).getD 0 #[] =
        tok0HiddenSurf := rfl
    have hStep1 : fullTinyLlmCounts.decodeSteps.getD 0 0 = 1 := rfl
    rw [hGet0, hCanonX, hStep1]
    unfold runDecodeChunksAux
    rw [dite_eq_right_of_eq_false (eq_false (show ¬(1 < spec.decodeChunks.size) from Nat.lt_irrefl 1))]
  have hLmAux :
      runLmHeadChunksAux spec fullTinyLlmCounts tok0HiddenSurf 0 (initTopKAcc 1) 2 =
        some (.ok expectedTopKEntries 3) := by
    unfold runLmHeadChunksAux
    have hLt0 : 0 < spec.lmHeadChunks.size := Nat.zero_lt_one
    rw [dite_eq_left_of_eq_true (eq_true hLt0)]
    have hChunk0 : spec.lmHeadChunks[0]'hLt0 = { rawOnnx := lmOnnx, vocabStart := 0, vocabCount := 2 } := rfl
    simp only [hChunk0]
    rw [hEvalLm]
    simp only [show (#[tok0HiddenSurf].size != 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hGet0Surf : (#[tok0HiddenSurf] : Array (Machine.Surface UInt16)).getD 0 #[] = tok0HiddenSurf := rfl
    have hStep1 : fullTinyLlmCounts.lmHeadSteps.getD 0 0 = 1 := rfl
    rw [hGet0Surf, hStep1, hUnpack, hTopKStep]
    dsimp only
    unfold runLmHeadChunksAux
    rw [dite_eq_right_of_eq_false (eq_false (show ¬(1 < spec.lmHeadChunks.size) from Nat.lt_irrefl 1))]
    rfl
  let kvUpd := applyDecodeKVUpdatesAux spec #[tok0HiddenSurf, tok0KvNewSurf, tok0KvNewSurf] 0 0 0 1
    (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache
  let slot0' : LlmKvSlotState :=
    { pos := 1, kCache := kvUpd.1, vCache := kvUpd.2, lastTopK := some (.ok expectedTopKEntries) }
  have hOne : runDecodeOneToken spec fullTinyLlmCounts (initLlmKvSlotState spec) 0 0 false =
      some (slot0', 1, 3) := by
    unfold runDecodeOneToken
    dsimp only [packRoPEDecode] at hDecAux ⊢
    rw [hPackX, hDecAux]
    have hFnSpec : spec.finalNorm = some fnOnnx := rfl
    have hFnSteps : fullTinyLlmCounts.finalNormSteps = 1 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hFnSpec, hFnSteps]
    rw [hEvalFn]
    have hTopK1 : spec.topK = 1 := rfl
    simp only [show (#[tok0HiddenSurf].size != 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
      show (#[tok0HiddenSurf] : Array (Machine.Surface UInt16)).getD 0 #[] = tok0HiddenSurf from rfl,
      hNoNaN1, hCanonX, hTopK1, show (1 : Nat) + 1 = 2 from rfl]
    rw [hLmAux]
    rfl
  let σ1 := σ0.setSlot 0 slot0'
  have hGet0 : σ0.getSlot? 0 = some (initLlmKvSlotState spec) := rfl
  have hStep : llmServerSpecStep spec fullTinyLlmCounts σ0 req = .ok σ1 (.decodeTokens 7 [1]) 3 := by
    unfold llmServerSpecStep; dsimp only [req]
    have hPosOk : decodeBatchItemsPosOk spec σ0 [{ kvSlot := 0, pos := 0, token := 0, flags := 0 }] = true := by
      simp only [decodeBatchItemsPosOk, Bool.and_true, show (0 : UInt32).toNat = 0 from rfl,
        hGet0, initLlmKvSlotState, spec, fullTinyLlmSpec, DECODE_FLAG_NO_LOGITS]; decide
    simp only [List.isEmpty_cons, List.any_cons, List.any_nil, show (0 : UInt32).toNat = 0 from rfl,
      hGet0, Option.isNone_some,
      show hasDistinctDecodeSlots [{ kvSlot := 0, pos := 0, token := 0, flags := 0 }] = true by decide,
      hPosOk, Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ¬(0 ≥ spec.maxSlots) by simp [spec, fullTinyLlmSpec], decide_false]
    unfold runDecodeBatchItemsAux
    simp only [show (0 : UInt32).toNat = 0 from rfl, hGet0, DECODE_FLAG_NO_LOGITS,
      show ((0 : UInt32) &&& 1 != 0) = false by decide, hOne, runDecodeBatchItemsAux,
      List.reverse_cons, List.reverse_nil, List.nil_append, Nat.zero_add, σ1]
  have hTopKLen : expectedTopKBytes.length = 64 := by decide
  have hLayVals : lay.numSlots = 2 ∧ lay.slotStride = 128 ∧ lay.outOffset = 64 ∧ lay.outBytes = 64 ∧ lay.totalSize = 16384 := by
    decide
  have hShmPost : llmServerShmPost spec fullTinyLlmCounts lay σ0 req (.decodeTokens 7 [1]) s0 s1 := by
    unfold llmServerShmPost; dsimp only [req]; rw [hStep]
    refine ⟨fun p hp _ => ?_, fun j hj hNotMem => ?_⟩
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨slot0', .ok expectedTopKEntries, rfl, rfl, ?_⟩
      unfold readShmSlice readShmRegion
      simp only [s1, mkShmVaneState, AneDeviceState.setShm, hLayVals.1, hLayVals.2.1,
        hLayVals.2.2.1, hLayVals.2.2.2.1, hLayVals.2.2.2.2, show (0 : UInt32).toNat = 0 from rfl,
        show (0 < 2) by decide, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      have hDrop : (List.replicate 64 (0#8) ++ expectedTopKBytes ++ List.replicate (16384 - 128) (0#8)).drop 64 =
          expectedTopKBytes ++ List.replicate (16384 - 128) (0#8) := by
        rw [List.append_assoc, List.drop_append_of_le_length (by simp), List.drop_replicate,
          Nat.sub_self, List.replicate_zero, List.nil_append]
      have hTake : (expectedTopKBytes ++ List.replicate (16384 - 128) (0#8)).take 64 = expectedTopKBytes := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [hDrop, hTake]; rfl
    · have hj1 : j = 1 := by
        have hLt : j < 2 := hLayVals.1 ▸ hj
        have hNe0 : j ≠ 0 := fun h0 => hNotMem (by subst h0; simp [DECODE_FLAG_NO_LOGITS])
        omega
      subst hj1
      unfold readShmSlice readShmRegion
      simp only [s0, s1, mkShmVaneState, AneDeviceState.setShm, hLayVals.1, hLayVals.2.1,
        hLayVals.2.2.2.2, show (1 < 2) by decide, ↓reduceIte, Nat.one_mul, Nat.add_zero]
      have hPre128 : (List.replicate 64 (0#8) ++ expectedTopKBytes).length = 128 := by
        rw [List.length_append, List.length_replicate, hTopKLen]
      have hDrop1 : (List.replicate 64 (0#8) ++ expectedTopKBytes ++ List.replicate (16384 - 128) (0#8)).drop 128 =
          List.replicate (16384 - 128) (0#8) := by
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      have hDrop0 : (List.replicate 16384 (0#8)).drop 128 = List.replicate (16384 - 128) (0#8) := by
        rw [List.drop_replicate]
      rw [hDrop1, hDrop0]
  exact ⟨hTotal, by dsimp only [spec, fullTinyLlmSpec, req, validLlmServerReq]; decide,
         rfl, hTopKLen, σ1, hStep, ⟨slot0', rfl, rfl, rfl⟩, hShmPost⟩

end SpecMutationLlmNonVacuityTests
