module

public import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.ConcatGeneral
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# SimConv1DSplit.PadHelpers (`Vane.Proofs.E2E.SimConv1DSplit.PadHelpers`)

Helpers for constant `Pad` (`lowerPad_sim`), split from `SimConv1DSplit`.
-/

namespace Vane.Proofs.E2E

open Vane.Float16
open Vane.Pe
open Vane.Quant
open Vane.Conv
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

-- ============================================================================
-- 5. Constant `Pad` (opset ≥ 11)
-- ============================================================================

theorem resolveOnnxConcatGeneralShape_padAxis {axis c h w p0 p1 : Nat}
    (hAxis : axis = 1 ∨ axis = 2 ∨ axis = 3)
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hAny : (p0 > 0 || p1 > 0) = true) :
    let sh := [1, c, h, w]
    resolveOnnxConcatGeneralShape axis
      ((if p0 > 0 then [sh.set axis p0] else []) ++ [sh] ++
       (if p1 > 0 then [sh.set axis p1] else [])) =
      .ok (sh.set axis (sh.getD axis 0 + p0 + p1)) := by
  rcases hAxis with rfl | rfl | rfl <;>
  · by_cases h0 : p0 > 0 <;> by_cases h1 : p1 > 0
    · simp [resolveOnnxConcatGeneralShape, h0, h1, hc, hh, hw, List.range, List.range.loop]
      omega
    · have h10 : p1 = 0 := by omega
      simp [resolveOnnxConcatGeneralShape, h0, h10, hc, hh, hw, List.range, List.range.loop]
      omega
    · have h00 : p0 = 0 := by omega
      simp [resolveOnnxConcatGeneralShape, h1, h00, hc, hh, hw, List.range, List.range.loop]
    · simp [h0, h1] at hAny

private theorem mkConstFp16TensorVal_eq_constEval (sh : List Nat) (fillWord : UInt16) :
    ({ shape := sh
       data := fun idx => (f16BytesToWords (repeatFillBytes fillWord (shapeProd sh))).getD idx.val 0x0000 } :
        TensorVal UInt16) = mkConstFp16TensorVal sh fillWord := by
  unfold mkConstFp16TensorVal
  congr 1
  funext idx
  exact f16BytesToWords_repeatFillBytes_getD fillWord (shapeProd sh) idx.val idx.isLt

theorem emitPadAxis_sim
    {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {baseName tag : String} {axis : Nat} {curVid : ValueId}
    {shIn shPre shPost shOut : List Nat} {p0 p1 : Nat} {fillWord : UInt16}
    {curVal : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hCurLt : curVid < curNextVid)
    (hCurEnv : envCur curVid = some (liftFp16Tensor curVal))
    (hCurSh : curVal.shape = shIn)
    (hFillNN : isF16NaN fillWord = false)
    (hPrePos : p0 > 0 → shPre.all (· > 0) = true)
    (hPostPos : p1 > 0 → shPost.all (· > 0) = true)
    (hZeroSh : (p0 > 0 || p1 > 0) = false → shOut = shIn)
    (hResCat : (p0 > 0 || p1 > 0) = true →
      resolveOnnxConcatGeneralShape axis
        ((if p0 > 0 then [shPre] else []) ++ [shIn] ++ (if p1 > 0 then [shPost] else [])) = .ok shOut) :
    let res := emitPadAxis baseName tag axis curVid shPre shPost shOut p0 p1 fillWord curNextVid
    ∃ (outVal : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      (if p0 > 0 || p1 > 0 then
        evalConcat axis
          ((if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []) ++
           [curVal] ++
           (if p1 > 0 then [mkConstFp16TensorVal shPost fillWord] else [])) = some outVal
       else outVal = curVal) ∧
      outVal.shape = shOut ∧
      res.2.1 < res.1 ∧
      envOut res.2.1 = some (liftFp16Tensor outVal) ∧
      ((∀ idx, isF16NaN (curVal.data idx) = false) → ∀ idx, isF16NaN (outVal.data idx) = false) ∧
      CoreMacroState baseNextVid mp envOnnx envCore res.1 envOut (emitted ++ res.2.2) := by
  dsimp only [emitPadAxis]
  by_cases hAny : (p0 > 0 || p1 > 0) = true
  · simp only [hAny, ↓reduceIte]
    let chunks : List (TensorVal UInt16) :=
      (if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []) ++
      [curVal] ++
      (if p1 > 0 then [mkConstFp16TensorVal shPost fillWord] else [])
    have hChunksSh : chunks.map (·.shape) =
        (if p0 > 0 then [shPre] else []) ++ [shIn] ++ (if p1 > 0 then [shPost] else []) := by
      dsimp only [chunks]
      by_cases h0 : p0 > 0 <;> by_cases h1 : p1 > 0 <;> simp [h0, h1, hCurSh, mkConstFp16TensorVal]
    obtain ⟨outVal, hEvalCat, hOutSh, hOutNNImp⟩ :=
      evalConcat_general_exists (hChunksSh.symm ▸ hResCat hAny)
    have hOutNN : (∀ idx, isF16NaN (curVal.data idx) = false) →
        ∀ idx, isF16NaN (outVal.data idx) = false := fun hCurNN =>
      hOutNNImp fun t hMem idx => by
        dsimp only [chunks] at hMem
        by_cases h0 : p0 > 0 <;> by_cases h1 : p1 > 0 <;>
          simp only [h0, h1, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at hMem
        · rcases hMem with rfl | rfl | rfl
          · exact hFillNN
          · exact hCurNN idx
          · exact hFillNN
        · rcases hMem with rfl | rfl
          · exact hFillNN
          · exact hCurNN idx
        · rcases hMem with rfl | rfl
          · exact hCurNN idx
          · exact hFillNN
        · rcases hMem with rfl
          exact hCurNN idx
    -- Step 1: optional pre fill const
    let preRes :=
      if p0 > 0 then
        let preNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_pre"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPre)))
          inputs := #[]
          outputs := #[(curNextVid, { shape := shPre.toArray, dtype := .fp16 })]
        }
        (curNextVid + 1, [curNextVid], [preNd])
      else (curNextVid, [], [])
    have hPreStep :
        ∃ env1 : Env CoreQuantScalar,
          curNextVid ≤ preRes.1 ∧
          env1 curVid = some (liftFp16Tensor curVal) ∧
          lookupAll env1 preRes.2.1 =
            some ((if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []).map liftFp16Tensor) ∧
          (∀ v ∈ preRes.2.1, v < preRes.1) ∧
          CoreMacroState baseNextVid mp envOnnx envCore preRes.1 env1 (emitted ++ preRes.2.2) := by
      dsimp only [preRes]
      by_cases h0 : p0 > 0
      · simp only [h0, ↓reduceIte]
        have hNd := evalCoreConstNode_sim envCur s!"{baseName}_{tag}_pre"
          (repeatFillBytes fillWord (shapeProd shPre)) shPre curNextVid (hPrePos h0)
          (repeatFillBytes_size fillWord (shapeProd shPre))
        rw [mkConstFp16TensorVal_eq_constEval] at hNd
        let env1 := Env.set envCur curNextVid (liftFp16Tensor (mkConstFp16TensorVal shPre fillWord))
        refine ⟨env1, Nat.le_succ _,
          by simp [env1, Env.set, beq_false_of_ne (Nat.ne_of_lt hCurLt), hCurEnv],
          by simp [lookupAll, env1, Env.set],
          fun v hv => by simp at hv; omega,
          st.stepNoLut _ _ (fun _ h => by cases h) hNd⟩
      · simp only [h0, ↓reduceIte, List.append_nil]
        exact ⟨envCur, Nat.le_refl _, hCurEnv, rfl, (fun _ hv => by cases hv), st⟩
    obtain ⟨env1, hLe1, hEnv1Cur, hLuPre1, hPreLt1, st1⟩ := hPreStep
    -- Step 2: optional post fill const
    let postRes :=
      if p1 > 0 then
        let postNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_post"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPost)))
          inputs := #[]
          outputs := #[(preRes.1, { shape := shPost.toArray, dtype := .fp16 })]
        }
        (preRes.1 + 1, [preRes.1], [postNd])
      else (preRes.1, [], [])
    have hPostStep :
        ∃ env2 : Env CoreQuantScalar,
          env2 curVid = some (liftFp16Tensor curVal) ∧
          lookupAll env2 preRes.2.1 =
            some ((if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []).map liftFp16Tensor) ∧
          lookupAll env2 postRes.2.1 =
            some ((if p1 > 0 then [mkConstFp16TensorVal shPost fillWord] else []).map liftFp16Tensor) ∧
          CoreMacroState baseNextVid mp envOnnx envCore postRes.1 env2
            (emitted ++ preRes.2.2 ++ postRes.2.2) := by
      dsimp only [postRes]
      by_cases h1 : p1 > 0
      · simp only [h1, ↓reduceIte]
        have hNd := evalCoreConstNode_sim env1 s!"{baseName}_{tag}_post"
          (repeatFillBytes fillWord (shapeProd shPost)) shPost preRes.1 (hPostPos h1)
          (repeatFillBytes_size fillWord (shapeProd shPost))
        rw [mkConstFp16TensorVal_eq_constEval] at hNd
        let env2 := Env.set env1 preRes.1 (liftFp16Tensor (mkConstFp16TensorVal shPost fillWord))
        have hPresPre : lookupAll env2 preRes.2.1 = lookupAll env1 preRes.2.1 := by
          have hAux : ∀ vs, (∀ v ∈ vs, v < preRes.1) → lookupAll env2 vs = lookupAll env1 vs := by
            intro vs hVs
            induction vs with
            | nil => rfl
            | cons v rs ih =>
              have hvLt : v < preRes.1 := hVs v List.mem_cons_self
              have hEqV : env2 v = env1 v := by
                simp [env2, Env.set, beq_false_of_ne (Nat.ne_of_lt hvLt)]
              simp [lookupAll, hEqV, ih (fun u hu => hVs u (List.mem_cons_of_mem v hu))]
          exact hAux preRes.2.1 hPreLt1
        refine ⟨env2,
          by simp [env2, Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hCurLt hLe1)), hEnv1Cur],
          hPresPre.trans hLuPre1,
          by simp [lookupAll, env2, Env.set],
          st1.stepNoLut _ _ (fun _ h => by cases h) hNd⟩
      · simp only [h1, ↓reduceIte, List.append_nil]
        exact ⟨env1, hEnv1Cur, hLuPre1, rfl, st1⟩
    obtain ⟨env2, hEnv2Cur, hLuPre2, hLuPost2, st2⟩ := hPostStep
    -- Step 3: concat node
    have hLookupAllAppend : ∀ {env : Env CoreQuantScalar} {xs ys : List ValueId} {vx vy : List (TensorVal CoreQuantScalar)},
        lookupAll env xs = some vx → lookupAll env ys = some vy →
        lookupAll env (xs ++ ys) = some (vx ++ vy) := by
      intro env xs ys vx vy hx hy
      induction xs generalizing vx with
      | nil => cases hx; simpa using hy
      | cons x rs ih =>
        unfold lookupAll at hx
        cases hEx : env x with
        | none => simp [hEx] at hx
        | some v =>
          simp only [hEx] at hx
          cases hR : lookupAll env rs with
          | none => simp [hR] at hx
          | some vr =>
            simp only [hR, Option.some.injEq] at hx
            subst hx
            simp only [List.cons_append, lookupAll, hEx, ih hR]
    have hLuAll : lookupAll env2 (preRes.2.1 ++ [curVid] ++ postRes.2.1) =
        some (chunks.map liftFp16Tensor) := by
      have hMid : lookupAll env2 [curVid] = some [liftFp16Tensor curVal] := by
        simp [lookupAll, hEnv2Cur]
      have h12 := hLookupAllAppend hLuPre2 hMid
      have h123 := hLookupAllAppend h12 hLuPost2
      simpa [chunks, List.map_append] using h123
    let catNd : IRNode CoreOp := {
      name := s!"{baseName}_{tag}"
      op := .concat axis
      inputs := (preRes.2.1 ++ [curVid] ++ postRes.2.1).toArray
      outputs := #[(postRes.1, { shape := shOut.toArray, dtype := .fp16 })]
    }
    have hCatNd : evalNode onnxCoreQuantSem env2 catNd =
        some (Env.set env2 postRes.1 (liftFp16Tensor outVal)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env2 catNd (chunks.map liftFp16Tensor)
        postRes.1 _ outVal rfl
        (by simpa [catNd] using hLuAll)
        (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hEvalCat])
        (by simpa using hOutSh)
    let envOut := Env.set env2 postRes.1 (liftFp16Tensor outVal)
    let stOut := st2.stepNoLut catNd (liftFp16Tensor outVal) (fun _ h => by cases h) hCatNd
    refine ⟨outVal, envOut, hEvalCat, hOutSh, Nat.lt_succ_self _,
      by simp [envOut, Env.set, preRes, postRes], hOutNN, ?_⟩
    simpa [List.append_assoc, preRes, postRes, catNd] using stOut
  · have hAnyF : (p0 > 0 || p1 > 0) = false := Bool.eq_false_iff.mpr hAny
    simp only [hAnyF, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ⟨curVal, envCur, rfl, hCurSh.trans (hZeroSh hAnyF).symm, hCurLt, hCurEnv, id, st⟩

private theorem except_bind_eq_of_ok {α β : Type} {x : Except String α} {a : α}
    {f : α → Except String β} {r : Except String β}
    (hx : x = .ok a) (hf : f a = r) : (x >>= f) = r := by
  rw [hx]; exact hf

private theorem ite_prop_false_eq {α : Type} {p : Prop} [Decidable p] {a b r : α}
    (hp : ¬ p) (hb : b = r) : (if p then a else b) = r := by
  rw [ite_eq_right (fun h => absurd h hp)]; exact hb

private theorem ite_bool_false_eq {α : Type} {c : Bool} {a b r : α}
    (hc : c = false) (hb : b = r) : (if c = true then a else b) = r := by
  rw [hc]; exact hb

private theorem ite_bool_true_eq {α : Type} {c : Bool} {a b r : α}
    (hc : c = true) (ha : a = r) : (if c = true then a else b) = r := by
  rw [hc]; exact ha

@[expose] def PadFillSpec (inits : List OnnxInitSpec) (envOnnx : OnnxValEnv) (nd : OnnxNode)
    (fillWord : UInt16) : Prop :=
  let constValName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  (constValName? = none ∧ fillWord = 0x0000) ∨
  (∃ (cvName : String) (cvSpec : OnnxInitSpec),
    constValName? = some cvName ∧
    onnxFp16InitLookup inits cvName = some cvSpec ∧
    onnxValEnvLookup envOnnx cvName =
      some { shape := cvSpec.shape, data := fun idx => (f16BytesToWords cvSpec.fp16Bytes).getD idx.val 0x0000 } ∧
    (cvSpec.shape = [] ∨ cvSpec.shape = [1]) ∧
    isF16NaN ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000) = false ∧
    fillWord = canonicalZeroF16 ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000))

@[expose] def PadBodySpec (xOnnx yOnnx : TensorVal UInt16) (is3D : Bool)
    (c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat) (fillWord : UInt16) : Prop :=
  let allZero := pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0
  (allZero = true ∧ yOnnx = xOnnx) ∨
  (allZero = false ∧
    ∃ x4 curC curH curW : TensorVal UInt16,
      (if is3D then evalReshape #[1, c, 1, w] xOnnx = some x4 else x4 = xOnnx) ∧
      (if pC0 > 0 || pC1 > 0 then
        evalConcat 1 ((if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++
          [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])) = some curC
       else curC = x4) ∧
      (if pH0 > 0 || pH1 > 0 then
        evalConcat 2 ((if pH0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH0, w] fillWord] else []) ++
          [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH1, w] fillWord] else [])) = some curH
       else curH = curC) ∧
      (if pW0 > 0 || pW1 > 0 then
        evalConcat 3 ((if pW0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW0] fillWord] else []) ++
          [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW1] fillWord] else [])) = some curW
       else curW = curH) ∧
      (if is3D then evalReshape #[1, c + pC0 + pC1, w + pW0 + pW1] curW = some yOnnx else yOnnx = curW))

private theorem padOptStep_cps {cond : Bool} {step : Option (TensorVal UInt16)}
    {x y : TensorVal UInt16} {err : String}
    {k : TensorVal UInt16 → Except String OnnxValEnv} {r : Except String OnnxValEnv} :
    (if cond then step = some y else y = x) →
    k y = r →
    (if cond then
      match step with
      | some t => pure t >>= k
      | none => throw err >>= k
     else pure x >>= k) = r := by
  intro h hk
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; subst h; exact hk
  · cases step with
    | none => simp at h
    | some t => simp only [↓reduceIte, Option.some.injEq] at h ⊢; subst h; exact hk

theorem evalOnnxPad_eval_ok
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {envOnnx : OnnxValEnv} {nd : OnnxNode}
    {padAttrs : OnnxPadAttrs} {xOnnx yOnnx : TensorVal UInt16} {padsSpec : OnnxInt64InitSpec}
    {is3D : Bool} {c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat}
    {padsNat : List Nat} {fillWord : UInt16}
    (hOpset11 : ¬ (opset < 11))
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hPadAttrs : parseOnnxPadAttrs nd.attributes.toList = .ok padAttrs)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false)
    (hXOnnx : onnxValEnvLookup envOnnx nd.inputs[0]! = some xOnnx)
    (hPadsSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! = some padsSpec)
    (hPads1D : (padsSpec.shape.length != 1) = false)
    (hcB : 0 < c ∧ c ≤ 65535) (hhB : 0 < h ∧ h ≤ 65535) (hwB : 0 < w ∧ w ≤ 65535)
    (hShCase : (is3D = false ∧ xOnnx.shape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xOnnx.shape = [1, c, w]))
    (hPadsNat : parseNonNegPadList padsSpec.values.toList = .ok padsNat)
    (hUnpackPads : unpackPadTuple is3D nd.inputs[1]! padsNat = .ok (pC0, pH0, pW0, pC1, pH1, pW1))
    (hFillCase : PadFillSpec inits envOnnx nd fillWord)
    (hOutBnd : (c + pC0 + pC1 == 0 || h + pH0 + pH1 == 0 || w + pW0 + pW1 == 0 ||
        c + pC0 + pC1 > 65535 || h + pH0 + pH1 > 65535 || w + pW0 + pW1 > 65535) = false)
    (hAlignL : (pW0 > 0 && pW0 % 32 != 0) = false)
    (hAlignR : (pW1 > 0 && (pW0 + w) % 32 != 0) = false)
    (hBody : PadBodySpec xOnnx yOnnx is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 fillWord) :
    evalOnnxPad opset inits int64Inits envOnnx nd =
      Except.ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
  have hPadsList :
      (is3D = false ∧ padsNat = [0, pC0, pH0, pW0, 0, pC1, pH1, pW1]) ∨
      (is3D = true ∧ pH0 = 0 ∧ pH1 = 0 ∧ padsNat = [0, pC0, pW0, 0, pC1, pW1]) := by
    unfold unpackPadTuple at hUnpackPads
    cases is3D <;>
    · simp only [Bool.false_eq_true, ↓reduceIte] at hUnpackPads
      split at hUnpackPads
      · split at hUnpackPads
        · cases hUnpackPads
        · rename_i hB0
          cases hUnpackPads
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hB0
          rcases hB0 with ⟨rfl, rfl⟩
          first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · cases hUnpackPads
  cases xOnnx with
  | mk xSh xData =>
    rcases hShCase with ⟨rfl, hXSh⟩ | ⟨rfl, rfl, hXSh⟩ <;>
    · dsimp only at hXSh; subst hXSh
      rcases hPadsList with ⟨hEq, rfl⟩ | ⟨hEq, rfl, rfl, rfl⟩ <;> first | cases hEq | skip
      unfold evalOnnxPad
      refine ite_prop_false_eq hOpset11 ?_
      refine ite_bool_false_eq hArity ?_
      refine except_bind_eq_of_ok hPadAttrs ?_
      refine ite_bool_false_eq hOutNe ?_
      refine ite_bool_false_eq (by rw [hNotDupOnnx, hNotI64]; rfl) ?_
      rw [hXOnnx, hPadsSp]
      dsimp only
      refine ite_bool_false_eq hPads1D ?_
      refine ite_bool_false_eq (by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega) ?_
      refine except_bind_eq_of_ok rfl ?_
      dsimp only
      refine except_bind_eq_of_ok hPadsNat ?_
      dsimp only
      first | refine ite_bool_false_eq (by decide) ?_ | refine ite_bool_true_eq rfl ?_
      refine except_bind_eq_of_ok rfl ?_
      dsimp only
      (rcases hFillCase with ⟨hCvN, rfl⟩ | ⟨cvName, cvSpec, hCvN, hCvFp16, hCvOnnx, hCvSh, hNotNan, rfl⟩ <;>
       (rw [hCvN]; dsimp only
        first
        | refine ite_bool_false_eq hOutBnd ?_
        | (refine ite_bool_false_eq (by rw [hCvFp16]; rfl) ?_
           rw [hCvOnnx]
           rcases cvSpec with ⟨cvN, cvS, cvB, cvBs⟩
           dsimp only at hCvSh hNotNan ⊢
           rcases hCvSh with rfl | rfl <;>
           (try dsimp only
            refine ite_bool_false_eq hNotNan ?_
            refine except_bind_eq_of_ok rfl ?_
            refine ite_bool_false_eq hOutBnd ?_)))) <;>
      (refine ite_bool_false_eq hAlignL ?_
       refine ite_bool_false_eq hAlignR ?_
       rcases hBody with ⟨hAZ, rfl⟩ | ⟨hAZF, x4, curC, curH, curW, hX4, hC, hH, hW, hY⟩
       · exact ite_bool_true_eq hAZ rfl
       · refine ite_bool_false_eq hAZF ?_
         refine padOptStep_cps hX4 ?_
         refine padOptStep_cps hC ?_
         refine padOptStep_cps hH ?_
         refine padOptStep_cps hW ?_
         exact padOptStep_cps hY rfl)


end Vane.Proofs.E2E
